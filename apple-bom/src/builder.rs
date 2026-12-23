// Copyright 2022 Gregory Szorc.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

use {
    crate::{
        error::Error,
        format::{
            BomBlock, BomBlockBomInfo, BomBlockFile, BomBlockPathInfoIndex, BomBlockPathRecord,
            BomBlockPaths, BomBlockTree, BomBlockVIndex, BomBlocksEntry, BomBlocksIndex, BomHeader,
            BomInfoEntry, BomPathsEntry, BomVar, BomVarsIndex,
        },
        path::{BomPath, BomPathType},
    },
    chrono::{DateTime, Utc},
    scroll::IOwrite,
    simple_file_manifest::{
        S_IFDIR, S_IFREG, S_IRGRP, S_IROTH, S_IRUSR, S_IWUSR, S_IXGRP, S_IXOTH, S_IXUSR,
    },
    std::{
        borrow::Cow,
        collections::{BTreeMap, HashMap},
        ffi::CString,
        io::{Cursor, Read, Write},
        path::Path,
    },
};

/// The POSIX `cksum` CRC, which BOMs store as a file's checksum: CRC-32 (polynomial 0x04C11DB7,
/// not reflected) over the data followed by its length, inverted. Not zlib's CRC-32.
#[derive(Default)]
struct Cksum {
    crc: u32,
    length: u64,
}

impl Cksum {
    const TABLE: [u32; 256] = {
        let mut table = [0u32; 256];
        let mut i = 0;
        while i < 256 {
            let mut crc = (i as u32) << 24;
            let mut bit = 0;
            while bit < 8 {
                crc = if crc & 0x8000_0000 != 0 {
                    (crc << 1) ^ 0x04C1_1DB7
                } else {
                    crc << 1
                };
                bit += 1;
            }
            table[i] = crc;
            i += 1;
        }
        table
    };

    fn push(&mut self, byte: u8) {
        self.crc = (self.crc << 8) ^ Self::TABLE[(((self.crc >> 24) as u8) ^ byte) as usize];
    }

    fn update(&mut self, data: &[u8]) {
        for &byte in data {
            self.push(byte);
        }
        self.length += data.len() as u64;
    }

    fn finalize(mut self) -> u32 {
        let mut length = self.length;
        while length != 0 {
            self.push(length as u8);
            length >>= 8;
        }
        !self.crc
    }
}

fn crc32_path(path: &Path) -> std::io::Result<(u32, usize)> {
    let mut h = Cksum::default();

    let mut fh = std::fs::File::open(path)?;
    let mut buffer = [0u8; 32768];
    let mut file_size = 0;

    loop {
        let bytes_read = fh.read(&mut buffer)?;
        if bytes_read == 0 {
            break;
        }
        file_size += bytes_read;
        h.update(&buffer[0..bytes_read]);
    }

    Ok((h.finalize(), file_size))
}

fn crc32_data(data: &[u8]) -> u32 {
    let mut h = Cksum::default();
    h.update(data);
    h.finalize()
}

fn validate_bom_path(s: &str) -> Result<(), Error> {
    if s.starts_with('.') {
        Err(Error::BadPath(s.to_string(), "path cannot start with ."))
    } else if s.starts_with('/') {
        Err(Error::BadPath(s.to_string(), "path cannot start with /"))
    } else if s.contains('\\') {
        Err(Error::BadPath(s.to_string(), "path cannot contain \\"))
    } else {
        Ok(())
    }
}

/// Entity for constructing new BOM data structures.
#[derive(Clone, Debug)]
pub struct BomBuilder {
    /// Paths to materialize.
    ///
    /// Directories are not tracked explicitly. Rather they are derived
    /// at BOM generation time.
    paths: BTreeMap<String, BomPath>,

    default_mtime: DateTime<Utc>,

    default_uid: u32,
    default_gid: u32,

    default_mode_file: u16,
    default_mode_dir: u16,
}

impl Default for BomBuilder {
    fn default() -> Self {
        Self {
            paths: Default::default(),
            default_mtime: Utc::now(),
            default_uid: 0,
            default_gid: 0,
            // -rw-r--r--
            default_mode_file: (S_IFREG | S_IRUSR | S_IWUSR | S_IRGRP | S_IROTH) as u16,
            // drwxr-xr-x
            default_mode_dir: (S_IFDIR
                | S_IRUSR
                | S_IWUSR
                | S_IXUSR
                | S_IRGRP
                | S_IXGRP
                | S_IROTH
                | S_IXOTH) as u16,
        }
    }
}

impl BomBuilder {
    fn default_file_path(&self) -> BomPath {
        BomPath {
            path_type: BomPathType::File,
            path: "".to_string(),
            file_mode: self.default_mode_file,
            user_id: self.default_uid,
            group_id: self.default_gid,
            mtime: self.default_mtime,
            size: 0,
            crc32: None,
            link_name: None,
        }
    }

    /// Set the default file mode to use for files.
    pub fn default_mode_file(&mut self, mode: u16) {
        self.default_mode_file = mode;
    }

    /// Set the default file mode to use for directories.
    pub fn default_mode_directory(&mut self, mode: u16) {
        self.default_mode_dir = mode;
    }

    /// Set the default user ID (UID).
    pub fn default_user_id(&mut self, uid: u32) {
        self.default_uid = uid;
    }

    /// Set the default group ID (GID).
    pub fn default_group_id(&mut self, gid: u32) {
        self.default_gid = gid;
    }

    /// Set the default modified time.
    pub fn default_mtime(&mut self, mtime: DateTime<Utc>) {
        self.default_mtime = mtime;
    }

    /// Add a file to this BOM with file content derived from a filesystem path.
    ///
    /// A mutable reference to the just-added entry is returned to allow
    /// for further customization.
    pub fn add_file_from_path(
        &mut self,
        bom_path: impl ToString,
        path: impl AsRef<Path>,
    ) -> Result<&mut BomPath, Error> {
        let bom_path = bom_path.to_string();
        validate_bom_path(&bom_path)?;
        let path = path.as_ref();

        let (crc32, file_size) = crc32_path(path)?;

        let mut path = self.default_file_path();
        path.path = bom_path.clone();
        path.size = file_size;
        path.crc32 = Some(crc32);

        self.paths.insert(bom_path.clone(), path);

        Ok(self.paths.get_mut(&bom_path).unwrap())
    }

    /// Add a file to this BOM with content specified from a slice.
    ///
    /// A mutable reference to the just-added entry is returned to allow
    /// for further customization.
    pub fn add_file_from_data(
        &mut self,
        bom_path: impl ToString,
        data: impl AsRef<[u8]>,
    ) -> Result<&mut BomPath, Error> {
        let bom_path = bom_path.to_string();
        validate_bom_path(&bom_path)?;

        let data = data.as_ref();

        let mut path = self.default_file_path();
        path.path = bom_path.clone();
        path.size = data.len();
        path.crc32 = Some(crc32_data(data));

        self.paths.insert(bom_path.clone(), path);

        Ok(self.paths.get_mut(&bom_path).unwrap())
    }

    /// Serialize the BOM data structure to bytes.
    pub fn build_bom(&self) -> Result<Vec<u8>, Error> {
        // Index is the path ID. Value is the filename as stored in the BOM.
        let mut path_to_path_id = HashMap::with_capacity(self.paths.len() + 1);
        let mut records = Vec::with_capacity(self.paths.len() + 1);

        // Root directory is special.
        path_to_path_id.insert(".".to_string(), 1u32);

        let path_record = BomBlockPathRecord {
            path_type: BomPathType::Directory.into(),
            a: 1,
            architecture: 15,
            mode: self.default_mode_dir,
            user: self.default_uid,
            group: self.default_gid,
            mtime: self.default_mtime.timestamp() as u32,
            size: 0,
            b: 1,
            checksum_or_type: 0,
            link_name_length: 0,
            link_name: None,
        };
        let file = BomBlockFile {
            parent_path_id: 0,
            name: Cow::from(CString::new(".").expect("string has no NUL")),
        };

        records.push((1u32, path_record, file));

        for (index_path, entry) in &self.paths {
            // We need to emit parent paths before the file itself. So split
            // on directory separator and iterate on all parent paths.
            let path_parts = index_path.split('/').collect::<Vec<_>>();

            for i in 1..path_parts.len() {
                let parent_parts = &path_parts[0..i];
                let path = format!("./{}", &parent_parts.join("/"));

                // Already emitted it. Nothing to do here.
                if path_to_path_id.contains_key(&path) {
                    continue;
                }

                let path_id = path_to_path_id.len() as u32 + 1;

                let parent_path = &path[0..path.rfind('/').expect("path should always have /")];
                let parent_path_id = *path_to_path_id
                    .get(parent_path)
                    .expect("parent path should always be present");

                let path_record = BomBlockPathRecord {
                    path_type: BomPathType::Directory.into(),
                    a: 1,
                    architecture: 15,
                    mode: self.default_mode_dir,
                    user: self.default_uid,
                    group: self.default_gid,
                    mtime: self.default_mtime.timestamp() as u32,
                    size: 0,
                    b: 1,
                    checksum_or_type: 0,
                    link_name_length: 0,
                    link_name: None,
                };

                // BOMs store the leaf name; readers join it to the names of its parents.
                let path_cstring = CString::new(parent_parts[i - 1])
                    .map_err(|_| Error::BadPath(path.clone(), "path cannot contain NUL"))?;

                let file = BomBlockFile {
                    parent_path_id,
                    name: Cow::from(path_cstring),
                };

                path_to_path_id.insert(path, path_id);
                records.push((path_id, path_record, file));
            }

            // Now handle the file entry itself.
            let path = format!("./{index_path}");
            let parent_path = &path[0..path.rfind('/').expect("/ should appear in path")];
            let parent_path_id = *path_to_path_id
                .get(parent_path)
                .expect("parent path should be present");
            let path_id = path_to_path_id.len() as u32 + 1;

            let path_cstring = CString::new(*path_parts.last().expect("split yields a part"))
                .map_err(|_| Error::BadPath(path.clone(), "path cannot contain NUL"))?;

            let path_record = BomBlockPathRecord {
                path_type: entry.path_type().into(),
                a: 1,
                architecture: 15,
                mode: entry.file_mode(),
                user: entry.user_id(),
                group: entry.group_id(),
                mtime: entry.modified_time().timestamp() as _,
                size: entry.size() as _,
                b: 1,
                checksum_or_type: entry.crc32().unwrap_or(0),
                link_name_length: if let Some(link_name) = entry.link_name() {
                    link_name.as_bytes().len() as u32 + 1
                } else {
                    0
                },
                link_name: entry.link_name_cstring().map(Cow::from),
            };

            let file = BomBlockFile {
                parent_path_id,
                name: Cow::from(path_cstring),
            };

            path_to_path_id.insert(path, path_id);
            records.push((path_id, path_record, file));
        }

        // We now have all our paths assembled. It is now time to produce the blocks.
        let mut blocks = vec![];
        let mut paths_entries = Vec::with_capacity(records.len());

        // Block at index 0 is the special empty block.
        blocks.push(BomBlock::Empty);

        // By convention, block at index 1 is BomInfo.
        blocks.push(BomBlock::BomInfo(BomBlockBomInfo {
            version: 1,
            // 1 extra record for the null path.
            number_of_paths: records.len() as u32 + 1,
            // mkbom writes one entry, with the total size of the files.
            number_of_info_entries: 1,
            entries: vec![BomInfoEntry {
                a: 0,
                b: 0,
                c: u32::try_from(
                    self.paths
                        .values()
                        .map(|path| path.size() as u64)
                        .sum::<u64>(),
                )
                .unwrap_or(u32::MAX),
                d: 0,
            }],
        }));

        let mut vars_index = BomVarsIndex {
            count: 1,
            vars: vec![BomVar::new(blocks.len() as u32 - 1, "BomInfo")?],
        };

        // If we wanted to adhere to the order in Apple's tooling, we would emit
        // data structures referred to by the BOM variables next. But since
        // order doesn't appear to matter, we take the simpler approach and emit
        // them last, after all paths entries.

        // The Paths tree is keyed by parent path ID, then name, as in Apple's BOMs.
        records.sort_by(|(_, _, a), (_, _, b)| {
            (a.parent_path_id, a.name.to_bytes()).cmp(&(b.parent_path_id, b.name.to_bytes()))
        });

        for (path_id, path_record, file) in records {
            let path_record_index = blocks.len() as u32;
            blocks.push(BomBlock::PathRecord(path_record));
            let file_index = blocks.len() as u32;
            blocks.push(BomBlock::File(file));
            let path_info_index = blocks.len() as u32;
            blocks.push(BomBlock::PathInfoIndex(BomBlockPathInfoIndex {
                path_id,
                path_record_index,
            }));

            paths_entries.push(BomPathsEntry {
                block_index: path_info_index,
                file_index,
            });
        }

        // The Paths variable points to a Tree + Paths.
        //
        // The Paths blocks are a bit complicated. The primary Paths is a pointer
        // to another one. And, due to the 4096 block size limit, there can be multiple
        // Paths blocks.
        const PATHS_BLOCK_SIZE: u32 = 4096;

        blocks.push(BomBlock::Tree(BomBlockTree {
            block_paths_index: blocks.len() as u32 + 1,
            block_size: PATHS_BLOCK_SIZE,
            path_count: paths_entries.len() as u32,
            ..Default::default()
        }));
        vars_index.count += 1;
        vars_index
            .vars
            .push(BomVar::new(blocks.len() as u32 - 1, "Paths")?);

        // Determine final set of Paths blocks holding meaningful records.
        let mut paths_blocks = vec![];
        let mut paths_block = BomBlockPaths {
            is_path_info: 1,
            ..Default::default()
        };
        for path_entry in paths_entries {
            paths_block.count += 1;
            paths_block.paths.push(path_entry);

            let remaining_bytes = PATHS_BLOCK_SIZE - 12 - 8 * paths_block.count as u32;

            // Running out of room. Flush block.
            if remaining_bytes < 16 {
                paths_blocks.push(paths_block.clone());
                paths_block = BomBlockPaths {
                    is_path_info: 1,
                    ..Default::default()
                };
            }
        }

        if paths_block.count > 0 || paths_blocks.is_empty() {
            paths_blocks.push(paths_block);
        }

        // Like Apple's tooling, a tree whose paths fit in one block has that block as its root.
        // Otherwise the root is a pointer to the first block, and the blocks are linked.
        if paths_blocks.len() > 1 {
            // The root holds an entry per leaf: the leaf's block, keyed by its last path.
            let first_leaf_index = blocks.len() as u32 + 1;
            blocks.push(BomBlock::Paths(BomBlockPaths {
                is_path_info: 0,
                count: paths_blocks.len() as u16,
                paths: paths_blocks
                    .iter()
                    .enumerate()
                    .map(|(i, leaf)| BomPathsEntry {
                        block_index: first_leaf_index + i as u32,
                        file_index: leaf.paths.last().expect("leaves are not empty").file_index,
                    })
                    .collect(),
                ..Default::default()
            }));
        }

        for (i, paths) in paths_blocks.iter().enumerate() {
            blocks.push(BomBlock::Paths(BomBlockPaths {
                is_path_info: paths.is_path_info,
                count: paths.count,
                next_paths_block_index: if i == paths_blocks.len() - 1 {
                    0
                } else {
                    blocks.len() as u32 + 1
                },
                previous_paths_block_index: if i == 0 { 0 } else { blocks.len() as u32 - 1 },
                paths: paths.paths.clone(),
            }));
        }

        // Add records for other variables.

        // HLIndex is Tree + Paths.
        blocks.push(BomBlock::Tree(BomBlockTree {
            block_paths_index: blocks.len() as u32 + 1,
            block_size: PATHS_BLOCK_SIZE,
            ..Default::default()
        }));
        vars_index.count += 1;
        vars_index
            .vars
            .push(BomVar::new(blocks.len() as u32 - 1, "HLIndex")?);
        blocks.push(BomBlock::Paths(BomBlockPaths {
            is_path_info: 1,
            ..Default::default()
        }));

        // VIndex is VIndex + Tree + Paths.
        blocks.push(BomBlock::VIndex(BomBlockVIndex {
            a: 1,
            tree_block_index: blocks.len() as u32 + 1,
            b: 0,
            c: 0,
        }));
        vars_index.count += 1;
        vars_index
            .vars
            .push(BomVar::new(blocks.len() as u32 - 1, "VIndex")?);
        blocks.push(BomBlock::Tree(BomBlockTree {
            block_paths_index: blocks.len() as u32 + 1,
            // Apple's VIndex tree has 128-byte pages
            block_size: 128,
            ..Default::default()
        }));
        blocks.push(BomBlock::Paths(BomBlockPaths {
            is_path_info: 1,
            ..Default::default()
        }));

        // Size64 is Tree + Paths.
        blocks.push(BomBlock::Tree(BomBlockTree {
            block_paths_index: blocks.len() as u32 + 1,
            block_size: PATHS_BLOCK_SIZE,
            ..Default::default()
        }));
        vars_index.count += 1;
        vars_index
            .vars
            .push(BomVar::new(blocks.len() as u32 - 1, "Size64")?);
        blocks.push(BomBlock::Paths(BomBlockPaths {
            is_path_info: 1,
            ..Default::default()
        }));

        // Now that we've assembled all the blocks as data structures, it is time to write
        // them out.
        //
        // The header contains offsets and sizes of variable length data, which we won't
        // know until we produced it. Furthermore, the blocks index refers to file level
        // offsets. There's kind of a chicken and egg problem here. We side step it by
        // starting blocks data at a fixed file offset, giving plenty of room for the
        // file header.
        const BLOCK_DATA_FILE_OFFSET: u32 = 512;

        let mut blocks_index = BomBlocksIndex::default();
        let mut blocks_writer = Cursor::new(Vec::<u8>::new());

        // Readers load a tree's pages at the tree's block size, so Apple's tooling stores every
        // Paths block of a tree at that size. Shorter blocks make Apple's BOM library fail with
        // "buffer overflow".
        let mut page_sizes = HashMap::new();
        for block in &blocks {
            if let BomBlock::Tree(tree) = block {
                let mut index = tree.block_paths_index as usize;
                while let Some(BomBlock::Paths(paths)) = blocks.get(index) {
                    page_sizes.insert(index, tree.block_size as u64);
                    // Pointer pages lead to their leaves, and leaves to the next one.
                    index = if paths.is_path_info == 0 {
                        match paths.paths.first() {
                            Some(entry) => entry.block_index as usize,
                            None => break,
                        }
                    } else if paths.next_paths_block_index != 0 {
                        paths.next_paths_block_index as usize
                    } else {
                        break;
                    };
                }
            }
        }

        for (index, block) in blocks.iter().enumerate() {
            let start_offset = blocks_writer.position();
            block.write(&mut blocks_writer)?;
            if let Some(page_size) = page_sizes.get(&index) {
                let written = blocks_writer.position() - start_offset;
                if written > *page_size {
                    return Err(Error::BadIndex);
                }
                blocks_writer.write_all(&vec![0; (page_size - written) as usize])?;
            }
            let end_offset = blocks_writer.position();

            blocks_index.count += 1;
            blocks_index.blocks.push(BomBlocksEntry {
                file_offset: BLOCK_DATA_FILE_OFFSET + start_offset as u32,
                length: (end_offset - start_offset) as _,
            });
        }

        let blocks_data = blocks_writer.into_inner();
        let vars_index_data = vars_index.to_vec()?;
        let mut blocks_index_data = blocks_index.to_vec()?;
        // The blocks index is followed by a free list, which Apple's BOM library reads. Like
        // bomutils, write two empty entries.
        blocks_index_data.extend(2u32.to_be_bytes());
        blocks_index_data.extend([0; 16]);

        // The vars index is small. We can put it after the header.
        const VARS_INDEX_OFFSET: u32 = 128;

        // The blocks index goes after the blocks data. We align on 64 byte boundary
        // because why not.
        let blocks_index_offset = BLOCK_DATA_FILE_OFFSET
            + blocks_data.len() as u32
            + (64 - blocks_data.len() % 64) as u32;

        let header = BomHeader {
            magic: *b"BOMStore",
            version: 1,
            number_of_blocks: blocks.len() as _,
            blocks_index_offset,
            blocks_index_length: blocks_index_data.len() as _,
            vars_index_offset: VARS_INDEX_OFFSET,
            vars_index_length: vars_index_data.len() as _,
        };

        // We have all the requisite parts. Time to write it.
        let mut writer = Cursor::new(Vec::<u8>::new());
        writer.iowrite_with(header, scroll::BE)?;

        // Pad to vars index.
        for _ in 0..VARS_INDEX_OFFSET - writer.position() as u32 {
            writer.write_all(b"\0")?;
        }

        writer.write_all(&vars_index_data)?;

        // Pad to blocks data.
        for _ in 0..BLOCK_DATA_FILE_OFFSET - writer.position() as u32 {
            writer.write_all(b"\0")?;
        }

        writer.write_all(&blocks_data)?;

        // Pad to blocks index.
        for _ in 0..blocks_index_offset - writer.position() as u32 {
            writer.write_all(b"\0")?;
        }

        writer.write_all(&blocks_index_data)?;

        Ok(writer.into_inner())
    }
}

#[cfg(test)]
mod tests {
    use {super::*, crate::ParsedBom};

    #[test]
    fn cksum_matches_posix_cksum() {
        // `printf '' | cksum` and `printf 'hello\n' | cksum`
        assert_eq!(crc32_data(b""), 4294967295);
        assert_eq!(crc32_data(b"hello\n"), 3015617425);
    }

    fn build(count: usize) -> Vec<BomPath> {
        let mut builder = BomBuilder::default();
        for i in 0..count {
            builder
                .add_file_from_data(format!("App.app/Contents/Resources/f{i:04}"), b"hello\n")
                .unwrap();
        }
        builder
            .add_file_from_data("App.app/Contents/MacOS/App", b"")
            .unwrap()
            .set_file_mode(0o100755);
        let data = builder.build_bom().unwrap();
        ParsedBom::parse(&data).unwrap().paths().unwrap()
    }

    #[test]
    fn built_paths_read_back() {
        let paths = build(3);
        let summary = paths
            .iter()
            .map(|path| (path.path(), path.symbolic_mode(), path.size(), path.crc32()))
            .collect::<Vec<_>>();
        assert_eq!(
            summary,
            [
                (".", "drwxr-xr-x".to_string(), 0, None),
                ("./App.app", "drwxr-xr-x".to_string(), 0, None),
                ("./App.app/Contents", "drwxr-xr-x".to_string(), 0, None),
                (
                    "./App.app/Contents/MacOS",
                    "drwxr-xr-x".to_string(),
                    0,
                    None
                ),
                (
                    "./App.app/Contents/Resources",
                    "drwxr-xr-x".to_string(),
                    0,
                    None
                ),
                (
                    "./App.app/Contents/MacOS/App",
                    "-rwxr-xr-x".to_string(),
                    0,
                    Some(4294967295)
                ),
                (
                    "./App.app/Contents/Resources/f0000",
                    "-rw-r--r--".to_string(),
                    6,
                    Some(3015617425)
                ),
                (
                    "./App.app/Contents/Resources/f0001",
                    "-rw-r--r--".to_string(),
                    6,
                    Some(3015617425)
                ),
                (
                    "./App.app/Contents/Resources/f0002",
                    "-rw-r--r--".to_string(),
                    6,
                    Some(3015617425)
                ),
            ]
        );
    }

    #[test]
    fn paths_pages_have_the_tree_block_size() {
        let mut builder = BomBuilder::default();
        builder.add_file_from_data("a/b", b"x").unwrap();
        let data = builder.build_bom().unwrap();
        let bom = ParsedBom::parse(&data).unwrap();
        for name in ["Paths", "HLIndex", "Size64"] {
            let tree = bom
                .block_as_tree(bom.find_variable(name).unwrap().block_index as _)
                .unwrap();
            let page = bom.block_data(tree.block_paths_index as _).unwrap();
            assert_eq!(page.len(), 4096, "{name}");
        }
    }

    #[test]
    fn file_records_have_apples_length() {
        let mut builder = BomBuilder::default();
        builder.add_file_from_data("a", b"x").unwrap();
        let data = builder.build_bom().unwrap();
        let bom = ParsedBom::parse(&data).unwrap();
        let lengths = (0..bom.blocks.count as usize)
            .filter_map(|i| {
                let block = bom.block_data(i).ok()?;
                (block.len() > 4 && block[0] == 1 && block[1] == 1).then_some(block.len())
            })
            .collect::<Vec<_>>();
        assert_eq!(lengths, [35]);
    }

    #[test]
    fn paths_beyond_one_block_read_back() {
        let paths = build(1500);
        assert_eq!(paths.len(), 1500 + 6);
        assert!(paths
            .iter()
            .any(|path| path.path() == "./App.app/Contents/Resources/f1499"));
    }
}
