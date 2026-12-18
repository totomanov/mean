use super::OleanError;

/// Parsed header of a Lean 4 `.olean` file (supports format v2 / Lean 4.35 and v4 / Lean 4.37).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OleanHeader {
    pub version: u8,
    pub lean_version: String,
    pub githash: String,
    pub base_addr: u64,
    pub root_offset: usize,
}

const MAGIC: &[u8; 5] = b"olean";
const HEADER_LEN_V2: usize = 96;
const HEADER_LEN_V4: usize = 104;

fn read_cstr_lossy(slice: &[u8]) -> String {
    let end = slice.iter().position(|&b| b == 0).unwrap_or(slice.len());
    String::from_utf8_lossy(&slice[..end]).into_owned()
}

/// Parse and validate a Lean 4 `.olean` header from raw file bytes.
pub fn parse_header(bytes: &[u8]) -> Result<OleanHeader, OleanError> {
    if bytes.len() < HEADER_LEN_V2 {
        return Err(OleanError::FileTooSmall { len: bytes.len() });
    }
    if bytes.len() > u32::MAX as usize {
        return Err(OleanError::FileTooLarge { len: bytes.len() });
    }
    if &bytes[0..5] != MAGIC {
        return Err(OleanError::InvalidMagic);
    }

    let version = bytes[5];
    let lean_version = read_cstr_lossy(&bytes[7..40]);
    let githash = read_cstr_lossy(&bytes[40..80]);
    let base_addr = u64::from_le_bytes(bytes[80..88].try_into().unwrap());

    let root_ptr = match version {
        2 => u64::from_le_bytes(bytes[88..96].try_into().unwrap()),
        4 => {
            if bytes.len() < HEADER_LEN_V4 {
                return Err(OleanError::FileTooSmall { len: bytes.len() });
            }
            // bytes[88..96] is compacted region_size; bytes[96..104] is root_ptr.
            u64::from_le_bytes(bytes[96..104].try_into().unwrap())
        }
        other => return Err(OleanError::UnsupportedVersion { version: other }),
    };

    let root_offset = root_ptr
        .checked_sub(base_addr)
        .map(|rel| rel as usize)
        .filter(|off| off.saturating_add(8) <= bytes.len())
        .ok_or(OleanError::PointerOutOfBounds {
            ptr: root_ptr,
            base: base_addr,
            len: bytes.len(),
        })?;

    Ok(OleanHeader {
        version,
        lean_version,
        githash,
        base_addr,
        root_offset,
    })
}
