use super::OleanError;
use crate::Literal;

pub const TAG_MAX_CTOR: u8 = 243;
pub const TAG_ARRAY: u8 = 246;
pub const TAG_SCALAR_ARRAY: u8 = 248;
pub const TAG_STRING: u8 = 249;
pub const TAG_MPZ: u8 = 250;

/// 8-byte Lean object header: `m_rc: i32`, `m_cs_sz: u16`, `m_other: u8`, `m_tag: u8`.
#[derive(Copy, Clone, Debug)]
pub struct ObjHeader {
    pub cs_sz: u16,
    pub other: u8,
    pub tag: u8,
}

/// Zero-copy view into a memory-mapped Lean 4 `.olean` compacted region.
#[derive(Copy, Clone, Debug)]
pub struct Region<'a> {
    pub bytes: &'a [u8],
    pub base_addr: u64,
}

impl<'a> Region<'a> {
    /// Construct a region view over `bytes` relocated at `base_addr`.
    #[inline]
    #[must_use]
    pub const fn new(bytes: &'a [u8], base_addr: u64) -> Self {
        Self { bytes, base_addr }
    }

    /// Return `true` if `ptr` encodes an immediate Lean scalar (LSB set).
    #[inline]
    #[must_use]
    pub const fn is_scalar(ptr: u64) -> bool {
        (ptr & 1) == 1
    }

    /// Unbox an immediate Lean scalar pointer (`ptr >> 1`).
    #[inline]
    #[must_use]
    pub const fn unbox(ptr: u64) -> u64 {
        ptr >> 1
    }

    /// Translate a relocated `.olean` heap pointer into a byte offset inside `self.bytes`.
    #[inline]
    pub fn ptr_to_offset(&self, ptr: u64) -> Result<usize, OleanError> {
        if Self::is_scalar(ptr) {
            return Err(OleanError::UnexpectedScalar {
                expected: "heap object pointer",
                value: Self::unbox(ptr),
            });
        }
        ptr.checked_sub(self.base_addr)
            .map(|rel| rel as usize)
            .filter(|off| off.saturating_add(8) <= self.bytes.len())
            .ok_or(OleanError::PointerOutOfBounds {
                ptr,
                base: self.base_addr,
                len: self.bytes.len(),
            })
    }

    #[inline]
    fn read_bytes<const N: usize>(&self, off: usize) -> Result<[u8; N], OleanError> {
        let end = off.checked_add(N).ok_or(OleanError::OffsetOutOfBounds {
            offset: off,
            needed: N,
            len: self.bytes.len(),
        })?;
        let slice = self
            .bytes
            .get(off..end)
            .ok_or(OleanError::OffsetOutOfBounds {
                offset: off,
                needed: N,
                len: self.bytes.len(),
            })?;
        Ok(slice.try_into().unwrap())
    }

    #[inline]
    pub fn read_u8(&self, off: usize) -> Result<u8, OleanError> {
        self.read_bytes::<1>(off).map(|b| b[0])
    }

    #[inline]
    pub fn read_u16(&self, off: usize) -> Result<u16, OleanError> {
        self.read_bytes::<2>(off).map(u16::from_le_bytes)
    }

    #[inline]
    pub fn read_u32(&self, off: usize) -> Result<u32, OleanError> {
        self.read_bytes::<4>(off).map(u32::from_le_bytes)
    }

    #[inline]
    pub fn read_i32(&self, off: usize) -> Result<i32, OleanError> {
        self.read_bytes::<4>(off).map(i32::from_le_bytes)
    }

    #[inline]
    pub fn read_u64(&self, off: usize) -> Result<u64, OleanError> {
        self.read_bytes::<8>(off).map(u64::from_le_bytes)
    }

    #[inline]
    pub fn header_at(&self, off: usize) -> Result<ObjHeader, OleanError> {
        let s = self.read_bytes::<8>(off)?;
        Ok(ObjHeader {
            cs_sz: u16::from_le_bytes([s[4], s[5]]),
            other: s[6],
            tag: s[7],
        })
    }

    /// Read a constructor header at `off`, validating `tag <= 243` and `num_objs >= min_fields`.
    #[inline]
    pub fn ctor_at(&self, off: usize, min_fields: usize) -> Result<ObjHeader, OleanError> {
        let hdr = self.header_at(off)?;
        if hdr.tag > TAG_MAX_CTOR {
            return Err(OleanError::UnexpectedTag {
                offset: off,
                expected: "constructor (tag <= 243)",
                actual: hdr.tag,
            });
        }
        let n = hdr.other as usize;
        if n < min_fields {
            return Err(OleanError::TooFewFields {
                offset: off,
                needed: min_fields,
                actual: n,
            });
        }
        let needed = 8 + n * 8;
        if off.saturating_add(needed) > self.bytes.len() {
            return Err(OleanError::OffsetOutOfBounds {
                offset: off,
                needed,
                len: self.bytes.len(),
            });
        }
        Ok(hdr)
    }

    /// Read object field `idx` of a constructor located at `off`.
    #[inline]
    pub fn ctor_field(&self, off: usize, idx: usize) -> Result<u64, OleanError> {
        self.read_u64(off + 8 + idx * 8)
    }

    /// Read a scalar byte at `byte_idx` after the `num_objs` pointer fields of a constructor.
    #[inline]
    pub fn ctor_scalar_u8(
        &self,
        off: usize,
        num_objs: u8,
        byte_idx: usize,
    ) -> Result<u8, OleanError> {
        self.read_u8(off + 8 + (num_objs as usize) * 8 + byte_idx)
    }

    /// Read a scalar `u32` at `byte_idx` after the `num_objs` pointer fields of a constructor.
    #[inline]
    pub fn ctor_scalar_u32(
        &self,
        off: usize,
        num_objs: u8,
        byte_idx: usize,
    ) -> Result<u32, OleanError> {
        self.read_u32(off + 8 + (num_objs as usize) * 8 + byte_idx)
    }

    /// Read a `LeanArray` (tag 246) as a zero-copy iterator of `u64` pointers.
    #[inline]
    pub fn array_iter(&self, ptr: u64) -> Result<ArrayIter<'a>, OleanError> {
        let off = self.ptr_to_offset(ptr)?;
        let hdr = self.header_at(off)?;
        if hdr.tag != TAG_ARRAY {
            return Err(OleanError::UnexpectedTag {
                offset: off,
                expected: "LeanArray (246)",
                actual: hdr.tag,
            });
        }
        let size = self.read_u64(off + 8)? as usize;
        let data_start = off + 24;
        let data_bytes = size.checked_mul(8).ok_or(OleanError::OffsetOutOfBounds {
            offset: data_start,
            needed: usize::MAX,
            len: self.bytes.len(),
        })?;
        let slice = data_start
            .checked_add(data_bytes)
            .and_then(|end| self.bytes.get(data_start..end))
            .ok_or(OleanError::OffsetOutOfBounds {
                offset: data_start,
                needed: data_bytes,
                len: self.bytes.len(),
            })?;
        Ok(ArrayIter {
            bytes: slice,
            pos: 0,
            len: size,
        })
    }

    /// Read a `LeanString` (tag 249) as a zero-copy `&'a str` (excluding trailing NUL).
    #[inline]
    pub fn read_str(&self, ptr: u64) -> Result<&'a str, OleanError> {
        let off = self.ptr_to_offset(ptr)?;
        let hdr = self.header_at(off)?;
        if hdr.tag != TAG_STRING {
            return Err(OleanError::UnexpectedTag {
                offset: off,
                expected: "LeanString (249)",
                actual: hdr.tag,
            });
        }
        // Header (8) + m_size (8) + m_capacity (8) + m_length (8) = 32 bytes.
        let str_len = (self.read_u64(off + 8)? as usize).saturating_sub(1);
        let start = off + 32;
        let raw = start
            .checked_add(str_len)
            .and_then(|end| self.bytes.get(start..end))
            .ok_or(OleanError::OffsetOutOfBounds {
                offset: start,
                needed: str_len,
                len: self.bytes.len(),
            })?;
        std::str::from_utf8(raw).map_err(|source| OleanError::InvalidUtf8 {
            offset: off,
            source,
        })
    }

    /// Validate a `LeanMPZ` (tag 250) object and return `(is_neg, num_limbs, limbs_offset)`.
    #[inline]
    fn read_mpz_meta(&self, ptr: u64) -> Result<(bool, usize, usize), OleanError> {
        let off = self.ptr_to_offset(ptr)?;
        let hdr = self.header_at(off)?;
        if hdr.tag != TAG_MPZ {
            return Err(OleanError::UnexpectedTag {
                offset: off,
                expected: "LeanMPZ (250)",
                actual: hdr.tag,
            });
        }
        // GNU GMP mpz_t inside lean_mpz_object: +8 _mp_alloc, +12 _mp_size, +16 _mp_d.
        let mp_size = self.read_i32(off + 12)?;
        let n = mp_size.unsigned_abs() as usize;
        let limbs_off = if n == 0 {
            0
        } else {
            self.ptr_to_offset(self.read_u64(off + 16)?)?
        };
        Ok((mp_size < 0, n, limbs_off))
    }

    /// Read a `Nat` (scalar or `LeanMPZ` tag 250) as `u64`, saturating to `u64::MAX` if huge.
    #[inline]
    pub fn read_nat_u64(&self, ptr: u64) -> Result<u64, OleanError> {
        if Self::is_scalar(ptr) {
            return Ok(Self::unbox(ptr));
        }
        let (_, n, limbs_off) = self.read_mpz_meta(ptr)?;
        match n {
            0 => Ok(0),
            1 => self.read_u64(limbs_off),
            _ => Ok(u64::MAX),
        }
    }

    /// Read a `Nat` (scalar or `LeanMPZ` tag 250) into [`Literal`].
    pub fn read_nat_literal(&self, ptr: u64) -> Result<Literal, OleanError> {
        if Self::is_scalar(ptr) {
            return Ok(Literal::Nat(u128::from(Self::unbox(ptr))));
        }
        let (neg, n, limbs_off) = self.read_mpz_meta(ptr)?;
        if n == 0 {
            return Ok(Literal::Nat(0));
        }
        if !neg && n == 1 {
            return Ok(Literal::Nat(u128::from(self.read_u64(limbs_off)?)));
        }
        if !neg && n == 2 {
            let lo = u128::from(self.read_u64(limbs_off)?);
            let hi = u128::from(self.read_u64(limbs_off + 8)?);
            return Ok(Literal::Nat(lo | (hi << 64)));
        }

        let mut limbs = Vec::with_capacity(n);
        for i in 0..n {
            limbs.push(self.read_u64(limbs_off + i * 8)?);
        }
        Ok(Literal::BigNat(limbs_to_decimal(&mut limbs, neg)))
    }

    /// Iterate over a Lean `List` (`scalar 0` = nil, `ctor tag 1` = cons(head, tail)).
    #[inline]
    #[must_use]
    pub fn list_iter(&self, ptr: u64) -> ListIter<'a> {
        ListIter {
            region: *self,
            cur: ptr,
        }
    }
}

/// Zero-copy iterator over `u64` pointer elements of a `LeanArray`.
#[derive(Clone, Debug)]
pub struct ArrayIter<'a> {
    bytes: &'a [u8],
    pos: usize,
    len: usize,
}

impl ArrayIter<'_> {
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    #[must_use]
    pub fn get(&self, idx: usize) -> Option<u64> {
        if idx >= self.len {
            return None;
        }
        let o = idx * 8;
        Some(u64::from_le_bytes(self.bytes[o..o + 8].try_into().unwrap()))
    }
}

impl Iterator for ArrayIter<'_> {
    type Item = u64;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let item = self.get(self.pos)?;
        self.pos += 1;
        Some(item)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.len - self.pos;
        (rem, Some(rem))
    }
}

impl ExactSizeIterator for ArrayIter<'_> {}

/// Zero-copy iterator over a Lean `List`.
#[derive(Debug)]
pub struct ListIter<'a> {
    region: Region<'a>,
    cur: u64,
}

impl ListIter<'_> {
    #[inline]
    fn next_item(&mut self) -> Result<Option<u64>, OleanError> {
        if Region::is_scalar(self.cur) {
            return Ok(None);
        }
        let off = self.region.ptr_to_offset(self.cur)?;
        let hdr = self.region.ctor_at(off, 2)?;
        if hdr.tag != 1 {
            return Err(OleanError::UnexpectedTag {
                offset: off,
                expected: "List.cons (1)",
                actual: hdr.tag,
            });
        }
        let head = self.region.ctor_field(off, 0)?;
        self.cur = self.region.ctor_field(off, 1)?;
        Ok(Some(head))
    }
}

impl Iterator for ListIter<'_> {
    type Item = Result<u64, OleanError>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self.next_item() {
            Ok(Some(v)) => Some(Ok(v)),
            Ok(None) => None,
            Err(e) => {
                self.cur = 1;
                Some(Err(e))
            }
        }
    }
}

/// Convert little-endian 64-bit limbs into an exact base-10 string.
pub(crate) fn limbs_to_decimal(limbs: &mut Vec<u64>, neg: bool) -> String {
    const RADIX: u128 = 10_000_000_000_000_000_000; // 10^19
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        return "0".to_string();
    }
    let mut chunks: Vec<u64> = Vec::new();
    while !limbs.is_empty() {
        let mut rem: u128 = 0;
        for limb in limbs.iter_mut().rev() {
            let cur = (rem << 64) | u128::from(*limb);
            *limb = (cur / RADIX) as u64;
            rem = cur % RADIX;
        }
        chunks.push(rem as u64);
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
    }
    let mut out = String::with_capacity(chunks.len() * 19 + usize::from(neg));
    if neg {
        out.push('-');
    }
    if let Some(&top) = chunks.last() {
        use std::fmt::Write;
        let _ = write!(&mut out, "{top}");
        for &c in chunks[..chunks.len() - 1].iter().rev() {
            let _ = write!(&mut out, "{c:019}");
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn limbs_to_decimal_2_pow_128_and_edges() {
        assert_eq!(
            limbs_to_decimal(&mut vec![0, 0, 1], false),
            "340282366920938463463374607431768211456"
        );
        assert_eq!(limbs_to_decimal(&mut vec![0, 0], true), "0");
        assert_eq!(limbs_to_decimal(&mut vec![42], true), "-42");
    }
}
