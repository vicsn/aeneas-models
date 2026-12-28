use crate::buf::BufMut;
use crate::Bytes;

/// `src/bytes_mut.rs`: a growable byte buffer, modeled by its contents. The capacity is not
/// modeled: the crate grows the buffer as needed.
#[derive(Clone, PartialEq, Eq, Default)]
pub struct BytesMut {
    data: Vec<u8>,
}

impl BytesMut {
    /// An empty buffer.
    pub fn with_capacity(capacity: usize) -> BytesMut {
        BytesMut { data: Vec::with_capacity(capacity) }
    }

    /// An empty buffer.
    pub fn new() -> BytesMut {
        BytesMut { data: Vec::new() }
    }

    /// The number of bytes.
    pub fn len(&self) -> usize {
        self.data.len()
    }

    /// Whether the buffer holds no bytes.
    pub fn is_empty(&self) -> bool {
        self.data.len() == 0
    }

    /// The contents, as an immutable buffer.
    pub fn freeze(self) -> Bytes {
        Bytes { data: self.data }
    }

    /// Appends `extend`.
    pub fn extend_from_slice(&mut self, extend: &[u8]) {
        self.data.extend_from_slice(extend)
    }
}

impl core::ops::Deref for BytesMut {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.data
    }
}

impl AsRef<[u8]> for BytesMut {
    fn as_ref(&self) -> &[u8] {
        &self.data
    }
}

impl BufMut for BytesMut {
    fn remaining_mut(&self) -> usize {
        isize::MAX as usize - self.data.len()
    }

    fn put_slice(&mut self, src: &[u8]) {
        self.extend_from_slice(src);
    }

    fn put_bytes(&mut self, val: u8, cnt: usize) {
        if isize::MAX as usize - self.data.len() < cnt {
            panic!("put_bytes out of bounds");
        }
        self.data.resize(self.data.len() + cnt, val);
    }
}
