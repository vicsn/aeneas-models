/// `src/bytes.rs`: an immutable byte buffer. The model holds its contents; the crate shares them
/// between clones through a reference count, which is not observable.
#[derive(Clone, PartialEq, Eq, Default)]
pub struct Bytes {
    pub(crate) data: Vec<u8>,
}

impl Bytes {
    /// A buffer that holds a copy of `data`.
    pub fn copy_from_slice(data: &[u8]) -> Self {
        Bytes { data: data.to_vec() }
    }

    /// The number of bytes.
    pub fn len(&self) -> usize {
        self.data.len()
    }

    /// Whether the buffer holds no bytes.
    pub fn is_empty(&self) -> bool {
        self.data.len() == 0
    }
}

impl core::ops::Deref for Bytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.data
    }
}

impl AsRef<[u8]> for Bytes {
    fn as_ref(&self) -> &[u8] {
        &self.data
    }
}

impl From<Vec<u8>> for Bytes {
    fn from(vec: Vec<u8>) -> Bytes {
        Bytes { data: vec }
    }
}
