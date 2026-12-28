/// `src/buf/buf_mut.rs`: a buffer that bytes can be written to, with the methods the model
/// supports. The crate writes through `chunk_mut`, an uninitialized slice; the model has
/// no such slice and implements each method directly.
pub trait BufMut {
    /// The number of bytes that can still be written.
    fn remaining_mut(&self) -> usize;

    /// Appends `src`; panics if fewer than `src.len()` bytes can be written.
    fn put_slice(&mut self, src: &[u8]);

    /// Appends `n`.
    fn put_u8(&mut self, n: u8) {
        Self::put_slice(self, &[n])
    }

    /// Appends `cnt` copies of `val`.
    fn put_bytes(&mut self, val: u8, cnt: usize) {
        if Self::remaining_mut(self) < cnt {
            panic!("put_bytes out of bounds");
        }
        let mut i = 0;
        while i < cnt {
            Self::put_u8(self, val);
            i += 1;
        }
    }
}

impl<T: BufMut + ?Sized> BufMut for &mut T {
    fn remaining_mut(&self) -> usize {
        (**self).remaining_mut()
    }

    fn put_slice(&mut self, src: &[u8]) {
        (**self).put_slice(src)
    }

    fn put_u8(&mut self, n: u8) {
        (**self).put_u8(n)
    }

    fn put_bytes(&mut self, val: u8, cnt: usize) {
        (**self).put_bytes(val, cnt)
    }
}

impl BufMut for Vec<u8> {
    fn remaining_mut(&self) -> usize {
        isize::MAX as usize - self.len()
    }

    fn put_slice(&mut self, src: &[u8]) {
        self.extend_from_slice(src);
    }

    fn put_bytes(&mut self, val: u8, cnt: usize) {
        if isize::MAX as usize - self.len() < cnt {
            panic!("put_bytes out of bounds");
        }
        self.resize(self.len() + cnt, val);
    }
}


