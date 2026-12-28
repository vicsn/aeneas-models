use crate::{panic_advance, Bytes, BytesMut, TryGetError};

/// `src/buf/buf_impl.rs`: a cursor over bytes, with the methods the model supports. The default
/// methods follow the crate.
pub trait Buf {
    /// The number of bytes between the position and the end.
    fn remaining(&self) -> usize;

    /// The bytes from the position on, possibly fewer than `remaining`.
    fn chunk(&self) -> &[u8];

    /// Moves the position `cnt` bytes forward.
    fn advance(&mut self, cnt: usize);

    // The default methods call the methods of `Self` directly, where the crate's `self.f()`
    // resolves to the impl for `&mut Self`, which forwards to `Self`.

    /// Whether bytes remain.
    fn has_remaining(&self) -> bool {
        Self::remaining(self) > 0
    }

    /// Reads one byte; panics if none remains.
    fn get_u8(&mut self) -> u8 {
        if Self::remaining(self) < 1 {
            panic_advance(&TryGetError {
                requested: 1,
                available: 0,
            })
        }
        let ret = Self::chunk(self)[0];
        Self::advance(self, 1);
        ret
    }

    /// Copies bytes from `self` into `dst`; panics if fewer than `dst.len()` bytes remain.
    fn copy_to_slice(&mut self, mut dst: &mut [u8]) {
        if Self::remaining(self) < dst.len() {
            panic_advance(&TryGetError {
                requested: dst.len(),
                available: Self::remaining(self),
            });
        }
        while !dst.is_empty() {
            let src = Self::chunk(self);
            let cnt = core::cmp::min(src.len(), dst.len());
            dst[..cnt].copy_from_slice(&src[..cnt]);
            dst = &mut dst[cnt..];
            Self::advance(self, cnt);
        }
    }

    /// Reads `len` bytes; panics if fewer remain. The crate runs `put(self.take(len))` on a
    /// `BytesMut`; this is that loop with `Take` inlined: `Take::remaining` is
    /// `min(self.remaining(), limit)` and `Take::chunk` cuts the chunk at the limit.
    fn copy_to_bytes(&mut self, len: usize) -> Bytes {
        if Self::remaining(self) < len {
            panic_advance(&TryGetError {
                requested: len,
                available: Self::remaining(self),
            });
        }

        let mut ret = BytesMut::with_capacity(len);
        let mut limit = len;
        while core::cmp::min(Self::remaining(self), limit) > 0 {
            let chunk = Self::chunk(self);
            let end = core::cmp::min(chunk.len(), limit);
            let s = &chunk[..end];
            let l = s.len();
            ret.extend_from_slice(s);
            Self::advance(self, l);
            limit -= l;
        }
        ret.freeze()
    }
}

impl<T: Buf + ?Sized> Buf for &mut T {
    fn remaining(&self) -> usize {
        (**self).remaining()
    }

    fn chunk(&self) -> &[u8] {
        (**self).chunk()
    }

    fn advance(&mut self, cnt: usize) {
        (**self).advance(cnt)
    }

    fn has_remaining(&self) -> bool {
        (**self).has_remaining()
    }

    fn get_u8(&mut self) -> u8 {
        (**self).get_u8()
    }

    fn copy_to_slice(&mut self, dst: &mut [u8]) {
        (**self).copy_to_slice(dst)
    }

    fn copy_to_bytes(&mut self, len: usize) -> Bytes {
        (**self).copy_to_bytes(len)
    }
}

impl Buf for &[u8] {
    fn remaining(&self) -> usize {
        self.len()
    }

    fn chunk(&self) -> &[u8] {
        self
    }

    fn advance(&mut self, cnt: usize) {
        if self.len() < cnt {
            panic_advance(&TryGetError {
                requested: cnt,
                available: self.len(),
            });
        }

        *self = &self[cnt..];
    }
}

impl Buf for Bytes {
    fn remaining(&self) -> usize {
        self.len()
    }

    fn chunk(&self) -> &[u8] {
        &self.data
    }

    fn advance(&mut self, cnt: usize) {
        if self.data.len() < cnt {
            panic_advance(&TryGetError {
                requested: cnt,
                available: self.data.len(),
            });
        }
        self.data = self.data[cnt..].to_vec();
    }
}
