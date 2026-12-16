//! `src/cast.rs`. The crate implements the conversions with macros that compare
//! `size_of` of the two types; the model writes out each instance with that comparison
//! evaluated.

/// A value that can be converted to a primitive integer, if it fits.
pub trait ToPrimitive {
    /// The value as an `i64`, if it fits.
    fn to_i64(&self) -> Option<i64>;

    /// The value as a `u64`, if it fits.
    fn to_u64(&self) -> Option<u64>;

    /// The value as a `u32`, if it fits.
    fn to_u32(&self) -> Option<u32> {
        match Self::to_u64(self) {
            Some(n) => n.to_u32(),
            None => None,
        }
    }

    /// The value as a `usize`, if it fits.
    fn to_usize(&self) -> Option<usize> {
        match Self::to_u64(self) {
            Some(n) => n.to_usize(),
            None => None,
        }
    }
}

/// `impl_to_primitive_uint!(u32)`.
impl ToPrimitive for u32 {
    fn to_i64(&self) -> Option<i64> {
        // size_of::<u32>() < size_of::<i64>()
        Some(*self as i64)
    }

    fn to_u64(&self) -> Option<u64> {
        // size_of::<u32>() <= size_of::<u64>()
        Some(*self as u64)
    }

    fn to_u32(&self) -> Option<u32> {
        // size_of::<u32>() <= size_of::<u32>()
        Some(*self)
    }

    fn to_usize(&self) -> Option<usize> {
        // size_of::<u32>() <= size_of::<usize>() on the 64-bit targets the model assumes.
        Some(*self as usize)
    }
}

/// `impl_to_primitive_uint!(u64)`.
impl ToPrimitive for u64 {
    fn to_i64(&self) -> Option<i64> {
        if *self <= i64::MAX as u64 {
            Some(*self as i64)
        } else {
            None
        }
    }

    fn to_u64(&self) -> Option<u64> {
        Some(*self)
    }

    fn to_u32(&self) -> Option<u32> {
        if *self <= u32::MAX as u64 {
            Some(*self as u32)
        } else {
            None
        }
    }

    fn to_usize(&self) -> Option<usize> {
        // size_of::<u64>() <= size_of::<usize>() on the 64-bit targets the model assumes.
        Some(*self as usize)
    }
}
