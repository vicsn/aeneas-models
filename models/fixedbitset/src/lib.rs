//! Model of `fixedbitset` 0.5.7: a vector of booleans.
//!
//! The real crate packs the bits into blocks. What the blocks look like (`as_slice`) is not modeled.

#![forbid(unsafe_code)]

use std::ops::Index;

/// A set of the integers below a length.
pub struct FixedBitSet {
    bits: Vec<bool>,
}

impl FixedBitSet {
    /// An empty set of length zero.
    pub const fn new() -> Self {
        FixedBitSet { bits: Vec::new() }
    }

    /// Grows the length to `bits`. The new bits are clear. Does nothing if the set is longer.
    pub fn grow(&mut self, bits: usize) {
        if bits > self.bits.len() {
            self.bits.resize(bits, false);
        }
    }

    /// The length, which counts the bits that are not set too.
    pub fn len(&self) -> usize {
        self.bits.len()
    }

    /// Whether `bit` is set. Bits past the length are not.
    pub fn contains(&self, bit: usize) -> bool {
        bit < self.bits.len() && self.bits[bit]
    }

    /// Clears every bit.
    pub fn clear(&mut self) {
        let mut i = 0;
        while i < self.bits.len() {
            self.bits[i] = false;
            i += 1;
        }
    }

    /// Sets `bit` to `enabled`.
    ///
    /// Panics if `bit` is past the length.
    pub fn set(&mut self, bit: usize, enabled: bool) {
        assert!(bit < self.bits.len());
        self.bits[bit] = enabled;
    }
}

impl Index<usize> for FixedBitSet {
    type Output = bool;

    fn index(&self, bit: usize) -> &bool {
        if self.contains(bit) {
            &true
        } else {
            &false
        }
    }
}
