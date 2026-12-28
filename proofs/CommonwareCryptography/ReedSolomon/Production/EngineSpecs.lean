module
public import CommonwareCryptography.ReedSolomon.Production.Ifft
public import CommonwareCryptography.ReedSolomon.Production.FormalDerivative

/-! # What the `Scalar` engine and `ShardsRefMut` do to the lanes

For every operation of production: it returns, it keeps the dimensions of the view (`Upd`), its
last component gives back the reborrowed view (`Back`), and on every lane it does exactly what the
model's operation of the same name does (`Refines`). This file gathers the theorems, all proved:

- `Steps.lean`: `element_eq`, `mul_eq`, `mulU_val`, `elemU_zero`, and equations for iterators and
  arithmetic.
- `Chunks.lean`: `xor.lanes`, `mul_add.lanes`, `mul.lanes`, `fill_zero.lanes`.
- `Views.lean`: `new.lanes`, `len_eq`, and the borrows of one, two and four shards as writes of
  whole shards (`put`).
- `ViewOps.lean`: `index_mut.lanes`, `index_mut_mul.lanes`, `index_mut_clear.lanes`,
  `zero_range.lanes`, `zero_from.lanes`, `copy_within.lanes`.
- `XorWithin.lean`: `xor_within.lanes`.
- `Butterflies.lean`: the two-layer butterflies, `fft_quad_ok` and `ifft_quad_ok`.
- `Fft.lean`, `Ifft.lean`: `fft.lanes`, `fft_skew_end.lanes`, `ifft.lanes`, `ifft_skew_end.lanes`.
- `FormalDerivative.lean`: `formal_derivative.lanes`.

Checked; nothing here is trusted. -/
