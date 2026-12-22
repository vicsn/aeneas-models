import CommonwareCryptographyBlake3.ChunkRegs

/-! # One compression over registers, for a chunk

The compression from loaded registers, the same compression as `HashSingleChunkBlocksRootOp`
writes it out, and the store of the result, as equations. Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

namespace ChunkRows
open ChunkFold ChunkRegs

/-- The last row of the state: counter, length and flags. -/
noncomputable def row3 (ctr : U64) (len flags : U32) : Array U32 4#usize :=
  Array.make 4#usize [UScalar.cast .U32 ctr, UScalar.cast .U32 (ctrHi ctr), len, flags]

theorem IV_lo : (lo compress.IV).val =
    [0x6a09e667#u32, 0xbb67ae85#u32, 0x3c6ef372#u32, 0xa54ff53a#u32] := by
  simp [compress.IV]

theorem block_eq (cv0 cv1 iv0 : Array U32 4#usize) (b : Array U8 64#usize) (ctr : U64) (len flags : U32) :
    compress.compress_block_u32x4 SI () cv0 cv1 iv0 b ctr len flags =
      compress.compress_block_u32x4_r3 SI () cv0 cv1 iv0 (ld (b.val.slice 0 16)) (ld (b.val.slice 16 32))
        (ld (b.val.slice 32 48)) (ld (b.val.slice 48 64)) (row3 ctr len flags) := by
  unfold compress.compress_block_u32x4 compress.compress_block_u32x4_vecs
  rw [load_arr b 0#usize 16#usize (by simp) (by simp)]
  rw [load_arr b 16#usize 32#usize (by simp) (by simp)]
  rw [load_arr b 32#usize 48#usize (by simp) (by simp)]
  rw [load_arr b 48#usize 64#usize (by simp) (by simp)]
  simp only [lift, Std.bind_ok, shr_eq, load_make]
  rfl

/-- One compression of the block `b`, which holds the bytes `l`. -/
theorem r3_eq (hr : CompressRows) (cv : Key) (iv0 : Array U32 4#usize) (b : Array U8 64#usize) (l : List U8)
    (ctr : U64) (len flags : U32) (hiv : iv0 = lo compress.IV) (hp : Padded b l) (hl : len.val = l.length) :
    compress.compress_block_u32x4_r3 SI () (lo cv) (hi cv) iv0 (ld (b.val.slice 0 16)) (ld (b.val.slice 16 32))
        (ld (b.val.slice 32 48)) (ld (b.val.slice 48 64)) (row3 ctr len flags) =
      ok (lo (compressV cv l ctr flags), hi (compressV cv l ctr flags)) := by
  obtain ⟨o0, o1, h1, h2⟩ := hr cv (lo cv) (hi cv) iv0 b l ctr len flags (by simp) (hiv ▸ IV_lo) hp hl
  rw [← block_eq, h1]
  have h0 : o0 = lo (compressV cv l ctr flags) := array_ext (by
    rw [lo_val, ← h2, List.take_left' (by simp)])
  have h1 : o1 = hi (compressV cv l ctr flags) := array_ext (by
    rw [hi_val, ← h2, List.drop_left' (by simp)])
  rw [h0, h1]

theorem wordsBytes_append (a b : List U32) : wordsBytes (a ++ b) = wordsBytes a ++ wordsBytes b := by
  simp [wordsBytes]

theorem wordsBytes_length (a : List U32) : (wordsBytes a).length = 4 * a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [wordsBytes, List.flatMap_cons, List.length_append, List.length_cons] at *; rw [ih]; simp; omega

/-- The store of two registers as the bytes of a chaining value. -/
theorem store_eq (hb : BytesSpec) (cv : Key) :
    (do
      let out := Array.repeat 32#usize 0#u8
      let (s3, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
          { start := 0#usize, «end» := 16#usize }
      let s4 ← storeLe () (lo cv) s3
      let out1 := index_mut_back s4
      let (s5, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out1
          { start := 16#usize, «end» := 32#usize }
      let s6 ← storeLe () (hi cv) s5
      ok (index_mut_back1 s6)) = ok (bytesV cv) := by
  apply eq_ok
  simp only []
  step as ⟨s3, back, h3, hl3, hb3⟩
  obtain ⟨s4, h4, hv4⟩ : ∃ s', storeLe () (lo cv) s3 = ok s' ∧ s'.val = wordsBytes (lo cv).val := hb.store (lo cv) s3 (by simpa [Slice.length] using hl3)
  rw [h4, Std.bind_ok]
  step as ⟨s5, back1, h5, hl5, hb5⟩
  obtain ⟨s6, h6, hv6⟩ : ∃ s', storeLe () (hi cv) s5 = ok s' ∧ s'.val = wordsBytes (hi cv).val := hb.store (hi cv) s5 (by simpa [Slice.length] using hl5)
  rw [h6, Std.bind_ok]
  simp only [WP.spec_ok]
  apply array_ext
  have hl4 : (wordsBytes (lo cv).val).length = 16 := by simp [wordsBytes_length]
  have hl6 : (wordsBytes (hi cv).val).length = 16 := by simp [wordsBytes_length]
  rw [hb5, hb3, hv4, hv6, hb.val]
  conv_rhs => rw [← List.take_append_drop 4 cv.val, wordsBytes_append, ← lo_val, ← hi_val]
  exact setSlice_halves 16 _ _ _ (by simp) hl4 hl6

end ChunkRows
end Blake3
