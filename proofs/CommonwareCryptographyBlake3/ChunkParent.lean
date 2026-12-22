import CommonwareCryptographyBlake3.ChunkOutput

/-! # Production's functions that merge two subtrees

`tree.parent_cv`, `tree.parent_output`, `simd.compress_parent_one_u32x4` and
`hazmat.merge_subtrees_root` compress the block of the two chaining values, as the model's `parent`
does. Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

namespace ChunkParent
open ChunkFold ChunkRegs ChunkRows ChunkSingle ChunkOutput

/-- The two chaining values written into a block. -/
theorem join (l r : Cv) (b b1 b2 : Array U8 64#usize) (s1 s2 : Slice U8) (h1 : s1 = l.to_slice)
    (h2 : s2 = r.to_slice) (hb1 : b1.val = b.val.setSlice! (0#usize : Usize).val s1.val)
    (hb2 : b2.val = b1.val.setSlice! (32#usize : Usize).val s2.val) : b2.val = l.val ++ r.val := by
  rw [hb2, hb1, h1, h2, Array.val_to_slice, Array.val_to_slice]
  exact setSlice_halves 32 _ _ _ (by simp) (by simp) (by simp)

theorem padded (b : Array U8 64#usize) : Padded b b.val := ⟨by simp, by simp⟩

theorem one_eq (hb : BytesSpec) (hr : CompressRows) (key : Key) (key0 key1 iv0 : Array U32 4#usize)
    (b : Array U8 64#usize) (fl : U32) (hk : key0.val ++ key1.val = key.val) (hiv : iv0 = lo compress.IV) :
    simd.compress_parent_one_u32x4 SI () key0 key1 iv0 b fl =
      ok (bytesV (compressV key b.val 0#u64 fl)) := by
  have h0 : key0 = lo key := array_ext (by rw [lo_val, ← hk, List.take_left' (by simp)])
  have h1 : key1 = hi key := array_ext (by rw [hi_val, ← hk, List.drop_left' (by simp)])
  subst h0 h1
  unfold simd.compress_parent_one_u32x4
  rw [block_eq, r3_eq hr key iv0 b b.val _ _ _ hiv (padded b) (by simp)]
  simp only [Std.bind_ok, uncurry_apply_pair]
  exact store_eq hb _

/-- The operation on one block that `tree.parent_cv` and `hazmat.merge_subtrees_root` dispatch. -/
theorem op_eq (hb : BytesSpec) (hr : CompressRows) (key : Key) (b : Array U8 64#usize) (fl : U32) :
    commonware_simd.dispatch.dispatch
      (compress.CompressBlockOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table SI)
      { key, block := b, block_len := 64#u32, flags := fl } =
      ok (bytesV (compressV key b.val 0#u64 fl)) := by
  unfold commonware_simd.dispatch.dispatch
  show compress.CompressBlockOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable SI _ () = _
  unfold compress.CompressBlockOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
  simp only []
  rw [load_lo, load_hi, load_lo]
  exact one_eq hb hr key (lo key) (hi key) (lo compress.IV) b fl (by simp) rfl

theorem cv_eq (hb : BytesSpec) (hr : CompressRows) (key : Key) (l r : Cv) (flags : U32) :
    tree.parent_cv l r key flags = ok (bytesV (compressV key (l.val ++ r.val) 0#u64 (flags ||| 4#u32))) := by
  apply eq_ok
  unfold tree.parent_cv
  simp only [lift, Std.bind_ok, ChunkRegs.parent_eq]
  step as ⟨s, back, h1, h2, h3⟩
  step as ⟨s2, h4⟩
  step as ⟨s3, back1, h5, h6, h7⟩
  step as ⟨s5, h8⟩
  have h := join l r _ _ _ _ _ h4 h8 (h3 _) (h7 _)
  generalize back1 s5 = b at h ⊢
  rw [op_eq hb hr, WP.spec_ok, h]

/-- The root of two subtrees, in the mode `Hash`. -/
theorem merge_root_eq (hb : BytesSpec) (hr : CompressRows) (l r : Cv) :
    hazmat.merge_subtrees_root l r .Hash =
      ok (bytesV (compressV compress.IV (l.val ++ r.val) 0#u64 (0#u32 ||| 4#u32 ||| 8#u32))) := by
  apply eq_ok
  unfold hazmat.merge_subtrees_root hazmat.Mode.key_and_flags
  simp only [lift, Std.bind_ok, uncurry_apply_pair, ChunkRegs.parent_eq, ChunkRegs.root_eq]
  step as ⟨s, back, h1, h2, h3⟩
  step as ⟨s2, h4⟩
  step as ⟨s3, back1, h5, h6, h7⟩
  step as ⟨s5, h8⟩
  have h := join l r _ _ _ _ _ h4 h8 (h3 _) (h7 _)
  generalize back1 s5 = b at h ⊢
  rw [op_eq hb hr, Std.bind_ok, WP.spec_ok, h]

theorem output_eq (hb : BytesSpec) (hs : CompressScalar) (hx : CompressXof) (key : Key)
    (l r : Cv) (flags : U32) : ∃ o, tree.parent_output l r key flags = ok o ∧
      OutputIs o 0#u64 (fun root => bytesV (compressV key (l.val ++ r.val) 0#u64 (flags ||| 4#u32 ||| root))) := by
  apply exists_ok
  unfold tree.parent_output
  simp only [lift, Std.bind_ok, ChunkRegs.parent_eq]
  step as ⟨s, back, h1, h2, h3⟩
  step as ⟨s2, h4⟩
  step as ⟨s3, back1, h5, h6, h7⟩
  step as ⟨s5, h8⟩
  have h := join l r _ _ _ _ _ h4 h8 (h3 _) (h7 _)
  generalize back1 s5 = b at h ⊢
  simp only [← h]
  exact outputIs hb hs hx key b b.val 64#u8 0#u64 _ (padded b) (by simp)

end ChunkParent
end Blake3
