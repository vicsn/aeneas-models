import CommonwareCryptographyBlake3.ChunkSingle

/-! # What a last compression returns

The chaining value and the digest of a `tree.Output` are those of one compression of its block.
The digest goes through `Result::unwrap` at a mutable borrow, which the extraction defines as
Aeneas's library does. Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

/-- `Result::unwrap` of a mutable borrow, at the type where `FillXofBlocksOp` calls it, is what
Aeneas's library defines it to be. -/
def UnwrapMut : Prop := ∀ r : core.result.Result (Array U8 64#usize) core.array.TryFromSliceError,
  core.result.Result.unwrapMutT0T1 core.fmt.DebugTryFromSliceError r =
    core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r

theorem unwrapMut : UnwrapMut := fun r => by cases r <;> rfl

namespace ChunkOutput
open ChunkFold ChunkRegs ChunkRows ChunkLoops ChunkSingle

scoped notation "xofLoop" => commonware_simd.core.OperationFillXofBlocksOpSTupleClause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.Blanket.portable_loop

theorem xof_step (hx : CompressXof) (cv : Key) (b : Array U8 64#usize) (l : List U8)
    (len flags : U32) (s : Slice U8) (hp : Padded b l) (hl : len.val = l.length) (hs : s.val.length = 64) :
    ∃ s' : Slice U8, xofLoop SI cv b len flags 0#u64 s () 1#usize 0#usize = ok s' ∧ s'.val.length = 64 ∧
      s'.val.take 32 = (bytesV (compressV cv l 0#u64 flags)).val := by
  apply exists_ok
  have hmax : 64 ≤ Usize.max := by scalar_tac
  have h0 : (0#usize : Usize) < 1#usize := by simp
  rw [commonware_simd.core.OperationFillXofBlocksOpSTupleClause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.Blanket.portable_loop, ite_eq_left h0]
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨s1, back, h6, h7, h8⟩
  have hs1 : s1.val = s.val := by simp [h6, h3, h5, h4, List.slice, hs]
  unfold core.array.TryFromMutArraySlice.try_from
  rw [dite_eq_left (by apply UScalar.eq_of_val_eq; simp [hs1, hs])]
  simp only [Std.bind_ok, uncurry_apply_pair, unwrapMut _, core.result.Result.unwrap.mut, lift]
  step as ⟨i7, h9⟩
  have h9' : i7 = 0#u64 := UScalar.eq_of_val_eq (by simp [h9])
  subst h9'
  obtain ⟨o, h10, h11⟩ := hx cv b l 0#u64 len flags (.from s1.val (by simp [hs1, hs])) hp hl
  erw [h10]
  simp only [Std.bind_ok]
  rw [commonware_simd.core.OperationFillXofBlocksOpSTupleClause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.Blanket.portable_loop, ite_eq_right (by rw [UScalar.lt_equiv, h4]; simp)]
  have hol : o.val.length = 64 := by simp
  rw [ite_eq_left (by rw [h7]; simp only [Array.length, hol]; omega)]
  simp only [WP.spec_ok]
  have hv : (back (Slice.from o.val (by rw [hol]; exact hmax))).val = o.val := by
    rw [h8]
    simp only [Slice.setSlice!_val, Slice.from_val, h3, List.setSlice!, hol, hs]
    simp [List.take_of_length_le, List.drop_of_length_le, hol, hs]
  exact ⟨by rw [hv, hol], by rw [hv, h11]⟩

theorem fill_eq (hx : CompressXof) (cv : Key) (b : Array U8 64#usize) (l : List U8)
    (len flags : U32) (s : Slice U8) (hp : Padded b l) (hl : len.val = l.length) (hs : s.val.length = 64) :
    ∃ s' : Slice U8, simd.fill_xof_blocks cv b len flags 0#u64 s = ok s' ∧ s'.val.length = 64 ∧
      s'.val.take 32 = (bytesV (compressV cv l 0#u64 (flags ||| 8#u32))).val := by
  obtain ⟨s', h1, h2, h3⟩ := xof_step hx cv b l len (flags ||| 8#u32) s hp hl hs
  refine ⟨s', ?_, h2, h3⟩
  apply eq_ok
  unfold simd.fill_xof_blocks
  step as ⟨r, hr⟩
  step
  rw [is_empty_eq, Std.bind_ok, ite_eq_right (by simp [hs])]
  simp only [root_eq, Std.bind_ok, lift]
  unfold commonware_simd.dispatch.dispatchFillXofBlocksOpT0T1T2T3T4T5T6
  have hp : commonware_simd.core.OperationFillXofBlocksOpSTupleClause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.Blanket.portable SI { cv, block := b, block_len := len, flags := flags ||| 8#u32, base_counter := 0#u64, out := s } () =
      ok ((), { cv, block := b, block_len := len, flags := flags ||| 8#u32, base_counter := 0#u64, out := s' }) := by
    unfold commonware_simd.core.OperationFillXofBlocksOpSTupleClause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.Blanket.portable
    obtain ⟨n, hn, hn'⟩ : ∃ n : Usize, (Slice.len s / 64#usize : Result Usize) = ok n ∧ n = 1#usize := by
      apply exists_ok
      step as ⟨n, hn⟩
      exact UScalar.eq_of_val_eq (by simp [hn, hs])
    subst hn'
    simp only []
    rw [hn]
    simp only [Std.bind_ok, h1]
  show WP.spec (Std.bind (Std.bind (commonware_simd.core.OperationFillXofBlocksOpSTupleClause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.Blanket.portable SI { cv, block := b, block_len := len, flags := flags ||| 8#u32, base_counter := 0#u64, out := s } ()) _) _) _
  rw [hp]
  simp only [Std.bind_ok, uncurry_apply_pair, WP.spec_ok]

/-- A last compression of the block `l`, of `b` padded. -/
theorem outputIs (hb : BytesSpec) (hs : CompressScalar) (hx : CompressXof) (cv : Key)
    (b : Array U8 64#usize) (l : List U8) (len : U8) (ctr : U64) (flags : U32) (hp : Padded b l)
    (hl : len.val = l.length) :
    OutputIs { input_cv := cv, block := b, block_len := len, counter := ctr, flags := flags } ctr
      (fun root => bytesV (compressV cv l ctr (flags ||| root))) := by
  have hl' : (UScalar.cast .U32 len).val = l.length := by rw [← hl]; simp
  refine ⟨rfl, ?_, ?_⟩
  · unfold tree.Output.chaining_value
    simp only [lift, Std.bind_ok]
    rw [hs cv b l ctr _ flags hp hl', Std.bind_ok, hb.prod, or_zero]
  · rintro rfl
    apply eq_ok
    unfold tree.Output.root_hash_bytes
    simp only [lift, Std.bind_ok, uncurry_apply_pair, Array.to_slice_mut]
    step
    obtain ⟨s', h1, h2, h3⟩ := fill_eq hx cv b l _ flags (Array.repeat 64#usize 0#u8).to_slice hp hl' (by simp)
    rw [h1]
    simp only [Std.bind_ok]
    step as ⟨s2, h4⟩
    step as ⟨r, h5⟩
    have h6 : s2.val = s'.val.take 32 := by
      rw [h4]
      simp [List.slice, h2]
    cases r with
    | Ok a =>
      simp only [core.result.Result.unwrap, WP.spec_ok]
      exact array_ext (by rw [h5.1, h6, h3])
    | Err e => exact absurd (by show s2.val.length = 32; simp [h6, h2]) h5

end ChunkOutput
end Blake3
