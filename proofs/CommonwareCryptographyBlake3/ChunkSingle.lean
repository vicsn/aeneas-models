import CommonwareCryptographyBlake3.ChunkLoops

/-! # Production's functions that hash one chunk

`hash_single_chunk_u32x4`, its operations and the single-chunk paths of `hash` return the leaf of
the model. Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

namespace ChunkSingle
open ChunkFold ChunkRegs ChunkRows ChunkLoops

theorem chunks_eq (s : Slice U8) : ∃ fb tl, core.slice.Slice.as_chunks 64#usize s = ok (fb, tl) ∧
    Blocks fb s.val ∧ fb.val.length = s.val.length / 64 ∧ tl.val = s.val.drop (64 * (s.val.length / 64)) := by
  unfold core.slice.Slice.as_chunks
  rw [ite_eq_right (by simp)]
  have hl : (List.arrayChunks 64#usize s.val).length = s.val.length / 64 := List.arrayChunks_length _ _
  refine ⟨_, _, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Slice.from_val, hl]; omega
  · intro i hi
    simp [List.arrayChunks, List.arrayChunk, Nat.mul_comm]
  · simp
  · have hs := s.property
    have : ∀ (n : Usize), n.val = 64 * (s.val.length / 64) → (s.drop n).val = s.val.drop (64 * (s.val.length / 64)) := by
      intro n hn; simp [hn]
    apply this
    simp only [UScalar.val]
    have hlt : s.val.length < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    have h64 : (64#usize : Usize).bv.toNat = 64 := (by simp : (64#usize : Usize).val = 64)
    have h64' : 64 < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    simp only [Slice.length, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, h64]
    rw [Nat.mod_eq_of_lt h64', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    omega

theorem pad_eq (s : Slice U8) (h : s.val.length ≤ 64) :
    ∃ b, compress.pad_tail_block s = ok b ∧ Padded b s.val := by
  apply exists_ok
  unfold compress.pad_tail_block
  simp only []
  step as ⟨s1, back, h1, h2, h3⟩
  step as ⟨s2, hs2⟩
  refine ⟨h, ?_⟩
  rw [h3, hs2]
  rw [show (Array.repeat 64#usize 0#u8).val = List.replicate 64 0#u8 from rfl]
  simp only [List.setSlice!, List.drop_replicate, List.length_replicate]
  simp [h]

theorem ld_zero : ld (List.replicate 16 0#u8) = Array.repeat 4#usize 0#u32 := by
  have h : loadLe () (sl (List.replicate 16 0#u8)) = ok (Array.repeat 4#usize 0#u32) := by
    apply eq_ok
    unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le
    have hz : (sl (List.replicate 16 0#u8)).val = List.replicate 16 0#u8 := sl_val _ (by simp; scalar_tac)
    step as ⟨s1, hs1⟩
    have hl : s1.val = List.replicate 16 0#u8 := by rw [hs1, hz]; simp [List.slice]
    refine WP.spec_mono (core.array.from_fn.spec_stateless_getElem! _ _ _ (fun _ v => v = 0#u32) ?_) ?_
    · intro i hi
      show WP.spec (commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut s1 i) _
      unfold commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      have hi4 : i.val < 4 := by simpa using hi
      have hl' : s1.val.length = 16 := by simp [hl]
      step as ⟨k, hk⟩
      step as ⟨b, hb⟩
      step as ⟨s2, hs2, hl2⟩
      step as ⟨r, hr⟩
      cases r with
      | Ok a =>
        have ha' : a = Array.repeat 4#usize 0#u8 := array_ext (by
          rw [hr.1, hs2, hl]
          simp only [List.slice, List.drop_replicate, List.take_replicate]
          rw [show min (b.val - k.val) (16 - k.val) = 4 by omega]
          rfl)
        subst ha'
        simp only [core.result.Result.unwrap, lift, Std.bind_ok, WP.spec_ok]
        exact ⟨by decide, rfl⟩
      | Err e => exact absurd (by show s2.length = 4; omega) hr
    · intro a ha
      apply array_ext
      have h4 : a.val.length = 4 := by simp
      apply List.ext_getElem (by simp)
      intro j hj _
      have := ha j (by simpa using hj)
      rw [Array.getElem!_Nat_eq, getElem!_pos a.val j hj] at this
      rw [this]
      exact (List.getElem_replicate (a := 0#u32) (n := 4) (by simp; omega)).symm
  rw [ld, h, valOf_ok]

theorem cast_len (s : Slice U8) (h : s.val.length < 2 ^ 32) :
    (UScalar.cast .U32 (Slice.len s)).val = s.val.length := by
  simp [UScalar.cast_val_eq]
  omega

theorem rootFlag_eq (b : Bool) : (if b = true then compress.ROOT else ok 0#u32) = ok (rootFlag b) := by
  unfold rootFlag; split <;> simp [root_eq]

theorem is_empty_eq (s : Slice U8) : core.slice.Slice.is_empty s = ok (decide (s.val.length = 0)) := by
  simp [core.slice.Slice.is_empty]

theorem single_eq (hb : BytesSpec) (hr : CompressRows) (key : Key) (s : Slice U8) (ctr : U64)
    (flags : U32) (b : Bool) :
    compress.hash_single_chunk_u32x4 SI () key s ctr flags b =
      ok (bytesV (foldV ctr flags (rootFlag b) key 1#u32 s.val)) := by
  unfold compress.hash_single_chunk_u32x4
  rw [load_lo, load_hi, load_lo, rootFlag_eq]
  simp only [Std.bind_ok, lift, shr_eq, start_eq, end_eq]
  by_cases h64 : s.val.length ≤ 64
  · rw [ite_eq_left (by scalar_tac), foldV_short h64]
    by_cases h1 : s.val.length = 64
    · rw [ite_eq_left (by scalar_tac)]
      rw [load_slice s 0#usize 16#usize (by simp) (by simp; omega)]
      rw [load_slice s 16#usize 32#usize (by simp) (by simp; omega)]
      rw [load_slice s 32#usize 48#usize (by simp) (by simp; omega)]
      rw [load_slice s 48#usize 64#usize (by simp) (by simp; omega)]
      simp only [load_make, Std.bind_ok, uncurry_apply_pair]
      have := r3_eq hr key (lo compress.IV) (.from s.val (by simpa using h1)) s.val ctr 64#u32
        (flags ||| 1#u32 ||| 2#u32 ||| rootFlag b) rfl ⟨h64, by simp [h1]⟩ (by simp [h1])
      simp only [Array.from_val] at this
      erw [this]
      simp only [Std.bind_ok, uncurry_apply_pair]
      exact store_eq hb _
    · rw [ite_eq_right (by scalar_tac)]
      by_cases h2 : s.val.length = 32
      · rw [ite_eq_left (by scalar_tac)]
        rw [load_ok (Array.repeat 4#usize 0#u32).to_slice (Array.repeat 4#usize 0#u32) (by simp), Std.bind_ok, ← ld_zero]
        rw [load_slice s 0#usize 16#usize (by simp) (by simp; omega)]
        rw [load_slice s 16#usize 32#usize (by simp) (by simp; omega)]
        simp only [load_make, Std.bind_ok, uncurry_apply_pair]
        have := r3_eq hr key (lo compress.IV) (.from (s.val ++ List.replicate 32 0#u8) (by simp [h2])) s.val ctr 32#u32
          (flags ||| 1#u32 ||| 2#u32 ||| rootFlag b) rfl ⟨h64, by simp [h2]⟩ (by simp [h2])
        simp only [Array.from_val] at this
        rw [show (s.val ++ List.replicate 32 0#u8).slice 0 16 = s.val.slice 0 16 by simp [List.slice, h2],
          show (s.val ++ List.replicate 32 0#u8).slice 16 32 = s.val.slice 16 32 by simp [List.slice, h2, List.drop_append_of_le_length],
          show (s.val ++ List.replicate 32 0#u8).slice 32 48 = List.replicate 16 0#u8 by simp [List.slice, h2],
          show (s.val ++ List.replicate 32 0#u8).slice 48 64 = List.replicate 16 0#u8 by simp [List.slice, h2, List.drop_append]] at this
        erw [this]
        simp only [Std.bind_ok, uncurry_apply_pair]
        exact store_eq hb _
      · rw [ite_eq_right (by scalar_tac)]
        obtain ⟨p, hp, hpad⟩ := pad_eq s h64
        rw [hp, Std.bind_ok]
        rw [load_arr _ 0#usize 16#usize (by simp) (by simp)]
        rw [load_arr _ 16#usize 32#usize (by simp) (by simp)]
        rw [load_arr _ 32#usize 48#usize (by simp) (by simp)]
        rw [load_arr _ 48#usize 64#usize (by simp) (by simp)]
        simp only [load_make, Std.bind_ok, uncurry_apply_pair]
        have := r3_eq hr key (lo compress.IV) p s.val ctr (UScalar.cast .U32 (Slice.len s))
          (flags ||| 1#u32 ||| 2#u32 ||| rootFlag b) rfl hpad (cast_len _ (by omega))
        erw [this]
        simp only [Std.bind_ok, uncurry_apply_pair]
        exact store_eq hb _
  · rw [ite_eq_right (by scalar_tac)]
    obtain ⟨fb, tl, h1, h2, h3, h4⟩ := chunks_eq s
    rw [h1]
    simp only [Std.bind_ok, uncurry_apply_pair, load_make, is_empty_eq]
    have htl : tl.val.length = s.val.length - 64 * (s.val.length / 64) := by rw [h4]; simp
    by_cases ht : tl.val.length = 0
    · rw [ite_eq_left (by simp [ht])]
      obtain ⟨last, hl1, hl2⟩ : ∃ v, (Slice.len fb - 1#usize : Result Usize) = ok v ∧ v.val + 1 = fb.val.length := by
        apply exists_ok
        step as ⟨v, hv⟩
        scalar_tac
      rw [hl1]
      simp only [Std.bind_ok, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default]
      obtain ⟨c, hc1, hc2⟩ := loop0 hr fb s.val h2 (by omega) ctr flags (rootFlag b) last hl2
        (fb.val.length - 1) 0#usize key 1#u32 (by simp; omega) (by omega)
      erw [hc1]
      simp only [Std.bind_ok, uncurry_apply_pair]
      rw [show foldV ctr flags (rootFlag b) key 1#u32 s.val = c by simpa using hc2]
      exact store_eq hb _
    · rw [ite_eq_right (by simp [ht])]
      simp only [Std.bind_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
      obtain ⟨c, hc1, hc2⟩ := loop1 hr fb s.val h2 (by omega) ctr flags fb.val.length 0 key 1#u32 (by omega)
      erw [hc1]
      simp only [Std.bind_ok, uncurry_apply_pair]
      obtain ⟨p, hp, hpad⟩ := pad_eq tl (by omega)
      rw [hp, Std.bind_ok]
      rw [load_arr _ 0#usize 16#usize (by simp) (by simp)]
      rw [load_arr _ 16#usize 32#usize (by simp) (by simp)]
      rw [load_arr _ 32#usize 48#usize (by simp) (by simp)]
      rw [load_arr _ 48#usize 64#usize (by simp) (by simp)]
      have := r3_eq hr c (lo compress.IV) p tl.val ctr (UScalar.cast .U32 (Slice.len tl))
        (flags ||| 2#u32 ||| rootFlag b) rfl hpad (cast_len _ (by omega))
      erw [this]
      simp only [Std.bind_ok, uncurry_apply_pair]
      have hf := hc2 (rootFlag b)
      rw [ite_eq_right (by omega), h3, ← h4, foldV_short (l := tl.val) (by omega), or_zero] at hf
      rw [show foldV ctr flags (rootFlag b) key 1#u32 s.val = _ by simpa using hf]
      exact store_eq hb _

theorem try_from_eq (s : Slice U8) (h : s.val.length = 64) : ∃ a : Array U8 64#usize, a.val = s.val ∧
    core.array.TryFromSharedArraySlice.try_from 64#usize s = ok (.Ok a) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dite_eq_left (by apply UScalar.eq_of_val_eq; simpa using h)]
  exact ⟨_, by simp, rfl⟩

/-- The operation of `hash` for one full block. -/
theorem block64_eq (hb : BytesSpec) (hr : CompressRows) (b : Array U8 64#usize) :
    compress.CompressBlock64RootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable SI { block := b } () =
      ok (bytesV (foldV 0#u64 0#u32 8#u32 compress.IV 1#u32 b.val)) := by
  unfold compress.CompressBlock64RootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
  rw [load_lo, load_hi]
  simp only [Std.bind_ok, lift, start_eq, end_eq, root_eq, block_eq]
  rw [r3_eq hr compress.IV _ b b.val _ _ _ rfl ⟨by simp, by simp⟩ (by simp), foldV_short (by simp), zero_or]
  simp only [Std.bind_ok, uncurry_apply_pair]
  exact store_eq hb _

/-- The operation of `hash` for two to sixteen full blocks. -/
theorem blocks_eq (hb : BytesSpec) (hr : CompressRows) (s : Slice (Array U8 64#usize)) (l : List U8)
    (hs : Blocks s l) (ht : 64 * s.val.length = l.length) (h0 : 0 < s.val.length) :
    compress.HashSingleChunkBlocksRootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable SI { blocks := s } () =
      ok (bytesV (foldV 0#u64 0#u32 8#u32 compress.IV 1#u32 l)) := by
  unfold compress.HashSingleChunkBlocksRootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
  rw [load_lo, load_hi]
  obtain ⟨last, hl1, hl2⟩ : ∃ v, (Slice.len s - 1#usize : Result Usize) = ok v ∧ v.val + 1 = s.val.length := by
    apply exists_ok
    step as ⟨v, hv⟩
    scalar_tac
  have h6 : compress.keep_rolled 6#usize = ok 6#usize := by
    unfold compress.keep_rolled
    rfl
  simp only []
  rw [hl1, h6]
  simp only [Std.bind_ok, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  obtain ⟨c, hc1, hc2⟩ := root_loop hr s l hs ht last hl2 (s.val.length - 1) 0#usize compress.IV (by simp; omega)
  erw [hc1]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [show foldV 0#u64 0#u32 8#u32 compress.IV 1#u32 l = c by simpa [startFlag] using hc2]
  exact store_eq hb _

theorem short_eq (hb : BytesSpec) (hr : CompressRows) (s : Slice U8) (h : s.val.length ≤ 1024) :
    commonware_cryptography_blake3.hash s = ok (bytesV (foldV 0#u64 0#u32 8#u32 compress.IV 1#u32 s.val)) := by
  have hroot : ∀ x, compress.HashSingleChunkRootOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable SI { input := s } () = x →
      x = ok (bytesV (foldV 0#u64 0#u32 8#u32 compress.IV 1#u32 s.val)) := by
    rintro x rfl
    exact single_eq hb hr compress.IV s 0#u64 0#u32 true
  unfold commonware_cryptography_blake3.hash commonware_simd.dispatch.dispatch
  simp only []
  rw [show CHUNK_LEN = 1024#usize by simp only [global_simps], show BLOCK_LEN = 64#usize by simp only [global_simps],
    ite_eq_left (by scalar_tac)]
  by_cases h1 : s.val.length = 64
  · rw [ite_eq_left (by scalar_tac)]
    obtain ⟨a, ha, h2⟩ := try_from_eq s h1
    rw [h2]
    simp only [Std.bind_ok, core.result.Result.unwrap]
    erw [block64_eq hb hr a]
    rw [ha, Std.bind_ok]
  · rw [ite_eq_right (by scalar_tac)]
    split
    · rename_i h2
      simp only [lift, Std.bind_ok]
      split
      · rename_i h3
        have h4 : s.val.length % 64 = 0 := by
          have := congrArg UScalar.val h3
          simp only [UScalar.val_and] at this
          have h5 := Nat.and_two_pow_sub_one_eq_mod s.val.length 6
          simp at this h5
          omega
        obtain ⟨fb, tl, h5, h6, h7, h8⟩ := chunks_eq s
        rw [h5]
        simp only [Std.bind_ok, uncurry_apply_pair]
        have := blocks_eq hb hr fb s.val h6 (by omega) (by scalar_tac)
        erw [this]
        rw [Std.bind_ok]
      · erw [hroot _ rfl]; rw [Std.bind_ok]
    · erw [hroot _ rfl]; rw [Std.bind_ok]

theorem dispatch_eq (hb : BytesSpec) (hr : CompressRows) (key : Key) (s : Slice U8) (ctr : U64)
    (flags : U32) (b : Bool) (h : s.val.length ≤ 1024) :
    simd.hash_slice_single_dispatch key s ctr flags b =
      ok (bytesV (foldV ctr flags (rootFlag b) key 1#u32 s.val)) := by
  unfold simd.hash_slice_single_dispatch
  simp only []
  rw [ite_eq_left (by scalar_tac)]
  exact single_eq hb hr key s ctr flags b

end ChunkSingle
end Blake3
