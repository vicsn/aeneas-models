import CommonwareCryptography.Blake3Tree.ManyPlain

/-! # Batches of whole messages

`hash_batches` with one lane, the kernel of the claim and any cuts returns the digests of all
messages. Checked; nothing here is trusted. -/

namespace Blake3Tree.Many
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result
open commonware_cryptography
open Aeneas.Std.core.iter.traits.iterator (Iterator)

noncomputable abbrev ChunkB :=
  hash_batches.closure_1.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizeShared0Slice
    blake3.Digest.Insts.CoreCloneClone AsRef CutsB KernB

/-- `run_batches` of the strategy hands the run consecutive ranges. -/
theorem run_batches {R F : Type} (inst : core.ops.function.FnOnce F (commonware_parallel.Batches Cuts) R)
    (cuts : Cuts) (len : Usize) (nz i) (run : F) (h : 0 < len.val) :
    ∃ v : alloc.vec.Vec Rng, Chain 0 len.val v.val ∧
      blake3.tree.formal.environment.backend.Cuts.Insts.Commonware_parallelStrategy.run_batches
        inst cuts len nz i run = inst.call_once run ⟨cuts, v⟩ := by
  obtain ⟨v, h1, h2⟩ := TreeCuts.ranges cuts len h
  refine ⟨v, h2, ?_⟩
  simp only [blake3.tree.formal.environment.backend.Cuts.Insts.Commonware_parallelStrategy.run_batches,
    h1, commonware_parallel.Batches.from_ranges, bind_tc_ok, bind_ok]

theorem chunk_call (s : Slice Msg) (r : Rng) (h1 : r.start.val ≤ r.end.val)
    (h2 : r.end.val ≤ s.val.length) :
    ∃ u : Slice Msg, ChunkB.call_mut (1#usize, s) r = ok (u, (1#usize, s)) ∧
      u.val = s.val.slice r.start.val r.end.val := by
  have hsat : core.num.Usize.saturating_mul r.end 1#usize = r.end := by
    apply UScalar.eq_of_val_eq
    have h := r.end.hBounds
    have h' : r.end.val ≤ Usize.max := by scalar_tac
    simp only [core.num.Usize.saturating_mul, UScalar.val, BitVec.toNat_ofNat]
    change min Usize.max (r.end.val * 1) % _ = r.end.val
    rw [Nat.mul_one, Nat.min_eq_right h', Nat.mod_eq_of_lt h]
  have hmin : (core.cmp.impls.OrdUsize.min r.end (Slice.len s)) = r.end := by
    have hl := len_val s
    apply UScalar.eq_of_val_eq
    unfold core.cmp.impls.OrdUsize.min
    split
    · rename_i h; rw [UScalar.lt_equiv] at h; omega
    · rfl
  obtain ⟨m, hm, hmv⟩ := eq_of_spec (Usize.mul_spec (x := r.start) (y := 1#usize) (by scalar_tac))
  obtain rfl : m = r.start := UScalar.eq_of_val_eq (by rw [hmv]; simp)
  obtain ⟨u, hu, huv, -⟩ := eq_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨r.start, r.end⟩ s
      (by rw [UScalar.le_equiv]; exact h1) (by simpa using h2))
  refine ⟨u, ?_, huv⟩
  simp only [ChunkB,
    hash_batches.closure_1.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizeShared0Slice.call_mut,
    lift, bind_tc_ok, bind_ok, uncurry_apply_pair, hsat, hmin, hm, core.slice.index.Slice.index, hu]
  rfl

theorem chunks_calls (hT : HashTotal) (s : Slice Msg) (t : Kern) {a e : Nat} {rs : List Rng}
    (hc : Chain a e rs) : e = s.val.length →
    ∃ (us : List (Slice Msg)) (ds : List (alloc.vec.Vec blake3.Digest)),
      List.Forall₂ (fun x y => ChunkB.call_mut (1#usize, s) x = ok (y, (1#usize, s))) rs us ∧
      List.Forall₂ (fun x y => (Shared0F.Insts.CoreOpsFunctionFn KernB).FnMutInst.call_mut t x
        = ok (y, t)) us ds ∧
      ds.flatMap (fun d => d.val) = (digs s.val).drop a := by
  induction hc with
  | nil a =>
    intro he
    exact ⟨[], [], .nil, .nil, by rw [List.drop_eq_nil_of_le (by simp [digs]; omega)]; rfl⟩
  | cons r e rs h1 h2 _ ih =>
    intro he
    obtain ⟨us, ds, h3, h4, h5⟩ := ih he
    obtain ⟨u, h6, h7⟩ := chunk_call s r (by omega) (by omega)
    obtain ⟨d, h8, h9⟩ := hash_whole hT u
    refine ⟨u :: us, d :: ds, .cons h6 h3, .cons ?_ h4, ?_⟩
    · simp only [Shared0F.Insts.CoreOpsFunctionFnMut.call_mut,
        P.Insts.CoreOpsFunctionFnTupleShared0SliceVecU8VecDigest.call]
      erw [h8]
      simp only [bind_tc_ok, bind_ok]
    · rw [List.flatMap_cons, h5, h9, h7]
      simp only [digs, List.slice, List.map_take, List.map_drop]
      rw [show r.end.val = r.start.val + (r.end.val - r.start.val) by omega, ← List.drop_drop,
        show r.start.val + (r.end.val - r.start.val) - r.start.val = r.end.val - r.start.val by omega,
        List.take_append_drop]

theorem concat_loop (l : List (alloc.vec.Vec blake3.Digest)) : ∀ acc : List Cv,
    alloc.slice.ConcatSliceVec.loop blake3.Digest.Insts.CoreCloneClone
      (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice blake3.Digest alloc.alloc.Global) l acc
      = ok (acc ++ l.flatMap fun d => d.val) := by
  induction l with
  | nil => intro acc; simp [alloc.slice.ConcatSliceVec.loop]
  | cons d l ih =>
    intro acc
    obtain ⟨s', h1, h2⟩ := eq_of_spec (Slice.clone_spec
      (clone := blake3.Digest.Insts.CoreCloneClone.clone) (s := alloc.vec.Vec.deref d)
      (fun _ _ => rfl))
    unfold alloc.slice.ConcatSliceVec.loop
    simp only [alloc.slice.BorrowVecSlice.borrow, bind_tc_ok, bind_ok, h1, ih, ← h2, deref_val,
      List.flatMap_cons, List.append_assoc]

theorem hash_batches_eq (hT : HashTotal) (s : Slice Msg) (cuts : Cuts) (t : Kern) :
    ∃ v, hash_batches blake3.Digest.Insts.CoreCloneClone AsRef CutsB KernB s 1#usize cuts t
      = ok v ∧ v.val = digs s.val := by
  unfold hash_batches
  simp only [core.slice.Slice.is_empty, bind_tc_ok, bind_ok]
  by_cases h0 : s.length = 0
  · rw [ite_eq_left (by simpa using h0)]
    have : s.val = [] := by simpa using h0
    exact ⟨_, rfl, by rw [this]; simp [digs]⟩
  · rw [ite_eq_right (by simpa using h0)]
    have h0 : s.val.length ≠ 0 := by simpa using h0
    obtain ⟨u, hu, huv⟩ := eq_of_spec (core.num.Usize.div_ceil.spec (Slice.len s) 1#usize (by simp))
    have huv : u.val = s.val.length := by
      rw [huv, len_val, Nat.ceilDiv_eq_add_pred_div]; simp
    have hf := (Iterator.Yields.sliceIter (⟨s, 0⟩ : core.slice.iter.Iter Msg)).fold_loop
      (fInst := hash_batches.closure.Insts.CoreOpsFunctionFnMutPairUsizeShared0MUsize
        blake3.Digest.Insts.CoreCloneClone AsRef CutsB KernB) ()
      (fun b m => core.num.Usize.saturating_add b (Slice.len (alloc.vec.Vec.deref m)))
      (fun acc x _ => by
        simp only [hash_batches.closure.Insts.CoreOpsFunctionFnMutPairUsizeShared0MUsize.call_mut,
          as_ref_eq, bind_tc_ok, bind_ok, lift, uncurry_apply_pair]) 0#usize
    generalize List.foldl _ _ _ = z at hf
    obtain ⟨k, hk, -⟩ := eq_of_spec (core.num.Usize.div_ceil.spec z u (by omega))
    simp only [hu, core.slice.Slice.iter, bind_tc_ok, bind_ok, core.slice.iter.IteratorSliceIter.fold,
      hf, hk]
    obtain ⟨rs, hc, hrun⟩ := run_batches
      (hash_batches.closure_1.Insts.CoreOpsFunctionFnOnceTupleBatchesVec
        blake3.Digest.Insts.CoreCloneClone AsRef CutsB KernB) cuts u
      core.num.nonzero.NonZeroUsize.MIN k (t, s, 1#usize) (by omega)
    simp only [hrun,
      hash_batches.closure_1.Insts.CoreOpsFunctionFnOnceTupleBatchesVec.call_once,
      commonware_parallel.Batches.is_whole, bind_tc_ok, bind_ok, uncurry_apply_pair]
    split
    · exact hash_whole hT s
    · obtain ⟨us, ds, h1, h2, h3⟩ := chunks_calls hT s t hc huv
      obtain ⟨v, h4, h5⟩ := map_collect_vec
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorVecIntoIter Rng) ChunkB)
        (hash_batches.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeUsizeMapIntoIterRangeUsizeGlobalclosure
          blake3.Digest.Insts.CoreCloneClone AsRef CutsB KernB) (Shared0F.Insts.CoreOpsFunctionFn KernB) ⟨cuts, rs⟩
        (1#usize, s) t ⟨rs, (1#usize, s)⟩ us ds
        (by simp only [hash_batches.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeUsizeMapIntoIterRangeUsizeGlobalclosure.call_once,
              uncurry_apply_pair, into_iter_bind, core.iter.traits.iterator.Iterator.map.default_eq]
            rfl)
        ((Iterator.Yields.vecIntoIter rs).map_forall₂ (fInst := ChunkB) (1#usize, s) h1) h2
        (by rw [← h1.length_eq]; exact rs.property)
      have hlen : (digs s.val).length ≤ Usize.max := by simp [digs]
      refine ⟨alloc.vec.Vec.from (digs s.val) hlen, ?_, by simp⟩
      erw [h4]
      simp only [bind_tc_ok, bind_ok, alloc.slice.Slice.concat, alloc.slice.ConcatSliceVec.concat,
        deref_val, h5, concat_loop, h3, List.drop_zero, List.nil_append]
      rw [dite_eq_left hlen]

end Blake3Tree.Many

