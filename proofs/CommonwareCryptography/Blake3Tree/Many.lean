import CommonwareCryptography.Blake3Tree.ManyBatch
import CommonwareCryptography.Blake3Tree.ManyLoop
import CommonwareCryptography.Blake3Tree.ManyHashBatches
import CommonwareCryptography.Blake3Tree.Nodes

/-! # hash_many returns the digests of its messages

For any messages and any cuts of the strategy, production's `hash_many` with the definition of
BLAKE3 as its backend and the kernel of the claim returns what the definition does on each message.
Checked; nothing here is trusted. -/

namespace Blake3Tree.Many
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result
open commonware_cryptography
open Aeneas.Std.core.iter.traits.iterator (Iterator)

noncomputable abbrev MapB :=
  blake3.tree.hash_many.closure.closure_1.Insts.CoreOpsFunctionFnTupleTupleRangeUsizeRangeUsizeUsizeUsizeTupleRangeUsizeVecDigestVecTupleUsizeOptionUsizeIntoIterPairUsizeArrayU832Global
    Ref AsRef KernB CutsB

/-- What the batches return for the items of the walk. -/
theorem batches (hT : HashTotal) (hH : HashRange) (s : Slice Msg) (t : Kern)
    {i a : Nat} {l : List Item} (hw : Walk s.val i a l) :
    ∃ outs, List.Forall₂ (fun x y => MapB.FnMutInst.call_mut (s, t) x = ok (y, (s, t))) l outs ∧
      List.Forall₂ (Ret s.val) l outs := by
  induction hw with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons r w b b' l hat hr hre hwl hb hb' hl ih =>
    obtain ⟨outs, h1, h2⟩ := ih
    obtain ⟨y, h3, h4⟩ := batch hT hH s t r w b b' hat hr hre hwl hb hb' hl.at
    refine ⟨y :: outs, .cons ?_ h1, .cons h4 h2⟩
    simp only [MapB,
      blake3.tree.hash_many.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleTupleRangeUsizeRangeUsizeUsizeUsizeTupleRangeUsizeVecDigestVecTupleUsizeOptionUsizeIntoIterPairUsizeArrayU832Global.call_mut]
    erw [h3]
    simp only [bind_tc_ok, bind_ok]
    rfl

/-- The run that splits messages. -/
theorem split_run (hT : HashTotal) (hH : HashRange) (hR : Reduce) (s : Slice Msg)
    (t : Kern) (cuts : Cuts) (rs : alloc.vec.Vec Rng) (u : Usize) (hu : 0 < u.val)
    (hub : u.val = base s.val s.val.length) (hc : Chain 0 u.val rs.val) :
    ∃ v, blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once
      Ref AsRef KernB CutsB (t, s) ⟨cuts, rs⟩ = ok v ∧ v.val = digs s.val := by
  unfold blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once
  simp only [commonware_parallel.Batches.is_whole, bind_tc_ok, bind_ok, uncurry_apply_pair]
  split
  · exact hash_whole hT s
  · have hU : base s.val s.val.length ≤ Usize.max := by rw [← hub]; scalar_tac
    obtain ⟨l, hw, hll, hy⟩ := prepare_yields s hU hc hub 0#usize 0#usize rs
      ⟨Nat.zero_le _, by simp [base_zero], fun h => by simp [base_zero] at h⟩ (fun h => by omega)
      (by simp [base_zero]) rfl
    obtain ⟨outs, h1, h2⟩ := batches hT hH s t hw
    obtain ⟨v, h3, h4⟩ := map_collect_vec
      PrepIter
      (blake3.tree.hash_many.closure.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeUsizeMapIntoIterRangeUsizeGlobalclosure
        Ref AsRef KernB CutsB) MapB ⟨cuts, rs⟩ s (s, t)
      ⟨rs, (0#usize, 0#usize, s)⟩ l outs
      (by simp only [blake3.tree.hash_many.closure.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeUsizeMapIntoIterRangeUsizeGlobalclosure.call_once,
            into_iter_bind, core.iter.traits.iterator.Iterator.map.default_eq]; rfl)
       hy h1 (by rw [hll]; exact rs.property)
    obtain ⟨o, h5, h6, h7⟩ := eq_of_spec (alloc.vec.from_elem_spec
      blake3.Digest.Insts.CoreCloneClone (Array.repeat 32#usize 0#u8) (Slice.len s) rfl)
    obtain ⟨z, h8, h9⟩ := outer_loop hR s.val hw outs v o (alloc.vec.Vec.new Node) h2 h4
      ⟨by rw [h6]; simp, fun k hk => by simp at hk, fun h => by simp [base_zero]; exact .nil 0,
        fun _ => by simp⟩
    refine ⟨z, ?_, h9⟩
    erw [h3]
    simp only [bind_tc_ok, bind_ok, h5, into_iter_bind]
    exact h8

theorem hash_many (hT : HashTotal) (hH : HashRange) (hR : Reduce) (s : Slice Msg)
    (t : Kern) (cuts : Cuts) :
    ∃ v, blake3.tree.hash_many Ref AsRef KernB CutsB s t cuts = ok v ∧ v.val = digs s.val := by
  unfold blake3.tree.hash_many
  have hl := len_val s
  by_cases h1 : s.val.length = 1
  · have h2 : Slice.len s = 1#usize := UScalar.eq_of_val_eq (by rw [hl, h1]; rfl)
    rw [ite_eq_left h2]
    have hh : ∀ c : Cuts,
      blake3.tree.formal.environment.backend.Reference.Insts.Commonware_cryptographyHasherDigest.hash_across CutsB
        (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref s.val[0]])) c
        = ok (hashV s.val[0].val) := by
      intro c
      unfold blake3.tree.formal.environment.backend.Reference.Insts.Commonware_cryptographyHasherDigest.hash_across
        blake3.tree.formal.environment.backend.Reference.Insts.Commonware_cryptographyHasherDigest.hash
      rw [index_slice _ _ (by simp [Array.to_slice])]
      simp only [bind_tc_ok, bind_ok]
      have : (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref s.val[0]])).val[0#usize.val]'(by simp [Array.to_slice])
        = alloc.vec.Vec.deref s.val[0] := by simp [Array.to_slice]
      rw [this, hT, deref_val]
      simp only [bind_tc_ok, bind_ok]
    have h3 := index_slice s 0#usize (by simp [h1])
    have h4 : s.val[(0#usize).val]'(by simp [h1]) = s.val[0] := rfl
    rw [h4] at h3
    simp only [h3, bind_tc_ok, bind_ok, as_ref_eq, lift]
    erw [hh cuts]
    simp only [bind_tc_ok, bind_ok, alloc.vec.FromVecArray.from]
    refine ⟨_, rfl, ?_⟩
    apply List.ext_getElem
    · simp [digs, h1]
    · intro k hk hk'
      have : k = 0 := by simp [digs, h1] at hk'; exact hk'
      subst this
      simp [digs]
  · have h2 : Slice.len s ≠ 1#usize := by
      intro h; rw [h] at hl; exact h1 hl.symm
    rw [ite_eq_right h2]
    rcases batch_work s with h | ⟨u, k, h, hu, hpos⟩
    · simp only [h, bind_tc_ok, bind_ok]
      exact hash_batches_eq hT s cuts t
    · obtain ⟨rs, hc, hrun⟩ := run_batches
        (blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest Ref AsRef
          KernB CutsB) cuts u core.num.nonzero.NonZeroUsize.MIN k (t, s) hpos
      simp only [h, bind_tc_ok, bind_ok, uncurry_apply_pair, hrun]
      exact split_run hT hH hR s t cuts rs u hpos hu hc

end Blake3Tree.Many

namespace Blake3Tree
open Aeneas Aeneas.Std Result
open commonware_cryptography

/-- The claim, from what `Nodes.lean` proves about the model, `hash_range` and `reduce`. -/
theorem hash_many_is_blake3_of (hT : HashTotal)
    (hH : HashRange) (hR : Reduce)
    (input : blake3.tree.formal.claims.inputs.HashManyIsBlake3) :
    blake3.tree.formal.claims.hash_many_is_blake3 input = ok true := by
  unfold blake3.tree.formal.claims.hash_many_is_blake3
  obtain ⟨c, hc⟩ : ∃ c, alloc.vec.CloneVec.clone core.clone.CloneUsize input.cuts = ok c := by
    obtain ⟨c, h, -⟩ := Many.eq_of_spec (Slice.clone_spec (clone := core.clone.CloneUsize.clone)
      (s := input.cuts.slice) (fun _ _ => rfl))
    exact ⟨⟨c⟩, by simp only [alloc.vec.CloneVec.clone, h, bind_tc_ok, bind_ok]⟩
  obtain ⟨v, hv, hd⟩ := Many.hash_many hT hH hR (alloc.vec.Vec.deref input.messages)
    blake3.tree.formal.environment.harness.hash_whole c
  simp only [hc, bind_tc_ok, bind_ok]
  erw [hv]
  simp only [bind_tc_ok, bind_ok]
  exact Many.same_digests hT _ _ (by rw [Many.deref_val]; exact hd)

/-- **Splitting a batch of messages does not change their digests**, for all messages and all cuts. -/
theorem hash_many_is_blake3_true :
    ∀ input, blake3.tree.formal.claims.hash_many_is_blake3 input = ok true :=
  hash_many_is_blake3_of hashTotal hashRange reduce_eq

end Blake3Tree
