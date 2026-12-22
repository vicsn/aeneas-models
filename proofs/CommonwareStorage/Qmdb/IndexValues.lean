module

public import CommonwareStorage.Qmdb.IndexModel
public import LawfulCheck.Slice

/-! # The iterator over a translated key's chain

Proves `values_spec`, in terms of the models of `IndexModel.lean`, about production's
`storage::Values`, and specs of the helper functions of
`storage/src/index/formal/environment/harness.rs` and `claims/terms.rs` the claims use. Checked;
nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace commonware_storage.index.formal
open claims.terms environment.harness

variable {S H : Type} (BI : core.hash.BuildHasher S H)

theorem vec_clone_spec (v : alloc.vec.Vec Std.U64) :
    alloc.vec.CloneVec.clone core.clone.CloneU64 v ⦃ r => r.val = v.val ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step*
  subst s_post; rfl

/-- The harness's overflow map holds the overflow values of the chain. -/
theorem overflow_eq (DI : core.default.Default S) {h : S} (hd : DI.default = ok h)
    (chain : claims.inputs.Chain) :
    overflow BI DI chain = ok (ovm chain.key chain.chain h) := by
  unfold overflow
  simp only [hd, bind_tc_ok, std.collections.hash.map.HashMapKVSGlobal.with_hasher]
  by_cases hc : chain.chain.val = []
  · have : alloc.vec.Vec.len chain.chain = 0#usize := by
      apply UScalar.eq_of_val_eq; simp [hc]
    simp [this, ovm, hc]
  · have : alloc.vec.Vec.len chain.chain ≠ 0#usize := by
      intro h0
      have := congrArg (fun x : Std.Usize => x.val) h0
      simp at this
      exact hc this
    obtain ⟨c, h1, h2⟩ := LawfulCheck.exists_of_spec (vec_clone_spec chain.chain)
    have e : c = chain.chain := alloc.vec.Vec.ext _ _ h2
    subst e
    have hi := insert_nil BI chain.key chain.chain h hc
    simp only [ovmNil] at hi
    simp [this, h1, hi]

/-- `v` still yields the values `l`. -/
def Rem (v : storage.Values Std.U64 Std.U64 S) (l : List Std.U64) : Prop :=
  ∃ t : List Std.U64, l = v.head.toList ++ t ∧
    ((∃ k c h, v.overflow = .Pending (ovm k c h) k ∧ t = c.val.reverse) ∨
     ∃ s : Slice Std.U64, v.overflow = .Iter ⟨⟨s, 0⟩⟩ ∧ t = s.val.reverse)

theorem next_loop_iter (r : core.iter.adapters.rev.Rev (core.slice.iter.Iter Std.U64)) :
    storage.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next_loop
      U64.Insts.CoreHashHash core.cmp.EqU64 BI (.Iter r) = ok r := by
  rw [storage.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next_loop]

theorem next_loop_pending (k : Std.U64) (c : alloc.vec.Vec Std.U64) (h : S) :
    ∃ s : Slice Std.U64, s.val = c.val ∧
      storage.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next_loop
        U64.Insts.CoreHashHash core.cmp.EqU64 BI (.Pending (ovm k c h) k) = ok ⟨⟨s, 0⟩⟩ := by
  rw [storage.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next_loop]
  simp only [get_ovm, bind_tc_ok]
  obtain ⟨e, he, hv⟩ : ∃ e : Slice Std.U64, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U64)) (Std.Array.empty Std.U64) () = ok e ∧
      e.val = [] := by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, Std.Array.empty, Array.to_slice,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
  simp only [he, bind_tc_ok]
  by_cases hc : c.val = []
  · refine ⟨e, by simp [hv, hc], ?_⟩
    simp [hc, core.option.Option.map_or, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, next_loop_iter]
  · refine ⟨c.deref, by simp [alloc.vec.Vec.deref], ?_⟩
    simp [hc, core.option.Option.map_or, core.slice.Slice.iter,
      P.Insts.CoreOpsFunctionFnOnceTupleShared0VecShared0Slice.call_once,
      alloc.vec.Vec.as_slice, alloc.vec.Vec.deref,
      core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, next_loop_iter]

theorem rev_next (s : Slice Std.U64) :
    ∃ s' : Slice Std.U64, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U64)
        ⟨⟨s, 0⟩⟩ = ok (s.val.reverse.head?, ⟨⟨s', 0⟩⟩) ∧ s'.val.reverse = s.val.reverse.tail := by
  by_cases hs : 0 < s.val.length
  · refine ⟨Slice.from (s.val.take (s.val.length - 1)) (by scalar_tac), ?_, ?_⟩
    · simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.slice.iter.IteratorSliceIter.next_back, hs, List.getLast?_eq_getElem?]
    · rw [Slice.from_val]; simp [← List.dropLast_eq_take]
  · have : s.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨s, by simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.slice.iter.IteratorSliceIter.next_back, this], by simp [this]⟩

theorem values_next (v : storage.Values Std.U64 Std.U64 S) (l : List Std.U64) (hv : Rem v l) :
    ∃ v', storage.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
      U64.Insts.CoreHashHash core.cmp.EqU64 BI v = ok (l.head?, v') ∧ Rem v' l.tail := by
  obtain ⟨head, ov⟩ := v
  obtain ⟨t, hl, ht⟩ := hv
  subst hl
  unfold storage.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
  cases head with
  | some x => exact ⟨⟨none, ov⟩, by simp [core.option.Option.take], t, by simp, ht⟩
  | none =>
    obtain ⟨s, hs, hn⟩ : ∃ s : Slice Std.U64, t = s.val.reverse ∧
        storage.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next_loop
          U64.Insts.CoreHashHash core.cmp.EqU64 BI ov = ok ⟨⟨s, 0⟩⟩ := by
      rcases ht with ⟨k, c, h, ho, ht⟩ | ⟨s, ho, ht⟩
      · obtain ⟨s, h1, h2⟩ := next_loop_pending BI k c h
        simp only at ho; subst ho
        exact ⟨s, by rw [ht, h1], h2⟩
      · simp only at ho; subst ho
        exact ⟨s, ht, next_loop_iter BI _⟩
    obtain ⟨s', h1, h2⟩ := rev_next s
    refine ⟨⟨none, .Iter ⟨⟨s', 0⟩⟩⟩, ?_, t.tail, by simp, Or.inr ⟨s', rfl, by rw [hs, h2]⟩⟩
    simp [core.option.Option.take, hn, h1, hs]

theorem values_loop_spec (l : List Std.U64) (seen : alloc.vec.Vec Std.U64)
    (v : storage.Values Std.U64 Std.U64 S) (hv : Rem v l)
    (hf : seen.val.length + l.length ≤ Usize.max) :
    values_loop BI seen v ⦃ r => r.val = seen.val ++ l ⦄ := by
  induction l generalizing seen v with
  | nil =>
    obtain ⟨v', h1, -⟩ := values_next BI v _ hv
    rw [values_loop, h1]; simp
  | cons x xs ih =>
    obtain ⟨v', h1, h2⟩ := values_next BI v _ hv
    rw [values_loop, h1]
    simp only [List.head?_cons, bind_tc_ok]
    simp only [List.length_cons] at hf
    step as ⟨seen1, seen1_post⟩
    refine Std.WP.spec_mono (ih seen1 v' h2 (by simp [seen1_post]; omega)) ?_
    intro r hr
    simp [hr, seen1_post]

theorem values_spec (head key : Std.U64) (c : alloc.vec.Vec Std.U64) (h : S)
    (fits : c.val.length + 1 ≤ Usize.max) :
    values BI (some head) (ovm key c h) key ⦃ r => r.val = orderM head c.val ⦄ := by
  unfold values storage.Values.new
  dsimp only [bind_tc_eq]
  simp only [bind_ok]
  refine Std.WP.spec_mono (values_loop_spec BI (orderM head c.val) _ _
    ⟨c.val.reverse, by simp [orderM], Or.inl ⟨key, c, h, rfl, rfl⟩⟩ (by simp; omega)) ?_
  intro r hr
  simpa using hr

theorem same_values_spec (a b : Slice Std.U64) (h : a.val = b.val) :
    same_values a b ⦃ r => r = true ⦄ := by
  unfold same_values
  simp [LawfulCheck.slice_eq_u64_ok, Slice.eq_iff, h]

@[simp] theorem deref_val (v : alloc.vec.Vec Std.U64) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem too_long_spec (s : Slice Std.U64) :
    too_long s ⦃ b => b = false → s.val.length + 2 ≤ Usize.max ⦄ := by
  unfold too_long
  step*

end commonware_storage.index.formal
