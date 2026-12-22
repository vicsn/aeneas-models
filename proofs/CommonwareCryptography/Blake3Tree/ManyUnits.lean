import CommonwareCryptography.Blake3Tree.ManyDefs

/-! # The units of a batch and the walk of hash_many

`message_units` and `batch_work` return what `units` and `base` say, and the closure that walks the
messages gives the batches the items of `Walk`. Checked; nothing here is trusted. -/

namespace Blake3Tree.Many
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open Aeneas Aeneas.Std Result
open commonware_cryptography
open Aeneas.Std.core.iter.traits.iterator (Iterator)

theorem eq_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem as_ref_eq (m : Msg) :
    alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref alloc.alloc.Global m = ok (alloc.vec.Vec.deref m) := rfl

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem message_units (m : Msg) :
    ∃ u, blake3.tree.message_units (Slice.len (alloc.vec.Vec.deref m)) = ok u ∧
      u.val = units m := by
  unfold blake3.tree.message_units
  rw [chunk_len]
  obtain ⟨q, hq, hqv⟩ := eq_of_spec (Usize.div_spec (Slice.len (alloc.vec.Vec.deref m))
    (y := 1024#usize) (by simp))
  simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, hq, lift]
  refine ⟨_, rfl, ?_⟩
  have hl : (Slice.len (alloc.vec.Vec.deref m)).val = m.val.length  := by simp [deref_val]
  have h1 : q.val = full m := by rw [hqv, hl]; rfl
  have hf : (core.convert.num.FromUsizeBool.from
      (Slice.len (alloc.vec.Vec.deref m) != 0#usize)).val = if m.val.length = 0 then 0 else 1 := by
    by_cases h0 : m.val.length = 0
    · have : Slice.len (alloc.vec.Vec.deref m) = 0#usize :=
        UScalar.eq_of_val_eq (by rw [hl, h0]; rfl)
      rw [this, ite_eq_left h0]; rfl
    · have : Slice.len (alloc.vec.Vec.deref m) ≠ 0#usize := by
        intro h; rw [h] at hl; exact h0 hl.symm
      rw [ite_eq_right h0]
      simp [this, core.convert.num.FromUsizeBool.from]
  unfold units core.cmp.impls.OrdUsize.max
  rw [← h1, ← hf]
  split
  · rename_i h; rw [UScalar.lt_equiv] at h; omega
  · rename_i h; rw [UScalar.lt_equiv] at h; omega

/-! ## batch_work -/

theorem next_slice {T : Type} (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it =
      if h : it.i < it.slice.val.length then ok (some it.slice.val[it.i], { it with i := it.i + 1 })
      else ok (none, it) := by
  simp only [core.slice.iter.IteratorSliceIter.next]
  split <;> split <;> first | rfl | (simp_all <;> scalar_tac)

theorem batch_work_loop (s : Slice Msg)
    (h2 : ∃ m ∈ s.val, 2 ≤ units m) (n : Nat) : ∀ (i : Nat) (u b : Usize),
    n = s.val.length - i → i ≤ s.val.length → u.val = base s.val i →
    blake3.tree.batch_work_loop AsRef ⟨s, i⟩ u b = ok none ∨
    ∃ v k, blake3.tree.batch_work_loop AsRef ⟨s, i⟩ u b = ok (some (v, k)) ∧
      v.val = base s.val s.val.length := by
  induction n with
  | zero =>
    intro i u b hn hi hu
    obtain rfl : i = s.val.length := by omega
    right
    rw [blake3.tree.batch_work_loop, next_slice]
    simp only [Nat.lt_irrefl, Aeneas.dite_false, bind_tc_ok, bind_ok, uncurry_apply_pair]
    have hpos : u.val ≠ 0 := by
      obtain ⟨m, hm, h2⟩ := h2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have := base_succ s.val j hj
      have := base_le s.val (j + 1)
      omega
    obtain ⟨k, hk, -⟩ := eq_of_spec (core.num.Usize.div_ceil.spec b u hpos)
    exact ⟨u, k, by simp [hk], hu⟩
  | succ n ih =>
    intro i u b hn hi hu
    have hlt : i < s.val.length := by omega
    rw [blake3.tree.batch_work_loop, next_slice]
    simp only [hlt, Aeneas.dite_true, bind_tc_ok, bind_ok, uncurry_apply_pair, as_ref_eq]
    obtain ⟨q, hq, hqv⟩ := message_units s.val[i]
    simp only [hq, bind_tc_ok, bind_ok, uncurry_apply_pair, lift]
    have hs := Usize.checked_add_bv_spec u q
    split at hs
    · rename_i z hz
      simp only [hz, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, bind_ok, uncurry_apply_pair]
      exact ih (i + 1) z _ (by omega) (by omega) (by rw [base_succ _ _ hlt]; omega)
    · rename_i hz
      left
      simp only [hz, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, bind_ok, uncurry_apply_pair]
      rfl

theorem all_small (s : Slice Msg) (n : Nat) : ∀ (i : Nat),
    n = s.val.length - i → i ≤ s.val.length →
    ∃ b it, core.slice.iter.IteratorSliceIter.all
      (blake3.tree.batch_work.closure.Insts.CoreOpsFunctionFnMutTupleShared0MBool AsRef) ⟨s, i⟩ ()
      = ok (b, it) ∧ (b = false → ∃ m ∈ s.val, 2 ≤ units m) := by
  induction n with
  | zero =>
    intro i hn hi
    obtain rfl : i = s.val.length := by omega
    rw [core.slice.iter.IteratorSliceIter.all, next_slice]
    simp only [Nat.lt_irrefl, Aeneas.dite_false, bind_tc_ok, bind_ok, uncurry_apply_pair]
    exact ⟨_, _, rfl, by simp⟩
  | succ n ih =>
    intro i hn hi
    have hlt : i < s.val.length := by omega
    rw [core.slice.iter.IteratorSliceIter.all, next_slice]
    simp only [hlt, Aeneas.dite_true, bind_tc_ok, bind_ok, uncurry_apply_pair, as_ref_eq,
      blake3.tree.batch_work.closure.Insts.CoreOpsFunctionFnMutTupleShared0MBool.call_mut, chunk_len]
    obtain ⟨z, hz, hzv⟩ := eq_of_spec (Usize.mul_spec (x := 2#usize) (y := 1024#usize)
      (by scalar_tac))
    simp only [hz, bind_tc_ok, bind_ok, uncurry_apply_pair]
    have hl : (Slice.len (alloc.vec.Vec.deref s.val[i])).val = s.val[i].val.length := by simp [deref_val]
    split
    · exact ih (i + 1) (by omega) (by omega)
    · rename_i h
      refine ⟨_, _, rfl, fun _ => ⟨s.val[i], List.getElem_mem hlt, ?_⟩⟩
      have : ¬ (Slice.len (alloc.vec.Vec.deref s.val[i])).val < z.val := by
        simpa [UScalar.lt_equiv] using h
      rw [hl, hzv] at this
      simp at this
      unfold units full
      omega

theorem batch_work (s : Slice Msg) :
    blake3.tree.batch_work AsRef s = ok none ∨
    ∃ v k, blake3.tree.batch_work AsRef s = ok (some (v, k)) ∧
      v.val = base s.val s.val.length ∧ 0 < v.val := by
  unfold blake3.tree.batch_work
  obtain ⟨b, it, hb, h2⟩ := all_small s _ 0 rfl (by omega)
  simp only [core.slice.Slice.iter, bind_tc_ok, bind_ok, uncurry_apply_pair, hb]
  cases b with
  | true => left; simp
  | false =>
    have h2 := h2 rfl
    simp only [Bool.false_eq_true, ite_false,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok, bind_ok, uncurry_apply_pair]
    rcases batch_work_loop s h2 _ 0 0#usize 0#usize rfl (by omega) (by simp [base_zero]) with
      h | ⟨v, k, h, hv⟩
    · exact .inl h
    · refine .inr ⟨v, k, h, hv, ?_⟩
      obtain ⟨m, hm, h2⟩ := h2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have := base_succ s.val j hj
      have := base_le s.val (j + 1)
      omega

/-! ## The walk -/

theorem walk_loop (s : Slice Msg) (r : Rng)
    (hr : r.end.val ≤ base s.val s.val.length)
    (hU : base s.val s.val.length ≤ Usize.max) (n : Nat) : ∀ (i b : Usize),
    n = s.val.length - i.val → i.val ≤ s.val.length → b.val = base s.val i.val →
    b.val ≤ r.end.val →
    ∃ j b' : Usize,
      blake3.tree.hash_many.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizeTupleRangeUsizeRangeUsizeUsizeUsize.call_mut_loop
        AsRef i b s r = ok (j, b', r) ∧
      i.val ≤ j.val ∧ b'.val = base s.val j.val ∧ At s.val j.val r.end.val ∧
      (j.val = s.val.length ∨ r.end.val < base s.val (j.val + 1)) := by
  induction n with
  | zero =>
    intro i b hn hi hb hbr
    have hi' : i.val = s.val.length := by omega
    rw [blake3.tree.hash_many.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizeTupleRangeUsizeRangeUsizeUsizeUsize.call_mut_loop]
    have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Msg) s i = ok none := by
      simp [core.slice.Slice.get, core.slice.index.Usize.get, hi']
    simp only [hg, bind_tc_ok, bind_ok, uncurry_apply_pair]
    refine ⟨i, b, rfl, Nat.le_refl _, hb, ⟨hi, by omega, ?_⟩, .inl hi'⟩
    intro h
    rw [hi'] at h; omega
  | succ n ih =>
    intro i b hn hi hb hbr
    have hlt : i.val < s.val.length := by omega
    rw [blake3.tree.hash_many.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizeTupleRangeUsizeRangeUsizeUsizeUsize.call_mut_loop]
    have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Msg) s i
        = ok (some s.val[i.val]) := by
      simp [core.slice.Slice.get, core.slice.index.Usize.get, hlt]
    obtain ⟨q, hq, hqv⟩ := message_units s.val[i.val]
    have h1 := base_succ s.val i.val hlt
    have h2 := base_le s.val (i.val + 1)
    have h3 := s.property
    have h4 := UScalar.hBounds r.end
    obtain ⟨e, he, hev⟩ := eq_of_spec (Usize.add_spec (x := b) (y := q) (by omega))
    simp only [hg, bind_tc_ok, bind_ok, uncurry_apply_pair, as_ref_eq, hq, he]
    split
    · rename_i h
      have : r.end.val < e.val := by simpa [UScalar.lt_equiv] using h
      exact ⟨i, b, rfl, Nat.le_refl _, hb, ⟨hi, by omega, fun _ => by omega⟩, .inr (by omega)⟩
    · rename_i h
      have h : ¬ r.end.val < e.val := by simpa [UScalar.lt_equiv] using h
      obtain ⟨i2, hi2, hi2v⟩ := eq_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by simp; omega))
      simp only [hi2, bind_tc_ok, bind_ok, uncurry_apply_pair]
      have hi2v : i2.val = i.val + 1 := by simpa using hi2v
      obtain ⟨j, b', h5, h6, h7⟩ := ih i2 e (by omega) (by omega) (by rw [hi2v]; omega) (by omega)
      exact ⟨j, b', h5, by omega, h7⟩

end Blake3Tree.Many

