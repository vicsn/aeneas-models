import CommonwareCryptography.Blake3Tree.Spec

/-! # The strategy of the claims, and iterators

`Cuts.ranges` splits a run into consecutive nonempty ranges. `Flatten` yields the items of the
inner iterators in order. `same` accepts equal digests. Checked; nothing here is trusted. -/

namespace Blake3Tree
open Aeneas Aeneas.Std Result
open commonware_cryptography commonware_cryptography.blake3.tree.formal.environment
open Aeneas.Std.core.iter.traits.iterator (Iterator)

/-- Consecutive nonempty ranges from `a` to `b`. -/
inductive Chain : Nat → Nat → List (core.ops.range.Range Usize) → Prop where
  | nil (a : Nat) : Chain a a []
  | cons (r : core.ops.range.Range Usize) (b : Nat) (l : List (core.ops.range.Range Usize)) :
    r.start.val < r.end.val → r.end.val ≤ b → Chain r.end.val b l → Chain r.start.val b (r :: l)

theorem Chain.push {a b : Nat} {l : List (core.ops.range.Range Usize)} (h : Chain a b l)
    (r : core.ops.range.Range Usize) (hr : r.start.val = b) (hlt : r.start.val < r.end.val) :
    Chain a r.end.val (l ++ [r]) := by
  induction h with
  | nil a => exact hr ▸ .cons r _ [] hlt (Nat.le_refl _) (.nil _)
  | cons r' b l h1 h2 _ ih => exact .cons r' _ _ h1 (by omega) (ih hr)

theorem Chain.length_le {a b : Nat} {l : List (core.ops.range.Range Usize)} (h : Chain a b l) :
    a + l.length ≤ b := by
  induction h with
  | nil => simp
  | cons r b l h1 h2 _ ih => simp only [List.length_cons]; omega

namespace TreeCuts

theorem ranges_loop (cuts : alloc.vec.Vec Usize) (len : Usize) (n : Nat) :
    ∀ (v : alloc.vec.Vec (core.ops.range.Range Usize)) (start i : Usize),
    cuts.val.length - i.val = n → start.val < len.val → Chain 0 start.val v.val →
    ∃ w s, backend.Cuts.ranges_loop cuts len v start i = ok (w, s) ∧ s.val < len.val ∧
      Chain 0 s.val w.val := by
  induction n with
  | zero =>
    intro v start i h hs hc
    refine ⟨v, start, ?_, hs, hc⟩
    rw [backend.Cuts.ranges_loop]
    rw [ite_eq_right (by scalar_tac)]
  | succ n ih =>
    intro v start i h hs hc
    have hi : i.val < cuts.val.length := by omega
    have hcl := cuts.property
    have hv := hc.length_le
    obtain ⟨j, hj, hj'⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hj' : j.val = i.val + 1 := hj'
    obtain ⟨cut, hcut, -⟩ := of_spec (alloc.vec.Vec.index_usize_spec cuts i (by simpa using hi))
    rw [backend.Cuts.ranges_loop]
    rw [ite_eq_left (by scalar_tac)]
    simp only [alloc.vec.Vec.index_slice_index, hcut, bind_ok]
    by_cases h1 : start < cut
    · by_cases h2 : cut < len
      · obtain ⟨v1, h3, h3'⟩ := of_spec (alloc.vec.Vec.push_spec v
          ({ start, «end» := cut } : core.ops.range.Range Usize) (by scalar_tac))
        obtain ⟨w, s, e, h4⟩ := ih v1 cut j (by omega) (by scalar_tac)
          (by rw [h3']; exact hc.push { start, «end» := cut } rfl (by simpa using h1))
        exact ⟨w, s, by simp only [h1, h2, ite_true, h3, bind_ok, uncurry_apply_pair, hj, e], h4⟩
      · obtain ⟨w, s, e, h4⟩ := ih v start j (by omega) hs hc
        exact ⟨w, s, by simp only [h1, h2, ite_true, ite_false, bind_ok, uncurry_apply_pair, hj, e], h4⟩
    · obtain ⟨w, s, e, h4⟩ := ih v start j (by omega) hs hc
      exact ⟨w, s, by simp only [h1, ite_false, bind_ok, uncurry_apply_pair, hj, e], h4⟩

theorem ranges (cuts : backend.Cuts) (len : Usize) (h : 0 < len.val) :
    ∃ v, backend.Cuts.ranges cuts len = ok v ∧ Chain 0 len.val v.val := by
  obtain ⟨w, s, e, h1, h2⟩ := ranges_loop cuts len _
    (alloc.vec.Vec.new (core.ops.range.Range Usize)) 0#usize 0#usize rfl (by simpa using h)
    (by simpa using Chain.nil 0)
  have := h2.length_le
  obtain ⟨v, h3, h3'⟩ := of_spec (alloc.vec.Vec.push_spec w
    ({ start := s, «end» := len } : core.ops.range.Range Usize) (by scalar_tac))
  refine ⟨v, ?_, by rw [h3']; exact h2.push { start := s, «end» := len } rfl h1⟩
  unfold backend.Cuts.ranges
  rw [e]
  simp only [bind_ok, uncurry_apply_pair, h3]

theorem same_loop (d : Cv) (n : Nat) : ∀ i : Usize, 32 - i.val = n →
    harness.same_loop d d i = ok true := by
  induction n with
  | zero =>
    intro i h
    rw [harness.same_loop, ite_eq_right (by scalar_tac)]
  | succ n ih =>
    intro i h
    obtain ⟨x, hx, -⟩ := of_spec (Array.index_usize_spec d i (by simp; scalar_tac))
    obtain ⟨j, hj, hj'⟩ := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [harness.same_loop, ite_eq_left (by scalar_tac)]
    simp only [hx, hj, bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact ih j (by scalar_tac)

theorem same (d : Cv) : harness.same d d = ok true := same_loop d _ _ rfl

/-! ## Flatten -/

theorem yields_congr {I T : Type} {inst : Iterator I T} {a b : I} {l : List T}
    (h : inst.next a = inst.next b) (hb : Iterator.Yields inst b l) : Iterator.Yields inst a l := by
  cases hb with
  | nil _ it' hn => exact .nil _ it' (h.trans hn)
  | cons _ it' x l hn hl => exact .cons _ it' x l (h.trans hn) hl

section
variable {I Item T U : Type} (iterInst : Iterator I Item)
  (intoInst : core.iter.traits.collect.IntoIterator Item T U) (innerInst : Iterator U T)

abbrev flat := core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator iterInst
  intoInst innerInst

theorem flatten_front (it : Option I) {u : U} {l rest : List T}
    (h : Iterator.Yields innerInst u l)
    (hr : Iterator.Yields (flat iterInst intoInst innerInst) ⟨it, none⟩ rest) :
    Iterator.Yields (flat iterInst intoInst innerInst) ⟨it, some u⟩ (l ++ rest) := by
  induction h with
  | nil u u' hn =>
    refine yields_congr ?_ hr
    show core.iter.adapters.flatten.IteratorFlatten.next _ _ _ _ =
      core.iter.adapters.flatten.IteratorFlatten.next _ _ _ _
    rw [core.iter.adapters.flatten.IteratorFlatten.next.eq_1]
    simp only [hn, bind_ok, uncurry_apply_pair]
  | cons u u' x l hn _ ih =>
    refine .cons _ ⟨it, some u'⟩ x _ ?_ ih
    show core.iter.adapters.flatten.IteratorFlatten.next _ _ _ _ = _
    rw [core.iter.adapters.flatten.IteratorFlatten.next.eq_1]
    simp only [hn, bind_ok, uncurry_apply_pair]

/-- `Flatten` of an iterator that yields `l`, whose items `x` become iterators that yield
`f x`. -/
theorem flatten {it : I} {l : List Item} (h : Iterator.Yields iterInst it l) (f : Item → List T)
    (hf : ∀ x ∈ l, ∃ u, intoInst.into_iter x = ok u ∧ Iterator.Yields innerInst u (f x)) :
    Iterator.Yields (flat iterInst intoInst innerInst) ⟨some it, none⟩ (l.flatMap f) := by
  induction h with
  | nil it it' hn =>
    refine .nil _ ⟨none, none⟩ ?_
    show core.iter.adapters.flatten.IteratorFlatten.next _ _ _ _ = _
    rw [core.iter.adapters.flatten.IteratorFlatten.next.eq_1]
    simp only [hn, bind_ok, uncurry_apply_pair]
  | cons it it' x l hn _ ih =>
    obtain ⟨u, hu, hy⟩ := hf x (by simp)
    rw [List.flatMap_cons]
    refine yields_congr ?_ (flatten_front iterInst intoInst innerInst (some it') hy
      (ih fun y hy => hf y (by simp [hy])))
    show core.iter.adapters.flatten.IteratorFlatten.next _ _ _ _ =
      core.iter.adapters.flatten.IteratorFlatten.next _ _ _ _
    rw [core.iter.adapters.flatten.IteratorFlatten.next.eq_1]
    simp only [hn, hu, bind_ok, uncurry_apply_pair]

end

end TreeCuts
end Blake3Tree
