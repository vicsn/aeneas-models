module
public import CommonwareCryptography.ReedSolomon.Field

/-! # The iterators of production's loops

`next` on the iterators that production's table builders loop over: a mutable slice iterator
whose writes are collected in a back function (`Writes`), and an enumerated slice iterator, also
under `take` and `skip`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section

/-! ## Mutable slice iterators -/

abbrev IterMut (T : Type) := core.slice.iter.IterMut T

/-- A loop over the slice `a` has reached `it`, and `back` writes the elements it has visited:
the new element `j` satisfies `P j`. -/
def Writes {T : Type} [Inhabited T] (a : Slice T) (P : Nat → T → Prop) (it : IterMut T)
    (back : IterMut T → IterMut T) : Prop :=
  it.slice = a ∧ it.i ≤ a.val.length ∧
  ∀ it' : IterMut T, it'.slice.val.length = a.val.length →
    (back it').slice.val.length = a.val.length ∧
    (∀ j < it.i, P j (back it').slice.val[j]!) ∧
    ∀ j, it.i ≤ j → j < a.val.length → (back it').slice.val[j]! = it'.slice.val[j]!

/-- The slice `r` holds elements that satisfy `P`. -/
def Filled {T : Type} [Inhabited T] (a : Slice T) (P : Nat → T → Prop) (r : Slice T) : Prop :=
  r.val.length = a.val.length ∧ ∀ j < a.val.length, P j r.val[j]!

theorem Writes.init {T : Type} [Inhabited T] (a : Slice T) (P : Nat → T → Prop) :
    Writes a P { slice := a } (fun im => im) :=
  ⟨rfl, Nat.zero_le _, fun _ h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ _ => rfl⟩⟩

theorem Writes.done {T : Type} [Inhabited T] {a : Slice T} {P : Nat → T → Prop} {it : IterMut T}
    {back : IterMut T → IterMut T} (h : Writes a P it back) (hi : it.i = a.val.length) :
    Filled a P (back it).slice := by
  obtain ⟨h1, _, h3⟩ := h
  obtain ⟨h4, h5, _⟩ := h3 it (by rw [h1])
  exact ⟨h4, fun j hj => h5 j (by omega)⟩

theorem iter_mut.spec {T : Type} (s : Slice T) :
    core.slice.Slice.iter_mut s ⦃ r => r = ({ slice := s }, fun it => it.slice) ⦄ := by
  simp [core.slice.Slice.iter_mut]

theorem next_mut.spec {T : Type} [Inhabited T] {a : Slice T} {P : Nat → T → Prop}
    {it : IterMut T} {back : IterMut T → IterMut T} (h : Writes a P it back) :
    core.slice.iter.IteratorIterMut.next it ⦃ r => match r.1 with
      | none => it.i = a.val.length ∧ r.2.1 = it ∧ ∀ im, r.2.2 im none = im
      | some x => it.i < a.val.length ∧ x = a.val[it.i]! ∧ r.2.1.i = it.i + 1 ∧
          ∀ y, P it.i y → Writes a P r.2.1 (fun im => back (r.2.2 im (some y))) ⦄ := by
  obtain ⟨rfl, hle, hb⟩ := h
  unfold core.slice.iter.IteratorIterMut.next
  split
  · rename_i hlt
    have hlt' : it.i < it.slice.val.length := by simpa using hlt
    simp only [WP.spec_ok]
    refine ⟨hlt', ?_, trivial, fun y hy => ⟨rfl, hlt', ?_⟩⟩
    · rw [getElem!_pos it.slice.val it.i hlt']
      rfl
    · intro it' hl
      obtain ⟨h1, h2, h3⟩ := hb { it' with slice := it'.slice.setAtNat it.i y } (by simpa using hl)
      have hset := fun j => Slice.getElem!_Nat_setAtNat it'.slice it.i j y (by simpa [hl] using hlt')
      refine ⟨h1, fun j hj => ?_, fun j hj hj' => ?_⟩
      · by_cases hji : j = it.i
        · subst hji
          rw [h3 _ (Nat.le_refl _) hlt']
          have := hset it.i
          simp only [ite_true] at this
          rw [this]
          exact hy
        · exact h2 j (by simp only at hj; omega)
      · simp only at hj
        rw [h3 j (by omega) hj']
        have := hset j
        rw [this]
        simp [show j ≠ it.i by omega]
  · rename_i hge
    have hge' : ¬ it.i < it.slice.val.length := by simpa using hge
    simp only [WP.spec_ok]
    exact ⟨by omega, trivial, fun _ => trivial⟩

/-! ## Enumerated slice iterators -/

abbrev EnumIter :=
  core.iter.adapters.enumerate.Enumerate
    (core.iter.adapters.copied.Copied (core.slice.iter.Iter Std.U16))

/-- The enumerated iterator over `s` is at element `i`. -/
def EnumAt (s : Slice Std.U16) (i : Nat) (e : EnumIter) : Prop :=
  e.iter.it.slice = s ∧ e.iter.it.i = i ∧ e.count.val = i

abbrev CopiedInst :=
  core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter Std.U16) core.marker.CopyU16

theorem EnumAt.init (s : Slice Std.U16) : EnumAt s 0 { iter := ⟨{ slice := s, i := 0 }⟩, count := 0#usize } :=
  ⟨rfl, rfl, rfl⟩

theorem enum_next.spec {s : Slice Std.U16} {i : Nat} {e : EnumIter} (h : EnumAt s i e) :
    core.iter.adapters.enumerate.IteratorEnumerate.next CopiedInst e ⦃ r =>
      if i < s.val.length
      then (∃ c : Std.Usize, r.1 = some (c, s.val[i]!) ∧ c.val = i) ∧ EnumAt s (i + 1) r.2
      else r.1 = none ⦄ := by
  obtain ⟨rfl, rfl, h3⟩ := h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  simp only [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next,
    core.slice.iter.IteratorSliceIter.next]
  by_cases hlt : e.iter.it.i < e.iter.it.slice.val.length
  · have hlt' : e.iter.it.i < e.iter.it.slice.len.val := by simpa using hlt
    have hmax : e.iter.it.slice.val.length ≤ Std.Usize.max := e.iter.it.slice.property
    simp only [hlt', hlt, ↓reduceDIte, ↓reduceIte, bind_ok]
    step as ⟨c, hc⟩
    refine ⟨⟨_, ?_, h3⟩, rfl, rfl, by simp only; omega⟩
    rw [getElem!_pos e.iter.it.slice.val e.iter.it.i hlt]
    rfl
  · have hlt' : ¬ e.iter.it.i < e.iter.it.slice.len.val := by simpa using hlt
    simp [hlt', hlt]

theorem take_next.spec {s : Slice Std.U16} {i : Nat}
    {t : core.iter.adapters.take.Take EnumIter} (h : EnumAt s i t.iter) :
    core.iter.adapters.take.IteratorTake.next (core.iter.traits.iterator.IteratorEnumerate CopiedInst)
      t ⦃ r =>
      if 0 < t.n.val ∧ i < s.val.length
      then (∃ c : Std.Usize, r.1 = some (c, s.val[i]!) ∧ c.val = i) ∧ EnumAt s (i + 1) r.2.iter ∧
        r.2.n.val = t.n.val - 1
      else r.1 = none ⦄ := by
  unfold core.iter.adapters.take.IteratorTake.next
  split
  · rename_i h0
    simp [h0]
  · rename_i h0
    step as ⟨n, hn⟩
    step with enum_next.spec h as ⟨o, e, he⟩
    by_cases hlt : i < s.val.length
    · simp only [hlt, ite_true] at he
      simp only [hlt, and_true, show 0 < t.n.val by omega, ite_true]
      exact ⟨he.1, he.2, by omega⟩
    · simp only [hlt, ite_false] at he
      simp only [hlt, and_false, ite_false]
      exact he

theorem skip_nth.spec {s : Slice Std.U16} (n : Nat) {i : Nat} {e : EnumIter} (h : EnumAt s i e) :
    core.iter.adapters.skip.nth (core.iter.traits.iterator.IteratorEnumerate CopiedInst) n e ⦃ r =>
      if i + n < s.val.length
      then (∃ c : Std.Usize, r.1 = some (c, s.val[i + n]!) ∧ c.val = i + n) ∧ EnumAt s (i + n + 1) r.2
      else r.1 = none ⦄ := by
  induction n generalizing i e with
  | zero => exact enum_next.spec h
  | succ n ih =>
    unfold core.iter.adapters.skip.nth
    step with enum_next.spec h as ⟨o, e1, he⟩
    by_cases hlt : i < s.val.length
    · simp only [hlt, ite_true] at he
      obtain ⟨⟨c, rfl, hc⟩, hat⟩ := he
      have := ih hat
      rw [show i + 1 + n = i + (n + 1) by omega] at this
      exact this
    · simp only [hlt, ite_false] at he
      subst he
      simp [show ¬ i + (n + 1) < s.val.length by omega]

theorem skip_next.spec {s : Slice Std.U16} {i : Nat}
    {t : core.iter.adapters.skip.Skip EnumIter} (h : EnumAt s i t.iter) :
    core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorEnumerate CopiedInst) t ⦃ r =>
      if i + t.n < s.val.length
      then (∃ c : Std.Usize, r.1 = some (c, s.val[i + t.n]!) ∧ c.val = i + t.n) ∧
        EnumAt s (i + t.n + 1) r.2.iter ∧ r.2.n = 0
      else r.1 = none ⦄ := by
  unfold core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next
  step with skip_nth.spec t.n h as ⟨o, e, he⟩
  by_cases hlt : i + t.n < s.val.length
  · simp only [hlt, ite_true] at he ⊢
    exact ⟨he.1, he.2⟩
  · simp only [hlt, ite_false] at he ⊢
    exact he

theorem to_slice_val {T : Type} {n : Std.Usize} (a : Array T n) : a.to_slice.val = a.val := by
  simp [Array.to_slice]

/-- Writing a slice of its length back to an array. -/
theorem from_slice_val {T : Type} {n : Std.Usize} (a : Array T n) (s : Slice T)
    (h : s.val.length = n.val) : (Array.from_slice a s).val = s.val :=
  Array.from_slice_val a s h

end
end commonware_cryptography.reed_solomon.production
