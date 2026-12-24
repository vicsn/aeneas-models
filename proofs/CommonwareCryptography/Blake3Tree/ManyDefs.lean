import CommonwareCryptography.Blake3Tree.Spec

/-! # Units, batches and where the walk of hash_many stands

The units of a list of messages, and what each batch gets from the one walk over the messages.
Checked; nothing here is trusted. -/

namespace Blake3Tree.Many
open Aeneas Aeneas.Std Result
open commonware_cryptography

abbrev Msg := alloc.vec.Vec U8
abbrev Rng := core.ops.range.Range Usize
/-- What `prepare` gives a batch: its range, its messages, and the first units of the first of them
and of the one after the last. -/
abbrev Item := Rng × Rng × Usize × Usize
abbrev Part := Usize × Option Usize × alloc.vec.into_iter.IntoIter (Usize × Array U8 32#usize)
/-- What a batch returns: its whole messages, their digests, and its fragments. -/
abbrev Out := Rng × alloc.vec.Vec blake3.Digest × alloc.vec.Vec Part

/-- Messages as slices of bytes. -/
noncomputable abbrev AsRef := alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8 alloc.alloc.Global

/-- The strategy of the claims. -/
abbrev Cuts := blake3.tree.formal.environment.backend.Cuts
noncomputable abbrev CutsB :=
  blake3.tree.formal.environment.backend.Cuts.Insts.Commonware_parallelStrategy

/-- The kernel of the claims. -/
abbrev Kern := Slice Msg → RustM (alloc.vec.Vec blake3.Digest)
noncomputable abbrev KernB := P.Insts.CoreOpsFunctionFnTupleShared0SliceVecU8VecDigest

/-- Whole chunks of a message. -/
def full (m : Msg) : Nat := m.val.length / 1024

/-- The units of a message. -/
def units (m : Msg) : Nat := max (full m) (if m.val.length = 0 then 0 else 1)

/-- The units of the first `i` messages. -/
def base (ms : List Msg) (i : Nat) : Nat := ((ms.take i).map units).sum

theorem base_zero (ms : List Msg) : base ms 0 = 0 := by simp [base]

theorem base_succ (ms : List Msg) (i : Nat) (h : i < ms.length) :
    base ms (i + 1) = base ms i + units ms[i] := by
  unfold base
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem base_mono (ms : List Msg) {i j : Nat} (h : i ≤ j) : base ms i ≤ base ms j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij; exact Nat.le_refl _
    · have := ih (by omega)
      by_cases hj : j < ms.length
      · rw [base_succ ms j hj]; omega
      · have e1 : ms.take (j + 1) = ms := List.take_of_length_le (by omega)
        have e2 : ms.take j = ms := List.take_of_length_le (by omega)
        have : base ms (j + 1) = base ms j := by simp only [base, e1, e2]
        omega

theorem base_le (ms : List Msg) (i : Nat) : base ms i ≤ base ms ms.length := by
  by_cases h : i ≤ ms.length
  · exact base_mono ms h
  · have e1 : ms.take i = ms := List.take_of_length_le (by omega)
    simp [base, e1]

theorem units_eq_full (m : Msg) (h : 2 ≤ units m) : units m = full m := by
  unfold units at *
  by_cases hm : m.val.length = 0
  · rw [ite_eq_left hm]; omega
  · rw [ite_eq_right hm] at *; omega

/-- Where the walk stands after the units before `s`: message `i` is the next one, and the units
before `s` cover a part of it unless it starts at `s`. -/
structure At (ms : List Msg) (i s : Nat) : Prop where
  le : i ≤ ms.length
  base_le : base ms i ≤ s
  inside : base ms i < s → s < base ms (i + 1)

theorem At.lt {ms : List Msg} {i s : Nat} (h : At ms i s) (hs : s ≤ base ms ms.length)
    (h1 : base ms i < s) : i < ms.length := by
  rcases Nat.lt_or_ge i ms.length with h2 | h2
  · exact h2
  · obtain rfl : i = ms.length := by have := h.le; omega
    omega

/-- The message that the walk stands in has at least two chunks. -/
theorem At.units {ms : List Msg} {i s : Nat} (h : At ms i s) (hs : s ≤ base ms ms.length)
    (h1 : base ms i < s) : base ms (i + 1) = base ms i + full (ms[i]'(h.lt hs h1)) ∧
      2 ≤ full (ms[i]'(h.lt hs h1)) := by
  have h2 := h.inside h1
  have h3 := base_succ ms i (h.lt hs h1)
  have h4 := units_eq_full (ms[i]'(h.lt hs h1)) (by omega)
  omega

/-- `Walk ms i s l`: the items of the batches after the first `s` units, the walk standing at `i`. -/
inductive Walk (ms : List Msg) : Nat → Nat → List Item → Prop where
  | nil (i s : Nat) : i = ms.length → s = base ms ms.length → Walk ms i s []
  | cons (r w : Rng) (b b' : Usize) (l : List Item) : At ms w.start.val r.start.val →
    r.start.val < r.end.val → r.end.val ≤ base ms ms.length → w.start.val ≤ w.end.val →
    b.val = base ms w.start.val → b'.val = base ms w.end.val → Walk ms w.end.val r.end.val l →
    Walk ms w.start.val r.start.val ((r, w, b, b') :: l)

theorem Walk.at {ms : List Msg} {i s : Nat} {l : List Item} (h : Walk ms i s l) : At ms i s := by
  cases h with
  | nil _ _ h1 h2 => subst h1 h2; exact ⟨Nat.le_refl _, Nat.le_refl _, fun h => by omega⟩
  | cons => assumption

/-- The digests of messages. -/
noncomputable def digs (ms : List Msg) : List Cv := ms.map fun m => hashV m.val

/-- The fragment of the message that a batch finds begun, if the message ends in the batch, and the
whole messages after it. -/
def First (ms : List Msg) (r w : Rng) (b : Usize) (w' : Rng) (p : List Part) : Prop :=
  if w.start.val < w.end.val ∧ b.val < r.start.val then
    ∃ (h : w.start.val < ms.length) (c : Usize) (v : alloc.vec.Vec Node),
      w'.start.val = w.start.val + 1 ∧ p = [(w.start, some c, v)] ∧
      c.val = chunks ms[w.start.val].val ∧
      Tiles ms[w.start.val].val (r.start.val - b.val) (chunks ms[w.start.val].val) v.val ∧
      r.start.val - b.val < full ms[w.start.val]
  else w' = w ∧ p = []

/-- The fragment of the message that a batch leaves incomplete. -/
def Last (ms : List Msg) (r w : Rng) (b' : Usize) (p : List Part) : Prop :=
  if b'.val < r.end.val then
    ∃ (h : w.end.val < ms.length) (v : alloc.vec.Vec Node), p = [(w.end, none, v)] ∧
      Tiles ms[w.end.val].val (r.start.val - b'.val) (r.end.val - b'.val) v.val
  else p = []

/-- What a batch returns for its item. -/
def Ret (ms : List Msg) (x : Item) (y : Out) : Prop :=
  ∃ p1 p2, y.2.2.val = p1 ++ p2 ∧ y.1.end = x.2.1.end ∧ y.1.start.val ≤ y.1.end.val ∧
    y.2.1.val = (digs ms).slice y.1.start.val y.1.end.val ∧
    First ms x.1 x.2.1 x.2.2.1 y.1 p1 ∧ Last ms x.1 x.2.1 x.2.2.2 p2

end Blake3Tree.Many

