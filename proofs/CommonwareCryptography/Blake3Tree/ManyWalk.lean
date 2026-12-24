import CommonwareCryptography.Blake3Tree.ManyUnits
import CommonwareCryptography.Blake3Tree.Cuts

/-! # The items that prepare gives the batches of hash_many

The iterator that `prepare` returns walks the messages once and yields one item per range, as in
`Walk`. Checked; nothing here is trusted. -/

namespace Blake3Tree.Many
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result
open commonware_cryptography
open Aeneas.Std.core.iter.traits.iterator (Iterator)

theorem next_nil {T : Type} (v : alloc.vec.into_iter.IntoIter T)
    (h : alloc.vec.Vec.val v = []) :
    alloc.vec.into_iter.IteratorIntoIter.next v = ok (none, v) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split <;> simp_all

theorem next_cons {T : Type} (v : alloc.vec.into_iter.IntoIter T) (x : T) (l : List T)
    (h : alloc.vec.Vec.val v = x :: l) :
    ∃ v' : alloc.vec.into_iter.IntoIter T,
      alloc.vec.into_iter.IteratorIntoIter.next v = ok (some x, v') ∧ alloc.vec.Vec.val v' = l := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · simp_all
  · rename_i hd tl h'
    obtain ⟨rfl, rfl⟩ : hd = x ∧ tl = l := by
      have := h'.symm.trans h; simpa using this
    exact ⟨_, rfl, by simp⟩

/-- The iterator that `prepare` returns. -/
noncomputable abbrev PrepIter :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorVecIntoIter Rng)
    (blake3.tree.hash_many.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizeTupleRangeUsizeRangeUsizeUsizeUsize
      Ref AsRef KernB CutsB)

theorem prepare_yields (s : Slice Msg)
    (hU : base s.val s.val.length ≤ Usize.max) {a e : Nat} {rs : List Rng} (hc : Chain a e rs) :
    e = base s.val s.val.length → ∀ (i b : Usize) (v : alloc.vec.into_iter.IntoIter Rng),
    At s.val i.val a → (a = e → i.val = s.val.length) → b.val = base s.val i.val → alloc.vec.Vec.val v = rs →
    ∃ l, Walk s.val i.val a l ∧ l.length = rs.length ∧
      Iterator.Yields PrepIter ⟨v, (i, b, s)⟩ l := by
  induction hc with
  | nil a =>
    intro he i b v hat hend hb hv
    refine ⟨[], .nil _ _ (hend rfl) he, rfl, .nil _ ⟨v, (i, b, s)⟩ ?_⟩
    simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      next_nil v hv, bind_tc_ok, bind_ok, uncurry_apply_pair]
  | cons r e rs h1 h2 _ ih =>
    intro he i b v hat _ hb hv
    obtain ⟨v', hn, hv'⟩ := next_cons v r rs hv
    have := hat.base_le
    obtain ⟨j, b', hw, hij, hb', hat', hj⟩ := walk_loop s r (by omega) hU _ i b rfl hat.le hb
      (by omega)
    obtain ⟨l, hl, hll, hy⟩ := ih he j b' v' hat' (fun h => by
      have := base_le s.val (j.val + 1)
      omega) hb' hv'
    refine ⟨(r, ⟨i, j⟩, b, b') :: l, ?_, by simp [hll], .cons _ ⟨v', (j, b', s)⟩ _ _ ?_ hy⟩
    · exact Walk.cons r ⟨i, j⟩ b b' l hat h1 (by omega) hij hb hb' hl
    · simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
        hn, bind_tc_ok, bind_ok, uncurry_apply_pair,
        blake3.tree.hash_many.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizeTupleRangeUsizeRangeUsizeUsizeUsize.call_mut,
        hw]
      rfl

end Blake3Tree.Many

