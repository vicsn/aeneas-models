module
public import CommonwareCryptography.ReedSolomon.Production.Lanes
public import CommonwareCryptography.ReedSolomon.Chunk

/-! # Equations for iterators, arithmetic and elements

The loops of production run on iterators. These lemmas give the value that each step returns, as an
equation to rewrite with. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
open commonware_cryptography.reed_solomon.scalar
@[expose] public section
noncomputable section

/-! ## Iterators -/

theorem next_mut_some {T : Type} [Inhabited T] (it : core.slice.iter.IterMut T)
    (h : it.i < it.slice.val.length) :
    core.slice.iter.IteratorIterMut.next it =
      .ok (some it.slice.val[it.i]!, { it with i := it.i + 1 }, fun it' x =>
        match x with
        | none => it'
        | some x => { it' with slice := it'.slice.setAtNat it.i x }) := by
  unfold core.slice.iter.IteratorIterMut.next
  have h' : it.i < it.slice.len.val := by simpa using h
  rw [dite_eq_left h', getElem!_pos it.slice.val it.i h]
  rfl

theorem next_mut_none {T : Type} (it : core.slice.iter.IterMut T)
    (h : it.slice.val.length ≤ it.i) :
    core.slice.iter.IteratorIterMut.next it = .ok (none, it, fun it' _ => it') := by
  unfold core.slice.iter.IteratorIterMut.next
  have h' : ¬ it.i < it.slice.len.val := by simpa using h
  rw [dite_eq_right h']

theorem next_some {T : Type} [Inhabited T] (it : core.slice.iter.Iter T)
    (h : it.i < it.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next it =
      .ok (some it.slice.val[it.i]!, { it with i := it.i + 1 }) := by
  unfold core.slice.iter.IteratorSliceIter.next
  have h' : it.i < it.slice.len.val := by simpa using h
  rw [dite_eq_left h', getElem!_pos it.slice.val it.i h]
  rfl

theorem range_next_some (r : core.ops.range.Range Std.Usize) (h : r.start.val < r.end.val) :
    ∃ s : Std.Usize, s.val = r.start.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize r =
        .ok (some r.start, { start := s, «end» := r.end }) := by
  obtain ⟨⟨o, r'⟩, he, h1, h2, h3⟩ := exists_of_spec
    (core.iter.range.IteratorRange.next_UScalar_some_spec (cloneInst := core.clone.CloneUsize)
      (partialOrdInst := core.cmp.PartialOrdUsize) (fun _ => rfl) (fun _ _ => rfl) r h)
  refine ⟨r'.start, h2, ?_⟩
  rw [← h3, ← h1]
  exact he

theorem range_next_none (r : core.ops.range.Range Std.Usize) (h : r.end.val ≤ r.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r = .ok (none, r) := by
  obtain ⟨⟨o, r'⟩, he, h1, h2⟩ := exists_of_spec
    (core.iter.range.IteratorRange.next_UScalar_none_spec (cloneInst := core.clone.CloneUsize)
      (partialOrdInst := core.cmp.PartialOrdUsize) (fun _ _ => rfl) r h)
  subst h1 h2
  exact he

/-! ## Arithmetic -/

theorem add_ok (x y : Std.Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Std.Usize, (x + y : RustM Std.Usize) = .ok z ∧ z.val = x.val + y.val :=
  exists_of_spec (Usize.add_spec h)

theorem sub_ok (x y : Std.Usize) (h : y.val ≤ x.val) :
    ∃ z : Std.Usize, (x - y : RustM Std.Usize) = .ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, h1, h2⟩ := exists_of_spec (Usize.sub_spec h)
  exact ⟨z, h1, by omega⟩

theorem mul_ok (x y : Std.Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z : Std.Usize, (x * y : RustM Std.Usize) = .ok z ∧ z.val = x.val * y.val :=
  exists_of_spec (Usize.mul_spec h)

theorem max_ge : 4294967295 ≤ Usize.max := by scalar_tac

/-! ## Elements -/

/-- The element with low byte `lo` and high byte `hi`. -/
def pair (lo hi : Std.U8) : Std.U16 := ⟨(hi.bv ++ lo.bv : BitVec (8 + 8))⟩

theorem elemU_eq (c : Chunk) (j : Nat) : elemU c j = pair (c.val[j]!) (c.val[j + 32]!) := rfl

theorem pair_val (lo hi : Std.U8) : (pair lo hi).val = lo.val + 256 * hi.val := by
  show (hi.bv ++ lo.bv : BitVec (8 + 8)).toNat = _
  rw [BitVec.toNat_append_eq_mul_add]
  show hi.val * 2 ^ 8 + lo.val = _
  omega

theorem pair_xor (a b c d : Std.U8) : pair (a ^^^ c) (b ^^^ d) = pair a b ^^^ pair c d := by
  apply UScalar.eq_of_val_eq
  show ((b.bv ^^^ d.bv) ++ (a.bv ^^^ c.bv) : BitVec (8 + 8)).toNat =
    ((b.bv ++ a.bv : BitVec (8 + 8)) ^^^ (d.bv ++ c.bv : BitVec (8 + 8))).toNat
  rw [BitVec.xor_append]

/-- Writing the two bytes of an element. -/
theorem pair_split (p : Std.U16) (lo hi : Std.U8) (h1 : lo.val = p.val % 256)
    (h2 : hi.val = p.val / 256) : pair lo hi = p := by
  apply UScalar.eq_of_val_eq
  rw [pair_val]
  omega

theorem elemU_val (c : Chunk) (j : Nat) : (elemU c j).val = chunk.elem c j := by
  rw [elemU_eq, pair_val]
  rfl

theorem elemU_zero (j : Nat) (hj : j < 32) : elemU zeroChunk j = 0#u16 := by
  have h : ∀ i < 64, (zeroChunk.val[i]!) = 0#u8 := by
    intro i hi
    have e : zeroChunk.val = List.replicate 64 0#u8 := by
      unfold zeroChunk Array.repeat
      rfl
    rw [e, getElem!_pos _ i (by rw [List.length_replicate]; exact hi), List.getElem_replicate]
  rw [elemU_eq, h j (by omega), h (j + 32) (by omega)]
  rfl

/-- The model's `element` reads `elemU`. -/
theorem element_eq (c : Chunk) (j : Std.Usize) (hj : j.val < 32) :
    lawful.environment.model.tables.element c j = .ok (elemU c j.val) := by
  apply ok_of_spec
  apply WP.spec_mono (chunk.element.spec c j hj)
  intro r hr
  apply UScalar.eq_of_val_eq
  rw [hr, elemU_val]

/-- `tables::mul` always returns: its value is `mulU`. -/
theorem mul_eq (t : ExpLog) (x l : Std.U16) :
    engine.tables.mul x l t.exp t.log = .ok (mulU t x l) := by
  have h : engine.tables.mul x l t.exp t.log ⦃ _ => True ⦄ := by
    unfold engine.tables.mul
    step*
  obtain ⟨y, hy, -⟩ := exists_of_spec h
  unfold mulU
  rw [hy, Result.match.ok]

/-- The tables of an engine satisfy the specification of the generators. -/
theorem EngineOk.tableSpec {e : Eng} {t : ExpLog} (h : EngineOk e t) : TableSpec t.exp t.log := by
  obtain ⟨y, hy, hs⟩ := exists_of_spec tables.spec
  rw [h.tables, Result.ok.injEq] at hy
  rw [hy]
  exact hs

theorem mulU_val {t : ExpLog} (h : TableSpec t.exp t.log) (x l : Std.U16) :
    (mulU t x l).val = fmul x.val l.val := by
  obtain ⟨y, hy, hs⟩ := exists_of_spec (mul.spec x l t.exp t.log h)
  rw [mul_eq, Result.ok.injEq] at hy
  rw [hy, hs]

/-- The nibble tables of the engine for the logarithm `l`. -/
theorem EngineOk.lut {e : Eng} {t : ExpLog} (h : EngineOk e t) (l : Std.U16) :
    LutSpec (e.mul16.val[l.val]!) l.val := by
  obtain ⟨y, hy, hs⟩ := exists_of_spec (mul16_entry.spec l t.exp t.log h.tableSpec)
  rw [h.mul16, Result.ok.injEq] at hy
  rw [hy]
  exact hs

end
end
end commonware_cryptography.reed_solomon.production
