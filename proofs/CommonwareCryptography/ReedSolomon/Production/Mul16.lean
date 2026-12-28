module
public import CommonwareCryptography.ReedSolomon.Production.ExpLog
public import CommonwareCryptography.ReedSolomon.Scalar

/-! # Production's multiplication tables

Entry `log_m` of `get_mul16` is the lookup table that the model's `mul16_entry` returns. Checked;
nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.bits commonware_cryptography.reed_solomon.reference
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
open commonware_cryptography.reed_solomon.scalar
@[expose] public section

/-- One row of the lookups: entry `k` is the product of `c k`. -/
abbrev RowSpec (c n k : Nat) (x : Std.U16) : Prop := x.val = fmul (c * k) n

theorem shl_u16_val (i i3 : Std.Usize) (c s : Nat) (hc : 2 ^ s = c) (hc' : c ≤ 4096)
    (hi : i.val < 16) (h : i3.val = i.val <<< s % Std.Usize.size) :
    (UScalar.cast .U16 i3).val = c * i.val := by
  have hsz := usize_size_ge
  have hm : i.val * c ≤ 15 * c := Nat.mul_le_mul_right _ (by omega)
  have e : i3.val = c * i.val := by
    rw [h, Nat.shiftLeft_eq, hc, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [UScalar.cast_val_eq, e]
  change _ % 2 ^ 16 = _
  rw [Nat.mul_comm] at hm
  omega

theorem mul16_loop0_loop0.spec (exp log : Table) (h : TableSpec exp log) (log_m : Std.U16)
    (a0 a1 a2 a3 : Slice Std.U16) (l0 : a0.val.length = 16) (l1 : a1.val.length = 16)
    (l2 : a2.val.length = 16) (l3 : a3.val.length = 16) (t0 t1 t2 t3 : IterMut Std.U16)
    (b0 b1 b2 b3 : IterMut Std.U16 → IterMut Std.U16) (i : Std.Usize)
    (i0 : t0.i = i.val) (i1 : t1.i = i.val) (i2 : t2.i = i.val) (i3 : t3.i = i.val)
    (h0 : Writes a0 (RowSpec 1 log_m.val) t0 b0) (h1 : Writes a1 (RowSpec 16 log_m.val) t1 b1)
    (h2 : Writes a2 (RowSpec 256 log_m.val) t2 b2) (h3 : Writes a3 (RowSpec 4096 log_m.val) t3 b3) :
    engine.tables.initialize_mul16_loop0_loop0 t0 b0 b1 b2 b3 exp log log_m t1 t2 t3 i ⦃ r =>
      Filled a0 (RowSpec 1 log_m.val) (r.2.2.2.2.1 r.1).slice ∧
      Filled a1 (RowSpec 16 log_m.val) (r.2.2.2.2.2.1 r.2.1).slice ∧
      Filled a2 (RowSpec 256 log_m.val) (r.2.2.2.2.2.2.1 r.2.2.1).slice ∧
      Filled a3 (RowSpec 4096 log_m.val) (r.2.2.2.2.2.2.2 r.2.2.2.1).slice ⦄ := by
  unfold engine.tables.initialize_mul16_loop0_loop0
  have hnb := numBits_ge
  have hsz := usize_size_ge
  step with next_mut.spec h0 as ⟨o0, s0, n0, q0⟩
  cases o0 with
  | none =>
    obtain ⟨e0, rfl, e⟩ := q0
    simp only [WP.spec_ok, e]
    exact ⟨h0.done e0, h1.done (by omega), h2.done (by omega), h3.done (by omega)⟩
  | some x0 =>
    obtain ⟨e0, -, j0, u0⟩ := q0
    simp only []
    step with next_mut.spec h1 as ⟨o1, s1, n1, q1⟩
    cases o1 with
    | none => exact absurd q1.1 (by omega)
    | some x1 =>
    obtain ⟨-, -, j1, u1⟩ := q1
    simp only []
    step with next_mut.spec h2 as ⟨o2, s2, n2, q2⟩
    cases o2 with
    | none => exact absurd q2.1 (by omega)
    | some x2 =>
    obtain ⟨-, -, j2, u2⟩ := q2
    simp only []
    step with next_mut.spec h3 as ⟨o3, s3, n3, q3⟩
    cases o3 with
    | none => exact absurd q3.1 (by omega)
    | some x3 =>
    obtain ⟨-, -, j3, u3⟩ := q3
    simp only []
    have hi : i.val < 16 := by omega
    step as ⟨i', hi'⟩
    step as ⟨c0, hc0⟩
    step with mul.spec c0 log_m exp log h as ⟨y0, hy0⟩
    step as ⟨k1, hk1⟩
    step as ⟨c1, hc1⟩
    step with mul.spec c1 log_m exp log h as ⟨y1, hy1⟩
    step as ⟨k2, hk2⟩
    step as ⟨c2, hc2⟩
    step with mul.spec c2 log_m exp log h as ⟨y2, hy2⟩
    step as ⟨k3, hk3⟩
    step as ⟨c3, hc3⟩
    step with mul.spec c3 log_m exp log h as ⟨y3, hy3⟩
    have hdec : 16 - i'.val < 16 - i.val := by omega
    refine mul16_loop0_loop0.spec exp log h log_m a0 a1 a2 a3 l0 l1 l2 l3 s0 s1 s2 s3 _ _ _ _ i'
      (by omega) (by omega) (by omega) (by omega) (u0 y0 ?_) (u1 y1 ?_) (u2 y2 ?_) (u3 y3 ?_)
    · show y0.val = _
      rw [hy0, hc0, i0, Nat.one_mul, UScalar.cast_val_eq]
      congr 1
      exact Nat.mod_eq_of_lt (by change _ < 2 ^ 16; omega)
    · show y1.val = _
      rw [hy1, hc1, i1, shl_u16_val i k1 16 4 rfl (by decide) hi hk1]
    · show y2.val = _
      rw [hy2, hc2, i2, shl_u16_val i k2 256 8 rfl (by decide) hi hk2]
    · show y3.val = _
      rw [hy3, hc3, i3, shl_u16_val i k3 4096 12 rfl (by decide) hi hk3]
termination_by 16 - i.val
decreasing_by exact hdec

theorem single_set {T : Type} (s : Slice T) (h : s.val.length = 1) (x : T) :
    (s.set 0#usize x).val = [x] := by
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h
  simp [hy]

theorem row_filled (row : Array Std.U16 16#usize) (s : Slice Std.U16) (c n k : Nat)
    (h : Filled row.to_slice (RowSpec c n) s) (hk : k < 16) :
    (((row.from_slice s).val)[k]!).val = fmul (c * k) n := by
  rw [from_slice_val _ _ (by rw [h.1]; simp [Array.to_slice])]
  exact h.2 k (by simpa [Array.to_slice] using hk)

theorem mul16_loop0.spec (iter : core.ops.range.RangeInclusive Std.U16) (exp log : Table)
    (h : TableSpec exp log) (v : alloc.vec.Vec Lut) (c : Nat) (hv : v.val.length = 65536)
    (he : iter.end.val = 65535)
    (hc : (iter.exhausted = false ∧ iter.start.val = c) ∨ (iter.exhausted = true ∧ c = 65536))
    (hinv : ∀ k (hk : k < v.val.length), k < c → LutSpec v.val[k] k) :
    engine.tables.initialize_mul16_loop0 iter exp log v ⦃ r => r.val.length = 65536 ∧
      ∀ k (hk : k < r.val.length), LutSpec r.val[k] k ⦄ := by
  unfold engine.tables.initialize_mul16_loop0
  have hst : iter.start.val < 65536 := by scalar_tac
  step as ⟨o, iter1, ho⟩
  by_cases hx : iter.exhausted = true
  · simp only [hx, true_or, ite_true] at ho
    obtain ⟨rfl, _⟩ := ho
    have : c = 65536 := by
      rcases hc with hc | hc
      · rw [hx] at hc
        exact absurd hc.1 (by decide)
      · exact hc.2
    simp only [WP.spec_ok]
    exact ⟨hv, fun k hk => hinv k hk (by omega)⟩
  · have hc' : iter.start.val = c := by
      rcases hc with hc | hc
      · exact hc.2
      · exact absurd hc.1 hx
    have hge : ¬ iter.end.val < iter.start.val := by omega
    simp only [hx, hge, or_false, Bool.false_eq_true, ite_false] at ho
    have ho' : o = some iter.start ∧ iter1.end.val = 65535 ∧
        ((iter1.exhausted = false ∧ iter1.start.val = c + 1) ∨
          (iter1.exhausted = true ∧ c + 1 = 65536)) := by
      split at ho
      · exact ⟨ho.1, by rw [ho.2.2.1, he], Or.inl ⟨ho.2.2.2, by omega⟩⟩
      · exact ⟨ho.1, by rw [ho.2.2.1, he], Or.inr ⟨ho.2.2.2, by omega⟩⟩
    obtain ⟨rfl, he1, hc1⟩ := ho'
    simp only [lift, bind_ok]
    have hiv : (UScalar.cast .Usize iter.start).val = c := by rw [U16.cast_Usize_val_eq, hc']
    step as ⟨lut, back, hlut, hback⟩
    simp only [Array.to_slice_mut, bind_ok]
    have l4 : lut.to_slice.val.length = 4 := by simp [Array.to_slice]
    step as ⟨s1, s2, sb, p1, p2, p3, p4, psb⟩
    simp only [Slice.length] at p1 p2 psb
    step as ⟨s3, s4, sb1, p1', p2', p3', p4', psb1⟩
    simp only [Slice.length] at p1' p2' psb1
    step as ⟨s5, s6, sb2, p1'', p2'', p3'', p4'', psb2⟩
    simp only [Slice.length] at p1'' p2'' psb2
    have n1 : s1.val.length = 1 := p1
    have n3 : s3.val.length = 1 := p1'
    have n5 : s5.val.length = 1 := p1''
    have n2 : s2.val.length = 3 := by rw [p2, l4]
    have n4 : s4.val.length = 2 := by rw [p2', n2]
    have n6 : s6.val.length = 1 := by rw [p2'', n4]
    step as ⟨row0, bk0, _, hbk0⟩
    step as ⟨row1, bk1, _, hbk1⟩
    step as ⟨row2, bk2, _, hbk2⟩
    step as ⟨row3, bk3, _, hbk3⟩
    simp only [core.slice.Slice.iter_mut, bind_ok]
    step with mul16_loop0_loop0.spec exp log h iter.start row0.to_slice row1.to_slice
      row2.to_slice row3.to_slice (by simp [Array.to_slice]) (by simp [Array.to_slice])
      (by simp [Array.to_slice]) (by simp [Array.to_slice]) _ _ _ _ _ _ _ _ 0#usize rfl rfl rfl rfl
      (Writes.init _ _) (Writes.init _ _) (Writes.init _ _) (Writes.init _ _)
      as ⟨im, im1, im2, im3, g, g1, g2, g3, f0, f1, f2, f3⟩
    generalize ha0 : Array.from_slice row0 (g im).slice = r0
    generalize ha1 : Array.from_slice row1 (g1 im1).slice = r1
    generalize ha2 : Array.from_slice row2 (g2 im2).slice = r2
    generalize ha3 : Array.from_slice row3 (g3 im3).slice = r3
    have w0 : (bk0 r0).val = [r0] := by rw [hbk0]; exact single_set _ n1 _
    have w1 : (bk1 r1).val = [r1] := by rw [hbk1]; exact single_set _ n3 _
    have w2 : (bk2 r2).val = [r2] := by rw [hbk2]; exact single_set _ n5 _
    have w3 : (bk3 r3).val = [r3] := by rw [hbk3]; exact single_set _ n6 _
    have v2 := (psb2 (bk2 r2) (bk3 r3) (by rw [w2]; rfl) (by rw [w3, n4]; rfl)).1
    rw [w2, w3] at v2
    have v1 := (psb1 (bk1 r1) (sb2 (bk2 r2, bk3 r3)) (by rw [w1]; rfl) (by rw [v2, n2]; rfl)).1
    rw [w1, v2] at v1
    have v0 := (psb (bk0 r0) (sb1 (bk1 r1, sb2 (bk2 r2, bk3 r3))) (by rw [w0]; rfl)
      (by rw [v1, l4]; rfl)).1
    rw [w0, v1] at v0
    generalize hs : sb (bk0 r0, sb1 (bk1 r1, sb2 (bk2 r2, bk3 r3))) = s at v0 ⊢
    have hlv : (Array.from_slice lut s).val = [r0, r1, r2, r3] := by
      rw [from_slice_val _ _ (by rw [v0]; rfl), v0]
      rfl
    have hspec : LutSpec (Array.from_slice lut s) c := by
      intro k hk
      unfold ent
      rw [hlv, ← hc', ← ha0, ← ha1, ← ha2, ← ha3]
      refine ⟨?_, row_filled _ _ _ _ _ f1 hk, row_filled _ _ _ _ _ f2 hk,
        row_filled _ _ _ _ _ f3 hk⟩
      have := row_filled _ _ _ _ _ f0 hk
      rw [Nat.one_mul] at this
      exact this
    refine mul16_loop0.spec iter1 exp log h _ (c + 1) ?_ he1 hc1 ?_
    · rw [hback]
      simpa using hv
    · intro k hk hkc
      simp only [hback, alloc.vec.Vec.set_val_eq, hiv]
      by_cases hkc' : k = c
      · subst hkc'
        simpa using hspec
      · simp only [hback, alloc.vec.Vec.set_val_eq, List.length_set] at hk
        rw [List.getElem_set_ne (by omega)]
        exact hinv k hk (by omega)
termination_by 65536 - c
decreasing_by omega

/-- A clone of an array is the array. -/
theorem clone_array_eq {T : Type} {n : Std.Usize} (inst : core.clone.Clone T)
    (h : ∀ x, inst.clone x = .ok x) (a : Array T n) :
    (core.clone.CloneArray n inst).clone a = .ok a := by
  apply ok_of_spec
  exact WP.spec_mono (core.array.CloneArray.clone_spec inst a (fun x _ => h x))
    (fun _ h => h.symm)

/-- A vector of `N` elements as a boxed array. -/
theorem box_array {T : Type} (N : Std.Usize) (s : Slice T) (h : s.val.length = N.val) :
    ∃ r : Array T N, BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from N s =
      .ok (.Ok r) ∧ r.val = s.val := by
  refine ⟨.from s.val h, ?_, by simp⟩
  simp only [BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from, h, ↓reduceDIte]

abbrev Mul16T := Array Lut 65536#usize

theorem initialize_mul16.spec (t : engine.tables.ExpLog)
    (ht : engine.tables.get_exp_log = .ok t) (h : TableSpec t.exp t.log) :
    engine.tables.initialize_mul16 ⦃ r =>
      ∀ k (hk : k < r.val.length), LutSpec r.val[k] k ⦄ := by
  unfold engine.tables.initialize_mul16
  simp only [ht, bind_ok]
  generalize Array.repeat 4#usize (Array.repeat 16#usize 0#u16) = a
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 4#usize (core.clone.CloneArray 16#usize
    core.clone.CloneU16)) a engine.GF_ORDER (clone_array_eq _ (clone_array_eq _ (fun _ => rfl)) a)
    as ⟨v, hv, hlen⟩
  clear hv
  step as ⟨iter, h1, h2, h3⟩
  step with mul16_loop0.spec iter t.exp t.log h v 0 (by
      have : v.val.length = engine.GF_ORDER.val := hlen
      simpa [engine.GF_ORDER] using this) (by rw [h2]; simp [engine.GF_MODULUS])
      (Or.inl ⟨h3, by rw [h1]; rfl⟩) (by intro k _ hk; exact absurd hk (Nat.not_lt_zero k))
    as ⟨w, hw, hspec⟩
  have hd : (alloc.vec.Vec.deref w).val = w.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨r, hr, hrw⟩ := box_array 65536#usize (alloc.vec.Vec.deref w) (by rw [hd]; exact hw)
  rw [hd] at hrw
  simp only [alloc.vec.Vec.into_boxed_slice, bind_ok, hr, core.result.Result.unwrap, WP.spec_ok]
  intro k hk
  simp only [hrw] at hk ⊢
  exact hspec k hk

/-- `LutSpec` determines the lookups. -/
theorem LutSpec.unique {a b : Lut} {n : Nat} (ha : LutSpec a n) (hb : LutSpec b n) : a = b := by
  have hla : a.val.length = 4 := a.property
  have hlb : b.val.length = 4 := b.property
  rw [Array.eq_iff]
  apply List.ext_getElem (by rw [hla, hlb])
  intro r h1 h2
  apply table_ext
  intro k hk
  have hk' : k < 16 := hk
  rw [row_eq a r k h1, row_eq b r k h2]
  obtain ⟨a0, a1, a2, a3⟩ := ha k hk'
  obtain ⟨b0, b1, b2, b3⟩ := hb k hk'
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [a0, b0]
  · rw [a1, b1]
  · rw [a2, b2]
  · rw [a3, b3]

/-- Entry `log_m` of production's multiplication tables is the model's `mul16_entry`. -/
theorem get_mul16_eq (t : engine.tables.ExpLog) (ht : engine.tables.get_exp_log = .ok t) :
    ∃ m : Mul16T, engine.tables.get_mul16 = .ok m ∧
      ∀ log_m : Std.U16, ∃ lut : Lut, m.val[log_m.val]! = lut ∧
        Array.index_usize m (UScalar.cast .Usize log_m) = .ok lut ∧
        lawful.environment.model.tables.mul16_entry log_m t.exp t.log = .ok lut ∧
        LutSpec lut log_m.val := by
  obtain ⟨t', h1, _, h⟩ := get_exp_log_eq
  have : t' = t := by
    rw [ht] at h1
    simpa using h1.symm
  subst this
  obtain ⟨m, hm, hs⟩ := exists_of_spec (initialize_mul16.spec t' ht h)
  refine ⟨m, ?_, ?_⟩
  · unfold engine.tables.get_mul16 engine.tables.get_mul16.MUL16
    exact hm
  · intro log_m
    obtain ⟨b, hb, hsb⟩ := exists_of_spec (mul16_entry.spec log_m t'.exp t'.log h)
    have hlt : (UScalar.cast .Usize log_m : Std.Usize).val < m.val.length := by
      rw [U16.cast_Usize_val_eq]
      have : m.val.length = 65536 := m.property
      have := u16_lt log_m
      omega
    obtain ⟨a, ha, hsa⟩ := exists_of_spec (Array.index_usize_spec m _ hlt)
    have hlt' : log_m.val < m.val.length := by
      rw [U16.cast_Usize_val_eq] at hlt
      exact hlt
    refine ⟨a, ?_, ha, ?_, ?_⟩
    · rw [getElem!_pos m.val log_m.val hlt', hsa]
      congr 1
      exact (U16.cast_Usize_val_eq log_m).symm
    all_goals
      have hla : LutSpec a log_m.val := by
        rw [hsa]
        exact (congrArg (LutSpec _) (U16.cast_Usize_val_eq log_m)).mp (hs _ hlt)
    · rw [hb, LutSpec.unique hsb hla]
    · exact hla

end
end commonware_cryptography.reed_solomon.production
