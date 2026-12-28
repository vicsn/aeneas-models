module
public import CommonwareCryptography.ReedSolomon.Production.ViewOps

/-! # XOR of two ranges of shards

`flat2_mut` borrows two ranges of shards that do not overlap, and `utils::xor_within` adds one to
the other: on every lane, the model's `xor_within`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

/-! ## The model -/

theorem slice16_set_get (s : Slice Std.U16) (i : Std.Usize) (x : Std.U16) (j : Nat)
    (hi : i.val < s.val.length) : (s.set i x).val[j]! = if j = i.val then x else s.val[j]! := by
  rw [Slice.set_val_eq]
  by_cases h : j = i.val
  · subst h; simp [hi]
  · simp [h]

theorem xor_range_loop_ok (n : Nat) (d : Slice Std.U16) (x y count i : Std.Usize)
    (hn : count.val - i.val = n) (hx : x.val + count.val ≤ d.val.length)
    (hy : y.val + count.val ≤ d.val.length)
    (h : x.val + count.val ≤ y.val ∨ y.val + count.val ≤ x.val) :
    ∃ r, lawful.environment.model.elements.xor_range_loop d x y count i = .ok r ∧
      r.val.length = d.val.length ∧ ∀ j < d.val.length, r.val[j]! =
        if x.val + i.val ≤ j ∧ j < x.val + count.val then
          d.val[j]! ^^^ d.val[y.val + (j - x.val)]! else d.val[j]! := by
  have hd := d.property
  induction n generalizing d i with
  | zero =>
    unfold lawful.environment.model.elements.xor_range_loop
    rw [ite_eq_right (show ¬ i < count by show ¬ i.val < count.val; omega)]
    exact ⟨d, rfl, rfl, fun j hj => by rw [ite_eq_right (by omega)]⟩
  | succ n ih =>
    unfold lawful.environment.model.elements.xor_range_loop
    rw [ite_eq_left (show i < count by show i.val < count.val; omega)]
    obtain ⟨a, ha, hav⟩ := add_ok y i (by omega)
    obtain ⟨b, hb, hbv⟩ := add_ok x i (by omega)
    obtain ⟨c, hc, hcv⟩ := add_ok i 1#usize (by scalar_tac)
    have hcv' : c.val = i.val + 1 := hcv
    simp only [Std.bind_ok, ha, hb, lift]
    rw [slice_index_ok d a (by omega), slice_index_ok d b (by omega)]
    simp only [Std.bind_ok]
    rw [slice_update_ok d b _ (by omega)]
    simp only [Std.bind_ok, hc]
    have hl : (d.set b (d.val[b.val]! ^^^ d.val[a.val]!)).val.length = d.val.length := by
      rw [Slice.set_val_eq, List.length_set]
    obtain ⟨r, e, r1, r2⟩ := ih (d.set b (d.val[b.val]! ^^^ d.val[a.val]!)) c (by omega)
      (by omega) (by omega) (by omega)
    refine ⟨r, e, by omega, fun j hj => ?_⟩
    rw [r2 j (by omega), slice16_set_get _ _ _ _ (by omega), slice16_set_get _ _ _ _ (by omega)]
    by_cases h1 : x.val + c.val ≤ j ∧ j < x.val + count.val
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = b.val
      · rw [ite_eq_left h2, ite_eq_left (by omega), h2, hav]
        congr 2
        omega
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- The model's `xor_within` on a lane. -/
theorem model_xor_within (t : ExpLog) (v v' : View) (k : Nat) (x y count : Std.Usize)
    (h1 : x.val + count.val ≤ v.shard_count.val) (h2 : y.val + count.val ≤ v.shard_count.val)
    (h3 : x.val + count.val ≤ y.val ∨ y.val + count.val ≤ x.val) (hu : Upd v v')
    (h : ∀ i < v.shard_count.val, laneV v' k i =
      if x.val ≤ i ∧ i < x.val + count.val then
        laneV v k i ^^^ laneV v k (y.val + (i - x.val)) else laneV v k i) :
    XInst.xor_within (els t v k) x y count = .ok (els t v' k) := by
  show lawful.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelTransformShardXor.xor_within
    (els t v k) x y count = _
  unfold lawful.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelTransformShardXor.xor_within
  have hl : (lane v k).slice.val.length = v.shard_count.val := lane_length v k
  simp only [els, alloc.vec.Vec.deref_mut, lift, Std.bind_ok, uncurry_apply_pair,
    lawful.environment.model.elements.xor_range]
  obtain ⟨r, e, r1, r2⟩ := xor_range_loop_ok _ (lane v k).slice x y count 0#usize rfl
    (by omega) (by omega) h3
  rw [e]
  simp only [Std.bind_ok]
  have hd : ({ slice := r } : alloc.vec.Vec Std.U16) = lane v' k := by
    apply eq_lane' _ v v' k hu (Eq.trans r1 hl)
    intro i hi
    show r.val[i]! = _
    have g : ∀ j < v.shard_count.val, (lane v k).slice.val[j]! = laneV v k j :=
      fun j hj => lane_get v k j hj
    rw [r2 i (by omega), h i hi, g i hi]
    by_cases hc : x.val ≤ i ∧ i < x.val + count.val
    · rw [ite_eq_left hc, ite_eq_left (show x.val + (0#usize).val ≤ i ∧ _ from hc),
        g _ (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (show ¬ (x.val + (0#usize).val ≤ i ∧ _) from hc)]
  rw [hd]

/-! ## Production -/

theorem flat2_list {α : Type} [Inhabited α] (d s : List α) (X Y C : Nat) (h : X + C ≤ Y)
    (hs : s.length = C) (hl : Y + C ≤ d.length) :
    (d.take Y).setSlice! X s ++ (d.drop Y).setSlice! 0 ((d.drop Y).take C) =
      d.setSlice! X s := by
  apply list_ext! _ _ (by
    simp only [List.length_setSlice!, List.length_append, List.length_take, List.length_drop]
    omega)
  intro q hq
  simp only [List.length_setSlice!, List.length_append, List.length_take, List.length_drop] at hq
  have m1 : min Y d.length = Y := by omega
  have m2 : min C (d.length - Y) = C := by omega
  simp (disch := (try simp only [List.length_setSlice!, List.length_append, List.length_take,
    List.length_drop]); omega) only [get_setSlice, get_append, get_drop, get_take,
    List.length_setSlice!, List.length_append, List.length_take, List.length_drop, hs, m1, m2]
  split_ifs <;> first | omega | rfl | exact get_congr _ (by omega)

theorem setSlice_self {α : Type} [Inhabited α] (l : List α) (Y C : Nat) (h : Y + C ≤ l.length) :
    l.setSlice! Y (l.slice Y (Y + C)) = l := by
  have ls : (l.slice Y (Y + C)).length = C := by
    rw [slice_len _ _ _ h]
    omega
  apply list_ext! _ _ (List.length_setSlice! _ _ _)
  intro q hq
  rw [get_setSlice _ _ _ _ (by omega), ls]
  by_cases hq2 : Y ≤ q ∧ q < Y + C
  · rw [ite_eq_left hq2, get_slice _ _ _ _ h (by omega), Nat.add_sub_cancel' hq2.1]
  · rw [ite_eq_right hq2]

theorem flat2_list' {α : Type} [Inhabited α] (d s : List α) (X Y C : Nat) (h : Y + C ≤ X)
    (hs : s.length = C) (hl : X + C ≤ d.length) :
    (d.take X).setSlice! Y ((d.take X).slice Y (Y + C)) ++ (d.drop X).setSlice! 0 s =
      d.setSlice! X s := by
  rw [setSlice_self _ _ _ (by rw [List.length_take]; omega)]
  apply list_ext! _ _ (by
    simp only [List.length_setSlice!, List.length_append, List.length_take, List.length_drop]
    omega)
  intro q hq
  simp only [List.length_setSlice!, List.length_append, List.length_take, List.length_drop] at hq
  have m1 : min X d.length = X := by omega
  simp (disch := (try simp only [List.length_setSlice!, List.length_append, List.length_take,
    List.length_drop]); omega) only [get_setSlice, get_append, get_drop, get_take,
    List.length_setSlice!, List.length_append, List.length_take, List.length_drop, hs, m1]
  split_ifs <;> first | omega | rfl | exact get_congr _ (by omega)

/-- `flat2_mut` on ranges that do not overlap: the chunks of both ranges, and the write of the
first when the second is given back unchanged. -/
theorem flat2_ok (v : View) (x y count : Std.Usize)
    (hv : WF v) (h1 : x.val + count.val ≤ v.shard_count.val)
    (h2 : y.val + count.val ≤ v.shard_count.val)
    (h3 : x.val + count.val ≤ y.val ∨ y.val + count.val ≤ x.val) :
    ∃ s s1 back back1,
      engine.shards.ShardsRefMut.flat2_mut v x y count = .ok ((s, s1), back, back1) ∧
      s.val.length = count.val * v.shard_chunk_count.val ∧
      s1.val.length = count.val * v.shard_chunk_count.val ∧
      (∀ q < count.val * v.shard_chunk_count.val,
        s.val[q]! = v.data.val[x.val * v.shard_chunk_count.val + q]!) ∧
      (∀ q < count.val * v.shard_chunk_count.val,
        s1.val[q]! = v.data.val[y.val * v.shard_chunk_count.val + q]!) ∧
      (∀ s' : Slice Chunk, s'.val.length = count.val * v.shard_chunk_count.val →
        back (s', s1) = put v x.val s') ∧ Back v back1 := by
  have hd := v.data.property
  have e1 := Nat.mul_le_mul_right v.shard_chunk_count.val h1
  have e2 := Nat.mul_le_mul_right v.shard_chunk_count.val h2
  rw [← hv, Nat.add_mul] at e1 e2
  have e3 : x.val * v.shard_chunk_count.val + count.val * v.shard_chunk_count.val ≤
        y.val * v.shard_chunk_count.val ∨
      y.val * v.shard_chunk_count.val + count.val * v.shard_chunk_count.val ≤
        x.val * v.shard_chunk_count.val := by
    rcases h3 with h | h
    · left
      have := Nat.mul_le_mul_right v.shard_chunk_count.val h
      rwa [Nat.add_mul] at this
    · right
      have := Nat.mul_le_mul_right v.shard_chunk_count.val h
      rwa [Nat.add_mul] at this
  unfold engine.shards.ShardsRefMut.flat2_mut
  obtain ⟨i, hi, hiv⟩ := sub_ok v.shard_count x (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := sub_ok v.shard_count y (by omega)
  obtain ⟨i2, hi2, hi2v⟩ : ∃ z, core.num.Usize.abs_diff x y = .ok z ∧ count.val ≤ z.val := by
    unfold core.num.Usize.abs_diff
    split
    · obtain ⟨z, hz, hzv⟩ := sub_ok y x (by omega)
      exact ⟨z, hz, by omega⟩
    · obtain ⟨z, hz, hzv⟩ := sub_ok x y (by omega)
      exact ⟨z, hz, by omega⟩
  rw [massert_ok _ (show x ≤ v.shard_count by show x.val ≤ v.shard_count.val; omega),
    massert_ok _ (show y ≤ v.shard_count by show y.val ≤ v.shard_count.val; omega)]
  simp only [Std.bind_ok, hi, hi1, hi2]
  rw [massert_ok _ (show count ≤ i by show count.val ≤ i.val; omega),
    massert_ok _ (show count ≤ i1 by show count.val ≤ i1.val; omega),
    massert_ok _ (show i2 ≥ count from hi2v)]
  obtain ⟨a, ha, hav⟩ := mul_ok x v.shard_chunk_count (by omega)
  obtain ⟨b, hb, hbv⟩ := mul_ok y v.shard_chunk_count (by omega)
  obtain ⟨c, hc, hcv⟩ := mul_ok count v.shard_chunk_count (by omega)
  simp only [Std.bind_ok, ha, hb, hc]
  rw [← hav, ← hbv, ← hcv]
  rw [← hav, ← hcv] at e1 e3
  rw [← hbv, ← hcv] at e2
  rw [← hbv] at e3
  split
  · rename_i hlt
    have hlt' : a.val < b.val := hlt
    obtain ⟨hd', tl, bk, e, vh, vt, hbk⟩ := split_at_mut_ok v.data b (by omega)
    rw [e]
    simp only [Std.bind_ok, uncurry_apply_pair]
    have lh : hd'.val.length = b.val := by rw [vh, List.length_take]; omega
    have lt : tl.val.length = v.data.val.length - b.val := by rw [vt, List.length_drop]
    obtain ⟨z, hz, hzv⟩ := add_ok a c (by omega)
    rw [hz]
    simp only [Std.bind_ok]
    obtain ⟨s, b0, f0, w0, p0⟩ := range_index_mut hd' a z (by omega) (by omega)
    obtain ⟨s1, b1, f1, w1, p1⟩ := rangeTo_index_mut tl c (by omega)
    rw [f0]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [f1]
    simp only [Std.bind_ok, uncurry_apply_pair]
    refine ⟨s, s1, _, _, rfl, by rw [w0, slice_len _ _ _ (by omega)]; omega,
      by rw [w1, List.length_take]; omega, fun q hq => ?_, fun q hq => ?_, fun s' hs' => ?_,
      fun _ => rfl⟩
    · rw [w0, get_slice _ _ _ _ (by omega) (by omega), vh, get_take, ite_eq_left (by omega)]
    · rw [w1, vt, get_take, ite_eq_left hq, get_drop]
    · have : bk (b0 s', b1 s1) = (put v x.val s').data := by
        apply Slice.ext
        rw [hbk _ _ (by rw [p0, List.length_setSlice!, lh])
          (by rw [p1, List.length_setSlice!, lt]), p0, p1, w1, vh, vt,
          flat2_list _ _ _ _ c.val (by omega) hs' (by omega), put_data, hav]
      show ({ v with data := bk (b0 s', b1 s1) } : View) = _
      rw [this]
      rfl
  · rename_i hlt
    have hlt' : ¬ a.val < b.val := hlt
    obtain ⟨hd', tl, bk, e, vh, vt, hbk⟩ := split_at_mut_ok v.data a (by omega)
    rw [e]
    simp only [Std.bind_ok, uncurry_apply_pair]
    have lh : hd'.val.length = a.val := by rw [vh, List.length_take]; omega
    have lt : tl.val.length = v.data.val.length - a.val := by rw [vt, List.length_drop]
    obtain ⟨z, hz, hzv⟩ := add_ok b c (by omega)
    obtain ⟨s, b0, f0, w0, p0⟩ := rangeTo_index_mut tl c (by omega)
    obtain ⟨s1, b1, f1, w1, p1⟩ := range_index_mut hd' b z (by omega) (by omega)
    rw [f0]
    simp only [Std.bind_ok, uncurry_apply_pair, hz]
    rw [f1]
    simp only [Std.bind_ok, uncurry_apply_pair]
    refine ⟨s, s1, _, _, rfl, by rw [w0, List.length_take]; omega,
      by rw [w1, slice_len _ _ _ (by omega)]; omega, fun q hq => ?_, fun q hq => ?_,
      fun s' hs' => ?_, fun _ => rfl⟩
    · rw [w0, vt, get_take, ite_eq_left hq, get_drop]
    · rw [w1, get_slice _ _ _ _ (by omega) (by omega), vh, get_take, ite_eq_left (by omega)]
    · have : bk (b1 s1, b0 s') = (put v x.val s').data := by
        apply Slice.ext
        rw [hbk _ _ (by rw [p1, List.length_setSlice!, lh])
          (by rw [p0, List.length_setSlice!, lt]), p0, p1, w1, vh, vt, hzv,
          flat2_list' _ _ _ _ c.val (by omega) hs' (by omega), put_data, hav]
      show ({ v with data := bk (b1 s1, b0 s') } : View) = _
      rw [this]
      rfl

/-- `utils::xor_within` on ranges that do not overlap, on elements. -/
theorem xor_within_ok (v : View) (x y count : Std.Usize)
    (hv : WF v) (h1 : x.val + count.val ≤ v.shard_count.val)
    (h2 : y.val + count.val ≤ v.shard_count.val)
    (h3 : x.val + count.val ≤ y.val ∨ y.val + count.val ≤ x.val) :
    ∃ v' back, engine.utils.xor_within v x y count = .ok (v', back) ∧ Upd v v' ∧ Back v back ∧
      ∀ (t : ExpLog), ∀ k < lanes v,
        XInst.xor_within (els t v k) x y count = .ok (els t v' k) := by
  obtain ⟨s, s1, back, back1, e, l0, l1, g0, g1, hb, hb1⟩ := flat2_ok v x y count hv h1 h2 h3
  unfold engine.utils.xor_within
  rw [e]
  simp only [Std.bind_ok, uncurry_apply_pair]
  obtain ⟨r, er, r1, r2⟩ := exists_of_spec (xor.lanes s s1 (by omega))
  rw [er]
  simp only [Std.bind_ok]
  refine ⟨_, _, rfl, ?_, fun u => by
    show ({ v with data := (back1 u).data } : View) = _
    rw [hb1 u], fun t k hk => ?_⟩
  · rw [hb r (by omega)]
    exact put_upd _ _ _
  · rw [hb r (by omega)]
    apply model_xor_within t v _ k x y count h1 h2 h3 (put_upd _ _ _)
    intro i hi
    have hkw := div_lt_lanes hk
    rw [laneV_put_block v _ count.val r hv h1 (by omega) k hk]
    by_cases hc : x.val ≤ i ∧ i < x.val + count.val
    · have hs := shard_end (i - x.val) _ v.shard_chunk_count.val
        (show i - x.val < count.val by omega)
      rw [ite_eq_left hc, ite_eq_left hc, laneAt_eq, r2 _ (by omega), ← laneAt_eq, ← laneAt_eq,
        laneAt_of_block v.data.val s.val _ count.val x.val k _ hkw (by omega) g0,
        laneAt_of_block v.data.val s1.val _ count.val y.val k _ hkw (by omega) g1,
        Nat.add_sub_cancel' hc.1]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc]

/-- `utils::xor_within(view, x, y, count)`, for ranges that do not overlap. -/
theorem xor_within.lanes (t : ExpLog) (sk : SkewT) (v : View) (x y count : Std.Usize)
    (hv : WF v) (h1 : x.val + count.val ≤ v.shard_count.val)
    (h2 : y.val + count.val ≤ v.shard_count.val)
    (h3 : x.val + count.val ≤ y.val ∨ y.val + count.val ≤ x.val) :
    engine.utils.xor_within v x y count
      ⦃ v' back => Upd v v' ∧ Back v back ∧
        Refines t sk v v' (fun e => WInst.xor_within e x y count) ⦄ := by
  obtain ⟨v', back, e, hu, hb, hm⟩ := xor_within_ok v x y count hv h1 h2 h3
  rw [e]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨hu, hb, fun k hk => ?_⟩
  show lawful.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelScheduleWork.xor_within
    (work t sk v k) x y count = _
  unfold lawful.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelScheduleWork.xor_within
  have : lawful.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelTransformShardXor.xor_within
      (els t v k) x y count = .ok (els t v' k) := hm t k hk
  simp only [work]
  rw [this]
  simp only [Std.bind_ok]

end
end
end commonware_cryptography.reed_solomon.production
