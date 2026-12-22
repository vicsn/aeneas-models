module
public import CommonwareCryptography.ReedSolomon.Production.Views

/-! # The range operations of a view

`&mut view[i]`, `zero`, `copy_within` and `xor_within` act on every lane as the model's
operations act on a vector: the theorems named `.lanes`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

/-! ## The model's vectors -/

theorem vidx_ok (x : alloc.vec.Vec Std.U16) (i : Std.Usize) (h : i.val < x.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) x i =
      .ok x.val[i.val]! := by
  apply ok_of_spec
  step as ⟨y, hy⟩
  rw [hy, getElem!_pos x.val i.val h]

theorem vmut_ok (x : alloc.vec.Vec Std.U16) (i : Std.Usize) (h : i.val < x.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) x i =
      .ok (x.val[i.val]!, x.set i) := by
  obtain ⟨⟨y, b⟩, e, h1, h2⟩ := exists_of_spec (show alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexUsizeSlice Std.U16) x i ⦃ y b => y = x.val[i.val] ∧ b = x.set i ⦄ by
      step as ⟨y, b, h1, h2⟩
      exact ⟨h1, h2⟩)
  rw [e, h1, h2, getElem!_pos x.val i.val h]

theorem vset_get (x : alloc.vec.Vec Std.U16) (i : Std.Usize) (a : Std.U16) (j : Nat)
    (h : i.val < x.val.length) :
    (x.set i a).val[j]! = if j = i.val then a else x.val[j]! := by
  rw [alloc.vec.Vec.set_val_eq]
  by_cases hj : j = i.val
  · subst hj; simp [h]
  · simp [hj]

@[simp] theorem vset_length (x : alloc.vec.Vec Std.U16) (i : Std.Usize) (a : Std.U16) :
    (x.set i a).val.length = x.val.length := by
  rw [alloc.vec.Vec.set_val_eq, List.length_set]

/-- A vector with the entries of a lane is the lane. -/
theorem eq_lane' (x : alloc.vec.Vec Std.U16) (v v' : View) (k : Nat) (hu : Upd v v')
    (hl : x.val.length = v.shard_count.val)
    (h : ∀ i < v.shard_count.val, x.val[i]! = laneV v' k i) : x = lane v' k := by
  apply eq_lane
  · rw [hl, hu.1]
  · intro i hi
    exact h i (by rw [← hu.1]; exact hi)

/-! ## Blocks of shards -/

/-- The lanes of `c` written shards. -/
theorem laneV_put_block (v : View) (x c : Nat) (s : Slice Chunk) (hv : WF v)
    (hi : x + c ≤ v.shard_count.val) (hs : s.val.length = c * v.shard_chunk_count.val) (k : Nat)
    (hk : k < lanes v) (j : Nat) :
    laneV (put v x s) k j =
      if x ≤ j ∧ j < x + c then laneAt s.val v.shard_chunk_count.val k (j - x) else laneV v k j := by
  have hc := div_lt_lanes hk
  have he := Nat.mul_le_mul_right v.shard_chunk_count.val hi
  rw [Nat.add_mul] at he
  unfold WF at hv
  unfold laneV laneAt
  rw [put_data, show (put v x s).shard_chunk_count = v.shard_chunk_count from rfl,
    get_setSlice _ _ _ _ (by rw [hs, hv]; exact he), hs]
  by_cases hj : x ≤ j ∧ j < x + c
  · have h1 := Nat.mul_le_mul_right v.shard_chunk_count.val hj.1
    have h2 := shard_end _ _ v.shard_chunk_count.val hj.2
    rw [Nat.add_mul] at h2
    rw [ite_eq_left hj, ite_eq_left (by omega), Nat.sub_mul]
    congr 2
    omega
  · rw [ite_eq_right hj, ite_eq_right]
    rcases Nat.lt_or_ge j x with h | h
    · have := shard_lt j x v.shard_chunk_count.val h
      omega
    · have := Nat.mul_le_mul_right v.shard_chunk_count.val (show x + c ≤ j by omega)
      rw [Nat.add_mul] at this
      omega

/-- An entry of a lane, as an element of the flat list. -/
theorem laneAt_eq (d : List Chunk) (w k i : Nat) :
    laneAt d w k i = elemAt d (32 * (i * w + k / 32) + k % 32) := by
  unfold laneAt elemAt
  rw [show (32 * (i * w + k / 32) + k % 32) / 32 = i * w + k / 32 by omega,
    show (32 * (i * w + k / 32) + k % 32) % 32 = k % 32 by omega]

/-- Blocks of the flat list that agree chunk by chunk agree on lanes. -/
theorem laneAt_of_block (d s : List Chunk) (w c p k i : Nat) (hk : k / 32 < w) (hi : i < c)
    (h : ∀ q < c * w, s[q]! = d[p * w + q]!) : laneAt s w k i = laneAt d w k (p + i) := by
  have := shard_end i c w hi
  unfold laneAt
  rw [h _ (by omega), Nat.add_mul]
  congr 2
  omega

/-! ## One shard -/

/-- `&mut view[i]`: the chunks of shard `i`. The second component writes a shard back, the third
gives back the reborrowed view. -/
theorem index_mut.lanes (v : View) (i : Std.Usize) (hv : WF v)
    (hi : i.val < v.shard_count.val) :
    indexMut v i ⦃ s back back1 =>
      s.val.length = v.shard_chunk_count.val ∧
      (∀ k < lanes v, elemAt s.val k = laneAt v.data.val v.shard_chunk_count.val k i.val) ∧
      (∀ s' : Slice Chunk, s'.val.length = v.shard_chunk_count.val → Upd v (back s') ∧
        ∀ k < lanes v, lane (back s') k = (lane v k).set i (elemAt s'.val k)) ∧
      Back v back1 ⦄ := by
  obtain ⟨s, back, back1, e, h1, h2, h3⟩ := index_mut_ok v i hv hi
  rw [e]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨h1.1, fun k hk => h1.elem k hk, fun s' hs' => ?_, h3⟩
  rw [h2]
  exact ⟨put_upd _ _ _, fun k hk => lane_put v i s' hv hi hs' k hk⟩

/-- The model's `mul` on a lane. -/
theorem model_mul (t : ExpLog) (sk : SkewT) (v v' : View) (k : Nat) (i : Std.Usize) (l : Std.U16)
    (hi : i.val < v.shard_count.val)
    (h : lane v' k = (lane v k).set i (mulU t (laneV v k i.val) l)) :
    WInst.mul (work t sk v k) i l = .ok (work t sk v' k) := by
  show formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.mul
    (work t sk v k) i l = _
  unfold formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.mul
  simp only [work, els]
  rw [vidx_ok _ _ (by rw [lane_length]; exact hi), lane_get _ _ _ hi]
  simp only [Std.bind_ok, mul_eq]
  rw [vmut_ok _ _ (by rw [lane_length]; exact hi)]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [h]

/-- `&mut view[i]` and then `engine.mul` on it: the model's `mul` of shard `i`. -/
theorem index_mut_mul.lanes (e : Eng) (t : ExpLog) (sk : SkewT) (he : EngineOk e t) (v : View)
    (i : Std.Usize) (l : Std.U16) (hv : WF v) (hi : i.val < v.shard_count.val) :
    indexMut v i ⦃ s back back1 => Back v back1 ∧
      SInst.mul e s l ⦃ s' => Upd v (back s') ∧
        Refines t sk v (back s') (fun x => WInst.mul x i l) ⦄ ⦄ := by
  obtain ⟨s, back, back1, e0, h1, h2, h3⟩ := index_mut_ok v i hv hi
  rw [e0]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨h3, ?_⟩
  apply WP.spec_mono (mul.lanes e t he s l)
  rintro s' ⟨hl, hs'⟩
  rw [h2]
  refine ⟨put_upd _ _ _, fun k hk => ?_⟩
  apply model_mul t sk v _ k i l hi
  rw [lane_put v i s' hv hi (by rw [hl, h1.1]) k hk, hs' k (by rw [h1.1]; exact hk), h1.elem k hk]

/-- `view[i].fill([0; 64])`: the model's `clear` of shard `i`. -/
theorem index_mut_clear.lanes (t : ExpLog) (sk : SkewT) (v : View) (i : Std.Usize) (hv : WF v)
    (hi : i.val < v.shard_count.val) :
    indexMut v i ⦃ s back back1 => Back v back1 ∧
      core.slice.Slice.fill CloneChunk s zeroChunk ⦃ s' => Upd v (back s') ∧
        Refines t sk v (back s') (fun x => WInst.clear x i) ⦄ ⦄ := by
  obtain ⟨s, back, back1, e0, h1, h2, h3⟩ := index_mut_ok v i hv hi
  rw [e0]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨h3, ?_⟩
  apply WP.spec_mono (fill_zero.lanes s)
  rintro s' ⟨hl, hs'⟩
  rw [h2]
  refine ⟨put_upd _ _ _, fun k hk => ?_⟩
  have hl' := lane_put v i s' hv hi (by rw [hl, h1.1]) k hk
  rw [hs' k (by rw [h1.1]; exact hk)] at hl'
  show formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.clear
    (work t sk v k) i = _
  unfold formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.clear
  simp only [work, els]
  rw [vmut_ok _ _ (by rw [lane_length]; exact hi)]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hl']

/-! ## Zeroing a range -/

theorem model_zero (t : ExpLog) (sk : SkewT) (v v' : View) (k : Nat) (start stop : Std.Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ v.shard_count.val) (hu : Upd v v')
    (h : ∀ i < v.shard_count.val, laneV v' k i =
      if start.val ≤ i ∧ i < stop.val then 0#u16 else laneV v k i) :
    WInst.zero (work t sk v k) start stop = .ok (work t sk v' k) := by
  show formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.zero
    (work t sk v k) start stop = _
  unfold formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.zero
  simp only [work, els]
  have hl := lane_length v k
  obtain ⟨⟨s, back⟩, e, q1, q2, q3⟩ := exists_of_spec
    (alloc.vec.Vec.index_mut_Range_spec (lane v k) { start := start, «end» := stop } h1
      (by show stop.val ≤ (lane v k).val.length; omega))
  rw [e]
  simp only [Std.bind_ok, uncurry_apply_pair]
  have q2' : s.val.length = stop.val - start.val := q2
  obtain ⟨s1, e1, r1, r2⟩ := exists_of_spec
    (core.slice.Slice.fill.spec core.clone.CloneU16 s 0#u16 (by simp))
  rw [e1]
  simp only [Std.bind_ok]
  have r2' : s1.val = List.replicate (stop.val - start.val) 0#u16 := by rw [r2, ← q2']
  have hb : (back s1).val = (lane v k).val.setSlice! start.val s1.val := by
    rw [q3]
    show (Slice.setSlice! _ _ _).val = _
    rw [Slice.setSlice!_val]
    rfl
  have hd : back s1 = lane v' k := by
    apply eq_lane' _ v v' k hu (by rw [hb, List.length_setSlice!, hl])
    intro i hi
    have hlr : s1.val.length = stop.val - start.val := by rw [r2', List.length_replicate]
    rw [hb, get_setSlice _ _ _ _ (by omega), h i hi, lane_get _ _ _ hi]
    by_cases hc : start.val ≤ i ∧ i < stop.val
    · rw [ite_eq_left hc, ite_eq_left (by omega), r2',
        getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  rw [hd]

/-- What all paths of `zero` do: fill the shards `start..stop`. -/
theorem zero_block (t : ExpLog) (sk : SkewT) (v : View) (start stop : Std.Usize)
    (hv : WF v) (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ v.shard_count.val) :
    ∃ (a b : Std.Usize) (s : Slice Chunk) (back : Slice Chunk → Slice Chunk) (s1 : Slice Chunk),
      (start * v.shard_chunk_count : RustM Std.Usize) = .ok a ∧
      (stop * v.shard_chunk_count : RustM Std.Usize) = .ok b ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Chunk) v.data
        { start := a, «end» := b } = .ok (s, back) ∧
      core.slice.Slice.fill CloneChunk s zeroChunk = .ok s1 ∧
      Upd v { v with data := back s1 } ∧
      Refines t sk v { v with data := back s1 } (fun x => WInst.zero x start stop) := by
  have hd := v.data.property
  have e1 := Nat.mul_le_mul_right v.shard_chunk_count.val h1
  have e2 := Nat.mul_le_mul_right v.shard_chunk_count.val h2
  rw [← hv] at e2
  obtain ⟨a, ha, hav⟩ := mul_ok start v.shard_chunk_count (by omega)
  obtain ⟨b, hb, hbv⟩ := mul_ok stop v.shard_chunk_count (by omega)
  obtain ⟨s, back, e, q1, q2⟩ := range_index_mut v.data a b (by omega) (by omega)
  obtain ⟨s1, f, r⟩ := exists_of_spec (fill_zero_val s)
  have ls : s.val.length = (stop.val - start.val) * v.shard_chunk_count.val := by
    rw [q1, slice_len _ _ _ (by omega), Nat.sub_mul]
    omega
  have ls1 : s1.val.length = (stop.val - start.val) * v.shard_chunk_count.val := by
    rw [r, List.length_replicate, ls]
  have hp : ({ v with data := back s1 } : View) = put v start.val s1 := by
    have : back s1 = (put v start.val s1).data := by
      apply Slice.ext
      rw [q2, put_data, hav]
    rw [this]
    rfl
  refine ⟨a, b, s, back, s1, ha, hb, e, f, ?_, ?_⟩
  · rw [hp]
    exact put_upd _ _ _
  · rw [hp]
    intro k hk
    apply model_zero t sk v _ k start stop h1 h2 (put_upd _ _ _)
    intro i hi
    rw [laneV_put_block v _ (stop.val - start.val) s1 hv (by omega) ls1 k hk]
    by_cases hc : start.val ≤ i ∧ i < stop.val
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
      have := shard_end (i - start.val) _ v.shard_chunk_count.val
        (show i - start.val < stop.val - start.val by omega)
      have hkw := div_lt_lanes hk
      unfold laneAt
      rw [r, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate,
        elemU_zero _ (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- `view.zero(start..stop)`. -/
theorem zero_range.lanes (t : ExpLog) (sk : SkewT) (v : View) (start stop : Std.Usize)
    (hv : WF v) (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ v.shard_count.val) :
    engine.shards.ShardsRefMut.zero RangeInst v { start := start, «end» := stop }
      ⦃ v' back => Upd v v' ∧ Back v back ∧
        Refines t sk v v' (fun x => WInst.zero x start stop) ⦄ := by
  obtain ⟨a, b, s, back, s1, e1, e2, e3, e4, h3, h4⟩ := zero_block t sk v start stop hv h1 h2
  unfold engine.shards.ShardsRefMut.zero
  simp only [RangeInst, core.ops.range.RangeBoundsRange, core.ops.range.RangeBoundsRange.start_bound,
    core.ops.range.RangeBoundsRange.end_bound, Std.bind_ok]
  rw [massert_ok _ (show start ≤ stop from h1), massert_ok _ (show stop ≤ v.shard_count from h2)]
  simp only [Std.bind_ok, e1, e2]
  rw [e3]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [e4]
  simp only [Std.bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨h3, fun _ => rfl, h4⟩

/-- `view.zero(start..)`: the model's `zero` up to the number of shards. -/
theorem zero_from.lanes (t : ExpLog) (sk : SkewT) (v : View) (start : Std.Usize)
    (hv : WF v) (h1 : start.val ≤ v.shard_count.val) :
    engine.shards.ShardsRefMut.zero RangeFromInst v { start := start }
      ⦃ v' back => Upd v v' ∧ Back v back ∧
        Refines t sk v v' (fun x => WInst.zero x start v.shard_count) ⦄ := by
  obtain ⟨a, b, s, back, s1, e1, e2, e3, e4, h3, h4⟩ :=
    zero_block t sk v start v.shard_count hv h1 (Nat.le_refl _)
  unfold engine.shards.ShardsRefMut.zero
  simp only [RangeFromInst, core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound, Std.bind_ok]
  rw [massert_ok _ (show start ≤ v.shard_count from h1),
    massert_ok _ (show v.shard_count ≤ v.shard_count from Nat.le_refl _)]
  simp only [Std.bind_ok, e1, e2]
  rw [e3]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [e4]
  simp only [Std.bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨h3, fun _ => rfl, h4⟩

/-! ## Copying a range -/

/-- `view.copy_within(src, dest, count)`. -/
theorem copy_within.lanes (t : ExpLog) (sk : SkewT) (v : View) (src dest count : Std.Usize)
    (hv : WF v) (h1 : src.val + count.val ≤ v.shard_count.val)
    (h2 : dest.val + count.val ≤ v.shard_count.val) :
    engine.shards.ShardsRefMut.copy_within v src dest count
      ⦃ v' back => Upd v v' ∧ Back v back ∧
        Refines t sk v v' (fun x => WInst.copy_within x src dest count) ⦄ := by
  have hd := v.data.property
  have e1 := Nat.mul_le_mul_right v.shard_chunk_count.val h1
  have e2 := Nat.mul_le_mul_right v.shard_chunk_count.val h2
  rw [← hv, Nat.add_mul] at e1 e2
  obtain ⟨a, ha, hav⟩ := mul_ok src v.shard_chunk_count (by omega)
  obtain ⟨b, hb, hbv⟩ := mul_ok dest v.shard_chunk_count (by omega)
  obtain ⟨c, hc, hcv⟩ := mul_ok count v.shard_chunk_count (by omega)
  obtain ⟨z, hz, hzv⟩ := add_ok a c (by omega)
  unfold engine.shards.ShardsRefMut.copy_within
  simp only [ha, hb, hc, hz, Std.bind_ok]
  obtain ⟨s, e, r1, r2⟩ := exists_of_spec (core.slice.Slice.copy_within.spec
    (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) v.data a z b (by omega)
    (by show z.val ≤ v.data.val.length; omega) (by show _ ≤ v.data.val.length; omega))
  rw [e]
  simp only [Std.bind_ok]
  rw [show z.val - a.val = c.val by omega] at r1
  have lb : ((v.data.val.drop a.val).take c.val).length = count.val * v.shard_chunk_count.val := by
    rw [List.length_take, List.length_drop]
    omega
  have hs : s = (put v dest.val (.from ((v.data.val.drop a.val).take c.val) (by
      rw [lb]; omega))).data := by
    apply Slice.ext
    rw [r1, put_data, hbv, Slice.from_val]
  rw [hs]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨put_upd _ _ _, fun _ => rfl, fun k hk => ?_⟩
  have hkw := div_lt_lanes hk
  show WInst.copy_within (work t sk v k) src dest count = .ok (work t sk (put v dest.val _) k)
  have hl := lane_length v k
  have hl' : (lane v k).slice.val.length = v.shard_count.val := hl
  obtain ⟨y, hy, hyv⟩ := add_ok src count (by have := v.shard_count.hBounds; scalar_tac)
  show formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.copy_within
    (work t sk v k) src dest count = _
  unfold formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.copy_within
  simp only [work, els, alloc.vec.Vec.deref_mut, lift, Std.bind_ok, uncurry_apply_pair, hy]
  obtain ⟨m, em, m1, m2⟩ := exists_of_spec (core.slice.Slice.copy_within.spec
    core.marker.CopyU16 (lane v k).slice src y dest (by omega)
    (by show y.val ≤ (lane v k).slice.val.length; omega)
    (by show _ ≤ (lane v k).slice.val.length; omega))
  rw [em]
  simp only [Std.bind_ok]
  rw [show y.val - src.val = count.val by omega] at m1
  have hd : ({ slice := m } : alloc.vec.Vec Std.U16) = lane (put v dest.val
      (.from ((v.data.val.drop a.val).take c.val) (by rw [lb]; omega))) k := by
    apply eq_lane' _ v _ k (put_upd _ _ _)
    · exact Eq.trans m2 hl'
    · intro i hi
      rw [laneV_put_block v _ count.val _ hv h2 (by rw [Slice.from_val]; exact lb) k hk]
      show m.val[i]! = _
      rw [m1, get_setSlice _ _ _ _ (by rw [List.length_take, List.length_drop]; omega),
        List.length_take, List.length_drop, Slice.from_val]
      by_cases hc : dest.val ≤ i ∧ i < dest.val + count.val
      · rw [ite_eq_left hc, ite_eq_left (by omega), get_take, ite_eq_left (by omega), get_drop,
          laneAt_of_block v.data.val _ _ count.val src.val k _ hkw (by omega) (by
            intro q hq
            rw [get_take, ite_eq_left (by omega), get_drop, hav])]
        exact lane_get v k _ (by omega)
      · rw [ite_eq_right hc, ite_eq_right (by omega)]
        exact lane_get v k _ hi
  rw [hd]

end
end
end commonware_cryptography.reed_solomon.production
