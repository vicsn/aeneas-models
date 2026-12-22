import CommonwareCryptographyBlake3.OneShotOps

/-! # The stack of the one-shot hasher

The loop that merges completed subtrees, once for each trailing zero of their number, and the loop
that folds the stack at the end, on the array that holds the stack. Checked; nothing here is
trusted. -/

namespace Blake3.OneShotMerge
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3
open Blake3.Tree (eq_of_spec sl_len_le)
open Blake3.Stack Blake3.OneShotOps

/-- The first `n` elements of the array are the stack, whose last subtree comes first in `st`. -/
def Holds (arr : Array Cv 54#usize) (n : Usize) (st : List Cv) : Prop :=
  n.val = st.length ∧ arr.val.take n.val = st.reverse

theorem Holds.pop {arr : Array Cv 54#usize} {n m : Usize} {v : Cv} {st : List Cv}
    (h : Holds arr n (v :: st)) (hm : m.val = n.val - 1) :
    m.val < 54 ∧ arr.val[m.val]! = v ∧ Holds arr m st := by
  obtain ⟨h1, h2⟩ := h
  have ha : arr.val.length = 54 := arr.property
  have hl := congrArg List.length h2
  simp only [List.length_take, List.length_reverse, List.length_cons] at hl h1
  have hms : m.val = st.length := by omega
  have hr : m.val < arr.val.length := by omega
  rw [h1, List.reverse_cons, List.take_succ_eq_append_getElem (by omega)] at h2
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp; omega)
  refine ⟨by omega, ?_, hms, by rw [hms]; exact h3⟩
  rw [getElem!_pos arr.val m.val hr]
  simp only [hms]
  simpa using h4

theorem Holds.push {arr : Array Cv 54#usize} {n m : Usize} {st : List Cv} (v : Cv)
    (h : Holds arr n st) (hn : n.val < 54) (hm : m.val = n.val + 1) :
    Holds (arr.set n v) m (v :: st) := by
  obtain ⟨h1, h2⟩ := h
  have ha : arr.val.length = 54 := arr.property
  refine ⟨by simp; omega, ?_⟩
  rw [Array.set_val_eq, hm, List.take_succ_eq_append_getElem (by simp; omega), List.reverse_cons, ← h2]
  simp [List.take_set_of_le]

theorem flags_last (blk : Array U8 64#usize) (flags : U32) (n : Usize) (last root : Bool) :
    (if last = true then if root = true then if n = 0#usize then ok (blk, flags ||| 4#u32 ||| 8#u32)
      else ok (blk, flags ||| 4#u32) else ok (blk, flags ||| 4#u32) else ok (blk, flags ||| 4#u32)) =
    (ok (blk, flags ||| 4#u32 ||| rootFlag (last && root && decide (n = 0#usize))) :
      Result (Array U8 64#usize × U32)) := by
  cases last <;> cases root <;> by_cases h : n = 0#usize <;> simp [h, rootFlag, or_zero]

theorem flags_fold (blk : Array U8 64#usize) (flags : U32) (n : Usize) (root : Bool) :
    (if root = true then if n = 0#usize then ok (blk, flags ||| 4#u32 ||| 8#u32)
      else ok (blk, flags ||| 4#u32) else ok (blk, flags ||| 4#u32)) =
    (ok (blk, flags ||| 4#u32 ||| rootFlag (root && decide (n = 0#usize))) :
      Result (Array U8 64#usize × U32)) := by
  simpa using flags_last blk flags n true root

theorem range_first (x : Array U8 64#usize) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) x { start := 0#usize, «end» := 32#usize } =
    ok (sl (x.val.slice (0#usize).val (32#usize).val), wr x 0#usize) :=
  index_mut_range x 0#usize 32#usize (by simp) (by simp)

theorem range_second (x : Array U8 64#usize) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) x { start := 32#usize, «end» := 64#usize } =
    ok (sl (x.val.slice (32#usize).val (64#usize).val), wr x 32#usize) :=
  index_mut_range x 32#usize 64#usize (by simp) (by simp)

theorem copy_first (x : Array U8 64#usize) (v : Cv) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8
      (sl (List.slice (0#usize).val (32#usize).val x.val)) (Array.to_slice v) = ok (Array.to_slice v) := by
  have hx : x.val.length = 64 := x.property
  apply copy
  rw [sl_val _ (by simp [List.slice]; scalar_tac)]
  simp [List.slice]

theorem copy_second (x : Array U8 64#usize) (v : Cv) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8
      (sl (List.slice (32#usize).val (64#usize).val x.val)) (Array.to_slice v) = ok (Array.to_slice v) := by
  have hx : x.val.length = 64 := x.property
  apply copy
  rw [sl_val _ (by simp [List.slice]; scalar_tac)]
  simp [List.slice]

theorem shr_one (t : Usize) : ∃ t1 : Usize, t >>> 1#i32 = ok t1 ∧ t1.val = t.val / 2 := by
  obtain ⟨t1, h, hv, -⟩ := eq_of_spec (Usize.ShiftRight_IScalar_spec t 1#i32 (by simp) (by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]))
  exact ⟨t1, h, by rw [hv]; simp [Nat.shiftRight_eq_div_pow]⟩

variable {key : Key} {flags : U32} {c : Nat}

theorem decide_zero {n : Usize} {st : List Cv} (h : n.val = st.length) :
    decide (n = 0#usize) = st.isEmpty := by
  cases st with
  | nil => simp at h; simp [UScalar.eq_equiv, h]
  | cons v st => simp at h; simp [UScalar.eq_equiv, h]

theorem and_one (t : Usize) : (t &&& 1#usize).val = t.val % 2 := by
  rw [UScalar.val_and]; simp [Nat.and_one_is_mod]

/-- The size of the last subtree of a stack that an odd number of subtrees of its size precede. -/
theorem size_eq {k k' x s : Nat} (hk : k ≤ k') (hd : 2 ^ (k' + 1) * 1024 ∣ x) (_hs : 0 < s)
    (h : x + 2 ^ k' * 1024 + 2 ^ k * 1024 = 2 * s * (2 ^ k * 1024)) : k' = k := by
  by_contra hc
  have h1 : 2 ^ (k + 1) * 1024 ∣ x + 2 ^ k' * 1024 :=
    Nat.dvd_add (Nat.dvd_trans (pow_dvd (by omega)) hd) (pow_dvd (by omega))
  have h2 : 2 ^ (k + 1) * 1024 ∣ x + 2 ^ k' * 1024 + 2 ^ k * 1024 := by
    rw [h, Nat.pow_succ]
    exact ⟨s, by ring⟩
  have h3 := Nat.le_of_dvd (by have := Nat.pow_pos (n := k) (show 0 < 2 by omega)
                               omega) ((Nat.dvd_add_right h1).mp h2)
  have := Nat.pow_pos (n := k) (show 0 < 2 by omega)
  rw [Nat.pow_succ] at h3
  omega

theorem merge (hp : ParentSpec) (ht : TreeSpec) (key0 key1 iv0 : Array U32 4#usize)
    (hk : key0.val ++ key1.val = key.val) (hiv : iv0.val = IV0) (last root : Bool)
    (arr : Array Cv 54#usize) : ∀ (T k : Nat) (t n : Usize) (v : Cv) (st : List Cv) (a b : List U8),
    t.val = T → 0 < T → Holds arr n st → Stk key flags c st a → b.length = 2 ^ k * 1024 →
    a.length + b.length = T * (2 ^ k * 1024) → (a ++ b).length ≤ Usize.max →
    c + (a ++ b).length / 1024 + 1 ≤ U64.max →
    v = V key flags (c + a.length / 1024) b (rootFlag (last && root && st.isEmpty)) →
    ∃ n' v' st' a' b' k',
      simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop0
        SI flags root () iv0 key0 key1 arr n v last t = ok (n', v') ∧
      Holds arr n' st' ∧ Stk key flags c st' a' ∧ a' ++ b' = a ++ b ∧ b'.length = 2 ^ k' * 1024 ∧
      2 ^ (k' + 1) * 1024 ∣ a'.length ∧
      v' = V key flags (c + a'.length / 1024) b' (rootFlag (last && root && st'.isEmpty)) := by
  intro T
  induction T using Nat.strongRecOn with
  | ind T ih =>
  intro k t n v st a b hT hpos hh hs hb hab hu hc hv
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hla : (a ++ b).length = a.length + b.length := List.length_append
  rw [simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop0.eq_1]
  simp only [lift, bind_tc_ok, bind_ok]
  by_cases he : T % 2 = 0
  · obtain ⟨s, hs2⟩ : ∃ s, T = 2 * s := ⟨T / 2, by omega⟩
    have hsp : 0 < s := by omega
    subst hs2
    rw [ite_eq_left (UScalar.eq_of_val_eq (by rw [and_one, hT, he]; simp))]
    have hge : 2 * (2 ^ k * 1024) ≤ 2 * s * (2 ^ k * 1024) := Nat.mul_le_mul_right _ (by omega)
    have hda : 2 ^ k * 1024 ∣ a.length := by
      have : 2 ^ k * 1024 ∣ a.length + b.length := ⟨2 * s, by rw [hab]; ring⟩
      exact (Nat.dvd_add_iff_left (by rw [hb])).mpr this
    cases st with
    | nil =>
      have : a = [] := hs
      subst this
      simp at hab; omega
    | cons v0 st0 =>
      obtain ⟨n1, hn1, hn1v⟩ := eq_of_spec (Usize.sub_spec (x := n) (y := 1#usize)
        (by have := hh.1; simp at this; simp; omega))
      obtain ⟨p1, p2, p3⟩ := hh.pop (m := n1) (by simpa using hn1v.1)
      have hv0 : v = V key flags (c + a.length / 1024) b 0#u32 := by simpa [rootFlag] using hv
      obtain ⟨k', a', s', q1, q2, q3, q4, q5, q6⟩ := hs.merge ht
        (rootFlag (last && root && decide (n1 = 0#usize))) k hda (by omega) (by omega) hu hc
      have hk' : k' = k := size_eq q2 q4 hsp (by rw [← hab, hb, q1, List.length_append, q3])
      subst hk'
      obtain ⟨t1, ht1, ht1v⟩ := shr_one t
      have ht1v' : t1.val = s := by omega
      have hone := hp.one key key0 key1 iv0 _ v0 v flags
        (rootFlag (last && root && decide (n1 = 0#usize))) _ hk hiv (blk_val v0 v) rfl
      simp only [hn1, bind_tc_ok, bind_ok, uncurry_apply_pair,
        range_first, range_second, array_index arr n1 p1, p2,
        copy_first, copy_second,
        parent_eq, root_eq, flags_last, hone, ht1]
      rw [hv0, q6, decide_zero p3.1]
      have h2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; omega
      have hl2 : (s' ++ b).length = 2 ^ (k' + 1) * 1024 := by
        rw [List.length_append, q3, hb, h2]; ring
      have hass : a' ++ (s' ++ b) = a ++ b := by rw [q1, List.append_assoc]
      obtain ⟨n', v', st', a2, b2, k2, r1, r2, r3, r4, r5, r6, r7⟩ := ih s (by omega) (k' + 1) t1 n1
        _ st0 a' (s' ++ b) ht1v' hsp p3 q5 hl2
        (by rw [← List.length_append, hass, hla, hab, h2]; ring) (by rw [hass]; exact hu)
        (by rw [hass]; exact hc) rfl
      exact ⟨n', v', st', a2, b2, k2, r1, r2, r3, by rw [r4, hass], r5, r6, r7⟩
  · rw [ite_eq_right (by rw [UScalar.eq_equiv, and_one, hT]; simpa using he)]
    refine ⟨n, v, st, a, b, k, rfl, hh, hs, rfl, hb, ?_, hv⟩
    have hT2 : T = 2 * (T / 2) + 1 := by omega
    refine ⟨T / 2, ?_⟩
    have h1 : a.length + 2 ^ k * 1024 = (2 * (T / 2) + 1) * (2 ^ k * 1024) := by rw [← hT2, ← hab, hb]
    have h2 : (2 * (T / 2) + 1) * (2 ^ k * 1024) = 2 ^ (k + 1) * 1024 * (T / 2) + 2 ^ k * 1024 := by
      rw [Nat.pow_succ]; ring
    omega

/-- The two copies of the loop are one function. -/
theorem loop_eq : @simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop2 = @simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop0 := by
  delta simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop2 simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop0
  rfl

theorem fold (hp : ParentSpec) (key0 key1 iv0 : Array U32 4#usize)
    (hk : key0.val ++ key1.val = key.val) (hiv : iv0.val = IV0) (root : Bool)
    (arr : Array Cv 54#usize) : ∀ (st : List Cv) (n : Usize) (r : Cv), Holds arr n st →
    simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop3
      SI flags root () iv0 key0 key1 arr n r = ok (foldV key flags (rootFlag root) st r) := by
  intro st
  induction st with
  | nil =>
    intro n r h
    rw [simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop3.eq_1]
    rw [ite_eq_right (by have := h.1; simp at this; simp [this])]
    rfl
  | cons v0 st ih =>
    intro n r h
    have hn := h.1
    simp only [List.length_cons] at hn
    obtain ⟨n1, hn1, hn1v⟩ := eq_of_spec (Usize.sub_spec (x := n) (y := 1#usize) (by simp; omega))
    obtain ⟨p1, p2, p3⟩ := h.pop (m := n1) (by simpa using hn1v.1)
    have hone := hp.one key key0 key1 iv0 _ v0 r flags
      (rootFlag (root && decide (n1 = 0#usize))) _ hk hiv (blk_val v0 r) rfl
    rw [simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop3.eq_1]
    rw [ite_eq_left (by simp; omega)]
    simp only [lift, hn1, bind_tc_ok, bind_ok, uncurry_apply_pair,
      range_first, range_second, array_index arr n1 p1, p2,
      copy_first, copy_second,
      parent_eq, root_eq, flags_fold, hone]
    rw [ih n1 _ p3, foldV, decide_zero p3.1]
    congr 3
    cases st <;> cases root <;> simp [rootFlag]

end Blake3.OneShotMerge
