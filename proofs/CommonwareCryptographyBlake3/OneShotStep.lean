import CommonwareCryptographyBlake3.OneShotWalk

/-! # One batch of the walk

An iteration of the main loop of the one-shot hasher keeps its invariant, or returns the value of a
message that is one batch. By induction the walk returns the value of the message. Checked; nothing
here is trusted. -/

namespace Blake3.OneShotStep
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3
open Blake3.Tree (eq_of_spec sl_len_le)
open Blake3.Stack Blake3.OneShotOps Blake3.OneShotRow Blake3.OneShotReduce Blake3.OneShotMerge
open Blake3.OneShotWalk

variable {key : Key} {flags : U32} {base : U64} {m : List U8} {cs : Slice (Array U8 1024#usize)}
  {tl : Slice U8} {nf : Usize}

theorem shr_tz (d al : Usize) (j : Nat) (hj : j ≤ 4) (ha : al.val = 2 ^ j) :
    ∃ t : Usize, d >>> core.num.Usize.trailing_zeros al = ok t ∧ t.val = d.val / 2 ^ j := by
  have h := bits
  have hz : (core.num.Usize.trailing_zeros al).val = j := by rw [tz_val, ha, tz_pow _ _ (by omega)]
  obtain ⟨t, h1, h2, -⟩ := eq_of_spec (Usize.ShiftRight_spec d (core.num.Usize.trailing_zeros al)
    (by rw [hz]; omega))
  exact ⟨t, h1, by rw [h2, hz, Nat.shiftRight_eq_div_pow]⟩

/-- What is left of an iteration once the batch has the value `v`. -/
theorem advance (hp : ParentSpec) (ht : TreeSpec) (hm : Msg m cs tl nf base.val)
    (key0 key1 iv0 : Array U32 4#usize) (hk : key0.val ++ key1.val = key.val) (hiv : iv0.val = IV0)
    (root : Bool) (arr : Array Cv 54#usize) (n done al : Usize) (st : List Cv) (j : Nat)
    (hh : Holds arr n st) (hs : Stk key flags base.val st (m.take (done.val * 1024)))
    (hal : al.val = 2 ^ j) (hj : j ≤ 4) (hle : done.val + 2 ^ j ≤ nf.val) (hdvd : 2 ^ j ∣ done.val)
    (v : Cv) (hv : v = V key flags (base.val + done.val) ((m.drop (done.val * 1024)).take (2 ^ j * 1024)) 0#u32)
    (hroot : ¬ (root = true ∧ done.val = 0 ∧ 2 ^ j = nf.val ∧ tl.val.length = 0))
    (ih : ∀ (batch : Array Cv 16#usize) (parent : Array Cv 8#usize) (arr : Array Cv 54#usize)
      (n done' : Usize) (st : List Cv), done'.val = done.val + 2 ^ j → Holds arr n st →
      Stk key flags base.val st (m.take (done'.val * 1024)) →
      (done'.val = nf.val → tl.val.length = 0 → root = true → 2 ≤ st.length) →
      simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4 SI key base flags root () iv0 key0 key1
        cs tl nf batch parent arr n done' = ok (V key flags base.val m (rootFlag root))) :
    ∃ done' t n' v' n2, done + al = ok done' ∧
      done' >>> core.num.Usize.trailing_zeros al = ok t ∧
      simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop0 SI flags root () iv0 key0 key1 arr n v
        (decide (done' = nf) && decide (tl.val.length = 0)) t = ok (n', v') ∧
      Array.update arr n' v' = ok (arr.set n' v') ∧ n' + 1#usize = ok n2 ∧
      ∀ (batch : Array Cv 16#usize) (parent : Array Cv 8#usize),
        simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4 SI key base flags root () iv0 key0 key1
          cs tl nf batch parent (arr.set n' v') n2 done' = ok (V key flags base.val m (rootFlag root)) := by
  have hfull := hm.full
  have hbig := hm.big
  have hlt := hm.lt
  have hfit := hm.fit
  have hctr := hm.ctr
  have htl : tl.val.length = m.length - nf.val * 1024 := by rw [hm.tail, List.length_drop]
  have hpj : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hnb := nf.hBounds
  obtain ⟨done', h1, h1v⟩ := eq_of_spec (Usize.add_spec (x := done) (y := al) (by rw [hal]; clear hroot; scalar_tac))
  rw [hal] at h1v
  have hdn : done'.val ≤ nf.val := by omega
  have hb0 := Nat.mul_le_mul_right 1024 hdn
  have hb1 : done'.val * 1024 + 1024 ≤ Usize.max :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hb0 hfull) 1024) hfit
  have hb2 : base.val + done'.val * 1024 / 1024 + 1 ≤ U64.max := by
    rw [Nat.mul_div_cancel _ (by omega)]; omega
  obtain ⟨t, h2, h2v⟩ := shr_tz done' al j hj hal
  obtain ⟨q, hq⟩ := hdvd
  have hla : (m.take (done.val * 1024)).length = done.val * 1024 := by rw [List.length_take]; omega
  have hlb : ((m.drop (done.val * 1024)).take (2 ^ j * 1024)).length = 2 ^ j * 1024 := by
    rw [List.length_take, List.length_drop]; omega
  have hcat : m.take (done.val * 1024) ++ (m.drop (done.val * 1024)).take (2 ^ j * 1024) =
      m.take (done'.val * 1024) := by rw [h1v, Nat.add_mul, List.take_add]
  have hlc : (m.take (done'.val * 1024)).length = done'.val * 1024 := by rw [List.length_take]; omega
  have htv : t.val = q + 1 := by
    rw [h2v, h1v, hq, show 2 ^ j * q + 2 ^ j = 2 ^ j * (q + 1) by ring, Nat.mul_div_cancel_left _ hpj]
  let last := decide (done' = nf) && decide (tl.val.length = 0)
  have hlast : last = true → done'.val = nf.val ∧ tl.val.length = 0 := by
    intro h; simp only [last, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by rw [h.1], h.2⟩
  have hempty : ∀ st' : List Cv, st' = [] → st = st' → (last && root) = false := by
    intro st' h0 h0'
    rw [h0'] at hs
    have h3 := hs.nil_iff.mp h0
    rw [h3] at hla; simp at hla
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨h4, h5⟩ := hlast hc.1
    exact hroot ⟨hc.2, by omega, by omega, h5⟩
  obtain ⟨n', v', st', a', b', k', r1, r2, r3, r4, r5, r6, r7⟩ := OneShotMerge.merge (c := base.val) hp ht key0
    key1 iv0 hk hiv last root arr (q + 1) j t n v st _ _ htv (by omega) hh hs hlb
    (by rw [hla, hlb, hq]; ring) (by rw [hcat, hlc]; exact Nat.le_of_add_right_le hb1) (by rw [hcat, hlc]; exact hb2)
    (by
      rw [hla, Nat.mul_div_cancel _ (by omega), hv]
      cases st with
      | nil => simp [hempty [] rfl rfl, rootFlag]
      | cons v0 st0 => simp [rootFlag])
  rw [hcat] at r4
  have hpush := r3.push k' r5 r6
  rw [r4] at hpush
  have hdep := depth hpush (by rw [hlc]; exact Dvd.intro_left _ rfl) (by rw [hlc]; exact hb1)
  simp only [List.length_cons] at hdep
  have hn' := r2.1
  obtain ⟨n2, h3, h3v⟩ := add_one n' (by omega)
  have hhold := r2.push v' (by omega) h3v
  refine ⟨done', t, n', v', n2, h1, h2, r1, array_update arr n' v' (by simp; omega), h3, ?_⟩
  intro batch parent
  by_cases hfin : (last && root) = true ∧ st' = []
  · obtain ⟨hl, hst⟩ := hfin
    subst hst
    have ha' : a' = [] := r3
    subst ha'
    rw [hl] at r7
    simp only [Bool.and_eq_true] at hl
    obtain ⟨h4, h5⟩ := hlast hl.1
    rw [finish_root h5 key0 key1 iv0 root batch parent _ n2 done' v' hhold h4, r7]
    rw [h4, List.take_of_length_le (by omega), List.nil_append] at r4
    simp [r4, hl.2]
  · have hv' : v' = V key flags (base.val + a'.length / 1024) b' 0#u32 := by
      rw [r7]
      cases st' with
      | nil =>
        have : (last && root) = false := by simpa using hfin
        simp [this, rootFlag]
      | cons v0 st0 => simp [rootFlag]
    rw [← hv'] at hpush
    refine ih batch parent _ n2 done' _ h1v hhold hpush ?_
    intro h4 h5 h6
    have hl : (last && root) = true := by
      simp only [last, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨UScalar.eq_of_val_eq h4, h5⟩, h6⟩
    cases st' with
    | nil => exact absurd ⟨hl, rfl⟩ hfin
    | cons v0 st0 => simp

theorem entire (b : Bool) (done al nf : Usize) (tl : Slice U8) :
    (if b = true then if done = 0#usize then if al = nf then ok (decide (tl.val.length = 0)) else ok false
      else ok false else ok false : Result Bool) =
    ok (b && decide (done.val = 0) && decide (al = nf) && decide (tl.val.length = 0)) := by
  cases b
  · rfl
  · by_cases h : done = 0#usize
    · by_cases h' : al = nf <;> simp [h, h']
    · have : done.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
      simp [h, this]

theorem is_last (d nf : Usize) (tl : Slice U8) :
    (if d = nf then ok (decide (tl.val.length = 0)) else ok false : Result Bool) =
    ok (decide (d = nf) && decide (tl.val.length = 0)) := by
  by_cases h : d = nf <;> simp [h]

theorem index_from {α : Type} (s : Slice α) (a : Usize) (h : a.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := a } =
      ok (sl (s.val.drop a.val)) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  rw [ite_eq_left (by simpa using h)]
  congr 1
  exact sl_eq (by simp)

theorem slice_index_to {α : Type} (s : Slice α) (e : Usize) (h : e.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := e } =
      ok (sl (s.val.take e.val)) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left (by simpa using h)]
  congr 1
  exact sl_eq (by simp [List.slice])

/-- The chunks of a batch, hashed and reduced to `2 ^ e` subtrees. -/
theorem hash_batch (hch : ChunkSpec) (hp : ParentSpec) (ht : TreeSpec) (hm : Msg m cs tl nf base.val)
    (batch : Array Cv 16#usize) (parent : Array Cv 8#usize) (done al stop : Usize) (e d : Nat)
    (hal : al.val = 2 ^ (e + d)) (hj : e + d ≤ 4) (hle : done.val + 2 ^ (e + d) ≤ nf.val)
    (hs : stop.val = 2 ^ e) :
    ∃ x o b p ip, base + UScalar.cast .U64 done = ok x ∧
      simd.hash_chunks_in_portable SI () key (sl ((sl (cs.val.drop done.val)).val.take al.val)) x flags
        (sl (batch.val.take al.val)) = ok o ∧
      simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop1
        SI key flags () (wr batch 0#usize o) parent stop al false = ok (b, p, ip) ∧
      Row key flags (base.val + done.val) d (2 ^ e) (if ip then p.val else b.val)
        ((m.drop (done.val * 1024)).take (al.val * 1024)) := by
  have hfull := hm.full
  have hfit := hm.fit
  have hctr := hm.ctr
  have hlen := hm.len
  have hal16 : al.val ≤ 16 := by
    rw [hal]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hj) (by omega)
  have hcsl := cs.property
  have hbl : batch.val.length = 16 := batch.property
  rw [← hal] at hle
  have hlb : ((m.drop (done.val * 1024)).take (al.val * 1024)).length = al.val * 1024 := by
    rw [List.length_take, List.length_drop]; omega
  have hb0 := Nat.mul_le_mul_right 1024 (show al.val ≤ nf.val by omega)
  have hb1 : al.val * 1024 ≤ Usize.max :=
    Nat.le_trans (Nat.le_trans hb0 hfull) (Nat.le_of_add_right_le hfit)
  have hb2 : base.val + done.val + al.val * 1024 / 1024 + 1 ≤ U64.max := by
    rw [Nat.mul_div_cancel _ (by omega)]; omega
  obtain ⟨x, hx, hxv⟩ := counter base done (by omega)
  have e1 : (sl (cs.val.drop done.val)).val = cs.val.drop done.val :=
    sl_val _ (by rw [List.length_drop]; omega)
  have e2 : (sl ((sl (cs.val.drop done.val)).val.take al.val)).val = (cs.val.drop done.val).take al.val := by
    rw [e1]; exact sl_val _ (by rw [List.length_take, List.length_drop]; omega)
  have e3 : (sl (batch.val.take al.val)).val = batch.val.take al.val :=
    sl_val _ (by rw [List.length_take]; omega)
  obtain ⟨o, h1, h2, h3⟩ := chunks hch ht key flags x _ (sl (batch.val.take al.val)) al.val
    (by rw [e2, List.length_take, List.length_drop]; omega) (by rw [e3, List.length_take]; omega)
    (by omega)
  have hrow : Row key flags (base.val + done.val) 0 al.val (wr batch 0#usize o).val
      ((m.drop (done.val * 1024)).take (al.val * 1024)) := by
    intro i hi
    have hg : ((cs.val.drop done.val).take al.val)[i]! = cs.val[done.val + i]! := by
      rw [take_get _ _ _ hi]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
    rw [wr_get _ _ (by simp; omega) _ (by omega), h3 i hi, hxv, e2, hg, hm.chunk _ (by omega)]
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    rw [List.drop_take, List.take_take, List.drop_drop,
      Nat.min_eq_left (show 1024 ≤ al.val * 1024 - i * 1024 by omega), ← Nat.add_mul]
  obtain ⟨b, p, ip, r1, r2⟩ := reduce hp ht (by rw [hlb]; exact hb1) (by rw [hlb]; exact hb2) stop e hs d 0
    (wr batch 0#usize o) parent al false hal (by simpa using hal16) (by rw [hlb]; simp)
    (by simpa using hrow)
  exact ⟨x, o, b, p, ip, hx, h1, r1, by rw [Nat.zero_add, hs] at r2; exact r2⟩

end Blake3.OneShotStep
