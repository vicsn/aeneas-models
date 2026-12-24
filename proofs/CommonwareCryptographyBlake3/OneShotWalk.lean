import CommonwareCryptographyBlake3.OneShotReduce
import CommonwareCryptographyBlake3.OneShotMerge

/-! # The walk over the chunks of a message

The main loop of the one-shot hasher. It hashes the largest aligned batch of chunks that is left,
puts its value on the stack of completed subtrees, and folds the stack at the end. Checked; nothing
here is trusted. -/

namespace Blake3.OneShotWalk
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3
open Blake3.Tree (eq_of_spec sl_len_le)
open Blake3.Stack Blake3.OneShotOps Blake3.OneShotRow Blake3.OneShotReduce Blake3.OneShotMerge

/-- The full chunks `cs` and the last bytes `tl` of a message of more than one chunk. Its length
leaves room on the stack for a last incomplete chunk. -/
structure Msg (m : List U8) (cs : Slice (Array U8 1024#usize)) (tl : Slice U8) (nf : Usize) (c : Nat) :
    Prop where
  len : cs.val.length = nf.val
  chunk : ∀ i, i < nf.val → (cs.val[i]!).val = (m.drop (i * 1024)).take 1024
  tail : tl.val = m.drop (nf.val * 1024)
  full : nf.val * 1024 ≤ m.length
  lt : m.length < nf.val * 1024 + 1024
  big : 1024 < m.length
  fit : m.length + 1024 ≤ Usize.max
  ctr : c + m.length / 1024 + 1 ≤ U64.max

/-! ## The size of a batch -/

theorem tz_dvd (w x : Nat) : 2 ^ Nat.trailingZeros w x ∣ x := by
  induction w generalizing x with
  | zero => simp [Nat.trailingZeros]
  | succ w ih =>
    unfold Nat.trailingZeros
    split
    · obtain ⟨d, hd⟩ := ih (x / 2)
      have hx : x = 2 * (x / 2) := by omega
      generalize x / 2 = y at hd hx ⊢
      refine ⟨d, ?_⟩
      calc x = 2 * (2 ^ Nat.trailingZeros w y * d) := by rw [← hd]; exact hx
        _ = _ := by rw [Nat.pow_succ]; ring
    · simp

theorem tz_pow (w j : Nat) (h : j < w) : Nat.trailingZeros w (2 ^ j) = j := by
  induction w generalizing j with
  | zero => omega
  | succ w ih =>
    unfold Nat.trailingZeros
    cases j with
    | zero => simp
    | succ j =>
      have e : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
      rw [e, ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by omega), ih j (by omega)]

theorem tz_le (w x : Nat) : Nat.trailingZeros w x ≤ w := by
  induction w generalizing x with
  | zero => simp [Nat.trailingZeros]
  | succ w ih =>
    unfold Nat.trailingZeros
    split
    · have := ih (x / 2); omega
    · omega

theorem bits : 32 ≤ System.Platform.numBits ∧ System.Platform.numBits ≤ 64 := by
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem usize_max : Usize.max < 2 ^ 64 := by
  have h := bits.2
  have h1 : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h
  have h2 : 0 < 2 ^ System.Platform.numBits := Nat.pow_pos (by omega)
  have h3 : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max_def, Usize.numBits]
  omega

theorem tz_val (x : Usize) :
    (core.num.Usize.trailing_zeros x).val = Nat.trailingZeros System.Platform.numBits x.val := by
  have h1 := tz_le System.Platform.numBits x.val
  have h2 := bits
  show (BitVec.ofNat 32 (Nat.trailingZeros Usize.numBits x.val)).toNat = _
  rw [BitVec.toNat_ofNat]
  rw [show Usize.numBits = System.Platform.numBits by simp [Usize.numBits]]
  exact Nat.mod_eq_of_lt (by omega)

theorem shl_one (i : U32) (h : i.val ≤ 4) : ∃ p : Usize, 1#usize <<< i = ok p ∧ p.val = 2 ^ i.val := by
  have h2 := bits
  obtain ⟨p, hp, hv, -⟩ := eq_of_spec (Usize.ShiftLeft_spec 1#usize i (by omega))
  refine ⟨p, hp, ?_⟩
  have h3 : 2 ^ i.val ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) h
  have h4 : 2 ^ 32 ≤ Usize.size := by
    simp only [Usize.size, Usize.numBits, UScalarTy.numBits]
    exact Nat.pow_le_pow_right (by omega) h2.1
  rw [hv, Nat.shiftLeft_eq]
  simp only [UScalar.ofNatCore_val_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by omega)

/-- The number of chunks of the next batch: a power of two up to 16 that divides the number of
chunks before it. -/
theorem batch (nf done : Usize) (h : done.val < nf.val) :
    ∃ rem i2 p2 i5 al j, nf - done = ok rem ∧
      core.num.Usize.ilog2 (core.cmp.impls.OrdUsize.min rem
        simd.OperationHashSliceOpSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable.BATCH) = ok i2 ∧
      1#usize <<< i2 = ok p2 ∧
      1#usize <<< (core.cmp.impls.OrdU32.min (core.num.Usize.trailing_zeros done) 4#u32) = ok i5 ∧
      (if done = 0#usize then ok p2 else ok (core.cmp.impls.OrdUsize.min p2 i5) : Result Usize) = ok al ∧
      al.val = 2 ^ j ∧ j ≤ 4 ∧ done.val + 2 ^ j ≤ nf.val ∧ 2 ^ j ∣ done.val := by
  obtain ⟨rem, h1, h1v, -⟩ := eq_of_spec (Usize.sub_spec (x := nf) (y := done) (by omega))
  have hm : (core.cmp.impls.OrdUsize.min rem
      simd.OperationHashSliceOpSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable.BATCH).val
      = min rem.val 16 := by
    rw [core.cmp.impls.OrdUsize.min_val]; simp [global_simps]
  obtain ⟨mb, hmbe⟩ : ∃ mb, mb = core.cmp.impls.OrdUsize.min rem
    simd.OperationHashSliceOpSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable.BATCH := ⟨_, rfl⟩
  rw [← hmbe] at hm
  have hmb : mb.val ≠ 0 := by omega
  have hlog : mb.val.log2 ≤ 4 := by
    have := (Nat.log2_lt hmb (k := 5)).mpr (by omega)
    omega
  have hself := Nat.log2_self_le hmb
  obtain ⟨i2, h2, h2v⟩ : ∃ i2 : U32, core.num.Usize.ilog2 mb = ok i2 ∧ i2.val = mb.val.log2 := by
    refine ⟨_, by unfold core.num.Usize.ilog2; rw [ite_eq_right hmb], ?_⟩
    show (BitVec.ofNat 32 mb.val.log2).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hmbe] at h2
  obtain ⟨p2, h3, h3v⟩ := shl_one i2 (by omega)
  have hmin : (core.cmp.impls.OrdU32.min (core.num.Usize.trailing_zeros done) 4#u32).val =
      min (Nat.trailingZeros System.Platform.numBits done.val) 4 := by
    rw [core.cmp.impls.OrdU32.min_val, tz_val]; simp
  obtain ⟨i5, h4, h4v⟩ := shl_one _ (show (core.cmp.impls.OrdU32.min
    (core.num.Usize.trailing_zeros done) 4#u32).val ≤ 4 by omega)
  rw [hmin] at h4v
  rw [h2v] at h3v
  by_cases h0 : done = 0#usize
  · refine ⟨rem, i2, p2, i5, p2, mb.val.log2, h1, h2, h3, h4, by rw [ite_eq_left h0], h3v, hlog, by omega, ?_⟩
    subst h0; simp
  · have hz : (core.cmp.impls.OrdUsize.min p2 i5).val = min p2.val i5.val :=
      core.cmp.impls.OrdUsize.min_val ..
    have hd := tz_dvd System.Platform.numBits done.val
    generalize Nat.trailingZeros System.Platform.numBits done.val = z at *
    have hd5 : i5.val ∣ done.val := by
      rw [h4v]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd
    by_cases hle : mb.val.log2 ≤ min z 4
    · have hp : 2 ^ mb.val.log2 ≤ 2 ^ min z 4 := Nat.pow_le_pow_right (by omega) hle
      refine ⟨rem, i2, p2, i5, _, mb.val.log2, h1, h2, h3, h4, by rw [ite_eq_right h0], by omega, hlog,
        by omega, ?_⟩
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd
    · have hp : 2 ^ min z 4 ≤ 2 ^ mb.val.log2 := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨rem, i2, p2, i5, _, min z 4, h1, h2, h3, h4, by rw [ite_eq_right h0], by omega, by omega,
        by omega, ?_⟩
      rw [← h4v]; exact hd5

theorem add_one (n : Usize) (h : n.val ≤ 60) : ∃ x : Usize, n + 1#usize = ok x ∧ x.val = n.val + 1 := by
  obtain ⟨x, hx, hv⟩ := eq_of_spec (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
  exact ⟨x, hx, by simpa using hv⟩

/-! ## The end of the walk -/

variable {key : Key} {flags : U32} {base : U64} {m : List U8} {cs : Slice (Array U8 1024#usize)}
  {tl : Slice U8} {nf : Usize}

/-- A stack of whole chunks has at most 53 values: 54 of them make `2 ^ 54 - 1` chunks. -/
theorem depth {c st l} (h : Stk key flags c st l) (hd : 1024 ∣ l.length)
    (hl : l.length + 1024 ≤ Usize.max) : st.length ≤ 53 := by
  by_contra hc
  have h1 := h.size 0 (by simpa using hd)
  have h2 : 2 ^ 54 ≤ 2 ^ (0 + st.length) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := usize_max
  have h4 : (2 ^ 54 - 1) * 1024 ≤ (2 ^ (0 + st.length) - 2 ^ 0) * 1024 :=
    Nat.mul_le_mul_right _ (by omega)
  have h5 := Nat.le_trans h4 h1
  norm_num at h5 h3
  omega

theorem is_empty (s : Slice U8) : core.slice.Slice.is_empty s = ok (decide (s.val.length = 0)) := by
  simp [core.slice.Slice.is_empty]

/-- The state of the loop, at the end of the full chunks. -/
theorem finish (hch : ChunkSpec) (hp : ParentSpec) (ht : TreeSpec) (hm : Msg m cs tl nf base.val)
    (key0 key1 iv0 : Array U32 4#usize) (hk : key0.val ++ key1.val = key.val) (hiv : iv0.val = IV0)
    (root : Bool) (batch : Array Cv 16#usize) (parent : Array Cv 8#usize) (arr : Array Cv 54#usize)
    (n done : Usize) (st : List Cv) (hh : Holds arr n st)
    (hs : Stk key flags base.val st (m.take (nf.val * 1024))) (hd : done.val = nf.val)
    (hr : tl.val.length = 0 → root = true → 2 ≤ st.length) :
    simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4 SI key base flags root () iv0 key0 key1
      cs tl nf batch parent arr n done = ok (V key flags base.val m (rootFlag root)) := by
  have htl : tl.val.length = m.length - nf.val * 1024 := by rw [hm.tail, List.length_drop]
  have hfull := hm.full
  have hbig := hm.big
  have hlt := hm.lt
  have hfit := hm.fit
  have hctr := hm.ctr
  have hla : (m.take (nf.val * 1024)).length = nf.val * 1024 := by rw [List.length_take]; omega
  have hne : st ≠ [] := by
    intro h0
    have := hs.nil_iff.mp h0
    rw [this] at hla; simp at hla; omega
  have hsl := hh.1
  have hcap := hfit
  rw [simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4.eq_1, ite_eq_right (by scalar_tac)]
  simp only [is_empty, bind_tc_ok, bind_ok]
  by_cases h0 : tl.val.length = 0
  · have hmm : m.take (nf.val * 1024) = m := List.take_of_length_le (by omega)
    rw [hmm] at hs
    simp only [h0, decide_true, ite_true, bind_tc_ok, bind_ok, uncurry_apply_pair]
    cases st with
    | nil => exact absurd rfl hne
    | cons v st0 =>
      simp only [List.length_cons] at hsl hr
      obtain ⟨n1, hn1, hn1v, -⟩ := eq_of_spec (Usize.sub_spec (x := n) (y := 1#usize) (by simp; omega))
      obtain ⟨p1, p2, p3⟩ := hh.pop (m := n1) (by simpa using hn1v)
      simp only [hn1, bind_tc_ok, bind_ok, array_index arr n1 p1, p2]
      rw [fold hp key0 key1 iv0 hk hiv root arr st0 n1 v p3]
      obtain ⟨k, a, b, e1, e2, e3, e4, e5⟩ := hs
      have hpk : 0 < 2 ^ k := Nat.pow_pos (by omega)
      have hv : v = V key flags (base.val + a.length / 1024) b (if st0 = [] then rootFlag root else 0#u32) := by
        rw [e4]
        by_cases hst : st0 = []
        · have : root = false := by
            cases root with
            | false => rfl
            | true => have := hr h0 rfl; simp [hst] at this
          simp [hst, this, rootFlag]
        · simp [hst]
      rw [hv, foldV_eq ht (rootFlag root) e5 (k + 1) e3 (by omega) (by
          rw [e2]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
        (by rw [← e1]; omega) (by rw [← e1]; exact hctr), ← e1]
  · obtain ⟨x, hx, hxv⟩ := counter base nf (by omega)
    have hdep : st.length ≤ 53 := depth hs (by rw [hla]; exact Dvd.intro_left _ rfl) (by omega)
    have hone := hch.single key tl x flags false (by omega)
    obtain ⟨n2, hn2, hn2v'⟩ := add_one n (by omega)
    obtain ⟨n1, hn1, hn1v, -⟩ := eq_of_spec (Usize.sub_spec (x := n2) (y := 1#usize) (by rw [hn2v']; simp))
    have hpush := hh.push (chunkV key tl.val x flags (rootFlag false)) (by omega) hn2v'
    obtain ⟨p1, p2, p3⟩ := hpush.pop (m := n1) (by simpa using hn1v)
    simp only [h0, decide_false, Bool.false_eq_true, ite_false, lift, hx, hone, bind_tc_ok, bind_ok,
      uncurry_apply_pair, array_update arr n _ (show n.val < (54#usize).val by simp; omega), hn2, hn1,
      array_index (arr.set n (chunkV key tl.val x flags (rootFlag false))) n1 p1, p2]
    rw [fold hp key0 key1 iv0 hk hiv root _ st n1 _ p3, V_chunk ht key flags _ x _ _ hxv (by omega)]
    have := foldV_eq ht (rootFlag root) hs 0 (by rw [hla]; exact ⟨nf.val, by ring⟩)
      (b := tl.val) (by omega) (by simp; omega)
      (by rw [hm.tail, List.take_append_drop]; omega) (by rw [hm.tail, List.take_append_drop]; exact hctr)
    rw [ite_eq_right hne, hla, Nat.mul_div_cancel _ (by omega), hm.tail, List.take_append_drop] at this
    rw [hm.tail]
    exact congrArg ok this

/-- The last merge has added the root. -/
theorem finish_root (hempty : tl.val.length = 0) (key0 key1 iv0 : Array U32 4#usize)
    (root : Bool) (batch : Array Cv 16#usize) (parent : Array Cv 8#usize) (arr : Array Cv 54#usize)
    (n done : Usize) (v : Cv) (hh : Holds arr n [v]) (hd : done.val = nf.val) :
    simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4 SI key base flags root () iv0 key0 key1
      cs tl nf batch parent arr n done = ok v := by
  have hsl := hh.1
  simp only [List.length_cons, List.length_nil] at hsl
  obtain ⟨n1, hn1, hn1v, -⟩ := eq_of_spec (Usize.sub_spec (x := n) (y := 1#usize) (by simp; omega))
  obtain ⟨p1, p2, p3⟩ := hh.pop (m := n1) (by simpa using hn1v)
  rw [simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4.eq_1, ite_eq_right (by scalar_tac)]
  simp only [is_empty, hempty, decide_true, ite_true, hn1, bind_tc_ok, bind_ok, uncurry_apply_pair,
    array_index arr n1 p1, p2]
  rw [simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop3.eq_1, ite_eq_right (by have := p3.1; simp at this; simp [this])]

end Blake3.OneShotWalk
