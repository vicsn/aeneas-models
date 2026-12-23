import LawfulCheck.Check
import CommonwareCryptographyCrc.Gen.Funs

/-! # Cross-backend CRC-32C equivalence

Proves `crc32c_word_consistent` of `cryptography/crc/src/formal/claims.rs`:
table-driven `crc32c::portable` agrees with `crc32c::simd::full_words` on any
initial CRC and any 8-byte word across all four non-scalar emulated SIMD backends
(`EmulatedX86V3`, `EmulatedX86V4C`, `EmulatedArmV9`, `EmulatedNeon`).

In fact, we prove the general slice theorem: for every `crc : Std.U32` and every
byte slice `data : Slice Std.U8`, `crc32c.portable crc data` and
`commonware_simd.emulated.common.crc32c crc data` compute the exact same pure
bit-level CRC-32C fold. Checked; nothing here is trusted. -/

namespace crc32c_equiv
open Aeneas Aeneas.Std Result
open commonware_cryptography_crc

private theorem returns_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

private theorem ok_bind {α β : Type _} (x : α) (f : α → Result β) :
    (do let y ← ok x; f y) = f x := by
  simp

private theorem u32_eq_of_bv {a b : Std.U32} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl

private theorem u64_eq_of_bv {a b : Std.U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl



private theorem repeat_succ {α : Type _} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (repeat_succ f n x)

private theorem bv32_getLsbD_ge (w : BitVec 32) (n : Nat) (hn : 32 ≤ n) :
    w.getLsbD n = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hn))

/-- One reflected CRC-32C bit step on a 32-bit state. -/
private def crcStep1 (c : BitVec 32) : BitVec 32 :=
  if c.getLsbD 0 then (c >>> 1) ^^^ 0x82F63B78#32 else c >>> 1

/-- Eight reflected CRC-32C bit steps (one byte). -/
private def crcStep8 (c : BitVec 32) : BitVec 32 :=
  Nat.repeat crcStep1 8 c

/-- Pure byte-wise CRC-32C fold over a list of bytes. -/
private def crcFold (c : BitVec 32) : List Std.U8 → BitVec 32
  | [] => c
  | b :: bs => crcFold (crcStep8 (c ^^^ b.bv.setWidth 32)) bs

/-- `crcStep1` is GF(2)-linear. -/
private theorem crcStep1_xor (a b : BitVec 32) :
    crcStep1 (a ^^^ b) = crcStep1 a ^^^ crcStep1 b := by
  unfold crcStep1
  rw [BitVec.getLsbD_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;>
    simp [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Bool.xor_comm, Bool.xor_left_comm]

/-- `n` iterations of `crcStep1` are GF(2)-linear. -/
private theorem crcStepN_xor (n : Nat) (a b : BitVec 32) :
    Nat.repeat crcStep1 n (a ^^^ b) = Nat.repeat crcStep1 n a ^^^ Nat.repeat crcStep1 n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.repeat]
    rw [ih, crcStep1_xor]

/-- When bit 0 is clear, `crcStep1` is a plain 1-bit right shift. -/
private theorem crcStep1_even (c : BitVec 32) (h0 : c.getLsbD 0 = false) :
    crcStep1 c = c >>> 1 := by
  unfold crcStep1
  rw [h0]
  rfl

/-- When the low `k` bits of `c` are clear, `k` steps of `crcStep1` shift right by `k`. -/
private theorem crcStepN_low_zero : ∀ (k : Nat) (c : BitVec 32),
    (∀ j, j < k → c.getLsbD j = false) →
    Nat.repeat crcStep1 k c = c >>> k := by
  intro k
  induction k with
  | zero => intro c _; simp [Nat.repeat]
  | succ k ih =>
    intro c hzero
    rw [repeat_succ, crcStep1_even c (hzero 0 (by omega))]
    rw [ih (c >>> 1)]
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_ushiftRight]
      congr 1; omega
    · intro j hj
      rw [BitVec.getLsbD_ushiftRight]
      have hlt : 1 + j < k + 1 := by omega
      exact hzero (1 + j) hlt

private theorem high_mask_getLsbD (j : Nat) (hj : j < 32) :
    (0xFFFFFF00#32).getLsbD j = decide (8 ≤ j) := by
  have heq : (0xFFFFFF00#32 : BitVec 32) = (~~~(0#32)) <<< 8 := rfl
  rw [heq, BitVec.getLsbD_shiftLeft]
  by_cases hj8 : 8 ≤ j
  · have hlt : j - 8 < 32 := by omega
    have hall : (~~~(0#32)).getLsbD (j - 8) = true := by
      rw [BitVec.getLsbD_not]
      simp [hlt]
    simp only [hj8, show ¬(j < 8) by omega, hj, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true]
    exact hall
  · simp [hj8, show j < 8 by omega]

/-- Core table-equivalence identity: 8 bit-steps on `c ^^^ byte` equal
    `(c >>> 8) ^^^ crcStep8 ((c.setWidth 8 ^^^ byte).setWidth 32)`. -/
private theorem crcStep8_table_eq (c : BitVec 32) (b : BitVec 8) :
    crcStep8 (c ^^^ b.setWidth 32)
      = (c >>> 8) ^^^ crcStep8 ((c.setWidth 8 ^^^ b).setWidth 32) := by
  have hsplit : c ^^^ b.setWidth 32
      = (c &&& 0xFFFFFF00#32) ^^^ (c.setWidth 8 ^^^ b).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      hj, decide_true, Bool.true_and, high_mask_getLsbD j hj]
    by_cases hj8 : j < 8
    · simp [hj8, show ¬(8 ≤ j) by omega]
    · simp [hj8, show 8 ≤ j by omega]
  have hhigh : crcStep8 (c &&& 0xFFFFFF00#32) = c >>> 8 := by
    unfold crcStep8
    rw [crcStepN_low_zero 8 (c &&& 0xFFFFFF00#32)]
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
      by_cases hj24 : 8 + j < 32
      · rw [high_mask_getLsbD (8 + j) hj24]
        simp [show 8 ≤ 8 + j by omega]
      · have hge : 32 ≤ 8 + j := by omega
        simp [bv32_getLsbD_ge c (8 + j) hge]
    · intro j hj
      rw [BitVec.getLsbD_and, high_mask_getLsbD j (by omega)]
      simp [show ¬(8 ≤ j) by omega]
  rw [hsplit]
  unfold crcStep8
  rw [crcStepN_xor 8, ← crcStep8, hhigh]

/-- `c &&& 1#u32 != 0#u32` iff `c.bv.getLsbD 0 = true`. -/
private theorem and_one_ne_zero_iff (c : Std.U32) :
    ((c &&& 1#u32) != 0#u32) = c.bv.getLsbD 0 := by
  have hbv : (c &&& 1#u32).bv = if c.bv.getLsbD 0 then 1#32 else 0#32 := by
    rw [UScalar.bv_and]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and]
    cases j with
    | zero => cases h : c.bv.getLsbD 0 <;> simp
    | succ k =>
      have h1 : (1#32).getLsbD (k + 1) = false := by simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
      cases h : c.bv.getLsbD 0 <;> simp [h1]
  cases h0 : c.bv.getLsbD 0 with
  | true =>
    have hne : c &&& 1#u32 ≠ 0#u32 := by
      intro heq
      have := congrArg UScalar.bv heq
      rw [hbv, h0] at this
      exact absurd this (by decide)
    simp [bne_iff_ne, hne]
  | false =>
    have heq : c &&& 1#u32 = 0#u32 := by
      apply u32_eq_of_bv
      exact hbv.trans (by rw [h0]; rfl)
    simp [heq]

/-- `TABLE_loop0_loop0` executes `8 - bit` iterations of `crcStep1`. -/
private theorem table_bit_loop_eq : ∀ (rem : Nat) (bit : Std.I32) (crc : Std.U32),
    0 ≤ bit.val → bit.val + rem = 8 →
    crc32c.TABLE_loop0_loop0 crc bit ⦃ r => r.bv = Nat.repeat crcStep1 rem crc.bv ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro bit crc hbit hsum
    rw [crc32c.TABLE_loop0_loop0]
    have h8 : (8#i32 : Std.I32).val = 8 := rfl
    have hge : ¬ (bit < 8#i32) := by
      rw [IScalar.lt_equiv, h8]; omega
    simp [hge, Nat.repeat]
  | succ rem ih =>
    intro bit crc hbit hsum
    rw [crc32c.TABLE_loop0_loop0]
    have h8 : (8#i32 : Std.I32).val = 8 := rfl
    have hlt : bit < 8#i32 := by
      rw [IScalar.lt_equiv, h8]; omega
    simp only [hlt, ↓reduceIte]
    step as ⟨i, i_post, i_post1⟩
    step as ⟨i1, i1_post, i1_post1⟩
    unfold core.num.U32.wrapping_neg
    rw [ok_bind]
    step as ⟨i3, i3_post, i3_post1⟩
    step as ⟨crc1, crc1_post, crc1_post1⟩
    step as ⟨bit1, bit1_post⟩
    have hstep : crc1.bv = crcStep1 crc.bv := by
      have hbit : crc.bv &&& 1#32 = if crc.bv.getLsbD 0 then 1#32 else 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro k
        by_cases hk : k = 0
        · subst hk
          cases hx : crc.bv.getLsbD 0
          · simp [BitVec.getLsbD, Nat.testBit_zero] at hx ⊢; omega
          · simp [BitVec.getLsbD, Nat.testBit_zero] at hx ⊢; omega
        · cases crc.bv.getLsbD 0 <;> simp [hk]
      have hsub : (core.num.U32.wrapping_sub 0#u32 i1).bv = 0#32 - i1.bv := rfl
      have hpoly : crc32c.POLYNOMIAL.bv = 0x82F63B78#32 := by unfold crc32c.POLYNOMIAL; rfl
      have h1bv : (1#u32 : Std.U32).bv = 1#32 := rfl
      simp only [crc1_post1, i_post1, i3_post1, hsub, i1_post1, h1bv, hpoly]
      unfold crcStep1
      rw [hbit]
      cases crc.bv.getLsbD 0 <;> simp
    rw [repeat_succ, ← hstep]
    exact ih bit1 crc1 (by omega) (by omega)

/-- `TABLE_loop0` fills entries `i..256` with `crcStep8 (BitVec.ofNat 32 k)`. -/
private theorem table_outer_loop_eq : ∀ (rem : Nat) (i : Std.Usize) (tbl : Array Std.U32 256#usize),
    i.val + rem = 256 →
    (∀ k : Nat, k < i.val → (tbl[k]!).bv = crcStep8 (BitVec.ofNat 32 k)) →
    crc32c.TABLE_loop0 tbl i ⦃ r =>
      ∀ k : Nat, k < 256 → (r[k]!).bv = crcStep8 (BitVec.ofNat 32 k) ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro i tbl hsum hinv
    rw [crc32c.TABLE_loop0]
    step
    have hge : ¬ (i < Slice.len s) := by
      rw [UScalar.lt_equiv]; simp [s_post]; omega
    simp only [hge, ↓reduceIte]
    simp
    intro k hk; exact hinv k (by omega)
  | succ rem ih =>
    intro i tbl hsum hinv
    rw [crc32c.TABLE_loop0]
    step
    have hlt : i < Slice.len s := by
      rw [UScalar.lt_equiv]; simp [s_post]; omega
    simp only [hlt, ↓reduceIte]
    step
    step with table_bit_loop_eq 8 0#i32 crc (by decide) (by decide)
    step
    step
    apply ih i2 table1 (by omega)
    intro k hk
    by_cases hki : k = i.val
    · subst hki
      have hset : table1[i.val]! = crc1 := by
        simp [table1_post, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega : i.val < (tbl.val.set i.val crc1).length)]
      rw [hset]
      rw [crc1_post]
      have hbv : crc.bv = BitVec.ofNat 32 i.val := by
        rw [crc_post]
        apply BitVec.eq_of_toNat_eq
        simp
      rw [hbv]; rfl
    · have hkeep : table1[k]! = tbl[k]! := by
        have hlt256 : k < 256 := by omega
        simp [table1_post, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega : k < (tbl.val.set i.val crc1).length),
          List.getElem?_eq_getElem (by simp; omega : k < tbl.val.length),
          List.getElem_set_ne (Ne.symm hki)]
      rw [hkeep]
      exact hinv k (by omega)

/-- `crc32c.TABLE` succeeds with entry `k` equal to `crcStep8 (BitVec.ofNat 32 k)`. -/
private theorem table_spec :
    crc32c.TABLE ⦃ tbl => ∀ k : Nat, k < 256 → (tbl[k]!).bv = crcStep8 (BitVec.ofNat 32 k) ⦄ := by
  unfold crc32c.TABLE
  exact table_outer_loop_eq 256 0#usize (Array.repeat 256#usize 0#u32) (by decide) (by intro k hk; have h0 : (0#usize : Std.Usize).val = 0 := rfl; omega)

private theorem range_i32_next_none8 (bit : Std.I32) (hge : ¬ bit.val < 8) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32
      { start := bit, «end» := 8#i32 }
    = ok (none, { start := bit, «end» := 8#i32 }) := by
  unfold core.iter.range.IteratorRange.next
  dsimp only [core.iter.range.StepI32, core.iter.range.IScalarStep, core.cmp.PartialOrdI32]
  have hlt : core.cmp.impls.PartialOrdI32.lt bit 8#i32 = false := by
    simp [core.cmp.impls.PartialOrdI32.lt, hge]
  simp [hlt]

private theorem range_i32_next_some8 (bit : Std.I32) (_h0 : 0 ≤ bit.val) (hlt : bit.val < 8) :
    ∃ b1 : Std.I32,
      core.iter.range.IteratorRange.next core.iter.range.StepI32
        { start := bit, «end» := 8#i32 }
      = ok (some bit, { start := b1, «end» := 8#i32 }) ∧ b1.val = bit.val + 1 := by
  have hspec : core.iter.range.IteratorRange.next core.iter.range.StepI32
      { start := bit, «end» := 8#i32 }
      ⦃ r => ∃ b1 : Std.I32, r = (some bit, { start := b1, «end» := 8#i32 }) ∧ b1.val = bit.val + 1 ⦄ := by
    unfold core.iter.range.IteratorRange.next
    dsimp only [core.iter.range.StepI32, core.iter.range.IScalarStep, core.cmp.PartialOrdI32,
      core.clone.CloneI32, liftFun2, liftFun1, Bind.bind]
    have hlt_b : core.cmp.impls.PartialOrdI32.lt bit 8#i32 = true := by
      simp [core.cmp.impls.PartialOrdI32.lt, hlt]
    rw [hlt_b, ok_bind]
    dsimp only [core.clone.impls.CloneI32.clone]
    split_ifs
    · rw [ok_bind]
      have hfc : core.iter.range.IScalarStep.forward_checked bit 1#usize ⦃ n =>
          ∃ b1 : Std.I32, n = some b1 ∧ b1.val = bit.val + 1 ⦄ := by
        unfold core.iter.range.IScalarStep.forward_checked
        step*
      obtain ⟨_, hfc_ok, ⟨b1, rfl, hb1⟩⟩ := returns_of_spec hfc
      rw [hfc_ok, ok_bind]
      simp [hb1]
    · contradiction
  obtain ⟨_, hnext, ⟨b1, rfl, hb1⟩⟩ := returns_of_spec hspec
  exact ⟨b1, hnext, hb1⟩

/-- `commonware_simd.emulated.common.crc32c_loop0_loop0` executes `8 - bit` steps of `crcStep1`. -/
private theorem simd_bit_loop_eq : ∀ (rem : Nat) (bit : Std.I32) (crc : Std.U32),
    0 ≤ bit.val → bit.val + rem = 8 →
    commonware_simd.emulated.common.crc32c_loop0_loop0 { start := bit, «end» := 8#i32 } crc
      ⦃ r => r.bv = Nat.repeat crcStep1 rem crc.bv ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro bit crc hbit hsum
    rw [commonware_simd.emulated.common.crc32c_loop0_loop0]
    rw [range_i32_next_none8 bit (by omega), ok_bind]
    change ok crc ⦃ r => r.bv = Nat.repeat crcStep1 0 crc.bv ⦄
    simp [Nat.repeat]
  | succ rem ih =>
    intro bit crc hbit hsum
    rw [commonware_simd.emulated.common.crc32c_loop0_loop0]
    obtain ⟨b1, hnext, hb1⟩ := range_i32_next_some8 bit hbit (by omega)
    rw [hnext, ok_bind]
    change (do
      let i ← crc >>> 1#i32
      let i1 ← lift (crc &&& 1#u32)
      let i2 ← core.num.U32.wrapping_neg i1
      let i3 ← lift (2197175160#u32 &&& i2)
      let crc1 ← lift (i ^^^ i3)
      commonware_simd.emulated.common.crc32c_loop0_loop0 { start := b1, «end» := 8#i32 } crc1)
      ⦃ r => r.bv = Nat.repeat crcStep1 (rem + 1) crc.bv ⦄
    step as ⟨i, i_post, i_post1⟩
    step as ⟨i1, i1_post, i1_post1⟩
    unfold core.num.U32.wrapping_neg
    rw [ok_bind]
    step as ⟨i3, i3_post, i3_post1⟩
    step as ⟨crc1, crc1_post, crc1_post1⟩
    have hstep : crc1.bv = crcStep1 crc.bv := by
      have hbit : crc.bv &&& 1#32 = if crc.bv.getLsbD 0 then 1#32 else 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro k
        by_cases hk : k = 0
        · subst hk
          cases hx : crc.bv.getLsbD 0
          · simp [BitVec.getLsbD, Nat.testBit_zero] at hx ⊢; omega
          · simp [BitVec.getLsbD, Nat.testBit_zero] at hx ⊢; omega
        · cases crc.bv.getLsbD 0 <;> simp [hk]
      have hsub : (core.num.U32.wrapping_sub 0#u32 i1).bv = 0#32 - i1.bv := rfl
      have h1bv : (1#u32 : Std.U32).bv = 1#32 := rfl
      have hpbv : (2197175160#u32 : Std.U32).bv = 0x82F63B78#32 := rfl
      simp only [crc1_post1, i_post1, i3_post1, hsub, i1_post1, h1bv, hpbv]
      unfold crcStep1
      rw [hbit]
      cases crc.bv.getLsbD 0 <;> simp
    rw [repeat_succ, ← hstep]
    exact ih b1 crc1 (by omega) (by omega)

/-- `commonware_simd.emulated.common.crc32c_loop0` computes `crcFold` over `iter.slice.val.drop iter.i`. -/
private theorem simd_byte_loop_eq :
    ∀ (rem : Nat) (iter : core.slice.iter.Iter Std.U8) (crc : Std.U32),
      iter.i + rem = iter.slice.val.length →
      commonware_simd.emulated.common.crc32c_loop0 iter crc
        ⦃ r => r.bv = crcFold crc.bv (iter.slice.val.drop iter.i) ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro iter crc hsum
    rw [commonware_simd.emulated.common.crc32c_loop0]
    step
    cases o with
    | none =>
      change ok crc ⦃ r => r.bv = crcFold crc.bv (iter.slice.val.drop iter.i) ⦄
      have hdrop : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop]
      simp [crcFold]
    | some byte =>
      have hlt : iter.i < iter.slice.val.length := by
        have := List.getElem?_eq_some_iff.mp o_post.symm
        exact this.1
      omega
  | succ rem ih =>
    intro iter crc hsum
    rw [commonware_simd.emulated.common.crc32c_loop0]
    step
    cases o with
    | none =>
      have hge : iter.slice.val.length ≤ iter.i := List.getElem?_eq_none_iff.mp o_post.symm
      omega
    | some byte =>
      change (do
        let i ← lift (core.convert.num.FromU32U8.from byte)
        let crc1 ← lift (crc ^^^ i)
        let crc2 ← commonware_simd.emulated.common.crc32c_loop0_loop0 { start := 0#i32, «end» := 8#i32 } crc1
        commonware_simd.emulated.common.crc32c_loop0 iter1 crc2)
        ⦃ r => r.bv = crcFold crc.bv (iter.slice.val.drop iter.i) ⦄
      have hlt : iter.i < iter.slice.val.length := by omega
      have hbe : iter.slice.val[iter.i]'hlt = byte := by
        have h := o_post.symm
        rw [List.getElem?_eq_getElem hlt] at h
        exact Option.some.inj h
      have hdrop : iter.slice.val.drop iter.i = byte :: iter.slice.val.drop (iter.i + 1) := by
        rw [← hbe, List.drop_eq_getElem_cons hlt]
      have hi1 : iter1.i = iter.i + 1 := by
        rw [o_post2]; simp [Slice.length, hlt]
      simp only [lift, ok_bind]
      let crc1 := crc ^^^ core.convert.num.FromU32U8.from byte
      obtain ⟨crc2, hcrc2_ok, hcrc2_bv⟩ :=
        returns_of_spec (simd_bit_loop_eq 8 0#i32 crc1 (by decide) (by decide))
      rw [hcrc2_ok, ok_bind]
      have hstep : crc2.bv = crcStep8 (crc.bv ^^^ byte.bv.setWidth 32) := by
        rw [hcrc2_bv]
        have hbv : U32.bv crc1 = crc.bv ^^^ byte.bv.setWidth 32 := by
          show (crc ^^^ core.convert.num.FromU32U8.from byte).bv = _
          rw [UScalar.bv_xor]
          congr 1
        rw [hbv]
        rfl
      have hih := ih iter1 crc2 (by rw [o_post1, hi1]; omega)
      rw [hdrop, crcFold, ← hstep]
      simpa [o_post1, hi1] using hih

/-- `crc32c.portable_loop` computes the exact same `crcFold`. -/
private theorem portable_loop_eq :
    ∀ (rem : Nat) (iter : core.slice.iter.Iter Std.U8) (crc : Std.U32),
      iter.i + rem = iter.slice.val.length →
      crc32c.portable_loop iter crc
        ⦃ r => r.bv = crcFold crc.bv (iter.slice.val.drop iter.i) ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro iter crc hsum
    rw [crc32c.portable_loop]
    step
    cases o with
    | none =>
      change ok crc ⦃ r => r.bv = crcFold crc.bv (iter.slice.val.drop iter.i) ⦄
      have hdrop : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop]
      simp [crcFold]
    | some byte =>
      have hlt : iter.i < iter.slice.val.length := by
        have := List.getElem?_eq_some_iff.mp o_post.symm
        exact this.1
      omega
  | succ rem ih =>
    intro iter crc hsum
    rw [crc32c.portable_loop]
    step
    cases o with
    | none =>
      have hge : iter.slice.val.length ≤ iter.i := List.getElem?_eq_none_iff.mp o_post.symm
      omega
    | some byte =>
      change (do
        let i ← crc >>> 8#i32
        let a ← crc32c.TABLE
        let i1 ← lift (UScalar.cast .U8 crc)
        let i2 ← lift (i1 ^^^ byte)
        let i3 ← lift (core.convert.num.FromUsizeU8.from i2)
        let i4 ← Array.index_usize a i3
        let crc1 ← lift (i ^^^ i4)
        crc32c.portable_loop iter1 crc1)
        ⦃ r => r.bv = crcFold crc.bv (iter.slice.val.drop iter.i) ⦄
      have hlt : iter.i < iter.slice.val.length := by omega
      have hbe : iter.slice.val[iter.i]'hlt = byte := by
        have h := o_post.symm
        rw [List.getElem?_eq_getElem hlt] at h
        exact Option.some.inj h
      have hdrop : iter.slice.val.drop iter.i = byte :: iter.slice.val.drop (iter.i + 1) := by
        rw [← hbe, List.drop_eq_getElem_cons hlt]
      have hi1 : iter1.i = iter.i + 1 := by
        rw [o_post2]; simp [Slice.length, hlt]
      step as ⟨i, i_post, i_post1⟩
      obtain ⟨a, ha_ok, ha_post⟩ := returns_of_spec table_spec
      rw [ha_ok, ok_bind]
      simp only [lift, ok_bind]
      let i1 := UScalar.cast .U8 crc
      let i2 := i1 ^^^ byte
      let i3 := core.convert.num.FromUsizeU8.from i2
      have hi3_val : i3.val = i2.val := by
        show (BitVec.setWidth System.Platform.numBits i2.bv).toNat = i2.bv.toNat
        rw [BitVec.toNat_setWidth]
        have hnb : 8 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i2.bv.isLt (Nat.pow_le_pow_right (by decide) hnb))
      have hi3_lt : i3.val < 256 := by
        rw [hi3_val]
        exact i2.bv.isLt
      step as ⟨i4, i4_post⟩
      · change i3.val < a.val.length
        rw [a.property]
        exact hi3_lt
      let crc1 := i ^^^ i4
      have hstep : crc1.bv = crcStep8 (crc.bv ^^^ byte.bv.setWidth 32) := by
        rw [crcStep8_table_eq crc.bv byte.bv]
        show (i ^^^ i4).bv = _
        rw [UScalar.bv_xor, i_post1]
        congr 1
        have hi4_eq : i4 = a[i3.val]! := by
          have hlen : i3.val < a.val.length := by simp [hi3_lt]
          rw [i4_post]
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hlen, Option.getD_some]
          rfl
        rw [hi4_eq]
        refine (ha_post i3.val hi3_lt).trans (congrArg crcStep8 ?_)
        apply BitVec.eq_of_toNat_eq
        have h3 : i3.val = i2.val := hi3_val
        have h2 : i2.bv = crc.bv.setWidth 8 ^^^ byte.bv := by
          show (UScalar.cast .U8 crc ^^^ byte).bv = _
          rw [UScalar.bv_xor]
          rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i3.val < 2 ^ 32), h3,
          BitVec.toNat_setWidth, ← h2]
        have hlt : i2.bv.toNat < 2 ^ 32 := Nat.lt_trans i2.bv.isLt (by decide)
        exact (Nat.mod_eq_of_lt hlt).symm
      have hih := ih iter1 crc1 (by rw [o_post1, hi1]; omega)
      rw [hdrop, crcFold, ← hstep]
      simpa [o_post1, hi1] using hih

/-- `(BitVec.fromLEBytes l).toLEBytes = l` for any list of bytes. -/
private theorem toLEBytes_fromLEBytes (l : List (BitVec 8)) :
    (BitVec.fromLEBytes l).toLEBytes = l := by
  induction l with
  | nil =>
    unfold BitVec.fromLEBytes BitVec.toLEBytes
    simp
  | cons b bs ih =>
    unfold BitVec.fromLEBytes
    rw [BitVec.toLEBytes]
    have hpos : 8 * (b :: bs).length > 0 := by simp
    simp only [hpos, ↓reduceIte]
    have hlen_eq : 8 * (b :: bs).length - 8 = 8 * bs.length := by simp; omega
    congr 1
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp [hj]
    · have hcast : ∀ (n m : Nat) (h : n = m) (v : BitVec n),
          v.toLEBytes = (v.cast h).toLEBytes := by
        intro n m h v; cases h; rfl
      rw [hcast _ _ hlen_eq]
      have heq : (((BitVec.setWidth (8 * (b :: bs).length) b |||
          ((BitVec.fromLEBytes bs).setWidth (8 * (b :: bs).length) <<< 8)) >>> 8).setWidth
          (8 * (b :: bs).length - 8)).cast hlen_eq = BitVec.fromLEBytes bs := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have h1 : 8 + j < 8 * (bs.length + 1) := by omega
        have h2 : j < 8 * (bs.length + 1) := by omega
        have hj3 : ¬ (8 + j < 8) := by omega
        simp [h1, h2, hj3, hj]
      rw [heq]
      exact ih

/-- `U64.to_le_bytes (U64.from_le_bytes w)` has the same bytes as `w`. -/
private theorem to_le_bytes_from_le_bytes_val (w : Array Std.U8 8#usize) :
    (core.num.U64.to_le_bytes (core.num.U64.from_le_bytes w)).to_slice.val = w.to_slice.val := by
  have hval : (core.num.U64.to_le_bytes (core.num.U64.from_le_bytes w)).val = w.val := by
    have hrt := toLEBytes_fromLEBytes (w.val.map Std.U8.bv)
    simp only [core.num.U64.to_le_bytes, core.num.U64.from_le_bytes, Array.from_val]
    have hcast : ∀ (n m : Nat) (h : n = m) (v : BitVec n),
        (v.cast h).toLEBytes = v.toLEBytes := by
      intro n m h v; cases h; rfl
    rw [hcast, hrt, List.map_map]
    have hfun : ((@UScalar.mk UScalarTy.U8) ∘ Std.U8.bv) = id := by
      funext ⟨x⟩; rfl
    rw [hfun, List.map_id]
  simp [Array.to_slice, hval]

/-- General slice theorem: `portable` and `commonware_simd::emulated::common::crc32c`
    agree on every CRC state and every pair of byte slices with the same contents. -/
theorem portable_eq_simd_crc32c (crc : Std.U32) (data1 data2 : Slice Std.U8)
    (hdata : data1.val = data2.val) :
    ∃ r : Std.U32,
      crc32c.portable crc data1 = ok r ∧
      commonware_simd.emulated.common.crc32c crc data2 = ok r := by
  have hp : crc32c.portable crc data1 ⦃ r => r.bv = crcFold crc.bv data1.val ⦄ := by
    unfold crc32c.portable
    step
    have h := portable_loop_eq data1.val.length iter crc (by rw [data1_post, iter_post]; omega)
    simpa [data1_post, iter_post] using h
  have hs : commonware_simd.emulated.common.crc32c crc data2 ⦃ r => r.bv = crcFold crc.bv data2.val ⦄ := by
    unfold commonware_simd.emulated.common.crc32c
    step
    have h := simd_byte_loop_eq data2.val.length iter crc (by rw [data2_post, iter_post]; omega)
    simpa [data2_post, iter_post] using h
  obtain ⟨r1, hr1, hbv1⟩ := returns_of_spec hp
  obtain ⟨r2, hr2, hbv2⟩ := returns_of_spec hs
  have heq : r1 = r2 := u32_eq_of_bv (hbv1.trans (by rw [hdata]; exact hbv2.symm))
  subst heq
  exact ⟨r1, hr1, hr2⟩

/-- `full_words` on a 1-element slice `[word]` agrees with `common::crc32c` on `word`. -/
private theorem full_words_singleton
    {S U32x4 U8 U16 U32 U64 U8Table : Type _}
    (inst : commonware_simd.core.Simd S U32x4 U8 U16 U32 U64 U8Table)
    (simd : S) (crc : Std.U32) (word : Array Std.U8 8#usize) (r : Std.U32)
    (hcrc : inst.crc32c_u64 simd crc (core.num.U64.from_le_bytes word) = ok r) :
    crc32c.simd.full_words inst simd crc (Array.to_slice (Array.make 1#usize [word])) = ok r := by
  have hspec : crc32c.simd.full_words inst simd crc (Array.to_slice (Array.make 1#usize [word]))
      ⦃ res => res = r ⦄ := by
    unfold crc32c.simd.full_words
    step
    rw [crc32c.simd.full_words_loop]
    step
    cases o with
    | none =>
      simp [iter_post, iter_post1, Array.to_slice] at o_post
    | some w =>
      dsimp only
      have hw : w = word := by
        have h := o_post.symm
        simp [iter_post, iter_post1, Array.to_slice] at h
        exact h.symm
      have hi1 : iter1.i = 1 := by
        rw [o_post2]; simp [iter_post, iter_post1, Slice.length, Array.to_slice]
      have hs1 : iter1.slice = (Array.make 1#usize [word]).to_slice := by
        rw [o_post1, iter_post]
      subst hw
      step as ⟨res, res_post⟩
      have hres_eq : res = core.num.U64.from_le_bytes w :=
        u64_eq_of_bv res_post
      rw [hres_eq, hcrc, ok_bind]
      rw [crc32c.simd.full_words_loop]
      step
      cases o with
      | none => simp
      | some w2 =>
        have h := o_post
        rw [hs1, hi1] at h
        simp [Array.to_slice] at h
  obtain ⟨res, hres, rfl⟩ := returns_of_spec hspec
  exact hres

/-- All four non-scalar emulated SIMD backends agree with `crc32c::portable` on every 8-byte word. -/
theorem crc32c_word_consistent_true (input : crc32c.formal.claims.inputs.Crc32cWord) :
    crc32c.formal.claims.crc32c_word_consistent input = ok true := by
  obtain ⟨r, hport, hsimd⟩ := portable_eq_simd_crc32c input.crc input.word.to_slice
    (core.num.U64.to_le_bytes (core.num.U64.from_le_bytes input.word)).to_slice
    (to_le_bytes_from_le_bytes_val input.word).symm
  have hx86v3 :
      commonware_simd.emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816.crc32c_u64
        () input.crc (core.num.U64.from_le_bytes input.word) = ok r := by
    unfold commonware_simd.emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816.crc32c_u64
    simp only [lift, ok_bind]
    exact hsimd
  have hx86v4c :
      commonware_simd.emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreSimdArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.crc32c_u64
        () input.crc (core.num.U64.from_le_bytes input.word) = ok r := by
    unfold commonware_simd.emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreSimdArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.crc32c_u64
    simp only [lift, ok_bind]
    exact hsimd
  have harmv9 :
      commonware_simd.emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.crc32c_u64
        () input.crc (core.num.U64.from_le_bytes input.word) = ok r := by
    unfold commonware_simd.emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.crc32c_u64
    simp only [lift, ok_bind]
    exact hsimd
  have hneon :
      commonware_simd.emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.crc32c_u64
        () input.crc (core.num.U64.from_le_bytes input.word) = ok r := by
    unfold commonware_simd.emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.crc32c_u64
    simp only [lift, ok_bind]
    exact hsimd
  have hfw1 := full_words_singleton
    commonware_simd.emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816
    () input.crc input.word r hx86v3
  have hfw2 := full_words_singleton
    commonware_simd.emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreSimdArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816
    () input.crc input.word r hx86v4c
  have hfw3 := full_words_singleton
    commonware_simd.emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816
    () input.crc input.word r harmv9
  have hfw4 := full_words_singleton
    commonware_simd.emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816
    () input.crc input.word r hneon
  unfold crc32c.formal.claims.crc32c_word_consistent crc32c.simd.full_words_checked
  simp [lift, hport, hfw1, hfw2, hfw3, hfw4]

end crc32c_equiv
