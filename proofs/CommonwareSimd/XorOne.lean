import LawfulCheck.Check
import CommonwareSimd.Gen.Funs

/-! # Cross-backend equivalence of `XorOne`

Proves `xor_one_consistent` of `simd/src/lawful/laws.rs`: all five emulated SIMD backends
(`EmulatedScalar`, `EmulatedX86V3`, `EmulatedX86V4C`, `EmulatedArmV9`, `EmulatedNeon`)
return `input.value ^^^ 1#u32` on `XorOne`. Checked; nothing here is trusted. -/

namespace simd_xor_one
open Aeneas Aeneas.Std Result
open commonware_simd

private theorem returns_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

private theorem ok_bind {α β : Type _} (x : α) (f : α → Result β) :
    (do let y ← ok x; f y) = f x := by
  simp

private theorem repeat_getElem! {N : Std.Usize} (x : Std.U32) (i : Std.Usize) (hi : i.val < N.val) :
    (Array.repeat N x)[i.val]! = x := by
  have hlen : i.val < (List.replicate N.val x).length := by simp [hi]
  simp only [Array.getElem!_Nat_eq, Array.repeat_val, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_replicate]

private theorem u32_eq_of_bv {a b : Std.U32} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl

private theorem from_fn_lane0 {T F : Type} {N : Std.Usize}
    (inst : core.ops.function.FnMut F Std.Usize T) (f : F) (x : T) [Inhabited T]
    (hpos : 0 < N.val)
    (hf : ∀ i : Std.Usize, i.val < N.val → inst.call_mut f i ⦃ res => res.1 = x ∧ res.2 = f ⦄) :
    core.array.from_fn N inst f ⦃ v => v[0]! = x ⦄ := by
  obtain ⟨v, hv, hv0⟩ := returns_of_spec (core.array.from_fn.spec_stateless_getElem! N inst f (fun _ y => y = x) hf)
  rw [hv]
  simpa using hv0 0 hpos

/-- Storing a vector `v` of length `1 ≤ N ≤ 16` whose lane 0 is `x` into a 16-word buffer
    and reading lane 0 returns `x`. -/
private theorem store_lane0 {N : Std.Usize} (v : Array Std.U32 N) (x : Std.U32)
    (hpos : 0 < N.val) (hle : N.val ≤ 16) (h0 : v[0]! = x) :
    (do
      let out := Array.repeat 16#usize 0#u32
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let s_out ← (do
        let (s0, index_mut_back) ←
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s
            { «end» := N }
        let s1 ← lift (Array.to_slice v)
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s0 s1
        ok (index_mut_back s2))
      let out1 := to_slice_mut_back s_out
      Array.index_usize out1 0#usize) ⦃ r => r = x ⦄ := by
  step*
  rcases x with ⟨s0, index_mut_back⟩
  step*
  subst_vars
  have hlen : v.val.length = N.val := v.property
  have hvpos : 0 < v.val.length := by omega
  have hts : v.to_slice.val = v.val := by simp [Array.to_slice]
  have hset : (index_mut_back v.to_slice).val =
      v.val ++ List.drop N.val (Array.repeat 16#usize 0#u32).val := by
    rw [x_post2, s_post, List.setSlice!]
    simp only [hts, List.take_zero, List.nil_append, List.length_replicate,
      Array.repeat_val, Nat.sub_zero, Nat.zero_add, hlen]
    have h16 : (16#usize : Std.Usize).val = 16 := rfl
    rw [h16, Nat.min_eq_left hle, ← hlen, List.take_length]
  have hlen_set : (index_mut_back v.to_slice).val.length = 16 := by
    rw [hset]
    simp [hlen]
    omega
  have hfrom : ((Array.repeat 16#usize 0#u32).from_slice (index_mut_back v.to_slice)).val =
      (index_mut_back v.to_slice).val := by
    simp [Array.from_slice, hlen_set]
  simp only [hfrom, hset, List.getElem_append_left hvpos]
  simp [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvpos]

private theorem bit_and_one (w : BitVec 32) (b : BitVec 32) (hb : b < 32#32) :
    ((w >>> b) &&& 1#32) = if w.getLsbD b.toNat then 1#32 else 0#32 := by
  have hbn : b.toNat < 32 := by rw [BitVec.lt_def] at hb; simpa using hb
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  cases j with
  | zero =>
    cases h : w.getLsbD b.toNat <;> simp
  | succ k =>
    have h1 : (1#32).getLsbD (k + 1) = false := by simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    cases h : w.getLsbD b.toNat <;> simp [h1]

/-- One bit of `u32_ternary::<0x96>(x, 1, 0)` equals the corresponding bit of `x ^^^ 1`. -/
private theorem ternary_0x96_bit (x : BitVec 32) (b : BitVec 32) (hb : b < 32#32) :
    let idx := (((x >>> b) &&& 1#32) <<< 2#32) ||| (((1#32 >>> b) &&& 1#32) <<< 1#32) ||| ((0#32 >>> b) &&& 1#32)
    (((150#32 >>> idx) &&& 1#32) <<< b) = (((x ^^^ 1#32) >>> b) &&& 1#32) <<< b := by
  dsimp only
  congr 1
  rw [bit_and_one x b hb, bit_and_one 1#32 b hb, bit_and_one 0#32 b hb, bit_and_one (x ^^^ 1#32) b hb]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  cases x.getLsbD b.toNat <;> cases (1#32).getLsbD b.toNat <;> rfl

/-- The 3-bit truth-table index in `u32_ternary` is always strictly less than 8. -/
private theorem ternary_idx_lt_32 (a b c : BitVec 32) :
    ((((a &&& 1#32) <<< 2) ||| ((b &&& 1#32) <<< 1)) ||| (c &&& 1#32)) < 32#32 := by
  have hbit : ∀ (w : BitVec 32), (w &&& 1#32).toNat < 2 := by
    intro w
    have h : w &&& 1#32 = if w.getLsbD 0 then 1#32 else 0#32 := by
      have := bit_and_one w 0#32 (by decide)
      simpa using this
    rw [h]; cases w.getLsbD 0 <;> decide
  have ha : ((a &&& 1#32) <<< 2).toNat < 2 ^ 3 := by
    have := hbit a
    rw [BitVec.toNat_shiftLeft]; simp; omega
  have hb : ((b &&& 1#32) <<< 1).toNat < 2 ^ 3 := by
    have := hbit b
    rw [BitVec.toNat_shiftLeft]; simp; omega
  have hc : (c &&& 1#32).toNat < 2 ^ 3 := by
    have := hbit c; omega
  rw [BitVec.lt_def]
  have hab : (((a &&& 1#32) <<< 2) ||| ((b &&& 1#32) <<< 1)).toNat < 2 ^ 3 := by
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow ha hb
  have habc : ((((a &&& 1#32) <<< 2) ||| ((b &&& 1#32) <<< 1)) ||| (c &&& 1#32)).toNat < 2 ^ 3 := by
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow hab hc
  have h32 : (32#32).toNat = 32 := rfl
  omega

/-- Adding bit `b` of `x ^^^ 1` into `acc` updates bit `b` and preserves all other bits. -/
private theorem or_bit_getLsbD (x acc : BitVec 32) (b : Nat) (hb : b < 32) (j : Nat) (hj : j < 32) :
    (acc ||| ((((x ^^^ 1#32) >>> BitVec.ofNat 32 b) &&& 1#32) <<< BitVec.ofNat 32 b)).getLsbD j
      = if j = b then (x ^^^ 1#32).getLsbD j || acc.getLsbD j else acc.getLsbD j := by
  have hbm : b % 4294967296 = b := Nat.mod_eq_of_lt (by omega)
  have htonat : (BitVec.ofNat 32 b).toNat = b := by simp [BitVec.toNat_ofNat, hbm]
  have hshl : ∀ (w : BitVec 32), w <<< BitVec.ofNat 32 b = w <<< b := by
    intro w; rw [BitVec.shiftLeft_eq']; simp [htonat]
  have hshr : ∀ (w : BitVec 32), w >>> BitVec.ofNat 32 b = w >>> b := by
    intro w; rw [BitVec.ushiftRight_eq']; simp [htonat]
  rw [hshl, hshr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hjb : j = b
  · subst hjb
    simp [hj, Bool.or_comm]
  · by_cases hlt : j < b
    · simp [hjb, hlt]
    · have h1 : (1#32).getLsbD (j - b) = false := by
        cases hd : j - b with
        | zero => omega
        | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
      simp [hjb, hlt, BitVec.getLsbD_and, h1]

private theorem range_i32_next_none (bit : Std.I32) (hge : ¬ bit.val < 32) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32
      { start := bit, «end» := 32#i32 }
    = ok (none, { start := bit, «end» := 32#i32 }) := by
  unfold core.iter.range.IteratorRange.next
  dsimp only [core.iter.range.StepI32, core.iter.range.IScalarStep, core.cmp.PartialOrdI32]
  have hlt : core.cmp.impls.PartialOrdI32.lt bit 32#i32 = false := by
    simp [core.cmp.impls.PartialOrdI32.lt, hge]
  simp [hlt]

private theorem range_i32_next_some (bit : Std.I32) (_h0 : 0 ≤ bit.val) (hlt : bit.val < 32) :
    ∃ b1 : Std.I32,
      core.iter.range.IteratorRange.next core.iter.range.StepI32
        { start := bit, «end» := 32#i32 }
      = ok (some bit, { start := b1, «end» := 32#i32 }) ∧ b1.val = bit.val + 1 := by
  have hspec : core.iter.range.IteratorRange.next core.iter.range.StepI32
      { start := bit, «end» := 32#i32 }
      ⦃ r => ∃ b1 : Std.I32, r = (some bit, { start := b1, «end» := 32#i32 }) ∧ b1.val = bit.val + 1 ⦄ := by
    unfold core.iter.range.IteratorRange.next
    dsimp only [core.iter.range.StepI32, core.iter.range.IScalarStep, core.cmp.PartialOrdI32,
      core.clone.CloneI32, liftFun2, liftFun1, Bind.bind]
    have hlt_b : core.cmp.impls.PartialOrdI32.lt bit 32#i32 = true := by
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

/-- `u32_ternary::<0x96>` loop over bits `start..32` computes `val ^^^ 1#u32`. -/
private theorem ternary_loop_eq (val : Std.U32) (a a1 a2 : Array Std.U32 16#usize)
    (idx : Std.Usize) (hidx : idx.val < 16)
    (ha : a[idx.val]! = val) (ha1 : a1[idx.val]! = 1#u32) (ha2 : a2[idx.val]! = 0#u32) :
    ∀ (rem : Nat) (bit : Std.I32) (acc : Std.U32),
      0 ≤ bit.val → bit.val + rem = 32 →
      (∀ j : Nat, j < 32 →
        acc.bv.getLsbD j = if j < bit.val.toNat then (val ^^^ 1#u32).bv.getLsbD j else false) →
      emulated.x86_v4c.X86V4CEmulatedX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_ternary.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut_loop
        150#i32 { start := bit, «end» := 32#i32 } a a1 a2 idx acc
      ⦃ r => r = val ^^^ 1#u32 ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro bit acc hbit hsum hinv
    rw [emulated.x86_v4c.X86V4CEmulatedX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_ternary.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut_loop]
    rw [range_i32_next_none bit (by omega), ok_bind]
    change ok acc ⦃ r => r = val ^^^ 1#u32 ⦄
    simp
    apply u32_eq_of_bv
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have := hinv j hj
    have hlt : j < bit.val.toNat := by omega
    simpa [hlt] using this
  | succ rem ih =>
    intro bit acc hbit hsum hinv
    rw [emulated.x86_v4c.X86V4CEmulatedX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_ternary.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut_loop]
    have hlt32 : bit.val < 32 := by omega
    obtain ⟨b1, hnext, hb1_val⟩ := range_i32_next_some bit hbit hlt32
    rw [hnext, ok_bind]
    change (do
      let i1 ← a.index_usize idx
      let i2 ← i1 >>> bit
      let i3 ← lift (i2 &&& 1#u32)
      let i4 ← i3 <<< 2#i32
      let i5 ← a1.index_usize idx
      let i6 ← i5 >>> bit
      let i7 ← lift (i6 &&& 1#u32)
      let i8 ← i7 <<< 1#i32
      let i9 ← lift (i4 ||| i8)
      let i10 ← a2.index_usize idx
      let i11 ← i10 >>> bit
      let i12 ← lift (i11 &&& 1#u32)
      let index ← lift (i9 ||| i12)
      let i13 ← lift (IScalar.hcast .U32 150#i32)
      let i14 ← i13 >>> index
      let i15 ← lift (i14 &&& 1#u32)
      let i16 ← i15 <<< bit
      let result1 ← lift (acc ||| i16)
      emulated.x86_v4c.X86V4CEmulatedX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_ternary.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut_loop
        150#i32 { start := b1, «end» := 32#i32 } a a1 a2 idx result1) ⦃ r => r = val ^^^ 1#u32 ⦄
    step*
    · have hidx_bv : index.bv =
          (((i2.bv &&& 1#32) <<< 2) ||| ((i6.bv &&& 1#32) <<< 1)) ||| (i11.bv &&& 1#32) := by
        simp only [index_post1, i9_post1, i4_post1, i3_post1, i8_post1, i7_post1, i12_post1]
        rfl
      have hlt_bv : index.bv < 32#32 := by
        rw [hidx_bv]
        exact ternary_idx_lt_32 i2.bv i6.bv i11.bv
      rw [BitVec.lt_def] at hlt_bv
      exact hlt_bv
    · have hinv1 : ∀ j : Nat, j < 32 →
          result1.bv.getLsbD j = if j < b1.val.toNat then (val ^^^ 1#u32).bv.getLsbD j else false := by
        intro j hj
        have hbit_nat : bit.val.toNat < 32 := by omega
        have hbv_bit : BitVec.ofNat 32 bit.val.toNat < 32#32 := by
          rw [BitVec.lt_def]
          simp
          omega
        have hi1_eq : i1 = val := by
          have hlen : idx.val < a.val.length := by simp [hidx]
          rw [i1_post, ← ha]
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hlen, Option.getD_some]
        have hi5_eq : i5 = 1#u32 := by
          have hlen : idx.val < a1.val.length := by simp [hidx]
          rw [i5_post, ← ha1]
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hlen, Option.getD_some]
        have hi10_eq : i10 = 0#u32 := by
          have hlen : idx.val < a2.val.length := by simp [hidx]
          rw [i10_post, ← ha2]
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hlen, Option.getD_some]
        have hi13_bv : i13.bv = 150#32 := by rw [i13_post]; rfl
        have hbv_eq : result1.bv =
            acc.bv ||| ((((val.bv ^^^ 1#32) >>> BitVec.ofNat 32 bit.val.toNat) &&& 1#32) <<< BitVec.ofNat 32 bit.val.toNat) := by
          have hstep_bv : i16.bv =
              (((150#32 >>> ((((val.bv >>> BitVec.ofNat 32 bit.val.toNat) &&& 1#32) <<< 2#32)
                ||| (((1#32 >>> BitVec.ofNat 32 bit.val.toNat) &&& 1#32) <<< 1#32)
                ||| ((0#32 >>> BitVec.ofNat 32 bit.val.toNat) &&& 1#32))) &&& 1#32)
                <<< BitVec.ofNat 32 bit.val.toNat) := by
            subst hi1_eq hi5_eq hi10_eq
            have htonat : (BitVec.ofNat 32 bit.val.toNat).toNat = bit.val.toNat := by
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bit.val.toNat < 4294967296)]
            have hidx_nat : index.val = index.bv.toNat := rfl
            simp only [i16_post1, i15_post1, i14_post1, hi13_bv, hidx_nat, index_post1, i12_post1,
              i11_post1, i9_post1, i8_post1, i7_post1, i6_post1, i4_post1, i3_post1, i2_post1,
              BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', htonat]
            rfl
          rw [show result1.bv = acc.bv ||| i16.bv from result1_post1, hstep_bv]
          congr 1
          exact ternary_0x96_bit val.bv _ hbv_bit
        rw [hbv_eq, or_bit_getLsbD val.bv acc.bv bit.val.toNat hbit_nat j hj]
        by_cases hjb : j = bit.val.toNat
        · subst hjb
          have hlt_next : bit.val.toNat < b1.val.toNat := by omega
          have hacc_false : acc.bv.getLsbD bit.val.toNat = false := by
            simpa using hinv bit.val.toNat hbit_nat
          simp [hlt_next, hacc_false]
        · have hlt_iff : (j < b1.val.toNat) ↔ (j < bit.val.toNat) := by omega
          simp [hjb, hlt_iff, hinv j hj]
      exact hinv1

/-- `EmulatedScalar` evaluates `XorOne` to `input.value ^^^ 1#u32`. -/
theorem scalar_run_spec (input : lawful.laws.inputs.XorOneConsistent) :
    lawful.laws.terms.XorOne.run_portable
      emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816
      input.value () ⦃ r => r = input.value ^^^ 1#u32 ⦄ := by
  have hxor :
      emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32_xor
        () (Array.repeat 2#usize input.value) (Array.repeat 2#usize 1#u32)
      ⦃ v => v[0]! = input.value ^^^ 1#u32 ⦄ := by
    unfold emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32_xor
    apply from_fn_lane0 _ _ _ (by decide)
    intro i hi
    dsimp only [emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32_xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32]
    unfold emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32_xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
    step*
    refine ⟨?_, rfl⟩
    apply u32_eq_of_bv
    simp only [i2_post1, i_post, i1_post, Array.repeat_val, List.getElem_replicate, UScalar.bv_xor]
  obtain ⟨v, hv, hv0⟩ := returns_of_spec hxor
  unfold lawful.laws.terms.XorOne.run_portable
  dsimp only [emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816]
  unfold emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32_splat
  rw [ok_bind, ok_bind, hv, ok_bind]
  unfold emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32_store
    emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.U32_LANES
  exact store_lane0 v (input.value ^^^ 1#u32) (by decide) (by decide) hv0

/-- `xor_one_run` returns `ok (input.value ^^^ 1#u32)`. -/
theorem xor_one_run_eq (input : lawful.laws.inputs.XorOneConsistent) :
    lawful.laws.terms.xor_one_run input = ok (input.value ^^^ 1#u32) := by
  obtain ⟨_, h, rfl⟩ := returns_of_spec (scalar_run_spec input)
  unfold lawful.laws.terms.xor_one_run
  exact h

/-- `xor_one_functional_contract` returns `ok true`. -/
theorem xor_one_functional_contract_true (input : lawful.laws.inputs.XorOneConsistent) :
    lawful.laws.xor_one_functional_contract input = ok true := by
  unfold lawful.laws.xor_one_functional_contract
    lawful.laws.terms.contract_xor_one
    lawful.laws.terms.xor_one_domain lawful.laws.terms.xor_one_allows
  simp [xor_one_run_eq input, lift]

/-- All five backends evaluate `XorOne` to `val ^^^ 1#u32`. -/
theorem xor_one_consistent_true (input : lawful.laws.inputs.XorOneConsistent) :
    lawful.laws.xor_one_consistent input = ok true := by
  have hscalar := scalar_run_spec input
  have hx86v3 :
      lawful.laws.terms.XorOne.run_portable
        emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816
        input.value () ⦃ r => r = input.value ^^^ 1#u32 ⦄ := by
    have hxor :
        emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816.u32_xor
          () (Array.repeat 8#usize input.value) (Array.repeat 8#usize 1#u32)
        ⦃ v => v[0]! = input.value ^^^ 1#u32 ⦄ := by
      unfold emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816.u32_xor
      apply from_fn_lane0 _ _ _ (by decide)
      intro i hi
      dsimp only [emulated.x86_v3.SimdEmulatedX86V3ArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816.u32_xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32]
      unfold emulated.x86_v3.SimdEmulatedX86V3ArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816.u32_xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      step*
      refine ⟨?_, rfl⟩
      apply u32_eq_of_bv
      simp only [i2_post1, i_post, i1_post, Array.repeat_val, List.getElem_replicate, UScalar.bv_xor]
    obtain ⟨v, hv, hv0⟩ := returns_of_spec hxor
    unfold lawful.laws.terms.XorOne.run_portable
    dsimp only [emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816]
    unfold emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816.u32_splat
    rw [ok_bind, ok_bind, hv, ok_bind]
    unfold emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816.u32_store
      emulated.x86_v3.EmulatedX86V3.Insts.Commonware_simdCoreSimdArrayU324ArrayU832ArrayU1616ArrayU328ArrayU644ArrayU816.U32_LANES
    exact store_lane0 v (input.value ^^^ 1#u32) (by decide) (by decide) hv0
  have hx86v4c :
      lawful.laws.terms.XorOne.run_x86_v4c
        emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816
        input.value () ⦃ r => r = input.value ^^^ 1#u32 ⦄ := by
    have htern :
        emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_ternary
          150#i32 () (Array.repeat 16#usize input.value) (Array.repeat 16#usize 1#u32) (Array.repeat 16#usize 0#u32)
        ⦃ v => v[0]! = input.value ^^^ 1#u32 ⦄ := by
      unfold emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_ternary
      have hcontains :
          core.ops.range.Range.contains core.cmp.PartialOrdI32 core.cmp.PartialOrdI32
            core.cmp.PartialOrdI32 { start := 0#i32, «end» := 256#i32 } 150#i32 = ok true := by
        unfold core.ops.range.Range.contains
        try unfold core.ops.range.RangeBounds.contains.default
        simp [core.ops.range.RangeBoundsRange,
          core.ops.range.RangeBoundsRange.start_bound,
          core.ops.range.RangeBoundsRange.end_bound,
          core.cmp.PartialOrdI32,
          core.cmp.impls.PartialOrdI32.le, core.cmp.impls.PartialOrdI32.gt,
          core.cmp.impls.PartialOrdI32.lt, core.cmp.impls.PartialOrdI32.ge]
      rw [hcontains, ok_bind]
      simp only [massert, ↓reduceIte]
      rw [ok_bind]
      apply from_fn_lane0 _ _ _ (by decide)
      intro i hi
      dsimp only [emulated.x86_v4c.X86V4CEmulatedX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_ternary.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32]
      unfold emulated.x86_v4c.X86V4CEmulatedX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_ternary.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      obtain ⟨_, hloop, rfl⟩ := returns_of_spec (ternary_loop_eq input.value
        (Array.repeat 16#usize input.value) (Array.repeat 16#usize 1#u32) (Array.repeat 16#usize 0#u32)
        i hi (repeat_getElem! input.value i hi) (repeat_getElem! 1#u32 i hi) (repeat_getElem! 0#u32 i hi)
        32 0#i32 0#u32 (by decide) (by decide) (by intro j _; simp))
      change (do
        let result ←
          emulated.x86_v4c.X86V4CEmulatedX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_ternary.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut_loop
            150#i32 { start := 0#i32, «end» := 32#i32 }
            (Array.repeat 16#usize input.value) (Array.repeat 16#usize 1#u32) (Array.repeat 16#usize 0#u32)
            i 0#u32
        ok (result, Array.repeat 16#usize input.value, Array.repeat 16#usize 1#u32, Array.repeat 16#usize 0#u32))
        ⦃ res => res.1 = input.value ^^^ 1#u32 ∧
          res.2 = (Array.repeat 16#usize input.value, Array.repeat 16#usize 1#u32, Array.repeat 16#usize 0#u32) ⦄
      rw [hloop, ok_bind]
      simp
    obtain ⟨v, hv, hv0⟩ := returns_of_spec htern
    unfold lawful.laws.terms.XorOne.run_x86_v4c
    dsimp only [emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreX86V4CArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816,
      emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreClMulArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816,
      emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreSimdArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816]
    unfold emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreSimdArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_splat
    rw [ok_bind, ok_bind, ok_bind, hv, ok_bind]
    unfold emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreSimdArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.u32_store
      emulated.x86_v4c.EmulatedX86V4C.Insts.Commonware_simdCoreSimdArrayU324ArrayU864ArrayU1632ArrayU3216ArrayU648ArrayU816.U32_LANES
    exact store_lane0 v (input.value ^^^ 1#u32) (by decide) (by decide) hv0
  have harmv9 :
      lawful.laws.terms.XorOne.run_arm_v9
        emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreArmV9ArrayU322ArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816
        input.value () ⦃ r => r = input.value ^^^ 1#u32 ⦄ := by
    have hxar :
        emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreArmV9ArrayU322ArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_xor_rotate_right
          0#u32 () (Array.repeat 4#usize input.value) (Array.repeat 4#usize 1#u32)
        ⦃ v => v[0]! = input.value ^^^ 1#u32 ⦄ := by
      unfold emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreArmV9ArrayU322ArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_xor_rotate_right
      simp only [massert, show (0#u32 < 32#u32) by decide, ↓reduceIte]
      rw [ok_bind]
      apply from_fn_lane0 _ _ _ (by decide)
      intro i hi
      dsimp only [emulated.arm_v9.ArmV9EmulatedArmV9ArrayU322ArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_xor_rotate_right.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32]
      unfold emulated.arm_v9.ArmV9EmulatedArmV9ArrayU322ArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_xor_rotate_right.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      step*
      refine ⟨?_, rfl⟩
      apply u32_eq_of_bv
      have hrot : i3.bv = i2.bv := by
        rw [i3_post]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have h0 : (0#u32 : Std.U32).val = 0 := rfl
        change (i2.bv.rotateRight (0#u32 : Std.U32).val).getLsbD j = i2.bv.getLsbD j
        rw [h0, BitVec.getLsbD_rotateRight]
        simp [hj]
      rw [hrot]
      simp only [i2_post1, i_post, i1_post, Array.repeat_val, List.getElem_replicate, UScalar.bv_xor]
    obtain ⟨v, hv, hv0⟩ := returns_of_spec hxar
    unfold lawful.laws.terms.XorOne.run_arm_v9
    dsimp only [emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreArmV9ArrayU322ArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816,
      emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreNeonArrayU322ArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816,
      emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreClMulArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816,
      emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816]
    unfold emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_splat
    rw [ok_bind, ok_bind, hv, ok_bind]
    unfold emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_store
      emulated.arm_v9.EmulatedArmV9.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.U32_LANES
    exact store_lane0 v (input.value ^^^ 1#u32) (by decide) (by decide) hv0
  have hneon :
      lawful.laws.terms.XorOne.run_neon
        emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreNeonArrayU322ArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816
        input.value () ⦃ r => r = input.value ^^^ 1#u32 ⦄ := by
    have hxor :
        emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_xor
          () (Array.repeat 4#usize input.value) (Array.repeat 4#usize 1#u32)
        ⦃ v => v[0]! = input.value ^^^ 1#u32 ⦄ := by
      unfold emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_xor
      apply from_fn_lane0 _ _ _ (by decide)
      intro i hi
      dsimp only [emulated.neon.SimdEmulatedNeonArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32]
      unfold emulated.neon.SimdEmulatedNeonArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      step*
      refine ⟨?_, rfl⟩
      apply u32_eq_of_bv
      simp only [i2_post1, i_post, i1_post, Array.repeat_val, List.getElem_replicate, UScalar.bv_xor]
    obtain ⟨v, hv, hv0⟩ := returns_of_spec hxor
    unfold lawful.laws.terms.XorOne.run_neon lawful.laws.terms.XorOne.run_portable
    dsimp only [emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreNeonArrayU322ArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816,
      emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreClMulArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816,
      emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816]
    unfold emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_splat
    rw [ok_bind, ok_bind, hv, ok_bind]
    unfold emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.u32_store
      emulated.neon.EmulatedNeon.Insts.Commonware_simdCoreSimdArrayU324ArrayU816ArrayU168ArrayU324ArrayU642ArrayU816.U32_LANES
    exact store_lane0 v (input.value ^^^ 1#u32) (by decide) (by decide) hv0
  obtain ⟨_, h1, rfl⟩ := returns_of_spec hscalar
  obtain ⟨_, h2, rfl⟩ := returns_of_spec hx86v3
  obtain ⟨_, h3, rfl⟩ := returns_of_spec hx86v4c
  obtain ⟨_, h4, rfl⟩ := returns_of_spec harmv9
  obtain ⟨_, h5, rfl⟩ := returns_of_spec hneon
  unfold lawful.laws.xor_one_consistent
  simp [h1, h2, h3, h4, h5]

end simd_xor_one
