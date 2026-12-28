import CommonwareCryptographyBlake3.CompressExternals
import LawfulCheck.Result

/-! # One round of BLAKE3

The pure round `R` on sixteen words of state and sixteen of message, and the proofs that the round of
the model, the scalar round of production and the round on four row registers compute it. Also what
each operation of the scalar backend on registers of four words returns.
Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false

namespace Blake3.CompressRounds
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3 commonware_cryptography_blake3.lawful.environment

abbrev mk4 {α : Type} (a b c d : α) : Array α 4#usize := Array.make 4#usize [a, b, c, d]
abbrev mk8 (a0 a1 a2 a3 a4 a5 a6 a7 : U32) : Array U32 8#usize :=
  Array.make 8#usize [a0, a1, a2, a3, a4, a5, a6, a7]
abbrev mk16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : U32) :
    Array U32 16#usize :=
  Array.make 16#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]

theorem eta4 {α : Type} (v : Array α 4#usize) : ∃ a b c d, v = mk4 a b c d := by
  have h : v.val.length = _ := v.property
  match e : v.val, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, Aeneas.Std.Array.ext _ _ e⟩

theorem eta8 (v : Array U32 8#usize) : ∃ a0 a1 a2 a3 a4 a5 a6 a7, v = mk8 a0 a1 a2 a3 a4 a5 a6 a7 := by
  have h : v.val.length = _ := v.property
  match e : v.val, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, Aeneas.Std.Array.ext _ _ e⟩

theorem eta16 (v : Array U32 16#usize) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
    v = mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 := by
  have h : v.val.length = _ := v.property
  match e : v.val, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, Aeneas.Std.Array.ext _ _ e⟩

theorem ix4 {α : Type} (a0 a1 a2 a3 : α) :
    Array.index_usize (mk4 a0 a1 a2 a3) 0#usize = ok a0 ∧
    Array.index_usize (mk4 a0 a1 a2 a3) 1#usize = ok a1 ∧
    Array.index_usize (mk4 a0 a1 a2 a3) 2#usize = ok a2 ∧
    Array.index_usize (mk4 a0 a1 a2 a3) 3#usize = ok a3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem up4 {α : Type} (a0 a1 a2 a3 x : α) :
    Array.update (mk4 a0 a1 a2 a3) 0#usize x = ok (mk4 x a1 a2 a3) ∧
    Array.update (mk4 a0 a1 a2 a3) 1#usize x = ok (mk4 a0 x a2 a3) ∧
    Array.update (mk4 a0 a1 a2 a3) 2#usize x = ok (mk4 a0 a1 x a3) ∧
    Array.update (mk4 a0 a1 a2 a3) 3#usize x = ok (mk4 a0 a1 a2 x) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem ix8 (a0 a1 a2 a3 a4 a5 a6 a7 : U32) :
    Array.index_usize (mk8 a0 a1 a2 a3 a4 a5 a6 a7) 0#usize = ok a0 ∧
    Array.index_usize (mk8 a0 a1 a2 a3 a4 a5 a6 a7) 1#usize = ok a1 ∧
    Array.index_usize (mk8 a0 a1 a2 a3 a4 a5 a6 a7) 2#usize = ok a2 ∧
    Array.index_usize (mk8 a0 a1 a2 a3 a4 a5 a6 a7) 3#usize = ok a3 ∧
    Array.index_usize (mk8 a0 a1 a2 a3 a4 a5 a6 a7) 4#usize = ok a4 ∧
    Array.index_usize (mk8 a0 a1 a2 a3 a4 a5 a6 a7) 5#usize = ok a5 ∧
    Array.index_usize (mk8 a0 a1 a2 a3 a4 a5 a6 a7) 6#usize = ok a6 ∧
    Array.index_usize (mk8 a0 a1 a2 a3 a4 a5 a6 a7) 7#usize = ok a7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem ix16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : U32) :
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 0#usize = ok a0 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 1#usize = ok a1 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 2#usize = ok a2 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 3#usize = ok a3 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 4#usize = ok a4 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 5#usize = ok a5 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 6#usize = ok a6 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 7#usize = ok a7 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 8#usize = ok a8 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 9#usize = ok a9 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 10#usize = ok a10 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 11#usize = ok a11 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 12#usize = ok a12 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 13#usize = ok a13 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 14#usize = ok a14 ∧
    Array.index_usize (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 15#usize = ok a15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem up16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x : U32) :
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 0#usize x =
      ok (mk16 x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 1#usize x =
      ok (mk16 a0 x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 2#usize x =
      ok (mk16 a0 a1 x a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 3#usize x =
      ok (mk16 a0 a1 a2 x a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 4#usize x =
      ok (mk16 a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 5#usize x =
      ok (mk16 a0 a1 a2 a3 a4 x a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 6#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 x a7 a8 a9 a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 7#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 a6 x a8 a9 a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 8#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 a6 a7 x a9 a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 9#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 x a10 a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 10#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x a11 a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 11#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x a12 a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 12#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 x a13 a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 13#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 x a14 a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 14#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 x a15) ∧
    Array.update (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 15#usize x =
      ok (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-! ## Computing steps of the monad -/

theorem eq_ok_of_spec {α : Type} {m : Result α} {v : α} (h : m ⦃ z => z = v ⦄) : m = ok v :=
  LawfulCheck.ok_of_spec h

theorem add_ok (x y z : Usize) (h : x.val + y.val = z.val) : x + y = ok z :=
  eq_ok_of_spec (WP.spec_mono (UScalar.add_spec (by scalar_tac)) (by intros; scalar_tac))

theorem mul_ok (x y z : Usize) (h : x.val * y.val = z.val) : x * y = ok z :=
  eq_ok_of_spec (WP.spec_mono (UScalar.mul_spec (by scalar_tac)) (by intros; scalar_tac))

theorem sub_ok (x y z : Usize) (h : x.val = z.val + y.val) : x - y = ok z :=
  eq_ok_of_spec (WP.spec_mono (Usize.sub_spec (by scalar_tac)) (by intros; scalar_tac))

theorem hcast_ok (t : I32) (k : Usize) (h : t.val = k.val) : IScalar.hcast .Usize t = k := by
  have e := IScalar.hcast_inBounds_spec .Usize t (by scalar_tac)
  simp only [lift, WP.spec_ok] at e
  scalar_tac

/-! ## The scalar backend on explicit registers

These name the functions of the instance `SI`, to which `simp` reduces its projections. -/

theorem fromFn4 {F : Type} (inst : core.ops.function.FnMut F Usize U32) (f : F) (a b c d : U32)
    (h0 : inst.call_mut f 0#usize = ok (a, f)) (h1 : inst.call_mut f 1#usize = ok (b, f))
    (h2 : inst.call_mut f 2#usize = ok (c, f)) (h3 : inst.call_mut f 3#usize = ok (d, f)) :
    core.array.from_fn 4#usize inst f = ok (mk4 a b c d) := by
  have e : (Vector.ofFnM (m := StateT F Result) (n := 4) fun i g =>
      inst.call_mut g (UScalar.ofNatCore i.val (by scalar_tac))).run f = ok (#v[a, b, c, d], f) := by
    simp only [Vector.ofFnM_succ, Vector.ofFnM_zero, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, Fin.val_castSucc, Fin.val_last, pure_tc_eq, bind_tc_ok]
    erw [h0]; simp only [bind_tc_ok]
    erw [h1]; simp only [bind_tc_ok]
    erw [h2]; simp only [bind_tc_ok]
    erw [h3]; simp only [bind_tc_ok]
    rfl
  unfold core.array.from_fn
  erw [e]
  simp only [bind_tc_ok]
  rfl

theorem xor_call (a b : Array U32 4#usize) (i : Usize) :
    commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_xor.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut (a, b) i =
      (do let x ← Array.index_usize a i; let y ← Array.index_usize b i; ok (x ^^^ y, (a, b))) := by
  show (do let x ← Array.index_usize a i; let y ← Array.index_usize b i
           let z ← lift (x ^^^ y); ok (z, (a, b))) = _
  simp only [lift, bind_tc_eq, bind_ok]
  rfl

theorem xor4 (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_xor () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) =
      ok (mk4 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3)) := by
  apply fromFn4 <;> simp only [xor_call, ix4, bind_tc_eq, bind_ok]

theorem add_call (a b : Array U32 4#usize) (i : Usize) :
    commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_add.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut (a, b) i =
      (do let x ← Array.index_usize a i; let y ← Array.index_usize b i; ok (core.num.U32.wrapping_add x y, (a, b))) := by
  show (do let x ← Array.index_usize a i; let y ← Array.index_usize b i
           let z ← lift (core.num.U32.wrapping_add x y); ok (z, (a, b))) = _
  simp only [lift, bind_tc_eq, bind_ok]
  rfl

theorem add4 (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_add () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) =
      ok (mk4 (core.num.U32.wrapping_add a0 b0) (core.num.U32.wrapping_add a1 b1)
        (core.num.U32.wrapping_add a2 b2) (core.num.U32.wrapping_add a3 b3)) := by
  apply fromFn4 <;> simp only [add_call, ix4, bind_tc_eq, bind_ok]

theorem rot4 (n : U32) (hn : n.val < 32) (a0 a1 a2 a3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_rotate_right n () (mk4 a0 a1 a2 a3) =
      ok (mk4 (core.num.U32.rotate_right a0 n) (core.num.U32.rotate_right a1 n)
        (core.num.U32.rotate_right a2 n) (core.num.U32.rotate_right a3 n)) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_rotate_right n () _ = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_rotate_right
  have hn' : n < 32#u32 := by scalar_tac
  simp only [massert, hn', ite_true, bind_tc_eq, bind_ok]
  refine (externals.map _ _ () (fun x => core.num.U32.rotate_right x n) (fun x => ?_)).trans rfl
  show (do let i ← lift (core.num.U32.rotate_right x n); ok (i, ())) = _
  simp only [lift, bind_tc_eq, bind_ok]

/-- The rotation of a register rotates each lane, for any register. -/
theorem rotate_right_map (n : U32) (v : Array U32 4#usize) (hn : n.val < 32) :
    ∃ w : Array U32 4#usize, SI.u32x4_rotate_right n () v = ok w ∧
      w.val = v.val.map (fun x => core.num.U32.rotate_right x n) := by
  obtain ⟨a, b, c, d, rfl⟩ := eta4 v
  exact ⟨_, rot4 n hn a b c d, rfl⟩

theorem shuf_call {m : I32} (v : Array U32 4#usize) (i j k : Usize) (hj : 2 * i.val = j.val)
    (hi : i.val < 4) (hk : (m.bv.sshiftRight j.val &&& 3#32).toInt = k.val) :
    commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      (MASK := m) v i = (do let x ← Array.index_usize v k; ok (x, v)) := by
  show (do
    let i1 ← 2#usize * i
    let i2 ← m >>> i1
    let i3 ← lift (i2 &&& 3#i32)
    let i4 ← lift (IScalar.hcast .Usize i3)
    let x ← Array.index_usize v i4
    ok (x, v)) = _
  have e : m >>> j = ok (⟨m.bv.sshiftRight j.val⟩ : I32) := by
    show IScalar.shiftRight _ _ = _
    have : j.val < IScalarTy.I32.numBits := by simp; omega
    simp only [IScalar.shiftRight, this, ite_true]
  simp only [mul_ok 2#usize i j hj, bind_tc_eq, bind_ok, e, lift]
  rw [show IScalar.hcast .Usize ((⟨m.bv.sshiftRight j.val⟩ : I32) &&& 3#i32) = k from
    hcast_ok _ k hk]

theorem shuffle4 (m : I32) (hm : 0 ≤ m.val ∧ m.val < 256) (v : Array U32 4#usize)
    (k0 k1 k2 k3 : Usize) (h0 : (m.bv.sshiftRight 0 &&& 3#32).toInt = k0.val)
    (h1 : (m.bv.sshiftRight 2 &&& 3#32).toInt = k1.val)
    (h2 : (m.bv.sshiftRight 4 &&& 3#32).toInt = k2.val)
    (h3 : (m.bv.sshiftRight 6 &&& 3#32).toInt = k3.val)
    (a b c d : U32) (ea : Array.index_usize v k0 = ok a) (eb : Array.index_usize v k1 = ok b)
    (ec : Array.index_usize v k2 = ok c) (ed : Array.index_usize v k3 = ok d) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle m () v = ok (mk4 a b c d) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle m () v = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle
  rw [externals.contains]
  have hm' : (0#i32).val ≤ m.val ∧ m.val < (256#i32).val := by simpa using hm
  simp only [hm', and_self, decide_true, bind_tc_eq, bind_ok, massert, ite_true]
  apply fromFn4
  · exact (shuf_call v 0#usize 0#usize k0 rfl (by decide) h0).trans (by simp only [ea, bind_tc_eq, bind_ok])
  · exact (shuf_call v 1#usize 2#usize k1 rfl (by decide) h1).trans (by simp only [eb, bind_tc_eq, bind_ok])
  · exact (shuf_call v 2#usize 4#usize k2 rfl (by decide) h2).trans (by simp only [ec, bind_tc_eq, bind_ok])
  · exact (shuf_call v 3#usize 6#usize k3 rfl (by decide) h3).trans (by simp only [ed, bind_tc_eq, bind_ok])

theorem shuffle_147 (a0 a1 a2 a3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle 147#i32 () (mk4 a0 a1 a2 a3) = ok (mk4 a3 a0 a1 a2) :=
  shuffle4 _ (by decide) _ 3#usize 0#usize 1#usize 2#usize rfl rfl rfl rfl _ _ _ _ rfl rfl rfl rfl

theorem shuffle_78 (a0 a1 a2 a3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle 78#i32 () (mk4 a0 a1 a2 a3) = ok (mk4 a2 a3 a0 a1) :=
  shuffle4 _ (by decide) _ 2#usize 3#usize 0#usize 1#usize rfl rfl rfl rfl _ _ _ _ rfl rfl rfl rfl

theorem shuffle_57 (a0 a1 a2 a3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle 57#i32 () (mk4 a0 a1 a2 a3) = ok (mk4 a1 a2 a3 a0) :=
  shuffle4 _ (by decide) _ 1#usize 2#usize 3#usize 0#usize rfl rfl rfl rfl _ _ _ _ rfl rfl rfl rfl

theorem shuffle_56 (a0 a1 a2 a3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle 56#i32 () (mk4 a0 a1 a2 a3) = ok (mk4 a0 a2 a3 a0) :=
  shuffle4 _ (by decide) _ 0#usize 2#usize 3#usize 0#usize rfl rfl rfl rfl _ _ _ _ rfl rfl rfl rfl

theorem shuffle_15 (a0 a1 a2 a3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle 15#i32 () (mk4 a0 a1 a2 a3) = ok (mk4 a3 a3 a0 a0) :=
  shuffle4 _ (by decide) _ 3#usize 3#usize 0#usize 0#usize rfl rfl rfl rfl _ _ _ _ rfl rfl rfl rfl

theorem shuffle_240 (a0 a1 a2 a3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle 240#i32 () (mk4 a0 a1 a2 a3) = ok (mk4 a0 a0 a3 a3) :=
  shuffle4 _ (by decide) _ 0#usize 0#usize 3#usize 3#usize rfl rfl rfl rfl _ _ _ _ rfl rfl rfl rfl

theorem shuffle_120 (a0 a1 a2 a3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle 120#i32 () (mk4 a0 a1 a2 a3) = ok (mk4 a0 a2 a3 a1) :=
  shuffle4 _ (by decide) _ 0#usize 2#usize 3#usize 1#usize rfl rfl rfl rfl _ _ _ _ rfl rfl rfl rfl

theorem shuffle_30 (a0 a1 a2 a3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_shuffle 30#i32 () (mk4 a0 a1 a2 a3) = ok (mk4 a2 a3 a1 a0) :=
  shuffle4 _ (by decide) _ 2#usize 3#usize 1#usize 0#usize rfl rfl rfl rfl _ _ _ _ rfl rfl rfl rfl

theorem blend4 (m : I32) (hm : 0 ≤ m.val ∧ m.val < 16) (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_blend m () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) =
      ok (mk4 (if m &&& 1#i32 != 0#i32 then b0 else a0) (if m &&& 2#i32 != 0#i32 then b1 else a1)
        (if m &&& 4#i32 != 0#i32 then b2 else a2) (if m &&& 8#i32 != 0#i32 then b3 else a3)) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_blend m () _ _ = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_blend
  rw [externals.contains]
  have hm' : (0#i32).val ≤ m.val ∧ m.val < (16#i32).val := by simpa using hm
  simp only [hm', and_self, decide_true, bind_tc_eq, bind_ok, massert, ite_true]
  have key : ∀ (i : Usize) (s : I32) (x y : U32), 1#i32 <<< i = ok s →
      Array.index_usize (mk4 b0 b1 b2 b3) i = ok x → Array.index_usize (mk4 a0 a1 a2 a3) i = ok y →
      commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_blend.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
        (MASK := m) (mk4 b0 b1 b2 b3, mk4 a0 a1 a2 a3) i =
        ok (if m &&& s != 0#i32 then x else y, (mk4 b0 b1 b2 b3, mk4 a0 a1 a2 a3)) := by
    intro i s x y hs hx hy
    show (do
      let j ← 1#i32 <<< i
      let k ← lift (m &&& j)
      if k != 0#i32 then
        let z ← Array.index_usize (mk4 b0 b1 b2 b3) i
        ok (z, (mk4 b0 b1 b2 b3, mk4 a0 a1 a2 a3))
      else
        let z ← Array.index_usize (mk4 a0 a1 a2 a3) i
        ok (z, (mk4 b0 b1 b2 b3, mk4 a0 a1 a2 a3))) = _
    simp only [hs, hx, hy, bind_tc_eq, bind_ok, lift]
    split <;> rfl
  apply fromFn4 <;> apply key <;> rfl

theorem blend_8 (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_blend 8#i32 () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) = ok (mk4 a0 a1 a2 b3) :=
  (blend4 _ (by decide) _ _ _ _ _ _ _ _).trans rfl

theorem blend_10 (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_blend 10#i32 () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) = ok (mk4 a0 b1 a2 b3) :=
  (blend4 _ (by decide) _ _ _ _ _ _ _ _).trans rfl

theorem align_3 (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_align 3#i32 () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) = ok (mk4 a3 b0 b1 b2) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_align 3#i32 () _ _ = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_align core.ops.range.RangeInclusive.new
  simp only [bind_tc_eq, bind_ok]
  rw [externals.containsIncl]
  have hm' : (0#i32).val ≤ (3#i32).val ∧ (3#i32).val ≤ (4#i32).val := by decide
  simp only [hm', and_self, decide_true, bind_tc_eq, bind_ok, massert, ite_true]
  have key : ∀ i j : Usize, 3 + i.val = j.val →
      commonware_simd.emulated.scalar.SimdEmulatedScalarArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_align.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
        (N := 3#i32) (mk4 a0 a1 a2 a3, mk4 b0 b1 b2 b3) i =
      if j < 4#usize then
        (do let z ← Array.index_usize (mk4 a0 a1 a2 a3) j
            ok (z, (mk4 a0 a1 a2 a3, mk4 b0 b1 b2 b3)))
      else
        (do let k ← j - 4#usize
            let z ← Array.index_usize (mk4 b0 b1 b2 b3) k
            ok (z, (mk4 a0 a1 a2 a3, mk4 b0 b1 b2 b3))) := by
    intro i j hj
    show (do
      let n ← lift (IScalar.hcast .Usize 3#i32)
      let j ← n + i
      if j < 4#usize then
        let z ← Array.index_usize (mk4 a0 a1 a2 a3) j
        ok (z, (mk4 a0 a1 a2 a3, mk4 b0 b1 b2 b3))
      else
        let k ← j - 4#usize
        let z ← Array.index_usize (mk4 b0 b1 b2 b3) k
        ok (z, (mk4 a0 a1 a2 a3, mk4 b0 b1 b2 b3))) = _
    simp only [hcast_ok 3#i32 3#usize rfl, lift, bind_tc_eq, bind_ok, add_ok 3#usize i j hj]
    rfl
  apply fromFn4
  · refine (key 0#usize 3#usize rfl).trans ?_
    rw [ite_eq_left (by decide)]
    simp only [ix4, bind_tc_eq, bind_ok]
  · refine (key 1#usize 4#usize rfl).trans ?_
    rw [ite_eq_right (by decide), sub_ok 4#usize 4#usize 0#usize rfl]
    simp only [ix4, bind_tc_eq, bind_ok]
  · refine (key 2#usize 5#usize rfl).trans ?_
    rw [ite_eq_right (by decide), sub_ok 5#usize 4#usize 1#usize rfl]
    simp only [ix4, bind_tc_eq, bind_ok]
  · refine (key 3#usize 6#usize rfl).trans ?_
    rw [ite_eq_right (by decide), sub_ok 6#usize 4#usize 2#usize rfl]
    simp only [ix4, bind_tc_eq, bind_ok]

theorem unzip_lo (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_unzip_lo () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) = ok (mk4 a0 a2 b0 b2) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_unzip_lo () _ _ = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_unzip_lo
  simp only [ix4, bind_tc_eq, bind_ok]

theorem unzip_hi (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_unzip_hi () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) = ok (mk4 a1 a3 b1 b3) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_unzip_hi () _ _ = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_unzip_hi
  simp only [ix4, bind_tc_eq, bind_ok]

theorem zip64_lo (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_lo () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) = ok (mk4 a0 a1 b0 b1) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_lo () _ _ = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_lo
  simp only [ix4, bind_tc_eq, bind_ok]

theorem zip_hi (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_hi () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) = ok (mk4 a2 b2 a3 b3) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_hi () _ _ = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_hi
  simp only [ix4, bind_tc_eq, bind_ok]

theorem zip_lo (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_lo () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) = ok (mk4 a0 b0 a1 b1) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_lo () _ _ = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip_lo
  simp only [ix4, bind_tc_eq, bind_ok]

theorem zip64_hi (a0 a1 a2 a3 b0 b1 b2 b3 : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_hi () (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) = ok (mk4 a2 a3 b2 b3) := by
  show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_hi () _ _ = _
  unfold commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_zip64_hi
  simp only [ix4, bind_tc_eq, bind_ok]

/-! ## The pure round -/

/-- The quarter round: what it makes of its four words. -/
def G (a b c d x y : U32) : U32 × U32 × U32 × U32 :=
  let a := core.num.U32.wrapping_add (core.num.U32.wrapping_add a b) x
  let d := core.num.U32.rotate_right (d ^^^ a) 16#u32
  let c := core.num.U32.wrapping_add c d
  let b := core.num.U32.rotate_right (b ^^^ c) 12#u32
  let a := core.num.U32.wrapping_add (core.num.U32.wrapping_add a b) y
  let d := core.num.U32.rotate_right (d ^^^ a) 8#u32
  let c := core.num.U32.wrapping_add c d
  let b := core.num.U32.rotate_right (b ^^^ c) 7#u32
  (a, b, c, d)

theorem add_comm3 (a b x : U32) : core.num.U32.wrapping_add (core.num.U32.wrapping_add a b) x =
    core.num.U32.wrapping_add (core.num.U32.wrapping_add a x) b := by
  apply UScalar.eq_of_val_eq
  simp only [core.num.U32.wrapping_add_val_eq]
  simp only [Nat.mod_add_mod]
  congr 1
  omega

/-- The quarter round, adding the message first, as the rounds on registers do. -/
theorem G_eq (a b c d x y : U32) : G a b c d x y =
    let a := core.num.U32.wrapping_add (core.num.U32.wrapping_add a x) b
    let d := core.num.U32.rotate_right (d ^^^ a) 16#u32
    let c := core.num.U32.wrapping_add c d
    let b := core.num.U32.rotate_right (b ^^^ c) 12#u32
    let a := core.num.U32.wrapping_add (core.num.U32.wrapping_add a y) b
    let d := core.num.U32.rotate_right (d ^^^ a) 8#u32
    let c := core.num.U32.wrapping_add c d
    let b := core.num.U32.rotate_right (b ^^^ c) 7#u32
    (a, b, c, d) := by
  simp only [G]
  rw [add_comm3 a b x, add_comm3 _ _ y]

def Ga (a b c d x y : U32) : U32 := (G a b c d x y).1
def Gb (a b c d x y : U32) : U32 := (G a b c d x y).2.1
def Gc (a b c d x y : U32) : U32 := (G a b c d x y).2.2.1
def Gd (a b c d x y : U32) : U32 := (G a b c d x y).2.2.2

/-- The columns, then the diagonals. -/
def R (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) : Array U32 16#usize :=
  let c0 := Ga v0 v4 v8 v12 m0 m1
  let c4 := Gb v0 v4 v8 v12 m0 m1
  let c8 := Gc v0 v4 v8 v12 m0 m1
  let c12 := Gd v0 v4 v8 v12 m0 m1
  let c1 := Ga v1 v5 v9 v13 m2 m3
  let c5 := Gb v1 v5 v9 v13 m2 m3
  let c9 := Gc v1 v5 v9 v13 m2 m3
  let c13 := Gd v1 v5 v9 v13 m2 m3
  let c2 := Ga v2 v6 v10 v14 m4 m5
  let c6 := Gb v2 v6 v10 v14 m4 m5
  let c10 := Gc v2 v6 v10 v14 m4 m5
  let c14 := Gd v2 v6 v10 v14 m4 m5
  let c3 := Ga v3 v7 v11 v15 m6 m7
  let c7 := Gb v3 v7 v11 v15 m6 m7
  let c11 := Gc v3 v7 v11 v15 m6 m7
  let c15 := Gd v3 v7 v11 v15 m6 m7
  mk16 (Ga c0 c5 c10 c15 m8 m9) (Ga c1 c6 c11 c12 m10 m11) (Ga c2 c7 c8 c13 m12 m13) (Ga c3 c4 c9 c14 m14 m15) (Gb c3 c4 c9 c14 m14 m15) (Gb c0 c5 c10 c15 m8 m9) (Gb c1 c6 c11 c12 m10 m11) (Gb c2 c7 c8 c13 m12 m13) (Gc c2 c7 c8 c13 m12 m13) (Gc c3 c4 c9 c14 m14 m15) (Gc c0 c5 c10 c15 m8 m9) (Gc c1 c6 c11 c12 m10 m11) (Gd c1 c6 c11 c12 m10 m11) (Gd c2 c7 c8 c13 m12 m13) (Gd c3 c4 c9 c14 m14 m15) (Gd c0 c5 c10 c15 m8 m9)

/-- The word `i` of a state. -/
abbrev el (v : Array U32 16#usize) (i : Nat) : U32 := v.val[i]!

/-- The round on a state. It is kept folded. -/
@[irreducible] def RA (v : Array U32 16#usize)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) : Array U32 16#usize :=
  R (el v 0) (el v 1) (el v 2) (el v 3) (el v 4) (el v 5) (el v 6) (el v 7) (el v 8) (el v 9) (el v 10) (el v 11) (el v 12) (el v 13) (el v 14) (el v 15) m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15

theorem RA_mk (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    RA (mk16 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 =
      R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 := by
  unfold RA; rfl

/-- A row of a state. -/
def row (v : Array U32 16#usize) (i : Nat) : Array U32 4#usize :=
  mk4 (el v (4 * i)) (el v (4 * i + 1)) (el v (4 * i + 2)) (el v (4 * i + 3))

/-! ## The round of the model and the scalar round -/

theorem g_0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x y : U32) :
    model.g (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 0#usize 4#usize 8#usize 12#usize x y =
      ok (mk16 (Ga a0 a4 a8 a12 x y) a1 a2 a3 (Gb a0 a4 a8 a12 x y) a5 a6 a7 (Gc a0 a4 a8 a12 x y) a9 a10 a11 (Gd a0 a4 a8 a12 x y) a13 a14 a15) := by
  unfold model.g; simp only [ix16, up16, bind_tc_eq, bind_ok, lift]; rfl
theorem g_1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x y : U32) :
    model.g (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 1#usize 5#usize 9#usize 13#usize x y =
      ok (mk16 a0 (Ga a1 a5 a9 a13 x y) a2 a3 a4 (Gb a1 a5 a9 a13 x y) a6 a7 a8 (Gc a1 a5 a9 a13 x y) a10 a11 a12 (Gd a1 a5 a9 a13 x y) a14 a15) := by
  unfold model.g; simp only [ix16, up16, bind_tc_eq, bind_ok, lift]; rfl
theorem g_2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x y : U32) :
    model.g (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 2#usize 6#usize 10#usize 14#usize x y =
      ok (mk16 a0 a1 (Ga a2 a6 a10 a14 x y) a3 a4 a5 (Gb a2 a6 a10 a14 x y) a7 a8 a9 (Gc a2 a6 a10 a14 x y) a11 a12 a13 (Gd a2 a6 a10 a14 x y) a15) := by
  unfold model.g; simp only [ix16, up16, bind_tc_eq, bind_ok, lift]; rfl
theorem g_3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x y : U32) :
    model.g (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 3#usize 7#usize 11#usize 15#usize x y =
      ok (mk16 a0 a1 a2 (Ga a3 a7 a11 a15 x y) a4 a5 a6 (Gb a3 a7 a11 a15 x y) a8 a9 a10 (Gc a3 a7 a11 a15 x y) a12 a13 a14 (Gd a3 a7 a11 a15 x y)) := by
  unfold model.g; simp only [ix16, up16, bind_tc_eq, bind_ok, lift]; rfl
theorem g_4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x y : U32) :
    model.g (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 0#usize 5#usize 10#usize 15#usize x y =
      ok (mk16 (Ga a0 a5 a10 a15 x y) a1 a2 a3 a4 (Gb a0 a5 a10 a15 x y) a6 a7 a8 a9 (Gc a0 a5 a10 a15 x y) a11 a12 a13 a14 (Gd a0 a5 a10 a15 x y)) := by
  unfold model.g; simp only [ix16, up16, bind_tc_eq, bind_ok, lift]; rfl
theorem g_5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x y : U32) :
    model.g (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 1#usize 6#usize 11#usize 12#usize x y =
      ok (mk16 a0 (Ga a1 a6 a11 a12 x y) a2 a3 a4 a5 (Gb a1 a6 a11 a12 x y) a7 a8 a9 a10 (Gc a1 a6 a11 a12 x y) (Gd a1 a6 a11 a12 x y) a13 a14 a15) := by
  unfold model.g; simp only [ix16, up16, bind_tc_eq, bind_ok, lift]; rfl
theorem g_6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x y : U32) :
    model.g (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 2#usize 7#usize 8#usize 13#usize x y =
      ok (mk16 a0 a1 (Ga a2 a7 a8 a13 x y) a3 a4 a5 a6 (Gb a2 a7 a8 a13 x y) (Gc a2 a7 a8 a13 x y) a9 a10 a11 a12 (Gd a2 a7 a8 a13 x y) a14 a15) := by
  unfold model.g; simp only [ix16, up16, bind_tc_eq, bind_ok, lift]; rfl
theorem g_7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x y : U32) :
    model.g (mk16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 3#usize 4#usize 9#usize 14#usize x y =
      ok (mk16 a0 a1 a2 (Ga a3 a4 a9 a14 x y) (Gb a3 a4 a9 a14 x y) a5 a6 a7 a8 (Gc a3 a4 a9 a14 x y) a10 a11 a12 a13 (Gd a3 a4 a9 a14 x y) a15) := by
  unfold model.g; simp only [ix16, up16, bind_tc_eq, bind_ok, lift]; rfl

theorem round_model (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    model.round v (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) =
      ok (RA v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩ := eta16 v
  rw [RA_mk]
  unfold model.round
  simp only [ix16, g_0, g_1, g_2, g_3, g_4, g_5, g_6, g_7, bind_tc_eq, bind_ok]
  rfl

theorem g_scalar_eq : compress.g_scalar = model.g := rfl

/-- The scalar round reads the message through sixteen indices. -/
theorem round_scalar (v m : Array U32 16#usize) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : Usize)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32)
    (h0 : Array.index_usize m s0 = ok m0)
    (h1 : Array.index_usize m s1 = ok m1)
    (h2 : Array.index_usize m s2 = ok m2)
    (h3 : Array.index_usize m s3 = ok m3)
    (h4 : Array.index_usize m s4 = ok m4)
    (h5 : Array.index_usize m s5 = ok m5)
    (h6 : Array.index_usize m s6 = ok m6)
    (h7 : Array.index_usize m s7 = ok m7)
    (h8 : Array.index_usize m s8 = ok m8)
    (h9 : Array.index_usize m s9 = ok m9)
    (h10 : Array.index_usize m s10 = ok m10)
    (h11 : Array.index_usize m s11 = ok m11)
    (h12 : Array.index_usize m s12 = ok m12)
    (h13 : Array.index_usize m s13 = ok m13)
    (h14 : Array.index_usize m s14 = ok m14)
    (h15 : Array.index_usize m s15 = ok m15) :
    compress.round_scalar_idx v m s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =
      ok (RA v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩ := eta16 v
  rw [RA_mk]
  unfold compress.round_scalar_idx
  simp only [g_scalar_eq, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    g_0, g_1, g_2, g_3, g_4, g_5, g_6, g_7, bind_tc_eq, bind_ok]
  rfl

/-! ## The round on rows -/

/-- The registers of the message: the columns take the even and the odd words of the first half, and
the diagonals those of the second half, rotated because the second row of the state stays. -/
abbrev regs (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    Array (Array U32 4#usize) 4#usize :=
  mk4 (mk4 m0 m2 m4 m6) (mk4 m1 m3 m5 m7) (mk4 m14 m8 m10 m12) (mk4 m15 m9 m11 m13)

theorem round_rows (v : Array U32 16#usize)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.round_u32x4_portable SI () (row v 0) (row v 1) (row v 2) (row v 3)
      (regs m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) =
      let w := RA v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
      ok (row w 0, row w 1, row w 2, row w 3) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩ := eta16 v
  rw [RA_mk]
  show compress.round_u32x4_portable SI () (mk4 v0 v1 v2 v3) (mk4 v4 v5 v6 v7) (mk4 v8 v9 v10 v11)
    (mk4 v12 v13 v14 v15) _ = _
  unfold compress.round_u32x4_portable
  simp only [ix4, add4, xor4, rot4 16#u32 (by decide), rot4 12#u32 (by decide),
    rot4 8#u32 (by decide), rot4 7#u32 (by decide), shuffle_147, shuffle_78, shuffle_57,
    bind_tc_eq, bind_ok]
  unfold R Ga Gb Gc Gd
  simp only [G_eq]
  rfl

theorem permute_rows (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.permute_u32x4_msg SI () (regs m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) =
      ok (regs m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8) := by
  unfold compress.permute_u32x4_msg
  simp only [ix4, up4, unzip_hi, zip_hi, zip_lo, zip64_lo, blend_8, blend_10, align_3,
    shuffle_56, shuffle_15, shuffle_240, shuffle_120, shuffle_30, bind_tc_eq, bind_ok]

end Blake3.CompressRounds
