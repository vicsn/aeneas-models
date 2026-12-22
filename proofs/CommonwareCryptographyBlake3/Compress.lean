import CommonwareCryptographyBlake3.CompressBytes

/-! # The compression function

The model's compression function returns on every block of at most 64 bytes, and production's scalar
compression, its compression over four row registers and its extended output compute the same words.
Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace Blake3
namespace Compress
open Aeneas Aeneas.Std Result WP
open commonware_cryptography_blake3 commonware_cryptography_blake3.formal.environment
open CompressRounds CompressWords

/-! ## The seven rounds -/

/-- The seven rounds, each on the message permuted once more. -/
def rounds (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    Array U32 16#usize :=
  RA 
    (RA 
    (RA 
    (RA 
    (RA 
    (RA 
    (RA v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8) m3 m4 m10 m12 m13 m2 m7 m14 m6 m5 m9 m0 m11 m15 m8 m1) m10 m7 m12 m9 m14 m3 m13 m15 m4 m0 m11 m2 m5 m8 m1 m6) m12 m13 m9 m11 m15 m10 m14 m8 m7 m2 m5 m3 m0 m1 m6 m4) m9 m14 m11 m5 m8 m12 m15 m1 m13 m3 m0 m10 m2 m6 m4 m7) m11 m15 m5 m0 m1 m9 m8 m6 m14 m10 m2 m12 m3 m4 m7 m13

/-- The high half of a counter. -/
def hi (ctr : U64) : U64 := ⟨ctr.bv.ushiftRight 32⟩

theorem shr_ok (ctr : U64) : ctr >>> 32#i32 = ok (hi ctr) := rfl

/-- The first state of a compression. -/
def start (cv : Key) (ctr : U64) (len flags : U32) : Array U32 16#usize :=
  mk16 cv.val[0]! cv.val[1]! cv.val[2]! cv.val[3]! cv.val[4]! cv.val[5]! cv.val[6]! cv.val[7]!
    0x6a09e667#u32 0xbb67ae85#u32 0x3c6ef372#u32 0xa54ff53a#u32
    (UScalar.cast .U32 ctr) (UScalar.cast .U32 (hi ctr)) len flags

/-- The chaining value that a last state gives. -/
def final (w : Array U32 16#usize) : Key :=
  mk8 (el w 0 ^^^ el w 8) (el w 1 ^^^ el w 9) (el w 2 ^^^ el w 10) (el w 3 ^^^ el w 11) (el w 4 ^^^ el w 12) (el w 5 ^^^ el w 13) (el w 6 ^^^ el w 14) (el w 7 ^^^ el w 15)

/-- The compression of 64 bytes. -/
def comp (cv : Key) (l : List U8) (ctr : U64) (len flags : U32) : Key :=
  final (rounds (start cv ctr len flags) (le4 l 0) (le4 l 4) (le4 l 8) (le4 l 12) (le4 l 16) (le4 l 20) (le4 l 24) (le4 l 28) (le4 l 32) (le4 l 36) (le4 l 40) (le4 l 44) (le4 l 48) (le4 l 52) (le4 l 56) (le4 l 60))

theorem el_ok (w : Array U32 16#usize) :
    Array.index_usize w 0#usize = ok (el w 0) ∧
    Array.index_usize w 1#usize = ok (el w 1) ∧
    Array.index_usize w 2#usize = ok (el w 2) ∧
    Array.index_usize w 3#usize = ok (el w 3) ∧
    Array.index_usize w 4#usize = ok (el w 4) ∧
    Array.index_usize w 5#usize = ok (el w 5) ∧
    Array.index_usize w 6#usize = ok (el w 6) ∧
    Array.index_usize w 7#usize = ok (el w 7) ∧
    Array.index_usize w 8#usize = ok (el w 8) ∧
    Array.index_usize w 9#usize = ok (el w 9) ∧
    Array.index_usize w 10#usize = ok (el w 10) ∧
    Array.index_usize w 11#usize = ok (el w 11) ∧
    Array.index_usize w 12#usize = ok (el w 12) ∧
    Array.index_usize w 13#usize = ok (el w 13) ∧
    Array.index_usize w 14#usize = ok (el w 14) ∧
    Array.index_usize w 15#usize = ok (el w 15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact index_ok _ _ (by decide)

theorem key_ok (w : Key) :
    Array.index_usize w 0#usize = ok w.val[0]! ∧
    Array.index_usize w 1#usize = ok w.val[1]! ∧
    Array.index_usize w 2#usize = ok w.val[2]! ∧
    Array.index_usize w 3#usize = ok w.val[3]! ∧
    Array.index_usize w 4#usize = ok w.val[4]! ∧
    Array.index_usize w 5#usize = ok w.val[5]! ∧
    Array.index_usize w 6#usize = ok w.val[6]! ∧
    Array.index_usize w 7#usize = ok w.val[7]! := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact index_ok _ _ (by decide)

theorem iv_model : model.IV = mk8 0x6a09e667#u32 0xbb67ae85#u32 0x3c6ef372#u32 0xa54ff53a#u32 0x510e527f#u32 0x9b05688c#u32 0x1f83d9ab#u32 0x5be0cd19#u32 := by
  unfold model.IV; rfl

theorem iv_prod : compress.IV = mk8 0x6a09e667#u32 0xbb67ae85#u32 0x3c6ef372#u32 0xa54ff53a#u32 0x510e527f#u32 0x9b05688c#u32 0x1f83d9ab#u32 0x5be0cd19#u32 := by
  unfold compress.IV; rfl

/-! ## The model -/

theorem i32_add (i j : I32) (_hi : i < 7#i32) (hj : i.val + 1 = j.val) : i + 1#i32 = ok j := by
  apply LawfulCheck.ok_of_spec
  refine spec_mono (IScalar.add_spec (x := i) (y := 1#i32) (by scalar_tac) (by scalar_tac)) fun z hz => ?_
  apply IScalar.eq_of_val_eq
  rw [hz, ← hj]; rfl

theorem model_step (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) (i j : I32)
    (hi : i < 7#i32) (hj : i.val + 1 = j.val) :
    model.compress_loop (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) v i =
      model.compress_loop (mk16 m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8)
        (RA v m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8) j := by
  rw [model.compress_loop.eq_1]
  rw [ite_eq_left hi, permute_model, bind_ok, round_model, bind_ok, i32_add i j hi hj, bind_ok]

theorem model_rounds (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    model.compress_loop (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) (RA v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15)
      1#i32 = ok (rounds v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) := by
  rw [model_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1#i32 2#i32 (by decide) rfl]
  rw [model_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2#i32 3#i32 (by decide) rfl]
  rw [model_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3#i32 4#i32 (by decide) rfl]
  rw [model_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 4#i32 5#i32 (by decide) rfl]
  rw [model_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 5#i32 6#i32 (by decide) rfl]
  rw [model_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 6#i32 7#i32 (by decide) rfl]
  rw [model.compress_loop.eq_1]
  simp only [show ¬ (7#i32 : I32) < 7#i32 by decide, ite_false]
  rfl

theorem model_comp (cv : Key) (s : Slice U8) (ctr : U64) (flags : U32) (hs : s.val.length ≤ 64) :
    model.compress cv s ctr flags =
      ok (comp cv (s.val ++ List.replicate (64 - s.val.length) 0#u8) ctr
        (UScalar.cast .U32 (Slice.len s)) flags) := by
  unfold model.compress
  simp only [words_model s hs, bind_ok, key_ok, iv_model, ix8, lift, shr_ok, W, round_model,
    model_rounds, el_ok]
  rfl

theorem padded_comp {b : Array U8 64#usize} {l : List U8} (hb : Padded b l) (cv : Key) (ctr : U64)
    (len flags : U32) (hl : len.val = l.length) :
    compressV cv l ctr flags = comp cv b.val ctr len flags := by
  have h64 : l.length ≤ Usize.max := by have := hb.1; scalar_tac
  have h := model_comp cv (sl l) ctr flags (by rw [sl_val l h64]; exact hb.1)
  unfold compressV
  rw [h, valOf_ok, sl_val l h64, ← hb.2]
  congr 1
  apply UScalar.eq_of_val_eq
  have h1 : (Slice.len (sl l)).val = l.length := by
    rw [Slice.len_val, Slice.length, sl_val l h64]
  rw [UScalar.cast_val_eq, h1, hl]
  have := hb.1
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this (by decide))

/-! ## The scalar compression -/

theorem scalar_0 (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.round_scalar_idx v (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) 0#usize 1#usize 2#usize 3#usize 4#usize 5#usize 6#usize 7#usize 8#usize 9#usize 10#usize 11#usize 12#usize 13#usize 14#usize 15#usize =
      ok (RA v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) :=
  round_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem scalar_1 (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.round_scalar_idx v (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) 2#usize 6#usize 3#usize 10#usize 7#usize 0#usize 4#usize 13#usize 1#usize 11#usize 12#usize 5#usize 9#usize 14#usize 15#usize 8#usize =
      ok (RA v m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8) :=
  round_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem scalar_2 (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.round_scalar_idx v (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) 3#usize 4#usize 10#usize 12#usize 13#usize 2#usize 7#usize 14#usize 6#usize 5#usize 9#usize 0#usize 11#usize 15#usize 8#usize 1#usize =
      ok (RA v m3 m4 m10 m12 m13 m2 m7 m14 m6 m5 m9 m0 m11 m15 m8 m1) :=
  round_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem scalar_3 (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.round_scalar_idx v (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) 10#usize 7#usize 12#usize 9#usize 14#usize 3#usize 13#usize 15#usize 4#usize 0#usize 11#usize 2#usize 5#usize 8#usize 1#usize 6#usize =
      ok (RA v m10 m7 m12 m9 m14 m3 m13 m15 m4 m0 m11 m2 m5 m8 m1 m6) :=
  round_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem scalar_4 (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.round_scalar_idx v (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) 12#usize 13#usize 9#usize 11#usize 15#usize 10#usize 14#usize 8#usize 7#usize 2#usize 5#usize 3#usize 0#usize 1#usize 6#usize 4#usize =
      ok (RA v m12 m13 m9 m11 m15 m10 m14 m8 m7 m2 m5 m3 m0 m1 m6 m4) :=
  round_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem scalar_5 (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.round_scalar_idx v (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) 9#usize 14#usize 11#usize 5#usize 8#usize 12#usize 15#usize 1#usize 13#usize 3#usize 0#usize 10#usize 2#usize 6#usize 4#usize 7#usize =
      ok (RA v m9 m14 m11 m5 m8 m12 m15 m1 m13 m3 m0 m10 m2 m6 m4 m7) :=
  round_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem scalar_6 (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.round_scalar_idx v (mk16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) 11#usize 15#usize 5#usize 0#usize 1#usize 9#usize 8#usize 6#usize 14#usize 10#usize 2#usize 12#usize 3#usize 4#usize 7#usize 13#usize =
      ok (RA v m11 m15 m5 m0 m1 m9 m8 m6 m14 m10 m2 m12 m3 m4 m7 m13) :=
  round_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem scalar_comp (cv : Key) (b : Array U8 64#usize) (ctr : U64) (len flags : U32) :
    compress.compress_cv_scalar cv b ctr len flags = ok (comp cv b.val ctr len flags) := by
  unfold compress.compress_cv_scalar
  simp only [words_prod, bind_ok, key_ok, iv_prod, ix8, lift, shr_ok, W,
    scalar_0, scalar_1, scalar_2, scalar_3, scalar_4, scalar_5, scalar_6, el_ok]
  rfl

/-! ## The compression over rows -/

theorem next_some (i j : I32) (h : i < 7#i32) (hj : i.val + 1 = j.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 { start := i, «end» := 7#i32 } =
      ok (some i, { start := j, «end» := 7#i32 }) := by
  unfold core.iter.range.IteratorRange.next
  simp [core.iter.range.IScalarStep, core.iter.range.IScalarStep.forward_checked,
    core.cmp.impls.PartialOrdI32.lt, h]
  have h7 : i.val < 7 := by scalar_tac
  have hm : i.val + 1 ≤ I32.max := by scalar_tac
  simp only [hm, _root_.dite_true, bind_ok]
  have e : ∀ p, (IScalar.ofIntCore (i.val + 1) p : I32) = j := fun p => by
    apply IScalar.eq_of_val_eq
    rw [← hj]; simp
  simp only [e, h7, ite_true]

theorem next_none :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 { start := 7#i32, «end» := 7#i32 } =
      ok (none, { start := 7#i32, «end» := 7#i32 }) := by
  unfold core.iter.range.IteratorRange.next
  simp [core.iter.range.IScalarStep, core.iter.range.IScalarStep.forward_checked,
    core.cmp.impls.PartialOrdI32.lt]

theorem rows_step (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32)
    (i j : I32) (hi : i < 6#i32) (hj : i.val + 1 = j.val) :
    compress.compress_block_u32x4_r3_loop SI { start := i, «end» := 7#i32 } () (row v 0) (row v 1)
      (row v 2) (row v 3) (regs m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) =
    let w := RA v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    compress.compress_block_u32x4_r3_loop SI { start := j, «end» := 7#i32 } () (row w 0) (row w 1)
      (row w 2) (row w 3) (regs m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8) := by
  rw [compress.compress_block_u32x4_r3_loop.eq_1]
  simp only [next_some i j (by scalar_tac) hj, bind_ok, uncurry_apply_pair, round_rows, hi, ite_true,
    permute_rows]

theorem rows_last (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.compress_block_u32x4_r3_loop SI { start := 6#i32, «end» := 7#i32 } () (row v 0) (row v 1)
      (row v 2) (row v 3) (regs m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) =
    let w := RA v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    ok (row w 0, row w 1, row w 2, row w 3) := by
  rw [compress.compress_block_u32x4_r3_loop.eq_1]
  simp only [next_some 6#i32 7#i32 (by decide) rfl, bind_ok, uncurry_apply_pair, round_rows,
    show ¬ (6#i32 : I32) < 6#i32 by decide, ite_false]
  rw [compress.compress_block_u32x4_r3_loop.eq_1]
  simp only [next_none, bind_ok, uncurry_apply_pair]

theorem rows_rounds (v : Array U32 16#usize) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : U32) :
    compress.compress_block_u32x4_r3_loop SI { start := 0#i32, «end» := 7#i32 } () (row v 0) (row v 1)
      (row v 2) (row v 3) (regs m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) =
    let w := rounds v m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    ok (row w 0, row w 1, row w 2, row w 3) := by
  rw [rows_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0#i32 1#i32 (by decide) rfl]
  rw [rows_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1#i32 2#i32 (by decide) rfl]
  rw [rows_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2#i32 3#i32 (by decide) rfl]
  rw [rows_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3#i32 4#i32 (by decide) rfl]
  rw [rows_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 4#i32 5#i32 (by decide) rfl]
  rw [rows_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 5#i32 6#i32 (by decide) rfl]
  rw [rows_last]
  rfl

/-- The two compressions over rows have the same loop. -/
theorem xof_loop_eq : @compress.compress_xof_u32x4_loop = @compress.compress_block_u32x4_r3_loop := by
  delta compress.compress_xof_u32x4_loop compress.compress_block_u32x4_r3_loop
  rfl

theorem load_words (a b c d : U32) :
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load () (mk4 a b c d).to_slice =
      ok (mk4 a b c d) := by
  obtain ⟨w, hw, h⟩ := load (mk4 a b c d).to_slice (by simp [Array.to_slice])
  rw [show w = mk4 a b c d from Aeneas.Std.Array.ext _ _ (by rw [h]; simp [Array.to_slice])] at hw
  exact hw

theorem load_block {β : Type} (b : Array U8 64#usize) (i j : Usize) (hij : j.val = i.val + 16)
    (hj : j.val ≤ 64) (k : Reg → Result β) :
    Std.bind (core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) b { start := i, «end» := j })
      (fun s => Std.bind (commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le () s) k) =
    k (mk4 (le4 b.val i.val) (le4 b.val (i.val + 4)) (le4 b.val (i.val + 8)) (le4 b.val (i.val + 12))) := by
  have hb : b.val.length = 64 := by simp
  obtain ⟨s, hs, h⟩ := aslice b i j (by omega) (show j.val ≤ 64 from hj)
  have hl : s.val.length = 16 := by rw [h, List.length_take, List.length_drop]; omega
  obtain ⟨w, hw, h'⟩ := load_le s hl.symm
  have g : ∀ n, n < 16 → s.val[n]! = b.val[i.val + n]! := by
    intro n hn
    rw [getElem!_pos s.val n (by omega), getElem!_pos b.val (i.val + n) (by omega)]
    simp only [h, List.getElem_take, List.getElem_drop]
  have e : w = mk4 (le4 b.val i.val) (le4 b.val (i.val + 4)) (le4 b.val (i.val + 8))
      (le4 b.val (i.val + 12)) := by
    obtain ⟨w0, w1, w2, w3, rfl⟩ := eta4 w
    have h0 : w0 = _ := h' 0 (by decide)
    have h1 : w1 = _ := h' 1 (by decide)
    have h2 : w2 = _ := h' 2 (by decide)
    have h3 : w3 = _ := h' 3 (by decide)
    rw [h0, h1, h2, h3]
    simp (discharger := decide) only [le4, g, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul,
      Nat.add_zero, Nat.mul_zero, Nat.zero_add]
  rw [hs, bind_ok, show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load_le () s = ok w from hw,
    bind_ok, e]

/-- The rows of the first state. -/
theorem start_rows (cv : Key) (ctr : U64) (len flags : U32) :
    row (start cv ctr len flags) 0 = mk4 cv.val[0]! cv.val[1]! cv.val[2]! cv.val[3]! ∧
    row (start cv ctr len flags) 1 = mk4 cv.val[4]! cv.val[5]! cv.val[6]! cv.val[7]! ∧
    row (start cv ctr len flags) 2 = mk4 0x6a09e667#u32 0xbb67ae85#u32 0x3c6ef372#u32 0xa54ff53a#u32 ∧
    row (start cv ctr len flags) 3 =
      mk4 (UScalar.cast .U32 ctr) (UScalar.cast .U32 (hi ctr)) len flags := ⟨rfl, rfl, rfl, rfl⟩

theorem rows_comp (cv : Key) (b : Array U8 64#usize) (ctr : U64) (len flags : U32) :
    compress.compress_block_u32x4 SI () (mk4 cv.val[0]! cv.val[1]! cv.val[2]! cv.val[3]!)
      (mk4 cv.val[4]! cv.val[5]! cv.val[6]! cv.val[7]!)
      (mk4 0x6a09e667#u32 0xbb67ae85#u32 0x3c6ef372#u32 0xa54ff53a#u32) b ctr len flags =
    let w := comp cv b.val ctr len flags
    ok (mk4 w.val[0]! w.val[1]! w.val[2]! w.val[3]!, mk4 w.val[4]! w.val[5]! w.val[6]! w.val[7]!) := by
  obtain ⟨r0, r1, r2, r3⟩ := start_rows cv ctr len flags
  have hr := rows_rounds (start cv ctr len flags) (le4 b.val 0) (le4 b.val 4) (le4 b.val 8) (le4 b.val 12) (le4 b.val 16) (le4 b.val 20) (le4 b.val 24) (le4 b.val 28) (le4 b.val 32) (le4 b.val 36) (le4 b.val 40) (le4 b.val 44) (le4 b.val 48) (le4 b.val 52) (le4 b.val 56) (le4 b.val 60)
  rw [r0, r1, r2, r3] at hr
  unfold compress.compress_block_u32x4 compress.compress_block_u32x4_vecs compress.compress_block_u32x4_r3
  rw [load_block b 0#usize 16#usize rfl (by decide), load_block b 16#usize 32#usize rfl (by decide),
    load_block b 32#usize 48#usize rfl (by decide), load_block b 48#usize 64#usize rfl (by decide)]
  simp only [lift, bind_ok, shr_ok, load_words, unzip_lo, unzip_hi, shuffle_147]
  refine (congrArg (fun x => Std.bind x _) hr).trans ?_
  simp only [bind_ok, uncurry_apply_pair, row, xor4]
  rfl

theorem halves (cv : Key) (a b : Array U32 4#usize) (h : a.val ++ b.val = cv.val) :
    a = mk4 cv.val[0]! cv.val[1]! cv.val[2]! cv.val[3]! ∧
    b = mk4 cv.val[4]! cv.val[5]! cv.val[6]! cv.val[7]! := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := eta4 a
  obtain ⟨b0, b1, b2, b3, rfl⟩ := eta4 b
  rw [← h]
  exact ⟨rfl, rfl⟩

theorem key_append (w : Key) : (mk4 w.val[0]! w.val[1]! w.val[2]! w.val[3]!).val ++
    (mk4 w.val[4]! w.val[5]! w.val[6]! w.val[7]!).val = w.val := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := eta8 w
  rfl

/-! ## The extended output -/

theorem load_half {β : Type} (c : Key) (i j : Usize) (hij : j.val = i.val + 4) (hj : j.val ≤ 8)
    (k : Reg → Result β) :
    Std.bind (core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U32)) c { start := i, «end» := j })
      (fun s => Std.bind (commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load () s) k) =
    k (mk4 c.val[i.val]! c.val[i.val + 1]! c.val[i.val + 2]! c.val[i.val + 3]!) := by
  have hc : c.val.length = 8 := by simp
  obtain ⟨s, hs, h⟩ := aslice c i j (by omega) (show j.val ≤ 8 from hj)
  have hl : s.val.length = 4 := by rw [h, List.length_take, List.length_drop]; omega
  obtain ⟨w, hw, h'⟩ := load s (by omega)
  have g : ∀ n, n < 4 → w.val[n]! = c.val[i.val + n]! := by
    intro n hn
    rw [h', List.take_of_length_le (by omega), getElem!_pos s.val n (by omega),
      getElem!_pos c.val (i.val + n) (by omega)]
    simp only [h, List.getElem_take, List.getElem_drop]
  have e : w = mk4 c.val[i.val]! c.val[i.val + 1]! c.val[i.val + 2]! c.val[i.val + 3]! := by
    obtain ⟨w0, w1, w2, w3, rfl⟩ := eta4 w
    have h0 : w0 = _ := g 0 (by decide)
    have h1 : w1 = _ := g 1 (by decide)
    have h2 : w2 = _ := g 2 (by decide)
    have h3 : w3 = _ := g 3 (by decide)
    rw [h0, h1, h2, h3, Nat.add_zero]
  rw [hs, bind_ok, show commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_load () s = ok w from hw, bind_ok, e]

/-- Storing a register into a range of the output. -/
theorem store_block (o : Array U8 64#usize) (i j : Usize) (hij : j.val = i.val + 16)
    (hj : j.val ≤ 64) (w : Reg) : ∃ (s : Slice U8) (back : Slice U8 → Array U8 64#usize) (s' : Slice U8),
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) o { start := i, «end» := j } = ok (s, back) ∧
    commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_store_le () w s = ok s' ∧
    (back s').val = o.val.setSlice! i.val (wordsBytes w.val) := by
  obtain ⟨s, back, hs, hl, hb⟩ := amut o i j (by omega) (show j.val ≤ 64 from hj)
  obtain ⟨s', hs', h⟩ := CompressBytes.store w s (by omega)
  exact ⟨s, back, s', hs, hs', by rw [hb, h]⟩

theorem take_setSlice (l q : List U8) (k : Nat) (h : 32 ≤ k) (hk : k ≤ l.length) :
    (l.setSlice! k q).take 32 = l.take 32 := by
  simp only [List.setSlice!]
  rw [List.append_assoc, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    Nat.min_eq_left h]

theorem two_slices (l p q : List U8) (hl : l.length = 64) (hp : p.length = 16) (hq : q.length = 16) :
    ((l.setSlice! 0 p).setSlice! 16 q).take 32 = p ++ q := by
  have e : l.setSlice! 0 p = p ++ l.drop p.length :=
    setSlice_append [] l p 0 rfl (by omega)
  rw [e, setSlice_append _ _ _ _ hp.symm (by rw [List.length_drop]; omega),
    List.take_left' (by rw [List.length_append, hp, hq])]

theorem xof_comp (cv : Key) (b : Array U8 64#usize) (ctr : U64) (len flags : U32)
    (out : Array U8 64#usize) : ∃ out' : Array U8 64#usize,
    compress.compress_xof_u32x4 SI () cv b ctr len flags out = ok out' ∧
    out'.val.take 32 = wordsBytes (comp cv b.val ctr len flags).val := by
  obtain ⟨r0, r1, r2, r3⟩ := start_rows cv ctr len flags
  have hr := rows_rounds (start cv ctr len flags) (le4 b.val 0) (le4 b.val 4) (le4 b.val 8) (le4 b.val 12) (le4 b.val 16) (le4 b.val 20) (le4 b.val 24) (le4 b.val 28) (le4 b.val 32) (le4 b.val 36) (le4 b.val 40) (le4 b.val 44) (le4 b.val 48) (le4 b.val 52) (le4 b.val 56) (le4 b.val 60)
  rw [r0, r1, r2, r3] at hr
  obtain ⟨W, hW⟩ : ∃ W, W = rounds (start cv ctr len flags) (le4 b.val 0) (le4 b.val 4) (le4 b.val 8) (le4 b.val 12) (le4 b.val 16) (le4 b.val 20) (le4 b.val 24) (le4 b.val 28) (le4 b.val 32) (le4 b.val 36) (le4 b.val 40) (le4 b.val 44) (le4 b.val 48) (le4 b.val 52) (le4 b.val 56) (le4 b.val 60) := ⟨_, rfl⟩
  rw [← hW] at hr
  have hc : comp cv b.val ctr len flags = final W := by rw [hW]; rfl
  have ho : out.val.length = 64 := by simp
  have hl : ∀ w : Reg, (wordsBytes w.val).length = 16 := fun w => by
    rw [wordsBytes_length, Array.property]; rfl
  obtain ⟨s1, back1, t1, i1, j1, h1⟩ := store_block out 0#usize 16#usize rfl (by decide)
    (mk4 (el W 0 ^^^ el W 8) (el W 1 ^^^ el W 9) (el W 2 ^^^ el W 10) (el W 3 ^^^ el W 11))
  obtain ⟨s2, back2, t2, i2, j2, h2⟩ := store_block (back1 t1) 16#usize 32#usize rfl (by decide)
    (mk4 (el W 4 ^^^ el W 12) (el W 5 ^^^ el W 13) (el W 6 ^^^ el W 14) (el W 7 ^^^ el W 15))
  obtain ⟨s3, back3, t3, i3, j3, h3⟩ := store_block (back2 t2) 32#usize 48#usize rfl (by decide)
    (mk4 (el W 8 ^^^ cv.val[0]!) (el W 9 ^^^ cv.val[1]!) (el W 10 ^^^ cv.val[2]!) (el W 11 ^^^ cv.val[3]!))
  obtain ⟨s4, back4, t4, i4, j4, h4⟩ := store_block (back3 t3) 48#usize 64#usize rfl (by decide)
    (mk4 (el W 12 ^^^ cv.val[4]!) (el W 13 ^^^ cv.val[5]!) (el W 14 ^^^ cv.val[6]!) (el W 15 ^^^ cv.val[7]!))
  refine ⟨back4 t4, ?_, ?_⟩
  · unfold compress.compress_xof_u32x4
    rw [load_half cv 0#usize 4#usize rfl (by decide), load_half cv 4#usize 8#usize rfl (by decide),
      load_half compress.IV 0#usize 4#usize rfl (by decide),
      load_block b 0#usize 16#usize rfl (by decide), load_block b 16#usize 32#usize rfl (by decide),
      load_block b 32#usize 48#usize rfl (by decide), load_block b 48#usize 64#usize rfl (by decide),
      iv_prod, xof_loop_eq]
    simp only [lift, bind_ok, shr_ok, load_words, unzip_lo, unzip_hi, shuffle_147]
    refine (congrArg (fun x => Std.bind x _) hr).trans ?_
    simp only [bind_ok, uncurry_apply_pair, row, xor4, i1, i2, i3, i4, j1, j2, j3, j4,
      show (0#usize : Usize).val = 0 from rfl, show (4#usize : Usize).val = 4 from rfl, Nat.reduceMul,
      Nat.reduceAdd, Nat.zero_add]
  · have l2 : (back2 t2).val.length = 64 := by simp
    have l3 : (back3 t3).val.length = 64 := by simp
    rw [h4, take_setSlice _ _ _ (by decide) (by rw [l3]; decide), h3,
      take_setSlice _ _ _ (by decide) (by rw [l2]; decide), h2, h1]
    refine (two_slices _ _ _ ho (hl _) (hl _)).trans ?_
    rw [hc]
    simp [wordsBytes, final]

end Compress

open Compress in
theorem compressTotal : CompressTotal := by
  intro cv s ctr flags hs
  unfold compressV
  rw [sl_of_slice, model_comp cv s ctr flags hs, valOf_ok]

open Compress in
theorem compressScalar : CompressScalar := by
  intro cv b l ctr len flags hb hl
  rw [scalar_comp, padded_comp hb cv ctr len flags hl]

open Compress CompressRounds in
theorem compressRows : CompressRows := by
  intro cv cv0 cv1 iv0 b l ctr len flags hc hi hb hl
  obtain ⟨rfl, rfl⟩ := halves cv cv0 cv1 hc
  obtain rfl := Aeneas.Std.Array.ext iv0 (mk4 0x6a09e667#u32 0xbb67ae85#u32 0x3c6ef372#u32 0xa54ff53a#u32) (by rw [hi]; rfl)
  exact ⟨_, _, rows_comp cv b ctr len flags, by
    rw [padded_comp hb cv ctr len flags hl]; exact key_append _⟩

open Compress in
theorem compressXof : CompressXof := by
  intro cv b l ctr len flags out hb hl
  rw [padded_comp hb cv ctr len flags hl, bytesSpec.val]
  exact xof_comp cv b ctr len flags out

end Blake3
