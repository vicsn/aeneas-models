import CommonwareCryptographyBlake3.OneShotRow

/-! # The reduction of a batch

The loop that reduces a row of subtrees level by level, from one buffer to the other, ends with a
row of one subtree, or of two when the caller adds the root. Checked; nothing here is trusted. -/

namespace Blake3.OneShotReduce
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3
open Blake3.Tree (eq_of_spec sl_len_le)
open Blake3.Stack Blake3.OneShotOps Blake3.OneShotRow

theorem take_get {α : Type} [Inhabited α] (l : List α) (n i : Nat) (h : i < n) :
    (l.take n)[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, h]

theorem wr_get {n : Usize} (a : Array Cv n) (o : Slice Cv) (h : o.val.length ≤ n.val) (i : Nat)
    (hi : i < o.val.length) : (wr a 0#usize o).val[i]! = o.val[i]! := by
  rw [wr_val _ _ _ (by simpa using h)]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left, hi]

variable {key : Key} {flags : U32} {c h : Nat} {l : List U8}

/-- One level of the reduction, from the buffer `src` to the buffer `dst`. -/
theorem level (hp : ParentSpec) (ht : TreeSpec) {n n' : Usize} (src : Array Cv n) (dst : Array Cv n')
    (len half : Usize) (hlen : len.val = 2 * half.val) (h1 : len.val ≤ n.val) (h2 : half.val ≤ n'.val)
    (h3 : half.val ≤ 8) (hr : Row key flags c h len.val src.val l)
    (hl : l.length = len.val * (2 ^ h * 1024)) (hu : l.length ≤ Usize.max)
    (hc : c + l.length / 1024 + 1 ≤ U64.max) :
    ∃ s p t o, core.slice.SliceArray.as_flattened (sl (src.val.take len.val)) = ok s ∧
      core.slice.Slice.as_chunks 64#usize s = ok (p, t) ∧
      simd.compress_parents_in_portable SI () key p (flags ||| 4#u32) (sl (dst.val.take half.val)) = ok o ∧
      Row key flags c (h + 1) half.val (wr dst 0#usize o).val l := by
  have hsl : src.val.length = n.val := src.property
  have hdl : dst.val.length = n'.val := dst.property
  have e1 : (sl (src.val.take len.val)).val = src.val.take len.val := sl_val _ (by simp; scalar_tac)
  have e2 : (sl (dst.val.take half.val)).val = dst.val.take half.val := sl_val _ (by simp; scalar_tac)
  obtain ⟨s, p, t, a1, a2, a3, a4⟩ := pairs (sl (src.val.take len.val)) half.val
    (by rw [e1, List.length_take]; omega) h3
  obtain ⟨o, b1, b2, b3⟩ := parents hp key flags _ rfl p (sl (dst.val.take half.val)) half.val
    _ _ a3 (by rw [e2, List.length_take]; omega) a4
  refine ⟨s, p, t, o, a1, a2, b1, ?_⟩
  intro i hi
  rw [wr_get _ _ (by omega) _ (by omega), b3 i hi, e1, take_get _ _ _ (by omega),
    take_get _ _ _ (by omega)]
  rw [hlen] at hr hl
  exact Row.node ht hr hl hu hc 0#u32 i hi

theorem reduce (hp : ParentSpec) (ht : TreeSpec) (hu : l.length ≤ Usize.max)
    (hc : c + l.length / 1024 + 1 ≤ U64.max) (stop : Usize) (e : Nat) (hs : stop.val = 2 ^ e) :
    ∀ (d h : Nat) (batch : Array Cv 16#usize) (parent : Array Cv 8#usize) (len : Usize) (ip : Bool),
    len.val = 2 ^ (e + d) → len.val ≤ (if ip then 8 else 16) →
    l.length = len.val * (2 ^ h * 1024) →
    Row key flags c h len.val (if ip then parent.val else batch.val) l →
    ∃ b p ip', simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop1
        SI key flags () batch parent stop len ip = ok (b, p, ip') ∧
      Row key flags c (h + d) stop.val (if ip' then p.val else b.val) l := by
  intro d
  induction d with
  | zero =>
    intro h batch parent len ip hl hb hll hr
    rw [simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop1.eq_1,
      ite_eq_right (by rw [Nat.add_zero] at hl; scalar_tac)]
    refine ⟨batch, parent, ip, rfl, ?_⟩
    rw [Nat.add_zero] at hl ⊢
    rwa [hs, ← hl]
  | succ d ih =>
    intro h batch parent len ip hl hb hll hr
    have h1 : 2 ^ (e + (d + 1)) = 2 * 2 ^ (e + d) := by rw [← Nat.add_assoc, Nat.pow_succ]; omega
    have h2 : 2 ^ e ≤ 2 ^ (e + d) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 0 < 2 ^ e := Nat.pow_pos (by omega)
    obtain ⟨half, hh, hhv⟩ := eq_of_spec (Usize.div_spec len (y := 2#usize) (by simp))
    have hhv' : half.val = 2 ^ (e + d) := by simp at hhv; omega
    have hlen : len.val = 2 * half.val := by omega
    have hh8 : half.val ≤ 8 := by split at hb <;> omega
    have hl2 : l.length = half.val * (2 ^ (h + 1) * 1024) := by
      rw [hll, hlen, Nat.pow_succ]; ring
    have e8 : (8#usize).val = 8 := by simp
    have e16 : (16#usize).val = 16 := by simp
    rw [simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4_loop1.eq_1,
      ite_eq_left (by have := h3; clear hr hll ih hc hu; rw [gt_iff_lt, UScalar.lt_equiv]; omega)]
    have hd : h + (d + 1) = h + 1 + d := by omega
    cases ip with
    | true =>
      simp only [ite_true] at hb hr
      obtain ⟨s, p, t, o, a1, a2, a3, a4⟩ := level hp ht parent batch len half hlen (by omega)
        (by omega) hh8 hr hll hu hc
      obtain ⟨b', p', ip', r1, r2⟩ := ih (h + 1) (wr batch 0#usize o) parent half false hhv'
        (by simp; omega) hl2 a4
      refine ⟨b', p', ip', ?_, by rw [hd]; exact r2⟩
      simp only [hh, bind_tc_ok, bind_ok, uncurry_apply_pair, ite_true, index_to parent len (by omega),
        index_mut_to batch half (by omega), a1, a2, parent_eq, lift, a3]
      exact r1
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hb hr
      obtain ⟨s, p, t, o, a1, a2, a3, a4⟩ := level hp ht batch parent len half hlen (by omega)
        (by omega) hh8 hr hll hu hc
      obtain ⟨b', p', ip', r1, r2⟩ := ih (h + 1) batch (wr parent 0#usize o) half true hhv'
        (by simp; omega) hl2 a4
      refine ⟨b', p', ip', ?_, by rw [hd]; exact r2⟩
      simp only [hh, bind_tc_ok, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false, index_to batch len (by omega),
        index_mut_to parent half (by omega), a1, a2, parent_eq, lift, a3]
      exact r1

end Blake3.OneShotReduce
