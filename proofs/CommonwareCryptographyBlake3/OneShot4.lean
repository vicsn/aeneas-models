import CommonwareCryptographyBlake3.OneShotReduce
import CommonwareCryptographyBlake3.CompressBytes

/-! # Four chunks at once

The operation for a slice of exactly four chunks. Two of its three parents go straight into the
block of the third. Checked; nothing here is trusted. -/

namespace Blake3.OneShot4
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3
open Blake3.Tree (eq_of_spec sl_len_le)
open Blake3.Stack Blake3.OneShotOps Blake3.OneShotRow Blake3.OneShotReduce

/-- The store of a register, as `SI` names it. -/
abbrev sto :=
  commonware_simd.emulated.scalar.EmulatedScalar.Insts.Commonware_simdCoreSimdArrayU324ArrayU88ArrayU164ArrayU322ArrayU641ArrayU816.u32x4_store_le

theorem wb_len (w : Array U32 4#usize) : (wordsBytes w.val).length = 16 := by
  have h : ∀ l : List U32, (wordsBytes l).length = l.length * 4 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      have hx : (core.num.U32.to_le_bytes x).val.length = 4 := (core.num.U32.to_le_bytes x).property
      simp only [wordsBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have hw : w.val.length = 4 := w.property
  rw [h, hw]

theorem slw (w : Array U32 4#usize) : (sl (wordsBytes w.val)).val = wordsBytes w.val :=
  sl_val _ (by rw [wb_len]; scalar_tac)

theorem store {n : Usize} (w : Array U32 4#usize) (x : Array U8 n) (a b : Usize)
    (h : b.val = a.val + 16) (hn : b.val ≤ n.val) :
    sto () w (sl (x.val.slice a.val b.val)) = ok (sl (wordsBytes w.val)) := by
  have hx : x.val.length = n.val := x.property
  have hl : (x.val.slice a.val b.val).length = 16 := by simp [List.slice]; omega
  obtain ⟨s', h1, h2⟩ := CompressBytes.store w (sl (x.val.slice a.val b.val))
    (by rw [sl_val _ (by rw [hl]; scalar_tac), hl])
  rw [← sl_eq h2]; exact h1

theorem bind_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ v, x = ok v ∧ f v = ok y := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The two registers of one parent. -/
theorem parent_regs (hp : ParentSpec) (key : Key) (key0 key1 iv0 : Array U32 4#usize)
    (b : Array U8 64#usize) (l r : Cv) (flags root fl : U32)
    (hk : key0.val ++ key1.val = key.val) (hiv : iv0.val = IV0) (hb : b.val = l.val ++ r.val)
    (hfl : fl = flags ||| 4#u32 ||| root) :
    ∃ o0 o1, compress.compress_block_u32x4 SI () key0 key1 iv0 b 0#u64 64#u32 fl = ok (o0, o1) ∧
      (parentV key l r flags root).val = wordsBytes o0.val ++ wordsBytes o1.val := by
  have h := hp.one key key0 key1 iv0 b l r flags root fl hk hiv hb hfl
  unfold simd.compress_parent_one_u32x4 at h
  obtain ⟨⟨o0, o1⟩, h1, h2⟩ := bind_inv h
  refine ⟨o0, o1, h1, ?_⟩
  simp only [uncurry_apply_pair, bind_ok, bind_tc_ok,
    index_mut_range (Array.repeat 32#usize 0#u8) 0#usize 16#usize (by simp) (by simp),
    store o0 (Array.repeat 32#usize 0#u8) 0#usize 16#usize (by simp) (by simp),
    index_mut_range (wr (Array.repeat 32#usize 0#u8) 0#usize (sl (wordsBytes o0.val))) 16#usize 32#usize
      (by simp) (by simp),
    store o1 (wr (Array.repeat 32#usize 0#u8) 0#usize (sl (wordsBytes o0.val))) 16#usize 32#usize
      (by simp) (by simp), Result.ok.injEq] at h2
  have l0 := wb_len o0
  have l1 := wb_len o1
  rw [← h2, wr_val _ _ _ (by rw [slw, l1]; simp), wr_val _ _ _ (by rw [slw, l0]; simp), slw, slw, l0, l1]
  simp [l0]

theorem blk4 (a b c d : Array U32 4#usize) :
    (wr (wr (wr (wr (Array.repeat 64#usize 0#u8) 0#usize (sl (wordsBytes a.val))) 16#usize
      (sl (wordsBytes b.val))) 32#usize (sl (wordsBytes c.val))) 48#usize (sl (wordsBytes d.val))).val =
      (wordsBytes a.val ++ wordsBytes b.val) ++ (wordsBytes c.val ++ wordsBytes d.val) := by
  have l0 := wb_len a
  have l1 := wb_len b
  have l2 := wb_len c
  have l3 := wb_len d
  rw [wr_val _ _ _ (by rw [slw, l3]; simp), wr_val _ _ _ (by rw [slw, l2]; simp),
    wr_val _ _ _ (by rw [slw, l1]; simp), wr_val _ _ _ (by rw [slw, l0]; simp), slw, slw, slw, slw, l0,
    l1, l2, l3]
  simp [l0, l1, l2, List.take_append, List.drop_append,
    List.take_of_length_le (show (wordsBytes a.val).length ≤ 32 by omega),
    List.take_of_length_le (show (wordsBytes a.val).length ≤ 48 by omega),
    List.take_of_length_le (show (wordsBytes b.val).length ≤ 32 by omega)]

/-- The three parents of four chunks. -/
theorem three (ht : TreeSpec) {key : Key} {flags : U32} {c : Nat} {w : List Cv} {l : List U8}
    (hrow : Row key flags c 0 4 w l) (hl : l.length = 4096) (hu : l.length ≤ Usize.max)
    (hc : c + l.length / 1024 + 1 ≤ U64.max) (root : U32) :
    parentV key (parentV key w[2 * 0]! w[2 * 0 + 1]! flags 0#u32)
      (parentV key w[2 * 1]! w[2 * 1 + 1]! flags 0#u32) flags root = V key flags c l root := by
  have n0 := Row.node (m := 2) ht hrow (by rw [hl]; norm_num) hu hc 0#u32 0 (by omega)
  have n1 := Row.node (m := 2) ht hrow (by rw [hl]; norm_num) hu hc 0#u32 1 (by omega)
  have hrow1 : Row key flags c 1 (2 * 1) [parentV key w[2 * 0]! w[2 * 0 + 1]! flags 0#u32,
      parentV key w[2 * 1]! w[2 * 1 + 1]! flags 0#u32] l := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact n0
    · exact n1
  have n2 := Row.node ht hrow1 (by rw [hl]; norm_num) hu hc root 0 (by omega)
  rw [Nat.zero_mul, Nat.zero_mul, List.drop_zero, List.take_of_length_le (by rw [hl]; norm_num),
    Nat.add_zero] at n2
  exact n2

theorem hash4 (hp : ParentSpec) (hkern : Kernel4) (ht : TreeSpec) (key : Key)
    (chunks : Array (Array U8 1024#usize) 4#usize) (base : U64) (flags : U32) (root : Bool) (l : List U8)
    (hl : l.length = 4096) (hc : ∀ i, i < 4 → (chunks.val[i]!).val = (l.drop (i * 1024)).take 1024)
    (hctr : base.val + 5 ≤ U64.max) :
    simd.Hash4ChunksOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
      SI { key := key, chunks := chunks, base_counter := base, flags := flags, is_root := root } () =
      ok (treeV key l base flags (rootFlag root)) := by
  unfold simd.Hash4ChunksOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
  obtain ⟨i, i0, i1, iv0, key0, key1, k1, k2, k3, k4, k5, k6, k7, k8⟩ := loads key
  obtain ⟨z, hzd⟩ : ∃ z : Array Cv 4#usize, Array.repeat 4#usize (Array.repeat 32#usize 0#u8) = z := ⟨_, rfl⟩
  obtain ⟨o, h1, h2, h3⟩ := hkern key chunks base flags z.to_slice (by simp) (by omega)
  have hos : (Array.from_slice z o).val = o.val := Array.from_slice_val _ _ (by simpa using h2)
  have hu : l.length ≤ Usize.max := by rw [hl]; scalar_tac
  have hctr' : base.val + l.length / 1024 + 1 ≤ U64.max := by rw [hl]; omega
  have hrow : Row key flags base.val 0 4 o.val l := by
    intro i hi
    have hx : (u64 (base.val + i)).val = base.val + i := u64_val (by omega)
    rw [h3 i (by omega) _ hx, V_chunk ht key flags _ _ _ _ hx (by
      rw [hc i (by omega), List.length_take]; omega), hc i (by omega)]
    simp
  have hts : (Array.to_slice (Array.from_slice z o)).val = o.val := by simp [hos]
  obtain ⟨s, q, t, q1, q2, q3, q4⟩ := pairs (Array.to_slice (Array.from_slice z o)) 2
    (by rw [hts, h2]) (by omega)
  rw [hts] at q4
  obtain ⟨a0, a1, r1, r2⟩ := parent_regs hp key key0 key1 iv0 _ _ _ flags 0#u32 (flags ||| 4#u32) k8 k7
    (q4 0 (by omega)) (or_zero _).symm
  obtain ⟨b0, b1, r3, r4⟩ := parent_regs hp key key0 key1 iv0 _ _ _ flags 0#u32 (flags ||| 4#u32) k8 k7
    (q4 1 (by omega)) (or_zero _).symm
  have htop := three ht hrow hl hu hctr' (rootFlag root)
  have hone := hp.one key key0 key1 iv0 _ _ _ flags (rootFlag root) _ k8 k7
    (by rw [blk4 a0 a1 b0 b1, ← r2, ← r4]) rfl
  have hflag : ∀ x : Array Cv 4#usize, (if root = true then ok (x, flags ||| 4#u32 ||| 8#u32) else ok (x, flags ||| 4#u32)) =
      (ok (x, flags ||| 4#u32 ||| rootFlag root) : Result (Array Cv 4#usize × U32)) := by
    intro x
    cases root
    · simp [rootFlag, or_zero]
    · simp [rootFlag]
  have g0 := index_mut_range (Array.repeat 64#usize 0#u8) 0#usize 16#usize (by simp) (by simp)
  have g1 := fun x : Array U8 64#usize => index_mut_range x 16#usize 32#usize (by simp) (by simp)
  have g2 := fun x : Array U8 64#usize => index_mut_range x 32#usize 48#usize (by simp) (by simp)
  have g3 := fun x : Array U8 64#usize => index_mut_range x 48#usize 64#usize (by simp) (by simp)
  have t0 := store (n := 64#usize) a0 (Array.repeat 64#usize 0#u8) 0#usize 16#usize (by simp) (by simp)
  have t1 := fun x : Array U8 64#usize => store a1 x 16#usize 32#usize (by simp) (by simp)
  have t2 := fun x : Array U8 64#usize => store b0 x 32#usize 48#usize (by simp) (by simp)
  have t3 := fun x : Array U8 64#usize => store b1 x 48#usize 64#usize (by simp) (by simp)
  have x0 : Slice.index_usize q 0#usize = ok (q.val[0]!) := slice_index q 0#usize (by rw [q3]; simp)
  have x1 : Slice.index_usize q 1#usize = ok (q.val[1]!) := slice_index q 1#usize (by rw [q3]; simp)
  have hz : Array.to_slice_mut z = (Array.to_slice z, Array.from_slice z) := rfl
  simp only [lift, hzd, hz, h1, parent_eq, root_eq, hflag, k1, k2, k3, k4, k5, k6, q1, q2,
    x0, x1, r1, r3, g0, g1, g2, g3,
    t0, t1, t2, t3, uncurry_apply_pair, bind_ok, bind_tc_ok]
  rw [hone, htop, V, ← eq_u64 (x := base) rfl]

end Blake3.OneShot4
