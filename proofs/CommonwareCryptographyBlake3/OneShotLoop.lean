import CommonwareCryptographyBlake3.OneShotStep

/-! # The main loop of the one-shot hasher

From any state that satisfies the invariant of the stack, the loop returns the value that the tree of
the model has on the message, and so does the operation that hashes a slice of any length. Checked;
nothing here is trusted. -/

namespace Blake3.OneShotLoop
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open commonware_cryptography_blake3
open Blake3.Tree (eq_of_spec sl_len_le)
open Blake3.Stack Blake3.OneShotOps Blake3.OneShotRow Blake3.OneShotReduce Blake3.OneShotMerge
open Blake3.OneShotWalk Blake3.OneShotStep

variable {key : Key} {flags : U32} {base : U64} {m : List U8} {cs : Slice (Array U8 1024#usize)}
  {tl : Slice U8} {nf : Usize}

theorem index_ite (ip : Bool) (b : Array Cv 16#usize) (p : Array Cv 8#usize) :
    (if ip = true then Array.index_usize p 0#usize else Array.index_usize b 0#usize) =
      ok (if ip = true then p.val else b.val)[0]! := by
  cases ip
  · simpa using array_index b 0#usize (by simp)
  · simpa using array_index p 0#usize (by simp)

theorem top_ite (ip : Bool) (b : Array Cv 16#usize) (p : Array Cv 8#usize) :
    (if ip = true then core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Cv)) p { «end» := 2#usize }
      else core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Cv)) b { «end» := 2#usize }) =
      ok (sl ((if ip = true then p.val else b.val).take 2)) := by
  cases ip
  · simpa using index_to b 2#usize (by simp)
  · simpa using index_to p 2#usize (by simp)

theorem walk (hch : ChunkSpec) (hp : ParentSpec) (ht : TreeSpec) (hm : Msg m cs tl nf base.val)
    (key0 key1 iv0 : Array U32 4#usize) (hk : key0.val ++ key1.val = key.val) (hiv : iv0.val = IV0)
    (root : Bool) : ∀ (D : Nat) (batch : Array Cv 16#usize) (parent : Array Cv 8#usize)
    (arr : Array Cv 54#usize) (n done : Usize) (st : List Cv), done.val + D = nf.val → Holds arr n st →
    Stk key flags base.val st (m.take (done.val * 1024)) →
    (done.val = nf.val → tl.val.length = 0 → root = true → 2 ≤ st.length) →
    simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4 SI key base flags root () iv0 key0 key1
      cs tl nf batch parent arr n done = ok (V key flags base.val m (rootFlag root)) := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
  intro batch parent arr n done st hD hh hs hr
  by_cases h0 : D = 0
  · exact finish hch hp ht hm key0 key1 iv0 hk hiv root batch parent arr n done st hh
      (by rw [show nf.val = done.val by omega]; exact hs) (by omega) (hr (by omega))
  have hlt : done.val < nf.val := by omega
  have hlen := hm.len
  have hctr := hm.ctr
  have hfull := hm.full
  obtain ⟨rem, i2, p2, i5, al, j, b1, b2, b3, b4, b5, hal, hj, hle, hdvd⟩ := OneShotWalk.batch nf done hlt
  have hpj : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hih : ∀ (batch : Array Cv 16#usize) (parent : Array Cv 8#usize) (arr : Array Cv 54#usize)
      (n done' : Usize) (st : List Cv), done'.val = done.val + 2 ^ j → Holds arr n st →
      Stk key flags base.val st (m.take (done'.val * 1024)) →
      (done'.val = nf.val → tl.val.length = 0 → root = true → 2 ≤ st.length) →
      simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4 SI key base flags root () iv0 key0 key1
        cs tl nf batch parent arr n done' = ok (V key flags base.val m (rootFlag root)) :=
    fun batch parent arr n done' st hd => ih (D - 2 ^ j) (by omega) batch parent arr n done' st (by omega)
  rw [simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable_loop4.eq_1, ite_eq_left (by scalar_tac)]
  simp only [lift, TrailingZeros.usize_eq, b1, b2, b3, b4, b5, is_empty, entire, bind_tc_ok, bind_ok]
  obtain ⟨x, hx, hxv⟩ := counter base done (by omega)
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.pow_zero] at hal
    rw [ite_eq_left (UScalar.eq_of_val_eq (by simpa using hal))]
    have hcl : (cs.val[done.val]!).val.length = 1024 := (cs.val[done.val]!).property
    have hts : (Array.to_slice (cs.val[done.val]!)).val = (cs.val[done.val]!).val := by simp
    have hone := hch.single key (Array.to_slice (cs.val[done.val]!)) x flags false (by rw [hts]; omega)
    have hbig := hm.big
    obtain ⟨done', t, n', v', n2, a1, a2, a3, a4, a5, a6⟩ := advance hp ht hm key0 key1 iv0 hk hiv
      root arr n done al st 0 hh hs (by simpa using hal) hj hle hdvd
      (chunkV key (Array.to_slice (cs.val[done.val]!)).val x flags (rootFlag false))
      (by rw [hts, V_chunk ht key flags _ x _ _ hxv (by omega), hm.chunk _ hlt]; rfl)
      (by
        rintro ⟨-, -, h3, h4⟩
        rw [hm.tail, List.length_drop, ← h3] at h4
        simp at h4; omega) hih
    simp only [slice_index cs done (by omega), hx, hone, TrailingZeros.usize_eq, a1, a2, a3, a4, a5, is_last, bind_tc_ok, bind_ok,
      uncurry_apply_pair]
    exact a6 _ _
  · have hne : al ≠ 1#usize := by
      intro h
      have h2 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [← hal, h] at h2; simp at h2
    rw [ite_eq_right hne]
    have hal16 : al.val ≤ 16 := by
      rw [hal]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hj) (by omega)
    have hcsl := cs.property
    have e1 : (sl (cs.val.drop done.val)).val = cs.val.drop done.val :=
      sl_val _ (by rw [List.length_drop]; omega)
    have ha := index_from cs done (by omega)
    have hb := slice_index_to (sl (cs.val.drop done.val)) al (by rw [e1, List.length_drop]; omega)
    have hc := index_mut_to batch al (by simpa using hal16)
    by_cases hent : root = true ∧ done.val = 0 ∧ 2 ^ j = nf.val ∧ tl.val.length = 0
    · obtain ⟨c1, c2, c3, c4⟩ := hent
      have halnf : al = nf := UScalar.eq_of_val_eq (by omega)
      have hflag : (root && decide (done.val = 0) && decide (al = nf) && decide (tl.val.length = 0)) = true := by
        simp [c1, c2, halnf, c4]
      obtain ⟨d, rfl⟩ : ∃ d, j = 1 + d := ⟨j - 1, by omega⟩
      obtain ⟨x', o, b, p, ip, r1, r2, r3, r4⟩ := hash_batch (key := key) (flags := flags) hch hp ht hm batch parent done al
        2#usize 1 d hal hj hle (by simp)
      have hmm : (m.drop (done.val * 1024)).take (al.val * 1024) = m := by
        have := hm.tail
        rw [c2, halnf, Nat.zero_mul, List.drop_zero]
        apply List.take_of_length_le
        rw [this, List.length_drop] at c4; omega
      rw [hmm, c2, Nat.add_zero] at r4
      have hml : m.length = 2 * 1 * (2 ^ d * 1024) := by
        have := congrArg List.length hmm
        rw [List.length_take, List.length_drop, hal, Nat.pow_add] at this
        rw [hm.tail, List.length_drop, ← c3, Nat.pow_add] at c4
        rw [← c3, Nat.pow_add] at hfull
        omega
      have hwl : (sl ((if ip = true then p.val else b.val).take 2)).val =
          (if ip = true then p.val else b.val).take 2 := sl_val _ (by rw [List.length_take]; scalar_tac)
      have hpl : p.val.length = 8 := p.property
      have hbl : b.val.length = 16 := b.property
      obtain ⟨s, q, t, q1, q2, q3, q4⟩ := pairs (sl ((if ip = true then p.val else b.val).take 2)) 1
        (by rw [hwl, List.length_take]; split <;> omega) (by omega)
      have hq := q4 0 (by omega)
      rw [hwl, take_get _ _ _ (by omega), take_get _ _ _ (by omega)] at hq
      have hone := hp.one key key0 key1 iv0 _ _ _ flags 8#u32 _ hk hiv hq rfl
      have hfit := hm.fit
      have hnode := Row.node ht r4 hml (by omega) hctr 8#u32 0 (by omega)
      have hmt : (m.drop (0 * (2 ^ (d + 1) * 1024))).take (2 ^ (d + 1) * 1024) = m := by
        rw [Nat.zero_mul, List.drop_zero]
        exact List.take_of_length_le (by rw [hml, Nat.pow_succ]; exact Nat.le_of_eq (by ring))
      rw [hmt, Nat.zero_mul, Nat.add_zero] at hnode
      simp only [hflag, ite_true, ha, hb, hc, r1, r2, r3, bind_tc_ok, bind_ok, uncurry_apply_pair, top_ite, q1,
        q2, slice_index q 0#usize (by simp; omega), parent_eq, root_eq]
      refine Eq.trans hone ?_
      rw [hnode, c1]; rfl
    · have hflag : (root && decide (done.val = 0) && decide (al = nf) && decide (tl.val.length = 0)) = false := by
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
        exact hent ⟨c1, c2, by rw [← hal, c3], c4⟩
      obtain ⟨x', o, b, p, ip, r1, r2, r3, r4⟩ := hash_batch (key := key) (flags := flags) hch hp ht hm batch parent done al
        1#usize 0 j (by simpa using hal) (by omega) (by simpa using hle) (by simp)
      obtain ⟨done', t, n', v', n2, a1, a2, a3, a4, a5, a6⟩ := advance hp ht hm key0 key1 iv0 hk hiv
        root arr n done al st j hh hs hal hj hle hdvd ((if ip = true then p.val else b.val)[0]!)
        (by
          rw [r4 0 (by omega), hal, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, List.drop_zero,
            List.take_take, Nat.min_self]) hent hih
      simp only [hflag, Bool.false_eq_true, ite_false, ha, hb, hc, r1, r2, r3, bind_tc_ok, bind_ok,
        uncurry_apply_pair, index_ite, loop_eq, TrailingZeros.usize_eq, a1, a2, a3, a4, a5, is_last]
      exact a6 _ _

/-- The operation that hashes a slice of any length. -/
theorem hash_slice (hch : ChunkSpec) (hp : ParentSpec) (ht : TreeSpec) (key : Key) (s : Slice U8)
    (base : U64) (flags : U32) (root : Bool) (hl : 1024 < s.val.length)
    (hfit : s.val.length + 1024 ≤ Usize.max) (hctr : base.val + s.val.length / 1024 + 1 ≤ U64.max) :
    simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
      SI { key := key, input := s, base_counter := base, flags := flags, is_root := root } () =
      ok (treeV key s.val base flags (rootFlag root)) := by
  unfold simd.HashSliceOp.Insts.Commonware_simdCoreOperationSArrayU832Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
  obtain ⟨cs, tl, h1, h2, h3, h4⟩ := as_chunks 1024#usize (by simp) s
  obtain ⟨i, i0, i1, iv0, key0, key1, k1, k2, k3, k4, k5, k6, k7, k8⟩ := loads key
  have e : (1024#usize).val = 1024 := by simp
  simp only [e] at h2 h3 h4
  have hm : Msg s.val cs tl (Slice.len cs) base.val := by
    have hlc : (Slice.len cs).val = s.val.length / 1024 := by simp [h2]
    refine ⟨by simp, ?_, ?_, ?_, ?_, hl, hfit, hctr⟩
    · intro i hi; exact h4 i (by omega)
    · rw [hlc]; exact h3
    · rw [hlc]; omega
    · rw [hlc]; omega
  have hz : Slice.len s > 1024#usize := by simp; exact hl
  simp only [lanes, bind_tc_ok, bind_ok]
  rw [ite_eq_right (by scalar_tac)]
  rw [ite_eq_right (by simp [global_simps])]
  simp only [k1, k2, k3, k4, k5, k6, h1, bind_tc_ok, bind_ok, uncurry_apply_pair]
  have := walk (key := key) (flags := flags) hch hp ht hm key0 key1 iv0 k8 k7 root _
    (Array.repeat 16#usize (Array.repeat 32#usize 0#u8)) (Array.repeat 8#usize (Array.repeat 32#usize 0#u8))
    (Array.repeat 54#usize (Array.repeat 32#usize 0#u8)) 0#usize 0#usize [] (by simp; rfl)
    ⟨by simp, by simp⟩ (by simp [Stk]) (by
      intro h
      have := hm.lt
      rw [← h] at this; simp at this; omega)
  rw [this, V, ← eq_u64 (x := base) rfl]

end Blake3.OneShotLoop
