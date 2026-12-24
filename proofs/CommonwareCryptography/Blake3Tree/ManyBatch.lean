import CommonwareCryptography.Blake3Tree.ManyWalk
import CommonwareCryptography.Blake3Tree.ManyPlain

/-! # What one batch of hash_many returns

The closure that each worker runs returns the digests of the whole messages of its item and the
nodes of at most two fragments, as in `Ret`. Checked; nothing here is trusted. -/

namespace Blake3Tree.Many
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result
open commonware_cryptography
open Aeneas.Std.core.iter.traits.iterator (Iterator)

theorem lt_usize (a b : Usize) :
    core.cmp.PartialOrdUsize.lt a b = ok (decide (a.val < b.val)) := by
  simp [core.cmp.PartialOrdUsize, liftFun2, UScalar.lt_equiv, core.cmp.impls.PartialOrdUsize.lt]

theorem is_empty_range (r : Rng) :
    core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize r =
      ok (decide ¬ (r.start.val < r.end.val)) := by
  unfold core.ops.range.Range.is_empty
  rw [lt_usize]
  simp

theorem fragment (hH : HashRange) (s : Slice Msg)
    (rs re i b : Usize) (h : i.val < s.val.length) (hb : b.val ≤ re.val)
    (h1 : rs.val - b.val < re.val - b.val) (h2 : rs.val - b.val < full s.val[i.val])
    (h3 : rs.val - b.val ≠ 0 ∨ re.val - b.val < full s.val[i.val]) :
    ∃ o v, blake3.tree.hash_many.closure.closure_1.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeTupleUsizeOptionUsizeIntoIterPairUsizeArrayU832Global.call
      Ref AsRef KernB CutsB (s, rs, re) (i, b) = ok (i, o, v) ∧
      (re.val - b.val < full s.val[i.val] → o = none ∧
        Tiles s.val[i.val].val (rs.val - b.val) (re.val - b.val) (alloc.vec.Vec.val v)) ∧
      (full s.val[i.val] ≤ re.val - b.val → ∃ c, o = some c ∧ c.val = chunks s.val[i.val].val ∧
        Tiles s.val[i.val].val (rs.val - b.val) (chunks s.val[i.val].val) (alloc.vec.Vec.val v)) := by
  unfold blake3.tree.hash_many.closure.closure_1.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeTupleUsizeOptionUsizeIntoIterPairUsizeArrayU832Global.call
  generalize hm : s.val[i.val] = m at *
  have hl : (Slice.len (alloc.vec.Vec.deref m)).val = m.val.length := by simp [deref_val]
  obtain ⟨q, hq, hqv⟩ := eq_of_spec (Usize.div_spec (Slice.len (alloc.vec.Vec.deref m))
    (y := 1024#usize) (by simp))
  have hqv : q.val = full m := by rw [hqv, hl]; rfl
  obtain ⟨d, hd, hdv⟩ := eq_of_spec (Usize.sub_spec (x := re) (y := b) (by omega))
  have hdv : d.val = re.val - b.val := by omega
  have hst := core.num.Usize.saturating_sub_val_spec rs b
  obtain ⟨c, hc, hcv⟩ := eq_of_spec (core.num.Usize.div_ceil.spec
    (Slice.len (alloc.vec.Vec.deref m)) 1024#usize (by simp))
  have hcv : c.val = chunks m.val := by
    rw [hcv, hl, Nat.ceilDiv_eq_add_pred_div]; simp [chunks]
  have hmin : (core.cmp.impls.OrdUsize.min d q).val = min d.val q.val := by
    unfold core.cmp.impls.OrdUsize.min
    split
    · rename_i h; rw [UScalar.lt_equiv] at h; omega
    · rename_i h; rw [UScalar.lt_equiv] at h; omega
  generalize hmin' : core.cmp.impls.OrdUsize.min d q = st at hmin
  generalize hst' : core.num.Usize.saturating_sub rs b = sa at hst
  have hf : full m = (alloc.vec.Vec.deref m).val.length / 1024 := by rw [deref_val]; rfl
  obtain ⟨v, hv, ht⟩ := hH (alloc.vec.Vec.deref m) ⟨sa, st⟩ (by simp only; omega)
    (by simp only; omega) (by simp only; omega)
  simp only [deref_val] at ht
  have hin : ∃ v' : alloc.vec.into_iter.IntoIter Node, alloc.vec.Vec.val v' = v.val ∧
      ∀ e, blake3.tree.Input.hash Ref
        { parts := Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref m]), base := 0#usize }
        ⟨sa, st⟩ e = ok v' := by
    refine ⟨v, rfl, fun e => ?_⟩
    unfold blake3.tree.Input.hash
    rw [index_slice _ _ (by simp [Array.to_slice])]
    simp only [bind_tc_ok, bind_ok]
    have : (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref m])).val[0#usize.val]'(by simp [Array.to_slice])
      = alloc.vec.Vec.deref m := by simp [Array.to_slice]
    rw [this, hv]
    simp only [bind_tc_ok, bind_ok, alloc.vec.IntoIteratorVec.into_iter]
  obtain ⟨v', hv', hin⟩ := hin
  rw [← hv'] at ht
  clear hv hv'
  simp only [index_slice s i h, hm, as_ref_eq, chunk_len, hq, hd, lift, bind_tc_ok, bind_ok, uncurry_apply_pair, hmin', hst', hin,
    core.bool.Bool.then,
    blake3.tree.hash_many.closure.closure_1.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once, hc]
  by_cases hcase : re.val - b.val < full m
  · have hne : st ≠ q := by intro h; rw [h] at hmin; omega
    refine ⟨none, v', by simp [hne], fun _ => ⟨rfl, ?_⟩, fun h => by omega⟩
    have he : st.val = re.val - b.val := by omega
    rw [show tileEnd m.val st.val = st.val by
      unfold tileEnd; rw [ite_eq_right (by change st.val ≠ full m; omega)], he, hst] at ht
    exact ht
  · have he : st = q := UScalar.eq_of_val_eq (by omega)
    refine ⟨some c, v', by simp [he], fun h => by omega, fun _ => ⟨c, rfl, hcv, ?_⟩⟩
    rw [show tileEnd m.val st.val = chunks m.val by
      unfold tileEnd; rw [ite_eq_left (by change st.val = full m; omega)], hst] at ht
    exact ht

theorem digs_slice (l : List Msg) (a b : Nat) : digs (l.slice a b) = (digs l).slice a b := by
  simp [digs, List.slice, List.map_take, List.map_drop]

theorem digs_length (l : List Msg) : (digs l).length = l.length := by simp [digs]

theorem batch (hT : HashTotal) (hH : HashRange) (s : Slice Msg) (t : Kern)
    (r w : Rng) (b b' : Usize) (hat : At s.val w.start.val r.start.val)
    (hr : r.start.val < r.end.val) (hre : r.end.val ≤ base s.val s.val.length)
    (hw : w.start.val ≤ w.end.val) (hb : b.val = base s.val w.start.val)
    (hb' : b'.val = base s.val w.end.val) (hat' : At s.val w.end.val r.end.val) :
    ∃ y, blake3.tree.hash_many.closure.closure_1.Insts.CoreOpsFunctionFnTupleTupleRangeUsizeRangeUsizeUsizeUsizeTupleRangeUsizeVecDigestVecTupleUsizeOptionUsizeIntoIterPairUsizeArrayU832Global.call
      Ref AsRef KernB CutsB (s, t)
      (r, w, b, b') = ok y ∧ Ret s.val (r, w, b, b') y := by
  unfold blake3.tree.hash_many.closure.closure_1.Insts.CoreOpsFunctionFnTupleTupleRangeUsizeRangeUsizeUsizeUsizeTupleRangeUsizeVecDigestVecTupleUsizeOptionUsizeIntoIterPairUsizeArrayU832Global.call
  simp only [is_empty_range, bind_tc_ok, bind_ok, uncurry_apply_pair]
  have hs := s.property
  -- the fragment of the first message
  have e1 : ∃ (w' : Rng) (p1 : alloc.vec.Vec Part),
      (if (decide ¬ (w.start.val < w.end.val)) = true then
        (ok (w, alloc.vec.Vec.new Part) : Result (Rng × alloc.vec.Vec Part))
       else if b < r.start then do
        let t1 ← blake3.tree.hash_many.closure.closure_1.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeTupleUsizeOptionUsizeIntoIterPairUsizeArrayU832Global.call
          Ref AsRef KernB CutsB (s, r.start, r.end) (w.start, b)
        let parts1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Part) t1
        let i ← w.start + 1#usize
        ok ({ w with start := i }, parts1)
       else ok (w, alloc.vec.Vec.new Part)) = ok (w', p1) ∧
      First s.val r w b w' p1.val ∧ w'.end = w.end ∧ w'.start.val ≤ w'.end.val ∧
      p1.val.length ≤ 1 := by
    by_cases h1 : w.start.val < w.end.val
    · rw [ite_eq_right (by simp [h1])]
      by_cases h2 : b.val < r.start.val
      · rw [ite_eq_left (by rw [UScalar.lt_equiv]; exact h2)]
        have hlt := hat.lt (by omega) (by omega)
        have hin := hat.inside (by omega)
        have hun := hat.units (by omega) (by omega)
        have hmo := base_mono s.val (i := w.start.val + 1) (j := w.end.val) (by omega)
        have hle := hat'.base_le
        obtain ⟨o, v, hf, -, hv⟩ := fragment hH s r.start r.end w.start b hlt
          (by omega) (by omega) (by omega) (by omega)
        obtain ⟨c, rfl, hcv, htl⟩ := hv (by omega)
        obtain ⟨p, hp, hpv⟩ := push_ok (alloc.vec.Vec.new Part) (w.start, some c, v)
          (by simp; scalar_tac)
        obtain ⟨j, hj, hjv⟩ := usize_succ w.start (by omega)
        refine ⟨⟨j, w.end⟩, p, by simp only [hf, hp, hj, bind_tc_ok, bind_ok], ?_, rfl,
          by simp only; omega, by simp [hpv]⟩
        unfold First
        rw [ite_eq_left ⟨h1, h2⟩]
        exact ⟨hlt, c, v, hjv, by simp [hpv]; rfl, hcv, htl, by omega⟩
      · rw [ite_eq_right (by rw [UScalar.lt_equiv]; exact h2)]
        refine ⟨w, _, rfl, ?_, rfl, hw, by simp⟩
        unfold First
        rw [ite_eq_right (by omega)]; simp
    · rw [ite_eq_left (by simp [h1])]
      refine ⟨w, _, rfl, ?_, rfl, hw, by simp⟩
      unfold First
      rw [ite_eq_right (by omega)]; simp
  obtain ⟨w', p1, he1, hF, hwe, hwl, hp1⟩ := e1
  -- the fragment of the last message
  have e2 : ∃ (p : alloc.vec.Vec Part) (p2 : List Part),
      (if b' < r.end then do
        let t1 ← blake3.tree.hash_many.closure.closure_1.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeTupleUsizeOptionUsizeIntoIterPairUsizeArrayU832Global.call
          Ref AsRef KernB CutsB (s, r.start, r.end) (w'.end, b')
        let parts2 ← alloc.vec.Vec.push p1 t1
        ok (w', parts2)
       else (ok (w', p1) : Result (Rng × alloc.vec.Vec Part))) = ok (w', p) ∧
      p.val = p1.val ++ p2 ∧ Last s.val r w b' p2 := by
    by_cases h2 : b'.val < r.end.val
    · rw [ite_eq_left (by rw [UScalar.lt_equiv]; exact h2)]
      have hlt := hat'.lt (by omega) (by omega)
      have hin := hat'.inside (by omega)
      have hun := hat'.units (by omega) (by omega)
      obtain ⟨o, v, hf, hv, -⟩ := fragment hH s r.start r.end w.end b' hlt
        (by omega) (by omega) (by omega) (by omega)
      obtain ⟨rfl, htl⟩ := hv (by omega)
      obtain ⟨p, hp, hpv⟩ := push_ok p1 (w.end, none, v) (by scalar_tac)
      refine ⟨p, [(w.end, none, v)], by simp only [hwe, hf, hp, bind_tc_ok, bind_ok], hpv, ?_⟩
      unfold Last
      rw [ite_eq_left h2]
      exact ⟨hlt, v, rfl, htl⟩
    · rw [ite_eq_right (by rw [UScalar.lt_equiv]; exact h2)]
      refine ⟨p1, [], rfl, by simp, ?_⟩
      unfold Last
      rw [ite_eq_right h2]
  obtain ⟨p, p2, he2, hp, hL⟩ := e2
  have hwn : w'.end.val ≤ s.val.length := by rw [hwe]; exact hat'.le
  erw [he1]
  simp only [bind_tc_ok, bind_ok, uncurry_apply_pair]
  erw [he2]
  simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, is_empty_range]
  by_cases h3 : w'.start.val < w'.end.val
  · rw [ite_eq_right (by simp [h3])]
    obtain ⟨u, hu, huv, -⟩ := eq_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec w' s
        (by rw [UScalar.le_equiv]; exact hwl) (by simpa using hwn))
    obtain ⟨d, hd, hdv⟩ := hash_whole hT u
    refine ⟨(w', d, p), ?_, p1.val, p2, hp, by rw [hwe], hwl, by rw [hdv, huv, digs_slice], hF, hL⟩
    simp only [core.ops.range.Range.Insts.CoreCloneClone.clone, core.clone.CloneUsize, bind_tc_ok,
      bind_ok, core.slice.index.Slice.index, hu,
      P.Insts.CoreOpsFunctionFnTupleShared0SliceVecU8VecDigest.call]
    erw [hd]
    simp only [bind_tc_ok, bind_ok]
  · rw [ite_eq_left (by simp [h3])]
    refine ⟨_, rfl, p1.val, p2, hp, by rw [hwe], hwl, ?_, hF, hL⟩
    simp only [List.slice, show w'.end.val - w'.start.val = 0 by omega]
    simp

end Blake3Tree.Many

