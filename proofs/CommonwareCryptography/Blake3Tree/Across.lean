import CommonwareCryptography.Blake3Tree.Nodes
import CommonwareCryptography.Blake3Tree.Cuts

/-! # `hash_across` computes BLAKE3 for every choice of cuts

Production's `hash_across` hashes the whole message when the strategy does not split it. Otherwise
each batch returns the nodes that tile its range, and `reduce` joins them to the digest.
Checked; nothing here is trusted. -/

set_option maxRecDepth 8192

namespace Blake3Tree.TreeAcross
open Aeneas Aeneas.Std Result
open commonware_cryptography commonware_cryptography.blake3.tree.formal.environment
open Aeneas.Std.core.iter.traits.iterator (Iterator IteratorVecIntoIter)

noncomputable abbrev CutsI := backend.Cuts.Insts.Commonware_parallelStrategy
abbrev Rng := core.ops.range.Range Usize
abbrev Nodes := alloc.vec.into_iter.IntoIter Node

instance : Inhabited Nodes := ⟨alloc.vec.Vec.new Node⟩

theorem chain_mem {a b : Nat} {l : List Rng} (h : Chain a b l) :
    ∀ r ∈ l, a ≤ r.start.val ∧ r.start.val < r.end.val ∧ r.end.val ≤ b := by
  induction h with
  | nil => simp
  | cons r b l h1 h2 _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨Nat.le_refl _, h1, h2⟩
    · obtain ⟨h3, h4⟩ := ih x hx
      exact ⟨by omega, h4⟩

/-- No range of at least two is the whole. -/
theorem chain_proper {b : Nat} {l : List Rng} (h : Chain 0 b l) (hl : 2 ≤ l.length) :
    ∀ r ∈ l, r.start.val ≠ 0 ∨ r.end.val ≠ b := by
  generalize ha : 0 = a at h
  cases h with
  | nil => simp at hl
  | cons r b l h1 h2 h3 =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have := h3.length_le
      simp only [List.length_cons] at hl
      omega
    · obtain ⟨h4, -⟩ := chain_mem h3 x hx
      omega

theorem chain_nil {a b : Nat} (h : Chain a b []) : a = b := by
  cases h; rfl

theorem chain_cons {a b : Nat} {r : Rng} {l : List Rng} (h : Chain a b (r :: l)) :
    r.start.val < b := by
  have := chain_mem h r (by simp)
  omega

/-- The nodes of a range. -/
noncomputable def nodes (s : Slice U8) (r : Rng) : Nodes := valOf (harness.hash_range Ref s r)

theorem nodes_tile (s : Slice U8) (a : Nat) (l : List Rng) (hl : l ≠ [])
    (hc : Chain a (s.val.length / 1024) l)
    (h : ∀ r ∈ l, Tiles s.val r.start.val (tileEnd s.val r.end.val) (alloc.vec.Vec.val (nodes s r))) :
    Tiles s.val a (chunks s.val) (l.flatMap fun r => alloc.vec.Vec.val (nodes s r)) := by
  generalize hb : s.val.length / 1024 = b at hc
  induction hc with
  | nil => simp at hl
  | cons r b l h1 h2 h3 ih =>
    rw [List.flatMap_cons]
    have ht := h r (by simp)
    rcases l with _ | ⟨r', l'⟩
    · have := chain_nil h3
      rw [tileEnd, ite_eq_left (by omega)] at ht
      simpa using ht
    · have h4 := chain_cons h3
      have h5 := (chain_mem h3 r' (by simp)).1
      rw [tileEnd, ite_eq_right (by omega)] at ht
      exact ht.append (ih (by simp) (fun x hx => h x (by simp [hx])) hb)

theorem hash_eq (s : Slice U8) (parts : Slice (Slice U8)) (hp : parts.val = [s]) :
    Slice.index_usize parts 0#usize = ok s ∧
    Ref.HasherSelfDigestInst.hash parts = ok (hashV s.val) := by
  obtain ⟨x, hx, hx'⟩ := of_spec (Slice.index_usize_spec parts 0#usize (by simp [hp]))
  have : x = s := by rw [hx']; simp [hp]
  rw [this] at hx
  refine ⟨hx, ?_⟩
  show backend.Reference.Insts.Commonware_cryptographyHasherDigest.hash parts = _
  unfold backend.Reference.Insts.Commonware_cryptographyHasherDigest.hash
  rw [hx, bind_ok, hashTotal, bind_ok]

/-! ## The batches -/

/-- The closure that locates a batch. -/
theorem locate (s : Slice U8)
    (i : blake3.tree.Input) (r : Rng) (h : r.start.val * 1024 ≤ s.val.length) :
    (blake3.tree.hash_across.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizePairInputRangeUsize
      Ref CutsI).call_mut i r = ok ((i, r), i) := by
  obtain ⟨o, ho, -⟩ := of_spec (Usize.mul_spec (x := r.start) (y := 1024#usize)
    (Nat.le_trans h (TreeModel.sl_len_le s)))
  show blake3.tree.hash_across.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizePairInputRangeUsize.call_mut
    Ref CutsI _ _ = _
  unfold blake3.tree.hash_across.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizePairInputRangeUsize.call_mut
  simp only [chunk_len, bind_ok, ho, blake3.tree.Input.seek]

/-- The closure that hashes a batch. -/
theorem hash_batch (s : Slice U8) (parts : Slice (Slice U8)) (hp : parts.val = [s]) (len : Usize)
    (r : Rng) (h : harness.hash_range Ref s r = ok (nodes s r)) :
    (blake3.tree.hash_across.closure.closure_1.Insts.CoreOpsFunctionFnTuplePairInputRangeUsizeIntoIterPairUsizeArrayU832Global
      Ref CutsI).FnMutInst.call_mut len ({ parts, base := 0#usize }, r) =
      ok (nodes s r, len) := by
  have e : blake3.tree.Input.hash Ref { parts, base := 0#usize } r len = ok (nodes s r) := by
    unfold blake3.tree.Input.hash
    simp only [(hash_eq s parts hp).1, bind_ok, h, alloc.vec.IntoIteratorVec.into_iter]
    exact bind_ok _ _
  show blake3.tree.hash_across.closure.closure_1.Insts.CoreOpsFunctionFnMutTuplePairInputRangeUsizeIntoIterPairUsizeArrayU832Global.call_mut
    _ _ _ _ = _
  unfold blake3.tree.hash_across.closure.closure_1.Insts.CoreOpsFunctionFnMutTuplePairInputRangeUsizeIntoIterPairUsizeArrayU832Global.call_mut
    blake3.tree.hash_across.closure.closure_1.Insts.CoreOpsFunctionFnTuplePairInputRangeUsizeIntoIterPairUsizeArrayU832Global.call
  exact (congrArg (fun x => Std.bind x fun ii => ok (ii, len)) e).trans (bind_ok _ _)

theorem batches (s : Slice U8)
    (parts : Slice (Slice U8)) (hp : parts.val = [s]) (len : Usize) (cuts : backend.Cuts)
    (rs : alloc.vec.Vec Rng) (h2 : 2 ≤ rs.val.length)
    (hs : ∀ r ∈ rs.val, r.start.val * 1024 ≤ s.val.length)
    (hn : ∀ r ∈ rs.val, harness.hash_range Ref s r = ok (nodes s r)) :
    ∃ v : alloc.vec.Vec Nodes,
      commonware_parallel.Batches.map_collect_vec
        backend.Cuts.Insts.Commonware_parallelStrategy
        (core.iter.traits.collect.IntoIterator.Blanket
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (IteratorVecIntoIter (core.ops.range.Range Std.Usize))
        (blake3.tree.hash_across.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizePairInputRangeUsize
        Ref CutsI)))
        (blake3.tree.hash_across.closure.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeUsizeMapIntoIterRangeUsizeGlobalclosure
        Ref CutsI)
        (blake3.tree.hash_across.closure.closure_1.Insts.CoreOpsFunctionFnTuplePairInputRangeUsizeIntoIterPairUsizeArrayU832Global
        Ref CutsI) { strategy := cuts, ranges := rs } { parts, base := 0#usize } len = ok v ∧
      v.val = rs.val.map (nodes s) := by
  have y := ((Iterator.Yields.vecIntoIter rs).map
    (fInst := blake3.tree.hash_across.closure.closure.closure.Insts.CoreOpsFunctionFnMutTupleRangeUsizePairInputRangeUsize
        Ref CutsI) { parts, base := 0#usize }
      (fun r => (({ parts, base := 0#usize } : blake3.tree.Input), r))
      (fun r hr => locate s _ r (hs r hr))).map
    (fInst := (blake3.tree.hash_across.closure.closure_1.Insts.CoreOpsFunctionFnTuplePairInputRangeUsizeIntoIterPairUsizeArrayU832Global
      Ref CutsI).FnMutInst) len (fun x => nodes s x.2) (by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact hash_batch s parts hp len r (hn r hr))
  obtain ⟨v, hv, hv'⟩ := of_spec (y.collect (by simp))
  refine ⟨v, ?_, by rw [hv']; simp⟩
  have hw : ¬ alloc.vec.Vec.len rs = 1#usize := by
    intro h
    have : (alloc.vec.Vec.len rs).val = 1 := by rw [h]; rfl
    simp at this
    omega
  unfold commonware_parallel.Batches.map_collect_vec commonware_parallel.Batches.is_whole
  simp only [hw, decide_false, bind_ok, Bool.false_eq_true, ite_false]
  have e : blake3.tree.hash_across.closure.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeUsizeMapIntoIterRangeUsizeGlobalclosure.call_once
      Ref CutsI { parts, base := 0#usize } rs =
      ok ⟨rs, { parts, base := 0#usize }⟩ := by
    unfold blake3.tree.hash_across.closure.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeUsizeMapIntoIterRangeUsizeGlobalclosure.call_once
    simp only [alloc.vec.IntoIteratorVec.into_iter, Iterator.map.default_eq]
    exact bind_ok _ _
  rw [e, bind_ok]
  show backend.Cuts.Insts.Commonware_parallelStrategy.map_collect_vec _ _ _ _ _ = _
  unfold backend.Cuts.Insts.Commonware_parallelStrategy.map_collect_vec
    commonware_parallel.Sequential.Insts.Commonware_parallelStrategy.map_collect_vec
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok, Iterator.map.default_eq]
  exact hv

/-- The closure that runs on the batches. -/
theorem run (s : Slice U8)
    (parts : Slice (Slice U8)) (hp : parts.val = [s]) (len : Usize) (hlen : len.val = s.val.length)
    (hfull : 0 < s.val.length / 1024) (cuts : backend.Cuts)
    (rs : alloc.vec.Vec Rng) (hc : Chain 0 (s.val.length / 1024) rs.val) :
    blake3.tree.hash_across.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesDigest.call_once Ref
      backend.Cuts.Insts.Commonware_parallelStrategy (parts, len)
      { strategy := cuts, ranges := rs } = ok (hashV s.val) := by
  have hsm := TreeModel.sl_len_le s
  unfold blake3.tree.hash_across.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesDigest.call_once
  by_cases hw : alloc.vec.Vec.len rs = 1#usize
  · simp only [commonware_parallel.Batches.is_whole, hw, decide_true, bind_ok, ite_true]
    exact (hash_eq s parts hp).2
  have h2 : 2 ≤ rs.val.length := by
    have h0 : rs.val.length ≠ 0 := by
      intro h
      rw [List.length_eq_zero_iff.1 h] at hc
      have := chain_nil hc
      omega
    have h1 : rs.val.length ≠ 1 := fun h => hw (UScalar.eq_of_val_eq (by simpa using h))
    omega
  have hm := chain_mem hc
  have hr : ∀ r ∈ rs.val, harness.hash_range Ref s r = ok (nodes s r) ∧
      Tiles s.val r.start.val (tileEnd s.val r.end.val) (alloc.vec.Vec.val (nodes s r)) := by
    intro r hr
    obtain ⟨-, h4, h5⟩ := hm r hr
    obtain ⟨v, hv, ht⟩ := hashRange s r h4 h5 (chain_proper hc h2 r hr)
    have : nodes s r = v := by unfold nodes; rw [hv]; exact valOf_ok (α := Nodes) v
    rw [this]
    exact ⟨hv, ht⟩
  obtain ⟨v, hv, hv'⟩ := batches s parts hp len cuts rs h2
    (fun r hr => by have := hm r hr; omega) (fun r h => (hr r h).1)
  have ht := nodes_tile s 0 rs.val (by intro h; simp [h] at h2) hc (fun r h => (hr r h).2)
  have y0 := TreeCuts.flatten (IteratorVecIntoIter Nodes)
    (core.iter.traits.collect.IntoIterator.Blanket (IteratorVecIntoIter Node))
    (IteratorVecIntoIter Node) (Iterator.Yields.vecIntoIter v) (fun x => alloc.vec.Vec.val x)
    (fun x _ => ⟨x, rfl, Iterator.Yields.vecIntoIter x⟩)
  have hl : (alloc.vec.Vec.val v).flatMap (fun x => alloc.vec.Vec.val x) =
      rs.val.flatMap fun r => alloc.vec.Vec.val (nodes s r) := by
    rw [hv']
    exact List.flatMap_map ..
  have hlong : 2 ≤ (rs.val.flatMap fun r => alloc.vec.Vec.val (nodes s r)).length := by
    refine Nat.le_trans h2 ?_
    have : ∀ l : List Rng, (∀ r ∈ l, alloc.vec.Vec.val (nodes s r) ≠ []) →
        l.length ≤ (l.flatMap fun r => alloc.vec.Vec.val (nodes s r)).length := by
      intro l
      induction l with
      | nil => simp
      | cons r l ih =>
        intro h
        have h1 := List.length_pos_iff.2 (h r (by simp))
        have h2 := ih fun x hx => h x (by simp [hx])
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        omega
    refine this _ fun r h => (hr r h).2.ne_nil ?_
    have := hm r h
    unfold tileEnd chunks
    split <;> omega
  obtain ⟨n, hn, hn1, hn2⟩ := of_spec (core.num.Usize.div_ceil.spec_bounds len 1024#usize (by simp))
  have hn' : n.val = chunks s.val := by
    have h1 : (1024#usize : Usize).val = 1024 := rfl
    rw [h1, hlen] at hn1 hn2
    unfold chunks; omega
  have y := (congrArg (Iterator.Yields (TreeCuts.flat (IteratorVecIntoIter Nodes)
    (core.iter.traits.collect.IntoIterator.Blanket (IteratorVecIntoIter Node))
    (IteratorVecIntoIter Node)) ⟨some v, none⟩) hl).mp y0
  obtain ⟨p', hred, -⟩ := reduce_eq _ _ _ s.val n (.none _ _ y) ht hlong hsm hn'
  have hwf : commonware_parallel.Batches.is_whole CutsI
      ({ strategy := cuts, ranges := rs } : commonware_parallel.Batches backend.Cuts) = ok false := by
    simp only [commonware_parallel.Batches.is_whole, hw, decide_false]
  refine (congrArg (fun x => Std.bind x _) hwf).trans ((bind_ok _ _).trans ?_)
  rw [ite_eq_right (by decide)]
  refine (congrArg (fun x => Std.bind x _) hv).trans ((bind_ok _ _).trans ?_)
  simp only [alloc.vec.IntoIteratorVec.into_iter, bind_ok,
    core.iter.traits.iterator.Iterator.flatten.default,
    core.iter.adapters.flatten.Flatten.new, core.iter.traits.iterator.Iterator.peekable.default,
    core.iter.adapters.peekable.Peekable.new, chunk_len, hn]
  refine (bind_ok _ _).trans ?_
  exact (congrArg (fun x => Std.bind x _) hred).trans (bind_ok _ _)

theorem hash_across (s : Slice U8)
    (parts : Slice (Slice U8)) (hp : parts.val = [s]) (cuts : backend.Cuts) :
    blake3.tree.hash_across Ref backend.Cuts.Insts.Commonware_parallelStrategy parts cuts =
      ok (hashV s.val) := by
  obtain ⟨h1, h2⟩ := hash_eq s parts hp
  have hl : (Slice.len s).val = s.val.length := by simp
  unfold blake3.tree.hash_across
  simp only [h1, chunk_len, bind_ok]
  by_cases h : Slice.len s ≤ 1024#usize
  · rw [ite_eq_left h]
    exact h2
  · rw [ite_eq_right h]
    have h' : 1024 < s.val.length := by scalar_tac
    obtain ⟨f, hf, hf'⟩ := of_spec (Usize.div_spec (Slice.len s) (y := 1024#usize) (by simp))
    have hf' : f.val = s.val.length / 1024 := by rw [hf', hl]; rfl
    have hfull : 0 < s.val.length / 1024 := by omega
    obtain ⟨c, hc, -⟩ := of_spec (core.num.Usize.div_ceil.spec_bounds (Slice.len s) f (by omega))
    obtain ⟨rs, hrs, hch⟩ := TreeCuts.ranges cuts f (by omega)
    simp only [hf, hc, bind_ok]
    show backend.Cuts.Insts.Commonware_parallelStrategy.run_batches _ _ _ _ _ _ = _
    unfold backend.Cuts.Insts.Commonware_parallelStrategy.run_batches
    simp only [hrs, bind_ok, commonware_parallel.Batches.from_ranges]
    exact run s parts hp _ hl hfull cuts rs (hf' ▸ hch)

theorem clone (v : alloc.vec.Vec Usize) :
    ∃ w, alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok w := by
  obtain ⟨w, hw, -⟩ := of_spec (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice)
    (by intro x _; rfl))
  exact ⟨{ slice := w }, by unfold alloc.vec.CloneVec.clone; simp only [hw, bind_tc_ok]⟩

end Blake3Tree.TreeAcross

namespace Blake3Tree
open Aeneas Aeneas.Std Result
open commonware_cryptography
open TreeAcross

/-- **Splitting one message does not change its digest**, for every message and every cuts. -/
theorem hash_across_is_blake3_true :
    ∀ input, blake3.tree.formal.claims.hash_across_is_blake3 input = ok true := by
  intro input
  obtain ⟨v, hv⟩ := clone input.cuts
  unfold blake3.tree.formal.claims.hash_across_is_blake3
  simp only [hv, lift, bind_ok]
  rw [hash_across (alloc.vec.Vec.deref input.message) _ (by simp [Array.to_slice, Array.make]),
    bind_ok, hashTotal, bind_ok]
  exact TreeCuts.same _

end Blake3Tree
