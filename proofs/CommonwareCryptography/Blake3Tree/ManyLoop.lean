import CommonwareCryptography.Blake3Tree.ManyJoin

/-! # The loop over the batches of hash_many

Checked; nothing here is trusted. -/

namespace Blake3Tree.Many
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result
open commonware_cryptography

abbrev OutIter := alloc.vec.into_iter.IntoIter Out

noncomputable abbrev outerLoop (it : OutIter) (out : alloc.vec.Vec blake3.Digest)
    (nodes : alloc.vec.Vec Node) :=
  blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once_loop0
    Ref it out nodes

/-- The state of the loop after the units before `s`, the walk standing at message `i`: the digests
of the messages before `i` are right, and `nodes` covers message `i` up to `s`. -/
structure State (ms : List Msg) (i s : Nat) (out : List Cv) (nodes : List Node) : Prop where
  len : out.length = ms.length
  right : ∀ k, k < i → out[k]? = (digs ms)[k]?
  tiles : ∀ h : i < ms.length, Tiles ms[i].val 0 (s - base ms i) nodes
  empty : base ms i = s → nodes = []

theorem digs_get (ms : List Msg) (i : Nat) (h : i < ms.length) :
    (digs ms)[i]? = some (hashV ms[i].val) := by simp [digs, h]

theorem digs_len (l : List Msg) : (digs l).length = l.length := by simp [digs]

theorem chunks_le (m : Msg) : chunks m.val ≤ Usize.max := by
  have := m.property
  unfold chunks
  have : 1023 < Usize.max := by scalar_tac
  omega

theorem full_le_chunks (m : Msg) : full m ≤ chunks m.val := by unfold full chunks; omega

/-- The first fragment of a batch ends the message that the batches before it left incomplete. -/
theorem first_step (hR : Reduce) (ms : List Msg) (r w : Rng) (b b' : Usize) (w' : Rng)
    (p1 p2 : List Part) (it : PartIter) (out : alloc.vec.Vec blake3.Digest)
    (nodes : alloc.vec.Vec Node) (o0 : List Cv)
    (hS : State ms w.start.val r.start.val o0 nodes.val)
    (hat : At ms w.start.val r.start.val)
    (hr : r.start.val < r.end.val) (_hre : r.end.val ≤ base ms ms.length)
    (hw : w.start.val ≤ w.end.val) (hb : b.val = base ms w.start.val)
    (hb' : b'.val = base ms w.end.val) (hat' : At ms w.end.val r.end.val)
    (hit : alloc.vec.Vec.val it = p1 ++ p2) (hF : First ms r w b w' p1) (hwe : w'.end = w.end)
    (hol : out.val.length = ms.length)
    (ho : ∀ k, out.val[k]? = if w'.start.val ≤ k ∧ k < w'.end.val then (digs ms)[k]? else o0[k]?) :
    ∃ (it' : PartIter) (out' : alloc.vec.Vec blake3.Digest) (nodes' : alloc.vec.Vec Node),
      innerLoop it out nodes = innerLoop it' out' nodes' ∧ alloc.vec.Vec.val it' = p2 ∧
      out'.val.length = ms.length ∧ (∀ k, k < w.end.val → out'.val[k]? = (digs ms)[k]?) ∧
      (∀ h : w.end.val < ms.length, Tiles ms[w.end.val].val 0 (r.start.val - b'.val) nodes'.val) ∧
      (b'.val = r.end.val → nodes'.val = []) := by
  have hmo := base_mono ms hw
  have hle := hat.base_le
  unfold First at hF
  by_cases h1 : w.start.val < w.end.val ∧ b.val < r.start.val
  · rw [ite_eq_left h1] at hF
    obtain ⟨h, c, v, hws, rfl, hc, ht, hlt⟩ := hF
    have hin := hat.inside (by omega)
    have hmo' := base_mono ms (i := w.start.val + 1) (j := w.end.val) (by omega)
    have h2 := hS.tiles h
    rw [← hb] at h2
    have h3 := h2.append ht
    have h4 := h3.length_le
    have h5 := chunks_le ms[w.start.val]
    have h6 := full_le_chunks ms[w.start.val]
    have h7 := List.length_pos_of_ne_nil (h2.ne_nil (by omega))
    have h8 := List.length_pos_of_ne_nil (ht.ne_nil (by omega))
    rw [List.length_append] at h4
    obtain ⟨it', out', nodes', h9, h10, h11, h12⟩ := inner_some hR it out nodes w.start c v p2
      ms[w.start.val] hit (by omega) (by omega) hc h3
      (by rw [List.length_append]; omega)
    refine ⟨it', out', nodes', h12, h9, by rw [h11, List.length_set, hol], ?_, ?_, fun _ => h10⟩
    · intro k hk
      rw [h11, List.getElem?_set]
      by_cases hk1 : w.start.val = k
      · subst hk1
        rw [ite_eq_left rfl, ite_eq_left (by omega), digs_get ms _ h]
      · rw [ite_eq_right hk1, ho, hwe]
        by_cases hk2 : k < w.start.val
        · rw [ite_eq_right (by omega), hS.right k hk2]
        · rw [ite_eq_left (by omega)]
    · intro h'
      rw [h10, show r.start.val - b'.val = 0 by omega]
      exact .nil 0
  · rw [ite_eq_right h1] at hF
    obtain ⟨rfl, rfl⟩ := hF
    have hright : ∀ k, k < w'.end.val → out.val[k]? = (digs ms)[k]? := by
      intro k hk
      rw [ho]
      by_cases hk2 : k < w'.start.val
      · rw [ite_eq_right (by omega), hS.right k hk2]
      · rw [ite_eq_left (by omega)]
    refine ⟨it, out, nodes, rfl, hit, hol, hright, ?_, ?_⟩
    · intro h'
      by_cases h2 : w'.start.val < w'.end.val
      · rw [hS.empty (by omega), show r.start.val - b'.val = 0 by omega]
        exact .nil 0
      · have h3 : w'.start.val = w'.end.val := by omega
        have h4 := hS.tiles (by omega)
        simp only [h3] at h4
        rw [hb']; exact h4
    · intro h2
      by_cases h3 : w'.start.val < w'.end.val
      · exact hS.empty (by omega)
      · have h3 : w'.start.val = w'.end.val := by omega
        rw [h3] at hle; omega

/-- The last fragment of a batch leaves its message incomplete. -/
theorem last_step (ms : List Msg) (r w : Rng) (b' : Usize)
    (p2 : List Part) (it : PartIter) (out : alloc.vec.Vec blake3.Digest)
    (nodes : alloc.vec.Vec Node) (_hr : r.start.val < r.end.val)
    (hre : r.end.val ≤ base ms ms.length)
    (hb' : b'.val = base ms w.end.val) (hat' : At ms w.end.val r.end.val)
    (hit : alloc.vec.Vec.val it = p2) (hL : Last ms r w b' p2)
    (hol : out.val.length = ms.length) (ho : ∀ k, k < w.end.val → out.val[k]? = (digs ms)[k]?)
    (ht : ∀ h : w.end.val < ms.length, Tiles ms[w.end.val].val 0 (r.start.val - b'.val) nodes.val)
    (he : b'.val = r.end.val → nodes.val = []) :
    ∃ nodes' : alloc.vec.Vec Node, innerLoop it out nodes = ok (out, nodes') ∧
      State ms w.end.val r.end.val out.val nodes'.val := by
  have hle := hat'.base_le
  unfold Last at hL
  by_cases h1 : b'.val < r.end.val
  · rw [ite_eq_left h1] at hL
    obtain ⟨h, v, rfl, hv⟩ := hL
    have h2 := (ht h).append hv
    have h3 := h2.length_le
    have h4 := hat'.units hre (by omega)
    have h5 := hat'.inside (by omega)
    have h6 := chunks_le ms[w.end.val]
    have h7 := full_le_chunks ms[w.end.val]
    rw [List.length_append] at h3
    obtain ⟨it', nodes', h8, h9, h10⟩ := inner_none it out nodes w.end v [] hit
      (by omega)
    refine ⟨nodes', by rw [h10, inner_nil _ _ _ h8], hol, ho, fun _ => ?_, fun h => by omega⟩
    rw [h9, ← hb']; exact h2
  · rw [ite_eq_right h1] at hL
    refine ⟨nodes, inner_nil _ _ _ (by rw [hit, hL]), hol, ho, fun h => ?_, fun h => he (by omega)⟩
    rw [he (by omega), show r.end.val - base ms w.end.val = 0 by omega]
    exact .nil 0

theorem outer_loop (hR : Reduce) (ms : List Msg) {i s : Nat} {l : List Item}
    (hw : Walk ms i s l) : ∀ (outs : List Out) (it : OutIter) (out : alloc.vec.Vec blake3.Digest)
    (nodes : alloc.vec.Vec Node), List.Forall₂ (Ret ms) l outs → alloc.vec.Vec.val it = outs →
    State ms i s out.val nodes.val →
    ∃ v, outerLoop it out nodes = ok v ∧ v.val = digs ms := by
  induction hw with
  | nil i s hi hs =>
    intro outs it out nodes hf hit hS
    cases hf
    refine ⟨out, ?_, ?_⟩
    · unfold outerLoop
      rw [blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once_loop0,
        next_nil it hit]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair]
    · apply List.ext_getElem?
      intro k
      by_cases hk : k < i
      · exact hS.right k hk
      · rw [List.getElem?_eq_none (by rw [hS.len]; omega),
          List.getElem?_eq_none (by rw [digs_len]; omega)]
  | cons r w b b' l hat hr hre hwl hb hb' hl ih =>
    intro outs it out nodes hf hit hS
    cases hf with
    | @cons _ y _ ys hy hys =>
    obtain ⟨w', d, parts⟩ := y
    obtain ⟨p1, p2, hp, hwe, hwl', hd, hF, hL⟩ := hy
    simp only at hp hwe hwl' hd hF hL
    obtain ⟨it', hn, hv⟩ := next_cons it _ ys hit
    have hat' := hl.at
    obtain ⟨sl, back, s2, h1, h2, h3, h4⟩ := copy_whole out w' d (digs ms)
      (by rw [hS.len, digs_len]) hwl' (by rw [digs_len, hwe]; exact hat'.le) hd
    obtain ⟨it1, out1, n1, h5, h6, h7, h8, h9, h10⟩ := first_step hR ms r w b b' w' p1 p2 parts
      (back s2) nodes out.val hS hat hr hre hwl hb hb' hat' hp hF hwe (by rw [h3, digs_len]) h4
    obtain ⟨n2, h11, h12⟩ := last_step ms r w b' p2 it1 out1 n1 hr hre hb' hat' h6 hL h7 h8 h9 h10
    obtain ⟨v, h13, h14⟩ := ih ys it' out1 n2 hys hv h12
    refine ⟨v, ?_, h14⟩
    rw [← h13]
    unfold outerLoop
    rw [blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once_loop0,
      hn]
    simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, h1, h2, into_iter_bind]
    have h15 : blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once_loop0_loop0
        Ref parts (back s2) nodes = ok (out1, n2) := h5.trans h11
    simp only [h15, bind_tc_ok, bind_ok, uncurry_apply_pair]

end Blake3Tree.Many

