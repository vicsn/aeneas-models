import CommonwareCryptography.Blake3Tree.ManyWalk
import CommonwareCryptography.Blake3Tree.ManyPlain

/-! # Joining the batches of hash_many

The loop over the batches copies the digests of whole messages, keeps the nodes of the message that
the batches so far leave incomplete, and reduces them when a fragment ends it. It returns the
digests of all messages. Checked; nothing here is trusted. -/

namespace Blake3Tree.Many
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result
open commonware_cryptography
open Aeneas.Std.core.iter.traits.iterator (Iterator)

abbrev PartIter := alloc.vec.into_iter.IntoIter Part

noncomputable abbrev innerLoop (it : PartIter) (out : alloc.vec.Vec blake3.Digest)
    (nodes : alloc.vec.Vec Node) :=
  blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once_loop0_loop0
    Ref it out nodes

theorem extend_nodes (nodes : alloc.vec.Vec Node) (p : alloc.vec.into_iter.IntoIter Node)
    (h : nodes.val.length + (alloc.vec.Vec.val p).length ≤ Usize.max) :
    ∃ v, alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.iter.traits.iterator.IteratorVecIntoIter Node)) nodes p = ok v ∧
      v.val = nodes.val ++ alloc.vec.Vec.val p :=
  eq_of_spec (Iterator.Yields.extend _ p p rfl (Iterator.Yields.vecIntoIter p) nodes
    (by simpa [alloc.vec.Vec.length] using h))

theorem inner_nil (it : PartIter) (out : alloc.vec.Vec blake3.Digest) (nodes : alloc.vec.Vec Node)
    (h : alloc.vec.Vec.val it = []) : innerLoop it out nodes = ok (out, nodes) := by
  unfold innerLoop
  rw [blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once_loop0_loop0,
    next_nil it h]
  simp only [bind_tc_ok, bind_ok, uncurry_apply_pair]

theorem inner_none (it : PartIter) (out : alloc.vec.Vec blake3.Digest) (nodes : alloc.vec.Vec Node)
    (i : Usize) (p : alloc.vec.into_iter.IntoIter Node) (l : List Part)
    (h : alloc.vec.Vec.val it = (i, none, p) :: l)
    (hl : nodes.val.length + (alloc.vec.Vec.val p).length ≤ Usize.max) :
    ∃ (it' : PartIter) (nodes' : alloc.vec.Vec Node), alloc.vec.Vec.val it' = l ∧
      nodes'.val = nodes.val ++ alloc.vec.Vec.val p ∧
      innerLoop it out nodes = innerLoop it' out nodes' := by
  obtain ⟨it', hn, hv⟩ := next_cons it _ l h
  obtain ⟨n', he, hev⟩ := extend_nodes nodes p hl
  refine ⟨it', n', hv, hev, ?_⟩
  unfold innerLoop
  rw [blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once_loop0_loop0,
    hn]
  simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, he]

noncomputable abbrev DrainIter :=
  commonware_cryptography.alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator Node
    alloc.alloc.Global

theorem drain_yields (l : List Node) :
    Iterator.Yields DrainIter (Aeneas.Std.alloc.vec.drain.Drain.mk l) l := by
  induction l with
  | nil => exact .nil _ (Aeneas.Std.alloc.vec.drain.Drain.mk []) (by simp [alloc.vec.drain.IteratorDrain.next])
  | cons x l ih => exact .cons _ _ x l (by simp [alloc.vec.drain.IteratorDrain.next]) ih

theorem inner_some (hR : Reduce) (it : PartIter) (out : alloc.vec.Vec blake3.Digest)
    (nodes : alloc.vec.Vec Node) (i c : Usize) (p : alloc.vec.into_iter.IntoIter Node)
    (l : List Part) (m : Msg) (h : alloc.vec.Vec.val it = (i, some c, p) :: l)
    (hl : nodes.val.length + (alloc.vec.Vec.val p).length ≤ Usize.max)
    (hi : i.val < out.val.length) (hc : c.val = chunks m.val)
    (ht : Tiles m.val 0 (chunks m.val) (nodes.val ++ alloc.vec.Vec.val p))
    (h2 : 2 ≤ (nodes.val ++ alloc.vec.Vec.val p).length) :
    ∃ (it' : PartIter) (out' : alloc.vec.Vec blake3.Digest) (nodes' : alloc.vec.Vec Node),
      alloc.vec.Vec.val it' = l ∧
      nodes'.val = [] ∧ out'.val = out.val.set i.val (hashV m.val) ∧
      innerLoop it out nodes = innerLoop it' out' nodes' := by
  obtain ⟨it', hn, hv⟩ := next_cons it _ l h
  obtain ⟨n', he, hev⟩ := extend_nodes nodes p hl
  have hd : ∃ v0 : alloc.vec.Vec Node, alloc.vec.Vec.drain alloc.alloc.Global
      (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Usize) n' ()
      = ok (Aeneas.Std.alloc.vec.drain.Drain.mk n'.val, v0) ∧ v0.val = [] := by
    refine ⟨alloc.vec.Vec.from [] (by simp), ?_, by simp⟩
    simp [alloc.vec.Vec.drain, core.ops.range.RangeBoundsRangeFull.start_bound,
      core.ops.range.RangeBoundsRangeFull.end_bound]
  obtain ⟨v0, hd, hv0⟩ := hd
  obtain ⟨p', hr, -⟩ := hR DrainIter ⟨Aeneas.Std.alloc.vec.drain.Drain.mk n'.val, none⟩ n'.val m.val c
    (.none _ _ (drain_yields _)) (by rw [hev]; exact ht) (by rw [hev]; exact h2) m.property hc
  have him : ∃ back : blake3.Digest → alloc.vec.Vec blake3.Digest,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice blake3.Digest) out i
        = ok (out.val[i.val], back) ∧ ∀ d, (back d).val = out.val.set i.val d := by
    obtain ⟨⟨x, back⟩, h1, h2⟩ := eq_of_spec (alloc.vec.Vec.index_mut_usize_spec out i
      (by simpa [alloc.vec.Vec.length] using hi))
    obtain ⟨h2, h3⟩ := h2
    exact ⟨back, by rw [alloc.vec.Vec.index_mut_slice_index, h1, h2], fun d => by rw [h3]; simp⟩
  obtain ⟨back, him, hback⟩ := him
  refine ⟨it', back (hashV m.val), v0, hv, hv0, hback _, ?_⟩
  unfold innerLoop
  rw [blake3.tree.hash_many.closure.Insts.CoreOpsFunctionFnOnceTupleBatchesVecDigest.call_once_loop0_loop0,
    hn]
  simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, he, hd,
    core.iter.traits.iterator.Iterator.peekable.default, core.iter.adapters.peekable.Peekable.new,
    hr, him]

/-! ## Copying whole messages -/

theorem setSlice_get {α : Type} (l d : List α) (a b k : Nat) (hab : a ≤ b) (hb : b ≤ d.length)
    (hl : l.length = d.length) :
    (l.setSlice! a (d.slice a b))[k]? = if a ≤ k ∧ k < b then d[k]? else l[k]? := by
  have hs : (d.slice a b).length = b - a := by simp [List.slice]; omega
  have hn : min (d.slice a b).length (l.length - a) = b - a := by omega
  unfold List.setSlice!
  simp only [hn]
  have h1 : (l.take a).length = a := by simp; omega
  have h2 : ((d.slice a b).take (b - a)).length = b - a := by simp [hs]
  by_cases hk : k < a
  · rw [List.append_assoc, List.getElem?_append_left (by omega), ite_eq_right (by omega),
      List.getElem?_take]
    simp [hk]
  · by_cases hk2 : k < b
    · rw [List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega), ite_eq_left (by omega), h1, List.getElem?_take]
      simp only [List.slice, List.getElem?_take, List.getElem?_drop]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), show a + (k - a) = k by omega]
    · rw [List.getElem?_append_right (by simp [h1, h2]; omega), ite_eq_right (by omega),
        List.getElem?_drop, List.length_append, h1, h2]
      congr 1; omega

theorem copy_whole (out : alloc.vec.Vec blake3.Digest) (w : Rng) (d : alloc.vec.Vec blake3.Digest)
    (l : List Cv) (hl : out.val.length = l.length) (hw : w.start.val ≤ w.end.val)
    (hwl : w.end.val ≤ l.length) (hd : d.val = l.slice w.start.val w.end.val) :
    ∃ s back s2, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice blake3.Digest)
        out w = ok (s, back) ∧
      core.slice.Slice.copy_from_slice blake3.Digest.Insts.CoreMarkerCopy s (alloc.vec.Vec.deref d)
        = ok s2 ∧
      (back s2).val.length = l.length ∧
      ∀ k, (back s2).val[k]? = if w.start.val ≤ k ∧ k < w.end.val then l[k]? else out.val[k]? := by
  obtain ⟨⟨s, back⟩, h1, h2⟩ := eq_of_spec (alloc.vec.Vec.index_mut_Range_spec out w
    (by rw [UScalar.le_equiv]; exact hw) (by simp [alloc.vec.Vec.length]; omega))
  obtain ⟨h2, h3, h4⟩ := h2
  have h5 : s.length = (alloc.vec.Vec.deref d).length := by
    rw [h3]; simp [Slice.length, deref_val, hd, List.slice]; omega
  obtain ⟨s2, h6, h7⟩ := eq_of_spec (core.slice.Slice.copy_from_slice.step_spec
    blake3.Digest.Insts.CoreMarkerCopy s (alloc.vec.Vec.deref d) h5)
  have h8 : (back s2).val = out.val.setSlice! w.start.val (l.slice w.start.val w.end.val) := by
    rw [h4, h7, deref_val, hd]
    simp [alloc.vec.Vec.setSlice!, Slice.setSlice!_val, alloc.vec.Vec.val]
  refine ⟨s, back, s2, h1, h6, by rw [h8, List.length_setSlice!, hl], fun k => ?_⟩
  rw [h8, setSlice_get _ _ _ _ _ hw hwl hl]

end Blake3Tree.Many

