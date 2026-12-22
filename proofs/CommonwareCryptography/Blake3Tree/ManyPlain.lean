import CommonwareCryptography.Blake3Tree.ManyUnits
import CommonwareCryptography.Blake3Tree.Cuts

/-! # The kernel of the claim, its comparison, and collecting batches

`hash_whole` returns the digests of its messages, `same_digests` accepts them, and
`Batches::map_collect_vec` with the strategy of the claim collects what the closure returns, in
order. Checked; nothing here is trusted. -/

namespace Blake3Tree.Many
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result
open commonware_cryptography
open Aeneas.Std.core.iter.traits.iterator (Iterator)

theorem push_ok {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] :=
  eq_of_spec (alloc.vec.Vec.push_spec v x (by simpa [alloc.vec.Vec.length] using h))

theorem usize_succ (i : Usize) (h : i.val < Usize.max) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, h1, h2⟩ := eq_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  exact ⟨j, h1, by simpa using h2⟩

theorem index_slice {T : Type} (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨x, h1, h2⟩ := eq_of_spec (Slice.index_usize_spec s i (by simpa using h))
  rw [h1, h2]

theorem len_val {T : Type} (s : Slice T) : (Slice.len s).val = s.val.length := by simp

theorem hash_whole_loop (hT : HashTotal) (s : Slice Msg) (n : Nat) :
    ∀ (i : Usize) (v : alloc.vec.Vec blake3.Digest), n = s.val.length - i.val →
    i.val ≤ s.val.length → v.val = digs (s.val.take i.val) →
    ∃ v', blake3.tree.formal.environment.harness.hash_whole_loop s v i = ok v' ∧
      v'.val = digs s.val := by
  have hs := s.property
  induction n with
  | zero =>
    intro i v hn hi hv
    rw [blake3.tree.formal.environment.harness.hash_whole_loop]
    have hl := len_val s
    rw [ite_eq_right (by rw [UScalar.lt_equiv]; omega)]
    exact ⟨v, rfl, by rw [hv, List.take_of_length_le (by omega)]⟩
  | succ n ih =>
    intro i v hn hi hv
    rw [blake3.tree.formal.environment.harness.hash_whole_loop]
    have hl := len_val s
    have hlt : i.val < s.val.length := by omega
    have hvl : v.val.length = i.val := by rw [hv]; simp [digs]; omega
    rw [ite_eq_left (by rw [UScalar.lt_equiv]; omega)]
    obtain ⟨v', hp, hv'⟩ := push_ok v (hashV s.val[i.val].val) (by omega)
    obtain ⟨j, hj, hjv⟩ := usize_succ i (by omega)
    have hh : blake3.tree.formal.environment.backend.Reference.Insts.Commonware_cryptographyHasherDigest.hash
        (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref s.val[i.val]]))
        = ok (hashV s.val[i.val].val) := by
      unfold blake3.tree.formal.environment.backend.Reference.Insts.Commonware_cryptographyHasherDigest.hash
      rw [index_slice _ _ (by simp [Array.to_slice])]
      simp only [bind_tc_ok, bind_ok]
      have : (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref s.val[i.val]])).val[0#usize.val]'(by simp [Array.to_slice])
        = alloc.vec.Vec.deref s.val[i.val] := by simp [Array.to_slice]
      rw [this, hT, deref_val]
      simp only [bind_tc_ok, bind_ok]
    simp only [index_slice s i hlt, bind_tc_ok, bind_ok, lift, hh, hp, hj]
    refine ih j v' (by omega) (by omega) ?_
    rw [hv', hv, hjv, List.take_add_one, List.getElem?_eq_getElem hlt]
    simp only [digs, List.map_append, Option.toList_some, List.map_cons, List.map_nil]

theorem hash_whole (hT : HashTotal) (s : Slice Msg) :
    ∃ v, blake3.tree.formal.environment.harness.hash_whole s = ok v ∧ v.val = digs s.val :=
  hash_whole_loop hT s _ 0#usize _ rfl (by simp) (by simp [digs])

theorem into_iter_bind {T β : Type} (v : alloc.vec.Vec T)
    (f : alloc.vec.into_iter.IntoIter T → Result β) :
    (do let x ← alloc.vec.IntoIteratorVec.into_iter v; f x) = f v := by
  unfold alloc.vec.IntoIteratorVec.into_iter
  exact bind_ok _ _

theorem same_digests_loop (hT : HashTotal) (d : Slice blake3.Digest) (s : Slice Msg)
    (hd : d.val = digs s.val) (n : Nat) : ∀ i : Usize, n = s.val.length - i.val →
    blake3.tree.formal.environment.harness.same_digests_loop d s i = ok true := by
  have hs := s.property
  have hl := len_val s
  induction n with
  | zero =>
    intro i hn
    rw [blake3.tree.formal.environment.harness.same_digests_loop,
      ite_eq_right (by rw [UScalar.lt_equiv]; omega)]
  | succ n ih =>
    intro i hn
    have hlt : i.val < s.val.length := by omega
    rw [blake3.tree.formal.environment.harness.same_digests_loop,
      ite_eq_left (by rw [UScalar.lt_equiv]; omega)]
    have hlt' : i.val < d.val.length := by rw [hd]; simpa [digs] using hlt
    have he : d.val[i.val] = hashV s.val[i.val].val := by simp [hd, digs]
    obtain ⟨j, hj, hjv⟩ := usize_succ i (by omega)
    simp only [index_slice s i hlt, index_slice d i hlt', bind_tc_ok, bind_ok, hT _, deref_val, he]
    rw [TreeCuts.same]
    simp only [bind_tc_ok, bind_ok, ite_true, hj]
    exact ih j (by omega)

theorem same_digests (hT : HashTotal) (d : Slice blake3.Digest) (s : Slice Msg)
    (hd : d.val = digs s.val) :
    blake3.tree.formal.environment.harness.same_digests d s = ok true := by
  unfold blake3.tree.formal.environment.harness.same_digests
  have : Slice.len d = Slice.len s := UScalar.eq_of_val_eq (by
    rw [len_val, len_val, hd]; simp [digs])
  simp only [this, bne_self_eq_false, Bool.false_eq_true, ite_false]
  exact same_digests_loop hT d s hd _ 0#usize rfl

/-! ## Batches -/

theorem map_collect_vec {I F T P1 X : Type} (iterInst : Iterator I X)
    (prep : core.ops.function.FnOnce P1 (alloc.vec.Vec Rng) I) (op : core.ops.function.Fn F X T)
    (b : commonware_parallel.Batches Cuts) (p : P1) (f : F) (it : I) (l : List X) (l' : List T)
    (h1 : prep.call_once p b.ranges = ok it) (hy : Iterator.Yields iterInst it l)
    (hop : List.Forall₂ (fun x y => op.FnMutInst.call_mut f x = ok (y, f)) l l')
    (hl : l.length ≤ Usize.max) :
    ∃ v, commonware_parallel.Batches.map_collect_vec CutsB
      (core.iter.traits.collect.IntoIterator.Blanket iterInst) prep op b p f = ok v ∧
      v.val = l' := by
  have h := hy.map_forall₂ (fInst := op.FnMutInst) f hop
  obtain ⟨v, hv, hv'⟩ := eq_of_spec (h.collect (by rw [← hop.length_eq]; exact hl))
  refine ⟨v, ?_, hv'⟩
  unfold commonware_parallel.Batches.map_collect_vec
  simp only [commonware_parallel.Batches.is_whole, bind_tc_ok, bind_ok, h1,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    core.iter.traits.iterator.Iterator.map.default_eq,
    blake3.tree.formal.environment.backend.Cuts.Insts.Commonware_parallelStrategy.map_collect_vec,
    commonware_parallel.Sequential.Insts.Commonware_parallelStrategy.map_collect_vec, hv]
  split <;> rfl

end Blake3Tree.Many

