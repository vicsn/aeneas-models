module

public import CommonwareStorage.Merkle.MultiWitness
public import CommonwareStorage.Merkle.Assumed
import all Init.Internal.Order.Basic

/-! # Production's multi-proof verifier computes `multi_root`

`Proof::verify_multi_inclusion` (`storage/src/merkle/proof.rs`) rebuilds the peaks with
`Subtree::reconstruct_multi` and hands them to `Hasher::root`; `multi_root`
(`storage/src/merkle/formal/environment/proof/multi.rs`) is the reconstruction that the claims reason
about. This file relates them:

- `multi_proof_positions_by_eq`: the verifier computes the positions of `multi_inputs`;
- `reconstruct_multi_eq`: `reconstruct_multi` rebuilds only what `rebuildMN`, the model of
  `rebuild_multi`, rebuilds;
- `verify_multi_inclusion_leaves_safety`: `verify_multi_inclusion` returns, and accepts only if
  `multi_root` on `multi_inputs` returns a root that `==` matches;
- `verify_multi_inclusion_of_multi_root`: it accepts what `multi_root` accepts, if the proof lists the
  rebuilt digest wherever it compares the two (`AgreePeaks`);
- `agreePeaks_reads`: an honest proof does.

`Hasher::root` is a hypothesis (`RootSpec`). `multi_root` does not compare the proof's digests with the
rebuilt ones, which production does with `D`'s `==` and `!=`: safety needs only that these return, and
completeness also that they are reflexive on the proof's digests. `multi_root` also rejects peaks that do
not tile the leaves and positions that repeat, which production does not check: accepting implies
`multi_root` only for a family without them. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.multi_bridge
open commonware_storage.merkle.proof commonware_storage.merkle.formal.environment.proof

local notation "NI" => merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes
set_option quotPrecheck false in
/-- `D`'s `==`, as production's verifier calls it. -/
local notation "EQ" HI:max =>
  core.cmp.PartialEq.eq (merkle.hasher.Hasher.commonware_cryptographyDigestInst HI).commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst
set_option quotPrecheck false in
/-- `D`'s `!=`, as production's verifier calls it. -/
local notation "NE" HI:max =>
  core.cmp.PartialEq.ne (merkle.hasher.Hasher.commonware_cryptographyDigestInst HI).commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst
local notation "NX" FI:max =>
  core.iter.traits.iterator.Iterator.next
    (merkle.Family.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst FI)

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position alloc.vec.into_iter.IntoIter

universe u v

variable {F H D E T T2 PT NT PHT : Type _}
variable {AI : assumed.AF F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-! ## Plumbing -/

theorem location_as_u64_eq (l : merkle.location.Location F) :
    merkle.location.Location.as_u64 AI.FamilyInst l = ok l.1 := by
  obtain ⟨i, u⟩ := l; rfl

theorem location_new_eq (v : Std.U64) :
    merkle.location.Location.new AI.FamilyInst v = @ok (merkle.location.Location F) (v, ()) := rfl

theorem location_gt_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.gt.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (b.1.val < a.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.gt_body,
    core.cmp.PartialOrd.lt_body]
  exact compare_gt_iff_gt

theorem location_lt_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.lt.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (a.1.val < b.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.gt_body,
    core.cmp.PartialOrd.lt_body]
  exact compare_lt_iff_lt

theorem bind_congr' {α β : Type _} (m : Result α) (f g : α → Result β) (h : ∀ a, f a = g a) :
    Std.bind m f = Std.bind m g := by
  rw [funext h]

/-! ## `multi_proof_positions_by` does not depend on what carries the locations -/

section ByEq

theorem binary_search_loop_map {T U P Q : Type _} (inst : core.ops.function.FnMut P T Ordering)
    (inst' : core.ops.function.FnMut Q U Ordering) (g : T → U) (q : U → Ordering) (f : P) (f' : Q)
    (h : ∀ x, inst.call_mut f x = ok (q (g x), f)) (h' : ∀ y, inst'.call_mut f' y = ok (q y, f'))
    (s : Slice T) (s' : Slice U) (hs : s'.val = s.val.map g) (size : Nat) : ∀ base,
    core.slice.Slice.binary_search_by_loop inst s f base size =
      (do
        let r ← core.slice.Slice.binary_search_by_loop inst' s' f' base size
        ok (r.1, f)) := by
  have hl : s'.length = s.length := by simp [Slice.length, hs]
  induction size using Nat.strong_induction_on with
  | _ size ih =>
  intro base
  rw [core.slice.Slice.binary_search_by_loop, core.slice.Slice.binary_search_by_loop]
  by_cases h1 : 1 < size
  · simp only [h1, ite_true, hl]
    by_cases hm : base + size / 2 < s.length
    · have hm' : base + size / 2 < s'.length := by omega
      simp only [hm, ↓reduceDIte, h, h', hs, List.getElem_map, Std.bind_ok, bind_tc_ok]
      exact ih _ (by omega) _
    · simp [hm]
  · simp [h1]

theorem binary_search_by_map {T U P Q : Type _} (inst : core.ops.function.FnMut P T Ordering)
    (inst' : core.ops.function.FnMut Q U Ordering) (g : T → U) (q : U → Ordering) (f : P) (f' : Q)
    (h : ∀ x, inst.call_mut f x = ok (q (g x), f)) (h' : ∀ y, inst'.call_mut f' y = ok (q y, f'))
    (s : Slice T) (s' : Slice U) (hs : s'.val = s.val.map g) :
    core.slice.Slice.binary_search_by inst s f = core.slice.Slice.binary_search_by inst' s' f' := by
  have hl : s'.length = s.length := by simp [Slice.length, hs]
  let can : core.ops.function.FnMut Unit U Ordering :=
    { FnOnceInst := { call_once := fun _ x => ok (q x) }, call_mut := fun _ x => ok (q x, ()) }
  have key := binary_search_loop_map inst can g q f () h (by intro x; rfl) s s' hs s.length 0
  have key' := binary_search_loop_map inst' can id q f' () h' (by intro x; rfl) s' s' (by simp) s.length 0
  unfold core.slice.Slice.binary_search_by
  simp only [hl, key, key']
  split
  · rfl
  · simp only [Std.bind_tc_eq, Std.bind_assoc, Std.bind_ok]
    apply bind_congr'
    intro r
    by_cases hb : r.1 < s.length
    · simp [hb, h, h', hs]
    · simp [hb]

theorem partition_point_map {T U P Q : Type _} (inst : core.ops.function.FnMut P T Bool)
    (inst' : core.ops.function.FnMut Q U Bool) (g : T → U) (q : U → Bool) (f : P) (f' : Q)
    (h : ∀ x, inst.call_mut f x = ok (q (g x), f)) (h' : ∀ y, inst'.call_mut f' y = ok (q y, f'))
    (s : Slice T) (s' : Slice U) (hs : s'.val = s.val.map g) :
    core.slice.Slice.partition_point inst s f = core.slice.Slice.partition_point inst' s' f' := by
  unfold core.slice.Slice.partition_point
  rw [binary_search_by_map (core.slice.Slice.partition_point.closure inst)
    (core.slice.Slice.partition_point.closure inst') g (fun u => if q u then .lt else .gt) f f'
    (by intro x; simp [core.slice.Slice.partition_point.closure, h])
    (by intro x; simp [core.slice.Slice.partition_point.closure, h']) s s' hs]

/-- The two halves that \`split_at\` gives of related slices are related. -/
theorem split_at_map {T U : Type _} (g : T → U) (s : Slice T) (s' : Slice U)
    (hs : s'.val = s.val.map g) (i : Std.Usize) (hi : i.val ≤ s.length) :
    ∃ a b a' b', core.slice.Slice.split_at s i = ok (a, b) ∧
      core.slice.Slice.split_at s' i = ok (a', b') ∧
      a.val = s.val.take i.val ∧ b.val = s.val.drop i.val ∧
      a'.val = a.val.map g ∧ b'.val = b.val.map g := by
  have hl : s'.length = s.length := by simp [Slice.length, hs]
  unfold core.slice.Slice.split_at
  rw [dite_eq_left (by scalar_tac), dite_eq_left (by scalar_tac)]
  refine ⟨_, _, _, _, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [List.splitAt_eq, hs]

theorem partition_point_ok {T P : Type _} (inst : core.ops.function.FnMut P T Bool) (f : P)
    (q : T → Bool) (h : ∀ x, inst.call_mut f x = ok (q x, f)) (s : Slice T) :
    ∃ i : Std.Usize, core.slice.Slice.partition_point inst s f = ok i ∧ i.val ≤ s.length := by
  let inst2 : core.ops.function.FnMut Unit T Bool :=
    { FnOnceInst := { call_once := fun _ x => ok (q x) }, call_mut := fun _ x => ok (q x, ()) }
  rw [partition_point_map inst inst2 id q f () h (fun _ => rfl) s s (by simp)]
  exact spec_exists (core.slice.Slice.partition_point.spec_le_length inst2 s ()
    (by intro _ x _; simp [inst2]))

/-- The identity location extractor closure passed by \`multi_proof_positions\`. -/
abbrev locIdFn (AI : assumed.AF F PT NT PHT) :=
  merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation AI.FamilyInst

variable (inst : core.ops.function.Fn T2 T (merkle.location.Location F)) (c : T2)
  (g : T → merkle.location.Location F) (hg : ∀ x, inst.call c x = ok (g x))
include hg

omit hg in
theorem locId_call (x : merkle.location.Location F) : (locIdFn AI).call () x = ok x := rfl

omit hg in
theorem is_empty_map {T U : Type _} (g : T → U) (s : Slice T) (s' : Slice U)
    (hs : s'.val = s.val.map g) :
    core.slice.Slice.is_empty s' = core.slice.Slice.is_empty s := by
  simp [core.slice.Slice.is_empty, Slice.length, hs]

theorem collect_eq (n : Nat) : ∀ (t : merkle.proof.Subtree F) (items : Slice T)
    (items' : Slice (merkle.location.Location F)) (out : alloc.vec.Vec (merkle.position.Position F)),
    t.height.val = n → items'.val = items.val.map g →
    merkle.proof.Subtree.collect_multi_siblings_by AI.FamilyInst inst t items c out =
      merkle.proof.Subtree.collect_multi_siblings_by AI.FamilyInst (locIdFn AI) t items' () out := by
  induction n with
  | zero =>
    intro t items items' out hn hi
    rw [merkle.proof.Subtree.collect_multi_siblings_by, merkle.proof.Subtree.collect_multi_siblings_by]
    have : t.height = 0#u32 := by apply UScalar.eq_of_val_eq; simpa using hn
    simp [this]
  | succ n ih =>
    intro t items items' out hn hi
    rw [merkle.proof.Subtree.collect_multi_siblings_by, merkle.proof.Subtree.collect_multi_siblings_by]
    have h0 : ¬ t.height = 0#u32 := fun e => by rw [e] at hn; simp at hn
    simp only [h0, ite_false]
    obtain ⟨ch, hch, hcv⟩ := spec_exists (show (t.height - 1#u32 : Result Std.U32) ⦃ r => r.val = n ⦄ by
      step*)
    have hc : merkle.proof.Subtree.children AI.FamilyInst t = (do
        let p ← AI.FamilyInst.children t.pos t.height
        let w ← (1#u64 <<< ch : Result Std.U64)
        let mid ← merkle.location.Location.Insts.CoreOpsArithAddU64Location.add AI.FamilyInst t.leaf_start w
        ok ({ pos := p.1, height := ch, leaf_start := t.leaf_start },
          { pos := p.2, height := ch, leaf_start := mid })) := by
      unfold merkle.proof.Subtree.children
      apply bind_congr'
      rintro ⟨lp, rp⟩
      simp [hch]
    simp only [hc, Std.bind_assoc, Std.bind_ok]
    apply bind_congr'
    intro lr
    apply bind_congr'
    intro w
    apply bind_congr'
    intro mid
    simp only [uncurry_apply_pair]
    have hpp := partition_point_map
      (merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool AI.FamilyInst inst)
      (merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool AI.FamilyInst (locIdFn AI))
      g (fun l => decide (l.1.val < mid.1.val)) (c, mid) ((), mid)
      (by intro x; simp only [merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut, hg, location_lt_eq, Std.bind_ok, uncurry_apply_pair])
      (by intro x; simp only [merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut, merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call, location_lt_eq, Std.bind_ok, uncurry_apply_pair])
      items items' hi
    rw [hpp]
    obtain ⟨i, hi1, hi2⟩ := partition_point_ok
      (merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool AI.FamilyInst (locIdFn AI))
      ((), mid) (fun l => decide (l.1.val < mid.1.val))
      (by intro x; simp only [merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut, merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call, location_lt_eq, Std.bind_ok, uncurry_apply_pair])
      items'
    obtain ⟨a, b, a', b', e1, e2, -, -, ha, hb⟩ := split_at_map g items items' hi i
      (by simpa [Slice.length, hi] using hi2)
    simp only [hi1, e1, e2, Std.bind_ok, uncurry_apply_pair, is_empty_map g a a' ha,
      is_empty_map g b b' hb]
    have iha : ∀ q ls out, _ := fun q ls out => ih { pos := q, height := ch, leaf_start := ls } a a' out hcv ha
    have ihb : ∀ q ls out, _ := fun q ls out => ih { pos := q, height := ch, leaf_start := ls } b b' out hcv hb
    simp only [iha, ihb]

open Lean.Order in
omit hg in
theorem bind_mono_r {α : Type u} {β : Type v} (m : Result α) (f g : α → Result β)
    (h : ∀ x, PartialOrder.rel (f x) (g x)) : PartialOrder.rel (Std.bind m f) (Std.bind m g) :=
  Std.bind_mono (fun _ : α → Result β => m) (fun k => k) (Lean.Order.monotone_const m) Lean.Order.monotone_id _ _ h

open Lean.Order in
omit hg in
theorem admissible_le {α : Type _} (x : Result α) : admissible (fun r : Result α => r ⊑ x) :=
  fun _ hc h => csup_le hc h

open Lean.Order in
theorem loop_eq (items : Slice T) (items' : Slice (merkle.location.Location F))
    (hi : items'.val = items.val.map g) (it : PT)
    (positions : alloc.vec.Vec (merkle.position.Position F)) (r : Slice T)
    (r' : Slice (merkle.location.Location F)) (hr : r'.val = r.val.map g)
    (ls : merkle.location.Location F) :
    merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst inst it items c positions r ls =
      merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it items' () positions r' ls := by
  have pp : ∀ (r : Slice T) (r' : Slice (merkle.location.Location F)) (ls : merkle.location.Location F),
      r'.val = r.val.map g → ∃ i a b a' b',
        core.slice.Slice.partition_point
          (merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool AI.FamilyInst inst)
          r (c, ls) = ok i ∧
        core.slice.Slice.partition_point
          (merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool AI.FamilyInst (locIdFn AI))
          r' ((), ls) = ok i ∧
        core.slice.Slice.split_at r i = ok (a, b) ∧ core.slice.Slice.split_at r' i = ok (a', b') ∧
        a'.val = a.val.map g ∧ b'.val = b.val.map g := by
    intro r r' ls hr
    have h1 : ∀ x, (merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool AI.FamilyInst inst).call_mut
        (c, ls) x = ok (decide ((g x).1.val < ls.1.val), (c, ls)) := by
      intro x; simp only [merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut, hg, location_lt_eq, Std.bind_ok, uncurry_apply_pair]; rfl
    have h2 : ∀ x, (merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool AI.FamilyInst (locIdFn AI)).call_mut
        ((), ls) x = ok (decide (x.1.val < ls.1.val), ((), ls)) := by
      intro x; simp only [merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut, merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call, location_lt_eq, Std.bind_ok, uncurry_apply_pair]; rfl
    obtain ⟨i, hi1, hi2⟩ := partition_point_ok _ _ _ h1 r
    obtain ⟨a, b, a', b', e1, e2, -, -, ha, hb⟩ := split_at_map g r r' hr i hi2
    refine ⟨i, a, b, a', b', hi1, ?_, e1, e2, ha, hb⟩
    rw [← hi1]
    exact (partition_point_map _ _ g (fun l => decide (l.1.val < ls.1.val)) _ _ h1 h2 r r' hr).symm
  have hlen : ∀ (a : Slice T) (a' : Slice (merkle.location.Location F)), a'.val = a.val.map g →
      a'.len = a.len := by
    intro a a' h; apply UScalar.eq_of_val_eq; simp [h]
  apply PartialOrder.rel_antisymm
  · revert it positions r r' ls
    intro it positions r r' hr ls
    refine merkle.proof.multi_proof_positions_by_loop0_loop0.fixpoint_induct AI.FamilyInst inst items c
      (fun f => ∀ it positions (r : Slice T) ls (r' : Slice (merkle.location.Location F)), r'.val = r.val.map g → f it positions r ls ⊑
        merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it items' () positions r' ls)
      ?_ ?_ it positions _ ls _ hr
    · refine admissible_pi_apply (P := fun it (f : alloc.vec.Vec (merkle.position.Position F) → Slice T → merkle.location.Location F → Result (alloc.vec.Vec (merkle.position.Position F))) => ∀ positions (r : Slice T) ls (r' : Slice (merkle.location.Location F)), r'.val = r.val.map g →
        f positions r ls ⊑ merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it items' () positions r' ls) fun it => ?_
      refine admissible_pi_apply (P := fun positions (f : Slice T → merkle.location.Location F → Result (alloc.vec.Vec (merkle.position.Position F))) => ∀ (r : Slice T) ls (r' : Slice (merkle.location.Location F)), r'.val = r.val.map g →
        f r ls ⊑ merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it items' () positions r' ls) fun positions => ?_
      refine admissible_pi_apply (P := fun (r : Slice T) (f : merkle.location.Location F → Result (alloc.vec.Vec (merkle.position.Position F))) => ∀ ls (r' : Slice (merkle.location.Location F)), r'.val = r.val.map g →
        f ls ⊑ merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it items' () positions r' ls) fun r => ?_
      refine admissible_pi_apply (P := fun ls (f : Result (alloc.vec.Vec (merkle.position.Position F))) => ∀ (r' : Slice (merkle.location.Location F)), r'.val = r.val.map g →
        f ⊑ merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it items' () positions r' ls) fun ls => ?_
      exact admissible_pi _ fun _ => admissible_pi _ fun _ => admissible_le _
    · intro f ih it positions r ls r' hr
      rw [merkle.proof.multi_proof_positions_by_loop0_loop0]
      beta_reduce
      apply bind_mono_r
      rintro ⟨o, it1⟩
      cases o with
      | none => exact PartialOrder.rel_refl
      | some p =>
        obtain ⟨pos, height⟩ := p
        simp only [uncurry_apply_pair]
        apply bind_mono_r
        intro ls1
        obtain ⟨i, a, b, a', b', h1, h2, h3, h4, ha, hb⟩ := pp r r' ls1 hr
        simp only [h1, h2, h3, h4, Std.bind_ok, uncurry_apply_pair, is_empty_map g a a' ha,
          hlen a a' ha, hlen items items' hi, collect_eq inst c g hg _ _ a a' _ rfl ha]
        apply bind_mono_r
        intro em
        apply bind_mono_r
        intro ps1
        split
        · apply bind_mono_r
          intro ps2
          exact ih _ _ _ _ _ hb
        · exact ih _ _ _ _ _ hb
  · revert it positions r r' ls
    intro it positions r r' hr ls
    refine merkle.proof.multi_proof_positions_by_loop0_loop0.fixpoint_induct AI.FamilyInst (locIdFn AI) items' ()
      (fun f => ∀ it positions (r' : Slice (merkle.location.Location F)) ls (r : Slice T), r'.val = r.val.map g → f it positions r' ls ⊑
        merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst inst it items c positions r ls)
      ?_ ?_ it positions _ ls _ hr
    · refine admissible_pi_apply (P := fun it (f : alloc.vec.Vec (merkle.position.Position F) → Slice (merkle.location.Location F) → merkle.location.Location F → Result (alloc.vec.Vec (merkle.position.Position F))) => ∀ positions (r' : Slice (merkle.location.Location F)) ls (r : Slice T), r'.val = r.val.map g →
        f positions r' ls ⊑ merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst inst it items c positions r ls) fun it => ?_
      refine admissible_pi_apply (P := fun positions (f : Slice (merkle.location.Location F) → merkle.location.Location F → Result (alloc.vec.Vec (merkle.position.Position F))) => ∀ (r' : Slice (merkle.location.Location F)) ls (r : Slice T), r'.val = r.val.map g →
        f r' ls ⊑ merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst inst it items c positions r ls) fun positions => ?_
      refine admissible_pi_apply (P := fun (r' : Slice (merkle.location.Location F)) (f : merkle.location.Location F → Result (alloc.vec.Vec (merkle.position.Position F))) => ∀ ls (r : Slice T), r'.val = r.val.map g →
        f ls ⊑ merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst inst it items c positions r ls) fun r' => ?_
      refine admissible_pi_apply (P := fun ls (f : Result (alloc.vec.Vec (merkle.position.Position F))) => ∀ (r : Slice T), r'.val = r.val.map g →
        f ⊑ merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst inst it items c positions r ls) fun ls => ?_
      exact admissible_pi _ fun _ => admissible_pi _ fun _ => admissible_le _
    · intro f ih it positions r' ls r hr
      rw [merkle.proof.multi_proof_positions_by_loop0_loop0]
      beta_reduce
      apply bind_mono_r
      rintro ⟨o, it1⟩
      cases o with
      | none => exact PartialOrder.rel_refl
      | some p =>
        obtain ⟨pos, height⟩ := p
        simp only [uncurry_apply_pair]
        apply bind_mono_r
        intro ls1
        obtain ⟨i, a, b, a', b', h1, h2, h3, h4, ha, hb⟩ := pp r r' ls1 hr
        simp only [h1, h2, h3, h4, Std.bind_ok, uncurry_apply_pair, is_empty_map g a a' ha,
          hlen a a' ha, hlen items items' hi, collect_eq inst c g hg _ _ a a' _ rfl ha]
        apply bind_mono_r
        intro em
        apply bind_mono_r
        intro ps1
        split
        · apply bind_mono_r
          intro ps2
          exact ih _ _ _ _ _ hb
        · exact ih _ _ _ _ _ hb

omit hg in
theorem next_none {X : Type _} (it : core.slice.iter.Iter X) (h : ¬ it.i < it.slice.length) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_right (by simpa using h)]

omit hg in
theorem next_some {X : Type _} (it : core.slice.iter.Iter X) (h : it.i < it.slice.length) :
    core.slice.iter.IteratorSliceIter.next it =
      ok (some (it.slice.val[it.i]'h), { slice := it.slice, i := it.i + 1 }) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (by simpa using h)]
  rfl

omit hg in
theorem check_eq (leaves l : merkle.location.Location F) :
    merkle.proof.multi_proof_positions_by.closure.Insts.CoreOpsFunctionFnTupleLocationResultTupleError.call
        AI.FamilyInst inst leaves l =
      merkle.proof.multi_proof_positions_by.closure.Insts.CoreOpsFunctionFnTupleLocationResultTupleError.call
        AI.FamilyInst (locIdFn AI) leaves l := rfl

theorem loop0_eq (leaves : merkle.location.Location F) (size : merkle.position.Position F)
    (items : Slice T) (items' : Slice (merkle.location.Location F))
    (hi : items'.val = items.val.map g) (n : Nat) :
    ∀ (it : core.slice.iter.Iter T) (it' : core.slice.iter.Iter (merkle.location.Location F))
      (prev : merkle.location.Location F), it.slice.length - it.i = n →
      it'.slice.val = it.slice.val.map g → it'.i = it.i →
    merkle.proof.multi_proof_positions_by_loop0 AI.FamilyInst inst it leaves items c size prev =
      merkle.proof.multi_proof_positions_by_loop0 AI.FamilyInst (locIdFn AI) it' leaves items' () size prev := by
  induction n with
  | zero =>
    intro it it' prev hn hs hii
    rw [merkle.proof.multi_proof_positions_by_loop0, merkle.proof.multi_proof_positions_by_loop0]
    have hge : ¬ it.i < it.slice.length := by omega
    have hge' : ¬ it'.i < it'.slice.length := by simp only [Slice.length, hs, hii, List.length_map]; exact hge
    simp only [next_none _ hge, next_none _ hge', Std.bind_ok, uncurry_apply_pair]
    apply bind_congr'
    intro ls
    apply bind_congr'
    intro it2
    rw [loop_eq inst c g hg items items' hi it2 _ items items' hi ls]
  | succ n ih =>
    intro it it' prev hn hs hii
    rw [merkle.proof.multi_proof_positions_by_loop0, merkle.proof.multi_proof_positions_by_loop0]
    have hge : it.i < it.slice.length := by omega
    have hge' : it'.i < it'.slice.length := by simp only [Slice.length, hs, hii, List.length_map]; exact hge
    have hx : it'.slice.val[it'.i]'hge' = g (it.slice.val[it.i]'hge) := by
      simp only [hs, hii, List.getElem_map]
    simp only [next_some _ hge, next_some _ hge', Std.bind_ok, uncurry_apply_pair, hg, hx,
      merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
      check_eq (inst := inst)]
    have hrec : ∀ loc, _ := fun loc => ih { slice := it.slice, i := it.i + 1 }
      { slice := it'.slice, i := it'.i + 1 } loc (by simp only; omega) hs (by simp only [hii])
    simp only [hrec]

/-- **\`multi_proof_positions_by\` depends only on the locations.** For any extractor that returns \`g x\`
on the item \`x\`, it computes what \`multi_proof_positions\` computes on the locations \`g x\`, including
failure and divergence. -/
theorem multi_proof_positions_by_eq_of (leaves : merkle.location.Location F)
    (items : Slice T) (items' : Slice (merkle.location.Location F))
    (hi : items'.val = items.val.map g) :
    merkle.proof.multi_proof_positions_by AI.FamilyInst inst leaves items c =
      merkle.proof.multi_proof_positions AI.FamilyInst leaves items' := by
  unfold merkle.proof.multi_proof_positions merkle.proof.multi_proof_positions_by
  obtain ⟨o, ho, hoa, hob⟩ := spec_exists (core.slice.Slice.split_first.spec items)
  obtain ⟨o', ho', hoa', hob'⟩ := spec_exists (core.slice.Slice.split_first.spec items')
  rw [ho, ho']
  simp only [Std.bind_ok]
  cases o with
  | none =>
    have h0 : o' = none := hoa'.mpr (by rw [hi, hoa.mp rfl]; rfl)
    subst h0; rfl
  | some p =>
    obtain ⟨x, tl⟩ := p
    obtain ⟨h1, h1l⟩ := hob x tl rfl
    cases o' with
    | none => have := hoa'.mp rfl; rw [hi, h1] at this; simp at this
    | some p' =>
      obtain ⟨x', tl'⟩ := p'
      obtain ⟨h2, h2l⟩ := hob' x' tl' rfl
      rw [hi, h1, List.map_cons, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      simp only [hg, Std.bind_ok, check_eq (inst := inst),
        merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
      have hrec : ∀ size loc, _ := fun size loc => loop0_eq (AI := AI) inst c g hg leaves size items items' hi _
        { slice := tl, i := 0 } { slice := tl', i := 0 } loc rfl h2.symm rfl
      simp [hrec, check_eq (inst := inst)]

end ByEq

/-- **\`verify_multi_inclusion_leaves\` reads the positions of \`multi_inputs\`.** The positions it computes
from the elements are those of \`multi_proof_positions\` for their locations. -/
theorem multi_proof_positions_by_eq {D E : Type} {LB : merkle.proof.LeafBytes E}
    (DI : commonware_cryptography.Digest D) (HI : merkle.hasher.Hasher H F D PT NT PHT)
    (leaves : merkle.location.Location F)
    (elements : Slice (merkle.location.Location F × E)) (locations : Slice (merkle.location.Location F))
    (hl : locations.val = elements.val.map Prod.fst) :
    merkle.proof.multi_proof_positions_by AI.FamilyInst
      (merkle.proof.Proof.verify_multi_inclusion_leaves.closure.Insts.CoreOpsFunctionFnTupleShared0PairLocationELocation
        AI.FamilyInst DI HI LB) leaves elements () =
      merkle.proof.multi_proof_positions AI.FamilyInst leaves locations :=
  multi_proof_positions_by_eq_of _ () Prod.fst (fun ⟨_, _⟩ => rfl) leaves elements locations hl

/-! ## The run of the iterator of peaks behind `FamilyNodes::peaks` -/

theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m <;> simp_all

/-- The iterator `it` of peaks of `AI.FamilyInst` lists exactly `peaks`, whose leaves start at `s`. -/
def Run (AI : assumed.AF F PT NT PHT) : PT → Nat → List element.Peak → Prop
  | it, _, [] => ∃ it', (NX AI.FamilyInst) it = ok (none, it')
  | it, s, pk :: ps => ∃ it', (NX AI.FamilyInst) it = ok (some ((pk.position, ()), pk.height), it') ∧
      pk.start.val = s ∧ pk.height.val < 64 ∧ s + 2 ^ pk.height.val ≤ Std.U64.max ∧
      assumed.IsNode AI (pk.position, ()) pk.height.val ∧ Run AI it' (s + 2 ^ pk.height.val) ps

theorem peaks_loop_run (m : Nat) : ∀ (it : PT) (start : Std.U64) (acc l : alloc.vec.Vec element.Peak),
    acc.val.length + m = 64 → assumed.Iter AI (m + 1) it →
    FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop AI it start acc
      = ok (some l) →
    ∃ rest, l.val = acc.val ++ rest ∧ l.val.length ≤ 64 ∧ Run AI it start.val rest := by
  induction m with
  | zero =>
    intro it start acc l hm iter h
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop] at h
    obtain ⟨⟨o, it'⟩, ho, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      simp at h; subst h
      exact ⟨[], by simp, by omega, it', ho⟩
    | some p =>
      obtain ⟨pos, ht⟩ := p
      have : (alloc.vec.Vec.len acc >= merkle.MAX_PINNED_NODES) = True := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      simp [this] at h
  | succ m ih =>
    intro it start acc l hm iter h
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop] at h
    obtain ⟨⟨o, it'⟩, ho, h⟩ := bind_eq_ok h
    obtain ⟨o1, it1, ho1, node, iter'⟩ := iter.next (by omega)
    rw [ho] at ho1
    simp only [Std.Result.ok.injEq, Prod.mk.injEq] at ho1
    obtain ⟨rfl, rfl⟩ := ho1
    cases o with
    | none =>
      simp at h; subst h
      exact ⟨[], by simp, by omega, it', ho⟩
    | some p =>
      have iter2 := iter' (by simp)
      obtain ⟨⟨pos, _⟩, ht⟩ := p
      have hlt : ¬(alloc.vec.Vec.len acc >= merkle.MAX_PINNED_NODES) := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      by_cases hb : ht >= core.num.U64.BITS
      · have hb2 : 64 ≤ ht.val := by simpa [core.num.U64.BITS] using hb
        simp [hlt, hb2] at h
      simp only [uncurry_apply_pair, hlt, hb, ite_false] at h
      obtain ⟨i1, h1, h⟩ := bind_eq_ok h
      have h1 : pos = i1 := by simpa [merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref] using h1
      obtain ⟨acc1, h2, h⟩ := bind_eq_ok h
      obtain ⟨i2, h3, h⟩ := bind_eq_ok h
      have hb' : ht.val < 64 := by simp [core.num.U64.BITS] at hb; scalar_tac
      obtain ⟨z, hz, hzv⟩ := one_shl_eq ht hb'
      rw [hz] at h3
      simp only [Std.Result.ok.injEq] at h3
      subst h3
      have hs := U64.checked_add_bv_spec start z
      cases hca : U64.checked_add start z with
      | none => simp [lift, hca] at h
      | some v =>
        rw [hca] at hs
        simp only [lift, hca, Std.bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch_some] at h
        have hpush := alloc.vec.Vec.push_spec acc ({ position := i1, height := ht, start } : element.Peak)
          (by scalar_tac)
        rw [h2] at hpush
        simp only [Std.WP.spec_ok] at hpush
        obtain ⟨rest, e1, e2, e3⟩ := ih it' v acc1 l (by rw [hpush]; simp; omega) iter2 h
        refine ⟨{ position := i1, height := ht, start } :: rest, by rw [e1, hpush]; simp, e2,
          it', ?_, rfl, hb', ?_, h1 ▸ node _ _ rfl, ?_⟩
        · rw [ho, h1]
        · rw [← hzv]; exact hs.1
        · simp only; rw [← hzv, ← hs.2.1]; exact e3

theorem nodes_peaks_run (asm : assumed.Assumed AI) {nodes : merkle.formal.environment.proof.FamilyNodes F H} {v : Std.U64}
    {l : alloc.vec.Vec element.Peak}
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes v =
      ok (some l)) :
    ∃ m size it, AI.FamilyInst.MAX_LEAVES = ok m ∧
      merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst (v, ()) = ok (.Ok size) ∧
      AI.FamilyInst.peaks size = ok it ∧ l.val.length ≤ 64 ∧ Run AI it 0 l.val := by
  unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks at hp
  rw [location_new_eq, Std.bind_ok] at hp
  obtain ⟨r, hr, hp⟩ := bind_eq_ok hp
  cases r with
  | Err e => simp at hp
  | Ok size =>
    simp only [Std.bind_ok, core.result.Result.ok_Ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch_some] at hp
    obtain ⟨it, hit, hp⟩ := bind_eq_ok hp
    have hm : ∃ m, AI.FamilyInst.MAX_LEAVES = ok m := by
      unfold merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
        merkle.location.Location.is_valid at hr
      obtain ⟨b, hb, -⟩ := bind_eq_ok hr
      obtain ⟨m, hm, -⟩ := bind_eq_ok hb
      exact ⟨m, hm⟩
    obtain ⟨m, hm⟩ := hm
    have hv : v.val ≤ m.1.val := by
      by_contra hv
      simp [merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from,
        merkle.location.Location.is_valid, hm, location_as_u64_eq, hv] at hr
    obtain ⟨p, it1, hp1, hit1, iter⟩ := asm.size (v, ()) m hm hv
    have hr1 : merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
        AI.FamilyInst (v, ()) = ok (.Ok p) := by
      simp [merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from,
        merkle.location.Location.is_valid, hm, location_as_u64_eq, hv, hp1]
    obtain rfl : size = p := by rw [hr] at hr1; simpa using hr1
    obtain rfl : it = it1 := by rw [hit] at hit1; simpa using hit1
    obtain ⟨rest, h1, h2, h3⟩ := peaks_loop_run 64 it _ _ _ (by simp) (iter.mono (by omega)) hp
    refine ⟨m, size, it, hm, hr, hit, h2, ?_⟩
    simp at h1
    rw [h1]; simpa using h3

section Positions

variable {hasher : H} (law : Lawful (NI AI HI)
  HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
  ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))

/-- `Family::children` of a node returns the positions that the lawful `FamilyNodes` gives, which are
nodes. -/
theorem childrenF_eq (asm : assumed.Assumed AI) (p : merkle.position.Position F) (h : Std.U32) (n : Nat)
    (hh : h.val = n + 1) (node : assumed.IsNode AI p (n + 1)) :
    AI.FamilyInst.children p h = ok (((childrenF law p.1 h).1, ()), ((childrenF law p.1 h).2, ())) ∧
      assumed.IsNode AI ((childrenF law p.1 h).1, ()) n ∧
      assumed.IsNode AI ((childrenF law p.1 h).2, ()) n := by
  obtain ⟨p, ⟨⟩⟩ := p
  obtain ⟨⟨l, ⟨⟩⟩, ⟨r, ⟨⟩⟩, hc, nl, nr⟩ := asm.children (p, ()) h n hh node
  have e := assumed.nodes_children_eq (HI := HI) { hasher, family := () } p h (by omega)
    (by rw [hh]; exact node) hc
  have e2 := (children_eq law p h).symm.trans e
  simp only [Std.Result.ok.injEq] at e2
  simp only [e2]
  exact ⟨hc, nl, nr⟩

include law

omit law in
theorem position_lt_eq (a b : merkle.position.Position F) :
    (merkle.position.Position.Insts.CoreCmpOrd AI.FamilyInst).partialOrdInst.lt a b =
      ok (decide (a.1.val < b.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
    merkle.position.Position.Insts.CoreCmpOrd,
    merkle.position.Position.Insts.CoreCmpPartialOrdPosition,
    merkle.position.Position.Insts.CoreCmpPartialOrdPosition.partial_cmp,
    merkle.position.Position.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.lt_body]
  exact compare_lt_iff_lt

omit law in
@[local step] theorem location_new.spec (v : Std.U64) :
    merkle.location.Location.new AI.FamilyInst v ⦃ x => x.1 = v ⦄ :=
  (Std.WP.spec_ok (p := fun x : merkle.location.Location F => x.1 = v) (v, ())).mpr rfl

omit law in
@[local step] theorem location_add.spec (l : merkle.location.Location F) (x : Std.U64)
    (h : l.1.val + x.val ≤ Std.U64.max) :
    merkle.location.Location.Insts.CoreOpsArithAddU64Location.add AI.FamilyInst l x
      ⦃ r => r.1.val = l.1.val + x.val ⦄ := by
  obtain ⟨i, u⟩ := l
  unfold merkle.location.Location.Insts.CoreOpsArithAddU64Location.add
  step*

/-- `Subtree::children` of a subtree of height `h + 1` whose leaves end by `u64::MAX`: two
subtrees of height `h` that split its leaves. -/
@[local step] theorem subtree_children.spec (asm : assumed.Assumed AI)
    (t : merkle.proof.Subtree F) (h : Nat) (node : assumed.IsNode AI t.pos (h + 1)) (hh : t.height.val = h + 1) (h64 : h + 1 < 64)
    (hs : t.leaf_start.1.val + 2 ^ (h + 1) ≤ Std.U64.max) :
    merkle.proof.Subtree.children AI.FamilyInst t ⦃ l r =>
      l.height.val = h ∧ r.height.val = h ∧ l.leaf_start.1.val = t.leaf_start.1.val ∧
      r.leaf_start.1.val = t.leaf_start.1.val + 2 ^ h ∧
      assumed.IsNode AI l.pos h ∧ assumed.IsNode AI r.pos h ⦄ := by
  obtain ⟨hc, nl, nr⟩ := childrenF_eq law asm t.pos t.height h hh node
  unfold merkle.proof.Subtree.children
  rw [hc]
  simp only [Std.bind_ok]
  step*

/-- `collect_multi_siblings_by` returns and pushes at most `height` positions per location, on a
subtree of height below 64 whose leaves end by `u64::MAX`. -/
@[local step] theorem collect_multi_siblings.spec (asm : assumed.Assumed AI) :
    ∀ (h : Nat) (t : merkle.proof.Subtree F) (locs : Slice (merkle.location.Location F))
      (out : alloc.vec.Vec (merkle.position.Position F)),
      assumed.IsNode AI t.pos h → t.height.val = h → h < 64 →
      t.leaf_start.1.val + 2 ^ h ≤ Std.U64.max →
      out.length + h * locs.length ≤ Std.Usize.max →
      merkle.proof.Subtree.collect_multi_siblings_by AI.FamilyInst (locIdFn AI) t locs () out
        ⦃ out' => out'.length ≤ out.length + h * locs.length ⦄ := by
  intro h
  induction h with
  | zero =>
    intro t locs out _ hh _ _ _
    rw [merkle.proof.Subtree.collect_multi_siblings_by]
    have : t.height = 0#u32 := by apply UScalar.eq_of_val_eq; simpa using hh
    simp [this]
  | succ h ih =>
    intro t locs out node hh h64 hs hout
    rw [merkle.proof.Subtree.collect_multi_siblings_by]
    have : ¬ t.height = 0#u32 := fun e => by rw [e] at hh; simp at hh
    simp only [this, ite_false]
    step with subtree_children.spec law asm t h node hh h64 hs
    step with core.slice.Slice.partition_point.spec_le_length
      (merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool
        AI.FamilyInst (locIdFn AI)) locs ((), right.leaf_start) (by
      intro ⟨_, p⟩ x _
      simp only [merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool,
        merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut,
        locIdFn,
        merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
        merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
        Std.bind_ok, location_lt_eq]
      simp)
    step*
    have hn : locs.length = left_items.length + right_items.length := by omega
    have e1 : (h + 1) * locs.length = h * left_items.length + h * right_items.length +
        left_items.length + right_items.length := by rw [hn]; ring
    have hl2 : left.leaf_start.1.val + 2 ^ h ≤ Std.U64.max := by
      rw [left_post]
      have := Nat.pow_succ 2 h
      omega
    have hr2 : right.leaf_start.1.val + 2 ^ h ≤ Std.U64.max := by
      rw [left_post1]
      have := Nat.pow_succ 2 h
      omega
    simp only [alloc.vec.Vec.length] at *
    have hb := b_post
    simp only [eq_iff_iff] at hb
    split
    · have hl0 : left_items.length = 0 := hb.mp ‹_›
      step*
      have hb1 := b1_post
      simp only [eq_iff_iff] at hb1
      split
      · simp
      · have hr0 : right_items.length ≠ 0 := fun e => ‹¬b1 = true› (hb1.mpr e)
        simp only [hl0, Nat.mul_zero] at e1
        step*
        · rw [x_post]; simp only [List.length_append, List.length_singleton]; omega
        · rw [x_post] at out2_post; simp only [List.length_append, List.length_singleton] at out2_post; omega
    · have hl0 : left_items.length ≠ 0 := fun e => ‹¬b = true› (hb.mpr e)
      step*
      have hb1 := b1_post
      simp only [eq_iff_iff] at hb1
      split
      · have hr0 : right_items.length = 0 := hb1.mp ‹_›
        simp only [hr0, Nat.mul_zero] at e1
        step*
        rw [out'_post]; simp only [List.length_append, List.length_singleton]; omega
      · have hr0 : right_items.length ≠ 0 := fun e => ‹¬b1 = true› (hb1.mpr e)
        step*
        · rw [x_post]; simp only [List.length_append, List.length_singleton]; omega
        · rw [x_post] at out2_post; simp only [List.length_append, List.length_singleton] at out2_post; omega
        · rw [out'_post, List.length_append, List.length_singleton]
          rw [x_post] at out2_post; simp only [List.length_append, List.length_singleton] at out2_post; omega

omit law in
@[local step] theorem subtree_leaf_end.spec (t : merkle.proof.Subtree F) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.leaf_end AI.FamilyInst t ⦃ r => r.1.val = t.leaf_start.1.val + 2 ^ t.height.val ⦄ := by
  unfold merkle.proof.Subtree.leaf_end
  step*

/-- The walk over the peaks of `multi_proof_positions` returns on a run of the iterator of peaks
that `FamilyNodes::peaks` accepts, when `63 * n + 64` positions fit in memory. -/
theorem multi_proof_positions_loop.spec (asm : assumed.Assumed AI) (ps : List element.Peak) :
    ∀ (it : PT) (k s : Nat), Run AI it s ps → k + ps.length ≤ 64 →
    ∀ (locations : Slice (merkle.location.Location F))
      (positions : alloc.vec.Vec (merkle.position.Position F))
      (remaining : Slice (merkle.location.Location F)) (leaf_start : merkle.location.Location F),
      leaf_start.1.val = s → remaining.length ≤ locations.length → k ≤ 64 →
      positions.length + 63 * remaining.length + (64 - k) ≤ 63 * locations.length + 64 →
      63 * locations.length + 64 ≤ Std.Usize.max →
      merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it locations () positions remaining leaf_start
        ⦃ _ => True ⦄ := by
  induction ps with
  | nil =>
    rintro it k s ⟨it', ho⟩ _ locations positions remaining leaf_start _ _ _ _ _
    rw [merkle.proof.multi_proof_positions_by_loop0_loop0]
    simp [ho]
  | cons pk ps ih =>
    rintro it k s ⟨it', ho, hst, hh, hb, node, tr⟩ hk locations positions remaining leaf_start hls hrem hk64 hinv hmax
    rw [merkle.proof.multi_proof_positions_by_loop0_loop0]
    simp only [List.length_cons] at hk
    generalize hpos : ((pk.position, ()) : merkle.position.Position F) = p at *
    generalize pk.height = h at *
    have ih := ih it' (k + 1) _ tr (by omega)
    simp only [ho, Std.bind_ok]
    step with subtree_leaf_end.spec { pos := p, height := h, leaf_start } hh (by simp only; omega) as ⟨ls1, hls1⟩
    step with core.slice.Slice.partition_point.spec_le_length
      (merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool
        AI.FamilyInst (locIdFn AI)) remaining ((), ls1) (by
      intro ⟨_, p⟩ x _
      simp only [merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool,
        merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut,
        locIdFn,
        merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
        merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
        Std.bind_ok, location_lt_eq]
      simp)
    step*
    have hls1' : ls1.1.val = s + 2 ^ h.val := by rw [hls1, hls]
    have hsel : 63 * selected.length + 63 * rest.length = 63 * remaining.length := by omega
    have hmul : h.val * selected.length ≤ 63 * selected.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hb' := b_post
    simp only [eq_iff_iff] at hb'
    simp only [alloc.vec.Vec.length] at *
    split
    · have h0 : selected.length = 0 := hb'.mp ‹_›
      step*
      all_goals first
        | omega
        | (rw [positions2_post]
           simp only [List.length_append, List.length_singleton]
           omega)
    · have h0 : selected.length ≠ 0 := fun e => ‹¬b = true› (hb'.mpr e)
      step with collect_multi_siblings.spec law asm h.val { pos := p, height := h, leaf_start } selected
        positions node rfl hh (by simp only; omega) (by simp only [alloc.vec.Vec.length]; omega)
      simp only [alloc.vec.Vec.length] at positions1_post
      step*
      all_goals first
        | omega
        | (rw [positions2_post]
           simp only [List.length_append, List.length_singleton]
           omega)


omit law in
/-- The bounds check of `multi_proof_positions_by` returns, and passes only a leaf location. -/
@[local step] theorem check_bounds.spec {mx : merkle.location.Location F} (hm : AI.FamilyInst.MAX_LEAVES = ok mx)
    (leaves l : merkle.location.Location F) :
    merkle.proof.multi_proof_positions_by.closure.Insts.CoreOpsFunctionFnTupleLocationResultTupleError.call
      AI.FamilyInst (locIdFn AI) leaves l ⦃ r => r = .Ok () → l.1.val < leaves.1.val ⦄ := by
  unfold merkle.proof.multi_proof_positions_by.closure.Insts.CoreOpsFunctionFnTupleLocationResultTupleError.call
    merkle.location.Location.checked_add
  obtain ⟨i, u⟩ := l
  have hs := U64.checked_add_bv_spec i 1#u64
  simp only [hm, location_as_u64_eq, Std.bind_ok, lift]
  cases hc : i.checked_add 1#u64 with
  | none =>
    simp [hc, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    rw [hc] at hs
    have hv1 : v.val = i.val + 1 := by simpa using hs.2.1
    by_cases hv : v.val ≤ mx.1.val
    · simp [hc, hv, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        merkle.location.Location.new, location_gt_eq]
      split
      · simp
      · simp; omega
    · simp [hc, hv, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The end of `multi_proof_positions`: the walk over the peaks, then the sort. -/
theorem positions_tail.spec (asm : assumed.Assumed AI) (locations : Slice (merkle.location.Location F))
    (leaf_start : merkle.location.Location F) (hls : leaf_start.1 = 0#u64) (it : PT)
    (ps : List element.Peak) (h64 : ps.length ≤ 64)
    (tr : Run AI it 0 ps) (hmax : 63 * locations.length + 64 ≤ Std.Usize.max) :
    (do
      let positions ← merkle.proof.multi_proof_positions_by_loop0_loop0 AI.FamilyInst (locIdFn AI) it locations ()
        (alloc.vec.Vec.new (merkle.position.Position F)) locations leaf_start
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut positions)
      let s1 ← core.slice.Slice.sort_unstable (merkle.position.Position.Insts.CoreCmpOrd AI.FamilyInst) s
      ok (core.result.Result.Ok (E := merkle.Error F) (deref_mut_back s1))) ⦃ _ => True ⦄ := by
  step with multi_proof_positions_loop.spec law asm ps it 0 0 tr (by omega) locations
    (alloc.vec.Vec.new (merkle.position.Position F)) locations leaf_start
    (by rw [hls]; rfl) le_rfl (by omega) (by simp [alloc.vec.Vec.length]) hmax
  simp only [alloc.vec.Vec.deref_mut, lift, Std.bind_ok]
  step with core.slice.Slice.sort_unstable.spec _ (fun x : merkle.position.Position F => x.1.val)
    _ (fun a _ b _ => position_lt_eq a b)

omit law in
theorem location_eq_eq (a b : merkle.location.Location F) :
    merkle.location.Location.Insts.CoreCmpPartialEqLocation.eq AI.FamilyInst a b = ok (decide (a.1 = b.1)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [merkle.location.Location.Insts.CoreCmpPartialEqLocation.eq]

/-- `locs` are strictly ascending. -/
abbrev AscLocs (locs : List (merkle.location.Location F)) : Prop :=
  List.IsChain (fun a b => a.1.val < b.1.val) locs

/-- The check of the locations of `multi_proof_positions` returns, and passes only strictly
ascending leaf locations. -/
theorem multi_proof_positions_loop0.spec (asm : assumed.Assumed AI) {mx : merkle.location.Location F} (hm : AI.FamilyInst.MAX_LEAVES = ok mx)
    (leaves : merkle.location.Location F)
    (locations : Slice (merkle.location.Location F)) (size : merkle.position.Position F)
    {it : PT} (hit : AI.FamilyInst.peaks size = ok it) (ps : List element.Peak) (h64 : ps.length ≤ 64)
    (tr : Run AI it 0 ps)
    (hmax : 63 * locations.length + 64 ≤ Std.Usize.max) :
    ∀ (n : Nat) (iter : core.slice.iter.Iter (merkle.location.Location F))
      (previous : merkle.location.Location F), iter.slice.length - iter.i = n →
      merkle.proof.multi_proof_positions_by_loop0 AI.FamilyInst (locIdFn AI) iter leaves locations () size previous
        ⦃ r => (∃ qs, r = .Ok qs) → AscLocs (previous :: iter.slice.val.drop iter.i) ∧
          ∀ l ∈ iter.slice.val.drop iter.i, l.1.val < leaves.1.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro iter previous hn
    have hge : ¬ iter.i < iter.slice.length := by omega
    have hd : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (by simp only [Slice.length] at hge; omega)
    rw [merkle.proof.multi_proof_positions_by_loop0, hd]
    simp only [next_none _ hge, Std.bind_ok, uncurry_apply_pair, location_new_eq, hit]
    apply Std.WP.spec_mono (positions_tail.spec law asm locations _ rfl it ps h64 tr hmax)
    intro r _ _
    exact ⟨List.isChain_singleton _, by simp⟩
  | succ n ih =>
    intro iter previous hn
    have hlt : iter.i < iter.slice.length := by omega
    have hd : iter.slice.val.drop iter.i = iter.slice.val[iter.i]'hlt :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [merkle.proof.multi_proof_positions_by_loop0, hd]
    simp only [next_some _ hlt, Std.bind_ok, uncurry_apply_pair,
      merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call]
    generalize iter.slice.val[iter.i]'hlt = loc at *
    simp only [location_eq_eq, location_lt_eq, Std.bind_ok]
    split
    · simp
    · rename_i hne
      split
      · simp
      · rename_i hge
        obtain ⟨r, hr, hrp⟩ := spec_exists (check_bounds.spec hm leaves loc)
        rw [hr]
        cases r with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok u =>
          simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
          apply Std.WP.spec_mono (ih { slice := iter.slice, i := iter.i + 1 } loc (by simp only; omega))
          intro r hr2 hq
          obtain ⟨h1, h2⟩ := hr2 hq
          refine ⟨List.isChain_cons_cons.mpr ⟨?_, h1⟩, ?_⟩
          · simp only [decide_eq_true_eq] at hne hge
            have : loc.1.val ≠ previous.1.val := fun e => hne (UScalar.eq_of_val_eq e)
            omega
          · intro l hl
            rcases List.mem_cons.mp hl with rfl | hl
            · exact hrp rfl
            · exact h2 l hl

/-- **`multi_proof_positions` returns** at a leaf count at which `FamilyNodes::peaks` lists peaks, when
`63 * n + 64` positions fit in memory, and rejects locations that do not ascend strictly or are not
those of leaves. -/
theorem multi_proof_positions.spec (asm : assumed.Assumed AI) (nodes : merkle.formal.environment.proof.FamilyNodes F H)
    (leaves : merkle.location.Location F) (locations : Slice (merkle.location.Location F))
    (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes leaves.1 =
      ok (some l))
    (hn : locations.length < Std.Usize.max / 64) :
    merkle.proof.multi_proof_positions AI.FamilyInst leaves locations ⦃ r => (∃ qs, r = .Ok qs) →
      locations.val ≠ [] ∧ AscLocs locations.val ∧ ∀ l ∈ locations.val, l.1.val < leaves.1.val ⦄ := by
  have hmax : 63 * locations.length + 64 ≤ Std.Usize.max := by omega
  obtain ⟨mx, size, it, hm, hs, hit, h64, tr⟩ := nodes_peaks_run asm hp
  unfold merkle.proof.multi_proof_positions merkle.proof.multi_proof_positions_by
  obtain ⟨o, ho, hoa, hob⟩ := spec_exists (core.slice.Slice.split_first.spec locations)
  rw [ho]
  cases o with
  | none => simp
  | some p =>
    obtain ⟨first, rest⟩ := p
    obtain ⟨h1, -⟩ := hob first rest rfl
    simp only [Std.bind_ok, merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call]
    obtain ⟨r, hr, hrp⟩ := spec_exists (check_bounds.spec hm leaves first)
    cases r with
    | Err e => simp [hr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok u =>
      have hs' : merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst leaves =
        ok (.Ok size) := hs
      simp [hr, core.result.Result.Insts.CoreOpsTry.branch, hs',
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, -forall_exists_index, -List.mem_cons]
      apply Std.WP.spec_mono (multi_proof_positions_loop0.spec law asm hm leaves locations size hit _ h64 tr hmax _
        { slice := rest, i := 0 } first rfl)
      intro r hr2 hq
      obtain ⟨h2, h3⟩ := hr2 hq
      simp only [List.drop_zero] at h2 h3
      rw [h1]
      refine ⟨by simp, h2, ?_⟩
      intro a v hl
      rcases List.mem_cons.mp hl with hl | hl
      · rw [← hl] at hrp; exact hrp rfl
      · exact h3 _ hl

end Positions

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.proof.Subtree.reconstruct_multi.closure_1

/-! ## `Subtree::reconstruct_multi` computes `rebuildMN` -/

section Rebuild

variable {F H PT NT PHT : Type _} {D E E' T3 : Type}
  {AI : assumed.AF F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}
  {hasher : H} (law : Lawful (NI AI HI)
  HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
  ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))

/-- `leaf_digest` returns the digest that the lawful `FamilyNodes` gives. -/
theorem leafF_eq (p : merkle.position.Position F) (e : Slice Std.U8) :
    HI.leaf_digest hasher p e = ok (leafF law p.1 e) := by
  have := leaf_eq law p.1 e
  simpa only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.leaf_digest,
    merkle.position.Position.new, Std.bind_ok] using this

/-- `node_digest` returns the digest that the lawful `FamilyNodes` gives. -/
theorem nodeF_eq (p : merkle.position.Position F) (a b : D) :
    HI.node_digest hasher p a b = ok (nodeF law p.1 a b) := by
  have := node_eq law p.1 a b
  simpa only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.node_digest,
    merkle.position.Position.new, Std.bind_ok] using this

theorem children_run (asm : assumed.Assumed AI) (t : merkle.proof.Subtree F) (n : Nat)
    (node : assumed.IsNode AI t.pos (n + 1)) (hn : t.height.val = n + 1) (h64 : n + 1 < 64)
    (hs : t.leaf_start.1.val + 2 ^ (n + 1) ≤ Std.U64.max) :
    ∃ (ch : Std.U32) (mid : merkle.location.Location F), merkle.proof.Subtree.children AI.FamilyInst t =
      ok ({ pos := ((childrenN law t.pos.1 (n + 1)).1, ()), height := ch, leaf_start := t.leaf_start },
        { pos := ((childrenN law t.pos.1 (n + 1)).2, ()), height := ch, leaf_start := mid }) ∧
      ch.val = n ∧ mid.1.val = t.leaf_start.1.val + 2 ^ n ∧
      assumed.IsNode AI ((childrenN law t.pos.1 (n + 1)).1, ()) n ∧
      assumed.IsNode AI ((childrenN law t.pos.1 (n + 1)).2, ()) n := by
  have hp := Nat.pow_succ 2 n
  obtain ⟨ch, hch, hcv⟩ := spec_exists (show (t.height - 1#u32 : Result Std.U32) ⦃ r => r.val = n ⦄ by
    step*)
  obtain ⟨z, hz, hzv⟩ := one_shl_eq ch (by omega)
  obtain ⟨mid, hm, hmv⟩ := spec_exists (location_add.spec (AI := AI) t.leaf_start z (by rw [hzv, hcv]; omega))
  obtain ⟨hc, nl, nr⟩ := childrenF_eq law asm t.pos t.height n hn node
  rw [← hn, childrenN_eq]
  refine ⟨ch, mid, ?_, hcv, by rw [hmv, hzv, hcv], nl, nr⟩
  unfold merkle.proof.Subtree.children
  rw [hc]
  simp [hch, hz, hm]

variable {LB : merkle.proof.LeafBytes E} {AE : merkle.formal.environment.proof.LeafBytes E'}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

theorem rebuildMN_succ (inputs : multi.Multi E' D) (p : Std.U64) (n f lo hi : Nat) (h64 : n + 1 < 64)
    (hf : f + 2 ^ (n + 1) ≤ Std.U64.max) (hlt : lo < hi) (hhi : hi ≤ inputs.elements.length) :
    rebuildMN law ae inputs p (n + 1) f lo hi =
      match childMN law ae inputs (childrenN law p (n + 1)).1 n f lo
          (splitN inputs.locations.val lo hi (f + 2 ^ n))
          (decide (splitN inputs.locations.val lo hi (f + 2 ^ n) < hi)) with
      | none => none
      | some l =>
        match childMN law ae inputs (childrenN law p (n + 1)).2 n (f + 2 ^ n)
            (splitN inputs.locations.val lo hi (f + 2 ^ n)) hi
            (decide (lo < splitN inputs.locations.val lo hi (f + 2 ^ n))) with
        | none => none
        | some r => some (nodeF law p l r) := by
  have hp := Nat.pow_succ 2 n
  rw [rebuildMN, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp only [Nat.add_sub_cancel]; omega)]
  simp only [Nat.add_sub_cancel, childMN]
  rfl

/-- The partition point of a bound among the selected elements `lo..hi` is `splitN`. -/
theorem part_split {P : Type} (inst : core.ops.function.FnMut P (merkle.location.Location F × E) Bool) (c : P)
    (bound : Std.U64) (hc : ∀ x, inst.call_mut c x = ok (decide (x.1.1.val < bound.val), c))
    (els : List (merkle.location.Location F × E)) (locs : List Std.U64)
    (hL : locs = els.map (fun x => x.1.1)) (sl : Sorted locs)
    (lo hi : Nat) (le : lo ≤ hi) (hhi : hi ≤ els.length)
    (sel : Slice (merkle.location.Location F × E)) (hsel : sel.val = (els.drop lo).take (hi - lo)) :
    ∃ i a b, core.slice.Slice.partition_point inst sel c = ok i ∧
      core.slice.Slice.split_at sel i = ok (a, b) ∧
      lo + i.val = splitN locs lo hi bound.val ∧
      a.val = (els.drop lo).take (splitN locs lo hi bound.val - lo) ∧
      b.val = (els.drop (splitN locs lo hi bound.val)).take (hi - splitN locs lo hi bound.val) := by
  have hm : sel.val.map (fun x => x.1.1) = (locs.drop lo).take (hi - lo) := by
    rw [hsel, hL, List.map_take, List.map_drop]
  have hll : locs.length = els.length := by rw [hL, List.length_map]
  obtain ⟨i, h1, h2, h3⟩ := spec_exists (core.slice.Slice.partition_point.spec inst sel c
    (fun x => decide (x.1.1.val < bound.val)) (fun x _ => hc x) (by
      intro i j hi' hj hij hp
      have := partition_part locs sl lo hi _ hm bound i j (by simpa [Slice.length] using hi')
        (by simpa [Slice.length] using hj) hij
      simp only [List.getElem_map] at this
      simpa using this (by simpa using hp)))
  have hi2 : lo + i.val = splitN locs lo hi bound.val := by
    apply partition_split_hi locs sl lo hi le (by omega) _ hm bound
    rw [h2, List.takeWhile_map, List.length_map]
    rfl
  obtain ⟨a, b, -, -, e1, -, e2, e3, -, -⟩ := split_at_map id sel sel (by simp) i h3
  have bd := splitN_bounds locs lo hi bound.val le
  refine ⟨i, a, b, h1, e1, hi2, ?_, ?_⟩
  · rw [e2, hsel, List.take_take, ← hi2]
    congr 1; omega
  · rw [e3, hsel, List.drop_take, List.drop_drop, ← hi2]
    congr 1; omega

/-- What production rebuilds, `o`, is what the model rebuilds, `m`, or nothing. -/
def Sub (o m : Option D) : Prop := ∀ d, o = some d → m = some d

/-- The digest the proof lists at `p`, if any, is the rebuilt digest `o`, if any. -/
def Matches (inputs : multi.Multi E' D) (p : Std.U64) (o : Option D) : Prop :=
  ∀ w d, witnessN inputs p.val = some w → o = some d → w = d

/-- Below the subtree at `p`, the proof lists the rebuilt digest wherever `reconstruct_multi`
compares the two: at each child that holds selected elements and whose sibling does too. -/
def AgreeMN (inputs : multi.Multi E' D) : Nat → Std.U64 → Nat → Nat → Nat → Prop
  | 0, _, _, _, _ => True
  | n + 1, p, f, lo, hi =>
    (lo < splitN inputs.locations.val lo hi (f + 2 ^ n) →
      AgreeMN inputs n (childrenN law p (n + 1)).1 f lo (splitN inputs.locations.val lo hi (f + 2 ^ n)) ∧
      (splitN inputs.locations.val lo hi (f + 2 ^ n) < hi →
        Matches inputs (childrenN law p (n + 1)).1 (rebuildMN law ae inputs (childrenN law p (n + 1)).1 n f lo
          (splitN inputs.locations.val lo hi (f + 2 ^ n))))) ∧
    (splitN inputs.locations.val lo hi (f + 2 ^ n) < hi →
      AgreeMN inputs n (childrenN law p (n + 1)).2 (f + 2 ^ n) (splitN inputs.locations.val lo hi (f + 2 ^ n)) hi ∧
      (lo < splitN inputs.locations.val lo hi (f + 2 ^ n) →
        Matches inputs (childrenN law p (n + 1)).2 (rebuildMN law ae inputs (childrenN law p (n + 1)).2 n (f + 2 ^ n)
          (splitN inputs.locations.val lo hi (f + 2 ^ n)) hi)))

/-- `AgreeMN` below each of `peaks`, the selected elements from `lo` on going to the peaks that hold
them, and at each peak that holds some but not all of the selected elements. -/
def AgreePeaks (inputs : multi.Multi E' D) : List element.Peak → Nat → Prop
  | [], _ => True
  | pk :: rest, lo =>
    (lo < splitN inputs.locations.val lo inputs.locations.length (pk.start.val + 2 ^ pk.height.val) →
      AgreeMN law ae inputs pk.height.val pk.position pk.start.val lo
        (splitN inputs.locations.val lo inputs.locations.length (pk.start.val + 2 ^ pk.height.val)) ∧
      (splitN inputs.locations.val lo inputs.locations.length (pk.start.val + 2 ^ pk.height.val) - lo ≠
          inputs.locations.length →
        Matches inputs pk.position (rebuildMN law ae inputs pk.position pk.height.val pk.start.val lo
          (splitN inputs.locations.val lo inputs.locations.length (pk.start.val + 2 ^ pk.height.val))))) ∧
    AgreePeaks inputs rest
      (splitN inputs.locations.val lo inputs.locations.length (pk.start.val + 2 ^ pk.height.val))

/-- `==` and `!=` say that each of `ds` equals itself. -/
def Refl (HI : merkle.hasher.Hasher H F D PT NT PHT) (ds : List D) : Prop :=
  ∀ d ∈ ds, (EQ HI) d d = ok true ∧ (NE HI) d d = ok false

theorem witnessN_mem (inputs : multi.Multi E' D) (q : Nat) (w : D) (h : witnessN inputs q = some w) :
    w ∈ inputs.digests.val := by
  unfold witnessN at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      rw [← h]; exact List.getElem_mem _
    · simp at h
  · simp at h

/-- The inputs of `multi_root` that stand for `elements` and the proof digests that the closure `w`
looks up: the same locations and element bytes in the same order, and the same witnesses. -/
structure Stands (W : core.ops.function.Fn T3 (merkle.position.Position F) (Option D)) (w : T3)
    (inputs : multi.Multi E' D) (elements : List (merkle.location.Location F × E)) : Prop where
  wf : WfInputs inputs
  locs : inputs.locations.val = elements.map (fun x => x.1.1)
  bytes : ∀ i (h : i < elements.length) (h' : i < inputs.elements.val.length) (scratch : alloc.vec.Vec Std.U8),
    ∃ scratch', LB.as_bytes elements[i].2 scratch = ok (elemF ae (inputs.elements.val[i]'h'), scratch')
  witness : ∀ p, W.call w p = ok (witnessN inputs p.1.val)

theorem Stands.len {W : core.ops.function.Fn T3 (merkle.position.Position F) (Option D)} {w : T3}
    {inputs : multi.Multi E' D} {elements : List (merkle.location.Location F × E)}
    (st : Stands (LB := LB) ae W w inputs elements) : inputs.elements.length = elements.length := by
  rw [← st.wf.len, Slice.length, st.locs, List.length_map]

/-- `reconstruct_multi` returns, and rebuilds only the digest `rebuildMN` rebuilds; it rebuilds the
same if the proof lists the rebuilt digest wherever the two are compared. -/
theorem reconstruct_multi_eq (asm : assumed.Assumed AI) (ne_ok : ∀ a b, ∃ v, (NE HI) a b = ok v)
    {W : core.ops.function.Fn T3 (merkle.position.Position F) (Option D)} {w : T3}
    {inputs : multi.Multi E' D} {elements : List (merkle.location.Location F × E)}
    (st : Stands (LB := LB) ae W w inputs elements) (n : Nat) :
    ∀ (t : merkle.proof.Subtree F) (lo hi : Nat) (sel : Slice (merkle.location.Location F × E))
      (scratch : alloc.vec.Vec Std.U8),
      assumed.IsNode AI t.pos n → t.height.val = n → n < 64 →
      t.leaf_start.1.val + 2 ^ n ≤ Std.U64.max → lo < hi →
      hi ≤ elements.length → sel.val = (elements.drop lo).take (hi - lo) →
      ∃ o scratch', merkle.proof.Subtree.reconstruct_multi AI.FamilyInst HI LB W t hasher sel w scratch =
          ok (o, scratch') ∧
        Sub o (rebuildMN law ae inputs t.pos.1 n t.leaf_start.1.val lo hi) ∧
        (Refl HI inputs.digests.val → AgreeMN law ae inputs n t.pos.1 t.leaf_start.1.val lo hi →
          o = rebuildMN law ae inputs t.pos.1 n t.leaf_start.1.val lo hi) := by
  have hlen := st.len
  induction n with
  | zero =>
    intro t lo hi sel scratch node hn h64 hs hlt hhi hsel
    have hsl : sel.length = hi - lo := by
      rw [Slice.length, hsel, List.length_take, List.length_drop]; omega
    suffices h : ∃ scratch', merkle.proof.Subtree.reconstruct_multi AI.FamilyInst HI LB W t hasher sel w scratch =
        ok (rebuildMN law ae inputs t.pos.1 0 t.leaf_start.1.val lo hi, scratch') by
      obtain ⟨s', h⟩ := h
      exact ⟨_, s', h, fun _ h => h, fun _ _ => rfl⟩
    rw [merkle.proof.Subtree.reconstruct_multi, rebuildMN, dite_eq_right (by omega), ite_eq_left rfl]
    have : t.height = 0#u32 := by apply UScalar.eq_of_val_eq; simpa using hn
    simp only [this, ite_true]
    by_cases h1 : hi - lo = 1
    · have h1' : sel.len = 1#usize := by apply UScalar.eq_of_val_eq; rw [Slice.len_val, hsl, h1]; rfl
      have h0 : sel.val[0]? = some (elements[lo]'(by omega)) := by
        rw [hsel, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero,
          List.getElem?_eq_getElem (by omega)]
      obtain ⟨s', hs'⟩ := st.bytes lo (by omega) (by simp only [Slice.length] at hlen; omega) scratch
      have hix : Slice.index_usize sel 0#usize = ok (elements[lo]'(by omega)) := by
        unfold Slice.index_usize
        have : sel[0#usize]? = some (elements[lo]'(by omega)) := h0
        rw [this]
      simp only [h1', ite_true, hix, Std.bind_ok, h1, ne_eq, not_true, ite_false]
      refine ⟨s', ?_⟩
      rw [show elements[lo]'(by omega) = ((elements[lo]'(by omega)).1, (elements[lo]'(by omega)).2) from rfl]
      simp only [uncurry_apply_pair, hs', Std.bind_ok, leafF_eq law]
    · have h1' : ¬ sel.len = 1#usize := by
        intro h; apply h1; rw [← hsl, ← Slice.len_val, h]; rfl
      simp [h1', h1]
  | succ n ih =>
    have child : ∀ (t : merkle.proof.Subtree F) (lo hi : Nat) (sel : Slice (merkle.location.Location F × E))
      (sib : Bool) (scratch : alloc.vec.Vec Std.U8),
      assumed.IsNode AI t.pos n → t.height.val = n → n < 64 →
      t.leaf_start.1.val + 2 ^ n ≤ Std.U64.max → lo ≤ hi →
      hi ≤ elements.length → sel.val = (elements.drop lo).take (hi - lo) →
      ∃ o scratch', merkle.proof.Subtree.reconstruct_multi.closure_1.Insts.CoreOpsFunctionFnTupleSubtreeShared2SlicePairLocationEBoolMut3VecU8Option.call
          AI.FamilyInst HI LB W (w, hasher) (t, sel, sib, scratch) = ok (o, scratch') ∧
        Sub o (childMN law ae inputs t.pos.1 n t.leaf_start.1.val lo hi sib) ∧
        (Refl HI inputs.digests.val →
          (lo < hi → AgreeMN law ae inputs n t.pos.1 t.leaf_start.1.val lo hi ∧
            (sib = true → Matches inputs t.pos.1 (rebuildMN law ae inputs t.pos.1 n t.leaf_start.1.val lo hi))) →
          o = childMN law ae inputs t.pos.1 n t.leaf_start.1.val lo hi sib) := by
      intro t lo hi sel sib scratch node hn h64 hs hle hhi hsel
      have hsl : sel.length = hi - lo := by
        rw [Slice.length, hsel, List.length_take, List.length_drop]; omega
      unfold merkle.proof.Subtree.reconstruct_multi.closure_1.Insts.CoreOpsFunctionFnTupleSubtreeShared2SlicePairLocationEBoolMut3VecU8Option.call
      by_cases h0 : hi ≤ lo
      · refine ⟨witnessN inputs t.pos.1.val, scratch, ?_, ?_, ?_⟩
        · have : sel.val = [] := List.length_eq_zero_iff.mp (by rw [Slice.length] at hsl; omega)
          simp [core.slice.Slice.is_empty, this, st.witness]
        · intro d h; simpa [childMN, pickN, h0] using h
        · intro _ _; simp [childMN, pickN, h0]
      · have h1 : ¬ sel.val = [] := fun e => by rw [Slice.length, e, List.length_nil] at hsl; omega
        obtain ⟨o, s', hr, hsub, hag⟩ := ih t lo hi sel scratch node hn h64 hs (by omega) hhi hsel
        simp only [childMN, pickN, h0, decide_false, Bool.false_eq_true, ite_false]
        cases o with
        | none =>
          refine ⟨none, s', by simp [core.slice.Slice.is_empty, h1, hr], fun _ h => by simp at h, ?_⟩
          intro hrefl ha
          rw [← hag hrefl (ha (by omega)).1]
        | some d =>
          have hd := hsub d rfl
          rw [hd]
          cases sib with
          | false =>
            exact ⟨some d, s', by simp [core.slice.Slice.is_empty, h1, hr], fun _ h => by simpa using h,
              fun _ _ => by simp⟩
          | true =>
            cases hw : witnessN inputs t.pos.1.val with
            | none =>
              exact ⟨none, s', by simp [core.slice.Slice.is_empty, h1, hr, st.witness, hw],
                fun _ h => by simp at h, fun _ _ => by simp⟩
            | some v =>
              obtain ⟨r, hr1⟩ := ne_ok v d
              cases r with
              | false =>
                exact ⟨some d, s', by simp [core.slice.Slice.is_empty, h1, hr, st.witness, hw, hr1],
                  fun _ h => by simpa using h, fun _ _ => by simp⟩
              | true =>
                refine ⟨none, s', by simp [core.slice.Slice.is_empty, h1, hr, st.witness, hw, hr1],
                  fun _ h => by simp at h, ?_⟩
                intro hrefl ha
                have e := (ha (by omega)).2 rfl v d hw rfl
                subst e
                rw [(hrefl v (witnessN_mem inputs _ v hw)).2] at hr1
                simp at hr1
    intro t lo hi sel scratch node hn h64 hs hlt hhi hsel
    have hp := Nat.pow_succ 2 n
    obtain ⟨ch, mid, hc, hch, hmid, nl, nr⟩ := children_run law asm t n node hn h64 hs
    have h0 : ¬ t.height = 0#u32 := fun e => by rw [e] at hn; simp at hn
    rw [merkle.proof.Subtree.reconstruct_multi, rebuildMN_succ law ae inputs _ n _ lo hi h64 hs hlt (by omega)]
    simp only [AgreeMN]
    obtain ⟨i, a, b, h1, h2, -, ha, hb⟩ := part_split
      (merkle.proof.Subtree.reconstruct_multi.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairLocationEBool
        AI.FamilyInst HI LB W) mid mid.1 (by
          rintro ⟨x, e⟩
          simp only [merkle.proof.Subtree.reconstruct_multi.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairLocationEBool.call_mut,
            location_lt_eq, Std.bind_ok]
          rfl)
      elements inputs.locations.val st.locs st.wf.locs lo hi (by omega) hhi sel hsel
    rw [hmid] at ha hb
    have bd := splitN_bounds inputs.locations.val lo hi (t.leaf_start.1.val + 2 ^ n) (by omega)
    generalize splitN inputs.locations.val lo hi (t.leaf_start.1.val + 2 ^ n) = m at *
    have hal : a.length = m - lo := by
      rw [Slice.length, ha, List.length_take, List.length_drop]; omega
    have hbl : b.length = hi - m := by
      rw [Slice.length, hb, List.length_take, List.length_drop]; omega
    obtain ⟨o1, s1, hs1, sub1, ag1⟩ := child { pos := ((childrenN law t.pos.1 (n + 1)).1, ()), height := ch, leaf_start := t.leaf_start }
      lo m a (decide (m < hi)) scratch nl hch (by omega) (by simp only; omega) bd.1 (by omega) ha
    simp only [h0, ite_false, hc, Std.bind_ok, uncurry_apply_pair, h1, h2, core.slice.Slice.is_empty, hal, hbl]
    have e1 : (decide (¬ (decide (hi - m = 0)) = true)) = decide (m < hi) := by
      by_cases h : m < hi <;> simp <;> omega
    have e2 : (decide (¬ (decide (m - lo = 0)) = true)) = decide (lo < m) := by
      by_cases h : lo < m <;> simp <;> omega
    simp only [e1, e2, hs1, Std.bind_ok]
    simp only [decide_eq_true_eq] at ag1
    cases o1 with
    | none =>
      refine ⟨none, s1, by simp, fun _ h => by simp at h, ?_⟩
      intro hrefl ha
      rw [← ag1 hrefl ha.1]
    | some l =>
      rw [sub1 l rfl]
      obtain ⟨o2, s2, hs2, sub2, ag2⟩ := child { pos := ((childrenN law t.pos.1 (n + 1)).2, ()), height := ch, leaf_start := mid }
        m hi b (decide (lo < m)) s1 nr hch (by omega) (by simp only; omega) bd.2 hhi hb
      simp only [hmid, decide_eq_true_eq] at hs2 sub2 ag2
      cases o2 with
      | none =>
        refine ⟨none, s2, by simp [hs2], fun _ h => by simp at h, ?_⟩
        intro hrefl ha
        simp only [← ag2 hrefl ha.2]
      | some r =>
        simp only [sub2 r rfl]
        exact ⟨some (nodeF law t.pos.1 l r), s2, by simp [hs2, nodeF_eq law], fun _ h => h, fun _ _ => rfl⟩

/-- An honest proof satisfies `AgreeMN`: see `rebuildMN_reads`. -/
theorem agreeMN_reads (els : List E') (inputs : multi.Multi E' D)
    (entries : List (Std.U64 × D)) (hl : Lists inputs entries) (hc : Chosen ae els inputs)
    (hels : els.length ≤ Std.U64.max) (n : Nat) :
    ∀ (p : Std.U64) (f lo hi : Nat), n < 64 → f + 2 ^ n ≤ els.length → lo < hi →
      hi ≤ inputs.locations.length →
      (∀ j (hj : j < inputs.locations.length), lo ≤ j → j < hi →
        f ≤ inputs.locations.val[j].val ∧ inputs.locations.val[j].val < f + 2 ^ n) →
      (∀ e ∈ readsMN law (elemOf ae els) inputs.locations.val p n f lo hi, e ∈ entries) →
      AgreeMN law ae inputs n p f lo hi := by
  have s := sorted_of_asc _ hc.asc
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro p f lo hi hn hf hlh hhi hloc hent
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have bd := splitN_bounds inputs.locations.val lo hi (f + 2 ^ n) (by omega)
    have P := splitN_part inputs.locations.val s lo hi (f + 2 ^ n) (by omega) (by omega)
    rw [readsMN] at hent
    rw [AgreeMN]
    generalize splitN inputs.locations.val lo hi (f + 2 ^ n) = m at bd P hent ⊢
    have PL : ∀ j (hj : j < inputs.locations.length), lo ≤ j → j < m →
        f ≤ inputs.locations.val[j].val ∧ inputs.locations.val[j].val < f + 2 ^ n := by
      intro j hj h1 h2
      have a := P.1 j hj h1 h2
      have b := hloc j hj h1 (by omega)
      omega
    have PR : ∀ j (hj : j < inputs.locations.length), m ≤ j → j < hi →
        f + 2 ^ n ≤ inputs.locations.val[j].val ∧ inputs.locations.val[j].val < f + 2 ^ n + 2 ^ n := by
      intro j hj h1 h2
      have a := P.2 j hj h1 h2
      have b := hloc j hj (by omega) h2
      omega
    refine ⟨fun h => ⟨ih _ _ _ _ (by omega) (by omega) h (by omega) PL
        (fun e he => hent e (by simp [h, he])), fun h2 => ?_⟩,
      fun h => ⟨ih _ _ _ _ (by omega) (by omega) h hhi PR
        (fun e he => hent e (by simp [h, he])), fun h2 => ?_⟩⟩
    · intro w d hw hd
      rw [witnessN_entry inputs entries hl _ _ (hent _ (by simp [h2]; exact Or.inr (Or.inl rfl)))] at hw
      rw [rebuildMN_reads law ae els inputs entries hl hc hels n _ _ _ _ (by omega) (by omega) h (by omega) PL
        (fun e he => hent e (by simp [h, he]))] at hd
      exact Option.some.inj (hw.symm.trans hd)
    · intro w d hw hd
      rw [witnessN_entry inputs entries hl _ (treeN law (elemOf ae els) (childrenN law p (n + 1)).2 n (f + 2 ^ n))
        (hent _ (by simp [h2]))] at hw
      rw [rebuildMN_reads law ae els inputs entries hl hc hels n _ _ _ _ (by omega) (by omega) h hhi PR
        (fun e he => hent e (by simp [h, he]))] at hd
      exact Option.some.inj (hw.symm.trans hd)

/-- **An honest proof satisfies `AgreePeaks`**, the hypothesis `hwit` of
`verify_multi_inclusion_of_multi_root`, under the hypotheses of `multiPeaksN_reads`: it lists the honest
digest of every node that `multi_root` reads. -/
theorem agreePeaks_reads (els : List E') (inputs : multi.Multi E' D)
    (entries : List (Std.U64 × D)) (hl : Lists inputs entries) (hc : Chosen ae els inputs)
    (hels : els.length ≤ Std.U64.max) (peaks : List element.Peak) :
    ∀ (lo x n : Nat), ValidFrom peaks x n → n ≤ els.length → lo ≤ inputs.locations.length →
      (∀ j (hj : j < inputs.locations.length), lo ≤ j → x ≤ inputs.locations.val[j].val ∧
        inputs.locations.val[j].val < n) →
      (∀ e ∈ peakReadsN law (elemOf ae els) inputs.locations.val peaks lo, e ∈ entries) →
      AgreePeaks law ae inputs peaks lo := by
  induction peaks with
  | nil => intros; trivial
  | cons pk rest ih =>
    intro lo x n hv hn hlo hlocs hent
    simp only [ValidFrom] at hv
    obtain ⟨hst, hh, hmax, hv'⟩ := hv
    have hle := validFrom_le _ _ _ hv'
    have bd := splitN_bounds inputs.locations.val lo inputs.locations.length (pk.start.val + 2 ^ pk.height.val) hlo
    have P := splitN_part inputs.locations.val (sorted_of_asc _ hc.asc) lo inputs.locations.length
      (pk.start.val + 2 ^ pk.height.val) hlo (by simp [Slice.length])
    rw [peakReadsN] at hent
    rw [AgreePeaks]
    simp only [Slice.length] at *
    generalize splitN inputs.locations.val lo inputs.locations.val.length (pk.start.val + 2 ^ pk.height.val) = hi
      at bd P hent ⊢
    have PL : ∀ j (hj : j < inputs.locations.val.length), lo ≤ j → j < hi →
        pk.start.val ≤ inputs.locations.val[j].val ∧
          inputs.locations.val[j].val < pk.start.val + 2 ^ pk.height.val := by
      intro j hj h1 h2
      have a := P.1 j hj h1 h2
      have b := hlocs j hj h1
      omega
    refine ⟨fun h => ⟨agreeMN_reads law ae els inputs entries hl hc hels _ _ _ _ _ hh (by omega) h bd.2 PL
      (fun e he => hent e (by simp [h, he])), fun h2 => ?_⟩, ?_⟩
    · intro w d hw hd
      rw [witnessN_entry inputs entries hl _ (peakDigestN law (elemOf ae els) pk) (hent _ (by simp [h2]))] at hw
      rw [rebuildMN_reads law ae els inputs entries hl hc hels _ _ _ _ _ hh (by omega) h bd.2 PL
        (fun e he => hent e (by simp [h, he]))] at hd
      exact Option.some.inj (hw.symm.trans hd)
    · refine ih hi (x + 2 ^ pk.height.val) n hv' hn bd.2 (fun j hj h1 => ?_) (fun e he => hent e (by simp [he]))
      have a := P.2 j hj h1 hj
      have b := hlocs j hj (by omega)
      omega

end Rebuild

set_option allowUnsafeReducibility true in
attribute [local reducible]
  merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1
  merkle.proof.Proof.verify_multi_inclusion_leaves.closure_2 merkle.proof.Proof.verify_multi_inclusion_leaves.closure_3
  merkle.proof.Proof.verify_multi_inclusion_leaves.closure_4 merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.closure

/-! ## `verify_multi_inclusion` computes `multi_root` -/

section Verify

variable {F H PT NT PHT : Type _} {D E E' : Type}
  {AI : assumed.AF F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}
  {hasher : H} (law : Lawful (NI AI HI)
  HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
  ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))
  {LB : merkle.proof.LeafBytes E} {AE : merkle.formal.environment.proof.LeafBytes E'}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

/-- The closure `witness` of `verify_multi_inclusion_leaves`. -/
abbrev witnessFn (AI : assumed.AF F PT NT PHT) (HI : merkle.hasher.Hasher H F D PT NT PHT)
    (LB : merkle.proof.LeafBytes E) :=
  merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.Insts.CoreOpsFunctionFnTuplePositionOption
    AI.FamilyInst HI.commonware_cryptographyDigestInst HI LB

/-- The closure `witness` looks up what `witnessN` looks up. -/
theorem witness_call (positions : alloc.vec.Vec (merkle.position.Position F)) (pr : merkle.proof.Proof F D)
    (inputs : multi.Multi E' D) (hp : inputs.positions.val = positions.val.map (fun x => x.1))
    (hd : inputs.digests.val = pr.digests.val) (hs : Sorted inputs.positions.val)
    (hl : positions.val.length = pr.digests.val.length) (p : merkle.position.Position F) :
    (witnessFn AI HI LB).call (positions, pr) p = ok (witnessN inputs p.1.val) := by
  have hb : core.slice.Slice.binary_search (merkle.position.Position.Insts.CoreCmpOrd AI.FamilyInst) positions.deref p =
      core.slice.Slice.binary_search core.cmp.OrdU64 inputs.positions p.1 := by
    unfold core.slice.Slice.binary_search
    exact binary_search_by_map _ _ (fun x : merkle.position.Position F => x.1)
      (fun x => core.cmp.impls.OrdU64.cmp x p.1) p p.1
      (fun x => by
        obtain ⟨x, _⟩ := x; obtain ⟨p, _⟩ := p
        simp [core.slice.Slice.binary_search.closure, merkle.position.Position.Insts.CoreCmpOrd,
          merkle.position.Position.Insts.CoreCmpOrd.cmp])
      (fun y => by simp [core.slice.Slice.binary_search.closure, core.cmp.OrdU64]) _ _ (by rw [deref_val]; exact hp)
  obtain ⟨r, hr, hrp⟩ := spec_exists (bsearch.spec inputs.positions hs p.1)
  show merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.Insts.CoreOpsFunctionFnTuplePositionOption.call
    AI.FamilyInst HI.commonware_cryptographyDigestInst HI LB (positions, pr) p = _
  unfold merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.Insts.CoreOpsFunctionFnTuplePositionOption.call
  unfold witnessN
  cases r with
  | Err i => simp only at hrp; simp [hb, hr, hrp]
  | Ok i =>
    simp only at hrp
    obtain ⟨-, hi, -⟩ := findN_some _ _ _ _ _ hrp
    have hi1 : i.val < pr.digests.val.length := by
      rw [← hl, ← List.length_map (f := fun x : merkle.position.Position F => x.1), ← hp]; exact hi
    have hi2 : i.val < inputs.digests.length := by rw [Slice.length, hd]; exact hi1
    have hx : pr.digests.index (core.slice.index.SliceIndexUsizeSlice D) i = ok (inputs.digests.val[i.val]'hi2) := by
      rw [alloc.vec.Vec.index_slice_index]
      obtain ⟨x, hx, hxv⟩ := spec_exists (alloc.vec.Vec.index_usize_spec pr.digests i hi1)
      rw [hx, hxv]
      congr 1
      simp only [hd]
    simp [hb, hr, hrp, hi2, hx,
      merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeD.call_once]

/-- `HI.root` on the slice `peaks`, as `verify_multi_inclusion_leaves` calls it. -/
abbrev rootSlice (HI : merkle.hasher.Hasher H F D PT NT PHT) (hasher : H) (leaves : merkle.location.Location F)
    (inactive : Std.Usize) (peaks : Slice D) :=
  HI.root (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter D)
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT D)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT D)
    hasher leaves inactive peaks

/-- `HI.root` on nonempty peaks returns the fold of the peaks, committed, or an error if there is no
fold for the inactive peaks. -/
def RootSpec (leaves : merkle.location.Location F) (inactive : Std.Usize) : Prop :=
  ∀ peaks : Slice D, peaks.val ≠ [] → rootSlice HI hasher leaves inactive peaks ⦃ r =>
    match (foldPeaksN law peaks.val inactive.val).map (commitF law leaves.1 inactive) with
    | some d => r = .Ok d
    | none => ∃ e, r = .Err e ⦄

/-- The digest of a peak that holds the selected elements `lo..hi`: `reconstruct_multi`, then
`filter`, return only the digest that `childMN` returns, and the same if the proof lists the rebuilt
digest wherever the two are compared. -/
theorem peak_digest (asm : assumed.Assumed AI) (eq_ok : ∀ a b, ∃ v, (EQ HI) a b = ok v) (ne_ok : ∀ a b, ∃ v, (NE HI) a b = ok v)
    {positions : alloc.vec.Vec (merkle.position.Position F)} {pr : merkle.proof.Proof F D}
    {inputs : multi.Multi E' D} (elements sel : Slice (merkle.location.Location F × E))
    (st : Stands (LB := LB) ae (witnessFn AI HI LB) (positions, pr) inputs elements.val)
    (t : merkle.proof.Subtree F) (lo hi : Nat) (scratch : alloc.vec.Vec Std.U8)
    (node : assumed.IsNode AI t.pos t.height.val) (h64 : t.height.val < 64) (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) (hlt : lo < hi)
    (hhi : hi ≤ elements.val.length) (hsel : sel.val = (elements.val.drop lo).take (hi - lo)) :
    ∃ scratch' o o', merkle.proof.Subtree.reconstruct_multi AI.FamilyInst HI LB (witnessFn AI HI LB) t hasher sel
        (positions, pr) scratch = ok (o, scratch') ∧
      core.option.Option.filter
        (merkle.proof.Proof.verify_multi_inclusion_leaves.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared6DBool
          AI.FamilyInst HI.commonware_cryptographyDigestInst HI LB) o (sel, elements, (positions, pr), t.pos) = ok o' ∧
      Sub o' (childMN law ae inputs t.pos.1 t.height.val t.leaf_start.1.val lo hi
        (decide (hi - lo ≠ inputs.locations.length))) ∧
      (Refl HI inputs.digests.val → AgreeMN law ae inputs t.height.val t.pos.1 t.leaf_start.1.val lo hi →
        (hi - lo ≠ inputs.locations.length →
          Matches inputs t.pos.1 (rebuildMN law ae inputs t.pos.1 t.height.val t.leaf_start.1.val lo hi)) →
        o' = childMN law ae inputs t.pos.1 t.height.val t.leaf_start.1.val lo hi
          (decide (hi - lo ≠ inputs.locations.length))) := by
  obtain ⟨o, s', hr, hsub, hag⟩ :=
    reconstruct_multi_eq law ae asm ne_ok st t.height.val t lo hi sel scratch node rfl h64 hs hlt hhi hsel
  have hsl : sel.length = hi - lo := by
    rw [Slice.length, hsel, List.length_take, List.length_drop]; omega
  have hll : inputs.locations.length = elements.length := by
    rw [Slice.length, st.locs, List.length_map]
  have h0 : ¬ hi ≤ lo := by omega
  simp only [childMN, pickN, h0, decide_false, Bool.false_eq_true, ite_false]
  cases o with
  | none =>
    refine ⟨s', none, none, hr, by simp, fun _ h => by simp at h, ?_⟩
    intro hrefl ha _
    rw [← hag hrefl ha]
  | some d =>
    refine ⟨s', some d, ?_⟩
    rw [hsub d rfl]
    simp only [core.option.Option.filter_some,
      merkle.proof.Proof.verify_multi_inclusion_leaves.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared6DBool.call_once]
    by_cases hn : hi - lo = elements.length
    · have : sel.len = elements.len := by apply UScalar.eq_of_val_eq; rw [Slice.len_val, Slice.len_val, hsl, hn]
      exact ⟨some d, hr, by simp [this], fun _ h => by simpa [hn, hll] using h, fun _ _ _ => by simp [hn, hll]⟩
    · have : ¬ sel.len = elements.len := fun e => hn (by
        have := congrArg UScalar.val e; rwa [Slice.len_val, Slice.len_val, hsl] at this)
      have hw' : merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.Insts.CoreOpsFunctionFnTuplePositionOption.call
        AI.FamilyInst HI.commonware_cryptographyDigestInst HI LB (positions, pr) t.pos = ok (witnessN inputs t.pos.1.val) :=
          st.witness t.pos
      cases hwv : witnessN inputs t.pos.1.val with
      | none =>
        exact ⟨none, hr, by simp [this, hw', hwv], fun _ h => by simp at h, fun _ _ _ => by simp [hn, hll]⟩
      | some v =>
        obtain ⟨r, hr1⟩ := eq_ok v d
        cases r with
        | true =>
          exact ⟨some d, hr, by simp [this, hw', hwv, hr1], fun _ h => by simpa [hn, hll] using h,
            fun _ _ _ => by simp [hn, hll]⟩
        | false =>
          refine ⟨none, hr, by simp [this, hw', hwv, hr1], fun _ h => by simp at h, ?_⟩
          intro hrefl _ hm
          have e := hm (by rw [hll]; exact hn) v d hwv rfl
          subst e
          rw [(hrefl v (witnessN_mem inputs _ v hwv)).1] at hr1
          simp at hr1

theorem take_set {α : Type _} (l : List α) (k : Nat) (x : α) (h : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl k), List.getElem?_set_self h]
  rfl

end Verify

section Loop

variable {F H PT NT PHT : Type _} {D E E' : Type}
  {AI : assumed.AF F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}
  {hasher : H} (law : Lawful (NI AI HI)
  HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
  ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))
  {LB : merkle.proof.LeafBytes E} {AE : merkle.formal.environment.proof.LeafBytes E'}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

theorem usize_succ (k : Std.Usize) (h : k.val < 64) :
    ∃ k1 : Std.Usize, (k + 1#usize : Result Std.Usize) = ok k1 ∧ k1.val = k.val + 1 :=
  spec_exists (show (k + 1#usize : Result Std.Usize) ⦃ r => r.val = k.val + 1 ⦄ by step*)

/-- The loop of `verify_multi_inclusion_leaves` over the peaks from `k` on, whose leaves start at `s`,
returns, and accepts only if `multi_peaks` gives their digests and the root of all the peaks'
digests equals `root`; and if so, given that the proof lists the rebuilt digest wherever the two are
compared. -/
theorem verify_loop_eq (asm : assumed.Assumed AI) (eq_ok : ∀ a b, ∃ v, (EQ HI) a b = ok v) (ne_ok : ∀ a b, ∃ v, (NE HI) a b = ok v)
    (leaves : merkle.location.Location F) (inactive : Std.Usize) (digests : alloc.vec.Vec D)
    (hroot : RootSpec law leaves inactive)
    {positions : alloc.vec.Vec (merkle.position.Position F)}
    {inputs : multi.Multi E' D} (elements : Slice (merkle.location.Location F × E)) (root : D)
    (st : Stands (LB := LB) ae (witnessFn AI HI LB) (positions, { leaves, inactive_peaks := inactive, digests })
      inputs elements.val)
    (hbd : ∀ i (h : i < inputs.locations.val.length), inputs.locations.val[i].val < leaves.1.val)
    (full : List element.Peak) (hfull : full ≠ []) (h64 : full.length ≤ 64) (m : Nat) :
    ∀ (it : PT) (k : Std.Usize) (s lo : Nat) (arr : Std.Array D 64#usize) (scratch : alloc.vec.Vec Std.U8)
      (remaining : Slice (merkle.location.Location F × E)) (ls : merkle.location.Location F),
      k.val + m = full.length → Run AI it s (full.drop k.val) → ValidFrom (full.drop k.val) s leaves.1.val →
      ls.1.val = s → lo ≤ elements.val.length → remaining.val = elements.val.drop lo →
      (∀ i (h : i < inputs.locations.val.length), lo ≤ i → s ≤ inputs.locations.val[i].val) →
      ∃ b, merkle.proof.Proof.verify_multi_inclusion_leaves_loop AI.FamilyInst HI.commonware_cryptographyDigestInst HI LB
          it leaves inactive digests hasher elements root positions arr k scratch remaining ls = ok b ∧
        (b = true → (∃ ds r, multiPeaksN law ae inputs full k.val lo = some ds ∧
          (foldPeaksN law (arr.val.take k.val ++ ds) inactive.val).map (commitF law leaves.1 inactive) = some r ∧
          (EQ HI) r root = ok true)) ∧
        (Refl HI inputs.digests.val → AgreePeaks law ae inputs (full.drop k.val) lo →
          (∃ ds r, multiPeaksN law ae inputs full k.val lo = some ds ∧
          (foldPeaksN law (arr.val.take k.val ++ ds) inactive.val).map (commitF law leaves.1 inactive) = some r ∧
          (EQ HI) r root = ok true) → b = true) := by
  have hll : inputs.locations.val.length = elements.val.length := by rw [st.locs, List.length_map]
  have hll' : inputs.locations.length = elements.val.length := hll
  have harr : ∀ arr : Std.Array D 64#usize, arr.val.length = 64 := by intro arr; simp
  induction m with
  | zero =>
    intro it k s lo arr scratch remaining ls hk hrun hval hls hlo hrem hge
    have hd : full.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd] at hrun hval
    obtain ⟨it', ho⟩ := hrun
    have hlo' : lo = inputs.locations.length := by
      by_contra hc
      have h1 : lo < inputs.locations.val.length := by omega
      have h2 := hge lo h1 le_rfl
      have h3 := hbd lo h1
      simp only [ValidFrom] at hval
      omega
    have hk0 : full.length ≠ 0 := fun h => hfull (List.length_eq_zero_iff.mp h)
    rw [merkle.proof.Proof.verify_multi_inclusion_leaves_loop, multiPeaksN_nil law ae inputs full k.val lo (by omega),
      ite_eq_left hlo']
    obtain ⟨sl, hsl, hslv⟩ : ∃ sl : Slice D, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice D)) arr { «end» := k } = ok sl ∧
        sl.val = arr.val.take k.val := by
      have hl : k.val ≤ arr.to_slice.length := by
        have : arr.to_slice.length = arr.val.length := by simp [Array.to_slice]
        rw [this, harr]; omega
      have hrfl : core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice D)) arr { «end» := k } =
        core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := k } arr.to_slice := rfl
      rw [hrfl]
      unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
      rw [ite_eq_left hl]
      exact ⟨_, rfl, by simp [List.slice, Array.to_slice]⟩
    have hne : sl.val ≠ [] := by
      intro h
      have := congrArg List.length (hslv.symm.trans h)
      rw [List.length_take, harr, List.length_nil] at this
      omega
    obtain ⟨r, hr1, hr2⟩ := spec_exists (hroot sl hne)
    rw [hslv] at hr2
    simp only [rootSlice] at hr1
    cases hf : (foldPeaksN law (arr.val.take k.val) inactive.val).map (commitF law leaves.1 inactive) with
    | none =>
      rw [hf] at hr2
      obtain ⟨e, rfl⟩ := hr2
      refine ⟨false, by simp [ho, hsl, hr1], fun h => by simp at h, ?_⟩
      rintro - - ⟨ds, r, h1, h2, -⟩
      simp only [Option.some.injEq] at h1
      subst h1
      rw [List.append_nil, hf] at h2
      simp at h2
    | some d =>
      rw [hf] at hr2
      simp only at hr2
      subst hr2
      obtain ⟨b, hb⟩ := eq_ok d root
      refine ⟨b, by simp [ho, hsl, hr1, hb,
        merkle.proof.Proof.verify_multi_inclusion_leaves.closure_4.Insts.CoreOpsFunctionFnOnceTupleDBool.call_once], ?_, ?_⟩
      · rintro rfl
        exact ⟨[], d, rfl, by rw [List.append_nil, hf], hb⟩
      · rintro - - ⟨ds, r, h1, h2, h3⟩
        simp only [Option.some.injEq] at h1
        subst h1
        rw [List.append_nil, hf, Option.some.injEq] at h2
        subst h2
        rw [hb] at h3
        simpa using h3
  | succ m ih =>
    intro it k s lo arr scratch remaining ls hk hrun hval hls hlo hrem hge
    have hkl : k.val < full.length := by omega
    have hd : full.drop k.val = full[k.val] :: full.drop (k.val + 1) := List.drop_eq_getElem_cons hkl
    rw [hd] at hrun hval
    generalize hpk : full[k.val] = pk at *
    obtain ⟨it', ho, hst, hh, hb, node, hrun⟩ := hrun
    obtain ⟨-, -, -, hval⟩ := hval
    obtain ⟨ls1, hle, hls1⟩ := spec_exists (subtree_leaf_end.spec (AI := AI)
      { pos := (pk.position, ()), height := pk.height, leaf_start := ls } hh (by simp only; omega))
    simp only [hls] at hls1
    have hrem' : remaining.val = (elements.val.drop lo).take (elements.val.length - lo) := by
      rw [hrem, List.take_of_length_le (by rw [List.length_drop])]
    obtain ⟨i, sel, rest, h1, h2, -, hsel, hrest⟩ := part_split
      (merkle.proof.Proof.verify_multi_inclusion_leaves.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1PairLocationEBool
        AI.FamilyInst HI.commonware_cryptographyDigestInst HI LB) ls1 ls1.1 (by
          rintro ⟨x, e⟩
          simp only [merkle.proof.Proof.verify_multi_inclusion_leaves.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1PairLocationEBool.call_mut,
            location_lt_eq, Std.bind_ok]
          rfl)
      elements.val inputs.locations.val st.locs st.wf.locs lo elements.val.length hlo le_rfl remaining hrem'
    have bd := splitN_bounds inputs.locations.val lo elements.val.length ls1.1.val hlo
    have hpart := splitN_part inputs.locations.val st.wf.locs lo elements.val.length ls1.1.val hlo (by omega)
    generalize hhi : splitN inputs.locations.val lo elements.val.length ls1.1.val = hi at *
    have hrest' : rest.val = elements.val.drop hi := by
      rw [hrest, List.take_of_length_le (by rw [List.length_drop])]
    have hsl : sel.val.length = hi - lo := by
      rw [hsel, List.length_take, List.length_drop]; omega
    have hsucc := multiPeaksN_succ law ae inputs full k.val lo hkl pk hpk hi
      (by rw [hst, ← hls1, hll', hhi]) (decide (hi - lo ≠ inputs.locations.length)) (by simp)
    -- the digest of this peak
    have hhi' : splitN inputs.locations.val lo inputs.locations.length (pk.start.val + 2 ^ pk.height.val) = hi := by
      rw [hst, ← hls1, hll', hhi]
    rw [hd]
    simp only [AgreePeaks, hhi']
    obtain ⟨scratch1, o, hstep, hsub, hag⟩ : ∃ scratch1 o, merkle.proof.Proof.verify_multi_inclusion_leaves_loop AI.FamilyInst
          HI.commonware_cryptographyDigestInst HI LB
          it leaves inactive digests hasher elements root positions arr k scratch remaining ls =
        (match o with
        | none => ok false
        | some d => (do
          let a ← Array.update arr k d
          let k1 ← k + 1#usize
          merkle.proof.Proof.verify_multi_inclusion_leaves_loop AI.FamilyInst HI.commonware_cryptographyDigestInst HI LB
            it' leaves inactive digests hasher elements root positions a k1 scratch1 rest ls1)) ∧
        Sub o (childMN law ae inputs pk.position pk.height.val pk.start.val lo hi
          (decide (hi - lo ≠ inputs.locations.length))) ∧
        (Refl HI inputs.digests.val →
          (lo < hi → AgreeMN law ae inputs pk.height.val pk.position pk.start.val lo hi ∧
            (hi - lo ≠ inputs.locations.length →
              Matches inputs pk.position (rebuildMN law ae inputs pk.position pk.height.val pk.start.val lo hi))) →
          o = childMN law ae inputs pk.position pk.height.val pk.start.val lo hi
            (decide (hi - lo ≠ inputs.locations.length))) := by
      by_cases h0 : hi ≤ lo
      · have hs0 : sel.val = [] := List.length_eq_zero_iff.mp (by omega)
        have hw : merkle.proof.Proof.verify_multi_inclusion_leaves.closure_1.Insts.CoreOpsFunctionFnTuplePositionOption.call
            AI.FamilyInst HI.commonware_cryptographyDigestInst HI LB
            (positions, { leaves, inactive_peaks := inactive, digests }) (pk.position, ()) =
          ok (witnessN inputs pk.position.val) := st.witness (pk.position, ())
        have hc : childMN law ae inputs pk.position pk.height.val pk.start.val lo hi
            (decide (hi - lo ≠ inputs.locations.length)) = witnessN inputs pk.position.val := by
          simp [childMN, pickN, h0]
        refine ⟨scratch, witnessN inputs pk.position.val, ?_, fun _ h => by rw [hc]; exact h, fun _ _ => hc.symm⟩
        rw [merkle.proof.Proof.verify_multi_inclusion_leaves_loop]
        simp [ho, hle, h1, h2, core.slice.Slice.is_empty, hs0, hw]
        rfl
      · have hs0 : ¬ sel.val = [] := fun e => by rw [e, List.length_nil] at hsl; omega
        obtain ⟨s', o, o', e1, e2, e3, e4⟩ := peak_digest law ae asm eq_ok ne_ok elements sel st
          { pos := (pk.position, ()), height := pk.height, leaf_start := ls } lo hi scratch node hh
          (by simp only; omega) (by omega) bd.2 hsel
        rw [show ls.1.val = pk.start.val by omega] at e3 e4
        refine ⟨s', o', ?_, e3, fun hrefl ha => e4 hrefl (ha (by omega)).1 (ha (by omega)).2⟩
        rw [merkle.proof.Proof.verify_multi_inclusion_leaves_loop]
        simp only [ho, hle, h1, h2, core.slice.Slice.is_empty, e1, e2, Slice.length, hsl,
          show ¬ (hi - lo = 0) by omega, Std.bind_ok, uncurry_apply_pair, decide_false, Bool.false_eq_true, ite_false]
        rfl
    rw [hstep, hsucc]
    cases o with
    | none =>
      refine ⟨false, rfl, fun h => by simp at h, ?_⟩
      rintro hrefl ha ⟨ds, r, e1, -⟩
      rw [← hag hrefl ha.1] at e1
      simp at e1
    | some d =>
      rw [hsub d rfl]
      obtain ⟨a, ha, hav⟩ := spec_exists (Array.update_spec arr k d (by
        rw [show arr.length = arr.val.length from rfl, harr]; omega))
      obtain ⟨k1, hk1, hk1v⟩ := usize_succ k (by omega)
      obtain ⟨b, hb1, hb2, hb3⟩ := ih it' k1 (s + 2 ^ pk.height.val) hi a scratch1 rest ls1 (by omega)
        (by rw [hk1v]; exact hrun) (by rw [hk1v]; exact hval) hls1 bd.2 hrest'
        (by intro i hi1 hi2; have := hpart.2 i hi1 hi2 (by omega); omega)
      have hat : a.val.take (k.val + 1) = arr.val.take k.val ++ [d] := by
        rw [hav]
        have := take_set arr.val k.val d (by rw [harr]; omega)
        simpa using this
      rw [hk1v, hat] at hb2 hb3
      refine ⟨b, by simp only [ha, hk1, Std.bind_ok, hb1], ?_, ?_⟩
      · intro hb
        obtain ⟨ds, r, e1, e2, e3⟩ := hb2 hb
        exact ⟨d :: ds, r, by rw [e1], by rw [← e2]; simp, e3⟩
      · rintro hrefl hagr ⟨ds, r, e1, e2, e3⟩
        refine hb3 hrefl hagr.2 ?_
        cases hm : multiPeaksN law ae inputs full (k.val + 1) hi with
        | none => rw [hm] at e1; simp at e1
        | some ds' =>
          rw [hm] at e1
          simp only [Option.some.injEq] at e1
          subst e1
          exact ⟨ds', r, rfl, by rw [← e2]; simp, e3⟩

end Loop

section Final

variable {F H PT NT PHT : Type _} {D E : Type}
  {AI : assumed.AF F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}
  {hasher : H} (law : Lawful (NI AI HI)
  HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
  ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))

theorem ok_inj {α : Type _} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- What `multi_inputs` returns, given what `multi_proof_positions` returns on the locations. -/
theorem multi_inputs_run {DI : commonware_cryptography.Digest D}
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (proof : merkle.proof.Proof F D) (els : Slice (merkle.location.Location F × E)) :
    ∃ locs : Slice (merkle.location.Location F), locs.val = els.val.map Prod.fst ∧
      ∀ r, merkle.proof.multi_proof_positions AI.FamilyInst proof.leaves locs = ok r →
        match r with
        | .Err _ => merkle.formal.environment.proof.multi_inputs AI.FamilyInst DI AE proof els = ok none
        | .Ok ps =>
          if ps.val.length = proof.digests.val.length then
            ∃ L X Q, merkle.formal.environment.proof.multi_inputs AI.FamilyInst DI AE proof els = ok (some (L, X, Q)) ∧
              L.val = els.val.map (fun x => x.1.1) ∧
              X.val = els.val.map (fun x => elemF (leafBytes_blanket ae) x.2) ∧
              Q.val = ps.val.map (fun x => x.1)
          else merkle.formal.environment.proof.multi_inputs AI.FamilyInst DI AE proof els = ok none := by
  obtain ⟨i, hi1, hi, hi0⟩ := spec_exists (core.slice.Slice.iter.spec els)
  obtain ⟨m, hm1, hm⟩ := spec_exists (core.iter.traits.iterator.Iterator.map.default.spec
    (core.iter.traits.iterator.IteratorSliceIter (merkle.location.Location F × E))
    (merkle.formal.environment.proof.multi_inputs.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationELocation
      AI.FamilyInst DI AE) i ())
  obtain ⟨locations, hc1, hc⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.sliceIter i).map
    (fInst := merkle.formal.environment.proof.multi_inputs.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationELocation
      AI.FamilyInst DI AE) () Prod.fst (by
        intro ⟨a, e⟩ _
        simp [merkle.formal.environment.proof.multi_inputs.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationELocation.call_mut])).collect
    (by rw [List.length_map, hi, hi0, List.drop_zero]; exact els.property))
  have hlv : locations.val = els.val.map Prod.fst := by rw [hc, hi, hi0, List.drop_zero]
  refine ⟨locations.deref, by rw [deref_val]; exact hlv, ?_⟩
  intro r hr
  have hun : merkle.formal.environment.proof.multi_inputs AI.FamilyInst DI AE proof els = merkle.formal.environment.proof.multi_inputs AI.FamilyInst DI AE proof els := rfl
  conv_rhs at hun => unfold merkle.formal.environment.proof.multi_inputs
  simp only [hi1, Std.bind_ok, core.iter.traits.iterator.Iterator.map.default, hc1, hr] at hun
  cases r with
  | Err e => exact hun
  | Ok ps =>
    simp only at hun ⊢
    split
    · rename_i hlen
      have hlen' : ps.len = proof.digests.len := UScalar.eq_of_val_eq (by simpa using hlen)
      obtain ⟨loc1, hloc1_eq, hloc1⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.vecIntoIter locations).map
        (fInst := P.Insts.CoreOpsFunctionFnMutTupleLocationU64 AI.FamilyInst)
        (merkle.location.Location.as_u64 AI.FamilyInst) (fun x => x.1) (by
          intro ⟨a, u⟩ _
          simp [P.Insts.CoreOpsFunctionFnMutTupleLocationU64.call_mut,
            merkle.location.Location.as_u64])).collect (by
        rw [List.length_map]; exact locations.property))
      have hlv1 : loc1.val = els.val.map (fun x => x.1.1) := by
        rw [hloc1, hlv, List.map_map]; rfl
      obtain ⟨pos1, hpos1_eq, hpos1⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.vecIntoIter ps).map
        (fInst := P.Insts.CoreOpsFunctionFnMutTuplePositionU64 AI.FamilyInst)
        (merkle.position.Position.as_u64 AI.FamilyInst) (fun x => x.1) (by
          intro ⟨b, u⟩ _
          simp [P.Insts.CoreOpsFunctionFnMutTuplePositionU64.call_mut,
            merkle.position.Position.as_u64])).collect (by
        rw [List.length_map]; exact ps.property))
      obtain ⟨sel, hsel_eq, hsel⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.sliceIter i).map
        (fInst := merkle.formal.environment.proof.multi_inputs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationEShared1SliceU8 AI.FamilyInst DI AE)
        () (fun x => elemF (leafBytes_blanket ae) x.2) (by
          intro ⟨a, e⟩ _
          have he : AE.as_ref e = ok (elemF (leafBytes_blanket ae) e) := by
            rw [elemF_blanket]; exact Classical.choose_spec (ae e)
          simp [merkle.formal.environment.proof.multi_inputs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationEShared1SliceU8.call_mut,
            he])).collect (by
        rw [List.length_map, hi, hi0, List.drop_zero]; exact els.property))
      simp only [hlen', bne_self_eq_false, Bool.false_eq_true, ite_false, alloc.vec.IntoIteratorVec.into_iter] at hun
      dsimp only [alloc.vec.into_iter.IntoIter] at hun
      simp only [Std.bind_ok, hloc1_eq, hpos1_eq, hsel_eq] at hun
      exact ⟨loc1, sel, pos1, hun, hlv1, by rw [hsel, hi, hi0, List.drop_zero], hpos1⟩
    · rename_i hlen
      have hlen' : (ps.len != proof.digests.len) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; apply hlen
        have := congrArg UScalar.val h; simpa using this
      simpa only [hlen', ite_true] using hun

/-- The bytes of a byte slice are the slice. -/
theorem aeS (s : Slice Std.U8) : ∃ s',
    (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s = ok s' := ⟨s, rfl⟩

/-- Both directions: `verify_multi_inclusion` returns, accepts only what `multi_root` accepts, and
accepts that if the proof lists the rebuilt digest wherever the two are compared. -/
theorem verify_multi_inclusion_leaves_both (asm : assumed.Assumed AI) (eq_ok : ∀ a b, ∃ v,
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
        a b = ok v)
    (ne_ok : ∀ a b, ∃ v,
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.ne
        a b = ok v)
    (hempty : ∃ e, HI.commonware_cryptographyDigestInst.EMPTY = ok e)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (proof : merkle.proof.Proof F D) (els : Slice (merkle.location.Location F × E)) (root : D)
    (hroot : RootSpec law proof.leaves proof.inactive_peaks)
    (ne : els.length ≠ 0) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } proof.leaves.1 = ok (some l))
    (hn : els.length < Std.Usize.max / 64)
    (valid : ValidFrom l.val 0 proof.leaves.1.val)
    (distinct : ∀ L X Q, merkle.formal.environment.proof.multi_inputs AI.FamilyInst HI.commonware_cryptographyDigestInst
      AE proof els = ok (some (L, X, Q)) → AscFrom Q.val 0) :
    ∃ b, merkle.proof.Proof.verify_multi_inclusion AI.FamilyInst HI.commonware_cryptographyDigestInst HI AE proof
        hasher els root = ok b ∧
      (b = true → ∃ L X Q r,
        merkle.formal.environment.proof.multi_inputs AI.FamilyInst HI.commonware_cryptographyDigestInst AE proof els =
          ok (some (L, X, Q)) ∧
        merkle.formal.environment.proof.multi.multi_root (NI AI HI)
          (merkle.formal.environment.proof.LeafBytes.Blanket
            (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)))
          HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
          { hasher, family := () } proof.leaves.1 proof.inactive_peaks
          { locations := L.deref, elements := X.deref, positions := Q.deref,
            digests := proof.digests.deref } = ok (some r) ∧
        HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
          r root = ok true) ∧
      (∀ L X Q r,
        merkle.formal.environment.proof.multi_inputs AI.FamilyInst HI.commonware_cryptographyDigestInst AE proof els =
          ok (some (L, X, Q)) →
        merkle.formal.environment.proof.multi.multi_root (NI AI HI)
          (merkle.formal.environment.proof.LeafBytes.Blanket
            (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)))
          HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
          { hasher, family := () } proof.leaves.1 proof.inactive_peaks
          { locations := L.deref, elements := X.deref, positions := Q.deref,
            digests := proof.digests.deref } = ok (some r) →
        HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
          r root = ok true →
        Refl HI proof.digests.val →
        AgreePeaks law (leafBytes_blanket aeS)
          { locations := L.deref, elements := X.deref, positions := Q.deref, digests := proof.digests.deref }
          l.val 0 → b = true) := by
  obtain ⟨locs, hlocs, hin⟩ := multi_inputs_run (AI := AI) (DI := HI.commonware_cryptographyDigestInst) ae proof els
  have hll : locs.length = els.length := by simp [Slice.length, hlocs]
  obtain ⟨r, hr, hrp⟩ := spec_exists (multi_proof_positions.spec law asm { hasher, family := () } proof.leaves locs l hp
    (by rw [hll]; exact hn))
  have hin := hin r hr
  have hby := multi_proof_positions_by_eq (AI := AI) (LB := merkle.proof.LeafBytes.Blanket AE)
    HI.commonware_cryptographyDigestInst HI proof.leaves els locs hlocs
  rw [hr] at hby
  have hne : ¬ els.val = [] := fun h => ne (by rw [Slice.length, h]; rfl)
  unfold merkle.proof.Proof.verify_multi_inclusion merkle.proof.Proof.verify_multi_inclusion_leaves
  cases r with
  | Err e =>
    simp only at hin
    refine ⟨false, by simp [core.slice.Slice.is_empty, hne, hby], by simp, by simp [hin]⟩
  | Ok ps =>
    simp only at hin
    by_cases hlen : ps.val.length = proof.digests.val.length
    swap
    · rw [ite_eq_right hlen] at hin
      refine ⟨false, by simp [core.slice.Slice.is_empty, hne, hby, hlen], by simp, by simp [hin]⟩
    rw [ite_eq_left hlen] at hin
    obtain ⟨L, X, Q, hmi, hL, hX, hQ⟩ := hin
    obtain ⟨hl0, hasc, hlt⟩ := hrp ⟨ps, rfl⟩
    obtain ⟨mx, size, it, hm, hs, hit, h64, hrun⟩ := nodes_peaks_run asm hp
    obtain ⟨ed, hed⟩ := hempty
    have hs' : merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst proof.leaves =
      ok (.Ok size) := hs
    have hLasc : AscFrom L.val 0 := by
      intro j hj _
      have h := List.isChain_iff_getElem.mp hasc j (by
        rw [hlocs, List.length_map]; rw [hL, List.length_map] at hj; exact hj)
      simp only [hL, List.getElem_map]
      simpa only [hlocs, List.getElem_map] using h
    have hQasc := distinct L X Q hmi
    let inputs : multi.Multi (Slice Std.U8) D := 
      { locations := L.deref, elements := X.deref, positions := Q.deref, digests := proof.digests.deref }
    have st : Stands (LB := merkle.proof.LeafBytes.Blanket AE) (leafBytes_blanket aeS)
        (witnessFn AI HI (merkle.proof.LeafBytes.Blanket AE))
        (ps, { leaves := proof.leaves, inactive_peaks := proof.inactive_peaks, digests := proof.digests })
        inputs els.val := by
      have wf : WfInputs inputs := ⟨by simp only [inputs, deref_val]; exact sorted_of_asc _ hLasc,
        by simp only [inputs, deref_val]; exact sorted_of_asc _ hQasc,
        by simp [inputs, Slice.length, deref_val, hL, hX]⟩
      refine ⟨wf, by simp only [inputs, deref_val]; exact hL, ?_, ?_⟩
      · intro i h h' scratch
        refine ⟨scratch, ?_⟩
        have e1 : inputs.elements.val[i]'h' = elemF (leafBytes_blanket ae) els.val[i].2 := by
          simp only [inputs, deref_val, hX, List.getElem_map]
        have e2 : ∀ s, elemF (leafBytes_blanket aeS) s = s := by
          intro s
          rw [elemF_blanket aeS]
          have h1 := Classical.choose_spec (aeS s)
          have h2 : (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s =
            ok s := rfl
          exact (ok_inj (h2.symm.trans h1)).symm
        rw [e1, e2, elemF_blanket ae]
        have h1 : ∀ e, (merkle.proof.LeafBytes.Blanket AE).as_bytes e scratch = ok (Classical.choose (ae e), scratch) :=
          fun e => (congrArg (fun m => Std.bind m (fun s => ok (s, scratch))) (Classical.choose_spec (ae e))).trans
            (by simp)
        exact h1 _
      · exact witness_call ps _ inputs (by simp only [inputs, deref_val]; exact hQ)
          (by simp only [inputs, deref_val]) wf.pos hlen
    have hlt' : ∀ i (h : i < inputs.locations.val.length), inputs.locations.val[i].val < proof.leaves.1.val := by
      intro i h
      simp only [inputs, deref_val, hL, List.getElem_map]
      have h2 : i < els.val.length := by simpa [inputs, deref_val, hL] using h
      apply hlt
      rw [hlocs]
      exact List.mem_map_of_mem (List.getElem_mem h2)
    have hpos0 : 0 < els.val.length := List.length_pos_iff.mpr hne
    have hfull : l.val ≠ [] := by
      intro h
      rw [h] at valid
      have h1 := hlt' 0 (by simpa [inputs, deref_val, hL] using hpos0)
      simp only [ValidFrom] at valid
      omega
    obtain ⟨b, hb1, hb2, hb3⟩ := verify_loop_eq law (leafBytes_blanket aeS) asm eq_ok ne_ok proof.leaves proof.inactive_peaks
      proof.digests hroot els root st hlt' l.val hfull h64 l.val.length it 0#usize 0 0
      (Array.repeat 64#usize ed) (alloc.vec.Vec.new Std.U8) els (0#u64, ()) (by simp) (by simpa using hrun)
      (by simpa using valid) rfl (Nat.zero_le _) (by simp) (fun _ _ _ => Nat.zero_le _)
    refine ⟨b, ?_, ?_⟩
    · simp [core.slice.Slice.is_empty, hne, hby, hlen, hs', hed, location_new_eq, hit]
      exact hb1
    · have hpk : peaksF law proof.leaves.1 = some l := by
        have h1 := Classical.choose_spec (law.peaks_ok proof.leaves.1)
        have h2 : (NI AI HI).peaks { hasher, family := () } proof.leaves.1 = ok (some l) := hp
        exact ok_inj (h1.symm.trans h2)
      have hml : multiListN law (leafBytes_blanket aeS) proof.leaves.1 inputs =
          multiPeaksN law (leafBytes_blanket aeS) inputs l.val 0 0 := by
        rw [multiListN_eq law (leafBytes_blanket aeS) proof.leaves.1 inputs
          (by simp only [inputs, Slice.length, deref_val, hL, List.length_map]; omega)
          st.wf.len (by simp only [inputs, Slice.length, deref_val, hQ, List.length_map]; exact hlen)
          (by simp only [inputs, deref_val]; exact hLasc) (by simp only [inputs, deref_val]; exact hQasc), hpk]
        simp only
        rw [ite_eq_left ⟨h64, valid⟩]
      obtain ⟨mo, hmo, hmv⟩ := spec_exists (multi_root.spec law (leafBytes_blanket aeS) proof.leaves.1
        proof.inactive_peaks inputs)
      rw [hml] at hmv
      rw [show ((0#usize : Std.Usize).val) = 0 from rfl] at hb2 hb3
      constructor
      · intro hb
        obtain ⟨ds, r, h1, h2, h3⟩ := hb2 hb
        refine ⟨L, X, Q, r, hmi, ?_, h3⟩
        rw [h1, Option.bind_some, ← List.nil_append ds, ← List.take_zero, h2] at hmv
        rw [← hmv]; exact hmo
      · intro L' X' Q' r h1 h2 h3 hrefl hagr
        have h4 := ok_inj (hmi.symm.trans h1)
        simp only [Option.some.injEq, Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl, rfl⟩ := h4
        have h4 := ok_inj (hmo.symm.trans h2)
        rw [hmv] at h4
        obtain ⟨ds, h5, h6⟩ := Option.bind_eq_some_iff.mp h4
        exact hb3 (by simpa only [inputs, deref_val] using hrefl) (by simpa using hagr)
          ⟨ds, r, h5, by simpa using h6, h3⟩

/-- **`verify_multi_inclusion` accepts only what `multi_root` accepts.** On nonempty elements, at a
leaf count that the peaks of `FamilyNodes::peaks` tile, with fewer than `usize::MAX / 64` elements and
distinct positions, `verify_multi_inclusion` returns, and if it accepts, `multi_inputs` returns inputs
on which `multi_root` over `FamilyNodes` returns a root that `eq` matches with `root`. Of `==` and `!=`
it needs only that they return. -/
theorem verify_multi_inclusion_leaves_safety (asm : assumed.Assumed AI) (eq_ok : ∀ a b, ∃ v,
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
        a b = ok v)
    (ne_ok : ∀ a b, ∃ v,
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.ne
        a b = ok v)
    (hempty : ∃ e, HI.commonware_cryptographyDigestInst.EMPTY = ok e)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (proof : merkle.proof.Proof F D) (els : Slice (merkle.location.Location F × E)) (root : D)
    (hroot : RootSpec law proof.leaves proof.inactive_peaks)
    (ne : els.length ≠ 0) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } proof.leaves.1 = ok (some l))
    (hn : els.length < Std.Usize.max / 64)
    (valid : ValidFrom l.val 0 proof.leaves.1.val)
    (distinct : ∀ L X Q, merkle.formal.environment.proof.multi_inputs AI.FamilyInst HI.commonware_cryptographyDigestInst
      AE proof els = ok (some (L, X, Q)) → AscFrom Q.val 0) :
    ∃ b, merkle.proof.Proof.verify_multi_inclusion AI.FamilyInst HI.commonware_cryptographyDigestInst HI AE proof
        hasher els root = ok b ∧
      (b = true → ∃ L X Q r,
        merkle.formal.environment.proof.multi_inputs AI.FamilyInst HI.commonware_cryptographyDigestInst AE proof els =
          ok (some (L, X, Q)) ∧
        merkle.formal.environment.proof.multi.multi_root (NI AI HI)
          (merkle.formal.environment.proof.LeafBytes.Blanket
            (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)))
          HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
          { hasher, family := () } proof.leaves.1 proof.inactive_peaks
          { locations := L.deref, elements := X.deref, positions := Q.deref,
            digests := proof.digests.deref } = ok (some r) ∧
        HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
          r root = ok true) := by
  obtain ⟨b, h1, h2, -⟩ :=
    verify_multi_inclusion_leaves_both law asm eq_ok ne_ok hempty ae proof els root hroot ne l hp hn valid distinct
  exact ⟨b, h1, h2⟩

/-- **`verify_multi_inclusion` accepts what `multi_root` accepts**, if `==` and `!=` say that each of
the proof's digests equals itself (`hrefl`) and the proof lists the rebuilt digest wherever the two are
compared (`hwit`), which `agreePeaks_reads` gives for an honest proof. It needs no hypothesis on the
family's peaks and positions, which `multi_root` checks. -/
theorem verify_multi_inclusion_of_multi_root (asm : assumed.Assumed AI) (eq_ok : ∀ a b, ∃ v,
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
        a b = ok v)
    (ne_ok : ∀ a b, ∃ v,
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.ne
        a b = ok v)
    (hempty : ∃ e, HI.commonware_cryptographyDigestInst.EMPTY = ok e)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (proof : merkle.proof.Proof F D) (els : Slice (merkle.location.Location F × E)) (root : D)
    (hroot : RootSpec law proof.leaves proof.inactive_peaks)
    (ne : els.length ≠ 0) (hn : els.length < Std.Usize.max / 64)
    {L : alloc.vec.Vec Std.U64} {X : alloc.vec.Vec (Slice Std.U8)} {Q : alloc.vec.Vec Std.U64} {r : D}
    (hmi : merkle.formal.environment.proof.multi_inputs AI.FamilyInst HI.commonware_cryptographyDigestInst AE proof els =
      ok (some (L, X, Q)))
    (hmr : merkle.formal.environment.proof.multi.multi_root (NI AI HI)
      (merkle.formal.environment.proof.LeafBytes.Blanket
        (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)))
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
      { hasher, family := () } proof.leaves.1 proof.inactive_peaks
      { locations := L.deref, elements := X.deref, positions := Q.deref,
        digests := proof.digests.deref } = ok (some r))
    (heq : HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
      r root = ok true)
    (hrefl : ∀ d ∈ proof.digests.val,
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
        d d = ok true ∧
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.ne
        d d = ok false)
    (hwit : ∀ l, peaksF law proof.leaves.1 = some l → AgreePeaks law (leafBytes_blanket aeS)
      { locations := L.deref, elements := X.deref, positions := Q.deref, digests := proof.digests.deref }
      l.val 0) :
    merkle.proof.Proof.verify_multi_inclusion AI.FamilyInst HI.commonware_cryptographyDigestInst HI AE proof
      hasher els root = ok true := by
  obtain ⟨mo, hmo, hmv⟩ := spec_exists (multi_root.spec law (leafBytes_blanket aeS) proof.leaves.1
    proof.inactive_peaks
    { locations := L.deref, elements := X.deref, positions := Q.deref, digests := proof.digests.deref })
  have h4 := ok_inj (hmo.symm.trans hmr)
  rw [hmv] at h4
  obtain ⟨ds, h5, -⟩ := Option.bind_eq_some_iff.mp h4
  rw [multiListN] at h5
  split at h5
  · simp at h5
  rename_i hc
  simp only [not_or, not_not, deref_val] at hc
  cases hpk : peaksF law proof.leaves.1 with
  | none => rw [hpk] at h5; simp at h5
  | some l =>
    rw [hpk] at h5
    simp only at h5
    split at h5
    swap
    · simp at h5
    rename_i hv
    have hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
        { hasher, family := () } proof.leaves.1 = ok (some l) := by
      have h1 := Classical.choose_spec (law.peaks_ok proof.leaves.1)
      rw [← hpk]; exact h1
    obtain ⟨b, hb1, -, hb2⟩ := verify_multi_inclusion_leaves_both law asm eq_ok ne_ok hempty ae proof els root hroot ne l hp hn hv.2
      (by
        intro L' X' Q' h
        have := ok_inj (hmi.symm.trans h)
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        rw [← this.2.2]; exact hc.2.2.2.2)
    rw [hb1, hb2 L X Q r hmi hmr heq hrefl (hwit l hpk)]

end Final

end commonware_storage.merkle.formal.multi_bridge
