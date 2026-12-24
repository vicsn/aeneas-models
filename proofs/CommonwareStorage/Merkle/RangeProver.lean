module

public import CommonwareStorage.Merkle.Surface
public import CommonwareStorage.Merkle.HonestProof

/-! # Production's range prover lays out the honest proof

Specs of `RangePlan::new`, `Blueprint::from_plan` and `Blueprint::build_proof`
(`storage/src/merkle/proof.rs`), which `range_completeness` of
`storage/src/merkle/formal/claims.rs` calls through `RangePlan::build`, for implementations of
`Family` and `Hasher` whose functions return. At a leaf count where `FamilyNodes::peaks` lists
peaks, the plan's peaks are those peaks, split around the range, and its siblings are the
subtrees `range_root` reads, in the order it reads them. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.prover
open commonware_storage.merkle.proof commonware_storage.merkle.formal.environment.proof
open commonware_storage.merkle.formal
open commonware_storage.merkle.formal.range_complete

local notation "NX" FI:max =>
  core.iter.traits.iterator.Iterator.next
    (merkle.Family.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst FI)

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position

variable {F H D E PT NT PHT : Type _} {AI : assumed.AF F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-! ## The run of the family's iterator of peaks -/

/-- A run of the iterator of peaks `it` of `AI.FamilyInst` that lists the peaks `ps`, the first starting at
location `s`, each where the one before it ends, with heights below 64. -/
inductive Run (AI : assumed.AF F PT NT PHT) : PT → Std.U64 → List element.Peak → Prop
  | done {it it' : PT} {s : Std.U64} : (NX AI.FamilyInst) it = ok (none, it') → Run AI it s []
  | step {it it' : PT} {s s' : Std.U64} {p : merkle.position.Position F} {h : Std.U32}
      {ps : List element.Peak} :
      (NX AI.FamilyInst) it = ok (some (p, h), it') → assumed.IsNode AI p h.val → h.val < 64 →
      s'.val = s.val + 2 ^ h.val → Run AI it' s' ps → Run AI it s ({ position := p.1, height := h, start := s } :: ps)

/-- The peaks of a run are nodes. -/
theorem Run.nodes {it : PT} {s : Std.U64} {ps : List element.Peak} (run : Run AI it s ps) :
    assumed.Nodes AI ps := by
  induction run with
  | done _ => intro pk h; simp at h
  | step _ node _ _ _ ih =>
    intro pk h
    rcases List.mem_cons.mp h with rfl | h
    · exact node
    · exact ih pk h

/-- The peaks the loop of `FamilyNodes::peaks` lists come from a run of the iterator. -/
theorem peaks_loop.spec_run :
    ∀ (m : Nat) (it : PT) (start : Std.U64) (peaks : alloc.vec.Vec element.Peak),
      peaks.length + m = 64 → assumed.Iter AI (m + 1) it →
      FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop AI it start peaks
        ⦃ o => ∀ l, o = some l → ∃ ps, l.val = peaks.val ++ ps ∧ Run AI it start ps ⦄ := by
  intro m
  induction m with
  | zero =>
    intro it start peaks hm iter
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨o, it', ho, node, iter'⟩ := iter.next (by omega)
    simp only [ho, bind_ok]
    cases o with
    | none =>
      simp
      exact Run.done ho
    | some p =>
      obtain ⟨pos, h⟩ := p
      have : (alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) = True := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      simp [this]
  | succ m ih =>
    intro it start peaks hm iter
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨o, it', ho, node, iter'⟩ := iter.next (by omega)
    simp only [ho, bind_ok]
    cases o with
    | none =>
      simp
      exact Run.done ho
    | some p =>
      obtain ⟨pos, h⟩ := p
      have hlt : ¬(alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      have iter' := iter' (by simp)
      simp [hlt]
      split
      · simp
      · step*
        · have := congrArg List.length peaks1_post
          simp only [List.length_append, List.length_singleton] at this
          simp only [alloc.vec.Vec.length] at *
          omega
        · obtain ⟨ps, hps, run⟩ := o_post l ‹_›
          cases o1 with
          | none => simp_all
          | some z =>
            simp only at o1_post cf_post
            have hz : z = val := by
              have h2 := cf_post.symm.trans ‹cf = core.ops.control_flow.ControlFlow.Continue val›
              simpa using h2
            subst hz i1_post
            refine ⟨_ :: ps, by rw [hps, peaks1_post]; simp, Run.step ho (node _ _ rfl) (by omega) ?_ run⟩
            rw [o1_post.2.1, i2_post]

/-! ## Locations and subtrees -/

theorem location_le_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.le.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (a.1.val ≤ b.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.le_body]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, compare_lt_iff_lt]
  constructor <;> intro h <;> omega

theorem location_ge_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.ge.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (b.1.val ≤ a.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.ge_body]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, compare_gt_iff_gt]
  constructor <;> intro h <;> omega

local notation "NI" => merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes

section Subtrees

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))

/-- The family's children of a position are those of `FamilyNodes`. -/
theorem family_children_eq (p : Std.U64) (h : Std.U32) (h0 : h.val ≠ 0)
    (node : assumed.IsNode AI (p, ()) h.val) (lp rp : merkle.position.Position F)
    (hc : AI.FamilyInst.children (p, ()) h = ok (lp, rp)) : childrenN law p h.val = (lp.1, rp.1) := by
  rw [childrenN_eq]
  have e := children_eq law p h
  have e' := assumed.nodes_children_eq (HI := HI) { hasher, family := () } p h h0 node hc
  simpa using e.symm.trans e'

variable (ret : surface.Returns AI HI)

@[step] theorem is_before.spec (t : merkle.proof.Subtree F)
    (r : core.ops.range.Range (merkle.location.Location F)) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.is_before AI.FamilyInst t r ⦃ b =>
      b = decide (t.leaf_start.1.val + 2 ^ t.height.val ≤ r.start.1.val) ⦄ := by
  unfold merkle.proof.Subtree.is_before
  step with surface.subtree_leaf_end.spec t hh hs as ⟨l, hl⟩
  rw [location_le_eq]; simp [hl]

@[step] theorem is_outside.spec (t : merkle.proof.Subtree F)
    (r : core.ops.range.Range (merkle.location.Location F)) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.is_outside AI.FamilyInst t r ⦃ b =>
      b = decide (r.end.1.val ≤ t.leaf_start.1.val ∨
        t.leaf_start.1.val + 2 ^ t.height.val ≤ r.start.1.val) ⦄ := by
  unfold merkle.proof.Subtree.is_outside
  step with is_before.spec t r hh hs as ⟨b, hb⟩
  split
  · simp_all
  · rw [location_ge_eq]; simp_all

@[step] theorem is_inside.spec (t : merkle.proof.Subtree F)
    (r : core.ops.range.Range (merkle.location.Location F)) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.is_inside AI.FamilyInst t r ⦃ b =>
      b = decide (r.start.1.val ≤ t.leaf_start.1.val ∧
        t.leaf_start.1.val + 2 ^ t.height.val ≤ r.end.1.val) ⦄ := by
  unfold merkle.proof.Subtree.is_inside
  rw [location_ge_eq]
  simp only [Std.bind_ok]
  split
  · step with surface.subtree_leaf_end.spec t hh hs as ⟨l, hl⟩
    rw [location_le_eq]; simp_all
  · simp_all

include ret in
/-- `Subtree::children`, with the positions of `FamilyNodes`' children. -/
theorem subtree_children_pos (t : merkle.proof.Subtree F) (h : Nat)
    (node : assumed.IsNode AI t.pos (h + 1)) (hh : t.height.val = h + 1) (h64 : h + 1 < 64)
    (hs : t.leaf_start.1.val + 2 ^ (h + 1) ≤ Std.U64.max) :
    merkle.proof.Subtree.children AI.FamilyInst t ⦃ l r =>
      l.height.val = h ∧ r.height.val = h ∧ l.leaf_start.1.val = t.leaf_start.1.val ∧
      r.leaf_start.1.val = t.leaf_start.1.val + 2 ^ h ∧
      childrenN law t.pos.1 (h + 1) = (l.pos.1, r.pos.1) ∧
      assumed.IsNode AI l.pos h ∧ assumed.IsNode AI r.pos h ⦄ := by
  obtain ⟨lp, rp, hc, nl, nr⟩ := ret.family.children t.pos t.height h hh node
  have hcn := family_children_eq law t.pos.1 t.height (by omega) (by rw [hh]; exact node) lp rp (by
    obtain ⟨⟨p, u⟩, ht, ls⟩ := t; exact hc)
  unfold merkle.proof.Subtree.children
  rw [hc]
  simp only [Std.bind_ok]
  step*

omit ret in
/-- A subtree has at most one sibling digest per leaf. -/
theorem sibsN_length_le (s e : Nat) : ∀ (n : Nat) (p : Std.U64) (f : Nat),
    (sibsN law s e p n f).length ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => intro p f; unfold sibsN; split <;> simp
  | succ n ih =>
    intro p f
    simp only [sibsN]
    split_ifs
    · simp [Nat.one_le_two_pow]
    · simp
    · simp only [List.length_append]
      have := ih (childrenN law p (n + 1)).1 f
      have := ih (childrenN law p (n + 1)).2 (f + 2 ^ n)
      rw [Nat.pow_succ]; omega

set_option maxHeartbeats 2000000 in
include ret in
/-- `collect_siblings` appends the positions of the subtrees `sibsN` lists. -/
theorem collect_siblings.spec (s e : merkle.location.Location F) : ∀ (n : Nat)
    (t : merkle.proof.Subtree F) (out : alloc.vec.Vec (merkle.position.Position F)),
    assumed.IsNode AI t.pos n → t.height.val = n → n < 64 → t.leaf_start.1.val + 2 ^ n ≤ Std.U64.max →
    out.length + 2 ^ n ≤ Std.Usize.max →
    merkle.proof.Subtree.collect_siblings AI.FamilyInst t { start := s, «end» := e } out ⦃ out' =>
      out'.val = out.val ++ (sibsN law s.1.val e.1.val t.pos.1 n t.leaf_start.1.val).map
        (fun q => ((q.1, ()) : merkle.position.Position F)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro t out node hh h64 hs hout
    unfold merkle.proof.Subtree.collect_siblings
    step with is_outside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b, hb⟩
    split
    · step*
      all_goals simp_all [sibsN]
    · step with is_inside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b1, hb1⟩
      split
      · simp_all [sibsN]
      · have : ¬ t.height > 0#u32 := by scalar_tac
        simp only [this, ite_false, WP.spec_ok]
        exfalso
        simp_all
  | succ n ih =>
    intro t out node hh h64 hs hout
    unfold merkle.proof.Subtree.collect_siblings
    step with is_outside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b, hb⟩
    split
    · have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      have hr : out.length < Std.Usize.max := by omega
      step*
      rw [hh] at hb
      have hb' : e.1.val ≤ t.leaf_start.1.val ∨ t.leaf_start.1.val + 2 ^ (n + 1) ≤ s.1.val := by
        simp_all
      rw [out'_post, sibsN, if_pos hb']
      rfl
    · step with is_inside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b1, hb1⟩
      split
      · rw [hh] at hb hb1
        simp only [sibsN]
        simp_all
      · have hnb : ¬(e.1.val ≤ t.leaf_start.1.val ∨
            t.leaf_start.1.val + 2 ^ (n + 1) ≤ s.1.val) := by
          rw [hh] at hb; simp_all
        have hni : ¬(s.1.val ≤ t.leaf_start.1.val ∧
            t.leaf_start.1.val + 2 ^ (n + 1) ≤ e.1.val) := by
          rw [hh] at hb1; simp_all
        have : t.height > 0#u32 := by scalar_tac
        simp only [this, ite_true]
        step with subtree_children_pos law ret t n node hh h64 hs
          as ⟨l, r, hl1, hr1, hl2, hr2, hc, nl, nr⟩
        have hp := Nat.pow_succ 2 n
        have hle := sibsN_length_le law s.1.val e.1.val n l.pos.1 l.leaf_start.1.val
        have hlo : out.length + 2 ^ n ≤ Std.Usize.max := by omega
        have hls : l.leaf_start.1.val + 2 ^ n ≤ Std.U64.max := by omega
        step with ih l out nl hl1 (by omega) hls hlo as ⟨out1, ho1⟩
        step with ih r out1 nr hr1 (by omega) (by omega) (by
          have := congrArg List.length ho1
          simp only [List.length_append, List.length_map] at this
          simp only [alloc.vec.Vec.length] at *
          omega) as ⟨out2, ho2⟩
        rw [ho2, ho1, sibsN, if_neg hnb, if_neg hni, hc, hl2, hr2]
        simp

set_option maxHeartbeats 2000000 in
include ret in
/-- The walk over the overlapping peaks of `RangePlan::new` collects their siblings in order. -/
theorem new_loop1.spec (l l1 : merkle.location.Location F) : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.proof.Subtree F))
    (siblings : alloc.vec.Vec (merkle.position.Position F)),
    iter.slice.length - iter.i = m →
    (∀ t ∈ iter.slice.val.drop iter.i, assumed.IsNode AI t.pos t.height.val ∧ t.height.val < 64 ∧
      t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) →
    siblings.length + ((iter.slice.val.drop iter.i).map (fun t => 2 ^ t.height.val)).sum ≤
      Std.Usize.max →
    merkle.proof.RangePlan.new_loop1 AI.FamilyInst iter l l1 siblings ⦃ r =>
      r.val = siblings.val ++ ((iter.slice.val.drop iter.i).flatMap (fun t =>
        sibsN law l.1.val l1.1.val t.pos.1 t.height.val t.leaf_start.1.val)).map
        (fun q => ((q.1, ()) : merkle.position.Position F)) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter siblings hm _ _
    rw [merkle.proof.RangePlan.new_loop1]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    rw [ho, hnone]
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    simp [this]
  | succ m ih =>
    intro iter siblings hm hsub hroom
    rw [merkle.proof.RangePlan.new_loop1]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    have hsome : (iter.slice.val)[iter.i]? = some iter.slice.val[iter.i] :=
      List.getElem?_eq_getElem hlt
    rw [ho, hsome]
    simp only
    have hd : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd] at hsub hroom
    simp only [List.map_cons, List.sum_cons] at hroom
    obtain ⟨node, h64, hfit⟩ := hsub _ List.mem_cons_self
    have hle := sibsN_length_le law l.1.val l1.1.val iter.slice.val[iter.i].height.val
      iter.slice.val[iter.i].pos.1 iter.slice.val[iter.i].leaf_start.1.val
    step with collect_siblings.spec law ret l l1 _ iter.slice.val[iter.i] siblings node rfl h64 hfit
      (by omega) as ⟨s1, hs1'⟩
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    step with ih iter1 s1 (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact fun t ht => hsub t (List.mem_cons_of_mem _ ht))
      (by
        rw [hs1, hi1']
        have := congrArg List.length hs1'
        simp only [List.length_append, List.length_map] at this
        simp only [alloc.vec.Vec.length] at *
        omega) as ⟨r, hr⟩
    rw [hr, hs1', hs1, hi1']
    conv_rhs => rw [List.drop_eq_getElem_cons hlt]
    simp only [List.flatMap_cons, List.map_append, List.append_assoc]

end Subtrees

/-! ## The plan -/

/-- The subtree of a peak. -/
def toSub (pk : element.Peak) : merkle.proof.Subtree F :=
  { pos := (pk.position, ()), height := pk.height, leaf_start := (pk.start, ()) }

set_option maxHeartbeats 2000000 in
/-- The walk over the peaks of `RangePlan::new` sorts a run of peaks into those before the range,
those overlapping it and those after it. -/
theorem new_loop0.spec {it : PT} {s : Std.U64} {ps : List element.Peak} (run : Run AI it s ps) :
    ∀ (l l1 : merkle.location.Location F) (before overlapping : alloc.vec.Vec (merkle.proof.Subtree F))
      (after : alloc.vec.Vec (merkle.position.Position F)) (leaf_start : merkle.location.Location F),
      leaf_start.1 = s →
      before.length + overlapping.length + after.length + ps.length ≤ 64 →
      merkle.proof.RangePlan.new_loop0 AI.FamilyInst it l l1 before overlapping after leaf_start ⦃ r =>
        r.1.val = before.val ++ (ps.filter (IsBefore l.1.val)).map toSub ∧
        r.2.1.val = overlapping.val ++ (ps.filter (IsOver l.1.val l1.1.val)).map toSub ∧
        r.2.2.val = after.val ++ (ps.filter (IsAfter l.1.val l1.1.val)).map
          (fun pk => ((pk.position, ()) : merkle.position.Position F)) ⦄ := by
  induction run with
  | done ho =>
    intro l l1 before overlapping after leaf_start _ _
    rw [merkle.proof.RangePlan.new_loop0]
    simp [ho]
  | @step it it' s s' p h ps ho node h64 hs' run ih =>
    intro l l1 before overlapping after leaf_start hls hlen
    rw [merkle.proof.RangePlan.new_loop0]
    simp only [ho, Std.bind_ok]
    have hfit : s.val + 2 ^ h.val ≤ Std.U64.max := by rw [← hs']; scalar_tac
    step with surface.subtree_leaf_end.spec { pos := p, height := h, leaf_start } h64
      (by rw [hls]; exact hfit) as ⟨le, hle⟩
    have hle' : le.1 = s' := by
      apply UScalar.eq_of_val_eq; rw [hle, hs', hls]
    step with is_before.spec { pos := p, height := h, leaf_start } { start := l, «end» := l1 } h64
      (by rw [hls]; exact hfit) as ⟨b, hb⟩
    simp only [List.length_cons] at hlen
    have hp : ({ pos := p, height := h, leaf_start } : merkle.proof.Subtree F) =
        toSub { position := p.1, height := h, start := s } := by
      obtain ⟨pp, u⟩ := p; obtain ⟨ls, u'⟩ := leaf_start; simp only at hls; subst hls; rfl
    split
    · step as ⟨v, hv⟩
      step with ih l l1 v overlapping after le hle' (by simp only [alloc.vec.Vec.length] at *; simp [hv]; omega)
      simp_all [IsBefore, IsOver, IsAfter, List.filter_cons]
    · rw [location_ge_eq]
      simp only [Std.bind_ok]
      split
      · step as ⟨v, hv⟩
        step with ih l l1 before overlapping v le hle' (by simp only [alloc.vec.Vec.length] at *; simp [hv]; omega)
        simp_all [IsBefore, IsOver, IsAfter, List.filter_cons]
      · step as ⟨v, hv⟩
        step with ih l l1 before v after le hle' (by simp only [alloc.vec.Vec.length] at *; simp [hv]; omega)
        simp_all [IsBefore, IsOver, IsAfter, List.filter_cons]

/-- Every peak is before, overlapping or after a range. -/
theorem filters_length (s e : Nat) : ∀ (ps : List element.Peak),
    (ps.filter (IsBefore s)).length + (ps.filter (IsOver s e)).length +
      (ps.filter (IsAfter s e)).length = ps.length := by
  intro ps
  induction ps with
  | nil => simp
  | cons pk ps ih =>
    have hO : IsOver s e pk = (!IsBefore s pk && decide (pk.start.val < e)) := rfl
    have hA : IsAfter s e pk = (!IsBefore s pk && decide (e ≤ pk.start.val)) := rfl
    by_cases he : e ≤ pk.start.val
    · have he2 : ¬pk.start.val < e := by omega
      cases hb : IsBefore s pk <;> simp [List.filter_cons, hO, hA, hb, he, he2] <;> omega
    · have he2 : pk.start.val < e := by omega
      cases hb : IsBefore s pk <;> simp [List.filter_cons, hO, hA, hb, he, he2] <;> omega

/-- The leaves of a list of peaks. -/
def widthN (ps : List element.Peak) : Nat := (ps.map (fun pk => 2 ^ pk.height.val)).sum

theorem validFrom_width : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n →
    x + widthN ps = n := by
  intro ps
  induction ps with
  | nil => intro x n h; simp [ValidFrom] at h; simp [widthN, h]
  | cons pk ps ih =>
    intro x n h
    obtain ⟨_, _, _, hr⟩ := h
    have := ih _ _ hr
    simp only [widthN, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem width_filter_le (p : element.Peak → Bool) : ∀ (ps : List element.Peak),
    widthN (ps.filter p) ≤ widthN ps := by
  intro ps
  induction ps with
  | nil => simp [widthN]
  | cons pk ps ih =>
    have := Nat.two_pow_pos pk.height.val
    simp only [List.filter_cons]
    split <;> simp only [widthN, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

theorem validFrom_mem : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n →
    ∀ pk ∈ ps, x ≤ pk.start.val ∧ pk.height.val < 64 ∧
      pk.start.val + 2 ^ pk.height.val ≤ Std.U64.max := by
  intro ps
  induction ps with
  | nil => intro x n _ pk h; simp at h
  | cons q ps ih =>
    intro x n h pk hm
    obtain ⟨h1, h2, h3, hr⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨by omega, h2, by omega⟩
    · obtain ⟨a, b, d⟩ := ih _ _ hr pk hm
      have := Nat.two_pow_pos q.height.val
      exact ⟨by omega, b, d⟩

/-- Some peak overlaps a nonempty range of locations within the leaves. -/
theorem exists_over : ∀ (ps : List element.Peak) (x n s e : Nat), ValidFrom ps x n →
    x ≤ s → s < n → s < e → ∃ pk ∈ ps, IsOver s e pk = true := by
  intro ps
  induction ps with
  | nil => intro x n s e h hx hs _; simp [ValidFrom] at h; omega
  | cons pk ps ih =>
    intro x n s e h hx hs hse
    obtain ⟨h1, h2, h3, hr⟩ := h
    by_cases hb : pk.start.val + 2 ^ pk.height.val ≤ s
    · obtain ⟨q, hq, hq'⟩ := ih _ _ s e hr (by omega) hs hse
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
    · exact ⟨pk, List.mem_cons_self, by simp [IsOver, IsBefore, hb]; omega⟩

section Plan

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))
  (ret : surface.Returns AI HI)

include ret in
/-- A leaf count at which `FamilyNodes::peaks` lists peaks is a valid size, and the family's
iterator of peaks at it runs through those peaks. -/
theorem peaks_some_run (v : Std.U64) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } v = ok (some l)) :
    ∃ size it, merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst (v, ()) =
      ok (.Ok size) ∧ AI.FamilyInst.peaks size = ok it ∧ Run AI it 0#u64 l.val := by
  unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks at hp
  obtain ⟨r, hr, post⟩ := spec_exists (surface.position_try_from.spec ret (v, ()))
  rw [surface.location_new_eq, Std.bind_ok, hr] at hp
  cases r with
  | Err e => simp at hp
  | Ok size =>
  obtain ⟨-, it, hit, iter⟩ := post
  simp only [Std.bind_ok, core.result.Result.ok_Ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, hit] at hp
  have h := peaks_loop.spec_run 64 it 0#u64 (alloc.vec.Vec.new _) (by simp)
    (iter.mono (by omega))
  rw [hp, Std.WP.spec_ok] at h
  obtain ⟨ps, hps, run⟩ := h l rfl
  refine ⟨size, it, hr, hit, ?_⟩
  simpa [hps] using run

set_option maxHeartbeats 4000000 in
include ret in
/-- `RangePlan::new` of a nonempty range within a leaf count at which `FamilyNodes::peaks` lists
peaks sorts those peaks around the range and collects the siblings `sibsN` lists. -/
theorem range_plan_new.spec (v s e : Std.U64) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } v = ok (some l))
    (valid : ValidFrom l.val 0 v.val) (small : l.length ≤ 64)
    (hse : s.val < e.val) (hev : e.val ≤ v.val) (room : v.val ≤ Std.Usize.max) :
    merkle.proof.RangePlan.new AI.FamilyInst (v, ()) { start := (s, ()), «end» := (e, ()) } ⦃ r =>
      ∃ plan, r = .Ok plan ∧ plan.leaves = (v, ()) ∧
        plan.range = { start := (s, ()), «end» := (e, ()) } ∧
        plan.before.val = (l.val.filter (IsBefore s.val)).map toSub ∧
        plan.overlapping.val = (l.val.filter (IsOver s.val e.val)).map toSub ∧
        plan.after.val = (l.val.filter (IsAfter s.val e.val)).map
          (fun pk => ((pk.position, ()) : merkle.position.Position F)) ∧
        plan.siblings.val = ((l.val.filter (IsOver s.val e.val)).flatMap (fun pk =>
          sibsN law s.val e.val pk.position pk.height.val pk.start.val)).map
          (fun q => ((q.1, ()) : merkle.position.Position F)) ⦄ := by
  obtain ⟨size, it, htf, hit, run⟩ := peaks_some_run ret v l hp
  have hfl := filters_length s.val e.val l.val
  unfold merkle.proof.RangePlan.new
  rw [range_bridge.location_range_is_empty_eq]
  simp only [Std.bind_ok, show ¬(e.val ≤ s.val) by omega, decide_false, Bool.false_eq_true,
    ite_false]
  rw [surface.location_gt_eq]
  simp only [Std.bind_ok, show ¬(v.val < e.val) by omega, decide_false, Bool.false_eq_true,
    ite_false, htf, core.result.Result.Insts.CoreOpsTry.branch, surface.location_new_eq, hit]
  step with new_loop0.spec run (s, ()) (e, ()) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
    (alloc.vec.Vec.new _) (0#u64, ()) rfl (by simp only [alloc.vec.Vec.length] at small; simp; omega)
    as ⟨before, overlapping, after, hb, ho, ha⟩
  simp only [alloc.vec.Vec.new, List.nil_append] at hb ho ha
  obtain ⟨pk, hpk, hov⟩ := exists_over l.val 0 v.val s.val e.val valid (by omega) (by omega) hse
  have hne : overlapping.val ≠ [] := by
    rw [ho]; simp [alloc.vec.Vec.new]
    exact ⟨pk, hpk, hov⟩
  step*
  · rw [b2_post]; intro h; apply hne
    simpa [alloc.vec.Vec.length] using h
  · step with SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter.spec as ⟨iter1, iter1_post, iter1_post1⟩
    have hw := validFrom_width l.val 0 v.val valid
    have hwf := width_filter_le (IsOver s.val e.val) l.val
    have hd : iter1.slice.val.drop iter1.i = (l.val.filter (IsOver s.val e.val)).map toSub := by
      rw [iter1_post, iter1_post1, deref_val, ho]; simp
    step with new_loop1.spec law ret (s, ()) (e, ()) _ iter1 (alloc.vec.Vec.new _) rfl
      (by
        rw [hd]
        intro t ht
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
        obtain ⟨_, h1, h2⟩ := validFrom_mem l.val 0 v.val valid q (List.mem_filter.mp hq).1
        exact ⟨run.nodes q (List.mem_filter.mp hq).1, h1, h2⟩)
      (by
        rw [hd]
        simp only [widthN] at hw hwf
        simp only [List.map_map]
        simp [alloc.vec.Vec.length]
        have : (List.map ((fun t => 2 ^ t.height.val) ∘ (toSub (F := F)))
            (List.filter (IsOver s.val e.val) l.val)).sum =
            (List.map (fun pk => 2 ^ pk.height.val) (List.filter (IsOver s.val e.val) l.val)).sum := by
          rfl
        omega) as ⟨sibs, hsibs⟩
    refine ⟨_, rfl, rfl, rfl, by simpa using hb, by simpa using ho, by simpa using ha, ?_⟩
    simp only
    rw [hsibs, hd]
    simp [List.flatMap_map, toSub]

/-! ## The layout -/

omit ret in
/-- The hasher's fold is `FamilyNodes`' fold. -/
theorem hasher_fold_eq (a b : D) : HI.fold hasher a b = ok (foldF law a b) := by
  have := fold.spec law a b
  obtain ⟨d, hd, hp⟩ := spec_exists this
  simp only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes,
    merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.fold] at hd
  rw [hd, hp]

omit law ret in
/-- Whether a bagging is backward. -/
def backwardOf : merkle.Bagging → Bool
  | .ForwardFold => false
  | .BackwardFold => true

omit law ret in
/-- `Blueprint::from_plan` splits the peaks before the range at the number it folds and those after
it at the number it lists. -/
theorem from_plan.spec (plan : merkle.proof.RangePlan F) (I : Std.Usize) (bagging : merkle.Bagging)
    (hI : I.val ≤ plan.before.length + plan.overlapping.length + plan.after.length)
    (small : plan.before.length + plan.overlapping.length + plan.after.length ≤ 64) :
    merkle.proof.Blueprint.from_plan AI.FamilyInst plan I bagging ⦃ r => ∃ bp, r = .Ok bp ∧
      bp.leaves = plan.leaves ∧ bp.siblings = plan.siblings ∧
      bp.fold_prefix.val = plan.before.val.take
        (if backwardOf bagging then min I.val plan.before.length else plan.before.length) ∧
      bp.prefix_active_peaks.val = plan.before.val.drop
        (if backwardOf bagging then min I.val plan.before.length else plan.before.length) ∧
      bp.after_peaks.val = plan.after.val.take
        (if backwardOf bagging then
          min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
        else plan.after.length) ∧
      bp.suffix_peaks.val = plan.after.val.drop
        (if backwardOf bagging then
          min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
        else plan.after.length) ⦄ := by
  unfold merkle.proof.Blueprint.from_plan
  simp only [alloc.vec.Vec.length] at hI small
  cases bagging
  · step*
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    simp_all [alloc.vec.Vec.length, backwardOf]
  · step*
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    simp only [backwardOf, ite_true]
    simp only [core.cmp.impls.OrdUsize.min] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [prefix_active_peaks_post1]; congr 1; split_ifs <;> simp [Nat.min_def] <;> (try intro) <;> scalar_tac
    · rw [prefix_active_peaks_post]; congr 1; split_ifs <;> simp [Nat.min_def] <;> (try intro) <;> scalar_tac
    · rw [suffix_peaks_post1]; congr 1; split_ifs <;> simp [Nat.min_def, x_post, first_after_post] <;> (try intro) <;> scalar_tac
    · rw [suffix_peaks_post]; congr 1; split_ifs <;> simp [Nat.min_def, x_post, first_after_post] <;> (try intro) <;> scalar_tac

end Plan

/-! ## Building the proof -/

section Proof

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))
  {T : Type _} (GI : core.ops.function.Fn T (merkle.position.Position F) (Option D)) (g : T)

/-- `get_node` supplies the digest `d` at each position `p`. -/
def Gets (ps : List (merkle.position.Position F)) (ds : List D) : Prop :=
  List.Forall₂ (fun p d => GI.call g p = ok (some d)) ps ds

theorem bagList_append (z : D) : ∀ (xs : List D),
    bagList law (xs ++ [z]) = some (xs.foldr (fun d a => foldF law d a) z) := by
  intro xs
  induction xs with
  | nil => simp [bagList]
  | cons x xs ih =>
    cases xs with
    | nil => simp [bagList]
    | cons y ys =>
      simp only [List.cons_append, bagList] at ih ⊢
      rw [ih]
      simp

theorem branch_ok_eq {α β : Type _} (v : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := β) v) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

theorem forall₂_snoc {α β : Type _} {R : α → β → Prop} : ∀ (l : List α) (a : α) (ds : List β),
    List.Forall₂ R (l ++ [a]) ds → ∃ ds' d, List.Forall₂ R l ds' ∧ R a d ∧ ds = ds' ++ [d] := by
  intro l
  induction l with
  | nil =>
    intro a ds h
    cases h with
    | cons h1 h2 => cases h2; exact ⟨[], _, List.Forall₂.nil, h1, rfl⟩
  | cons x l ih =>
    intro a ds h
    cases h with
    | cons h1 h2 =>
      obtain ⟨ds', d, h3, h4, rfl⟩ := ih a _ h2
      exact ⟨_ :: ds', d, List.Forall₂.cons h1 h3, h4, rfl⟩

-- The closure states are pairs: let rewriting see through their type names.
set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.proof.Blueprint.build_proof.closure_1
  merkle.proof.Blueprint.build_proof.closure_2

theorem node_call_eq {p : merkle.position.Position F} {d : D} (h : GI.call g p = ok (some d)) :
    merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call
      AI.FamilyInst HI GI g p = ok (.Ok d) := by
  simp [merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
    h, core.option.Option.ok_or]

theorem slice_next_some {α : Type _} (it : core.slice.iter.Iter α)
    (h : it.i < it.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next it =
      ok (some it.slice.val[it.i], { it with i := it.i + 1 }) := by
  simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val, h, ↓reduceDIte]
  rfl

theorem slice_next_none {α : Type _} (it : core.slice.iter.Iter α)
    (h : ¬ it.i < it.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val, h, ↓reduceDIte]

/-- The iterator over individual_positions: the positions of the subtrees, then the listed positions. -/
local notation:max "positionsNext" FI:max =>
  core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter (merkle.proof.Subtree _))
      (merkle.proof.Blueprint.individual_positions.closure.Insts.CoreOpsFunctionFnMutTupleShared0SubtreePosition FI))
    (core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter (merkle.position.Position _))
      (merkle.position.Position.Insts.CoreMarkerCopy FI))

theorem positions_next_some (itB : core.slice.iter.Iter (merkle.position.Position F))
    (h : itB.i < itB.slice.val.length) :
    positionsNext AI.FamilyInst ⟨none, ⟨itB⟩⟩ =
      ok (some itB.slice.val[itB.i], ⟨none, ⟨{ itB with i := itB.i + 1 }⟩⟩) := by
  simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next,
    slice_next_some itB h]

theorem positions_next_none (itB : core.slice.iter.Iter (merkle.position.Position F))
    (h : ¬ itB.i < itB.slice.val.length) :
    positionsNext AI.FamilyInst ⟨none, ⟨itB⟩⟩ = ok (none, ⟨none, ⟨itB⟩⟩) := by
  simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next,
    slice_next_none itB h]

theorem positions_next_subtree (itA : core.slice.iter.Iter (merkle.proof.Subtree F))
    (b : core.iter.adapters.copied.Copied (core.slice.iter.Iter (merkle.position.Position F)))
    (h : itA.i < itA.slice.val.length) :
    positionsNext AI.FamilyInst ⟨some ⟨itA, ()⟩, b⟩ =
      ok (some itA.slice.val[itA.i].pos, ⟨some ⟨{ itA with i := itA.i + 1 }, ()⟩, b⟩) := by
  simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    merkle.proof.Blueprint.individual_positions.closure.Insts.CoreOpsFunctionFnMutTupleShared0SubtreePosition,
    merkle.proof.Blueprint.individual_positions.closure.Insts.CoreOpsFunctionFnMutTupleShared0SubtreePosition.call_mut,
    slice_next_some itA h]

theorem positions_next_subtrees_done (itA : core.slice.iter.Iter (merkle.proof.Subtree F))
    (b : core.iter.adapters.copied.Copied (core.slice.iter.Iter (merkle.position.Position F)))
    (h : ¬ itA.i < itA.slice.val.length) :
    positionsNext AI.FamilyInst ⟨some ⟨itA, ()⟩, b⟩ = positionsNext AI.FamilyInst ⟨none, b⟩ := by
  simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    slice_next_none itA h]

/-- Left-folding `rest.iter().try_fold(acc, |acc, sub| node(sub.pos).map(|d| hasher.fold(&acc, &d)))`. -/
theorem try_fold_subtrees_loop.spec : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.proof.Subtree F)) (acc : D) (ds : List D),
    iter.slice.length - iter.i = m →
    Gets GI g ((iter.slice.val.drop iter.i).map (·.pos)) ds →
    core.iter.traits.iterator.Iterator.try_fold_loop
      (core.iter.traits.iterator.IteratorSliceIter (merkle.proof.Subtree F))
      (merkle.proof.Blueprint.build_proof.closure_1.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0SubtreeResultClause1_DigestError AI.FamilyInst HI GI)
      (core.result.Result.Insts.CoreOpsTry_traitTry D (merkle.Error F))
      rfl iter acc ((g, hasher) : merkle.proof.Blueprint.build_proof.closure_1 F H T PT NT PHT D) ⦃ r => r.1 = .Ok (ds.foldl (foldF law) acc) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter acc ds hm hr
    erw [core.iter.traits.iterator.Iterator.try_fold_loop_eq]
    simp only [core.iter.traits.iterator.IteratorSliceIter]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [this] at hr
    cases hr
    rw [ho, hnone]
    simp [core.result.Result.Insts.CoreOpsTry_traitTry,
      core.result.Result.Insts.CoreOpsTry_traitTry.from_output]
  | succ m ih =>
    intro iter acc ds hm hr
    erw [core.iter.traits.iterator.Iterator.try_fold_loop_eq]
    simp only [core.iter.traits.iterator.IteratorSliceIter]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [ho, List.getElem?_eq_getElem hlt]
    simp only
    rw [List.drop_eq_getElem_cons hlt, List.map_cons] at hr
    obtain ⟨d, ds', hd, hr', rfl⟩ : ∃ d ds', GI.call g iter.slice.val[iter.i].pos = ok (some d) ∧
        Gets GI g ((iter.slice.val.drop (iter.i + 1)).map (·.pos)) ds' ∧ ds = d :: ds' := by
      cases hr with
      | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    have hcall : merkle.proof.Blueprint.build_proof.closure_1.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0SubtreeResultClause1_DigestError.call_mut
        AI.FamilyInst HI GI (g, hasher) (acc, iter.slice.val[iter.i]) = ok (.Ok (foldF law acc d), (g, hasher)) := by
      simp [merkle.proof.Blueprint.build_proof.closure_1.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0SubtreeResultClause1_DigestError,
        merkle.proof.Blueprint.build_proof.closure_1.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0SubtreeResultClause1_DigestError.call_mut,
        merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
        merkle.proof.Blueprint.build_proof.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleClause1_DigestClause1_Digest,
        merkle.proof.Blueprint.build_proof.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleClause1_DigestClause1_Digest.call_once,
        hd, core.option.Option.ok_or, core.result.Result.map, hasher_fold_eq law]
    erw [hcall]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry_traitTry, branch_ok_eq]
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    exact ih iter1 (foldF law acc d) ds' (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact hr')

theorem try_fold_subtrees.spec (iter : core.slice.iter.Iter (merkle.proof.Subtree F)) (acc : D)
    (ds : List D) (hr : Gets GI g ((iter.slice.val.drop iter.i).map (·.pos)) ds) :
    core.iter.traits.iterator.Iterator.try_fold.default
      (core.iter.traits.iterator.IteratorSliceIter (merkle.proof.Subtree F))
      (merkle.proof.Blueprint.build_proof.closure_1.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0SubtreeResultClause1_DigestError AI.FamilyInst HI GI)
      (core.result.Result.Insts.CoreOpsTry_traitTry D (merkle.Error F))
      iter acc (g, hasher) ⦃ r => r.1 = .Ok (ds.foldl (foldF law) acc) ⦄ := by
  unfold core.iter.traits.iterator.Iterator.try_fold.default
  rw [dif_pos rfl]
  exact try_fold_subtrees_loop.spec law GI g _ iter acc ds rfl hr

/-- Right-folding `rest.iter().rev().try_fold(acc, |acc, &pos| node(pos).map(|d| hasher.fold(&d, &acc)))`. -/
theorem rev_try_fold_positions_loop.spec : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.position.Position F)) (acc : D) (ds : List D),
    iter.i = 0 → iter.slice.val.length = m →
    Gets GI g iter.slice.val ds →
    core.iter.traits.iterator.Iterator.try_fold_loop
      (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT (merkle.position.Position F)))
      (merkle.proof.Blueprint.build_proof.closure_2.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0PositionResultClause1_DigestError AI.FamilyInst HI GI)
      (core.result.Result.Insts.CoreOpsTry_traitTry D (merkle.Error F))
      rfl ⟨iter⟩ acc ((g, hasher) : merkle.proof.Blueprint.build_proof.closure_2 F H T PT NT PHT D) ⦃ r => r.1 = .Ok (ds.foldr (fun d a => foldF law d a) acc) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter acc ds hi hm hr
    erw [core.iter.traits.iterator.Iterator.try_fold_loop_eq]
    have hempty : iter.slice.val = [] := List.eq_nil_of_length_eq_zero hm
    rw [hempty] at hr
    cases hr
    simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT,
      core.slice.iter.IteratorSliceIter.next_back, hempty,
      core.result.Result.Insts.CoreOpsTry_traitTry,
      core.result.Result.Insts.CoreOpsTry_traitTry.from_output]
  | succ m ih =>
    intro iter acc ds hi hm hr
    erw [core.iter.traits.iterator.Iterator.try_fold_loop_eq]
    have hlt : iter.i < iter.slice.val.length := by omega
    have hsplit : iter.slice.val = iter.slice.val.take m ++ [iter.slice.val[m]'(by omega)] := by
      have := List.take_append_drop m iter.slice.val
      have hd : iter.slice.val.drop m = [iter.slice.val[m]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
      rw [hd] at this; exact this.symm
    rw [hsplit] at hr
    obtain ⟨ds', d, hr', hd, rfl⟩ := forall₂_snoc _ _ _ hr
    have hltm : iter.i < m + 1 := by omega
    have hnb : (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT (merkle.position.Position F))).next ⟨iter⟩ =
        ok (some (iter.slice.val[m]'(by omega)), ⟨{ iter with slice := Slice.from (iter.slice.val.take m) (by have := iter.slice.property; simp only [List.length_take]; omega) }⟩) := by
      simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT,
        core.slice.iter.IteratorSliceIter.next_back, hm, hltm]
    rw [hnb]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    have hcall : merkle.proof.Blueprint.build_proof.closure_2.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0PositionResultClause1_DigestError.call_mut
        AI.FamilyInst HI GI (g, hasher) (acc, iter.slice.val[m]'(by omega)) = ok (.Ok (foldF law d acc), (g, hasher)) := by
      simp [merkle.proof.Blueprint.build_proof.closure_2.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0PositionResultClause1_DigestError,
        merkle.proof.Blueprint.build_proof.closure_2.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0PositionResultClause1_DigestError.call_mut,
        merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
        merkle.proof.Blueprint.build_proof.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleClause1_DigestClause1_Digest,
        merkle.proof.Blueprint.build_proof.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleClause1_DigestClause1_Digest.call_once,
        hd, core.option.Option.ok_or, core.result.Result.map, hasher_fold_eq law]
    erw [hcall]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry_traitTry, branch_ok_eq]
    have hrec := ih { iter with slice := Slice.from (iter.slice.val.take m) (by have := iter.slice.property; simp only [List.length_take]; omega) }
      (foldF law d acc) ds' hi (by simp [hm]) (by simpa [Gets] using hr')
    apply Std.WP.spec_mono hrec
    intro r hr1
    rw [hr1]; simp

theorem rev_try_fold_positions.spec (rest : Slice (merkle.position.Position F)) (acc : D)
    (ds : List D) (hr : Gets GI g rest.val ds) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.try_fold
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT (merkle.position.Position F))
      (merkle.proof.Blueprint.build_proof.closure_2.Insts.CoreOpsFunctionFnMutPairClause1_DigestShared0PositionResultClause1_DigestError AI.FamilyInst HI GI)
      (core.result.Result.Insts.CoreOpsTry_traitTry D (merkle.Error F))
      ⟨{ slice := rest, i := 0 }⟩ acc (g, hasher) ⦃ r => r.1 = .Ok (ds.foldr (fun d a => foldF law d a) acc) ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.try_fold
    core.iter.traits.iterator.Iterator.try_fold.default
  rw [dif_pos rfl]
  exact rev_try_fold_positions_loop.spec law GI g _ { slice := rest, i := 0 } acc ds rfl rfl hr

/-- Helper for the identical sibling loops in `Blueprint::build_proof`. -/
theorem build_proof_sib_loop00.spec (l : merkle.location.Location F) (I : Std.Usize) : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.position.Position F)) (digests : alloc.vec.Vec D)
    (ds : List D), iter.slice.length - iter.i = m →
    Gets GI g (iter.slice.val.drop iter.i) ds → digests.length + ds.length ≤ Std.Usize.max →
    merkle.proof.Blueprint.build_proof_loop0_loop0 AI.FamilyInst HI GI iter l I g digests ⦃ r =>
      ∃ proof, r = .Ok proof ∧ proof.leaves = l ∧ proof.inactive_peaks = I ∧
      proof.digests.val = digests.val ++ ds ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter digests ds hm hr _
    rw [merkle.proof.Blueprint.build_proof_loop0_loop0]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [this] at hr; cases hr; rw [ho, hnone]; simp
  | succ m ih =>
    intro iter digests ds hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop0_loop0]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [ho, List.getElem?_eq_getElem hlt]; simp only
    rw [List.drop_eq_getElem_cons hlt] at hr
    obtain ⟨d, ds', hd, hr', rfl⟩ : ∃ d ds', GI.call g iter.slice.val[iter.i] = ok (some d) ∧
        Gets GI g (iter.slice.val.drop (iter.i + 1)) ds' ∧ ds = d :: ds' := by
      cases hr with | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    simp only [merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
      hd, core.option.Option.ok_or, branch_ok_eq, Std.bind_ok]
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih iter1 digests1 ds' (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact hr')
      (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega) as ⟨r, proof, h1, h2, h3, h4⟩
    exact ⟨proof, h1, h2, h3, by rw [h4, hd1]; simp⟩

theorem build_proof_sib_loop01.spec (l : merkle.location.Location F) (I : Std.Usize) : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.position.Position F)) (digests : alloc.vec.Vec D)
    (ds : List D), iter.slice.length - iter.i = m →
    Gets GI g (iter.slice.val.drop iter.i) ds → digests.length + ds.length ≤ Std.Usize.max →
    merkle.proof.Blueprint.build_proof_loop0_loop1 AI.FamilyInst HI GI iter l I g digests ⦃ r =>
      ∃ proof, r = .Ok proof ∧ proof.leaves = l ∧ proof.inactive_peaks = I ∧
      proof.digests.val = digests.val ++ ds ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter digests ds hm hr _
    rw [merkle.proof.Blueprint.build_proof_loop0_loop1]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [this] at hr; cases hr; rw [ho, hnone]; simp
  | succ m ih =>
    intro iter digests ds hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop0_loop1]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [ho, List.getElem?_eq_getElem hlt]; simp only
    rw [List.drop_eq_getElem_cons hlt] at hr
    obtain ⟨d, ds', hd, hr', rfl⟩ : ∃ d ds', GI.call g iter.slice.val[iter.i] = ok (some d) ∧
        Gets GI g (iter.slice.val.drop (iter.i + 1)) ds' ∧ ds = d :: ds' := by
      cases hr with | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    simp only [merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
      hd, core.option.Option.ok_or, branch_ok_eq, Std.bind_ok]
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih iter1 digests1 ds' (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact hr')
      (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega) as ⟨r, proof, h1, h2, h3, h4⟩
    exact ⟨proof, h1, h2, h3, by rw [h4, hd1]; simp⟩

theorem build_proof_sib_loop10.spec (l : merkle.location.Location F) (I : Std.Usize) : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.position.Position F)) (digests : alloc.vec.Vec D)
    (ds : List D), iter.slice.length - iter.i = m →
    Gets GI g (iter.slice.val.drop iter.i) ds → digests.length + ds.length ≤ Std.Usize.max →
    merkle.proof.Blueprint.build_proof_loop1_loop0 AI.FamilyInst HI GI iter l I g digests ⦃ r =>
      ∃ proof, r = .Ok proof ∧ proof.leaves = l ∧ proof.inactive_peaks = I ∧
      proof.digests.val = digests.val ++ ds ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter digests ds hm hr _
    rw [merkle.proof.Blueprint.build_proof_loop1_loop0]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [this] at hr; cases hr; rw [ho, hnone]; simp
  | succ m ih =>
    intro iter digests ds hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop1_loop0]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [ho, List.getElem?_eq_getElem hlt]; simp only
    rw [List.drop_eq_getElem_cons hlt] at hr
    obtain ⟨d, ds', hd, hr', rfl⟩ : ∃ d ds', GI.call g iter.slice.val[iter.i] = ok (some d) ∧
        Gets GI g (iter.slice.val.drop (iter.i + 1)) ds' ∧ ds = d :: ds' := by
      cases hr with | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    simp only [merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
      hd, core.option.Option.ok_or, branch_ok_eq, Std.bind_ok]
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih iter1 digests1 ds' (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact hr')
      (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega) as ⟨r, proof, h1, h2, h3, h4⟩
    exact ⟨proof, h1, h2, h3, by rw [h4, hd1]; simp⟩

theorem build_proof_sib_loop11.spec (l : merkle.location.Location F) (I : Std.Usize) : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.position.Position F)) (digests : alloc.vec.Vec D)
    (ds : List D), iter.slice.length - iter.i = m →
    Gets GI g (iter.slice.val.drop iter.i) ds → digests.length + ds.length ≤ Std.Usize.max →
    merkle.proof.Blueprint.build_proof_loop1_loop1 AI.FamilyInst HI GI iter l I g digests ⦃ r =>
      ∃ proof, r = .Ok proof ∧ proof.leaves = l ∧ proof.inactive_peaks = I ∧
      proof.digests.val = digests.val ++ ds ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter digests ds hm hr _
    rw [merkle.proof.Blueprint.build_proof_loop1_loop1]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [this] at hr; cases hr; rw [ho, hnone]; simp
  | succ m ih =>
    intro iter digests ds hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop1_loop1]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [ho, List.getElem?_eq_getElem hlt]; simp only
    rw [List.drop_eq_getElem_cons hlt] at hr
    obtain ⟨d, ds', hd, hr', rfl⟩ : ∃ d ds', GI.call g iter.slice.val[iter.i] = ok (some d) ∧
        Gets GI g (iter.slice.val.drop (iter.i + 1)) ds' ∧ ds = d :: ds' := by
      cases hr with | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    simp only [merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
      hd, core.option.Option.ok_or, branch_ok_eq, Std.bind_ok]
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih iter1 digests1 ds' (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact hr')
      (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega) as ⟨r, proof, h1, h2, h3, h4⟩
    exact ⟨proof, h1, h2, h3, by rw [h4, hd1]; simp⟩

set_option maxHeartbeats 4000000 in
/-- Draining the `after_peaks` half of `individual_positions`, then bagging `suffix_peaks` and
pushing `siblings`, in `build_proof_loop0`. -/
theorem build_proof_loop0_b.spec (l : merkle.location.Location F)
    (suffix siblings : alloc.vec.Vec (merkle.position.Position F)) (I : Std.Usize)
    (dS dSib : List D) (hS : Gets GI g suffix.val dS) (hSib : Gets GI g siblings.val dSib) :
    ∀ (m : Nat) (itB : core.slice.iter.Iter (merkle.position.Position F))
      (digests : alloc.vec.Vec D) (dAP : List D),
      itB.slice.length - itB.i = m →
      Gets GI g (itB.slice.val.drop itB.i) dAP →
      digests.length + dAP.length + 1 + dSib.length ≤ Std.Usize.max →
      merkle.proof.Blueprint.build_proof_loop0 AI.FamilyInst HI GI ⟨none, ⟨itB⟩⟩ l suffix siblings hasher I g digests ⦃ r =>
        ∃ proof, r = .Ok proof ∧ proof.leaves = l ∧ proof.inactive_peaks = I ∧
        proof.digests.val = digests.val ++ dAP ++ (bagList law dS).toList ++ dSib ⦄ := by
  intro m
  induction m with
  | zero =>
    intro itB digests dAP hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop0]
    have hge : ¬(itB.i < itB.slice.val.length) := by
      simp only [Slice.length] at hm; omega
    have hdrop : itB.slice.val.drop itB.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [hdrop] at hr; cases hr
    rw [positions_next_none itB hge]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    step as ⟨o1, ho1, ho2⟩
    cases o1 with
    | none =>
      have he : suffix.val = [] := by simpa [deref_val] using ho1.mp rfl
      rw [he] at hS; cases hS
      simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
        core.slice.Slice.iter, Std.bind_ok]
      step with build_proof_sib_loop00.spec GI g l I _ { slice := siblings.deref, i := 0 } digests dSib rfl
        (by simpa [deref_val] using hSib) (by simp only [alloc.vec.Vec.length] at *; omega)
        as ⟨r, proof, h1, h2, h3, h4⟩
      exact ⟨proof, h1, h2, h3, by simp [h4, bagList]⟩
    | some p =>
      obtain ⟨last, rest⟩ := p
      obtain ⟨hsv, -⟩ := ho2 last rest rfl
      rw [deref_val] at hsv; rw [hsv] at hS
      obtain ⟨dR, dl, hR, hl, rfl⟩ := forall₂_snoc _ _ _ hS
      have hl : GI.call g last = ok (some dl) := hl
      dsimp only
      simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
        core.iter.traits.iterator.Iterator.rev.default,
        Std.uncurry_apply_pair,
        node_call_eq (AI := AI) (HI := HI) GI g hl, branch_ok_eq, Std.bind_ok]
      step with rev_try_fold_positions.spec law GI g rest dl dR hR as ⟨r2, _, hr2⟩
      simp only [hr2, branch_ok_eq, Std.bind_ok]
      have hl2 : digests.val.length < Std.Usize.max := by simp only [alloc.vec.Vec.length] at hroom; omega
      step as ⟨d1, hd1⟩
      simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
        core.slice.Slice.iter, Std.bind_ok]
      step with build_proof_sib_loop01.spec GI g l I _ { slice := siblings.deref, i := 0 } d1 dSib rfl
        (by simpa [deref_val] using hSib)
        (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega)
        as ⟨r, proof, h1, h2, h3, h4⟩
      exact ⟨proof, h1, h2, h3, by simp [h4, hd1, bagList_append law]⟩
  | succ m ih =>
    intro itB digests dAP hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop0]
    have hlt : itB.i < itB.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [List.drop_eq_getElem_cons hlt] at hr
    obtain ⟨d, dAP', hd, hr', rfl⟩ : ∃ d dAP', GI.call g itB.slice.val[itB.i] = ok (some d) ∧
        Gets GI g (itB.slice.val.drop (itB.i + 1)) dAP' ∧ dAP = d :: dAP' := by
      cases hr with | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    rw [positions_next_some itB hlt]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, node_call_eq (AI := AI) (HI := HI) GI g hd, branch_ok_eq]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih { itB with i := itB.i + 1 } digests1 dAP' (by simp only [Slice.length] at hm ⊢; omega)
      hr' (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega)
      as ⟨r, proof, h1, h2, h3, h4⟩
    exact ⟨proof, h1, h2, h3, by rw [h4, hd1]; simp⟩

set_option maxHeartbeats 4000000 in
/-- Draining `prefix_active_peaks` then `after_peaks` in `build_proof_loop0`. -/
theorem build_proof_loop0.spec (l : merkle.location.Location F)
    (suffix siblings : alloc.vec.Vec (merkle.position.Position F)) (I : Std.Usize)
    (itB : core.slice.iter.Iter (merkle.position.Position F))
    (dAP dS dSib : List D)
    (hAP : Gets GI g (itB.slice.val.drop itB.i) dAP)
    (hS : Gets GI g suffix.val dS) (hSib : Gets GI g siblings.val dSib) :
    ∀ (m : Nat) (itA : core.slice.iter.Iter (merkle.proof.Subtree F))
      (digests : alloc.vec.Vec D) (dPA : List D),
      itA.slice.length - itA.i = m →
      Gets GI g ((itA.slice.val.drop itA.i).map (·.pos)) dPA →
      digests.length + dPA.length + dAP.length + 1 + dSib.length ≤ Std.Usize.max →
      merkle.proof.Blueprint.build_proof_loop0 AI.FamilyInst HI GI ⟨some ⟨itA, ()⟩, ⟨itB⟩⟩ l suffix siblings hasher I g digests ⦃ r =>
        ∃ proof, r = .Ok proof ∧ proof.leaves = l ∧ proof.inactive_peaks = I ∧
        proof.digests.val = digests.val ++ dPA ++ dAP ++ (bagList law dS).toList ++ dSib ⦄ := by
  intro m
  induction m with
  | zero =>
    intro itA digests dPA hm hr hroom
    have hge : ¬(itA.i < itA.slice.val.length) := by
      simp only [Slice.length] at hm; omega
    have hdrop : itA.slice.val.drop itA.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [hdrop] at hr; cases hr
    -- One step of `build_proof_loop0` exhausts `itA` and delegates to `itB`, identical to `build_proof_loop0_b`
    have hstep : merkle.proof.Blueprint.build_proof_loop0 AI.FamilyInst HI GI ⟨some ⟨itA, ()⟩, ⟨itB⟩⟩ l suffix siblings hasher I g digests =
        merkle.proof.Blueprint.build_proof_loop0 AI.FamilyInst HI GI ⟨none, ⟨itB⟩⟩ l suffix siblings hasher I g digests := by
      conv_lhs => rw [merkle.proof.Blueprint.build_proof_loop0]
      conv_rhs => rw [merkle.proof.Blueprint.build_proof_loop0]
      rw [positions_next_subtrees_done itA _ hge]
    rw [hstep]
    simpa using build_proof_loop0_b.spec law GI g l suffix siblings I dS dSib hS hSib _ itB digests dAP rfl hAP hroom
  | succ m ih =>
    intro itA digests dPA hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop0]
    have hlt : itA.i < itA.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [List.drop_eq_getElem_cons hlt, List.map_cons] at hr
    obtain ⟨d, dPA', hd, hr', rfl⟩ : ∃ d dPA', GI.call g itA.slice.val[itA.i].pos = ok (some d) ∧
        Gets GI g ((itA.slice.val.drop (itA.i + 1)).map (·.pos)) dPA' ∧ dPA = d :: dPA' := by
      cases hr with | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    rw [positions_next_subtree itA _ hlt]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, node_call_eq (AI := AI) (HI := HI) GI g hd, branch_ok_eq]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih { itA with i := itA.i + 1 } digests1 dPA' (by simp only [Slice.length] at hm ⊢; omega)
      hr' (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega)
      as ⟨r, proof, h1, h2, h3, h4⟩
    exact ⟨proof, h1, h2, h3, by rw [h4, hd1]; simp⟩

set_option maxHeartbeats 4000000 in
theorem build_proof_loop1_b.spec (l : merkle.location.Location F)
    (suffix siblings : alloc.vec.Vec (merkle.position.Position F)) (I : Std.Usize)
    (dS dSib : List D) (hS : Gets GI g suffix.val dS) (hSib : Gets GI g siblings.val dSib) :
    ∀ (m : Nat) (itB : core.slice.iter.Iter (merkle.position.Position F))
      (digests : alloc.vec.Vec D) (dAP : List D),
      itB.slice.length - itB.i = m →
      Gets GI g (itB.slice.val.drop itB.i) dAP →
      digests.length + dAP.length + 1 + dSib.length ≤ Std.Usize.max →
      merkle.proof.Blueprint.build_proof_loop1 AI.FamilyInst HI GI ⟨none, ⟨itB⟩⟩ l suffix siblings hasher I g digests ⦃ r =>
        ∃ proof, r = .Ok proof ∧ proof.leaves = l ∧ proof.inactive_peaks = I ∧
        proof.digests.val = digests.val ++ dAP ++ (bagList law dS).toList ++ dSib ⦄ := by
  intro m
  induction m with
  | zero =>
    intro itB digests dAP hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop1]
    have hge : ¬(itB.i < itB.slice.val.length) := by
      simp only [Slice.length] at hm; omega
    have hdrop : itB.slice.val.drop itB.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [hdrop] at hr; cases hr
    rw [positions_next_none itB hge]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    step as ⟨o1, ho1, ho2⟩
    cases o1 with
    | none =>
      have he : suffix.val = [] := by simpa [deref_val] using ho1.mp rfl
      rw [he] at hS; cases hS
      simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
        core.slice.Slice.iter, Std.bind_ok]
      step with build_proof_sib_loop10.spec GI g l I _ { slice := siblings.deref, i := 0 } digests dSib rfl
        (by simpa [deref_val] using hSib) (by simp only [alloc.vec.Vec.length] at *; omega)
        as ⟨r, proof, h1, h2, h3, h4⟩
      exact ⟨proof, h1, h2, h3, by simp [h4, bagList]⟩
    | some p =>
      obtain ⟨last, rest⟩ := p
      obtain ⟨hsv, -⟩ := ho2 last rest rfl
      rw [deref_val] at hsv; rw [hsv] at hS
      obtain ⟨dR, dl, hR, hl, rfl⟩ := forall₂_snoc _ _ _ hS
      have hl : GI.call g last = ok (some dl) := hl
      dsimp only
      simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
        core.iter.traits.iterator.Iterator.rev.default,
        Std.uncurry_apply_pair,
        node_call_eq (AI := AI) (HI := HI) GI g hl, branch_ok_eq, Std.bind_ok]
      step with rev_try_fold_positions.spec law GI g rest dl dR hR as ⟨r2, _, hr2⟩
      simp only [hr2, branch_ok_eq, Std.bind_ok]
      have hl2 : digests.val.length < Std.Usize.max := by simp only [alloc.vec.Vec.length] at hroom; omega
      step as ⟨d1, hd1⟩
      simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
        core.slice.Slice.iter, Std.bind_ok]
      step with build_proof_sib_loop11.spec GI g l I _ { slice := siblings.deref, i := 0 } d1 dSib rfl
        (by simpa [deref_val] using hSib)
        (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega)
        as ⟨r, proof, h1, h2, h3, h4⟩
      exact ⟨proof, h1, h2, h3, by simp [h4, hd1, bagList_append law]⟩
  | succ m ih =>
    intro itB digests dAP hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop1]
    have hlt : itB.i < itB.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [List.drop_eq_getElem_cons hlt] at hr
    obtain ⟨d, dAP', hd, hr', rfl⟩ : ∃ d dAP', GI.call g itB.slice.val[itB.i] = ok (some d) ∧
        Gets GI g (itB.slice.val.drop (itB.i + 1)) dAP' ∧ dAP = d :: dAP' := by
      cases hr with | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    rw [positions_next_some itB hlt]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, node_call_eq (AI := AI) (HI := HI) GI g hd, branch_ok_eq]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih { itB with i := itB.i + 1 } digests1 dAP' (by simp only [Slice.length] at hm ⊢; omega)
      hr' (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega)
      as ⟨r, proof, h1, h2, h3, h4⟩
    exact ⟨proof, h1, h2, h3, by rw [h4, hd1]; simp⟩

set_option maxHeartbeats 4000000 in
theorem build_proof_loop1.spec (l : merkle.location.Location F)
    (suffix siblings : alloc.vec.Vec (merkle.position.Position F)) (I : Std.Usize)
    (itB : core.slice.iter.Iter (merkle.position.Position F))
    (dAP dS dSib : List D)
    (hAP : Gets GI g (itB.slice.val.drop itB.i) dAP)
    (hS : Gets GI g suffix.val dS) (hSib : Gets GI g siblings.val dSib) :
    ∀ (m : Nat) (itA : core.slice.iter.Iter (merkle.proof.Subtree F))
      (digests : alloc.vec.Vec D) (dPA : List D),
      itA.slice.length - itA.i = m →
      Gets GI g ((itA.slice.val.drop itA.i).map (·.pos)) dPA →
      digests.length + dPA.length + dAP.length + 1 + dSib.length ≤ Std.Usize.max →
      merkle.proof.Blueprint.build_proof_loop1 AI.FamilyInst HI GI ⟨some ⟨itA, ()⟩, ⟨itB⟩⟩ l suffix siblings hasher I g digests ⦃ r =>
        ∃ proof, r = .Ok proof ∧ proof.leaves = l ∧ proof.inactive_peaks = I ∧
        proof.digests.val = digests.val ++ dPA ++ dAP ++ (bagList law dS).toList ++ dSib ⦄ := by
  intro m
  induction m with
  | zero =>
    intro itA digests dPA hm hr hroom
    have hge : ¬(itA.i < itA.slice.val.length) := by
      simp only [Slice.length] at hm; omega
    have hdrop : itA.slice.val.drop itA.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [hdrop] at hr; cases hr
    have hstep : merkle.proof.Blueprint.build_proof_loop1 AI.FamilyInst HI GI ⟨some ⟨itA, ()⟩, ⟨itB⟩⟩ l suffix siblings hasher I g digests =
        merkle.proof.Blueprint.build_proof_loop1 AI.FamilyInst HI GI ⟨none, ⟨itB⟩⟩ l suffix siblings hasher I g digests := by
      conv_lhs => rw [merkle.proof.Blueprint.build_proof_loop1]
      conv_rhs => rw [merkle.proof.Blueprint.build_proof_loop1]
      rw [positions_next_subtrees_done itA _ hge]
    rw [hstep]
    simpa using build_proof_loop1_b.spec law GI g l suffix siblings I dS dSib hS hSib _ itB digests dAP rfl hAP hroom
  | succ m ih =>
    intro itA digests dPA hm hr hroom
    rw [merkle.proof.Blueprint.build_proof_loop1]
    have hlt : itA.i < itA.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [List.drop_eq_getElem_cons hlt, List.map_cons] at hr
    obtain ⟨d, dPA', hd, hr', rfl⟩ : ∃ d dPA', GI.call g itA.slice.val[itA.i].pos = ok (some d) ∧
        Gets GI g ((itA.slice.val.drop (itA.i + 1)).map (·.pos)) dPA' ∧ dPA = d :: dPA' := by
      cases hr with | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    rw [positions_next_subtree itA _ hlt]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, node_call_eq (AI := AI) (HI := HI) GI g hd, branch_ok_eq]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih { itA with i := itA.i + 1 } digests1 dPA' (by simp only [Slice.length] at hm ⊢; omega)
      hr' (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega)
      as ⟨r, proof, h1, h2, h3, h4⟩
    exact ⟨proof, h1, h2, h3, by rw [h4, hd1]; simp⟩

set_option maxHeartbeats 4000000 in
/-- `Blueprint::build_proof` lays out the digests `get_node` supplies: the fold of those of the
peaks folded before the range, those of the peaks listed, the bag of those of the peaks bagged
after it, and those of the siblings. -/
theorem build_proof.spec (bp : merkle.proof.Blueprint F) (I : Std.Usize)
    (dF dPA dAP dS dSib : List D)
    (hF : Gets GI g (bp.fold_prefix.val.map (·.pos)) dF)
    (hPA : Gets GI g (bp.prefix_active_peaks.val.map (·.pos)) dPA)
    (hAP : Gets GI g bp.after_peaks.val dAP)
    (hS : Gets GI g bp.suffix_peaks.val dS)
    (hSib : Gets GI g bp.siblings.val dSib)
    (room : bp.prefix_active_peaks.length + bp.after_peaks.length + bp.siblings.length + 2 ≤
      Std.Usize.max) :
    merkle.proof.Blueprint.build_proof AI.FamilyInst HI GI bp hasher I g ⦃ r => ∃ proof, r = .Ok proof ∧
      proof.leaves = bp.leaves ∧ proof.inactive_peaks = I ∧
      proof.digests.val = (foldList law dF).toList ++ dPA ++ dAP ++ (bagList law dS).toList ++
        dSib ⦄ := by
  have lPA := List.Forall₂.length_eq hPA
  have lAP := List.Forall₂.length_eq hAP
  have lSib := List.Forall₂.length_eq hSib
  simp only [List.length_map] at lPA lAP lSib
  simp only [alloc.vec.Vec.length] at room
  have hsum : ∀ (a : Nat), a ≤ 1 → ∀ (b : Nat), b ≤ 1 →
      a + dPA.length + dAP.length + dSib.length + b ≤ Std.Usize.max := by
    intro a ha b hb
    omega
  have hindiv : merkle.proof.Blueprint.individual_positions AI.FamilyInst bp =
      ok ⟨some ⟨{ slice := bp.prefix_active_peaks.deref, i := 0 }, ()⟩,
          ⟨{ slice := bp.after_peaks.deref, i := 0 }⟩⟩ := by
    simp [merkle.proof.Blueprint.individual_positions, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.map.default,
      core.iter.traits.iterator.Iterator.copied.default,
      core.iter.traits.iterator.Iterator.chain.default,
      core.iter.traits.collect.IntoIterator.Blanket]
  unfold merkle.proof.Blueprint.build_proof
  obtain ⟨o, ho, hop⟩ := spec_exists (core.slice.Slice.split_first.spec bp.fold_prefix.deref)
  simp only [ho]
  step*
  all_goals by_cases hb : b = true <;> simp only [hb, ite_true, ite_false, Std.bind_ok, Bool.false_eq_true]
  all_goals step*
  all_goals by_cases hb1 : b1 = true <;> simp only [hb1, core.convert.num.FromUsizeBool.from,
    decide_true, decide_false, not_true_eq_false, not_false_eq_true, lift, Std.bind_ok, ite_true,
    ite_false, Bool.false_eq_true]
  all_goals step*
  all_goals try
    (have hnone : o = none := ‹_›
     have he : bp.fold_prefix.val = [] := by simpa [deref_val] using hop.1.mp hnone
     rw [he] at hF
     cases hF
     simp only [hindiv, Std.bind_ok]
     have ht := build_proof_loop0.spec law GI g bp.leaves bp.suffix_peaks bp.siblings I
       { slice := bp.after_peaks.deref, i := 0 } dAP dS dSib (by simpa [deref_val] using hAP) hS hSib
       _ { slice := bp.prefix_active_peaks.deref, i := 0 } (alloc.vec.Vec.with_capacity D i8) dPA rfl
       (by simpa [deref_val] using hPA)
       (by
         simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.length]
         have := hsum 0 (by omega) 1 (by omega); omega)
     apply Std.WP.spec_mono ht
     rintro r ⟨proof, h1, h2, h3, h4⟩
     exact ⟨proof, h1, h2, h3, by
       rw [h4]; simp [foldList, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]⟩)
  all_goals
    (obtain ⟨first, rest⟩ := p
     have hsome : o = some (first, rest) := ‹_›
     obtain ⟨hfv, -⟩ := hop.2 first rest hsome
     rw [deref_val] at hfv
     rw [hfv, List.map_cons] at hF
     obtain ⟨d0, dF', h0, hF', rfl⟩ : ∃ d0 dF', GI.call g first.pos = ok (some d0) ∧
         Gets GI g (rest.val.map (·.pos)) dF' ∧ dF = d0 :: dF' := by
       cases hF with
       | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
     have hcl : merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call
         AI.FamilyInst HI GI g first.pos = ok (.Ok d0) := by
       simp [merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
         h0, core.option.Option.ok_or]
     simp only [uncurry, core.slice.Slice.iter, hcl, Std.bind_ok, branch_ok_eq]
     step with try_fold_subtrees.spec law GI g { slice := rest, i := 0 } d0 dF' (by simpa using hF') as ⟨r1, _, hr1⟩
     simp only [hr1, Std.bind_ok, branch_ok_eq]
     have hcap : (alloc.vec.Vec.with_capacity D i8).length < Std.Usize.max := by
       simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.length]
       have := hsum 1 (by omega) 1 (by omega); omega
     step as ⟨X, hX⟩
     simp only [hindiv, Std.bind_ok]
     have ht := build_proof_loop1.spec law GI g bp.leaves bp.suffix_peaks bp.siblings I
       { slice := bp.after_peaks.deref, i := 0 } dAP dS dSib (by simpa [deref_val] using hAP) hS hSib
       _ { slice := bp.prefix_active_peaks.deref, i := 0 } X dPA rfl
       (by simpa [deref_val] using hPA)
       (by
         simp only [alloc.vec.Vec.length, hX]
         simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
         have := hsum 1 (by omega) 1 (by omega); omega)
     apply Std.WP.spec_mono ht
     rintro r ⟨proof, h1, h2, h3, h4⟩
     exact ⟨proof, h1, h2, h3, by
       rw [h4, hX]; simp [foldList, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]⟩)

end Proof

/-! ## The honest proof -/

section Honest

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))
  (ret : surface.Returns AI HI)
  {T : Type _} (GI : core.ops.function.Fn T (merkle.position.Position F) (Option D)) (g : T)

omit ret in
theorem gets_map {α : Type _} (xs : List α) (fp : α → merkle.position.Position F) (fd : α → D)
    (h : ∀ x ∈ xs, GI.call g (fp x) = ok (some (fd x))) : Gets GI g (xs.map fp) (xs.map fd) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    exact List.Forall₂.cons (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

omit ret in
/-- `FamilyNodes`' bagging is the hasher's. -/
theorem backward_eq (b : merkle.Bagging) (hb : HI.root_bagging hasher = ok b) :
    backwardF law = backwardOf b := by
  have := backward.spec law
  obtain ⟨o, ho, hp⟩ := spec_exists this
  simp only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes,
    merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.backward, hb,
    Std.bind_ok, merkle.Bagging.Insts.CoreCmpPartialEqBagging.eq] at ho
  rw [← hp]
  cases b <;> simp_all [backwardOf] <;> rw [← ho] <;> simp [read_discriminant, merkle.Bagging.read_discriminant]

omit ret in
theorem gets_flatMap {α : Type _} (f : α → List (merkle.position.Position F)) (h : α → List D) :
    ∀ (xs : List α), (∀ x ∈ xs, Gets GI g (f x) (h x)) → Gets GI g (xs.flatMap f) (xs.flatMap h) := by
  intro xs
  induction xs with
  | nil => intro _; exact List.Forall₂.nil
  | cons x xs ih =>
    intro hx
    simp only [List.flatMap_cons]
    exact List.rel_append (hx x List.mem_cons_self)
      (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)))

theorem flatMap_sibs_length (s e : Nat) : ∀ (ps : List element.Peak),
    (ps.flatMap (fun pk => sibsN law s e pk.position pk.height.val pk.start.val)).length ≤
      widthN ps := by
  intro ps
  induction ps with
  | nil => simp [widthN]
  | cons pk ps ih =>
    have := sibsN_length_le law s e pk.height.val pk.position pk.start.val
    simp only [List.flatMap_cons, List.length_append, widthN, List.map_cons, List.sum_cons] at ih ⊢
    omega

set_option maxHeartbeats 4000000 in
include ret in
/-- `RangePlan::build` of the plan `RangePlan::new` gives, with a `get_node` that supplies the
honest digest of every peak and every sibling, lays out the honest proof. -/
theorem range_plan_build.spec (el : Nat → Slice Std.U8) (v s e : Std.U64)
    (l : alloc.vec.Vec element.Peak) (valid : ValidFrom l.val 0 v.val) (small : l.length ≤ 64)
    (room : v.val + 200 ≤ Std.Usize.max) (plan : merkle.proof.RangePlan F) (I : Std.Usize)
    (hI : I.val ≤ l.length)
    (hb : plan.before.val = (l.val.filter (IsBefore s.val)).map toSub)
    (ho : plan.overlapping.val = (l.val.filter (IsOver s.val e.val)).map toSub)
    (ha : plan.after.val = (l.val.filter (IsAfter s.val e.val)).map
      (fun pk => ((pk.position, ()) : merkle.position.Position F)))
    (hs : plan.siblings.val = ((l.val.filter (IsOver s.val e.val)).flatMap (fun pk =>
      sibsN law s.val e.val pk.position pk.height.val pk.start.val)).map
      (fun q => ((q.1, ()) : merkle.position.Position F)))
    (hpeak : ∀ pk ∈ l.val, GI.call g (pk.position, ()) = ok (some (peakDigestN law el pk)))
    (hsib : ∀ pk ∈ l.val.filter (IsOver s.val e.val),
      ∀ q ∈ sibsN law s.val e.val pk.position pk.height.val pk.start.val,
      GI.call g (q.1, ()) = ok (some (treeN law el q.1 q.2.1 q.2.2))) :
    merkle.proof.RangePlan.build AI.FamilyInst HI GI plan hasher I g ⦃ r => ∃ proof, r = .Ok proof ∧
      proof.leaves = plan.leaves ∧ proof.inactive_peaks = I ∧
      proof.digests.val = proofDigests law el s.val e.val I.val l.val ⦄ := by
  have hfl := filters_length s.val e.val l.val
  have hw := validFrom_width l.val 0 v.val valid
  have hwf := width_filter_le (IsOver s.val e.val) l.val
  have hsl := flatMap_sibs_length law s.val e.val (l.val.filter (IsOver s.val e.val))
  obtain ⟨bg, hbg⟩ := ret.root_bagging hasher
  have hbw := backward_eq law bg hbg
  have hlb : plan.before.length = (l.val.filter (IsBefore s.val)).length := by
    simp [alloc.vec.Vec.length, hb]
  have hlo : plan.overlapping.length = (l.val.filter (IsOver s.val e.val)).length := by
    simp [alloc.vec.Vec.length, ho]
  have hla : plan.after.length = (l.val.filter (IsAfter s.val e.val)).length := by
    simp [alloc.vec.Vec.length, ha]
  simp only [alloc.vec.Vec.length] at small hlb hlo hla hI
  unfold merkle.proof.RangePlan.build
  rw [hbg]
  simp only [Std.bind_ok]
  step with from_plan.spec plan I bg (by simp only [alloc.vec.Vec.length]; omega)
    (by simp only [alloc.vec.Vec.length]; omega) as ⟨r, bp, hrb, hleaves, hsibs, hfp, hpa, haf, hsu⟩
  simp only [hrb, branch_ok_eq, Std.bind_ok]
  have hmemB : ∀ x ∈ l.val.filter (IsBefore s.val), x ∈ l.val := fun x hx => (List.mem_filter.mp hx).1
  have hmemA : ∀ x ∈ l.val.filter (IsAfter s.val e.val), x ∈ l.val :=
    fun x hx => (List.mem_filter.mp hx).1
  apply Std.WP.spec_mono (build_proof.spec law GI g bp I
    (((l.val.filter (IsBefore s.val)).take
      (if backwardOf bg then min I.val plan.before.length else plan.before.length)).map
      (peakDigestN law el))
    (((l.val.filter (IsBefore s.val)).drop
      (if backwardOf bg then min I.val plan.before.length else plan.before.length)).map
      (peakDigestN law el))
    (((l.val.filter (IsAfter s.val e.val)).take
      (if backwardOf bg then
        min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
      else plan.after.length)).map (peakDigestN law el))
    (((l.val.filter (IsAfter s.val e.val)).drop
      (if backwardOf bg then
        min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
      else plan.after.length)).map (peakDigestN law el))
    ((l.val.filter (IsOver s.val e.val)).flatMap (fun pk =>
      (sibsN law s.val e.val pk.position pk.height.val pk.start.val).map
        (fun t => treeN law el t.1 t.2.1 t.2.2)))
    ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro r ⟨proof, h1, h2, h3, h4⟩
    refine ⟨proof, h1, by rw [h2, hleaves], h3, ?_⟩
    rw [h4]
    simp only [proofDigests, hbw, hlb, hlo, hla]
  · rw [hfp, hb, ← List.map_take, List.map_map]
    exact gets_map GI g _ _ _ (fun x hx => hpeak x (hmemB x (List.mem_of_mem_take hx)))
  · rw [hpa, hb, ← List.map_drop, List.map_map]
    exact gets_map GI g _ _ _ (fun x hx => hpeak x (hmemB x (List.mem_of_mem_drop hx)))
  · rw [haf, ha, ← List.map_take]
    exact gets_map GI g _ _ _ (fun x hx => hpeak x (hmemA x (List.mem_of_mem_take hx)))
  · rw [hsu, ha, ← List.map_drop]
    exact gets_map GI g _ _ _ (fun x hx => hpeak x (hmemA x (List.mem_of_mem_drop hx)))
  · rw [hsibs, hs, List.map_flatMap]
    apply gets_flatMap
    intro pk hpk
    exact gets_map GI g _ _ _ (fun q hq => hsib pk hpk q hq)
  · have h1 := congrArg List.length hpa
    have h2 := congrArg List.length haf
    have h4 := congrArg List.length hs
    simp only [List.length_drop, List.length_take, List.length_map] at h1 h2 h4
    simp only [alloc.vec.Vec.length] at *
    rw [h1, h2, hsibs, h4]
    have : (List.filter (IsAfter s.val e.val) l.val).length ≤ l.val.length := List.length_filter_le _ _
    have : (List.filter (IsBefore s.val) l.val).length ≤ l.val.length := List.length_filter_le _ _
    omega

omit ret in
/-- Each subtree `sibsN` lists is a node of the honest subtree it lies in. -/
theorem sibsN_entries (el : Nat → Slice Std.U8) (s e : Nat) : ∀ (n : Nat) (p : Std.U64) (f : Nat),
    ∀ q ∈ sibsN law s e p n f, (q.1, treeN law el q.1 q.2.1 q.2.2) ∈ entriesN law el p n f := by
  intro n
  induction n with
  | zero =>
    intro p f q hq
    simp only [sibsN] at hq
    split_ifs at hq
    · simp only [List.mem_singleton] at hq; subst hq; exact entriesN_mem_root law el p 0 f
    · simp at hq
  | succ n ih =>
    intro p f q hq
    simp only [sibsN] at hq
    split_ifs at hq
    · simp only [List.mem_singleton] at hq; subst hq; exact entriesN_mem_root law el p (n + 1) f
    · simp at hq
    · rcases List.mem_append.mp hq with h | h
      · exact (entriesN_children law el p n f).1 _ (ih _ _ q h)
      · exact (entriesN_children law el p n f).2 _ (ih _ _ q h)

end Honest

end commonware_storage.merkle.formal.prover
