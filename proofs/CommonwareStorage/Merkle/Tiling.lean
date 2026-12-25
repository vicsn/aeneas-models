module

public import CommonwareStorage.Merkle.MultiPositions
public import CommonwareStorage.Merkle.MultiReject

/-! # The peaks tile the leaves, and no two nodes share a position

From what the claims assume of a family (`Assumed.lean`): at every valid leaf count, `FamilyNodes::peaks`
lists peaks that tile the leaves (`family_peaks`), and at any other none (`family_peaks_none`). The
nodes of peaks that tile the leaves (`peakEntriesN`) have distinct positions (`peaks_nodup`).
Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.surface
open commonware_storage.merkle.proof commonware_storage.merkle.formal.environment.proof

local notation "NI" => merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position

variable {F H D PT NT PHT : Type _}
variable {AI : assumed.AF F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-- Every peak is the node of its leaves. -/
def Placed (AI : assumed.AF F PT NT PHT) (ps : List element.Peak) : Prop :=
  ∀ pk ∈ ps, assumed.At AI pk.start.val pk.height.val pk.position

/-- The peaks of an iterator that passes `tiles`, as the loop of `FamilyNodes::peaks` lists them. -/
theorem peaks_loop_tile (leaves : Std.U64) : ∀ (m : Nat) (it : PT) (start : Std.U64) (room : Std.Usize)
    (peaks : alloc.vec.Vec element.Peak), room.val = m → peaks.length + m = 64 →
    merkle.formal.environment.model.family.tiles_loop
      AI.FamilyInst.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst
      (merkle.formal.environment.model.family.AssumedFamily.peaks_tile.closure.Insts.CoreOpsFunctionFnPairU64PairPositionU32OptionU64
        AI) it () leaves start room = ok true →
    ∃ l ps, FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop AI it start peaks =
      ok (some l) ∧ l.val = peaks.val ++ ps ∧ l.length ≤ 64 ∧ ValidFrom ps start.val leaves.val ∧ Placed AI ps := by
  intro m
  induction m with
  | zero =>
    intro it start room peaks hr hm e
    unfold merkle.formal.environment.model.family.tiles_loop at e
    obtain ⟨⟨o, it'⟩, en, e⟩ := assumed.bind_ok_inv e
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop, en]
    cases o with
    | none =>
      have h : start = leaves := of_decide_eq_true (by simpa using e)
      exact ⟨peaks, [], by simp, by simp, by omega, by simp [ValidFrom, h], by simp [Placed]⟩
    | some a =>
      have : room = 0#usize := by scalar_tac
      simp [this] at e
  | succ m ih =>
    intro it start room peaks hr hm e
    unfold merkle.formal.environment.model.family.tiles_loop at e
    obtain ⟨⟨o, it'⟩, en, e⟩ := assumed.bind_ok_inv e
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop, en]
    cases o with
    | none =>
      have h : start = leaves := of_decide_eq_true (by simpa using e)
      exact ⟨peaks, [], by simp, by simp, by omega, by simp [ValidFrom, h], by simp [Placed]⟩
    | some a =>
      obtain ⟨⟨pos, ⟨⟩⟩, h⟩ := a
      have hr0 : ¬ room = 0#usize := by scalar_tac
      obtain ⟨r1, er, hr1⟩ := spec_exists (Std.Usize.sub_spec (x := room) (y := 1#usize) (by scalar_tac))
      simp only [hr0, ite_false, er, Std.bind_ok] at e
      obtain ⟨o, eo, e⟩ := assumed.bind_ok_inv e
      cases o with
      | none => simp at e
      | some next =>
        simp only at e
        obtain ⟨h64, hat, hnext, w, ew, ec⟩ := assumed.tile_step eo
        have hlt : ¬(alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) := by
          simp [merkle.MAX_PINNED_NODES]; scalar_tac
        have hb : ¬ h ≥ core.num.U64.BITS := by simp [core.num.U64.BITS]; omega
        obtain ⟨p1, ep, hp1⟩ := spec_exists (alloc.vec.Vec.push_spec peaks
          ({ position := pos, height := h, start := start } : element.Peak) (by scalar_tac))
        have hlen : p1.length = peaks.length + 1 := by
          simp [alloc.vec.Vec.length, hp1]
        obtain ⟨l, ps, el, hl, hl64, hv, hpl⟩ := ih it' next r1 p1 (by scalar_tac) (by omega) e
        refine ⟨l, { position := pos, height := h, start := start } :: ps, ?_, by rw [hl, hp1]; simp, hl64,
          ⟨rfl, h64, by simp only; scalar_tac, by simp only; rw [← hnext]; exact hv⟩, ?_⟩
        · simp only [Std.bind_ok, uncurry]
          rw [if_neg hlt, if_neg hb]
          simp only [show merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst (pos, ()) =
            ok pos from rfl, Std.bind_ok, ep, ew, lift, ec,
            core.option.Option.Insts.CoreOpsTry_traitTry.branch_some]
          exact el
        · intro pk hpk
          rcases List.mem_cons.mp hpk with rfl | hpk
          · exact hat
          · exact hpl pk hpk

/-- At a valid leaf count, `FamilyNodes::peaks` lists at most 64 peaks that tile the leaves. -/
theorem family_peaks (asm : assumed.Assumed AI) (nodes : FamilyNodes F H) (v : Std.U64)
    (mx : merkle.location.Location F) (hm : AI.FamilyInst.MAX_LEAVES = ok mx) (hv : v.val ≤ mx.1.val) :
    ∃ l, FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes v =
      ok (some l) ∧ l.length ≤ 64 ∧ ValidFrom l.val 0 v.val ∧ Placed AI l.val := by
  obtain ⟨size, it, hs, hit, -⟩ := asm.size (v, ()) mx hm hv
  obtain ⟨l, ps, el, hl, h64, hvf, hpl⟩ := peaks_loop_tile v 64 it 0#u64 merkle.MAX_PINNED_NODES
    (alloc.vec.Vec.new _) (by simp [merkle.MAX_PINNED_NODES]) (by simp) (asm.tiles (v, ()) mx hm hv hs hit)
  have hl' : l.val = ps := by simpa using hl
  refine ⟨l, ?_, h64, by rw [hl']; simpa using hvf, by rw [hl']; exact hpl⟩
  have htf : merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst (v, ()) =
      ok (.Ok size) := by
    unfold merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
      merkle.location.Location.is_valid
    simp [hm, location_as_u64_eq, hs, hv]
  unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks
  rw [location_new_eq, Std.bind_ok, htf]
  simp only [Std.bind_ok, core.result.Result.ok_Ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, hit]
  exact el

/-- At any other leaf count, `Position::try_from` fails. -/
theorem try_from_err (v : Std.U64) (mx : merkle.location.Location F)
    (hm : AI.FamilyInst.MAX_LEAVES = ok mx) (hv : ¬ v.val ≤ mx.1.val) :
    merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst (v, ()) =
      ok (.Err (merkle.Error.LocationOverflow (v, ()))) := by
  unfold merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
    merkle.location.Location.is_valid
  simp [hm, location_as_u64_eq, hv]

/-- At any other leaf count, `FamilyNodes::peaks` lists none. -/
theorem family_peaks_none (nodes : FamilyNodes F H) (v : Std.U64) (mx : merkle.location.Location F)
    (hm : AI.FamilyInst.MAX_LEAVES = ok mx) (hv : ¬ v.val ≤ mx.1.val) :
    FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes v = ok none := by
  unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks
  rw [location_new_eq, Std.bind_ok, try_from_err v mx hm hv]
  simp

/-- The peaks tile the leaves at every valid leaf count. -/
theorem family_peaks_valid (asm : assumed.Assumed AI) (hasher : H) (n : Std.U64) :
    range_bridge.PeaksValid AI HI hasher n := by
  intro m hm hn
  obtain ⟨l, hl, -, hv, -⟩ := family_peaks (HI := HI) asm { hasher, family := () } n m hm hn
  exact ⟨l, hl, hv⟩

theorem TraceL.nodes {it : PT} {ps : List element.Peak} (t : TraceL AI it ps) : assumed.Nodes AI ps := by
  induction t with
  | done _ => intro pk h; simp at h
  | step _ node hp hh _ ih =>
    intro pk h
    rcases List.mem_cons.mp h with rfl | h
    · rw [hp, hh]; exact node
    · exact ih pk h

/-- The peaks that `FamilyNodes::peaks` lists are nodes. -/
theorem family_nodes (ret : Returns AI HI) (nodes : FamilyNodes F H) (v : Std.U64) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI nodes v =
      ok (some l)) : assumed.Nodes AI l.val := by
  obtain ⟨_, s, -, -, hs, ⟨it, hit⟩, -⟩ := peaks_some_size ret nodes v l hp
  exact (peaks_some_list ret nodes v l hp s hs it hit).nodes

section Distinct

variable {hasher : H} {A : core.convert.AsRef D (Slice Std.U8)}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : FamilyNodes F H))
include law

/-- The nodes of a subtree are nodes of its leaves, each at a position of its own. -/
theorem entries_at (asm : assumed.Assumed AI) (el : Nat → Slice Std.U8) : ∀ (n : Nat) (p : Std.U64) (f : Nat),
    n < 64 → assumed.IsNode AI (p, ()) n → assumed.At AI f n p →
    (∀ e ∈ entriesN law el p n f, ∃ s h, assumed.At AI s h e.1 ∧ f ≤ s ∧ s + 2 ^ h ≤ f + 2 ^ n ∧ h ≤ n) ∧
      ((entriesN law el p n f).map Prod.fst).Nodup := by
  intro n
  induction n with
  | zero =>
    intro p f _ _ hat
    simp only [entriesN, List.mem_singleton, List.map_cons, List.map_nil, List.nodup_singleton, and_true]
    rintro e rfl
    exact ⟨f, 0, hat, le_refl _, le_refl _, le_refl _⟩
  | succ n ih =>
    intro p f h64 node hat
    obtain ⟨h, l, r, hh, hc, hl, hr⟩ := asm.at_children h64 hat
    obtain ⟨l', r', hc', nl, nr⟩ := asm.children (p, ()) h n hh node
    rw [hc] at hc'
    simp only [ok.injEq, Prod.mk.injEq] at hc'
    obtain ⟨rfl, rfl⟩ := hc'
    have hch : childrenN law p (n + 1) = (l.1, r.1) := by
      have := childrenN_family hasher law (p, ()) h (by omega) (by rw [hh]; exact node) l r hc
      rwa [hh] at this
    have h0 : 0 < 2 ^ n := Nat.two_pow_pos _
    have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    obtain ⟨al, dl⟩ := ih l.1 f (by omega) nl hl
    obtain ⟨ar, dr⟩ := ih r.1 (f + 2 ^ n) (by omega) nr hr
    simp only [entriesN, hch, List.map_append, List.map_cons, List.map_nil]
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (he | he) | rfl
      · obtain ⟨s, g, a, b, c, d⟩ := al e he; exact ⟨s, g, a, b, by omega, by omega⟩
      · obtain ⟨s, g, a, b, c, d⟩ := ar e he; exact ⟨s, g, a, by omega, by omega, by omega⟩
      · exact ⟨f, n + 1, hat, le_refl _, le_refl _, le_refl _⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨dl, dr, ?_⟩, List.nodup_singleton _, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hy
        obtain ⟨s, g, a, b, c, -⟩ := al e he
        obtain ⟨s', g', a', b', c', -⟩ := ar e' he'
        obtain ⟨rfl, rfl⟩ := asm.at_inj a (hxy ▸ a')
        have := Nat.two_pow_pos g; omega
      · intro x hx y hy hxy
        obtain rfl := List.mem_singleton.mp hy
        rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        · obtain ⟨s, g, a, -, -, d⟩ := al e he
          have := (asm.at_inj a (hxy ▸ hat)).2; omega
        · obtain ⟨s, g, a, -, -, d⟩ := ar e he
          have := (asm.at_inj a (hxy ▸ hat)).2; omega

/-- The nodes of peaks that tile the leaves have distinct positions. -/
theorem peaks_nodup (asm : assumed.Assumed AI) (el : Nat → Slice Std.U8) (n : Nat) :
    ∀ (ps : List element.Peak) (x : Nat), ValidFrom ps x n → assumed.Nodes AI ps → Placed AI ps →
    (∀ e ∈ peakEntriesN law el ps, ∃ s h, assumed.At AI s h e.1 ∧ x ≤ s) ∧
      ((peakEntriesN law el ps).map Prod.fst).Nodup := by
  intro ps
  induction ps with
  | nil => intro x _ _ _; simp [peakEntriesN]
  | cons pk ps ih =>
    intro x hv hn hp
    simp only [ValidFrom] at hv
    obtain ⟨h1, h2, -, h4⟩ := hv
    obtain ⟨a1, d1⟩ := entries_at law asm el _ pk.position _ h2 (hn pk (by simp)) (hp pk (by simp))
    obtain ⟨a2, d2⟩ := ih _ h4 (fun q hq => hn q (by simp [hq])) (fun q hq => hp q (by simp [hq]))
    simp only [peakEntriesN, List.map_append]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨s, g, a, b, -⟩ := a1 e he; exact ⟨s, g, a, by omega⟩
      · obtain ⟨s, g, a, b⟩ := a2 e he
        have := Nat.two_pow_pos pk.height.val
        exact ⟨s, g, a, by omega⟩
    · rw [List.nodup_append]
      refine ⟨d1, d2, ?_⟩
      intro u hu w hw huw
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hw
      obtain ⟨s, g, a, b, c, -⟩ := a1 e he
      obtain ⟨s', g', a', b'⟩ := a2 e' he'
      obtain ⟨rfl, rfl⟩ := asm.at_inj a (huw ▸ a')
      have := Nat.two_pow_pos g; omega

/-- What the peaks that `FamilyNodes::peaks` lists satisfy. -/
theorem family_some (ret : Returns AI HI) (el : Nat → Slice Std.U8) (v : Std.U64)
    (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } v = ok (some l)) :
    peaksF law v = some l ∧ l.length ≤ 64 ∧ ValidFrom l.val 0 v.val ∧
      ((peakEntriesN law el l.val).map Prod.fst).Nodup := by
  obtain ⟨mx, s, hm, hv, -, -, -⟩ := peaks_some_size ret _ v l hp
  obtain ⟨l', hl', h64, hvf, hpl⟩ := family_peaks (HI := HI) ret.family { hasher, family := () } v mx hm hv
  obtain rfl : l = l' := by rw [hp] at hl'; simpa using hl'
  have hpk : peaksF law v = some l := by
    obtain ⟨x, hx, hxp⟩ := spec_exists (_root_.commonware_storage.merkle.formal.peaks.spec law v)
    change FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } v = ok x at hx
    rw [hp] at hx
    rw [← hxp]; simpa using hx.symm
  exact ⟨hpk, h64, hvf,
    (peaks_nodup law ret.family el _ l.val 0 hvf (family_nodes ret _ v l hp) hpl).2⟩

end Distinct

end commonware_storage.merkle.formal.surface
