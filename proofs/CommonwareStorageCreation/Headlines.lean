import Commonware.Proofs.Interface.MetadataReal
import Commonware.Proofs.Interface.BufReal
import Commonware.Proofs.Interface.JournalReal
import Commonware.Proofs.Interface.PagedWitness
import Commonware.Runtime.ClosureCounterexamples
import Commonware.Runtime.ScenarioLaws
import Commonware.Runtime.WorldRunLaws
import CommonwareStorageCreation.Gen.Funs
import LawfulCheck.Check

/-!
# Observations from PR 6129

Creation.lean proves the entire specialized metadata_created law. Here Lean chooses
the observations and the extracted Rust terms check them. The last command audits
all original headlines. Closure.lean also binds the model's closure law to Rust.

* Buf.realSpec gives the length of a held buffer and of a valid slice while
  the original remains readable.
* Paged.realSpec gives the writer length and preserves a sealed snapshot across
  an append that completes no page. recover_runs supplies an actual success.
  open_script_healthy_real covers every in-domain healthy script. Both reboot
  theorems retain CrashThenReboot and compare bytes against one synced view.
* Metadata.realSpecFull gives lookup, including after put. versions_default_of_run
  distinguishes absent, zero and positive versions. no_resurrect_real checks
  frame size and CRC. realPinned covers all four sync operations. Both reopen
  theorems quantify over every visited world, crash disk and applicable cut.
  Lean decides snapshot equality and the PR's CutTornIn exception classically.
* Journal.realLive gives size and pruning boundary for a represented handle,
  including after successful sync or commit. This requires an initial Rep.
* Disk.complete_crashStates_subset needs StaysWithin. The open-before-write
  counterexample shows why. Prog.run_crashSafe needs a tame, crash-safe start
  and safe issues. dropped_write_lands_after_sync witnesses a possible schedule.

These are consequences of the pinned PR's contracts. The broader native scripts
in storage/src/interfaces/lawful still need proofs relating their traces to runs.
-/

open Commonware Commonware.Runtime Commonware.Proofs.Interface
open commonware_storage.metadata.lawful.laws

namespace Observations

private def word (n : UInt64) : Aeneas.Std.U64 :=
  Aeneas.Std.UScalar.ofNatCore n.toNat n.toNat_lt

private def byte (n : UInt8) : Aeneas.Std.U8 :=
  Aeneas.Std.UScalar.ofNatCore n.toNat n.toNat_lt

private def crc (n : UInt32) : Aeneas.Std.U32 :=
  Aeneas.Std.UScalar.ofNatCore n.toNat n.toNat_lt

private theorem length_ok {n : UInt64} {count : Nat} (h : n.toNat = count) :
    terms.length (word n) (word (UInt64.ofNat count)) = .ok true := by
  subst count
  simp [terms.length]

/-- Length is observable even when the buffer is held with other aliases. -/
theorem buffer_length {hs w b bytes}
    (held : Buf.Real.realSpec.Own (.buf b bytes :: hs) w) :
    ∃ n, Buf.Real.realOps.len b = pure n ∧
      terms.length (word n.val) (word (UInt64.ofNat bytes.size)) = .ok true := by
  obtain ⟨n, read, size⟩ := Buf.Real.realSpec.len_spec _ _ _ _ held
  exact ⟨n, read, length_ok size⟩

theorem slice_length {hs w b bytes c after} {i j : Usize}
    (held : Buf.Real.realSpec.Own (.buf b bytes :: hs) w)
    (ordered : i.val.toNat ≤ j.val.toNat) (bound : j.val.toNat ≤ bytes.size)
    (run : (Buf.Real.realOps.slice b ⟨i, j⟩).result w = .ok c after) :
    (Buf.Held.buf b bytes).Shows after ∧
      ∃ n, Buf.Real.realOps.len c = pure n ∧
        terms.length (word n.val)
          (word (UInt64.ofNat (bytes.extract i.val.toNat j.val.toNat).size)) = .ok true := by
  have both := wp_ok_of_result (Buf.Real.realSpec.slice_spec hs w b bytes i j held ordered bound) run
  exact ⟨Buf.Real.realSpec.own_shows _ _ _ both (by simp), buffer_length both⟩

theorem writer_length {a s w} (held : Paged.Real.realSpec.Rep a s w) :
    ∃ n, Paged.Real.realOps.size s = pure n ∧
      terms.length (word n) (word (UInt64.ofNat a.bytes.size)) = .ok true := by
  obtain ⟨n, read, size⟩ := Paged.Real.realSpec.size_spec _ _ _ held
  exact ⟨n, read, length_ok size⟩

theorem journal_positions {A : Type} [commonware_codec.codec.FixedSize A]
    [commonware_codec.codec.Write A] [commonware_codec.codec.EncodeSize A]
    {a s w} (held : (Journal.Real.realLive (A := A)).Rep a s w) :
    ∃ n p, Journal.Real.realOps.size s = pure n ∧
      Journal.Real.realOps.pruningBoundary s = pure p ∧
      terms.journal (word n) (word p) (word (UInt64.ofNat a.size))
        (word (UInt64.ofNat a.start)) = .ok true := by
  obtain ⟨n, size, hn⟩ := Journal.Real.realLive.size_spec _ _ _ held
  obtain ⟨p, boundary, hp⟩ := Journal.Real.realLive.pruning_spec _ _ _ held
  refine ⟨n, p, size, boundary, ?_⟩
  rw [← hn, ← hp]
  simp [terms.journal]

theorem journal_after_barrier {A : Type} [commonware_codec.codec.FixedSize A]
    [commonware_codec.codec.Write A] [commonware_codec.codec.EncodeSize A]
    {a s w next after} (held : (Journal.Real.realLive (A := A)).Rep a s w)
    (run : (0 < a.room ∧ (call (Journal.Real.realOps.sync s)).result w = .ok (.Ok next) after) ∨
      (call (Journal.Real.realOps.commit s)).result w = .ok (.Ok next) after) :
    ∃ n p, Journal.Real.realOps.size next = pure n ∧
      Journal.Real.realOps.pruningBoundary next = pure p ∧
      terms.journal (word n) (word p) (word (UInt64.ofNat a.size))
        (word (UInt64.ofNat a.start)) = .ok true := by
  rcases run with ⟨room, ok⟩ | ok
  · have rep : Journal.Real.realLive.Rep a.persisted next after :=
      wp_ok_of_result (Journal.Real.realLive.sync_spec a s w held room).1 ok
    exact journal_positions (a := a.persisted) rep
  · have rep : Journal.Real.realLive.Rep a.committed next after :=
      wp_ok_of_result (Journal.Real.realLive.commit_spec a s w held).1 ok
    exact journal_positions (a := a.committed) rep

open Commonware.Glue Commonware.Proofs.Metadata.Real
open Commonware.Proofs.Interface.Metadata Commonware.Proofs.Interface.Metadata.Real
open commonware_storage.metadata (Config)

private abbrev storeOps := realPubOps Storage UInt64 V64 Unit

private def value (v : Option V64) := v.map fun x => word x._0

theorem lookup {a s w} (held : realSpecFull.Rep a s w) (key : UInt64) :
    ∃ result, storeOps.get s key = pure result ∧
      terms.entry (value (a.map key)) (value result) = .ok true := by
  refine ⟨_, realSpecFull.get_spec _ _ _ key held, ?_⟩
  cases value (a.map key) <;> simp [terms.entry]

theorem lookup_after_put {a s w} (held : realSpecFull.Rep a s w) (k : UInt64) (v : V64) :
    ∃ next, storeOps.put s k v = pure (a.map k, next) ∧
      ∀ key, ∃ result, storeOps.get next key = pure result ∧
        terms.entry (value ((a.step (.put k v)).map key)) (value result) = .ok true := by
  obtain ⟨next, run, rep⟩ := realSpecFull.put_spec a s w k v held
  exact ⟨next, run, lookup rep⟩

theorem versions :
    ∃ sp : Spec storeOps, sp.Fits = Fits240 ∧ ∀ ctx cfg d, Written sp.toSafety ctx cfg d →
      ∀ n ∈ blobNames, ∀ f ∈ d.files, f.name = some ⟨cfg.partition, n⟩ →
        terms.default_version (f.version.map fun v => word (UInt64.ofNat (min v 1))) = .ok true := by
  obtain ⟨sp, fits, written⟩ := versions_default_of_run
  refine ⟨sp, fits, ?_⟩
  intro ctx cfg d h n hn f hf hname
  rcases written ctx cfg d h n hn f hf hname with absent | zero
  · rw [absent]; rfl
  · rw [zero]; rfl

/-- Lengths above the minimum frame size are equivalent for this check. -/
private def frameLength (n : Nat) : Aeneas.Std.U64 :=
  Aeneas.Std.UScalar.ofNatCore (min n 12) (by change min n 12 < 2^64; omega)

private def intact (b : Bytes) :=
  terms.intact_copy (frameLength b.size)
    (crc (UInt32.ofNat (Commonware.Std.beValue (b.extract (b.size - 4) b.size))))
    (crc (Commonware.Std.crc32 (b.extract 0 (b.size - 4))))

theorem copies :
    ∃ sp : Created storeOps, sp.Fits = Fits240 ∧
      ∀ {a s w}, sp.Rep a s w → ∀ d, crashStates w d → ∀ n ∈ blobNames,
        intact (blobBytes d a.cfg.partition n) = .ok true := by
  obtain ⟨sp, fits, safe⟩ := no_resurrect_real
  refine ⟨sp, fits, ?_⟩
  intro a s w rep d crash n hn
  rcases safe rep d crash n hn with empty | ⟨size, check⟩
  · rw [empty]; rfl
  · unfold intact
    rw [check]
    have hlen : frameLength (blobBytes d a.cfg.partition n).size = frameLength 12 := by
      simp [frameLength, Nat.min_eq_right size]
    rw [hlen]
    simp [terms.intact_copy, show frameLength 12 = 12#u64 from rfl]

open scoped Classical

/-- Compare entire snapshots, so different keys cannot choose different commits. -/
private def pinnedAt (sp : Pinned storeOps) (cfg : Config Unit)
    (views : List (View UInt64 V64 Unit)) (v : World) : Prop :=
  ∀ d, crashStates v d → ∀ cut, sp.Cut cfg d cut →
    terms.pinned (decide (sp.Opens cfg cut))
      (decide (∃ b ∈ views, sp.load cfg cut = b.synced))
      (decide (∃ b ∈ views, sp.load cfg cut = b.map))
      (decide (CutTornIn cfg.partition v d cut)) = .ok true

private theorem check_pin (sp : Pinned storeOps) cfg views v
    (pin : PinV sp.Opens sp.load sp.Cut cfg views v) : pinnedAt sp cfg views v := by
  intro d crash cut atCut
  rcases pin d crash cut atCut with ⟨b, mem, h⟩ | torn
  · rcases h with ⟨opens, synced⟩ | ⟨opens, staged⟩
    · have found : ∃ b ∈ views, sp.load cfg cut = b.synced := ⟨b, mem, synced⟩
      simp [terms.pinned, opens, found]
    · have found : ∃ b ∈ views, sp.load cfg cut = b.map := ⟨b, mem, staged⟩
      simp [terms.pinned, opens, found]
  · simp [terms.pinned, torn]

theorem sync_cuts {a s w} (rep : realPinned.Rep a s w)
    (fits : realPinned.Fits a.map) (room : 0 < a.room) :
    (call (storeOps.sync s)).Always (pinnedAt realPinned a.cfg [a]) w :=
  (realPinned.sync_pin a s w rep fits room).mono (check_pin realPinned a.cfg [a])

theorem start_sync_cuts {a s w} (rep : realPinned.Rep a s w)
    (fits : realPinned.Fits a.map) (room : 0 < a.room) :
    (call (storeOps.start_sync s)).Always (pinnedAt realPinned a.cfg [a]) w :=
  (realPinned.start_sync_pin a s w rep fits room).mono (check_pin realPinned a.cfg [a])

theorem put_sync_cuts {a s w k v} (rep : realPinned.Rep a s w)
    (fits : realPinned.Fits (Proofs.Metadata.setKey a.map k (some v))) (room : 0 < a.room) :
    (call (storeOps.put_sync s k v)).Always (pinnedAt realPinned a.cfg [a.step (.put k v)]) w :=
  (realPinned.put_sync_pin a s w k v rep fits room).mono (check_pin realPinned _ _)

theorem upsert_sync_cuts {a s w k} (g : V64 → V64) (drop : M Unit) (rep : realPinned.Rep a s w)
    (fits : realPinned.Fits (Proofs.Metadata.setKey a.map k (some (g ((a.map k).getD realPinned.dflt)))))
    (room : 0 < a.room) :
    (call (storeOps.upsert_sync s k ⟨fun x => pure ((), g x), drop⟩)).Always
      (pinnedAt realPinned a.cfg [a.step (.put k (g ((a.map k).getD realPinned.dflt)))]) w :=
  (realPinned.upsert_sync_pin a s w k g drop rep fits room).mono (check_pin realPinned _ _)

theorem script_cuts (ctx : Storage) :
    ∃ sp : Pinned storeOps, sp.Fits = Fits240 ∧
      ∀ {a s w}, sp.Rep a s w → ∀ p, ScriptOk sp.Fits a p →
        wpv (fun v => sp.CrashThenOpen ctx a.cfg (a.trace p) sp.TornOf sp.TornCutOf v ∧
              pinnedAt sp a.cfg (a.trace p) v)
          (storeOps.runScript p s) (sp.scriptPost a p) w := by
  obtain ⟨sp, fits, script⟩ := script_then_open_real ctx
  refine ⟨sp, fits, ?_⟩
  intro a s w rep p valid
  obtain ⟨post, visits⟩ := script rep p valid
  exact ⟨post, visits.mono fun v h => ⟨h.1, check_pin sp _ _ v h.2⟩⟩

theorem prefix_cuts (ctx : Storage) :
    ∃ sp : Pinned storeOps, sp.Fits = Fits240 ∧
      ∀ {a s w}, sp.Rep a s w → ∀ q c, ScriptOk sp.Fits a (q ++ [c]) →
        ∀ {next after}, (storeOps.runScript q s).result w = .ok (.Ok next) after →
          sp.Rep (a.final q) next after ∧
          SafeAt (Settled sp.Cut a.cfg (Reopens sp.Opens sp.load a.cfg (a.final q).synced)) after ∧
          (storeOps.runScript [c] next).Always (fun v =>
            sp.CrashThenOpen ctx a.cfg ((a.final q).trace [c]) sp.TornOf sp.TornCutOf v ∧
            pinnedAt sp a.cfg ((a.final q).trace [c]) v) after := by
  obtain ⟨sp, fits, script⟩ := prefix_then_open_real ctx
  refine ⟨sp, fits, ?_⟩
  intro a s w rep q c valid next after ok
  obtain ⟨held, settled, visits⟩ := script rep q c valid ok
  exact ⟨held, settled, visits.mono fun v h => ⟨h.1, check_pin sp _ _ v h.2⟩⟩

end Observations

namespace Observations

open Commonware.Glue
open Commonware.Proofs.Metadata.Real (bytesAt)
open commonware_runtime.utils.buffer.paged commonware_runtime.utils.buffer.paged.writer
open Commonware.Proofs.Interface.Paged Commonware.Proofs.Interface.Paged.Real

theorem snapshot_after_append {a s v x w data result after}
    (both : realSpec.Both a s v x w) (fits : a.bytes.size % a.ps + Array.size data < a.ps)
    (run : (call (realOps.append s data)).result w = .ok result after) :
    realSpec.SRep v x after ∧ ∃ n, realOps.sealedSize x = pure n ∧
      terms.length (word n) (word (UInt64.ofNat v.bytes.size)) = .ok true := by
  obtain ⟨next, _, _, _, held⟩ :=
    wp_ok_of_result (realSpec.appendSealed_spec a s v x w data both fits).1 run
  have sealed := (realSpec.both_rep _ _ _ _ _ held).2
  obtain ⟨n, read, size⟩ := realSpec.sealedSize_spec _ _ _ sealed
  exact ⟨sealed, n, read, length_ok size⟩

private def succeeded {α : Type} (out : Outcome (RRes α)) :=
  match out with
  | .ok (.Ok _) _ => terms.healthy true false
  | .ok (.Err _) _ => terms.healthy true true
  | _ => terms.healthy false false

private theorem successful {α : Type} {m : M (RRes α)} {w : World} {P : α → World → Prop}
    (h : wp m (okWith P) w) : succeeded (m.result w) = .ok true := by
  unfold wp at h
  cases hr : m.result w with
  | ok r w' =>
    rw [hr] at h
    obtain ⟨x, rfl, _⟩ := h
    rfl
  | _ => rw [hr] at h; exact h.elim

/-- Retain the successful recovery witness, including the run and handle. -/
theorem recovery :
    ∃ sp : Spec realOps, Witnessed sp ∧
      ∃ w cr o, Fresh exName #[] ⟨0⟩ 0 w ∧ sp.CacheOk cr w ∧
        succeeded ((Spec.recoverRun realOps ⟨0⟩ 0 0 cr exBuf o).result w) = .ok true := by
  obtain ⟨sp, witness⟩ := recover_runs
  refine ⟨sp, witness, ?_⟩
  obtain ⟨w, cr, o, fresh, cache, _, _, _, _, ⟨s, after, run, _⟩, _⟩ := witness
  exact ⟨w, cr, o, fresh, cache, by rw [run]; rfl⟩

theorem healthy_script :
    ∃ sp : Spec realOps, Witnessed sp ∧
    ∀ {nm : BlobName} {c : Bytes} {b : Blob} {size : U64} {w : World} {cap : Usize}
      {cr : cache.CacheRef} {p : core.num.nonzero.NonZero U16}
      (buf : core.num.nonzero.NonZero Usize) (o : commonware_runtime.ReadOptions),
      Fresh nm c b size w → sp.CacheOk cr w → realOps.pageSize cr = pure p →
      cap.val.toNat + p.val.toNat ≤ 2 ^ 64 →
      c.size + (p.val.toNat + 12) + dataOffset ≤ fileMax → ∀ q : List Call,
      ScriptOk (sp.recovered nm p.val.toNat c) q →
      let m := Spec.openThenScript realOps b size cap cr buf o q
      m.Healthy w → succeeded (m.result w) = .ok true ∧
        wp m (okWith fun s v => sp.Unfailed ((sp.recovered nm p.val.toNat c).final q) s v) w := by
  obtain ⟨sp, witness, runs⟩ := open_script_healthy_real
  refine ⟨sp, witness, ?_⟩
  intro nm c b size w cap cr p buf o fresh cache page capacity room q valid m healthy
  have h := runs buf o fresh cache page capacity room q valid healthy
  exact ⟨successful h, h⟩

private theorem prefix_bytes {xs ys : List UInt8} (h : xs <+: ys) (i : Nat) :
    terms.prefix_byte (xs[i]?.map byte) (ys[i]?.map byte) = .ok true := by
  obtain ⟨tail, rfl⟩ := h
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    simp [terms.prefix_byte]
  · rw [List.getElem?_eq_none (by omega)]
    rfl

/-- Choose one view for the entire recovered prefix, before quantifying over offsets. -/
private def rebootAt (sp : Spec realOps) (nm : BlobName) (ps : Nat) (views : List View)
    (v : World) : Prop :=
  CrashThenReboot sp nm ps views v ∧
    ∀ d, crashStates v d → ∃ b ∈ views, ∀ i : Nat,
      terms.prefix_byte (b.synced.toList[i]?.map byte)
        ((sp.load ps (bytesAt d nm)).toList[i]?.map byte) = .ok true

private theorem reboot_check {sp : Spec realOps} {nm ps views v}
    (h : CrashThenReboot sp nm ps views v) : rebootAt sp nm ps views v := by
  refine ⟨h, ?_⟩
  intro d crash
  obtain ⟨b, mem, pre⟩ := (h d crash).1
  exact ⟨b, mem, prefix_bytes pre⟩

theorem script_reboot :
    ∃ sp : Spec realOps, Witnessed sp ∧
    ∀ {nm : BlobName} {c : Bytes} {b : Blob} {size : U64} {w : World} {cap : Usize}
      {cr : cache.CacheRef} {p : core.num.nonzero.NonZero U16}
      (buf : core.num.nonzero.NonZero Usize) (o : commonware_runtime.ReadOptions),
      Fresh nm c b size w → sp.CacheOk cr w → realOps.pageSize cr = pure p →
      cap.val.toNat + p.val.toNat ≤ 2 ^ 64 →
      c.size + 2 * (p.val.toNat + 12) + dataOffset ≤ fileMax → ∀ q : List Call,
      ScriptOk (sp.recovered nm p.val.toNat c) q →
      wpv (rebootAt sp nm p.val.toNat ((sp.recovered nm p.val.toNat c).trace q))
        (Spec.openThenScript realOps b size cap cr buf o q)
        (sp.scriptPost (sp.recovered nm p.val.toNat c) q) w := by
  obtain ⟨sp, witness, runs⟩ := script_then_reboot_real
  refine ⟨sp, witness, ?_⟩
  intro nm c b size w cap cr p buf o fresh cache page capacity room q valid
  obtain ⟨post, visits⟩ := runs buf o fresh cache page capacity room q valid
  exact ⟨post, visits.mono fun _ => reboot_check⟩

theorem prefix_reboot :
    ∃ sp : Spec realOps, Witnessed sp ∧
    ∀ {nm : BlobName} {c : Bytes} {b : Blob} {size : U64} {w : World} {cap : Usize}
      {cr : cache.CacheRef} {p : core.num.nonzero.NonZero U16}
      (buf : core.num.nonzero.NonZero Usize) (o : commonware_runtime.ReadOptions),
      Fresh nm c b size w → sp.CacheOk cr w → realOps.pageSize cr = pure p →
      cap.val.toNat + p.val.toNat ≤ 2 ^ 64 →
      c.size + 2 * (p.val.toNat + 12) + dataOffset ≤ fileMax → ∀ q1 q2 : List Call,
      ScriptOk (sp.recovered nm p.val.toNat c) (q1 ++ q2) →
      ∀ {s1 : writer.Writer Blob writer.Append} {w1 : World},
      (Spec.openThenScript realOps b size cap cr buf o q1).result w = .ok (.Ok s1) w1 →
      sp.Rep ((sp.recovered nm p.val.toNat c).finalS q1) s1 w1 ∧
      wpv (rebootAt sp nm p.val.toNat [(sp.recovered nm p.val.toNat c).finalS q1])
        (Spec.runScript realOps q2 s1)
        (sp.scriptPost ((sp.recovered nm p.val.toNat c).finalS q1) q2) w1 := by
  obtain ⟨sp, witness, runs⟩ := prefix_then_reboot_real
  refine ⟨sp, witness, ?_⟩
  intro nm c b size w cap cr p buf o fresh cache page capacity room q1 q2 valid s1 w1 ok
  obtain ⟨held, post, visits⟩ := runs buf o fresh cache page capacity room q1 q2 valid ok
  exact ⟨held, post, visits.mono fun _ => reboot_check⟩

end Observations

-- Audit the original statements as well as their Rust-facing consequences.
open Lean in
run_cmd do
  let headlines := #[
    ``Buf.Real.realSpec, ``Paged.Real.realSpec, ``Paged.Real.open_script_healthy_real,
    ``Paged.Real.script_then_reboot_real, ``Paged.Real.prefix_then_reboot_real,
    ``Paged.Real.recover_runs, ``Journal.Real.realLive, ``Metadata.Real.realCreated,
    ``Metadata.Real.realSpecFull, ``Metadata.Real.versions_default_of_run,
    ``Metadata.Real.realPinned, ``Metadata.Real.script_then_open_real,
    ``Metadata.Real.prefix_then_open_real, ``Metadata.Real.no_resurrect_real,
    ``Disk.complete_crashStates_subset, ``Disk.closure_fails_open_before_write,
    ``Commonware.Prog.run_crashSafe, ``Runtime.dropped_write_lands_after_sync]
  let linked := #[
    ``Observations.buffer_length, ``Observations.slice_length, ``Observations.writer_length,
    ``Observations.snapshot_after_append, ``Observations.journal_after_barrier,
    ``Observations.journal_positions, ``Observations.lookup, ``Observations.lookup_after_put,
    ``Observations.versions, ``Observations.copies, ``Observations.sync_cuts,
    ``Observations.start_sync_cuts, ``Observations.put_sync_cuts, ``Observations.upsert_sync_cuts,
    ``Observations.script_cuts, ``Observations.prefix_cuts, ``Observations.recovery,
    ``Observations.healthy_script, ``Observations.script_reboot, ``Observations.prefix_reboot]
  for decl in headlines ++ linked do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
  logInfo m!"Checked {headlines.size} PR headlines and {linked.size} observation proofs"
