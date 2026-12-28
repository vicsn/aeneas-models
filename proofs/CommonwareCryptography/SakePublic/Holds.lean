import LawfulCheck.Check
import CommonwareCryptography.SakePublic.Public

/-! # The theorems that `#check_laws` requires

`<law>.holds` for each law about production's public steps, from the theorems `<law>_true`
of `Public.lean`. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file
is not a module. -/

namespace commonware_cryptography.handshake.sake.lawful.laws

theorem listen_draws_after_verifying.holds : law% listen_draws_after_verifying :=
  sake_public.listen_draws_after_verifying_true

theorem listen_accepts_only.holds : law% listen_accepts_only :=
  sake_public.listen_accepts_only_true

theorem dial_accepts_only.holds : law% dial_accepts_only :=
  sake_public.dial_accepts_only_true

theorem dial_start_matches_rules.holds : law% dial_start_matches_rules :=
  sake_public.dial_start_matches_rules_true

theorem listen_start_matches_rules.holds : law% listen_start_matches_rules :=
  sake_public.listen_start_matches_rules_true

theorem dial_end_matches_rules.holds : law% dial_end_matches_rules :=
  sake_public.dial_end_matches_rules_true

theorem listen_end_matches_rules.holds : law% listen_end_matches_rules :=
  sake_public.listen_end_matches_rules_true

end commonware_cryptography.handshake.sake.lawful.laws
