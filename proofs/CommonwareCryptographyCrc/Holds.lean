import LawfulCheck.Check
import CommonwareCryptographyCrc.Crc32c

/-! # The theorems that `#check_laws` requires

`crc32c_word_consistent.holds` from `crc32c_equiv.crc32c_word_consistent_true`. Checked;
nothing here is trusted. -/

namespace commonware_cryptography_crc.crc32c.lawful.laws

theorem crc32c_word_consistent.holds : law% crc32c_word_consistent :=
  crc32c_equiv.crc32c_word_consistent_true

end commonware_cryptography_crc.crc32c.lawful.laws
