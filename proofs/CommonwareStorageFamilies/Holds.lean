import CommonwareStorageFamilies.Mmr
import CommonwareStorageFamilies.Mmb

/-! # The theorems that `#check_claims` requires

Checked; nothing here is trusted. -/

namespace commonware_storage

theorem merkle.mmr.formal.claims.peaks_split.holds : claim% merkle.mmr.formal.claims.peaks_split :=
  families.mmr_peaks_split

theorem merkle.mmr.formal.claims.children_split.holds :
    claim% merkle.mmr.formal.claims.children_split := families.mmr_children_split

theorem merkle.mmb.formal.claims.peaks_split.holds : claim% merkle.mmb.formal.claims.peaks_split :=
  families.mmb_peaks_split

theorem merkle.mmb.formal.claims.children_split.holds :
    claim% merkle.mmb.formal.claims.children_split := families.mmb_children_split

end commonware_storage
