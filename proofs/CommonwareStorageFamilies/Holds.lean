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

theorem merkle.mmr.formal.claims.peaks_tile.holds :
    claim% merkle.mmr.formal.claims.peaks_tile := families.mmr_peaks_tile

theorem merkle.mmr.formal.claims.children_halve.holds :
    claim% merkle.mmr.formal.claims.children_halve := families.mmr_children_halve

theorem merkle.mmr.formal.claims.nodes_differ.holds :
    claim% merkle.mmr.formal.claims.nodes_differ := families.mmr_nodes_differ

theorem merkle.mmb.formal.claims.peaks_tile.holds :
    claim% merkle.mmb.formal.claims.peaks_tile := families.mmb_peaks_tile

theorem merkle.mmb.formal.claims.children_halve.holds :
    claim% merkle.mmb.formal.claims.children_halve := families.mmb_children_halve

theorem merkle.mmb.formal.claims.nodes_differ.holds :
    claim% merkle.mmb.formal.claims.nodes_differ := families.mmb_nodes_differ

end commonware_storage
