import CommonwareStorageFamilies.Mmr
import CommonwareStorageFamilies.Mmb

/-! # The theorems that `#check_laws` requires

Checked; nothing here is trusted. -/

namespace commonware_storage

theorem merkle.mmr.lawful.laws.peaks_split.holds : law% merkle.mmr.lawful.laws.peaks_split :=
  families.mmr_peaks_split

theorem merkle.mmr.lawful.laws.children_split.holds :
    law% merkle.mmr.lawful.laws.children_split := families.mmr_children_split

theorem merkle.mmb.lawful.laws.peaks_split.holds : law% merkle.mmb.lawful.laws.peaks_split :=
  families.mmb_peaks_split

theorem merkle.mmb.lawful.laws.children_split.holds :
    law% merkle.mmb.lawful.laws.children_split := families.mmb_children_split

theorem merkle.mmr.lawful.laws.peaks_tile.holds :
    law% merkle.mmr.lawful.laws.peaks_tile := families.mmr_peaks_tile

theorem merkle.mmr.lawful.laws.children_halve.holds :
    law% merkle.mmr.lawful.laws.children_halve := families.mmr_children_halve

theorem merkle.mmr.lawful.laws.nodes_differ.holds :
    law% merkle.mmr.lawful.laws.nodes_differ := families.mmr_nodes_differ

theorem merkle.mmb.lawful.laws.peaks_tile.holds :
    law% merkle.mmb.lawful.laws.peaks_tile := families.mmb_peaks_tile

theorem merkle.mmb.lawful.laws.children_halve.holds :
    law% merkle.mmb.lawful.laws.children_halve := families.mmb_children_halve

theorem merkle.mmb.lawful.laws.nodes_differ.holds :
    law% merkle.mmb.lawful.laws.nodes_differ := families.mmb_nodes_differ

end commonware_storage
