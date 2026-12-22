import CommonwareCryptographyBlake3.ChunkParent
import CommonwareCryptographyBlake3.ChunkInc

/-! # Leaves and inner nodes

Every function of production that hashes one chunk or merges two subtrees returns the leaf or the
node of the model, and the incremental state of a chunk does too.
Checked; nothing here is trusted. -/

namespace Blake3
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3
open ChunkFold ChunkRegs ChunkSingle

theorem chunkSpec (hc : CompressTotal) (hb : BytesSpec) (hr : CompressRows) : ChunkSpec where
  total := fun key s ctr flags root h => by
    rw [chunk_eq hc hb, chunkV_eq hc hb _ _ h]
  single := fun key s ctr flags b h => by
    rw [single_eq hb hr, chunkV_eq hc hb _ _ h]
  short := fun s h => by
    rw [short_eq hb hr s h, chunkV_eq hc hb _ _ h, IV_eq]
  dispatch := fun key s ctr flags b h => by
    rw [dispatch_eq hb hr key s ctr flags b h, chunkV_eq hc hb _ _ h]

theorem parentSpec (hc : CompressTotal) (hb : BytesSpec) (hs : CompressScalar) (hr : CompressRows)
    (hx : CompressXof) : ParentSpec where
  total := fun key l r flags root => by
    rw [ChunkFold.parent_eq hc hb, parentV_eq hc hb]
  cv := fun key l r flags => by
    rw [ChunkParent.cv_eq hb hr, parentV_eq hc hb, or_zero]
  output := fun key l r flags => by
    rw [show parentV key l r flags = _ from funext fun root => parentV_eq hc hb key l r flags root]
    exact ChunkParent.output_eq hb hs hx key l r flags
  one := fun key key0 key1 iv0 b l r flags root fl hk hiv hbv hfl => by
    rw [ChunkParent.one_eq hb hr key key0 key1 iv0 b fl hk (array_ext (hiv.trans ChunkRows.IV_lo.symm)),
      parentV_eq hc hb, hbv, hfl]

theorem chunkStateSpec (hc : CompressTotal) (hb : BytesSpec) (hs : CompressScalar)
    (hx : CompressXof) : ∃ CS, ChunkStateSpec CS :=
  ⟨ChunkInc.CS, ChunkInc.spec hc hb hs hx⟩

end Blake3
