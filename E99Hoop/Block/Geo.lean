module

public import E99Hoop.Block.GeoFlat

@[expose] public section

/-!
# The geometry of the rim over a run at the scale `√D` (Lean push HBLK, helper A)

One import for the four statements of `GeoDefs.lean`, proved without hypotheses:
* `hullLocal : HullLocal` (`GeoHull.lean`), `column : Column` (`GeoColumn.lean`), `sideDir : SideDir` (`GeoSide.lean`), `flatRim : FlatRim` (`GeoFlat.lean`).
-/

namespace E99Hoop.Block

/-- The four facts on the rim over a run. -/
theorem geometry : HullLocal ∧ Column ∧ SideDir ∧ FlatRim := ⟨hullLocal, column, sideDir, flatRim⟩

end E99Hoop.Block
