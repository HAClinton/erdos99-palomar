module

public import E99Hoop.Price.Window
public import E99Hoop.Price.RimWindow
public import E99Hoop.Price.Pair
public import E99Hoop.Price.RimLimit
public import E99Hoop.Cut.Main
public import E99Hoop.Limit.Main
public import E99Hoop.Interfaces.Triangles

@[expose] public section

/-!
# The prices of Section 3.3, put together (Lean push HPRICE)

Rows proposed (the registry holds the reviewed verdict): none of its own; the finite forms (3.8) and of Proposition 3.11 of the text, Proposition 3.10 at the hoops and
Corollary 3.12. The cut is push HCUT's `cutLemma` (Lemma 3.9), Section 2 is push HLIM's; the Delaunay library is push HDEL's, the polygon HPOLY's.

* `windowPrice`, `rimWindowPrice`: the two finite prices from the wave functions (`ExistsWave b`) alone.
* `pairPrice`: `PairPrice b` from `ExistsWave b`, `b > 0`, D3′ (`OneLatticeChain`) and D5 (`LatticeUnique`).
* `rimFloor`: `RimFloor b` from the same and D2 for large disks (`Lat.OneLatticeDiskLarge`, for the traces).
* `erdos_99_of_waves`: the skeleton with `PairPrice` and `RimFloor` replaced by `ExistsWave 0.2044` and D3′.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

/-- **(3.8), Proposition 3.10 on finite windows.** -/
theorem windowPrice {b : ℝ} (hw : ExistsWave b) : WindowPrice b := windowPrice_of cutLemma hw

/-- **Proposition 3.11 on finite windows.** -/
theorem rimWindowPrice {b : ℝ} (hw : ExistsWave b) : RimWindowPrice b := rimWindowPrice_of cutLemma hw

/-- **Proposition 3.10 at the hoops.** -/
theorem pairPrice {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) (D3 : OneLatticeChain) (D5 : LatticeUnique) : PairPrice b :=
  pairPrice_of (Price.collar_of D3 D5) hb (windowPrice hw)

/-- **Corollary 3.12, the rim.** -/
theorem rimFloor {b : ℝ} (hw : ExistsWave b) (D2 : Lat.OneLatticeDiskLarge) (D3 : OneLatticeChain) (D5 : LatticeUnique) : RimFloor b :=
  rimFloor_of (Price.collar_of D3 D5) (rimWindowPrice hw) (traceCover_of (classesIso D2 D5))

/-- **`erdos_99`** from the interfaces, with Section 2 and the prices of Section 3.3 proved from D2, D3′, D5 and the wave functions. -/
theorem erdos_99_of_waves (h1 : OneLargeCell) (h2 : CommonCorner) (h3 : HoopOfCommonCorner)
    (D2 : Lat.OneLatticeDiskLarge) (D3 : OneLatticeChain) (D5 : LatticeUnique) (hw : ExistsWave 0.2044)
    (hE : Exchange) (hP : RimPrice 0.2044) (hG : RimPrice30)
    (hW : WallBasics) (hC : WallCert) (hS : CStarFloor 0.2044) (hN : WallNear30Half) : Erdos99.Statement :=
  erdos_99_of_lattices h1 h2 h3 D2 D5 (pairPrice (by norm_num) hw D3 D5) (rimFloor hw D2 D3 D5) hE hP hG hW hC hS hN

/-- An instance without any hypothesis: the wave function 0. -/
theorem prices_zero : WindowPrice 0 ∧ RimWindowPrice 0 := ⟨windowPrice existsWave_zero, rimWindowPrice existsWave_zero⟩

end E99Hoop
