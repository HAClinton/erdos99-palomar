module

public import E99Hoop.Price.Main
public import E99Hoop.Lattice.Main

@[expose] public section

/-!
# The prices of Section 3.3 with the one-lattice theorems plugged in (Lean push HPRICE)

* `pairPrice_of_wave`, `rimFloor_of_wave`: `PairPrice b` and `RimFloor b` from the wave functions `ExistsWave b` alone.
* `erdos_99_of_wave`: the skeleton with Section 2 and Section 3.3 proved; left are `ExistsWave 0.2044` and the interfaces of Sections 1 and 4 to 9.

The one-lattice theorems D2 (large disks), D3′ and D5 are push HD2's (`oneLatticeDisk_large`, `oneLatticeChain`, `latticeUnique`).

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry

namespace E99Hoop

/-- **Proposition 3.10 at the hoops** from the wave functions alone. -/
theorem pairPrice_of_wave {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : PairPrice b := pairPrice hb hw oneLatticeChain latticeUnique

/-- **Corollary 3.12, the rim**, from the wave functions alone. -/
theorem rimFloor_of_wave {b : ℝ} (hw : ExistsWave b) : RimFloor b := rimFloor hw oneLatticeDisk_large oneLatticeChain latticeUnique

/-- **`erdos_99`** from the wave functions and the interfaces of the other sections. -/
theorem erdos_99_of_wave (h1 : OneLargeCell) (h2 : CommonCorner) (h3 : HoopOfCommonCorner) (hw : ExistsWave 0.2044)
    (hE : Exchange) (hP : RimPrice 0.2044) (hG : RimPrice30)
    (hW : WallBasics) (hC : WallCert) (hS : CStarFloor 0.2044) (hN : WallNear30Half) : Erdos99.Statement :=
  erdos_99_of_waves h1 h2 h3 oneLatticeDisk_large oneLatticeChain latticeUnique hw hE hP hG hW hC hS hN

end E99Hoop
