module

public import E99Hoop.Limit.Exists
public import E99Hoop.Limit.Classes
public import E99Hoop.Skeleton

@[expose] public section

/-!
# Section 2 in the skeleton (Lean push HLIM)

What Section 2 gives from the one-lattice theorems D2 (`Lat.OneLatticeDiskLarge`) and D5 (`LatticeUnique`): the limit object, its trace parts, one class if the
open disk has no mass, and the flux inequality up to `PairPrice b`. `erdos_99_of_lattices` is `erdos_99_of_interfaces` with `LimitExists` and
`ClassesIso` replaced by D2 and D5.
-/

open scoped EuclideanGeometry

namespace E99Hoop

/-- **Section 2** from Theorems D2 and D5. -/
theorem section2 (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) : LimitExists ∧ ClassesIso ∧ TraceParts ∧ OneClassOfNoMass :=
  ⟨limitExists D2 D5, classesIso D2 D5, traceParts_of_cover (traceCover_of (classesIso D2 D5)), oneClassOfNoMass_of (classesIso D2 D5)⟩

/-- **`erdos_99`** from the interfaces, with Section 2 proved from Theorems D2 and D5. -/
theorem erdos_99_of_lattices (h1 : OneLargeCell) (h2 : CommonCorner) (h3 : HoopOfCommonCorner)
    (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) (hJ : PairPrice 0.2044) (hF : RimFloor 0.2044)
    (hE : Exchange) (hP : RimPrice 0.2044) (hG : RimPrice30)
    (hW : WallBasics) (hC : WallCert) (hS : CStarFloor 0.2044) (hN : WallNear30Half) : Erdos99.Statement :=
  erdos_99_of_interfaces h1 h2 h3 (limitExists D2 D5) (classesIso D2 D5) hJ hF hE hP hG hW hC hS hN

end E99Hoop
