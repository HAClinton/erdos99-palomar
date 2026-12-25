module

public import E99Hoop.Lattice.Scales
public import E99Hoop.Lattice.Chain

@[expose] public section

/-!
# One lattice on a clean disk: the theorems (Lean push HD2)

- `oneLatticeDisk_explicit`: **Theorem D2** with explicit dependence: `ϑ = cσ²ε¹¹`, `H ≥ C/(σε⁶)`, absolute constants (the row has the powers `σ²ε³` and `σε³`).
- `oneLatticeDisk_large`: **Theorem D2** for all `H ≥ H₀(σ, ε)` (the text's fit by points and sites).
- `latticeUnique` (file `Unique.lean`): **Theorem D5**, the interface statement `LatticeUnique`, for lattices known by points and sites.
- `oneLatticeChain`: **Corollary D3′**, the interface statement `OneLatticeChain`.

Rows proposed (the registry holds the reviewed verdict): `LDTWO:D2` (with weaker powers of `ε`), `LDTWO:D5`; `Strong.lean` has the strong fit; steps `LDTWO:LAW`, `LDTWO:MEANS`,
`LDTWO:STEP`, `LDTWO:SCALES` in a discrete form.
-/

open scoped EuclideanGeometry

namespace E99Hoop

/-- **Theorem D2** with explicit dependence on `σ` and `ε`. -/
theorem oneLatticeDisk_explicit : Lat.OneLatticeDiskExplicit := Lat.disk_explicit Lat.coreD2

/-- **Theorem D2**, for all large disks. -/
theorem oneLatticeDisk_large : Lat.OneLatticeDiskLarge := Lat.large_of_explicit oneLatticeDisk_explicit

/-- **Theorem D5.** -/
theorem latticeUnique : LatticeUnique := Lat.latticeUnique

/-- **Corollary D3′.** -/
theorem oneLatticeChain : OneLatticeChain := Lat.chain_of_disk oneLatticeDisk_large

end E99Hoop
