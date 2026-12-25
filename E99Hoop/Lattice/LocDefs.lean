module

public import E99Hoop.Lattice.Grid
public import E99Hoop.Interfaces.OneLattice

@[expose] public section

/-!
# One lattice on a clean disk, 2: lattices near a point, nodes in the plane, waves of a pair of lattices (definitions; Lean push HD2)

- `LocFit Y z θ o r`: near `z` (within 5) the points of `Y` and the sites of `unitLattice θ o` agree up to `r`.
- `Near θ o θ' o' z r`: near `z` the two lattices agree up to `r`.
- `dv θ i`: the direction of the `i`-th shortest dual vector `(2/√3)·dv θ i` of `latVec θ`; `nd θ x n`: the point of the node `n`.
- `rel θ o θ' o' i z`: the `i`-th wave of `unitLattice θ o` over that of `unitLattice θ' o'`, at `z`.
- `GoodOn Y θ o A m`: at the points `z` of the finite set `A` the lattice fits up to `D z`, and the `D z` add up to at most `m`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/-- Within 5 of `z` the points of `Y` and the sites agree up to `r`. -/
def LocFit (Y : Set ℝ²) (z : ℝ²) (θ : ℝ) (o : ℝ²) (r : ℝ) : Prop :=
  (∀ y ∈ Y, dist y z ≤ 5 → ∃ p ∈ unitLattice θ o, dist y p ≤ r) ∧ ∀ p ∈ unitLattice θ o, dist p z ≤ 5 → ∃ y ∈ Y, dist p y ≤ r

theorem LocFit.mono {Y : Set ℝ²} {z : ℝ²} {θ : ℝ} {o : ℝ²} {r s : ℝ} (h : LocFit Y z θ o r) (hrs : r ≤ s) : LocFit Y z θ o s :=
  ⟨fun y hy hd => let ⟨p, hp, hq⟩ := h.1 y hy hd; ⟨p, hp, hq.trans hrs⟩, fun p hp hd => let ⟨y, hy, hq⟩ := h.2 p hp hd; ⟨y, hy, hq.trans hrs⟩⟩

/-- The directions agree modulo 60° up to `r`, and a site within 3 of `z` has a partner within `r`. -/
def Near (θ : ℝ) (o : ℝ²) (θ' : ℝ) (o' : ℝ²) (z : ℝ²) (r : ℝ) : Prop :=
  (∃ k : ℤ, |θ' - θ - k * (π / 3)| ≤ r) ∧ ∃ p ∈ unitLattice θ o, ∃ p' ∈ unitLattice θ' o', dist p z ≤ 3 ∧ dist p p' ≤ r

/-- The direction of the `i`-th shortest dual vector, `i = 0, 1, 2`; they are at 120° and add up to 0. -/
def dv (θ : ℝ) (i : Fin 3) : ℝ² := e (θ + π / 2 + 2 * π * (i.val : ℝ) / 3)

/-- The `i`-th shortest dual vector. -/
def av (θ : ℝ) (i : Fin 3) : ℝ² := (2 / √3) • dv θ i

/-- The point of the node `n` of the grid along the dual directions. -/
def nd (θ : ℝ) (x : ℝ²) (n : G) : ℝ² := x + ((n.1 : ℝ) • dv θ 0 + (n.2 : ℝ) • dv θ 1)

/-- The `i`-th wave of `unitLattice θ' o'` over that of `unitLattice θ o` (conjugate): `exp(2πi(⟨a_i(θ'), z - o'⟩ - ⟨a_i(θ), z - o⟩))`. -/
def rel (θ : ℝ) (o : ℝ²) (θ' : ℝ) (o' : ℝ²) (i : Fin 3) (z : ℝ²) : ℂ :=
  Complex.exp (Complex.I * ((2 * π * (inner ℝ (av θ' i) (z - o') - inner ℝ (av θ i) (z - o)) : ℝ) : ℂ))

/-- The local excess at `z`: the excess of the triangles that meet the disk of radius 60 round `z`. -/
def locEx (𝒯 : Finset (Finset ℝ²)) (z : ℝ²) : ℝ := exMeet 𝒯 (Metric.closedBall z 60)

/-- The lattice fits at the points of `A` with errors that add up to at most `m`. -/
def GoodOn (Y : Set ℝ²) (θ : ℝ) (o : ℝ²) (A : Finset ℝ²) (m : ℝ) : Prop :=
  ∃ D : ℝ² → ℝ, (∀ z ∈ A, 0 ≤ D z ∧ LocFit Y z θ o (D z)) ∧ ∑ z ∈ A, D z ≤ m

open Classical in
/-- The nodes of the hexagon of size `r` round `x`, as points of the plane. -/
def net (θ : ℝ) (x : ℝ²) (r : ℝ) : Finset ℝ² := (HX r).image (nd θ x)

end

end E99Hoop.Lat
