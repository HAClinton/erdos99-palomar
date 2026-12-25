module

public import E99Hoop.Basic

@[expose] public section

/-!
# Interface: one lattice on a clean disk (Theorem D2, Corollary D3′, Theorem D5)

`CleanOn 𝒯 U`: the triangles of `𝒯` that meet `U` are admissible and cover `U`. `exMeet 𝒯 U`: the sum of the excess over the triangles that meet `U`.
`OneLatticeDisk` (D2), `OneLatticeChain` (D3′), `LatticeUnique` (D5). They are used by Section 2 (classes), by (6.1) and by the boxes of GAIN30.
The text also allows locally finite `Y`; every use is for finite sets.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/-- The hull of a vertex set. -/
abbrev hull (T : Finset ℝ²) : Set ℝ² := convexHull ℝ (T : Set ℝ²)

/-- The triangles of `𝒯` that meet `U` are admissible and cover `U`. -/
def CleanOn (𝒯 : Finset (Finset ℝ²)) (U : Set ℝ²) : Prop :=
  (∀ T ∈ 𝒯, (hull T ∩ U).Nonempty → AdmissibleF T) ∧ U ⊆ ⋃ T ∈ 𝒯, hull T

open Classical in
/-- The excess of the triangles that meet `U`. -/
def exMeet (𝒯 : Finset (Finset ℝ²)) (U : Set ℝ²) : ℝ := ∑ T ∈ 𝒯 with (hull T ∩ U).Nonempty, exF T

/-- **Theorem D2.** For all `σ, ε > 0` there is `ϑ > 0`: if `H ≥ 10`, the triangulation is clean on the disk `B(c, H)` and its excess there is at most
`ϑH`, some unit lattice fits `Y` on the disk up to `σ` with misfit at most `εH²`. -/
def OneLatticeDisk : Prop :=
  ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (c : ℝ²) (H : ℝ), 10 ≤ H → Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
    CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ * H →
    ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall c H) σ (ε * H ^ 2)

/-- **Theorem D5.** Two unit lattices that fit the same 1-separated set on the same disk of radius `H`, up to `σ ≤ σ_a` and with misfit at most `H²/100`,
have directions within `Cσ/H` modulo 60°. -/
def LatticeUnique : Prop :=
  ∃ σa > 0, ∃ Ha C : ℝ, ∀ (Y : Set ℝ²) (c : ℝ²) (H σ θ θ' : ℝ) (o o' : ℝ²), Ha ≤ H → 0 < H → 0 ≤ σ → σ ≤ σa → Sep Y →
    Fits (unitLattice θ o) Y (Metric.closedBall c H) σ (H ^ 2 / 100) → Fits (unitLattice θ' o') Y (Metric.closedBall c H) σ (H ^ 2 / 100) →
    tiltDist θ θ' ≤ C * σ / H

/-- **Corollary D3′.** One lattice for a chain of `N` overlapping disks of radii between `κ₀H` and `H`, each of which has a disk of radius `κ₀H` in common
with an earlier one. -/
def OneLatticeChain : Prop :=
  ∀ σ > 0, ∀ ε > 0, ∀ κ₀ > 0, ∀ N : ℕ, ∃ ϑ > 0, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (c : ℕ → ℝ²) (r : ℕ → ℝ) (H : ℝ), 1 / ϑ ≤ H →
    Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → (∀ j < N, κ₀ * H ≤ r j ∧ r j ≤ H) →
    (∀ j < N, 0 < j → ∃ i < j, ∃ z, Metric.closedBall z (κ₀ * H) ⊆ Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j)) →
    (∀ j < N, CleanOn 𝒯 (Metric.closedBall (c j) (r j)) ∧ exMeet 𝒯 (Metric.closedBall (c j) (r j)) ≤ ϑ * H) →
    ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (⋃ j < N, Metric.closedBall (c j) (r j)) σ (ε * H ^ 2)

end

end E99Hoop
