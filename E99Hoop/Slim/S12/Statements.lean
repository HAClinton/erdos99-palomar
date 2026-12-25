module

public import E99Hoop.Rim.Parts
public import E99Hoop.Zigzag.Defs
public import E99Hoop.Block.Defs
public import E99Hoop.ShortRun.Statement

@[expose] public section

/-!
# One rim theorem in place of two: the statements

Theorem 6.1 (`RimPrice`) prices the rim by `w`, the walls without a row; Section 9.9 (`RimPrice30`) needs `cStar`, a wall that carries the unit row. The rim of a hoop is a unit row, so one
theorem gives both: the rim costs at least `min (u τ) (√3 b)` for every measurable `u ≤ eRim`.

* `RimFlat`: a flat stretch of the rim, laid under the half lattice as a piece of `E99Hoop/Zigzag` (`Zigzag.Ge.flat`), costs `eRim`; `RimSlab`: the same in any frame.
* `SkinCount`, `WallWindow`: a finite window from a wall with a row. With `Zigzag.windowLower` it gives `cStar ≥ b`, with `Box.boxPrice` it gives `EAt30`.
* `FlatRun`, `ShortRun`, `RimOwn`, `BlockPrice`, `ExcFew`: the steps of Section 6 with a number `W ≤ eRim τ` in place of `w τ`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Slim.S12

noncomputable section

/-- **The rim copy, in its own frame**: the rim lies at the height `k + 1`, the lattice fits at the heights from `10 - 3k` to `-k`. -/
def RimFlat : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (ℓ k m θ τ x₀ : ℝ) (o : ℝ²), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      R₁ ≤ k → 4 * k ≤ ℓ → 0 ≤ m →
      (∀ z ∈ hull Y, |z 0| ≤ ℓ / 2 + 10 → z 1 ≤ k + 1 + η) →
      (∀ z : ℝ², |z 0| ≤ ℓ / 2 + 10 → -(3 * k) ≤ z 1 → z 1 ≤ k + 1 - η → z ∈ hull Y) →
      Fits (unitLattice θ o) (Y : Set ℝ²) (slab 0 0 (ℓ / 2 + 10) (10 - 3 * k) (-k)) η m →
      (∀ j : ℤ, |j + x₀| ≤ ℓ / 2 + 2 → ∃ q ∈ Y, q ∈ frontier (hull Y) ∧ |q 0 - (j + x₀)| ≤ η ∧ k + 1 - η ≤ q 1) →
      |τ - τ₀| ≤ r → tiltDist θ τ ≤ 10 * η / ℓ →
      eRim τ * ℓ ≤ exIn 𝒯 (slab 0 0 (ℓ / 2) (-(3 * k)) (k + 1 + η)) + C * (√η * ℓ + m / k + k + 1)

/-- **The rim copy in any frame.** The rim lies at the level 0, the lattice fits at the depths from `2k + 1` to `4k - 9`. -/
def RimSlab : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ ℓ k m θ τ x₀ : ℝ) (o : ℝ²), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      R₁ ≤ k → 4 * k ≤ ℓ → 0 ≤ m →
      (∀ z ∈ hull Y, |pos z₀ φ z| ≤ ℓ / 2 + 10 → lvl z₀ φ z ≤ η) →
      slab z₀ φ (ℓ / 2 + 10) (-(4 * k + 1)) (-η) ⊆ hull Y →
      Fits (unitLattice θ o) (Y : Set ℝ²) (slab z₀ φ (ℓ / 2 + 10) (9 - 4 * k) (-(2 * k + 1))) η m →
      (∀ j : ℤ, |j + x₀| ≤ ℓ / 2 + 2 → ∃ q ∈ Y, q ∈ frontier (hull Y) ∧ |pos z₀ φ q - (j + x₀)| ≤ η ∧ -η ≤ lvl z₀ φ q) →
      |τ - τ₀| ≤ r → tiltDist (θ - φ) τ ≤ 10 * η / ℓ →
      eRim τ * ℓ ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * k + 1)) η) + C * (√η * ℓ + m / k + k + 1)

/-- **The excess of a window against the cost of a stretch of the wall.** Over the stretch and 20 more on either side the finite set `Y` holds the wall `X` and the sites of the
upper lattice above the line, and off the skin nothing else. -/
def SkinCount : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (o : ℝ²) (X : Set ℝ²) (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (T K s N : ℝ),
    0 ≤ T → 1 ≤ K → 1 ≤ N → IsWallBelow (unitLattice τ o) X T → Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
    CleanOn 𝒯 {z | (s - 20 ≤ z 0 ∧ z 0 ≤ s + N + 20) ∧ -(T + K + 20) ≤ z 1 ∧ z 1 ≤ 20} →
    (∀ p : ℝ², s - 20 ≤ p 0 → p 0 ≤ s + N + 20 → -(T + K + 20) ≤ p 1 → p 1 ≤ 20 →
      (p ∈ X ∨ p ∈ unitLattice 0 0 ∧ 0 < p 1 → p ∈ Y) ∧ (p ∈ Y → p 1 < -(T + 2) → p ∈ unitLattice τ o) ∧ (p ∈ Y → 2 ≤ p 1 → p ∈ unitLattice 0 0)) →
    exIn 𝒯 {z | (s ≤ z 0 ∧ z 0 ≤ s + N) ∧ -(T + 8) ≤ z 1 ∧ z 1 ≤ 8} ≤ stretchCost X T K s N + C * (N / K + T + K + 1)

/-- **A finite window from a wall with a row**: both lattices exact off the middle, no excess there, and no more excess than the wall costs. -/
def WallWindow : Prop :=
  ∀ (τ c : ℝ) (o : ℝ²) (X : Set ℝ²), HasRow X → CostLE (unitLattice τ o) X c → ∀ δ κ B M : ℝ, 0 < δ → 0 < κ → κ ≤ B →
    ∃ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (ℓ : ℝ), M ≤ ℓ ∧ 1 ≤ ℓ ∧ Sep (Y : Set ℝ²) ∧ IsDelaunay Y 𝒯 ∧
      CleanOn 𝒯 (slab z₀ 0 (ℓ / 2 + 10) (-(B * ℓ) - 10) (B * ℓ + 10)) ∧
      (∀ y ∈ slab z₀ 0 (ℓ / 2 + 10) (κ * ℓ) (B * ℓ + 10), y ∈ Y ↔ y ∈ unitLattice 0 0) ∧
      (∀ y ∈ slab z₀ 0 (ℓ / 2 + 10) (-(B * ℓ) - 10) (-(κ * ℓ)), y ∈ Y ↔ y ∈ unitLattice τ o) ∧
      (∀ T ∈ 𝒯, centroid T ∈ slab z₀ 0 (ℓ / 2) (-(B * ℓ)) (B * ℓ) → κ * ℓ ≤ |lvl z₀ 0 (centroid T)| → exF T = 0) ∧
      exIn 𝒯 (slab z₀ 0 (ℓ / 2) (-(B * ℓ)) (B * ℓ)) ≤ (c + δ) * ℓ

/-- **Near 30° the rim structures cost nearly `cStar`**, from below. -/
def EAt30 : Prop := ∀ ε > 0, ∃ x₀ > 0, ∀ x : ℝ, |x| ≤ x₀ → cStar - ε ≤ eRim (π / 6 + x)

/-- **Lemma 6.2 for a number under `eRim`.** The sides of the run are within `η/N` of the direction `β` of its chord. -/
def FlatRun : Prop :=
  ∃ C : ℝ, ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (A : Finset ℝ²) (H : Rim.RimData A) (a : ℤ) (N : ℕ) (h β d τ θ W : ℝ) (p : ℝ²), R₁ ≤ h * N → (N : ℝ) ≤ H.D / 4 → 0 < h → h ≤ 1 / 8 →
      0 < d → H.c (a + N) - H.c a = d • e β → (∀ i, a ≤ i → i < a + N → |H.α i - β| ≤ η / N) →
      Fits (unitLattice θ p) (A : Set ℝ²) (H.band a N (h * N) (2 * h * N) ∩ H.ends a N) η (η * h * (N : ℝ) ^ 2) →
      tiltDist τ τ₀ ≤ 2 * r → tiltDist θ (β - τ) ≤ 10 * η / N → W ≤ 1 / 2 → W ≤ eRim τ →
      (W - C * (h + √η)) * N ≤ H.cost h a N

/-- `Rim.ShortRun` for a number under `eRim`. -/
def ShortRun : Prop :=
  ∃ C : ℝ, ∃ η₀ > 0, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∃ r > 0, ∃ N₀ : ℝ, ∀ K : ℝ, ∃ s₀ > 0,
    ∀ (A : Finset ℝ²) (H : Rim.RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ W : ℝ) (p : ℝ²), N₀ ≤ N → (N : ℝ) ≤ s₀ * √H.D → H.turn a N ≤ K * N / H.D →
      H.FitsStrip ι (ι * η) a N θ p → a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → tiltDist τ (H.α i - θ) ≤ 5 * η / N → W ≤ 1 / 2 → W ≤ eRim τ →
      (W - C * (ι + √η)) * N ≤ H.cost ι a N

/-- `Block.RimOwn` for a number under `eRim`. -/
def RimOwn : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0,
    ∀ (S : Block.Runs) (ι : ℝ) (θ τ : ℕ → ℝ) (B : Block.Blk S ι θ) (x : ℝ²) (D W B₀ : ℝ), 0 < ι → Block.RimPoint S ι B.μ (B.K.E B.p) x →
      Tendsto (fun r : ℝ => B.μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) →
      (∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r) → (∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) → W ≤ 1 / 2 → (∀ᶠ n in atTop, W ≤ eRim (τ n)) →
      W - C * √η ≤ D

/-- `Rim.BlockPrice` for a number under `eRim`. -/
def BlockPrice (b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∃ r > 0, ∃ ϑ > 0,
    ∀ K Λ B : ℝ, ∃ D₀ : ℝ, ∀ (A : Finset ℝ²) (H : Rim.RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ W : ℝ) (p : ℝ²), D₀ ≤ H.D →
      √H.D ≤ Λ * N → (N : ℝ) ≤ Λ * √H.D → H.turn a N ≤ K * N / H.D → H.Clean ι ϑ a N → H.FitsStrip ι (ι * η) a N θ p →
      a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → √H.D * tiltDist τ (H.α i - θ) ≤ B → 0 ≤ W → W ≤ √3 * b → W ≤ eRim τ →
      (W - C * (ι + √η)) * N ≤ H.cost ι a N

/-- `ShortRun.ExcFew` for a function `u` of the tilt in place of `w`. -/
def ExcFew (u : ℝ → ℝ) : Prop :=
  ∀ᵐ τ₀ : ℝ, NoCoincidence τ₀ ∧ ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ D₀ : ℝ,
    ∀ (A : Finset ℝ²) (H : Rim.RimData A) (a : ℤ) (N : ℕ) (θr : ℝ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
      (∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ 3 * ρ) →
      ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ j, a ≤ j → j < a + N → j ∉ V →
        ∃ τ, √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ u τ₀ - ε ≤ u τ

/-- **The one rim theorem.** -/
def RimAll (b : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Measurable u → (∀ τ (k : ℤ), u (τ + k * (π / 3)) = u τ) → (∀ τ, 0 ≤ u τ) → (∀ τ, u τ ≤ eRim τ) →
    ∀ A : ℕ → Finset ℝ², HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i → min (u (L.tilt i α)) (√3 * b) ≤ L.a α

end

end E99Hoop.Slim.S12
