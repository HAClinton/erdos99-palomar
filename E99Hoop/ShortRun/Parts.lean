module

public import E99Hoop.ShortRun.Statement
public import E99Hoop.Dens.Shift

@[expose] public section

/-!
# The two halves of `StripPrice` (Lean push HRIM)

* `BlockFlux b`: the limit of finite sets on a bounded open set `G` at any scale `S → ∞` (Section 2.1 and Proposition 3.10 of the text, for one direction `d n`): a subsequence, a limit
  measure `μ` of the excess, the set `E` where the lattices stay within `O(1/S)` of the direction `d`, and the flux inequality for `E`;
* `ColumnVar`: columns (or levels) that meet both `E` and its complement cost `b` each: the slicing of a set of finite perimeter, by mollifying.

`StripPrice b` follows from both by contradiction. Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop

namespace ShortRun

open Rim Price

noncomputable section

/-- The part of the plane that is `U` at the scale `S`. -/
def scaled (S : ℝ) (U : Set ℝ²) : Set ℝ² := {z | S⁻¹ • z ∈ U}

/-- The flux inequality for one set `E` and all directions: `E` has the perimeter measure at most `μ / b` in `G`. -/
def FluxLe (b : ℝ) (G : Set ℝ²) (μ : Measure ℝ²) (E : Set ℝ²) : Prop :=
  ∀ f : ℝ² → ℝ, Dens.IsTest G f → (∀ z, 0 ≤ f z) → ∀ v : ℝ², ‖v‖ ≤ 1 → |∫ z in E, fderiv ℝ f z v| ≤ 1 / b * ∫ z, f z ∂μ

/-- **The limit at the scale `S`,** for one direction. -/
def BlockFlux (b : ℝ) : Prop :=
  ∀ (Y : ℕ → Finset ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (S d : ℕ → ℝ) (G : Set ℝ²) (B : ℝ), IsOpen G → Bornology.IsBounded G → (∀ n, Sep (Y n : Set ℝ²)) →
    (∀ n, IsDelaunay (Y n) (tri n)) → (∀ n, ∀ T ∈ tri n, AdmissibleF T) → Tendsto S atTop atTop → (∀ n, scaled (S n) G ⊆ hull (Y n)) →
    (∀ n, exIn (tri n) (scaled (S n) G) ≤ B * S n) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure ℝ², IsFiniteMeasure μ ∧ ∃ E : Set ℝ², MeasurableSet E ∧ E ⊆ G ∧ FluxLe b G μ E ∧
      (∀ U : Set ℝ², IsOpen U → U ⊆ G → ∀ δ > 0, ∀ᶠ n in atTop, (μ.real U - δ) * S (φ n) ≤ exIn (tri (φ n)) (scaled (S (φ n)) U)) ∧
      (∀ᵐ x, x ∈ E → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : ℝ²),
        Fits (unitLattice θ o) (Y (φ n) : Set ℝ²) (Metric.closedBall (S (φ n) • x) (S (φ n) * s)) σ (ε * (S (φ n) * s) ^ 2) ∧ S (φ n) * tiltDist θ (d (φ n)) ≤ C) ∧
      (∀ᵐ x, x ∈ G \ E → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∀ C : ℝ, ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : ℝ²),
        Fits (unitLattice θ o) (Y (φ n) : Set ℝ²) (Metric.closedBall (S (φ n) • x) (S (φ n) * s)) σ (ε * (S (φ n) * s) ^ 2) ∧ C ≤ S (φ n) * tiltDist θ (d (φ n)))

/-- The open rectangle. -/
def box (t₁ t₂ y₁ y₂ : ℝ) : Set ℝ² := {z | (t₁ < z 0 ∧ z 0 < t₂) ∧ y₁ < z 1 ∧ z 1 < y₂}

/-- **Columns and levels that meet `E` and its complement cost `b` each.** -/
def ColumnVar : Prop :=
  ∀ (b : ℝ) (μ : Measure ℝ²) (E : Set ℝ²) (t₁ t₂ y₁ y₂ : ℝ), 0 < b → IsFiniteMeasure μ → MeasurableSet E → t₁ < t₂ → y₁ < y₂ → FluxLe b (box t₁ t₂ y₁ y₂) μ E →
    (∀ T : Set ℝ, MeasurableSet T → T ⊆ Set.Ioo t₁ t₂ →
      (∀ᵐ t, t ∈ T → volume {y ∈ Set.Ioo y₁ y₂ | !₂[t, y] ∈ E} ≠ 0 ∧ volume {y ∈ Set.Ioo y₁ y₂ | !₂[t, y] ∉ E} ≠ 0) →
      b * volume.real T ≤ μ.real (box t₁ t₂ y₁ y₂)) ∧
    (∀ T : Set ℝ, MeasurableSet T → T ⊆ Set.Ioo y₁ y₂ →
      (∀ᵐ y, y ∈ T → volume {t ∈ Set.Ioo t₁ t₂ | !₂[t, y] ∈ E} ≠ 0 ∧ volume {t ∈ Set.Ioo t₁ t₂ | !₂[t, y] ∉ E} ≠ 0) →
      b * volume.real T ≤ μ.real (box t₁ t₂ y₁ y₂))

end

end ShortRun

end E99Hoop
