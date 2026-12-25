module

public import E99Hoop.Block.Defs

@[expose] public section

/-!
# The rim of the hoops over a run at the scale `√D`: the facts as statements (Lean push HBLK)

All positions and levels are taken from `S.o n`, the last corner of the run, in the frame `S.φ`: the sides run against `e φ`, the hull lies under the line `lvl = 0`, up to `o(√D)`.

* `HullLocal`: over any window of length `M √D` the hull is the half plane under the line, up to `ε√D`.
* `Column`: the points of the hull with positions between `ε√D` and `(lam - ε)√D` lie in the column of the run, far from its end radii, and their depth is `-lvl`, up to `ε√D`.
* `SideDir`: the sides of the hull there have directions within `K/√D` of the side `i n`.
* `FlatRim`: near a rim point the hull over a window of length `ρ√D` is a half plane up to `K ρ`, in a frame near `φ`, and carries nearly `ρ√D` corners.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

/-- The hull is nearly a half plane, on windows of any fixed length at the scale `√D`. -/
def HullLocal : Prop :=
  ∀ (S : Runs) (M ε : ℝ), 0 < M → 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ², |pos (S.o n) S.φ z| ≤ M * S.R n →
    (-(M * S.R n) ≤ lvl (S.o n) S.φ z → lvl (S.o n) S.φ z ≤ -(ε * S.R n) → z ∈ hull (S.A n)) ∧ (z ∈ hull (S.A n) → lvl (S.o n) S.φ z ≤ ε * S.R n)

/-- The column of the run is nearly the upright strip over it, and the depth is nearly the level. -/
def Column : Prop :=
  ∀ (S : Runs) (M ε : ℝ), 0 < M → 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), ε * S.R n ≤ pos (S.o n) S.φ z → pos (S.o n) S.φ z ≤ (S.lam - ε) * S.R n →
    -(M * S.R n) ≤ lvl (S.o n) S.φ z →
    z ∈ Rim.sector (S.H n).o ((S.H n).φ (S.a n)) ((S.H n).φ (S.a n + S.N n)) ∧ z ∈ (S.H n).ends (S.a n) (S.N n) ∧ |depth (S.A n) z + lvl (S.o n) S.φ z| ≤ ε * S.R n

/-- The unit distances in the hoop near the rim over the run are its sides, and these have nearly the direction of the side `i n`. -/
def SideDir : Prop :=
  ∀ S : Runs, ∃ K : ℝ, 0 ≤ K ∧ ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ᶠ n in atTop, ∀ q ∈ S.A n, ∀ γ : ℝ, q + e γ ∈ S.A n →
    ε * S.R n ≤ pos (S.o n) S.φ q → pos (S.o n) S.φ q ≤ (S.lam - ε) * S.R n → -(M * S.R n) ≤ lvl (S.o n) S.φ q → S.R n * tiltDist γ (S.β n) ≤ K

/-- **Short stretches of the rim are flat.** The window of length `ρ√D` round the rim point `o n + √D x e φ`, in a frame `(z₀, φ')` of its own. -/
def FlatRim : Prop :=
  ∀ S : Runs, ∃ K : ℝ, 0 < K ∧ ∀ (x ρ ε : ℝ), 0 < x → x < S.lam → 0 < ρ → 2 * ρ ≤ x → 2 * ρ ≤ S.lam - x → 0 < ε → ∀ᶠ n in atTop, ∃ (z₀ : ℝ²) (φ' : ℝ) (m : ℕ),
    dist z₀ (S.o n + (S.R n * x) • e S.φ) ≤ ε * S.R n ∧ dist (e φ') (e S.φ) ≤ ε ∧ S.R n * tiltDist φ' (S.β n) ≤ K ∧
    (∀ z ∈ hull (S.A n), |pos z₀ φ' z| ≤ S.R n * ρ / 2 + 10 → lvl z₀ φ' z ≤ K * ρ) ∧
    slab z₀ φ' (S.R n * ρ / 2 + 10) (-(S.R n * ρ)) (-(K * ρ)) ⊆ hull (S.A n) ∧
    |S.R n * ρ - m| ≤ ε * S.R n * ρ ∧
    (m : ℝ) ≤ {q ∈ (S.A n : Set ℝ²) | |pos z₀ φ' q| ≤ S.R n * ρ / 2 ∧ q ∈ frontier (hull (S.A n)) ∧ -(K * ρ) ≤ lvl z₀ φ' q}.ncard

end

end E99Hoop.Block
