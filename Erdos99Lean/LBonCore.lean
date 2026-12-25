module

public import Erdos99Lean.L4Hull
public import Erdos99Lean.LC4Examples

@[expose] public section

/-!
# Erdős 99 in Lean, Lean push LBON: the hull form of Bonnesen that the G3(o) chain uses

Workspace file `data/erdos-99/lean/Erdos99Lean/LBonCore.lean` (Lean push LBON, 2026-12-18).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The inequality `area ≤ per·R − π·R²` for a planar convex body in its smallest enclosing disc of radius `R` is one of
Bonnesen's inequalities (Bonnesen 1921; Bonnesen and Fenchel 1934, §52). Formal prior art, not read and not used: the
formal-papers repository of google-deepmind (Apache-2.0) has `ConvexBody.relative_bonnesen_fin_two` in
`PaperLib/Geometry/Convex/MixedVolume/Bonnesen.lean`. The arithmetic below follows `s0a_arith` (S0a.lean, Lean push
LC4); the proofs here are ours.

## What is here

* `BonnesenRAt K`: `planeArea K ≤ convexPerimeter K · encRadius K − π · encRadius K²`.
* `BonnesenRHull`: `BonnesenRAt` at the hull of every nonempty finite planar set, a named hypothesis. It asks for less
  than LC4's `Bonnesen`: only hulls of finite sets, no interior point, and the circumradius form only (no inradius).
* `s0a_arith_R`, `s0a_hull_of_area_R`, `IsOptimal.s0a_hull_R`: `FAMILIES:S0` (a)'s hull variant from
  `BonnesenRHull` instead of `Bonnesen`. With `BonnesenRHull` no interior point is needed, so the `D ≥ 5` case split of
  `IsOptimal.s0a_hull` goes away.
* `IsOptimal.s0a_hull_pos_R`, `IsOptimal.rho_hull_le_rpow_pos_R`: the same for every optimal set with `D > 0`, and the
  bound `ρ_A ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}`.
* `IsOptimal.s0a_hull_bon_R`, `IsOptimal.s0a_hull_pos_bon_R`: these with the proved `l4Area` put in, so
  `BonnesenRHull` is their only hypothesis.
* `s0a_arith_R_instance`: non-vacuity, the hypotheses of `s0a_arith_R` hold at the unit disc.
* `four_pi_mul_le_sq_of_bonnesenR`: the isoperimetric inequality `4π·area ≤ per²` from `BonnesenRAt`.
* `bonnesenRAt_hull_sing`: non-vacuity, the hypothesis holds at a one-point set.

## Rows proposed (the registry holds the reviewed verdict)

* `FAMILIES:S0` (a), hull variant: COVERS given `BonnesenRHull` (in place of `Bonnesen`) and the proved `l4Area`.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- **Bonnesen's circumradius inequality at one set:** `area(K) ≤ per(K)·R(K) − π·R(K)²`. -/
def BonnesenRAt (K : Set ℝ²) : Prop :=
  planeArea K ≤ convexPerimeter K * encRadius K - Real.pi * encRadius K ^ 2

/-- **`BonnesenRAt` at the hull of every nonempty finite planar set**, as a named hypothesis. -/
def BonnesenRHull : Prop :=
  ∀ A : Finset ℝ², A.Nonempty → BonnesenRAt (convexHull ℝ (A : Set ℝ²))

/-- The isoperimetric inequality from the circumradius form: `a ≤ L·R − πR²` gives `4π·a ≤ L²`. -/
theorem four_pi_mul_le_sq_of_bonnesenR {a L R : ℝ} (h : a ≤ L * R - Real.pi * R ^ 2) :
    4 * Real.pi * a ≤ L ^ 2 := by
  have hpi := Real.pi_pos
  have h4 : 4 * Real.pi * a ≤ 4 * Real.pi * (L * R - Real.pi * R ^ 2) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  nlinarith [sq_nonneg (L - 2 * Real.pi * R)]

/-- **The arithmetic of S0 (a), circumradius form:** `a ≤ L·R − πR²`, `L ≤ πD`, `a ≥ πD²/4 − (2π/√3)D` and
`R ≥ D/2` give `R − D/2 ≤ (2D/√3)^{1/2}`. -/
theorem s0a_arith_R {R L a D : ℝ} (hBR : a ≤ L * R - Real.pi * R ^ 2) (hL : L ≤ Real.pi * D)
    (ha : Real.pi * D ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * D ≤ a) (hR : D / 2 ≤ R) (hD : 0 ≤ D) :
    R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3) := by
  have hpi := Real.pi_pos
  have hR0 : 0 ≤ R := by linarith
  have h1 : L * R ≤ Real.pi * D * R := mul_le_mul_of_nonneg_right hL hR0
  have hkey : Real.pi * (R - D / 2) ^ 2 ≤ Real.pi * (2 * D / Real.sqrt 3) := by
    have e1 : Real.pi * (R - D / 2) ^ 2 = Real.pi * R ^ 2 - Real.pi * D * R + Real.pi * D ^ 2 / 4 := by ring
    have e2 : Real.pi * (2 * D / Real.sqrt 3) = 2 * Real.pi / Real.sqrt 3 * D := by ring
    rw [e1, e2]
    linarith
  have hsq : (R - D / 2) ^ 2 ≤ 2 * D / Real.sqrt 3 := le_of_mul_le_mul_left hkey hpi
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

/-- **S0 (a) for the hull, circumradius form:** `BonnesenRAt` at `conv A` and L4's area bound at `A` give
`R_A − D/2 ≤ (2D/√3)^{1/2}`. -/
theorem s0a_hull_of_area_R {A : Finset ℝ²} (hA : A.Nonempty) (hBR : BonnesenRAt (convexHull ℝ (A : Set ℝ²)))
    (hL4 : L4AreaAt A) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  obtain ⟨hK, -, hne, -, -, -⟩ := hull_facts hA
  obtain ⟨-, hper⟩ := convexPerimeter_le_pi_mul_diam hne hK.isBounded
  rw [convexHull_diam] at hper
  unfold L4AreaAt at hL4
  unfold BonnesenRAt at hBR
  exact s0a_arith_R hBR hper hL4 (hullRadius_ge hA) Metric.diam_nonneg

/-- **The hull variant of `FAMILIES:S0` (a) from `BonnesenRHull`:** every optimal `n`-set with `D ≥ 2` has
`R_A − D/2 ≤ (2D/√3)^{1/2}`, given `BonnesenRHull` and `L4Area`. -/
theorem IsOptimal.s0a_hull_R (hBR : BonnesenRHull) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  have hne := nonempty_of_diam_pos (by linarith : 0 < Metric.diam (A : Set ℝ²))
  exact s0a_hull_of_area_R hne (hBR A hne) (hL4 n A hA hD)

/-- The same for every optimal set with `D > 0` (below `D = 2`, `R_A ≤ 0.9·D` suffices). -/
theorem IsOptimal.s0a_hull_pos_R (hBR : BonnesenRHull) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²}
    (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  rcases lt_or_ge (Metric.diam (A : Set ℝ²)) 2 with h2 | h2
  · have hne := nonempty_of_diam_pos hD
    obtain ⟨-, -, -, hdist, hsub, -⟩ := hull_facts hne
    obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hne
    have h9 : hullRadius A ≤ 9 / 10 * Metric.diam (A : Set ℝ²) :=
      encRadius_le_of_pair Metric.diam_nonneg hdist (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw)) htw
    exact s0a_small hD.le (by linarith) h9
  · exact hA.s0a_hull_R hBR hL4 h2

/-- `ρ_A ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}` for every optimal set with `D > 0`, given `BonnesenRHull` and `L4Area`. -/
theorem IsOptimal.rho_hull_le_rpow_pos_R (hBR : BonnesenRHull) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²}
    (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    hullRho A ≤ 10367 / 10000 * Metric.diam (A : Set ℝ²) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow hD.le (hullRadius_ge (nonempty_of_diam_pos hD)) (hA.s0a_hull_pos_R hBR hL4 hD)

/-- `IsOptimal.s0a_hull_R` with the proved `l4Area`: `BonnesenRHull` is the only hypothesis. -/
theorem IsOptimal.s0a_hull_bon_R (hBR : BonnesenRHull) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) :=
  hA.s0a_hull_R hBR l4Area hD

/-- `IsOptimal.s0a_hull_pos_R` with the proved `l4Area`. -/
theorem IsOptimal.s0a_hull_pos_bon_R (hBR : BonnesenRHull) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 0 < Metric.diam (A : Set ℝ²)) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) :=
  hA.s0a_hull_pos_R hBR l4Area hD

/-- Non-vacuity: `BonnesenRAt` holds at the hull of the one-point set `{0}` (both sides are `0`). -/
theorem bonnesenRAt_hull_sing : BonnesenRAt (convexHull ℝ (LC4Ex.sing : Set ℝ²)) := by
  unfold BonnesenRAt
  rw [LC4Ex.hull_sing, LC4Ex.encRadius_zero, LC4Ex.convexPerimeter_zero, LC4Ex.planeArea_zero]
  norm_num

/-- Non-vacuity of `s0a_arith_R`: its hypotheses hold at `R = 1`, `L = 2π`, `a = π`, `D = 2` (the unit disc). -/
theorem s0a_arith_R_instance : (1 : ℝ) - 2 / 2 ≤ Real.sqrt (2 * 2 / Real.sqrt 3) := by
  have hpi := Real.pi_pos
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  refine s0a_arith_R (L := 2 * Real.pi) (a := Real.pi) (by nlinarith) (by nlinarith) ?_ (by norm_num) (by norm_num)
  have h : 0 ≤ 2 * Real.pi / Real.sqrt 3 * 2 := by positivity
  nlinarith

end Erdos99Lean
