/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib
public import SkeletonChain.SkeletonGlue
public import SkeletonChain.PointwiseStress

@[expose] public section

/-
# Erdős Problem 99: the skeleton of a contact-minimal minimizer has the hypotheses of Theorem E

Written by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

What this file does. It joins three results and states the outcome with no hypothesis on
stresses or on rigidity.
1. SkeletonEHyp.lean (E-27): the row count H8 for the skeleton of a contact-minimal minimizer
   `A` from the three named hypotheses `HasPointwiseStress A`, `StressSign A` and
   `SecondOrderExtension A`, and every other field of `Erdos99.EHyp (skeleton A)` except
   `density`.
2. SkeletonGlue.lean (E-27): `StressSign A` and `SecondOrderExtension A` for `3 ≤ n`, from
   N. Stewart's theorems `stress_sign` and `secondOrder_extension` (copied in
   SkeletonSecondOrderA.lean and SkeletonSecondOrderB.lean).
3. PointwiseStress.lean (experiment E-39): `HasPointwiseStress A` from
   `SecondOrderExtension A`.

Main statements (namespace `E99.SkeletonMain`), all for `hA : IsContactMinimal n A` and
`hn : 3 ≤ n`:
* `firstOrder_locking`: a field `v` with `⟪x - y, v x - v y⟫ ≥ 0` on the unit pairs and `≤ 0`
  on the diametral pairs of `A` has `⟪x - y, v x - v y⟫ = 0` on all of them (`IsFlex A v`).
* `hasPointwiseStress_of_isContactMinimal`: `HasPointwiseStress A`.
* `skeleton_rowCount`: `2 * |S| ≤ m + t + 2` for the skeleton `S` of `A`, the number `m` of its
  unit pairs and the number `t` of its diametral pairs (field `rowCount` of `Erdos99.EHyp`, H8).
* `skeleton_ehyp_of_density`: the density inequality H3 for `S` gives
  `Erdos99.EHyp (skeleton A)`.
* `skeleton_ehyp_iff_density`: `Erdos99.EHyp (skeleton A)` holds if and only if H3 holds for
  `S`. So H3 is the one field that is not derived.

How it was checked. This file needs Interface.lean (TheoremE), ContactMinimal.lean,
StrictStress.lean, SkeletonRelease.lean, SkeletonEHyp.lean, SkeletonSecondOrderA.lean,
SkeletonSecondOrderB.lean, SkeletonGlue.lean and PointwiseStress.lean and does not compile
alone. Together the ten files have more than 512 KiB, which is the limit of the site checker
for one file, so the check `oma_local_check.py lemmas` cannot be run on them assembled into one
file. They were compiled as a chain of modules with direct calls of `lean`, and the axioms of
the statements of this file were printed. The method and the output are in
the project note README-skeleton and the project log E-27.
-/

namespace E99.SkeletonMain

open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.ContactMinimal E99.Skeleton

/-- **First-order locking for a contact-minimal minimizer with at least three points.** If a
field `v` has `⟪x - y, v x - v y⟫ ≥ 0` on every unit pair and `⟪x - y, v x - v y⟫ ≤ 0` on every
diametral pair of `A`, then all these products are `0`. -/
theorem firstOrder_locking {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    {v : ℝ² → ℝ²}
    (hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ ⟪x - y, v x - v y⟫_ℝ)
    (hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set ℝ²) → ⟪x - y, v x - v y⟫_ℝ ≤ 0) :
    IsFlex A v :=
  E99.PointwiseStress.isFlex_of_admissible hA (E99.SkeletonGlue.secondOrderExtension hA hn)
    hU hT

/-- **A contact-minimal minimizer with at least three points has a strict equilibrium stress in
pointwise form**: symmetric weights `lam, mu ≥ 0`, `lam` supported on the pairs at distance `1`
and `mu` on the pairs at distance `diam A`, `lam > 0` on every unit pair of `A`, `mu > 0` on
every diametral pair of `A`, in equilibrium at every point of `A`. -/
theorem hasPointwiseStress_of_isContactMinimal {n : ℕ} {A : Finset ℝ²}
    (hA : IsContactMinimal n A) (hn : 3 ≤ n) : HasPointwiseStress A :=
  E99.PointwiseStress.hasPointwiseStress hA (E99.SkeletonGlue.secondOrderExtension hA hn)

/-- **H8** (field `rowCount`) **for the skeleton of a contact-minimal minimizer with at least
three points**: `2 * |S| ≤ m + t + 2`, where `m` is the number of unit pairs and `t` the number
of diametral pairs of the skeleton `S`. -/
theorem skeleton_rowCount {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 :=
  E99.SkeletonGlue.skeleton_rowCount_of_pointwiseStress hA hn
    (hasPointwiseStress_of_isContactMinimal hA hn)

/-- **The skeleton of a contact-minimal minimizer with at least three points has the hypotheses
of Theorem E, given H3** (`density`) **for the skeleton.** -/
theorem skeleton_ehyp_of_density {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ)) : Erdos99.EHyp (skeleton A) :=
  E99.Skeleton.skeleton_ehyp hA hn hdensity (skeleton_rowCount hA hn)

/-- **For the skeleton of a contact-minimal minimizer with at least three points, the hypotheses
of Theorem E are equivalent to H3** (`density`). -/
theorem skeleton_ehyp_iff_density {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hn : 3 ≤ n) :
    Erdos99.EHyp (skeleton A) ↔
      Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤ ((skeleton A).card : ℝ) :=
  ⟨fun h => h.density, skeleton_ehyp_of_density hA hn⟩

end E99.SkeletonMain
