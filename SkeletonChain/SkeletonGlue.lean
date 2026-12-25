/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib
public import SkeletonChain.SkeletonEHyp
public import SkeletonChain.SkeletonSecondOrderB

@[expose] public section

/-
# Erdős Problem 99: H8 for the skeleton of a contact-minimal minimizer from a strict stress

Written by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

What this file does. SkeletonEHyp.lean derives the row count H8 for the skeleton of a
contact-minimal minimizer `A` from three named hypotheses: `HasPointwiseStress A`,
`StressSign A` and `SecondOrderExtension A`. This file removes the second and the third. They
are the conclusions of N. Stewart's theorems `stress_sign` and `secondOrder_extension` (copied
in SkeletonSecondOrderA.lean and SkeletonSecondOrderB.lean, namespace `E99.SecondOrder`) for
the set `A`, and his theorems apply to every separated set that is not contained in a line. A
contact-minimal minimizer with `3 ≤ n` is such a set. What remains as a hypothesis is an
equilibrium stress in pointwise form that is positive on the unit pairs
(`HasUnitPositiveStress A`, which follows from `HasPointwiseStress A`). This file does not
derive it.

Main statements (namespace `E99.SkeletonGlue`):
* `stressSign_of_separated`, `secondOrderExtension_of_separated`: `StressSign A` and
  `SecondOrderExtension A` for every separated set `A` that is not contained in a line.
* `stressSign`, `secondOrderExtension`: the same for `hA : IsContactMinimal n A` and `3 ≤ n`.
* `skeleton_rowCount_of_unitPositiveStress`, `skeleton_rowCount_of_pointwiseStress`: for
  `hA : IsContactMinimal n A` and `3 ≤ n`, the stress gives `2 * |S| ≤ m + t + 2` for the
  skeleton `S` of `A`, the number `m` of its unit pairs and the number `t` of its diametral
  pairs (field `rowCount` of `Erdos99.EHyp`, H8).
* `skeleton_ehyp_of_unitPositiveStress`, `skeleton_ehyp_of_pointwiseStress`: the stress and the
  density inequality H3 for `S` give `Erdos99.EHyp (skeleton A)`.

How it was checked. This file needs Interface.lean (TheoremE), ContactMinimal.lean,
StrictStress.lean, SkeletonRelease.lean, SkeletonEHyp.lean, SkeletonSecondOrderA.lean and
SkeletonSecondOrderB.lean and does not compile alone. Together the eight files have more than
512 KiB, which is the limit of the site checker for one file, so the check
`oma_local_check.py lemmas` cannot be run on them assembled into one file. They were compiled
as a chain of modules with direct calls of `lean`, and the axioms of the statements of this
file were printed. The method and the output are in the project note README-skeleton and the project log E-27.
-/

namespace E99.SkeletonGlue

open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.ContactMinimal E99.Skeleton

/-- `A` has an equilibrium stress in pointwise form that is positive on the unit pairs: the
conditions of `HasPointwiseStress A` without the positivity of `mu` on the diametral pairs. -/
def HasUnitPositiveStress (A : Finset ℝ²) : Prop :=
  ∃ lam mu : ℝ² → ℝ² → ℝ,
    (∀ x y, 0 ≤ lam x y) ∧ (∀ x y, 0 ≤ mu x y) ∧
    (∀ x y, lam x y = lam y x) ∧ (∀ x y, mu x y = mu y x) ∧
    (∀ x y, dist x y ≠ 1 → lam x y = 0) ∧
    (∀ x y, dist x y ≠ diam (A : Set ℝ²) → mu x y = 0) ∧
    (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 < lam x y) ∧
    ∀ x ∈ A, ∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)

/-- A strict equilibrium stress in pointwise form is positive on the unit pairs. -/
theorem hasUnitPositiveStress_of_hasPointwiseStress {A : Finset ℝ²}
    (h : HasPointwiseStress A) : HasUnitPositiveStress A := by
  obtain ⟨lam, mu, hlam0, hmu0, hlams, hmus, hlam1, hmuD, hlampos, -, heq⟩ := h
  exact ⟨lam, mu, hlam0, hmu0, hlams, hmus, hlam1, hmuD, hlampos, heq⟩

/-- The diameter of Stewart's files is the diameter of the set of points. -/
theorem diam_eq (A : Finset ℝ²) : E99.SecondOrder.diam A = diam (A : Set ℝ²) := rfl

/-- **The stress sign for a separated set that is not contained in a line**: Stewart's theorem
`stress_sign`. -/
theorem stressSign_of_separated {A : Finset ℝ²}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hcol : ¬ Collinear ℝ (A : Set ℝ²)) :
    StressSign A := fun lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq z =>
  E99.SecondOrder.stress_sign (X := A) hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq z

/-- **The second-order extension for a separated set that is not contained in a line**:
Stewart's theorem `secondOrder_extension`. -/
theorem secondOrderExtension_of_separated {A : Finset ℝ²}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hcol : ¬ Collinear ℝ (A : Set ℝ²)) :
    SecondOrderExtension A := fun v hU hT =>
  E99.SecondOrder.secondOrder_extension (X := A) hsep hcol v hU hT

/-- A contact-minimal minimizer is separated. -/
theorem separated {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun x hx y hy hxy => hA.1.2.1.1 x hx y hy hxy

/-- A contact-minimal minimizer with at least three points is not contained in a line. -/
theorem not_collinear {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    ¬ Collinear ℝ (A : Set ℝ²) := fun h =>
  skeleton_not_collinear hA hn (h.subset (Finset.coe_subset.2 (skeleton_subset A)))

/-- The stress sign for a contact-minimal minimizer with at least three points. -/
theorem stressSign {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    StressSign A := stressSign_of_separated (separated hA) (not_collinear hA hn)

/-- The second-order extension for a contact-minimal minimizer with at least three points. -/
theorem secondOrderExtension {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    SecondOrderExtension A :=
  secondOrderExtension_of_separated (separated hA) (not_collinear hA hn)

/-- **H8** (field `rowCount`) **for the skeleton of a contact-minimal minimizer with at least
three points, from an equilibrium stress in pointwise form that is positive on the unit pairs.**
The hypothesis `HasUnitPositiveStress A` is not derived in this file. -/
theorem skeleton_rowCount_of_unitPositiveStress {n : ℕ} {A : Finset ℝ²}
    (hA : IsContactMinimal n A) (hn : 3 ≤ n) (hstress : HasUnitPositiveStress A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 := by
  obtain ⟨lam, mu, hlam0, hmu0, hlams, hmus, hlam1, hmuD, hlampos, heq⟩ := hstress
  exact skeleton_rowCount_of_stress_aux hA (stressSign hA hn) (secondOrderExtension hA hn)
    lam mu hlam0 hmu0 hlams hmus hlam1 hmuD hlampos heq

/-- **H8** (field `rowCount`) **for the skeleton of a contact-minimal minimizer with at least
three points, from a strict equilibrium stress in pointwise form.** The hypothesis
`HasPointwiseStress A` is not derived in this file. -/
theorem skeleton_rowCount_of_pointwiseStress {n : ℕ} {A : Finset ℝ²}
    (hA : IsContactMinimal n A) (hn : 3 ≤ n) (hstress : HasPointwiseStress A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 :=
  skeleton_rowCount_of_unitPositiveStress hA hn
    (hasUnitPositiveStress_of_hasPointwiseStress hstress)

/-- **The skeleton of a contact-minimal minimizer with at least three points has the hypotheses
of Theorem E**, given H3 (`density`) and an equilibrium stress in pointwise form that is
positive on the unit pairs. Neither of the two is derived in this file. -/
theorem skeleton_ehyp_of_unitPositiveStress {n : ℕ} {A : Finset ℝ²}
    (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hstress : HasUnitPositiveStress A) : Erdos99.EHyp (skeleton A) :=
  skeleton_ehyp hA hn hdensity (skeleton_rowCount_of_unitPositiveStress hA hn hstress)

/-- **The skeleton of a contact-minimal minimizer with at least three points has the hypotheses
of Theorem E**, given H3 (`density`) and a strict equilibrium stress in pointwise form. Neither
of the two is derived in this file. -/
theorem skeleton_ehyp_of_pointwiseStress {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hstress : HasPointwiseStress A) : Erdos99.EHyp (skeleton A) :=
  skeleton_ehyp hA hn hdensity (skeleton_rowCount_of_pointwiseStress hA hn hstress)

end E99.SkeletonGlue
