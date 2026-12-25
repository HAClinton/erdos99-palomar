/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
/-
This file contains declarations and passages of
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean and Erdos99Proof/Core03.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: the declarations toC, isHV_toC and contactRel and the middle part of the proof of
exists_release are taken from the source and adapted to the namespace and the names of this
file; all other text of this file is new.
-/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib
public import SkeletonChain.SkeletonRelease

@[expose] public section

/-
# Erdős Problem 99: the skeleton of a contact-minimal minimizer and the hypotheses of Theorem E

Written by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

This file uses `Interface.lean` (experiment E-26), `ContactMinimal.lean`
(E-12), `StrictStress.lean` (E-19) and `SkeletonRelease.lean` (N. Stewart's release
lemma, cut out by E-27) and does not compile alone. Check:
  oma_local_check.py assemble Joined.lean Interface.lean ContactMinimal.lean \
      StrictStress.lean SkeletonRelease.lean SkeletonEHyp.lean
  oma_local_check.py lemmas Joined.lean
The result of this check is recorded in the project note README-skeleton and the project log E-27.

The declarations `toC`, `isHV_toC` and `contactRel` and the middle part of the proof of
`exists_release` are taken from Naveen Stewart's Lean development Erdos-99-Partial (commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0, files Erdos99Proof/Core01.lean
and Erdos99Proof/Core03.lean); each place says so.

`A` is a contact-minimal triangle-free minimizer (`E99.ContactMinimal.IsContactMinimal n A`).
The skeleton of `A` is the set of points of `A` with a unit neighbour in `A`; for such an `A`
it is also the set of points in a unit pair or in a diametral pair (`skeleton_eq_filter_contact`).
The aim is `Erdos99.EHyp (skeleton A)`, the hypotheses H1 to H8 of Theorem E
(the project log E-03, section 2), field by field. Sources of the proofs: the project log E-02, section 5, and
the project log E-05, section 3.

Main declarations (namespace `E99.Skeleton`):

* `skeleton A`, `freePoints A`, `mem_skeleton`, `mem_freePoints`,
  `card_skeleton_add_card_freePoints`, `skeleton_skeleton`.
* `mem_skeleton_of_dist_eq_one`, `mem_skeleton_of_dist_eq_diam`: both points of a unit pair of
  `A`, and both points of a diametral pair of `A`, lie in the skeleton.
  `dist_ne_diam_of_mem_freePoints`: a free point lies in no diametral pair.
* `diam_skeleton`, `ehyp_diam_skeleton`: the skeleton has the diameter of `A`.
* `unitPairs_skeleton`, `diamPairs_skeleton`, `unitEdges_skeleton`, `diamPairs_edges_skeleton`:
  the unit pairs and the diametral pairs of the skeleton are those of `A` (ordered pairs as
  counted in `ContactMinimal.lean`, unordered pairs as in `Interface.lean`).
* `skeleton_isSeparated` (H1, field `separated`), `skeleton_noUnitTriangle` (H2, field
  `noUnitTriangle`).
* `mem_extremePoints_of_dist_eq_diam` (E2 of the project log E-02): an endpoint of a diametral pair of
  a finite set is an extreme point of its convex hull. `exists_support_of_mem_frontier`: a
  point of the frontier of the convex hull of a finite set of the plane lies on a supporting
  line of the set.
* `skeleton_boundary` (H4, field `boundary`), `skeleton_not_collinear` (H4, field
  `notCollinear`; needs `3 ≤ n`), `skeleton_fan` (H5, field `fan`).
  `skeleton_fan_of_not_diam`: the fan at every skeleton point in no diametral pair.
  `mem_hullVertices_skeleton_iff`: the hull vertices of the skeleton are the points of `A` in
  a diametral pair. `one_lt_diam`: a triangle-free minimizer with `3 ≤ n` has diameter `> 1`.
* `IsGap A δ`, `exists_isGap`: the gap `δ` of the project log E-05, Theorem 1. `locking` (Theorem 1,
  the locking principle): a map that moves every point of `A` by less than `δ / 4` gives a
  feasible configuration if and only if it keeps the length of every unit pair and of every
  diametral pair. `locking_addendum`: such a feasible configuration has exactly the unit pairs
  and the diametral pairs of `A`, the diameter of `A`, and is contact-minimal.
  `isContactMinimal_image`.
* `not_straight` (the project log E-05, Lemma 5, second part; needs `3 ≤ n`): at a skeleton point the
  directions to the unit neighbours and from the diametral partners do not all lie on one
  line. `not_straight_aux` is its second case.
* `skeleton_connected` (H6, field `connected`; C5 of the project log E-02): the unit graph of the
  skeleton is connected. It uses `exists_release` (S6 of the project log E-02: the release direction
  of a set whose unit graph is not connected, from `E99.Release.exists_release_C`) and
  `no_separated_diameters` (two diametral pairs are not separated by a line; the form of E4 of
  the project log E-02 that the proof needs).
* `pinned_locking` (C6a of the project log E-02): a velocity that is zero at the endpoints of the
  diametral pairs and has non-negative products on the unit pairs is zero on the skeleton.
  `skeleton_pinnedCount` (H7, field `pinnedCount`; C7 of the project log E-02).
* `skeleton_rowCount_of_rigid` (H8, field `rowCount`; C10 of the project log E-02), under the
  hypothesis `IsFirstOrderRigid A`: every first-order flex (`IsFlex`) of the bar framework on
  the unit pairs and the diametral pairs that is zero at both points of a unit pair is zero on
  the skeleton. This hypothesis is not derived in this file.
  `isFirstOrderRigid_of_trivial`: it follows from the form of the project log E-05, Theorem 4 (d).
  `gordan`: one direction of the alternative of Gordan.
* `skeleton_rowCount_of_stress` (H8, field `rowCount`), under three hypotheses that this file
  does not derive: `HasPointwiseStress A` (a strict equilibrium stress of `A` in pointwise
  form), `StressSign A` (the conclusion of N. Stewart's theorem `stress_sign` for `A`) and
  `SecondOrderExtension A` (the conclusion of his theorem `secondOrder_extension` for `A`).
  Stewart's two theorems are in SkeletonSecondOrderB.lean (with part A); they hold for
  every separated set that is not collinear. Those files are not used by this file.
  Steps: `stressForm_self_eq_zero` (a small feasible displacement is in the zero set of the
  stress form, by the locking principle), `stressForm_flex_eq_zero` (a first-order flex is in
  the radical of the stress form), `finrank_le_of_stress_map` (a count of rows with a map from
  the common kernel to the relations), `skeleton_rowCount_of_stress_aux` (the statement with
  the weights of the stress as arguments; of the two strict inequalities only `lam > 0` on
  the unit pairs is used).
  Tools: `stressForm`, `sum_stress_inner_eq_zero` (virtual work), `quarterTurn`,
  `inner_quarterTurn_identity`, `turnFunSym`, `sum_eq_two_mul_sum_sym2`, `mem_diamPairs_iff`,
  `two_mul_sum_unitEdges`, `two_mul_sum_diamPairs`.
* `skeleton_ehyp`: `Erdos99.EHyp (skeleton A)` from `IsContactMinimal n A`, `3 ≤ n` and the two
  fields that this file does not derive, `density` (H3) and `rowCount` (H8).
  `skeleton_ehyp_of_rigid`: the same with `IsFirstOrderRigid A` in place of `rowCount`.
  `skeleton_ehyp_of_stress`: the same with the three hypotheses of
  `skeleton_rowCount_of_stress` in place of `rowCount`.
-/

namespace E99.Skeleton

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.StrictStress

/- ### Part 1: the skeleton and the free points -/

/-- The skeleton of `A`: the points of `A` that have a unit neighbour in `A`. -/
noncomputable def skeleton (A : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun p => ∃ q ∈ A, dist p q = 1)

/-- The free points of `A`: the points of `A` that have no unit neighbour in `A`. -/
noncomputable def freePoints (A : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun p => ¬ ∃ q ∈ A, dist p q = 1)

lemma mem_skeleton {A : Finset ℝ²} {p : ℝ²} :
    p ∈ skeleton A ↔ p ∈ A ∧ ∃ q ∈ A, dist p q = 1 :=
  Finset.mem_filter

lemma mem_freePoints {A : Finset ℝ²} {p : ℝ²} :
    p ∈ freePoints A ↔ p ∈ A ∧ ∀ q ∈ A, dist p q ≠ 1 := by
  refine Finset.mem_filter.trans (and_congr_right fun _ => ?_)
  exact ⟨fun h q hq hpq => h ⟨q, hq, hpq⟩, fun h ⟨q, hq, hpq⟩ => h q hq hpq⟩

lemma skeleton_subset (A : Finset ℝ²) : skeleton A ⊆ A :=
  Finset.filter_subset _ _

lemma freePoints_subset (A : Finset ℝ²) : freePoints A ⊆ A :=
  Finset.filter_subset _ _

/-- A point of `A` is free if and only if it is not in the skeleton. -/
lemma mem_freePoints_iff_not_mem_skeleton {A : Finset ℝ²} {p : ℝ²} (hp : p ∈ A) :
    p ∈ freePoints A ↔ p ∉ skeleton A := by
  rw [mem_freePoints, mem_skeleton]
  exact ⟨fun h ⟨_, q, hq, hpq⟩ => h.2 q hq hpq, fun h => ⟨hp, fun q hq hpq => h ⟨hp, q, hq, hpq⟩⟩⟩

lemma card_skeleton_add_card_freePoints (A : Finset ℝ²) :
    (skeleton A).card + (freePoints A).card = A.card :=
  Finset.card_filter_add_card_filter_not _

/-- Both points of a unit pair of `A` lie in the skeleton. -/
lemma mem_skeleton_of_dist_eq_one {A : Finset ℝ²} {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A)
    (hpq : dist p q = 1) : p ∈ skeleton A ∧ q ∈ skeleton A :=
  ⟨mem_skeleton.mpr ⟨hp, q, hq, hpq⟩, mem_skeleton.mpr ⟨hq, p, hp, (dist_comm q p).trans hpq⟩⟩

/-- Every point of the skeleton has a unit neighbour in the skeleton. -/
lemma exists_unit_neighbour_of_mem_skeleton {A : Finset ℝ²} {p : ℝ²} (hp : p ∈ skeleton A) :
    ∃ q ∈ skeleton A, dist p q = 1 := by
  obtain ⟨hpA, q, hq, hpq⟩ := mem_skeleton.mp hp
  exact ⟨q, (mem_skeleton_of_dist_eq_one hpA hq hpq).2, hpq⟩

/-- The skeleton of the skeleton is the skeleton. -/
lemma skeleton_skeleton (A : Finset ℝ²) : skeleton (skeleton A) = skeleton A := by
  refine Finset.Subset.antisymm (skeleton_subset _) fun p hp => ?_
  exact mem_skeleton.mpr ⟨hp, exists_unit_neighbour_of_mem_skeleton hp⟩

/-- A finite nonempty set of the plane contains two points at distance `diam`. -/
lemma exists_dist_eq_diam {A : Finset ℝ²} (hA : A.Nonempty) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) := by
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun w : ℝ² × ℝ² => dist w.1 w.2)
    (hA.product hA)
  obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
  refine ⟨z.1, hz1, z.2, hz2, le_antisymm
    (dist_le_diam_of_mem A.finite_toSet.isBounded hz1 hz2) ?_⟩
  refine diam_le_of_forall_dist_le dist_nonneg fun x hx y hy => ?_
  exact hmax (x, y) (Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩)

/-- Both points of a diametral pair of a contact-minimal minimizer lie in the skeleton
(by the second choice: `E99.StrictStress.exists_unit_neighbour_of_diam_pair`). -/
theorem mem_skeleton_of_dist_eq_diam {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = diam (A : Set ℝ²)) :
    p ∈ skeleton A ∧ q ∈ skeleton A :=
  ⟨mem_skeleton.mpr ⟨hp, exists_unit_neighbour_of_diam_pair hA hp hq hpq⟩,
    mem_skeleton.mpr ⟨hq, exists_unit_neighbour_of_diam_pair hA hq hp ((dist_comm q p).trans hpq)⟩⟩

/-- A free point of a contact-minimal minimizer lies in no diametral pair. -/
theorem dist_ne_diam_of_mem_freePoints {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    {p q : ℝ²} (hp : p ∈ freePoints A) (hq : q ∈ A) : dist p q ≠ diam (A : Set ℝ²) := by
  intro hpq
  have hpA := freePoints_subset A hp
  exact (mem_freePoints_iff_not_mem_skeleton hpA).mp hp (mem_skeleton_of_dist_eq_diam hA hpA hq hpq).1

/-- The skeleton of a contact-minimal minimizer is the set of points that lie in a unit pair or
in a diametral pair (the definition of the skeleton in the project log E-05). -/
theorem skeleton_eq_filter_contact {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    skeleton A = A.filter (fun p => ∃ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set ℝ²)) := by
  ext p
  rw [mem_skeleton, Finset.mem_filter]
  refine and_congr_right fun hp => ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, Or.inl h⟩, ?_⟩
  rintro ⟨q, hq, h | h⟩
  · exact ⟨q, hq, h⟩
  · exact exists_unit_neighbour_of_diam_pair hA hp hq h

/-- The skeleton of a contact-minimal minimizer has the diameter of the whole set. -/
theorem diam_skeleton {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    diam (skeleton A : Set ℝ²) = diam (A : Set ℝ²) := by
  refine le_antisymm
    (diam_mono (Finset.coe_subset.mpr (skeleton_subset A)) A.finite_toSet.isBounded) ?_
  obtain ⟨p0, hp0, -⟩ := hA.1.2.1.2
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_dist_eq_diam ⟨p0, hp0⟩
  obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_diam hA hp hq hpq
  rw [← hpq]
  exact dist_le_diam_of_mem (skeleton A).finite_toSet.isBounded hpS hqS

/-- The ordered unit pairs of the skeleton are those of `A`. -/
lemma unitPairs_skeleton (A : Finset ℝ²) : unitPairs (skeleton A) = unitPairs A := by
  unfold unitPairs
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨skeleton_subset A h1, skeleton_subset A h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨mem_skeleton_of_dist_eq_one h1 h2 h3, h3⟩

/-- The ordered diametral pairs of the skeleton of a contact-minimal minimizer are those of
`A`. -/
theorem diamPairs_skeleton {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    diamPairs (skeleton A) = diamPairs A := by
  unfold diamPairs
  rw [diam_skeleton hA]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨skeleton_subset A h1, skeleton_subset A h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨mem_skeleton_of_dist_eq_diam hA h1 h2 h3, h3⟩

/- ### Part 2: H1 and H2 for the skeleton, in the vocabulary of `Erdos99.EHyp` -/

/-- **H1** (field `separated`). -/
theorem skeleton_isSeparated {n : ℕ} {A : Finset ℝ²} (hA : TriangleFreeMinimizer n A) :
    Erdos99.IsSeparated (skeleton A) := fun x hx y hy hxy =>
  hA.2.1.1 x (skeleton_subset A hx) y (skeleton_subset A hy) hxy

/-- **H2** (field `noUnitTriangle`). -/
theorem skeleton_noUnitTriangle {n : ℕ} {A : Finset ℝ²} (hA : TriangleFreeMinimizer n A) :
    ¬ Erdos99.HasUnitTriangle (skeleton A) := by
  rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩
  exact hA.2.2.2 ⟨a, skeleton_subset A ha, b, skeleton_subset A hb, c, skeleton_subset A hc,
    hab, hbc, hac⟩

/-- `Erdos99.diam` of the skeleton is the diameter of `A`. -/
theorem ehyp_diam_skeleton {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    Erdos99.diam (skeleton A) = diam (A : Set ℝ²) :=
  diam_skeleton hA

/-- The unit pairs (as unordered pairs) of the skeleton are those of `A`. -/
theorem unitEdges_skeleton (A : Finset ℝ²) :
    Erdos99.unitEdges (skeleton A) = Erdos99.unitEdges A := by
  ext e
  simp only [Erdos99.unitEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨z, ⟨⟨skeleton_subset A h1, skeleton_subset A h2⟩, h3⟩, rfl⟩
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨z, ⟨mem_skeleton_of_dist_eq_one h1 h2 h3, h3⟩, rfl⟩

/-- The diametral pairs (as unordered pairs) of the skeleton of a contact-minimal minimizer are
those of `A`. -/
theorem diamPairs_edges_skeleton {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    Erdos99.diamPairs (skeleton A) = Erdos99.diamPairs A := by
  have hd : Erdos99.diam (skeleton A) = Erdos99.diam A := diam_skeleton hA
  ext e
  simp only [Erdos99.diamPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product, hd]
  constructor
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨z, ⟨⟨skeleton_subset A h1, skeleton_subset A h2⟩, h3, h4⟩, rfl⟩
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨z, ⟨mem_skeleton_of_dist_eq_diam hA h1 h2 h4, h3, h4⟩, rfl⟩

/- ### Part 3: H4 (not collinear, boundary) and H5 (interior fan) -/

lemma mem_hullVertices {X : Finset ℝ²} {x : ℝ²} :
    x ∈ Erdos99.hullVertices X ↔
      x ∈ X ∧ x ∈ extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) := by
  simp only [Erdos99.hullVertices, Finset.mem_filter]

/-- **E2.** An endpoint of a diametral pair of a finite set of the plane is an extreme point of
the convex hull of the set. -/
lemma mem_extremePoints_of_dist_eq_diam {X : Finset ℝ²} {a b : ℝ²} (ha : a ∈ X) (hb : b ∈ X)
    (hab : dist a b = diam (X : Set ℝ²)) (hne : a ≠ b) :
    a ∈ extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) := by
  have hD : diam (X : Set ℝ²) ≠ 0 := by
    rw [← hab]
    exact (dist_pos.mpr hne).ne'
  have hsub : convexHull ℝ (X : Set ℝ²) ⊆ closedBall b (diam (X : Set ℝ²)) := by
    refine convexHull_min (fun x hx => ?_) (convex_closedBall b _)
    exact mem_closedBall.mpr
      (dist_le_diam_of_mem X.finite_toSet.isBounded hx (Finset.mem_coe.mpr hb))
  have hmem : a ∈ convexHull ℝ (X : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.mpr ha)
  refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ hx => ?_⟩
  by_contra h1
  have h12 : x₁ ≠ x₂ := by
    rintro rfl
    rw [openSegment_same, Set.mem_singleton_iff] at hx
    exact h1 hx.symm
  have hint := (strictConvex_closedBall ℝ b (diam (X : Set ℝ²))).openSegment_subset
    (hsub hx₁) (hsub hx₂) h12 hx
  rw [interior_closedBall b hD, mem_ball, hab] at hint
  exact lt_irrefl _ hint

/-- A point of the frontier of the convex hull of a finite set `X` of the plane lies on a
supporting line of `X`: there is `w ≠ 0` with `⟪y - x, w⟫ ≤ 0` for every point `y` of `X`. -/
lemma exists_support_of_mem_frontier {X : Finset ℝ²} {x : ℝ²}
    (hx : x ∈ frontier (convexHull ℝ (X : Set ℝ²))) :
    ∃ w : ℝ², w ≠ 0 ∧ ∀ y ∈ X, ⟪y - x, w⟫_ℝ ≤ 0 := by
  have hxi : x ∉ interior (convexHull ℝ (X : Set ℝ²)) := hx.2
  have hxh : x ∈ convexHull ℝ (X : Set ℝ²) := by
    have h := hx.1
    rwa [(X.finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq] at h
  by_cases hint : (interior (convexHull ℝ (X : Set ℝ²))).Nonempty
  · obtain ⟨f, hf0, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point
      (convex_convexHull ℝ (X : Set ℝ²)) hxi hint
    obtain ⟨g, hg⟩ : ∃ g : ℝ², ∀ z : ℝ², ⟪g, z⟫_ℝ = f z :=
      ⟨(InnerProductSpace.toDual ℝ ℝ²).symm f, fun z =>
        InnerProductSpace.toDual_symm_apply⟩
    refine ⟨g, fun h0 => hf0 ?_, fun y hy => ?_⟩
    · ext z
      rw [← hg z, h0, inner_zero_left]
      rfl
    · have h1 := hf y (subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))
      rw [real_inner_comm, inner_sub_right, hg, hg]
      linarith
  · have hspan : affineSpan ℝ (X : Set ℝ²) ≠ ⊤ := fun h =>
      hint (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr h)
    have hxs : x ∈ affineSpan ℝ (X : Set ℝ²) := convexHull_subset_affineSpan _ hxh
    have hdir : (affineSpan ℝ (X : Set ℝ²)).direction ≠ ⊤ := fun h =>
      hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxs⟩).mp h)
    have hperp : (affineSpan ℝ (X : Set ℝ²)).directionᗮ ≠ ⊥ := fun h =>
      hdir (Submodule.orthogonal_eq_bot_iff.mp h)
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hperp
    refine ⟨w, hw0, fun y hy => le_of_eq ?_⟩
    have hmem : y - x ∈ (affineSpan ℝ (X : Set ℝ²)).direction :=
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (Finset.mem_coe.mpr hy)) hxs
    exact Submodule.inner_right_of_mem_orthogonal hmem hw

/-- C4 of the project log E-02 for the skeleton: a point `x` of the skeleton that lies in no diametral
pair has, for every `w ≠ 0`, a unit neighbour `y` in the skeleton with `⟪y - x, w⟫ > 0`. -/
theorem skeleton_fan_of_not_diam {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) {x : ℝ²}
    (hx : x ∈ skeleton A) (hxd : ∀ q ∈ A, dist x q ≠ diam (A : Set ℝ²)) (w : ℝ²) (hw : w ≠ 0) :
    ∃ y ∈ skeleton A, dist x y = 1 ∧ 0 < ⟪y - x, w⟫_ℝ := by
  obtain ⟨hxA, hxu⟩ := mem_skeleton.mp hx
  obtain ⟨q, hq, hxq, hpos⟩ := unit_neighbours_not_in_half_plane hA hxA hxd hxu w hw
  exact ⟨q, (mem_skeleton_of_dist_eq_one hxA hq hxq).2, hxq, hpos⟩

/-- **H4, second half** (field `boundary`): every point of the skeleton on the frontier of the
convex hull of the skeleton is an endpoint of a diametral pair of the skeleton (C3 of
the project log E-02). -/
theorem skeleton_boundary {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∀ x ∈ skeleton A, x ∈ frontier (convexHull ℝ ((skeleton A : Finset ℝ²) : Set ℝ²)) →
      ∃ y ∈ skeleton A, dist x y = Erdos99.diam (skeleton A) := by
  intro x hx hfr
  rw [ehyp_diam_skeleton hA]
  by_contra hno
  have hxd : ∀ q ∈ A, dist x q ≠ diam (A : Set ℝ²) := fun q hq h =>
    hno ⟨q, (mem_skeleton_of_dist_eq_diam hA (skeleton_subset A hx) hq h).2, h⟩
  obtain ⟨w, hw, hsupp⟩ := exists_support_of_mem_frontier hfr
  obtain ⟨y, hy, -, hpos⟩ := skeleton_fan_of_not_diam hA hx hxd w hw
  exact absurd (hsupp y hy) (not_le.mpr hpos)

/-- A point of `A` in a diametral pair of `A` is a hull vertex of the skeleton (E2). -/
theorem mem_hullVertices_skeleton_of_dist_eq_diam {n : ℕ} {A : Finset ℝ²}
    (hA : IsContactMinimal n A) {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : dist x y = diam (A : Set ℝ²)) : x ∈ Erdos99.hullVertices (skeleton A) := by
  obtain ⟨hxS, hyS⟩ := mem_skeleton_of_dist_eq_diam hA hx hy hxy
  have hne : x ≠ y := by
    rintro rfl
    have h1 := one_le_diam hA.1.2.1
    rw [dist_self] at hxy
    linarith
  exact mem_hullVertices.mpr ⟨hxS, mem_extremePoints_of_dist_eq_diam hxS hyS
    (hxy.trans (diam_skeleton hA).symm) hne⟩

/-- The hull vertices of the skeleton are the points of `A` that lie in a diametral pair. -/
theorem mem_hullVertices_skeleton_iff {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    {x : ℝ²} : x ∈ Erdos99.hullVertices (skeleton A) ↔
      x ∈ A ∧ ∃ y ∈ A, dist x y = diam (A : Set ℝ²) := by
  constructor
  · intro hx
    obtain ⟨hxS, hext⟩ := mem_hullVertices.mp hx
    have hfr : x ∈ frontier (convexHull ℝ ((skeleton A : Finset ℝ²) : Set ℝ²)) :=
      ⟨subset_closure hext.1, fun hi =>
        Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hext⟩
    obtain ⟨y, hy, hxy⟩ := skeleton_boundary hA x hxS hfr
    exact ⟨skeleton_subset A hxS, y, skeleton_subset A hy, hxy.trans (ehyp_diam_skeleton hA)⟩
  · rintro ⟨hx, y, hy, hxy⟩
    exact mem_hullVertices_skeleton_of_dist_eq_diam hA hx hy hxy

/-- **H5** (field `fan`): if a point `x` of the skeleton is not a hull vertex of the skeleton,
then for every `ν ≠ 0` some unit neighbour `y` of `x` in the skeleton has `⟪y - x, ν⟫ > 0`. -/
theorem skeleton_fan {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∀ x ∈ skeleton A, x ∉ Erdos99.hullVertices (skeleton A) → ∀ ν : ℝ², ν ≠ 0 →
      ∃ y ∈ skeleton A, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν := by
  intro x hx hxv ν hν
  exact skeleton_fan_of_not_diam hA hx (fun q hq h => hxv
    (mem_hullVertices_skeleton_of_dist_eq_diam hA (skeleton_subset A hx) hq h)) ν hν

/-- A triangle-free minimizer with at least three points has diameter greater than `1`. -/
lemma one_lt_diam {n : ℕ} {A : Finset ℝ²} (hA : TriangleFreeMinimizer n A) (hn : 3 ≤ n) :
    1 < diam (A : Set ℝ²) := by
  refine lt_of_le_of_ne (one_le_diam hA.2.1) fun hD => ?_
  obtain ⟨p, hp, q, hq, hpq⟩ := hA.2.1.2
  have hcard : ({p, q} : Finset ℝ²).card < A.card := by
    have h2 := Finset.card_le_two (a := p) (b := q)
    have h3 := hA.1
    omega
  obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hzp : p ≠ z := fun h => hzn (by simp [h])
  have hzq : q ≠ z := fun h => hzn (by simp [h])
  have hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b = 1 := fun a ha b hb hab =>
    le_antisymm (hD ▸ dist_le_diam_of_mem A.finite_toSet.isBounded ha hb)
      (hA.2.1.1 a ha b hb hab)
  exact hA.2.2.2 ⟨p, hp, q, hq, z, hz, hpq, hd q hq z hz hzq, hd p hp z hz hzp⟩

/-- **H4, first half** (field `notCollinear`), for `n ≥ 3`: the skeleton of a contact-minimal
minimizer with at least three points is not contained in a line. (For `n = 2` the set is one
unit pair, which is its own skeleton.) -/
theorem skeleton_not_collinear {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hn : 3 ≤ n) : ¬ Collinear ℝ ((skeleton A : Finset ℝ²) : Set ℝ²) := by
  intro hcol
  have hD := one_lt_diam hA.1 hn
  have hdiam : ∀ x ∈ skeleton A, ∃ y ∈ skeleton A, dist x y = diam (A : Set ℝ²) := by
    intro x hx
    by_contra hno
    have hxd : ∀ q ∈ A, dist x q ≠ diam (A : Set ℝ²) := fun q hq h =>
      hno ⟨q, (mem_skeleton_of_dist_eq_diam hA (skeleton_subset A hx) hq h).2, h⟩
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr hx)).mp hcol
    by_cases hv0 : v = 0
    · obtain ⟨y, hy, hxy⟩ := exists_unit_neighbour_of_mem_skeleton hx
      obtain ⟨r, hr⟩ := hv y (Finset.mem_coe.mpr hy)
      rw [hr, hv0, smul_zero, zero_vadd, dist_self] at hxy
      exact zero_ne_one hxy
    · obtain ⟨w, hw, hperp⟩ := exists_perp hv0
      obtain ⟨y, hy, -, hpos⟩ := skeleton_fan_of_not_diam hA hx hxd w hw
      obtain ⟨r, hr⟩ := hv y (Finset.mem_coe.mpr hy)
      rw [hr, vadd_eq_add, add_sub_cancel_right, real_inner_smul_left, hperp, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  have hthree : ∀ a ∈ skeleton A, ∀ b ∈ skeleton A, ∀ c ∈ skeleton A, a ≠ b → b ≠ c →
      Wbtw ℝ a b c → False := by
    intro a ha b hb c hc hab hbc hw
    obtain ⟨y, hy, hby⟩ := hdiam b hb
    have hs : Sbtw ℝ a b c := ⟨hw, hab.symm, hbc⟩
    have hlt := hs.dist_lt_max_dist y
    have h1 : dist a y ≤ diam (A : Set ℝ²) :=
      dist_le_diam_of_mem A.finite_toSet.isBounded (skeleton_subset A ha) (skeleton_subset A hy)
    have h2 : dist c y ≤ diam (A : Set ℝ²) :=
      dist_le_diam_of_mem A.finite_toSet.isBounded (skeleton_subset A hc) (skeleton_subset A hy)
    rw [hby] at hlt
    exact absurd hlt (not_lt.mpr (max_le h1 h2))
  obtain ⟨p, hp, q, hq, hpq⟩ := hA.1.2.1.2
  obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_one hp hq hpq
  obtain ⟨y, hy, hpy⟩ := hdiam p hpS
  have hpq' : p ≠ q := by
    rintro rfl
    rw [dist_self] at hpq
    exact zero_ne_one hpq
  have hpy' : p ≠ y := by
    rintro rfl
    rw [dist_self] at hpy
    linarith
  have hqy : q ≠ y := by
    rintro rfl
    rw [hpq] at hpy
    linarith
  have hcol3 : Collinear ℝ ({p, q, y} : Set ℝ²) := hcol.subset (by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact hpS
    · exact hqS
    · exact hy)
  rcases hcol3.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact hthree p hpS q hqS y hy hpq' hqy h
  · exact hthree q hqS y hy p hpS hqy hpy'.symm h
  · exact hthree y hy p hpS q hqS hpy'.symm hpq' h

/- ### Part 4: the locking principle (the project log E-05, Theorem 1) and no straight points (Lemma 5) -/

/-- `δ` is a gap of `A`: `δ > 0`, every pair of distinct points of `A` that is not a unit pair
has distance at least `1 + δ`, and every pair of distinct points that is not a diametral pair
has distance at most `diam A - δ`. (The number `δ` of the project log E-05, Theorem 1, is the largest
gap.) -/
def IsGap (A : Finset ℝ²) (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≠ 1 → 1 + δ ≤ dist p q) ∧
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≠ diam (A : Set ℝ²) →
      dist p q + δ ≤ diam (A : Set ℝ²)

lemma exists_pos_le_of_forall_pos (F : Finset ℝ) (h : ∀ x ∈ F, 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ F, δ ≤ x := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  · exact ⟨F.min' hne, h _ (F.min'_mem hne), fun x hx => F.min'_le x hx⟩

/-- A finite 1-separated set has a gap. -/
lemma exists_isGap {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ∃ δ : ℝ, IsGap A δ := by
  classical
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_of_forall_pos
    (((A ×ˢ A).filter (fun z : ℝ² × ℝ² => z.1 ≠ z.2 ∧ dist z.1 z.2 ≠ 1)).image
        (fun z => dist z.1 z.2 - 1) ∪
      ((A ×ˢ A).filter (fun z : ℝ² × ℝ² => dist z.1 z.2 ≠ diam (A : Set ℝ²))).image
        (fun z => diam (A : Set ℝ²) - dist z.1 z.2)) (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hzA, hne, h1⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzA
        exact sub_pos.mpr (lt_of_le_of_ne (hsep z.1 hz1 z.2 hz2 hne) (Ne.symm h1))
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hzA, h1⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzA
        exact sub_pos.mpr (lt_of_le_of_ne (dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_coe.mpr hz1) (Finset.mem_coe.mpr hz2)) h1))
  refine ⟨δ, hδ, fun p hp q hq hne h1 => ?_, fun p hp q hq _ h1 => ?_⟩
  · have h := hle (dist p q - 1) (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne, h1⟩, rfl⟩))
    linarith
  · have h := hle (diam (A : Set ℝ²) - dist p q) (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, rfl⟩))
    linarith

/-- A map that moves every point of `A` by less than `δ / 4` changes every distance between
points of `A` by less than `δ / 2`. -/
lemma abs_dist_sub_dist_lt {A : Finset ℝ²} {δ : ℝ} {f : ℝ² → ℝ²}
    (hf : ∀ p ∈ A, dist (f p) p < δ / 4) {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) :
    |dist (f p) (f q) - dist p q| < δ / 2 := by
  have h1 := hf p hp
  have h2 := hf q hq
  have h3 : dist (f p) (f q) ≤ dist (f p) p + dist p q + dist q (f q) := dist_triangle4 _ _ _ _
  have h4 : dist p q ≤ dist p (f p) + dist (f p) (f q) + dist (f q) q := dist_triangle4 _ _ _ _
  rw [dist_comm q (f q)] at h3
  rw [dist_comm p (f p)] at h4
  rw [abs_lt]
  constructor <;> linarith

lemma IsGap.one_lt_dist {A : Finset ℝ²} {δ : ℝ} (hδ : IsGap A δ) {f : ℝ² → ℝ²}
    (hf : ∀ p ∈ A, dist (f p) p < δ / 4) {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q)
    (h1 : dist p q ≠ 1) : 1 < dist (f p) (f q) := by
  have h := abs_lt.mp (abs_dist_sub_dist_lt hf hp hq)
  have h2 := hδ.2.1 p hp q hq hne h1
  have h3 := hδ.1
  linarith [h.1]

lemma IsGap.dist_lt_diam {A : Finset ℝ²} {δ : ℝ} (hδ : IsGap A δ) {f : ℝ² → ℝ²}
    (hf : ∀ p ∈ A, dist (f p) p < δ / 4) {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q)
    (h1 : dist p q ≠ diam (A : Set ℝ²)) : dist (f p) (f q) < diam (A : Set ℝ²) := by
  have h := abs_lt.mp (abs_dist_sub_dist_lt hf hp hq)
  have h2 := hδ.2.2 p hp q hq hne h1
  have h3 := hδ.1
  linarith [h.2]

/-- A map that moves every point by less than a quarter of a gap creates no unit pair. -/
lemma IsGap.dist_eq_one_imp {A : Finset ℝ²} {δ : ℝ} (hδ : IsGap A δ) {f : ℝ² → ℝ²}
    (hf : ∀ p ∈ A, dist (f p) p < δ / 4) :
    ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1 := by
  intro p hp q hq h
  by_contra h1
  by_cases hne : p = q
  · rw [hne, dist_self] at h
    exact zero_ne_one h
  · exact absurd h (hδ.one_lt_dist hf hp hq hne h1).ne'

/-- A map that moves every point by less than a quarter of a gap creates no diametral pair. -/
lemma IsGap.dist_eq_diam_imp {A : Finset ℝ²} {δ : ℝ} (hδ : IsGap A δ)
    (hD : 0 < diam (A : Set ℝ²)) {f : ℝ² → ℝ²} (hf : ∀ p ∈ A, dist (f p) p < δ / 4) :
    ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set ℝ²) → dist p q = diam (A : Set ℝ²) := by
  intro p hp q hq h
  by_contra h1
  by_cases hne : p = q
  · rw [hne, dist_self] at h
    exact hD.ne h
  · exact absurd h (hδ.dist_lt_diam hf hp hq hne h1).ne

/-- A map as in `E99.ContactMinimal.TriangleFreeMinimizer.image` sends a contact-minimal
minimizer to a contact-minimal minimizer with the same numbers of unit pairs and of diametral
pairs. -/
theorem isContactMinimal_image {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (f : ℝ² → ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set ℝ²) →
      dist p q = diam (A : Set ℝ²)) :
    IsContactMinimal n (A.image f) ∧ unitPairs (A.image f) = unitPairs A ∧
      diamPairs (A.image f) = diamPairs A := by
  obtain ⟨hB, -, hU, -, hDp, -⟩ := hA.1.image f hsep hunit hle hdiam
  have hU' : unitPairs (A.image f) = unitPairs A := le_antisymm hU (hA.2 _ hB).1
  have hD' : diamPairs (A.image f) = diamPairs A := le_antisymm hDp ((hA.2 _ hB).2 hU')
  refine ⟨⟨hB, fun B hBB => ?_⟩, hU', hD'⟩
  rw [hU', hD']
  exact hA.2 B hBB

/-- **The locking principle** (the project log E-05, Theorem 1). Let `A` be contact-minimal, `δ` a gap
of `A` and `f` a map that moves every point of `A` by less than `δ / 4`. Then the image
configuration is feasible (all distances between different points at least `1`, all distances
at most `diam A`) if and only if `f` keeps the length of every unit pair and of every diametral
pair of `A`. -/
theorem locking {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) {δ : ℝ} (hδ : IsGap A δ)
    (f : ℝ² → ℝ²) (hf : ∀ p ∈ A, dist (f p) p < δ / 4) :
    ((∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q)) ∧
        ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²)) ↔
      ((∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1) ∧
        ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
          dist (f p) (f q) = diam (A : Set ℝ²)) := by
  have hD : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  constructor
  · rintro ⟨hsep, hle⟩
    exact hA.contacts_preserved f hsep (hδ.dist_eq_one_imp hf) hle (hδ.dist_eq_diam_imp hD hf)
  · rintro ⟨hu, hd⟩
    refine ⟨fun p hp q hq hne => ?_, fun p hp q hq => ?_⟩
    · by_cases h1 : dist p q = 1
      · exact (hu p hp q hq h1).ge
      · exact (hδ.one_lt_dist hf hp hq hne h1).le
    · by_cases hne : p = q
      · rw [hne, dist_self]
        exact hD.le
      · by_cases h1 : dist p q = diam (A : Set ℝ²)
        · exact (hd p hp q hq h1).le
        · exact (hδ.dist_lt_diam hf hp hq hne h1).le

/-- The addendum of the locking principle: a feasible configuration within a quarter of a gap
of a contact-minimal `A` has exactly the unit pairs and the diametral pairs of `A`, has the
diameter of `A`, and is contact-minimal. -/
theorem locking_addendum {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) {δ : ℝ}
    (hδ : IsGap A δ) (f : ℝ² → ℝ²) (hf : ∀ p ∈ A, dist (f p) p < δ / 4)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²)) :
    (∀ p ∈ A, ∀ q ∈ A, (dist (f p) (f q) = 1 ↔ dist p q = 1)) ∧
      (∀ p ∈ A, ∀ q ∈ A,
        (dist (f p) (f q) = diam (A : Set ℝ²) ↔ dist p q = diam (A : Set ℝ²))) ∧
      diam ((A.image f : Finset ℝ²) : Set ℝ²) = diam (A : Set ℝ²) ∧
      IsContactMinimal n (A.image f) := by
  have hD : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  have hunit := hδ.dist_eq_one_imp hf
  have hdiam := hδ.dist_eq_diam_imp hD hf
  obtain ⟨hu, hd⟩ := hA.contacts_preserved f hsep hunit hle hdiam
  exact ⟨fun p hp q hq => ⟨hunit p hp q hq, hu p hp q hq⟩,
    fun p hp q hq => ⟨hdiam p hp q hq, hd p hp q hq⟩,
    (hA.1.image f hsep hunit hle hdiam).2.1,
    (isContactMinimal_image hA f hsep hunit hle hdiam).1⟩

/-- The squared norm of a combination of two orthogonal vectors. -/
lemma norm_sq_smul_add_smul {w e : ℝ²} (hperp : ⟪e, w⟫_ℝ = 0) (α β : ℝ) :
    ‖α • w + β • e‖ ^ 2 = α ^ 2 * ‖w‖ ^ 2 + β ^ 2 * ‖e‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, hperp, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- The second case of Lemma 5 of the project log E-05: a point `p` with a diametral partner
`q = p - D • u`, `u` a unit vector, such that all unit neighbours and all diametral partners of
`p` lie on the line through `p` with direction `u`. The proof moves `p` alone to
`p + s • w - (s ^ 2 / 2) • u` for a unit vector `w` orthogonal to `u` and a small `s > 0`. -/
lemma not_straight_aux {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hD : 1 < diam (A : Set ℝ²)) {p u : ℝ²} (hp : p ∈ A) (hu : ‖u‖ = 1)
    (hq : p - diam (A : Set ℝ²) • u ∈ A)
    (hunit : ∀ c ∈ A, dist p c = 1 → ∃ t : ℝ, c - p = t • u)
    (hdiam : ∀ q' ∈ A, dist p q' = diam (A : Set ℝ²) → ∃ t : ℝ, p - q' = t • u) : False := by
  classical
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, diam (A : Set ℝ²) = D := ⟨_, rfl⟩
  rw [hDdef] at hD hq hdiam
  have hDpos : 0 < D := by linarith
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hu
    exact zero_ne_one hu
  have hbound : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := fun x hx y hy =>
    hDdef ▸ dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hx)
      (Finset.mem_coe.mpr hy)
  have hpq : dist p (p - D • u) = D := by
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_pos hDpos]
  -- the only unit neighbour of `p` is `p - u`
  have hc : ∀ c ∈ A, dist p c = 1 → c = p - u := by
    intro c hcA hpc
    obtain ⟨t, ht⟩ := hunit c hcA hpc
    have h1 : |t| = 1 := by
      rw [dist_comm, dist_eq_norm, ht, norm_smul, hu, mul_one, Real.norm_eq_abs] at hpc
      exact hpc
    have h2 : c - (p - D • u) = (t + D) • u := by
      rw [add_smul, ← ht]
      abel
    have h3 := hbound c hcA _ hq
    rw [dist_eq_norm, h2, norm_smul, hu, mul_one, Real.norm_eq_abs] at h3
    have h4 : t ≤ 0 := by
      have := (abs_le.mp h3).2
      linarith
    have h5 : t = -1 := by
      rw [abs_of_nonpos h4] at h1
      linarith
    rw [h5, neg_smul, one_smul] at ht
    rw [sub_eq_add_neg, ← ht]
    abel
  -- the only diametral partner of `p` is `p - D • u`
  have hq' : ∀ q' ∈ A, dist p q' = D → q' = p - D • u := by
    intro q' hq'A hpq'
    obtain ⟨t, ht⟩ := hdiam q' hq'A hpq'
    have h1 : |t| = D := by
      rw [dist_eq_norm, ht, norm_smul, hu, mul_one, Real.norm_eq_abs] at hpq'
      exact hpq'
    have h2 : (p - D • u) - q' = (t - D) • u := by
      rw [sub_smul, ← ht]
      abel
    have h3 := hbound _ hq q' hq'A
    rw [dist_eq_norm, h2, norm_smul, hu, mul_one, Real.norm_eq_abs] at h3
    have h4 : 0 ≤ t := by
      have := (abs_le.mp h3).1
      linarith
    have h5 : t = D := by
      rw [abs_of_nonneg h4] at h1
      exact h1
    rw [h5] at ht
    rw [← ht]
    abel
  -- `p` has a unit neighbour, which is `p - u`
  obtain ⟨c, hcA, hpc⟩ := exists_unit_neighbour_of_diam_pair hA hp hq (hpq.trans hDdef.symm)
  have hcu : p - u ∈ A := hc c hcA hpc ▸ hcA
  have hpcu : dist p (p - u) = 1 := hc c hcA hpc ▸ hpc
  -- a unit vector orthogonal to `u`
  obtain ⟨w0, hw0, hperp0⟩ := exists_perp hu0
  obtain ⟨w, hwn, hperp⟩ : ∃ w : ℝ², ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 := by
    refine ⟨‖w0‖⁻¹ • w0, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    · rw [real_inner_smul_right, hperp0, mul_zero]
  -- a gap and a small step
  obtain ⟨δ, hδ⟩ := exists_isGap (fun x hx y hy hne => hA.1.2.1.1 x hx y hy hne)
  have hδ0 := hδ.1
  obtain ⟨s, hs0, hs1, hs2, hs3⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ D - 1 ∧ s ≤ δ / 8 :=
    ⟨min (min 1 (D - 1)) (δ / 8), lt_min (lt_min one_pos (by linarith)) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hss : s ^ 2 ≤ s := by nlinarith
  obtain ⟨p', hp'⟩ : ∃ p' : ℝ², p' = p + (s • w + (-(s ^ 2 / 2)) • u) := ⟨_, rfl⟩
  have hd1 : ‖p' - p‖ ^ 2 = s ^ 2 + s ^ 4 / 4 := by
    have h : p' - p = s • w + (-(s ^ 2 / 2)) • u := by
      rw [hp', add_sub_cancel_left]
    rw [h, norm_sq_smul_add_smul hperp, hwn, hu]
    ring
  have hd2 : ‖p' - (p - u)‖ ^ 2 = 1 + s ^ 4 / 4 := by
    have h : p' - (p - u) = s • w + (1 - s ^ 2 / 2) • u := by
      rw [hp', sub_smul, one_smul, neg_smul]
      abel
    rw [h, norm_sq_smul_add_smul hperp, hwn, hu]
    ring
  have hd3 : ‖p' - (p - D • u)‖ ^ 2 = D ^ 2 - s ^ 2 * (D - 1) + s ^ 4 / 4 := by
    have h : p' - (p - D • u) = s • w + (D - s ^ 2 / 2) • u := by
      rw [hp', sub_smul, neg_smul]
      abel
    rw [h, norm_sq_smul_add_smul hperp, hwn, hu]
    ring
  have hs4 : 0 < s ^ 4 := pow_pos hs0 4
  have hnear : dist p' p < δ / 4 := by
    rw [dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) (by linarith)).mp ?_
    rw [hd1]
    have h1 : s ^ 4 ≤ s ^ 2 := by nlinarith
    have h2 : s ^ 2 ≤ (δ / 8) ^ 2 := pow_le_pow_left₀ hs0.le hs3 2
    nlinarith
  have hfar : 1 < dist p' (p - u) := by
    rw [dist_eq_norm]
    refine (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp ?_
    rw [hd2]
    linarith
  have hin : dist p' (p - D • u) ≤ D := by
    rw [dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) hDpos.le).mp ?_
    rw [hd3]
    have h1 : 0 ≤ s ^ 2 * ((D - 1) - s ^ 2 / 4) := mul_nonneg (sq_nonneg s) (by nlinarith)
    nlinarith
  -- the map that moves `p` alone
  have hf : ∀ x ∈ A, dist ((fun x : ℝ² => if x = p then p' else x) x) x < δ / 4 := by
    intro x _
    by_cases hx : x = p
    · simp only [hx, if_true]
      exact hnear
    · simp only [hx, if_false, dist_self]
      linarith
  have hfp : (fun x : ℝ² => if x = p then p' else x) p = p' := if_pos rfl
  have hfx : ∀ x : ℝ², x ≠ p → (fun x : ℝ² => if x = p then p' else x) x = x :=
    fun x hx => if_neg hx
  have hne1 : ∀ y : ℝ², dist p y = 1 → y ≠ p := by
    rintro y hy rfl
    rw [dist_self] at hy
    exact zero_ne_one hy
  have hneD : ∀ y : ℝ², dist p y = D → y ≠ p := by
    rintro y hy rfl
    rw [dist_self] at hy
    exact hDpos.ne hy
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      1 ≤ dist ((fun x : ℝ² => if x = p then p' else x) x)
        ((fun x : ℝ² => if x = p then p' else x) y) := by
    intro x hx y hy hxy
    by_cases h1 : dist x y = 1
    · by_cases hxp : x = p
      · rw [hxp] at h1
        have hy' := hc y hy h1
        rw [hxp, hfp, hfx y (hne1 y h1), hy']
        exact hfar.le
      · by_cases hyp : y = p
        · rw [hyp, dist_comm] at h1
          have hx' := hc x hx h1
          rw [hyp, hfp, hfx x hxp, hx', dist_comm]
          exact hfar.le
        · rw [hfx x hxp, hfx y hyp, h1]
    · exact (hδ.one_lt_dist hf hx hy hxy h1).le
  have hle : ∀ x ∈ A, ∀ y ∈ A,
      dist ((fun x : ℝ² => if x = p then p' else x) x)
        ((fun x : ℝ² => if x = p then p' else x) y) ≤ diam (A : Set ℝ²) := by
    intro x hx y hy
    rw [hDdef]
    by_cases hxy : x = y
    · rw [hxy, dist_self]
      exact hDpos.le
    · by_cases h1 : dist x y = D
      · by_cases hxp : x = p
        · rw [hxp] at h1
          have hy' := hq' y hy h1
          rw [hxp, hfp, hfx y (hneD y h1), hy']
          exact hin
        · by_cases hyp : y = p
          · rw [hyp, dist_comm] at h1
            have hx' := hq' x hx h1
            rw [hyp, hfp, hfx x hxp, hx', dist_comm]
            exact hin
          · rw [hfx x hxp, hfx y hyp, h1]
      · exact (hDdef ▸ hδ.dist_lt_diam hf hx hy hxy (hDdef ▸ h1)).le
  have hkeep := (hA.contacts_preserved _ hsep (hδ.dist_eq_one_imp hf) hle
    (hδ.dist_eq_diam_imp (hDdef ▸ hDpos) hf)).1 p hp (p - u) hcu hpcu
  rw [if_pos rfl, if_neg (hne1 _ hpcu)] at hkeep
  exact absurd hkeep hfar.ne'

/-- **Lemma 5 of the project log E-05, second part** (no straight points), for `n ≥ 3`: at a point `p`
of the skeleton of a contact-minimal minimizer the drawn directions, that is `c - p` for the
unit neighbours `c` of `p` and `p - q` for the diametral partners `q` of `p`, do not all lie on
one line `ℝ • u`. (The first part, every skeleton point has a unit neighbour, is
`E99.StrictStress.exists_unit_neighbour_of_diam_pair` and `skeleton_eq_filter_contact`.) -/
theorem not_straight {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    {p : ℝ²} (hp : p ∈ skeleton A) (u : ℝ²)
    (hunit : ∀ c ∈ A, dist p c = 1 → ∃ r : ℝ, c - p = r • u)
    (hdiam : ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → ∃ r : ℝ, p - q = r • u) : False := by
  have hD := one_lt_diam hA.1 hn
  have hDpos : 0 < diam (A : Set ℝ²) := by linarith
  obtain ⟨hpA, c, hc, hpc⟩ := mem_skeleton.mp hp
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hunit c hc hpc
    rw [smul_zero, sub_eq_zero] at hr
    rw [hr, dist_self] at hpc
    exact zero_ne_one hpc
  by_cases hpd : ∃ q ∈ A, dist p q = diam (A : Set ℝ²)
  · obtain ⟨q, hq, hpq⟩ := hpd
    obtain ⟨ρ, hρ⟩ := hdiam q hq hpq
    have hnorm : ‖p - q‖ = diam (A : Set ℝ²) := by
      rw [← dist_eq_norm]
      exact hpq
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hρ
      rw [hρ, norm_zero] at hnorm
      linarith
    have hu : u = ρ⁻¹ • (p - q) := by
      rw [hρ, smul_smul, inv_mul_cancel₀ hρ0, one_smul]
    have hscal : ∀ r : ℝ, r • u =
        (r * ρ⁻¹ * diam (A : Set ℝ²)) • ((diam (A : Set ℝ²))⁻¹ • (p - q)) := by
      intro r
      rw [hu, smul_smul, smul_smul, mul_assoc (r * ρ⁻¹), mul_inv_cancel₀ hDpos.ne', mul_one]
    refine not_straight_aux hA hD (p := p) (u := (diam (A : Set ℝ²))⁻¹ • (p - q)) hpA ?_ ?_ ?_ ?_
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hDpos, hnorm,
        inv_mul_cancel₀ hDpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hDpos.ne', one_smul, sub_sub_cancel]
      exact hq
    · intro c' hc' hpc'
      obtain ⟨r, hr⟩ := hunit c' hc' hpc'
      exact ⟨_, hr.trans (hscal r)⟩
    · intro q' hq' hpq'
      obtain ⟨r, hr⟩ := hdiam q' hq' hpq'
      exact ⟨_, hr.trans (hscal r)⟩
  · have hpd' : ∀ q ∈ A, dist p q ≠ diam (A : Set ℝ²) := fun q hq h => hpd ⟨q, hq, h⟩
    obtain ⟨w, hw, hperp⟩ := exists_perp hu0
    obtain ⟨b, hb, hpb, hpos⟩ :=
      unit_neighbours_not_in_half_plane hA hpA hpd' ⟨c, hc, hpc⟩ w hw
    obtain ⟨r, hr⟩ := hunit b hb hpb
    rw [hr, real_inner_smul_left, hperp, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/- ### Part 5: the unit graph of the skeleton is connected (the project log E-02, C5; field `connected`) -/

/-- The inner product of the plane in coordinates. -/
lemma inner_eq_coord (x y : ℝ²) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- The identity of Lagrange in the plane. -/
lemma inner_mul_inner_sub (x y u c : ℝ²) :
    ⟪x, u⟫_ℝ * ⟪y, c⟫_ℝ - ⟪y, u⟫_ℝ * ⟪x, c⟫_ℝ =
      (x 0 * y 1 - x 1 * y 0) * (u 0 * c 1 - u 1 * c 0) := by
  rw [inner_eq_coord, inner_eq_coord, inner_eq_coord, inner_eq_coord]
  ring

/-- If `dist x y = D`, `dist z y ≤ D` and `z ≠ x`, then `⟪z - x, y - x⟫ > 0`. -/
lemma inner_pos_of_dist_le {x y z : ℝ²} {D : ℝ} (hxy : dist x y = D) (hzy : dist z y ≤ D)
    (hzx : z ≠ x) : 0 < ⟪z - x, y - x⟫_ℝ := by
  have h1 : ‖z - y‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * ⟪z - x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
  have h2 : ‖z - y‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y x, hxy]
    exact pow_le_pow_left₀ dist_nonneg hzy 2
  have h3 : 0 < ‖z - x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx)) 2
  linarith

/-- **Two diametral pairs are not separated by a line.** Let `dist a a' = dist b b' = D` and let
the four distances between `{a, a'}` and `{b, b'}` be at most `D`. Then no linear function is
smaller at `a` and at `a'` than at `b` and at `b'`. This is the form in which E4 of the project log E-02
(Lemma 3.1 of the project log E-05: two diametral segments intersect) is used in the proof of C5. -/
theorem no_separated_diameters {a a' b b' c : ℝ²} {D : ℝ}
    (haa : dist a a' = D) (hbb : dist b b' = D)
    (h1 : dist a b ≤ D) (h2 : dist a b' ≤ D) (h3 : dist a' b ≤ D) (h4 : dist a' b' ≤ D)
    (c1 : ⟪a - b, c⟫_ℝ < 0) (c2 : ⟪a - b', c⟫_ℝ < 0) (c3 : ⟪a' - b, c⟫_ℝ < 0)
    (c4 : ⟪a' - b', c⟫_ℝ < 0) : False := by
  have hne : ∀ {x y : ℝ²}, ⟪x - y, c⟫_ℝ < 0 → y ≠ x := by
    rintro x y h rfl
    rw [sub_self, inner_zero_left] at h
    exact lt_irrefl 0 h
  have hneg : ∀ x y : ℝ², ⟪y - x, c⟫_ℝ = -⟪x - y, c⟫_ℝ := by
    intro x y
    rw [← inner_neg_left, neg_sub]
  -- the four vectors from `a, a'` to `b, b'` have a positive product with `c`
  have d1 : 0 < ⟪b - a, c⟫_ℝ := by
    rw [hneg]
    linarith
  have d2 : 0 < ⟪b' - a, c⟫_ℝ := by
    rw [hneg]
    linarith
  have d3 : 0 < ⟪b - a', c⟫_ℝ := by
    rw [hneg]
    linarith
  have d4 : 0 < ⟪b' - a', c⟫_ℝ := by
    rw [hneg]
    linarith
  -- their products with `a' - a`
  have u1 : 0 < ⟪b - a, a' - a⟫_ℝ :=
    inner_pos_of_dist_le haa (by rw [dist_comm]; exact h3) (hne c1)
  have u2 : 0 < ⟪b' - a, a' - a⟫_ℝ :=
    inner_pos_of_dist_le haa (by rw [dist_comm]; exact h4) (hne c2)
  have u3 : ⟪b - a', a' - a⟫_ℝ < 0 := by
    have h := inner_pos_of_dist_le (x := a') (y := a) (z := b) (D := D)
      (by rw [dist_comm]; exact haa)
      (by rw [dist_comm]; exact h1) (hne c3)
    rw [← neg_sub a' a, inner_neg_right] at h
    linarith
  have u4 : ⟪b' - a', a' - a⟫_ℝ < 0 := by
    have h := inner_pos_of_dist_le (x := a') (y := a) (z := b') (D := D)
      (by rw [dist_comm]; exact haa)
      (by rw [dist_comm]; exact h2) (hne c4)
    rw [← neg_sub a' a, inner_neg_right] at h
    linarith
  -- their products with `b' - b`
  have w1 : ⟪b - a, b' - b⟫_ℝ < 0 := by
    have h := inner_pos_of_dist_le (x := b) (y := b') (z := a) hbb h2 (hne c1).symm
    rw [← neg_sub b a, inner_neg_left] at h
    linarith
  have w3 : ⟪b - a', b' - b⟫_ℝ < 0 := by
    have h := inner_pos_of_dist_le (x := b) (y := b') (z := a') hbb h4 (hne c3).symm
    rw [← neg_sub b a', inner_neg_left] at h
    linarith
  have w2 : 0 < ⟪b' - a, b' - b⟫_ℝ := by
    have h := inner_pos_of_dist_le (x := b') (y := b) (z := a) (D := D)
      (by rw [dist_comm]; exact hbb)
      h1 (hne c2).symm
    rw [← neg_sub b' a, ← neg_sub b' b, inner_neg_neg] at h
    exact h
  have w4 : 0 < ⟪b' - a', b' - b⟫_ℝ := by
    have h := inner_pos_of_dist_le (x := b') (y := b) (z := a') (D := D)
      (by rw [dist_comm]; exact hbb)
      h3 (hne c4).symm
    rw [← neg_sub b' a', ← neg_sub b' b, inner_neg_neg] at h
    exact h
  -- four products of two determinants are positive
  have hP1 : 0 < ((b - a) 0 * (b' - a') 1 - (b - a) 1 * (b' - a') 0) *
      ((a' - a) 0 * c 1 - (a' - a) 1 * c 0) := by
    rw [← inner_mul_inner_sub]
    nlinarith [mul_pos u1 d4, mul_pos (neg_pos.mpr u4) d1]
  have hP2 : 0 < ((b' - a) 0 * (b - a') 1 - (b' - a) 1 * (b - a') 0) *
      ((a' - a) 0 * c 1 - (a' - a) 1 * c 0) := by
    rw [← inner_mul_inner_sub]
    nlinarith [mul_pos u2 d3, mul_pos (neg_pos.mpr u3) d2]
  have hQ1 : 0 < ((b' - a') 0 * (b - a) 1 - (b' - a') 1 * (b - a) 0) *
      ((b' - b) 0 * c 1 - (b' - b) 1 * c 0) := by
    rw [← inner_mul_inner_sub]
    nlinarith [mul_pos w4 d1, mul_pos (neg_pos.mpr w1) d4]
  have hQ2 : 0 < ((b' - a) 0 * (b - a') 1 - (b' - a) 1 * (b - a') 0) *
      ((b' - b) 0 * c 1 - (b' - b) 1 * c 0) := by
    rw [← inner_mul_inner_sub]
    nlinarith [mul_pos w2 d3, mul_pos (neg_pos.mpr w3) d2]
  -- and the product of the first and the fourth is minus the product of the second and the third
  have key := mul_pos hP1 hQ2
  have key' := mul_pos hP2 hQ1
  nlinarith [key, key']

/-- The plane as the complex numbers. (N. Stewart, `toC`, Erdos99Proof/Core01.lean.) -/
noncomputable def toC : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- A hull vertex of `X` gives an extreme point of the convex hull of the image of `X` in the
complex numbers. (N. Stewart, `isHV_toC`, Erdos99Proof/Core03.lean.) -/
lemma isHV_toC {X : Finset ℝ²} {x : ℝ²} (hx : x ∈ Erdos99.hullVertices X) :
    E99.Release.IsHV (X.image toC) (toC x) := by
  have hxe := (mem_hullVertices.mp hx).2
  have h1 : toC x ∈ toC '' extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) := ⟨x, hxe, rfl⟩
  have e : toC '' convexHull ℝ (X : Set ℝ²) = convexHull ℝ (toC '' (X : Set ℝ²)) :=
    LinearMap.image_convexHull toC.toLinearEquiv.toLinearMap _
  rw [image_extremePoints, e] at h1
  rw [E99.Release.IsHV, Finset.coe_image]
  exact h1

/-- Two complex numbers are related if they are equal or are the images of two points of `X`
joined by a path in the unit graph of `X`. (N. Stewart, `contactRel`,
Erdos99Proof/Core03.lean.) -/
def contactRel (X : Finset ℝ²) (z w : ℂ) : Prop :=
  z = w ∨ ∃ (hp : toC.symm z ∈ X) (hq : toC.symm w ∈ X),
    (Erdos99.contactGraph X).Reachable ⟨toC.symm z, hp⟩ ⟨toC.symm w, hq⟩

/-- **S6 of the project log E-02** (release direction). Let `X` be a non-empty finite set of the plane
with all distances between distinct points at least `1` whose unit graph is not connected. Then
there are a non-empty subset `T` of `X` closed under unit adjacency, a point of `X` outside `T`
and a vector `c ≠ 0` such that `⟪p - q, c⟫ < 0` for all hull vertices `p ∈ T` and `q ∉ T` of
`X`. This is `E99.Release.exists_release_C` (N. Stewart) carried from the complex numbers to
the plane; the proof follows the first part of the proof of his
`contactGraph_connected_of_optimal` (Erdos99Proof/Core03.lean). -/
theorem exists_release {X : Finset ℝ²} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hne : X.Nonempty) (hcon : ¬ (Erdos99.contactGraph X).Connected) :
    ∃ T : Finset ℝ², T ⊆ X ∧ (∀ p ∈ T, ∀ q ∈ X, dist p q = 1 → q ∈ T) ∧ T.Nonempty ∧
      (∃ q ∈ X, q ∉ T) ∧ ∃ c : ℝ², c ≠ 0 ∧
        ∀ p ∈ T, ∀ q ∈ X, q ∉ T → p ∈ Erdos99.hullVertices X → q ∈ Erdos99.hullVertices X →
          ⟪p - q, c⟫_ℝ < 0 := by
  classical
  have hpre : ¬ (Erdos99.contactGraph X).Preconnected := fun h =>
    hcon ((SimpleGraph.connected_iff _).mpr ⟨h, ⟨⟨hne.choose, hne.choose_spec⟩⟩⟩)
  obtain ⟨u0, v0, hnr⟩ : ∃ u0 v0 : X, ¬ (Erdos99.contactGraph X).Reachable u0 v0 := by
    by_contra h
    exact hpre fun u v => by_contra fun hr => h ⟨u, v, hr⟩
  set Y := X.image toC with hYdef
  have hYmem : ∀ z, z ∈ Y ↔ toC.symm z ∈ X := by
    intro z
    rw [hYdef, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨_, h, by simp⟩
  have hsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    have hne' : toC.symm x ≠ toC.symm y := fun h => hxy (toC.symm.injective h)
    have h := hX _ ((hYmem x).1 hx) _ ((hYmem y).1 hy) hne'
    rwa [LinearIsometryEquiv.dist_map] at h
  set R := contactRel X with hR
  have hRr : ∀ z, R z z := fun z => Or.inl rfl
  have hRs : ∀ z w, R z w → R w z := by
    rintro z w (rfl | ⟨hp, hq, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hq, hp, h.symm⟩
  have hRt : ∀ z w v, R z w → R w v → R z v := by
    rintro z w v (rfl | ⟨hp, hq, h⟩) h2
    · exact h2
    rcases h2 with rfl | ⟨hq', hr, h'⟩
    · exact Or.inr ⟨hp, hq, h⟩
    · exact Or.inr ⟨hp, hr, h.trans h'⟩
  have hpath : ∀ x ∈ Y, ∀ y ∈ Y, R x y → ∃ P' : List ℂ, (∀ z ∈ x :: P', z ∈ Y ∧ R x z) ∧
      (x :: P').getLast (by simp) = y ∧ (x :: P').IsChain (fun a b => dist a b = 1) := by
    rintro x hx y hy (rfl | ⟨hp, hq, ⟨w⟩⟩)
    · exact ⟨[], fun z hz => by
        simp only [List.mem_singleton] at hz
        subst hz
        exact ⟨hx, hRr _⟩, rfl, List.isChain_singleton _⟩
    set f : X → ℂ := fun v => toC v.1 with hf
    have hfx : f ⟨toC.symm x, hp⟩ = x := by simp [hf]
    have hfy : f ⟨toC.symm y, hq⟩ = y := by simp [hf]
    have hsupp : w.support.map f = x :: w.support.tail.map f := by
      conv_lhs => rw [← w.cons_tail_support]
      rw [List.map_cons, hfx]
    refine ⟨w.support.tail.map f, ?_, ?_, ?_⟩
    · intro z hz
      rw [← hsupp, List.mem_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      refine ⟨(hYmem _).2 (by simp [hf]), Or.inr ⟨hp, by simp [hf], ?_⟩⟩
      have hr := (w.takeUntil v hv).reachable
      convert hr using 2
      simp [hf]
    · have : (w.support.map f).getLast (by simp) = y := by
        rw [List.getLast_map, w.getLast_support, hfy]
      simp only [hsupp] at this
      exact this
    · rw [← hsupp, List.isChain_map]
      refine w.isChain_adj_support.imp fun a b hab => ?_
      have : dist (a : ℝ²) b = 1 := hab
      simpa [hf, LinearIsometryEquiv.dist_map] using this
  have hdis : ∃ x ∈ Y, ∃ y ∈ Y, ¬ R x y := by
    refine ⟨toC u0.1, (hYmem _).2 (by simp), toC v0.1, (hYmem _).2 (by simp), ?_⟩
    rintro (h | ⟨hp, hq, h⟩)
    · apply hnr
      have : u0 = v0 := Subtype.ext (toC.injective h)
      rw [this]
    · apply hnr
      convert h using 2 <;> simp
  obtain ⟨S, hSY, hScl, ⟨s0, hs0⟩, ⟨q0, hq0, hq0S⟩, c, hc, hcS⟩ :=
    E99.Release.exists_release_C Y hsep R hRr hRs hRt hpath hdis
  have hT : ∀ p : ℝ², p ∈ X.filter (fun p => toC p ∈ S) ↔ p ∈ X ∧ toC p ∈ S :=
    fun p => Finset.mem_filter
  refine ⟨X.filter (fun p => toC p ∈ S), Finset.filter_subset _ _, ?_, ?_, ?_, toC.symm c,
    ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨hpX, hpS⟩ := (hT p).1 hp
    refine (hT q).2 ⟨hq, hScl _ hpS _ ((hYmem _).2 (by simpa using hq))
      (Or.inr ⟨by simpa using hpX, by simpa using hq, ?_⟩)⟩
    have hadj : (Erdos99.contactGraph X).Adj ⟨p, hpX⟩ ⟨q, hq⟩ := hpq
    convert hadj.reachable using 2 <;> simp
  · exact ⟨toC.symm s0, (hT _).2 ⟨(hYmem _).1 (hSY hs0), by simpa using hs0⟩⟩
  · exact ⟨toC.symm q0, (hYmem _).1 hq0, fun h => hq0S (by simpa using ((hT _).1 h).2)⟩
  · simpa using hc
  · intro p hp q hq hqT hpH hqH
    obtain ⟨hpX, hpS⟩ := (hT p).1 hp
    have hqS : toC q ∉ S := fun h => hqT ((hT q).2 ⟨hq, h⟩)
    have := hcS _ hpS _ ((hYmem _).2 (by simpa using hq)) hqS (isHV_toC hpH) (isHV_toC hqH)
    rw [← LinearIsometryEquiv.inner_map_map toC, map_sub, LinearIsometryEquiv.apply_symm_apply,
      Complex.inner, mul_comm]
    exact this

/-- **C5 of the project log E-02, H6** (field `connected`): the unit graph of the skeleton of a
contact-minimal minimizer is connected. -/
theorem skeleton_connected {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    (Erdos99.contactGraph (skeleton A)).Connected := by
  classical
  by_contra hcon
  have hDpos : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  have hbound : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ diam (A : Set ℝ²) := fun x hx y hy =>
    dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hA.1.2.1.2
  have hne : (skeleton A).Nonempty := ⟨p₀, (mem_skeleton_of_dist_eq_one hp₀ hq₀ hpq₀).1⟩
  obtain ⟨T, hTY, hTcl, ⟨t₀, ht₀⟩, ⟨s₀, hs₀, hs₀T⟩, c, hc, hrel⟩ :=
    exists_release (skeleton_isSeparated hA.1) hne hcon
  have hTA : ∀ p ∈ T, p ∈ A := fun p hp => skeleton_subset A (hTY hp)
  -- `T` and its complement are closed under unit adjacency in `A`
  have hcl : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → (p ∈ T ↔ q ∈ T) := by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_one hp hq hpq
    exact ⟨fun h => hTcl p h q hqS hpq, fun h => hTcl q h p hpS (by rw [dist_comm]; exact hpq)⟩
  -- the velocity `c` on `T` and `0` elsewhere
  have hv := perturbation_strong hA (fun x => if x ∈ T then c else 0) (by
    intro p hp q hq hpq
    have h : (if p ∈ T then c else 0) = if q ∈ T then c else 0 := by
      by_cases hpT : p ∈ T
      · rw [if_pos hpT, if_pos ((hcl p hp q hq hpq).mp hpT)]
      · rw [if_neg hpT, if_neg (fun h => hpT ((hcl p hp q hq hpq).mpr h))]
    rw [h, sub_self, inner_zero_right]) (by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_diam hA hp hq hpq
    have hpH : p ∈ Erdos99.hullVertices (skeleton A) :=
      (mem_hullVertices_skeleton_iff hA).mpr ⟨hp, q, hq, hpq⟩
    have hqH : q ∈ Erdos99.hullVertices (skeleton A) :=
      (mem_hullVertices_skeleton_iff hA).mpr ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    by_cases hpT : p ∈ T
    · by_cases hqT : q ∈ T
      · left
        rw [if_pos hpT, if_pos hqT]
      · right
        rw [if_pos hpT, if_neg hqT, sub_zero]
        exact hrel p hpT q hqS hqT hpH hqH
    · by_cases hqT : q ∈ T
      · right
        rw [if_neg hpT, if_pos hqT, zero_sub, inner_neg_right, ← inner_neg_left, neg_sub]
        exact hrel q hqT p hpS hpT hqH hpH
      · left
        rw [if_neg hpT, if_neg hqT])
  -- no diametral pair joins `T` and its complement
  have hdcl : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → (p ∈ T ↔ q ∈ T) := by
    intro p hp q hq hpq
    have h := hv.2 p hp q hq hpq
    by_cases hpT : p ∈ T
    · by_cases hqT : q ∈ T
      · exact ⟨fun _ => hqT, fun _ => hpT⟩
      · rw [if_pos hpT, if_neg hqT] at h
        exact absurd h hc
    · by_cases hqT : q ∈ T
      · rw [if_neg hpT, if_pos hqT] at h
        exact absurd h.symm hc
      · exact ⟨fun h' => absurd h' hpT, fun h' => absurd h' hqT⟩
  -- a diametral pair inside `T`
  obtain ⟨t₁, ht₁A, ht₁⟩ := exists_unit_neighbour_of_mem_skeleton (hTY ht₀)
  have ht₀A := hTA t₀ ht₀
  obtain ⟨a, haT, a', ha'A, haa'⟩ := exists_diam_pair_of_unit_closed hA
    (S := T) (fun p hp => hTA p hp) (fun p hp q hq hpq => (hcl p (hTA p hp) q hq hpq).mp hp)
    ⟨t₀, ht₀, t₁, (hcl t₀ ht₀A t₁ (skeleton_subset A ht₁A) ht₁).mp ht₀, ht₁⟩
  have haA := hTA a haT
  have ha'T : a' ∈ T := (hdcl a haA a' ha'A haa').mp haT
  -- a diametral pair inside the complement of `T` in the skeleton
  obtain ⟨s₁, hs₁S, hs₁⟩ := exists_unit_neighbour_of_mem_skeleton hs₀
  have hs₀A := skeleton_subset A hs₀
  have hs₁A := skeleton_subset A hs₁S
  have hU : ∀ p : ℝ², p ∈ (skeleton A).filter (fun p => p ∉ T) ↔ p ∈ skeleton A ∧ p ∉ T :=
    fun p => Finset.mem_filter
  obtain ⟨b, hbU, b', hb'A, hbb'⟩ := exists_diam_pair_of_unit_closed hA
    (S := (skeleton A).filter (fun p => p ∉ T))
    (fun p hp => skeleton_subset A ((hU p).1 hp).1)
    (fun p hp q hq hpq => by
      obtain ⟨hpS, hpT⟩ := (hU p).1 hp
      have hpA := skeleton_subset A hpS
      exact (hU q).2 ⟨(mem_skeleton_of_dist_eq_one hpA hq hpq).2,
        fun h => hpT ((hcl p hpA q hq hpq).mpr h)⟩)
    ⟨s₀, (hU s₀).2 ⟨hs₀, hs₀T⟩, s₁, (hU s₁).2 ⟨hs₁S,
      fun h => hs₀T ((hcl s₀ hs₀A s₁ hs₁A hs₁).mpr h)⟩, hs₁⟩
  obtain ⟨hbS, hbT⟩ := (hU b).1 hbU
  have hbA := skeleton_subset A hbS
  have hb'T : b' ∉ T := fun h => hbT ((hdcl b hbA b' hb'A hbb').mpr h)
  have hb'S : b' ∈ skeleton A := (mem_skeleton_of_dist_eq_diam hA hbA hb'A hbb').2
  -- the four points are hull vertices of the skeleton
  have haH : a ∈ Erdos99.hullVertices (skeleton A) :=
    (mem_hullVertices_skeleton_iff hA).mpr ⟨haA, a', ha'A, haa'⟩
  have ha'H : a' ∈ Erdos99.hullVertices (skeleton A) :=
    (mem_hullVertices_skeleton_iff hA).mpr ⟨ha'A, a, haA, by rw [dist_comm]; exact haa'⟩
  have hbH : b ∈ Erdos99.hullVertices (skeleton A) :=
    (mem_hullVertices_skeleton_iff hA).mpr ⟨hbA, b', hb'A, hbb'⟩
  have hb'H : b' ∈ Erdos99.hullVertices (skeleton A) :=
    (mem_hullVertices_skeleton_iff hA).mpr ⟨hb'A, b, hbA, by rw [dist_comm]; exact hbb'⟩
  exact no_separated_diameters haa' hbb' (hbound a haA b hbA) (hbound a haA b' hb'A)
    (hbound a' ha'A b hbA) (hbound a' ha'A b' hb'A)
    (hrel a haT b hbS hbT haH hbH) (hrel a haT b' hb'S hb'T haH hb'H)
    (hrel a' ha'T b hbS hbT ha'H hbH) (hrel a' ha'T b' hb'S hb'T ha'H hb'H)

/- ### Part 6: the pinned count (the project log E-02, C6a and C7; field `pinnedCount`) -/

/-- An unordered pair `s(p, q)` is a unit edge of `X` if and only if `p` and `q` are points of
`X` at distance `1`. -/
lemma mk_mem_unitEdges {X : Finset ℝ²} {p q : ℝ²} :
    s(p, q) ∈ Erdos99.unitEdges X ↔ p ∈ X ∧ q ∈ X ∧ dist p q = 1 := by
  simp only [Erdos99.unitEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, hz⟩
    rcases Sym2.eq_iff.mp hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h2, h1, (dist_comm _ _).trans h3⟩
  · rintro ⟨hp, hq, hpq⟩
    exact ⟨(p, q), ⟨⟨hp, hq⟩, hpq⟩, rfl⟩

/-- **C6a of the project log E-02 (pinned locking).** A velocity that is zero at every endpoint of a
diametral pair and whose product is non-negative on every unit pair is zero on the skeleton. -/
theorem pinned_locking {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (v : ℝ² → ℝ²)
    (hH : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = 0)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) :
    ∀ x ∈ skeleton A, v x = 0 := by
  have hv := (perturbation_strong hA v hunit (fun p hp q hq hpq => Or.inl (by
    rw [hH p hp q hq hpq, hH q hq p hp ((dist_comm q p).trans hpq)]))).1
  obtain ⟨p₀, hp₀, -⟩ := hA.1.2.1.2
  obtain ⟨a, ha, b, hb, hab⟩ := exists_dist_eq_diam (A := A) ⟨p₀, hp₀⟩
  have haS := (mem_skeleton_of_dist_eq_diam hA ha hb hab).1
  have hconst : ∀ x y : skeleton A,
      (Erdos99.contactGraph (skeleton A)).Reachable x y → v x.1 = v y.1 := by
    rintro x y ⟨w⟩
    induction w with
    | nil => rfl
    | @cons x y z hadj _ ih =>
      have hd : dist (x : ℝ²) y = 1 := hadj
      exact (hv _ (skeleton_subset A x.2) _ (skeleton_subset A y.2) hd).trans ih
  intro x hx
  exact (hconst ⟨x, hx⟩ ⟨a, haS⟩ ((skeleton_connected hA).preconnected _ _)).trans
    (hH a ha b hb hab)

/-- The linear function `v ↦ ⟪p - q, v p - v q⟫` of an unordered pair `s(p, q)`. -/
noncomputable def edgeFunSym : Sym2 ℝ² → ((ℝ² → ℝ²) →ₗ[ℝ] ℝ) :=
  Sym2.lift ⟨fun p q => edgeFun p q, fun p q => LinearMap.ext fun v => edgeFun_swap q p v⟩

lemma edgeFunSym_mk (p q : ℝ²) (v : ℝ² → ℝ²) :
    edgeFunSym s(p, q) v = ⟪p - q, v p - v q⟫_ℝ := by
  rw [edgeFunSym, Sym2.lift_mk]
  exact edgeFun_apply p q v

/-- **C7 of the project log E-02, H7** (field `pinnedCount`). If some point of the skeleton `S` is not a
hull vertex of `S`, then `2 * (|S| - b) + 1 + m_hh ≤ m`, where `b` is the number of hull
vertices of `S`, `m` the number of unit pairs and `m_hh` the number of unit pairs that join two
hull vertices. -/
theorem skeleton_pinnedCount {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    [DecidablePred fun e : Sym2 ℝ² => ∀ x ∈ e, x ∈ Erdos99.hullVertices (skeleton A)]
    (hlt : (Erdos99.hullVertices (skeleton A)).card < (skeleton A).card) :
    2 * ((skeleton A).card - (Erdos99.hullVertices (skeleton A)).card) + 1 +
        ((Erdos99.unitEdges (skeleton A)).filter
          (fun e => ∀ x ∈ e, x ∈ Erdos99.hullVertices (skeleton A))).card ≤
      (Erdos99.unitEdges (skeleton A)).card := by
  classical
  have hHS : Erdos99.hullVertices (skeleton A) ⊆ skeleton A := fun x hx =>
    (mem_hullVertices.mp hx).1
  have hmemH : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      p ∈ Erdos99.hullVertices (skeleton A) := fun p hp q hq hpq =>
    (mem_hullVertices_skeleton_iff hA).mpr ⟨hp, q, hq, hpq⟩
  -- the skeleton points that are not hull vertices
  set I : Finset ℝ² := skeleton A \ Erdos99.hullVertices (skeleton A) with hI
  have hIcard : I.card = (skeleton A).card - (Erdos99.hullVertices (skeleton A)).card :=
    Finset.card_sdiff_of_subset hHS
  have hImem : ∀ x : ℝ², x ∈ I ↔ x ∈ skeleton A ∧ x ∉ Erdos99.hullVertices (skeleton A) :=
    fun x => Finset.mem_sdiff
  obtain ⟨x₀, hx₀⟩ : I.Nonempty := by
    rw [← Finset.card_pos, hIcard]
    omega
  -- velocities on `I`, extended by zero
  obtain ⟨L, hL1, hL0⟩ := exists_extension (ι := I) (M := ℝ²) I id
  -- the rows: the unit pairs with an endpoint in `I`
  set s : Finset (Sym2 ℝ²) := (Erdos99.unitEdges (skeleton A)).filter
    (fun e => ¬ ∀ x ∈ e, x ∈ Erdos99.hullVertices (skeleton A)) with hs
  have hrow : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      ¬ (p ∈ Erdos99.hullVertices (skeleton A) ∧ q ∈ Erdos99.hullVertices (skeleton A)) →
      s(p, q) ∈ s := by
    intro p hp q hq hpq hnot
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_one hp hq hpq
    exact Finset.mem_filter.mpr ⟨mk_mem_unitEdges.mpr ⟨hpS, hqS, hpq⟩,
      fun h => hnot ⟨h p (Sym2.mem_mk_left p q), h q (Sym2.mem_mk_right p q)⟩⟩
  -- pinned locking for the velocities on `I`
  have hlock : ∀ u : I → ℝ², (∀ e ∈ s, 0 ≤ (edgeFunSym e).comp L u) → u = 0 := by
    intro u hu
    have h0 : ∀ x ∈ skeleton A, L u x = 0 := by
      refine pinned_locking hA (L u) (fun p hp q hq hpq => ?_) (fun p hp q hq hpq => ?_)
      · exact hL0 u p fun h => ((hImem p).mp h).2 (hmemH p hp q hq hpq)
      · by_cases hpq' : p ∈ Erdos99.hullVertices (skeleton A) ∧
            q ∈ Erdos99.hullVertices (skeleton A)
        · rw [hL0 u p fun h => ((hImem p).mp h).2 hpq'.1,
            hL0 u q fun h => ((hImem q).mp h).2 hpq'.2, sub_self, inner_zero_right]
        · have h := hu _ (hrow p hp q hq hpq hpq')
          rw [LinearMap.comp_apply, edgeFunSym_mk] at h
          exact h
    funext i
    have h := h0 i.1 ((hImem i.1).mp i.2).1
    rw [hL1 u i.1 i.2] at h
    exact h
  -- a strictly positive relation between the rows
  obtain ⟨μ, hμpos, hμsum⟩ := stiemke_pointwise s (fun e => (edgeFunSym e).comp L)
    (fun u hu e _ => by rw [hlock u hu, map_zero])
  -- one row
  obtain ⟨y₀, hy₀, hxy₀⟩ := exists_unit_neighbour_of_mem_skeleton ((hImem x₀).mp hx₀).1
  have he₀ : s(x₀, y₀) ∈ s := hrow x₀ (skeleton_subset A ((hImem x₀).mp hx₀).1) y₀
    (skeleton_subset A hy₀) hxy₀ fun h => ((hImem x₀).mp hx₀).2 h.1
  have hcount := finrank_add_one_le_of_relation s (fun e => (edgeFunSym e).comp L) μ
    (0 : (I → ℝ²) →ₗ[ℝ] (Fin 0 → ℝ))
    (fun u hu _ => hlock u fun e he => (hu e he).ge) he₀ (hμpos _ he₀).ne' hμsum
  rw [finrank_fun_plane, Module.finrank_fin_fun, Nat.card_eq_fintype_card, Fintype.card_coe,
    hIcard] at hcount
  have hsplit : ((Erdos99.unitEdges (skeleton A)).filter
      (fun e => ∀ x ∈ e, x ∈ Erdos99.hullVertices (skeleton A))).card + s.card =
      (Erdos99.unitEdges (skeleton A)).card :=
    Finset.card_filter_add_card_filter_not _
  omega

/- ### Part 7: the row count from first-order rigidity (the project log E-02, C10; field `rowCount`) -/

/-- **The alternative of Gordan**, one direction. If no `v` makes all the linear functions
`a e`, `e ∈ s`, positive, then a combination of them with coefficients `c e ≥ 0` of sum `1` is
zero. -/
theorem gordan {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ) (h : ¬ ∃ v : V, ∀ e ∈ s, 0 < a e v) :
    ∃ c : ι → ℝ, (∀ e ∈ s, 0 ≤ c e) ∧ ∑ e ∈ s, c e = 1 ∧
      ∀ v : V, ∑ e ∈ s, c e * a e v = 0 := by
  obtain ⟨c, hc, hsum⟩ := farkas s
    (fun e => (a e).comp (LinearMap.fst ℝ V ℝ) - LinearMap.snd ℝ V ℝ)
    (-LinearMap.snd ℝ V ℝ) (by
      intro x hx
      by_contra hneg
      have hb : (-LinearMap.snd ℝ V ℝ) x = -x.2 := rfl
      rw [hb] at hneg
      refine h ⟨x.1, fun e he => ?_⟩
      have h1 := hx e he
      have h2 : ((a e).comp (LinearMap.fst ℝ V ℝ) - LinearMap.snd ℝ V ℝ) x = a e x.1 - x.2 :=
        rfl
      rw [h2] at h1
      linarith [not_le.mp hneg])
  have hrow : ∀ (e : ι) (x : V × ℝ),
      ((a e).comp (LinearMap.fst ℝ V ℝ) - LinearMap.snd ℝ V ℝ) x = a e x.1 - x.2 :=
    fun e x => rfl
  have hb : ∀ x : V × ℝ, (-LinearMap.snd ℝ V ℝ) x = -x.2 := fun x => rfl
  refine ⟨c, hc, ?_, fun v => ?_⟩
  · have h1 := hsum (0, 1)
    rw [hb] at h1
    have h2 : ∑ e ∈ s, c e * ((a e).comp (LinearMap.fst ℝ V ℝ) - LinearMap.snd ℝ V ℝ) (0, 1) =
        -∑ e ∈ s, c e := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hrow, map_zero]
      ring
    rw [h2] at h1
    linarith
  · have h1 := hsum (v, 0)
    rw [hb] at h1
    have h2 : ∑ e ∈ s, c e * ((a e).comp (LinearMap.fst ℝ V ℝ) - LinearMap.snd ℝ V ℝ) (v, 0) =
        ∑ e ∈ s, c e * a e v := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hrow, sub_zero]
    rw [h2] at h1
    linarith

/-- Two distinct points of `X` at distance `Erdos99.diam X` form a diametral pair of `X`. -/
lemma mk_mem_diamPairs {X : Finset ℝ²} {p q : ℝ²} (hp : p ∈ X) (hq : q ∈ X) (hne : p ≠ q)
    (hpq : dist p q = Erdos99.diam X) : s(p, q) ∈ Erdos99.diamPairs X := by
  simp only [Erdos99.diamPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact ⟨(p, q), ⟨⟨hp, hq⟩, hne, hpq⟩, rfl⟩

/-- A vector of the plane orthogonal to two orthogonal non-zero vectors is zero. -/
lemma eq_zero_of_inner_eq_zero {e w x : ℝ²} (he : e ≠ 0) (hw : w ≠ 0) (hew : ⟪e, w⟫_ℝ = 0)
    (hex : ⟪e, x⟫_ℝ = 0) (hwx : ⟪w, x⟫_ℝ = 0) : x = 0 := by
  have h1 : 0 < ⟪e, e⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr he) 2
  have h2 : 0 < ⟪w, w⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hw) 2
  rw [inner_eq_coord] at hew hex hwx h1 h2
  have hdet : (e 0 * w 1 - e 1 * w 0) ^ 2 =
      (e 0 * e 0 + e 1 * e 1) * (w 0 * w 0 + w 1 * w 1) := by
    linear_combination (-(e 0 * w 0 + e 1 * w 1)) * hew
  have hdet0 : e 0 * w 1 - e 1 * w 0 ≠ 0 := by
    intro h
    rw [h] at hdet
    nlinarith [mul_pos h1 h2]
  have hx0 : x 0 = 0 := by
    have h : (e 0 * w 1 - e 1 * w 0) * x 0 = 0 := by
      linear_combination w 1 * hex - e 1 * hwx
    exact (mul_eq_zero.mp h).resolve_left hdet0
  have hx1 : x 1 = 0 := by
    have h : (e 0 * w 1 - e 1 * w 0) * x 1 = 0 := by
      linear_combination e 0 * hwx - w 0 * hex
    exact (mul_eq_zero.mp h).resolve_left hdet0
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

/-- `v` is a first-order flex of the bar framework on the unit pairs and the diametral pairs of
`A` (the set `B(A)` of the project log E-05, section 2). -/
def IsFlex (A : Finset ℝ²) (v : ℝ² → ℝ²) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, v p - v q⟫_ℝ = 0) ∧
    ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → ⟪p - q, v p - v q⟫_ℝ = 0

/-- First-order rigidity of the skeleton, in pinned form: a first-order flex that is zero at
both points of a unit pair is zero on the skeleton. -/
def IsFirstOrderRigid (A : Finset ℝ²) : Prop :=
  ∀ v : ℝ² → ℝ², IsFlex A v → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → v a = 0 → v b = 0 →
    ∀ x ∈ skeleton A, v x = 0

/-- First-order rigidity in the form of the project log E-05, Theorem 4 (d), for flexes: if every
first-order flex is, on the skeleton, the sum of a skew-symmetric linear map and a constant,
then the skeleton is first-order rigid in the pinned form. -/
theorem isFirstOrderRigid_of_trivial {A : Finset ℝ²}
    (h : ∀ v : ℝ² → ℝ², IsFlex A v → ∃ (W : ℝ² →ₗ[ℝ] ℝ²) (c : ℝ²),
      (∀ x y : ℝ², ⟪W x, y⟫_ℝ = -⟪x, W y⟫_ℝ) ∧ ∀ x ∈ skeleton A, v x = W x + c) :
    IsFirstOrderRigid A := by
  intro v hv a ha b hb hab hva hvb x hx
  obtain ⟨W, c, hW, hvW⟩ := h v hv
  obtain ⟨haS, hbS⟩ := mem_skeleton_of_dist_eq_one ha hb hab
  have hne : a - b ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0, dist_self] at hab
    exact zero_ne_one hab
  obtain ⟨w, hw, hperp⟩ := exists_perp hne
  have hWe : W (a - b) = 0 := by
    have h1 := hvW a haS
    have h2 := hvW b hbS
    rw [hva] at h1
    rw [hvb] at h2
    have h3 : W a - W b = (W a + c) - (W b + c) := by abel
    rw [map_sub, h3, ← h1, ← h2, sub_zero]
  have hWw : W w = 0 := by
    refine eq_zero_of_inner_eq_zero hne hw hperp ?_ ?_
    · have h1 := hW (a - b) w
      rw [hWe, inner_zero_left] at h1
      linarith
    · have h1 := hW w w
      rw [real_inner_comm] at h1
      linarith
  have hWx : ∀ y : ℝ², W y = 0 := by
    intro y
    refine eq_zero_of_inner_eq_zero hne hw hperp ?_ ?_
    · have h1 := hW (a - b) y
      rw [hWe, inner_zero_left] at h1
      linarith
    · have h1 := hW w y
      rw [hWw, inner_zero_left] at h1
      linarith
  have hc : c = 0 := by
    have h1 := hvW a haS
    rw [hva, hWx a, zero_add] at h1
    exact h1.symm
  rw [hvW x hx, hWx x, hc, add_zero]

/-- **C10 of the project log E-02, H8** (field `rowCount`) **from first-order rigidity.** If the skeleton
`S` of a contact-minimal minimizer is first-order rigid, then `2 * |S| ≤ m + t + 2`, where `m`
is the number of unit pairs and `t` the number of diametral pairs. The rigidity is a hypothesis
of this theorem; it is not derived in this file. -/
theorem skeleton_rowCount_of_rigid {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hrigid : IsFirstOrderRigid A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 := by
  classical
  have hDpos : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hA.1.2.1.2
  obtain ⟨hp₀S, hq₀S⟩ := mem_skeleton_of_dist_eq_one hp₀ hq₀ hpq₀
  have hne₀ : p₀ - q₀ ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0, dist_self] at hpq₀
    exact zero_ne_one hpq₀
  obtain ⟨w, hw, hperp⟩ := exists_perp hne₀
  obtain ⟨L, hL1, -⟩ := exists_extension (ι := skeleton A) (M := ℝ²) (skeleton A) id
  -- the rows: the unit pairs, and the diametral pairs with the opposite sign
  set s : Finset (Sym2 ℝ² ⊕ Sym2 ℝ²) :=
    (Erdos99.unitEdges (skeleton A)).disjSum (Erdos99.diamPairs (skeleton A)) with hs
  set a : Sym2 ℝ² ⊕ Sym2 ℝ² → ((skeleton A → ℝ²) →ₗ[ℝ] ℝ) :=
    Sum.elim (fun e => (edgeFunSym e).comp L) (fun e => -(edgeFunSym e).comp L) with ha
  have hrowU : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → Sum.inl s(p, q) ∈ s := by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_one hp hq hpq
    exact Finset.inl_mem_disjSum.mpr (mk_mem_unitEdges.mpr ⟨hpS, hqS, hpq⟩)
  have hrowD : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → Sum.inr s(p, q) ∈ s := by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_diam hA hp hq hpq
    have hne : p ≠ q := by
      rintro rfl
      rw [dist_self] at hpq
      exact hDpos.ne hpq
    exact Finset.inr_mem_disjSum.mpr
      (mk_mem_diamPairs hpS hqS hne (hpq.trans (ehyp_diam_skeleton hA).symm))
  have haU : ∀ (p q : ℝ²) (u : skeleton A → ℝ²),
      a (Sum.inl s(p, q)) u = ⟪p - q, L u p - L u q⟫_ℝ := by
    intro p q u
    rw [ha, Sum.elim_inl, LinearMap.comp_apply, edgeFunSym_mk]
  have haD : ∀ (p q : ℝ²) (u : skeleton A → ℝ²),
      a (Sum.inr s(p, q)) u = -⟪p - q, L u p - L u q⟫_ℝ := by
    intro p q u
    rw [ha, Sum.elim_inr, LinearMap.neg_apply, LinearMap.comp_apply, edgeFunSym_mk]
  -- no velocity makes all rows positive
  have hgordan : ¬ ∃ u : skeleton A → ℝ², ∀ i ∈ s, 0 < a i u := by
    rintro ⟨u, hu⟩
    have hv := (perturbation_strong hA (L u)
      (fun p hp q hq hpq => by
        have h := hu _ (hrowU p hp q hq hpq)
        rw [haU] at h
        exact h.le)
      (fun p hp q hq hpq => Or.inr (by
        have h := hu _ (hrowD p hp q hq hpq)
        rw [haD] at h
        linarith))).1 p₀ hp₀ q₀ hq₀ hpq₀
    have h := hu _ (hrowU p₀ hp₀ q₀ hq₀ hpq₀)
    rw [haU, hv, sub_self, inner_zero_right] at h
    exact lt_irrefl 0 h
  -- so a non-zero combination of the rows is zero
  obtain ⟨c, -, hc1, hcsum⟩ := gordan s a hgordan
  obtain ⟨i₀, hi₀, hci₀⟩ : ∃ i ∈ s, c i ≠ 0 := by
    by_contra hall
    have h0 : ∑ i ∈ s, c i = 0 := Finset.sum_eq_zero fun i hi => by
      by_contra h
      exact hall ⟨i, hi, h⟩
    rw [hc1] at h0
    exact one_ne_zero h0
  -- the normalisation: the velocity of `p₀` and one coordinate of the velocity of `q₀`
  have hcount := finrank_add_one_le_of_relation s a c
    ((LinearMap.proj (⟨p₀, hp₀S⟩ : skeleton A)).prod
      ((innerₛₗ ℝ w).comp (LinearMap.proj (⟨q₀, hq₀S⟩ : skeleton A))) :
        (skeleton A → ℝ²) →ₗ[ℝ] ℝ² × ℝ) (by
    intro u hu hgu
    have hflex : IsFlex A (L u) := by
      refine ⟨fun p hp q hq hpq => ?_, fun p hp q hq hpq => ?_⟩
      · have h := hu _ (hrowU p hp q hq hpq)
        rw [haU] at h
        exact h
      · have h := hu _ (hrowD p hp q hq hpq)
        rw [haD] at h
        linarith
    have hgu1 : u ⟨p₀, hp₀S⟩ = 0 := congrArg Prod.fst hgu
    have hgu2 : ⟪w, u ⟨q₀, hq₀S⟩⟫_ℝ = 0 := congrArg Prod.snd hgu
    have hLp : L u p₀ = 0 := by
      rw [hL1 u p₀ hp₀S]
      exact hgu1
    have hLq : L u q₀ = 0 := by
      have h := hflex.1 p₀ hp₀ q₀ hq₀ hpq₀
      rw [hLp, zero_sub, inner_neg_right] at h
      refine eq_zero_of_inner_eq_zero hne₀ hw hperp (by linarith) ?_
      rw [hL1 u q₀ hq₀S]
      exact hgu2
    have h0 := hrigid (L u) hflex p₀ hp₀ q₀ hq₀ hpq₀ hLp hLq
    funext i
    have h := h0 i.1 i.2
    rw [hL1 u i.1 i.2] at h
    exact h) hi₀ hci₀ hcsum
  have h3 : Module.finrank ℝ (ℝ² × ℝ) = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  rw [finrank_fun_plane, Nat.card_eq_fintype_card, Fintype.card_coe, h3, hs,
    Finset.card_disjSum] at hcount
  omega

/- ### Part 8: the row count from a strict stress, the stress sign and the second-order extension
(field `rowCount`) -/

/-- `A` has a strict equilibrium stress in pointwise form: there are symmetric weights
`lam, mu ≥ 0` on the pairs of points, `lam x y = 0` unless `dist x y = 1`, `mu x y = 0` unless
`dist x y = diam A`, with `lam > 0` on the unit pairs of `A` and `mu > 0` on the diametral pairs
of `A`, such that at every point `x` of `A` the forces balance:
`∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)`. The first seven conditions are the
hypotheses of N. Stewart's theorem `stress_sign` for the set `A`. This file does not derive
`HasPointwiseStress A`. -/
def HasPointwiseStress (A : Finset ℝ²) : Prop :=
  ∃ lam mu : ℝ² → ℝ² → ℝ,
    (∀ x y, 0 ≤ lam x y) ∧ (∀ x y, 0 ≤ mu x y) ∧
    (∀ x y, lam x y = lam y x) ∧ (∀ x y, mu x y = mu y x) ∧
    (∀ x y, dist x y ≠ 1 → lam x y = 0) ∧
    (∀ x y, dist x y ≠ diam (A : Set ℝ²) → mu x y = 0) ∧
    (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 < lam x y) ∧
    (∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set ℝ²) → 0 < mu x y) ∧
    ∀ x ∈ A, ∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)

/-- The conclusion of N. Stewart's theorem `stress_sign` (Erdos-99-Partial, Core02.lean) for the
set `A`, word for word: for every equilibrium stress `lam, mu` of `A` and every field `z`,
`∑ mu x y * ‖z x - z y‖ ^ 2 ≤ ∑ lam x y * ‖z x - z y‖ ^ 2`. Stewart's theorem gives it for every
separated set that is not collinear. This file does not derive `StressSign A`. -/
def StressSign (A : Finset ℝ²) : Prop :=
  ∀ lam mu : ℝ² → ℝ² → ℝ, (∀ x y, 0 ≤ lam x y) → (∀ x y, 0 ≤ mu x y) →
    (∀ x y, lam x y = lam y x) → (∀ x y, mu x y = mu y x) →
    (∀ x y, dist x y ≠ 1 → lam x y = 0) →
    (∀ x y, dist x y ≠ diam (A : Set ℝ²) → mu x y = 0) →
    (∀ x ∈ A, ∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)) →
    ∀ z : ℝ² → ℝ², ∑ x ∈ A, ∑ y ∈ A, mu x y * ‖z x - z y‖ ^ 2 ≤
      ∑ x ∈ A, ∑ y ∈ A, lam x y * ‖z x - z y‖ ^ 2

/-- The conclusion of N. Stewart's theorem `secondOrder_extension` (Erdos-99-Partial,
Core02.lean) for the set `A`, word for word, with his definition `HasSecondOrderExtension`
written out: every field `v` whose products are `≥ 0` on the unit pairs and `≤ 0` on the
diametral pairs is, up to an error `M * t ^ 2`, the velocity of a family `z` of displacements
that keeps the unit pairs at distance `≥ 1` and the diametral pairs at distance `≤ diam A`.
Stewart's theorem gives it for every separated set that is not collinear. This file does not
derive `SecondOrderExtension A`. -/
def SecondOrderExtension (A : Finset ℝ²) : Prop :=
  ∀ v : ℝ² → ℝ²,
    (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ ⟪x - y, v x - v y⟫_ℝ) →
    (∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set ℝ²) → ⟪x - y, v x - v y⟫_ℝ ≤ 0) →
    ∃ M δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∃ z : ℝ² → ℝ²,
      (∀ x ∈ A, ‖z x - t • v x‖ ≤ M * t ^ 2) ∧
      (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 1 ≤ dist (x + z x) (y + z y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set ℝ²) →
        dist (x + z x) (y + z y) ≤ diam (A : Set ℝ²))

/-- A real number that is at most `C * t` for all small `t > 0` is at most `0`. -/
lemma le_zero_of_forall_small {a C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t < δ → a ≤ C * t) : a ≤ 0 := by
  by_contra hneg
  have ha : 0 < a := not_le.mp hneg
  have hC : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hC' : max C 1 ≠ 0 := hC.ne'
  have ht0 : 0 < min (δ / 2) (a / (2 * max C 1)) :=
    lt_min (half_pos hδ) (div_pos ha (mul_pos two_pos hC))
  have ht1 : min (δ / 2) (a / (2 * max C 1)) < δ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have h1 := h _ ht0 ht1
  have h2 : C * min (δ / 2) (a / (2 * max C 1)) ≤ max C 1 * min (δ / 2) (a / (2 * max C 1)) :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) ht0.le
  have h3 : max C 1 * min (δ / 2) (a / (2 * max C 1)) ≤ max C 1 * (a / (2 * max C 1)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
  have h4 : max C 1 * (a / (2 * max C 1)) = a / 2 := by
    field_simp
  linarith

/-- If `s * (2 * b) + s ^ 2 * c ≥ 0` for every real `s`, then `b = 0`. -/
lemma eq_zero_of_quadratic_nonneg {b c : ℝ} (h : ∀ s : ℝ, 0 ≤ s * (2 * b) + s ^ 2 * c) :
    b = 0 := by
  have hpos : 0 < |c| + 1 := by positivity
  have ht0 : 0 < (|c| + 1)⁻¹ := inv_pos.mpr hpos
  have ht1 : (|c| + 1)⁻¹ * (|c| + 1) = 1 := inv_mul_cancel₀ hpos.ne'
  have h1 := h (-b * (|c| + 1)⁻¹)
  have h3 : (-b * (|c| + 1)⁻¹) ^ 2 * c ≤ (-b * (|c| + 1)⁻¹) ^ 2 * |c| :=
    mul_le_mul_of_nonneg_left (le_abs_self c) (sq_nonneg _)
  have key : (-b * (|c| + 1)⁻¹) * (2 * b) + (-b * (|c| + 1)⁻¹) ^ 2 * |c| =
      -((|c| + 1)⁻¹ * b ^ 2 * (1 + (|c| + 1)⁻¹)) := by
    linear_combination (b ^ 2 * (|c| + 1)⁻¹) * ht1
  by_contra hb
  have hb2 : 0 < b ^ 2 := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb))
  have h4 : 0 < (|c| + 1)⁻¹ * b ^ 2 * (1 + (|c| + 1)⁻¹) :=
    mul_pos (mul_pos ht0 hb2) (by linarith)
  linarith

/-- The bilinear form `∑ ω x y * ⟪z x - z y, w x - w y⟫` of a weight `ω` on the ordered pairs of
points of `A`. -/
noncomputable def stressForm (A : Finset ℝ²) (ω : ℝ² → ℝ² → ℝ) (z w : ℝ² → ℝ²) : ℝ :=
  ∑ p ∈ A ×ˢ A, ω p.1 p.2 * ⟪z p.1 - z p.2, w p.1 - w p.2⟫_ℝ

lemma stressForm_add_smul (A : Finset ℝ²) (ω : ℝ² → ℝ² → ℝ) (z w : ℝ² → ℝ²) (s : ℝ) :
    stressForm A ω (z + s • w) (z + s • w) =
      stressForm A ω z z + (s * (2 * stressForm A ω z w) + s ^ 2 * stressForm A ω w w) := by
  unfold stressForm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (z + s • w) p.1 - (z + s • w) p.2 = (z p.1 - z p.2) + s • (w p.1 - w p.2) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
    abel
  rw [h1]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (z p.1 - z p.2) (w p.1 - w p.2)]
  ring

/-- A field on which a positive semidefinite stress form vanishes is in its radical. -/
lemma stressForm_eq_zero_of_nonneg {A : Finset ℝ²} {ω : ℝ² → ℝ² → ℝ}
    (hpsd : ∀ z : ℝ² → ℝ², 0 ≤ stressForm A ω z z) {z : ℝ² → ℝ²}
    (hz : stressForm A ω z z = 0) (w : ℝ² → ℝ²) : stressForm A ω z w = 0 := by
  refine eq_zero_of_quadratic_nonneg (c := stressForm A ω w w) fun s => ?_
  have h := hpsd (z + s • w)
  rw [stressForm_add_smul, hz, zero_add] at h
  exact h

/-- Virtual work: for a symmetric weight `ω` in equilibrium at every point of `A`, the sum of
`ω x y * ⟪x - y, z x - z y⟫` over the ordered pairs of `A` is zero for every field `z`. -/
lemma sum_stress_inner_eq_zero {A : Finset ℝ²} {ω : ℝ² → ℝ² → ℝ} (hsymm : ∀ x y, ω x y = ω y x)
    (heq : ∀ x ∈ A, ∑ y ∈ A, ω x y • (x - y) = 0) (z : ℝ² → ℝ²) :
    ∑ p ∈ A ×ˢ A, ω p.1 p.2 * ⟪p.1 - p.2, z p.1 - z p.2⟫_ℝ = 0 := by
  have hx : ∀ x ∈ A, ∑ y ∈ A, ω x y * ⟪x - y, z x⟫_ℝ = 0 := by
    intro x hx
    have h := congrArg (fun u : ℝ² => ⟪u, z x⟫_ℝ) (heq x hx)
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
    exact h
  have h1 : ∑ p ∈ A ×ˢ A, ω p.1 p.2 * ⟪p.1 - p.2, z p.1⟫_ℝ = 0 := by
    rw [Finset.sum_product]
    exact Finset.sum_eq_zero fun x hx' => hx x hx'
  have h2 : ∑ p ∈ A ×ˢ A, ω p.1 p.2 * ⟪p.1 - p.2, z p.2⟫_ℝ = 0 := by
    rw [Finset.sum_product_right]
    refine Finset.sum_eq_zero fun y hy => ?_
    have h := hx y hy
    have h' : ∑ x ∈ A, ω x y * ⟪x - y, z y⟫_ℝ = -∑ x ∈ A, ω y x * ⟪y - x, z y⟫_ℝ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsymm x y, ← neg_sub y x, inner_neg_left, mul_neg]
    rw [h] at h'
    rw [neg_zero] at h'
    exact h'
  have h3 : ∑ p ∈ A ×ˢ A, ω p.1 p.2 * ⟪p.1 - p.2, z p.1 - z p.2⟫_ℝ =
      ∑ p ∈ A ×ˢ A, ω p.1 p.2 * ⟪p.1 - p.2, z p.1⟫_ℝ -
        ∑ p ∈ A ×ˢ A, ω p.1 p.2 * ⟪p.1 - p.2, z p.2⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [inner_sub_right, mul_sub]
  rw [h3, h1, h2, sub_zero]

/-- A sum over a symmetric set `E` of ordered pairs of distinct elements is twice the sum over
the set `T` of the corresponding unordered pairs. -/
lemma sum_eq_two_mul_sum_sym2 {α : Type*} (E : Finset (α × α)) (T : Finset (Sym2 α))
    (hT : ∀ e : Sym2 α, e ∈ T ↔ ∃ z ∈ E, s(z.1, z.2) = e)
    (hswap : ∀ z ∈ E, z.swap ∈ E) (hne : ∀ z ∈ E, z.1 ≠ z.2) (f : Sym2 α → ℝ) :
    ∑ z ∈ E, f s(z.1, z.2) = 2 * ∑ e ∈ T, f e := by
  classical
  have hTE : T = E.image (fun z : α × α => s(z.1, z.2)) := by
    ext e
    rw [hT, Finset.mem_image]
  rw [hTE, Finset.mul_sum]
  symm
  refine Finset.sum_image' (fun z : α × α => f s(z.1, z.2)) fun z hz => ?_
  have hfilter : ∀ inst : DecidablePred fun j : α × α => s(j.1, j.2) = s(z.1, z.2),
      @Finset.filter _ (fun j : α × α => s(j.1, j.2) = s(z.1, z.2)) inst E = {z, z.swap} := by
    intro inst
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inl (Prod.ext h.1 h.2)
      · exact Or.inr (Prod.ext h.1 h.2)
    · rintro (h | h)
      · rw [h]
        exact ⟨hz, Or.inl ⟨rfl, rfl⟩⟩
      · rw [h]
        exact ⟨hswap z hz, Or.inr ⟨rfl, rfl⟩⟩
  have hzs : z ≠ z.swap := fun h => hne z hz (congrArg Prod.fst h)
  have h2 : s(z.swap.1, z.swap.2) = s(z.1, z.2) := Sym2.eq_swap
  rw [hfilter, Finset.sum_pair hzs, h2]
  ring

/-- The rotation of the plane by a right angle, as a linear map. -/
noncomputable def quarterTurn : ℝ² →ₗ[ℝ] ℝ² where
  toFun x := !₂[-x 1, x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

lemma quarterTurn_apply_zero (x : ℝ²) : quarterTurn x 0 = -x 1 := rfl

lemma quarterTurn_apply_one (x : ℝ²) : quarterTurn x 1 = x 0 := rfl

/-- An identity of Lagrange for the plane. -/
lemma inner_quarterTurn_identity (d y x : ℝ²) :
    ⟪d, d⟫_ℝ * ⟪y, quarterTurn x⟫_ℝ =
      ⟪d, y⟫_ℝ * ⟪d, quarterTurn x⟫_ℝ - ⟪d, quarterTurn y⟫_ℝ * ⟪d, x⟫_ℝ := by
  simp only [inner_eq_coord, quarterTurn_apply_zero, quarterTurn_apply_one]
  ring

/-- A vector `y` of the plane such that `y` and its rotation by a right angle are both
orthogonal to a non-zero vector is zero. -/
lemma eq_zero_of_inner_quarterTurn_eq_zero {d y : ℝ²} (hd : d ≠ 0) (h1 : ⟪d, y⟫_ℝ = 0)
    (h2 : ⟪d, quarterTurn y⟫_ℝ = 0) : y = 0 := by
  have hdd : 0 < ⟪d, d⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hd) 2
  rw [inner_eq_coord] at h1 h2 hdd
  rw [quarterTurn_apply_zero, quarterTurn_apply_one] at h2
  have hy0 : y 0 = 0 := by
    have h : (d 0 * d 0 + d 1 * d 1) * y 0 = 0 := by
      linear_combination d 0 * h1 + d 1 * h2
    exact (mul_eq_zero.mp h).resolve_left hdd.ne'
  have hy1 : y 1 = 0 := by
    have h : (d 0 * d 0 + d 1 * d 1) * y 1 = 0 := by
      linear_combination d 1 * h1 - d 0 * h2
    exact (mul_eq_zero.mp h).resolve_left hdd.ne'
  ext i
  fin_cases i
  · exact hy0
  · exact hy1

/-- The linear function `v ↦ ⟪p - q, quarterTurn (v p - v q)⟫` of an unordered pair `s(p, q)`. -/
noncomputable def turnFunSym (e : Sym2 ℝ²) : (ℝ² → ℝ²) →ₗ[ℝ] ℝ :=
  (edgeFunSym e).comp (quarterTurn.compLeft ℝ²)

lemma turnFunSym_mk (p q : ℝ²) (v : ℝ² → ℝ²) :
    turnFunSym s(p, q) v = ⟪p - q, quarterTurn (v p - v q)⟫_ℝ := by
  rw [turnFunSym, LinearMap.comp_apply, edgeFunSym_mk, map_sub quarterTurn (v p) (v q)]
  rfl

/-- An unordered pair is a diametral pair of `X` if and only if it is `s(p, q)` for two distinct
points `p`, `q` of `X` at distance `diam X`. -/
lemma mem_diamPairs_iff {X : Finset ℝ²} {e : Sym2 ℝ²} :
    e ∈ Erdos99.diamPairs X ↔ ∃ z : ℝ² × ℝ²,
      ((z.1 ∈ X ∧ z.2 ∈ X) ∧ z.1 ≠ z.2 ∧ dist z.1 z.2 = diam (X : Set ℝ²)) ∧ s(z.1, z.2) = e := by
  have h : e ∈ Erdos99.diamPairs X ↔ ∃ z : ℝ² × ℝ²,
      ((z.1 ∈ X ∧ z.2 ∈ X) ∧ z.1 ≠ z.2 ∧ dist z.1 z.2 = Erdos99.diam X) ∧ s(z.1, z.2) = e := by
    simp only [Erdos99.diamPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact h

/-- The sum over the unit pairs of `A` of `-c e * turnFunSym e f * edgeFunSym e g`, for a field
`f` that is a first-order flex on the unit pairs, is half the sum of
`lam x y * ⟪f x - f y, quarterTurn (g x) - quarterTurn (g y)⟫` over the ordered pairs. -/
lemma two_mul_sum_unitEdges {A : Finset ℝ²} {lam : ℝ² → ℝ² → ℝ} {c : Sym2 ℝ² → ℝ}
    (hc : ∀ p q, c s(p, q) = lam p q) (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0)
    {f : ℝ² → ℝ²} (hf : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, f p - f q⟫_ℝ = 0)
    (g : ℝ² → ℝ²) :
    2 * ∑ e ∈ Erdos99.unitEdges A, -c e * turnFunSym e f * edgeFunSym e g =
      ∑ z ∈ A ×ˢ A, lam z.1 z.2 *
        ⟪f z.1 - f z.2, quarterTurn (g z.1) - quarterTurn (g z.2)⟫_ℝ := by
  classical
  have hsum := sum_eq_two_mul_sum_sym2
    ((A ×ˢ A).filter (fun z : ℝ² × ℝ² => dist z.1 z.2 = 1)) (Erdos99.unitEdges A)
    (fun e => by
      simp only [Erdos99.unitEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product])
    (fun z hz => by
      obtain ⟨hzA, hz1⟩ := Finset.mem_filter.mp hz
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzA
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h2, h1⟩, (dist_comm _ _).trans hz1⟩)
    (fun z hz h => by
      have hz1 := (Finset.mem_filter.mp hz).2
      rw [h, dist_self] at hz1
      exact zero_ne_one hz1)
    (fun e => -c e * turnFunSym e f * edgeFunSym e g)
  have hfilt : ∑ z ∈ A ×ˢ A, lam z.1 z.2 *
        ⟪f z.1 - f z.2, quarterTurn (g z.1) - quarterTurn (g z.2)⟫_ℝ =
      ∑ z ∈ (A ×ˢ A).filter (fun z : ℝ² × ℝ² => dist z.1 z.2 = 1), lam z.1 z.2 *
        ⟪f z.1 - f z.2, quarterTurn (g z.1) - quarterTurn (g z.2)⟫_ℝ := by
    refine (Finset.sum_filter_of_ne fun z _ hne => ?_).symm
    by_contra h1
    exact hne (by rw [hlam1 z.1 z.2 h1, zero_mul])
  rw [← hsum, hfilt]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨hzA, hz1⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz1A, hz2A⟩ := Finset.mem_product.mp hzA
  have hid := inner_quarterTurn_identity (z.1 - z.2) (f z.1 - f z.2) (g z.1 - g z.2)
  have hdd : ⟪z.1 - z.2, z.1 - z.2⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hz1, one_pow]
  rw [hdd, hf z.1 hz1A z.2 hz2A hz1, one_mul, zero_mul, zero_sub,
    map_sub quarterTurn (g z.1) (g z.2)] at hid
  rw [hc, turnFunSym_mk, edgeFunSym_mk, hid]
  ring

/-- The sum over the diametral pairs of `A` of `c e / D ^ 2 * turnFunSym e f * edgeFunSym e g`,
for a field `f` that is a first-order flex on the diametral pairs, is minus half the sum of
`mu x y * ⟪f x - f y, quarterTurn (g x) - quarterTurn (g y)⟫` over the ordered pairs. -/
lemma two_mul_sum_diamPairs {A : Finset ℝ²} {mu : ℝ² → ℝ² → ℝ} {c : Sym2 ℝ² → ℝ}
    (hc : ∀ p q, c s(p, q) = mu p q)
    (hmuD : ∀ x y, dist x y ≠ diam (A : Set ℝ²) → mu x y = 0) (hD : 0 < diam (A : Set ℝ²))
    {f : ℝ² → ℝ²}
    (hf : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → ⟪p - q, f p - f q⟫_ℝ = 0)
    (g : ℝ² → ℝ²) :
    2 * ∑ e ∈ Erdos99.diamPairs A,
        c e / diam (A : Set ℝ²) ^ 2 * turnFunSym e f * edgeFunSym e g =
      -∑ z ∈ A ×ˢ A, mu z.1 z.2 *
        ⟪f z.1 - f z.2, quarterTurn (g z.1) - quarterTurn (g z.2)⟫_ℝ := by
  classical
  have hsum := sum_eq_two_mul_sum_sym2
    ((A ×ˢ A).filter (fun z : ℝ² × ℝ² => z.1 ≠ z.2 ∧ dist z.1 z.2 = diam (A : Set ℝ²)))
    (Erdos99.diamPairs A)
    (fun e => by
      rw [mem_diamPairs_iff]
      simp only [Finset.mem_filter, Finset.mem_product])
    (fun z hz => by
      obtain ⟨hzA, hne, hz1⟩ := Finset.mem_filter.mp hz
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzA
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, fun h => hne h.symm,
        (dist_comm _ _).trans hz1⟩)
    (fun z hz => (Finset.mem_filter.mp hz).2.1)
    (fun e => c e / diam (A : Set ℝ²) ^ 2 * turnFunSym e f * edgeFunSym e g)
  have hfilt : ∑ z ∈ A ×ˢ A, -(mu z.1 z.2 *
        ⟪f z.1 - f z.2, quarterTurn (g z.1) - quarterTurn (g z.2)⟫_ℝ) =
      ∑ z ∈ (A ×ˢ A).filter
          (fun z : ℝ² × ℝ² => z.1 ≠ z.2 ∧ dist z.1 z.2 = diam (A : Set ℝ²)),
        -(mu z.1 z.2 * ⟪f z.1 - f z.2, quarterTurn (g z.1) - quarterTurn (g z.2)⟫_ℝ) := by
    refine (Finset.sum_filter_of_ne fun z _ hne => ?_).symm
    have hmu : mu z.1 z.2 ≠ 0 := fun h => hne (by rw [h, zero_mul, neg_zero])
    have hd : dist z.1 z.2 = diam (A : Set ℝ²) := by
      by_contra h1
      exact hmu (hmuD z.1 z.2 h1)
    refine ⟨fun h => ?_, hd⟩
    rw [h, dist_self] at hd
    exact hD.ne hd
  rw [← hsum, ← Finset.sum_neg_distrib, hfilt]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨hzA, -, hz1⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz1A, hz2A⟩ := Finset.mem_product.mp hzA
  have hid := inner_quarterTurn_identity (z.1 - z.2) (f z.1 - f z.2) (g z.1 - g z.2)
  have hdd : ⟪z.1 - z.2, z.1 - z.2⟫_ℝ = diam (A : Set ℝ²) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hz1]
  rw [hdd, hf z.1 hz1A z.2 hz2A hz1, zero_mul, zero_sub,
    map_sub quarterTurn (g z.1) (g z.2)] at hid
  have hDD : diam (A : Set ℝ²) ^ 2 ≠ 0 := pow_ne_zero 2 hD.ne'
  rw [hc, turnFunSym_mk, edgeFunSym_mk, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hDD]
  linear_combination mu z.1 z.2 * hid

/-- A displacement `z` of the points of a contact-minimal `A` by less than a quarter of a gap
that keeps the unit pairs at distance `≥ 1` and the diametral pairs at distance `≤ diam A` is
in the zero set of the stress form of every symmetric equilibrium stress `ω` supported on the
unit pairs and the diametral pairs. (By the locking principle the displacement keeps the length
of every unit pair and of every diametral pair.) -/
lemma stressForm_self_eq_zero {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    {ω : ℝ² → ℝ² → ℝ} (hsymm : ∀ x y, ω x y = ω y x)
    (hsupp : ∀ x y, dist x y ≠ 1 → dist x y ≠ diam (A : Set ℝ²) → ω x y = 0)
    (heq : ∀ x ∈ A, ∑ y ∈ A, ω x y • (x - y) = 0)
    {δ : ℝ} (hδ : IsGap A δ) {z : ℝ² → ℝ²} (hz : ∀ x ∈ A, ‖z x‖ < δ / 4)
    (hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 1 ≤ dist (x + z x) (y + z y))
    (hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set ℝ²) →
      dist (x + z x) (y + z y) ≤ diam (A : Set ℝ²)) :
    stressForm A ω z z = 0 := by
  have hD : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  have hf : ∀ p ∈ A, dist (p + z p) p < δ / 4 := by
    intro p hp
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hz p hp
  have hlock := (locking hA hδ (fun x => x + z x) hf).mp
    ⟨fun p hp q hq hne => by
        by_cases h1 : dist p q = 1
        · exact hU p hp q hq h1
        · exact (hδ.one_lt_dist (f := fun x => x + z x) hf hp hq hne h1).le,
      fun p hp q hq => by
        by_cases hne : p = q
        · rw [hne, dist_self]
          exact hD.le
        · by_cases h1 : dist p q = diam (A : Set ℝ²)
          · exact hT p hp q hq h1
          · exact (hδ.dist_lt_diam (f := fun x => x + z x) hf hp hq hne h1).le⟩
  have hu : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (p + z p) (q + z q) = 1 := hlock.1
  have hd : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      dist (p + z p) (q + z q) = diam (A : Set ℝ²) := hlock.2
  have hterm : ∀ p ∈ A ×ˢ A, ω p.1 p.2 * ⟪z p.1 - z p.2, z p.1 - z p.2⟫_ℝ =
      -2 * (ω p.1 p.2 * ⟪p.1 - p.2, z p.1 - z p.2⟫_ℝ) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    by_cases h1 : dist p.1 p.2 = 1 ∨ dist p.1 p.2 = diam (A : Set ℝ²)
    · have hlen : dist (p.1 + z p.1) (p.2 + z p.2) = dist p.1 p.2 := by
        rcases h1 with h1 | h1
        · rw [h1]
          exact hu p.1 hp1 p.2 hp2 h1
        · rw [h1]
          exact hd p.1 hp1 p.2 hp2 h1
      have hsq : ‖(p.1 - p.2) + (z p.1 - z p.2)‖ ^ 2 = ‖p.1 - p.2‖ ^ 2 := by
        have h2 : (p.1 - p.2) + (z p.1 - z p.2) = (p.1 + z p.1) - (p.2 + z p.2) := by abel
        rw [h2, ← dist_eq_norm, ← dist_eq_norm, hlen]
      rw [norm_add_sq_real] at hsq
      rw [real_inner_self_eq_norm_sq]
      linear_combination ω p.1 p.2 * hsq
    · have h0 : ω p.1 p.2 = 0 :=
        hsupp p.1 p.2 (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h))
      rw [h0, zero_mul, zero_mul, mul_zero]
  unfold stressForm
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_stress_inner_eq_zero hsymm heq z,
    mul_zero]

/-- The stress form is linear in its first argument, in the form used below. -/
lemma stressForm_eq_add (A : Finset ℝ²) (ω : ℝ² → ℝ² → ℝ) (z v w : ℝ² → ℝ²) (t : ℝ) :
    stressForm A ω z w =
      t * stressForm A ω v w + stressForm A ω (fun x => z x - t • v x) w := by
  unfold stressForm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : z p.1 - t • v p.1 - (z p.2 - t • v p.2) =
      (z p.1 - z p.2) - t • (v p.1 - v p.2) := by
    rw [smul_sub]
    abel
  beta_reduce
  rw [h1, inner_sub_left (z p.1 - z p.2) (t • (v p.1 - v p.2)) (w p.1 - w p.2),
    real_inner_smul_left]
  ring

/-- **A first-order flex of a contact-minimal minimizer is in the radical of every positive
semidefinite equilibrium stress form**, given the second-order extension. Let `ω` be a symmetric
equilibrium stress of `A` supported on the unit pairs and the diametral pairs whose stress form
is positive semidefinite. For every first-order flex `v` and every field `w`,
`∑ ω x y * ⟪v x - v y, w x - w y⟫ = 0`. -/
theorem stressForm_flex_eq_zero {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hext : SecondOrderExtension A) {ω : ℝ² → ℝ² → ℝ} (hsymm : ∀ x y, ω x y = ω y x)
    (hsupp : ∀ x y, dist x y ≠ 1 → dist x y ≠ diam (A : Set ℝ²) → ω x y = 0)
    (heq : ∀ x ∈ A, ∑ y ∈ A, ω x y • (x - y) = 0)
    (hpsd : ∀ z : ℝ² → ℝ², 0 ≤ stressForm A ω z z)
    {v : ℝ² → ℝ²} (hv : IsFlex A v) (w : ℝ² → ℝ²) : stressForm A ω v w = 0 := by
  obtain ⟨M, δ₁, hδ₁, hz⟩ := hext v (fun x hx y hy hxy => (hv.1 x hx y hy hxy).ge)
    (fun x hx y hy hxy => (hv.2 x hx y hy hxy).le)
  obtain ⟨δ, hδ⟩ := exists_isGap hA.1.2.1.1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ x ∈ A, ‖v x‖ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ p ∈ A ×ˢ A, |ω p.1 p.2| * ‖w p.1 - w p.2‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Finset.sum_nonneg fun x _ => norm_nonneg _
  have hc : 0 < |M| + N + 1 := by linarith [abs_nonneg M]
  have hδ₂ : 0 < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) :=
    lt_min hδ₁ (lt_min one_pos (div_pos hδ.1 (mul_pos four_pos hc)))
  have hbound : ∀ t : ℝ, 0 < t → t < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) →
      |stressForm A ω v w| ≤ (2 * M * K) * t := by
    intro t ht0 ht
    have ht1 : t < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : t < 1 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : t < δ / (4 * (|M| + N + 1)) :=
      lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨z, hzv, hzU, hzT⟩ := hz t ⟨ht0, ht1⟩
    -- the displacement `z` is small
    have hsmall : ∀ x ∈ A, ‖z x‖ < δ / 4 := by
      intro x hx
      have h1 : ‖z x‖ ≤ ‖z x - t • v x‖ + ‖t • v x‖ := by
        have h := norm_add_le (z x - t • v x) (t • v x)
        rw [sub_add_cancel] at h
        exact h
      have h2 : ‖t • v x‖ = t * ‖v x‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h3 : ‖v x‖ ≤ N := by
        rw [hN]
        exact Finset.single_le_sum (f := fun x => ‖v x‖) (fun y _ => norm_nonneg _) hx
      have h4 : M * t ^ 2 ≤ |M| * t := by
        have h5 : t ^ 2 ≤ t := by nlinarith
        exact (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)).trans
          (mul_le_mul_of_nonneg_left h5 (abs_nonneg M))
      have h6 : t * ‖v x‖ ≤ t * N := mul_le_mul_of_nonneg_left h3 ht0.le
      have h7 : t * (4 * (|M| + N + 1)) < δ := (lt_div_iff₀ (mul_pos four_pos hc)).mp ht3
      have h8 := hzv x hx
      rw [h2] at h1
      linarith
    have hzz : stressForm A ω z z = 0 :=
      stressForm_self_eq_zero hA hsymm hsupp heq hδ hsmall hzU hzT
    have hzw : stressForm A ω z w = 0 := stressForm_eq_zero_of_nonneg hpsd hzz w
    have hsplit := stressForm_eq_add A ω z v w t
    rw [hzw] at hsplit
    -- the remainder
    have hr : |stressForm A ω (fun x => z x - t • v x) w| ≤ 2 * (M * t ^ 2) * K := by
      unfold stressForm
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hK, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      beta_reduce
      rw [abs_mul]
      have h1 : |⟪z p.1 - t • v p.1 - (z p.2 - t • v p.2), w p.1 - w p.2⟫_ℝ| ≤
          ‖z p.1 - t • v p.1 - (z p.2 - t • v p.2)‖ * ‖w p.1 - w p.2‖ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖z p.1 - t • v p.1 - (z p.2 - t • v p.2)‖ ≤ 2 * (M * t ^ 2) := by
        have h := norm_sub_le (z p.1 - t • v p.1) (z p.2 - t • v p.2)
        linarith [hzv p.1 hp1, hzv p.2 hp2]
      have h3 : |ω p.1 p.2| * |⟪z p.1 - t • v p.1 - (z p.2 - t • v p.2), w p.1 - w p.2⟫_ℝ| ≤
          |ω p.1 p.2| * (2 * (M * t ^ 2) * ‖w p.1 - w p.2‖) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (abs_nonneg _)
      have h4 : |ω p.1 p.2| * (2 * (M * t ^ 2) * ‖w p.1 - w p.2‖) =
          2 * (M * t ^ 2) * (|ω p.1 p.2| * ‖w p.1 - w p.2‖) := by ring
      rw [← h4]
      exact h3
    have h5 : |t * stressForm A ω v w| = t * |stressForm A ω v w| := by
      rw [abs_mul, abs_of_pos ht0]
    have h6 : t * stressForm A ω v w = -stressForm A ω (fun x => z x - t • v x) w := by
      linarith
    have h7 : t * |stressForm A ω v w| ≤ t * ((2 * M * K) * t) := by
      rw [← h5, h6, abs_neg]
      have h8 : t * ((2 * M * K) * t) = 2 * (M * t ^ 2) * K := by ring
      rw [h8]
      exact hr
    exact le_of_mul_le_mul_left h7 ht0
  exact abs_nonpos_iff.mp (le_zero_of_forall_small hδ₂ hbound)

/-- **A count of rows with a map from the common kernel to the relations.** Let `a e`, `e ∈ s`,
be linear functions on a real vector space `V`. Suppose that linear functions `Φ e`, `e ∈ s`,
send every `v` in the common kernel of the `a e` to a relation between them
(`∑ e ∈ s, Φ e v * a e u = 0` for all `u`), and that a vector `v` of the common kernel with
`Φ e v = 0` for all `e ∈ s` and `g v = 0` is zero. Then `dim V ≤ dim V' + |s|`, where `V'` is the
target of the linear map `g`. -/
theorem finrank_le_of_stress_map {ι V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s : Finset ι)
    (a Φ : ι → V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] V')
    (h1 : ∀ v : V, (∀ e ∈ s, a e v = 0) → ∀ u : V, ∑ e ∈ s, Φ e v * a e u = 0)
    (h2 : ∀ v : V, (∀ e ∈ s, a e v = 0) → (∀ e ∈ s, Φ e v = 0) → g v = 0 → v = 0) :
    Module.finrank ℝ V ≤ Module.finrank ℝ V' + s.card := by
  classical
  -- the common kernel `B` of the rows and a linear projection onto it
  obtain ⟨B, hB⟩ : ∃ B : Submodule ℝ V, ∀ v : V, v ∈ B ↔ ∀ e ∈ s, a e v = 0 :=
    ⟨⨅ e ∈ s, LinearMap.ker (a e), fun v => by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]⟩
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective B.subtype
    (Submodule.ker_subtype B)
  have hπB : ∀ v : V, ∀ e ∈ s, a e (π v : V) = 0 := fun v => (hB _).mp (π v).2
  have hπid : ∀ v : V, (∀ e ∈ s, a e v = 0) → ((π v : B) : V) = v := by
    intro v hv
    exact congrArg Subtype.val (LinearMap.congr_fun hπ ⟨v, (hB v).mpr hv⟩)
  refine finrank_le_of_common_kernel s (fun e => a e + (Φ e).comp (B.subtype.comp π))
    (g.comp (B.subtype.comp π)) ?_
  intro v hv hgv
  have hv' : ∀ e ∈ s, a e v = -Φ e (π v : V) := by
    intro e he
    have h : a e v + Φ e (π v : V) = 0 := hv e he
    linarith
  have hsq : ∑ e ∈ s, a e v * a e v = 0 := by
    have h := h1 (π v : V) (hπB v) v
    have h' : ∑ e ∈ s, a e v * a e v = -∑ e ∈ s, Φ e (π v : V) * a e v := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hv' e he]
      ring
    rw [h', h, neg_zero]
  have ha0 : ∀ e ∈ s, a e v = 0 := by
    intro e he
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun e _ => mul_self_nonneg (a e v)).mp hsq e he)
  have hπv := hπid v ha0
  have hΦ0 : ∀ e ∈ s, Φ e v = 0 := by
    intro e he
    have h := hv' e he
    rw [hπv, ha0 e he] at h
    linarith
  refine h2 v ha0 hΦ0 ?_
  have h : g (π v : V) = 0 := hgv
  rw [hπv] at h
  exact h

/-- **H8** (field `rowCount`) **from a pointwise equilibrium stress, the stress sign and the
second-order extension**, with the stress given by its weights: only the positivity of `lam` on
the unit pairs is used. -/
theorem skeleton_rowCount_of_stress_aux {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hsign : StressSign A) (hext : SecondOrderExtension A)
    (lam mu : ℝ² → ℝ² → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0)
    (hmuD : ∀ x y, dist x y ≠ diam (A : Set ℝ²) → mu x y = 0)
    (hlampos : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 < lam x y)
    (heq : ∀ x ∈ A, ∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 := by
  classical
  have hD : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hA.1.2.1.2
  obtain ⟨hp₀S, -⟩ := mem_skeleton_of_dist_eq_one hp₀ hq₀ hpq₀
  obtain ⟨L, hL1, -⟩ := exists_extension (ι := skeleton A) (M := ℝ²) (skeleton A) id
  -- the stress `ω = lam - mu`: symmetric, in equilibrium, with a positive semidefinite form
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ² → ℝ² → ℝ, ∀ x y, ω x y = lam x y - mu x y :=
    ⟨fun x y => lam x y - mu x y, fun _ _ => rfl⟩
  have hsymm : ∀ x y, ω x y = ω y x := fun x y => by
    rw [hω, hω, hlams x y, hmus x y]
  have hsupp : ∀ x y, dist x y ≠ 1 → dist x y ≠ diam (A : Set ℝ²) → ω x y = 0 :=
    fun x y h1 h2 => by rw [hω, hlam1 x y h1, hmuD x y h2, sub_zero]
  have heqω : ∀ x ∈ A, ∑ y ∈ A, ω x y • (x - y) = 0 := by
    intro x hx
    have h : ∀ y ∈ A, ω x y • (x - y) = lam x y • (x - y) - mu x y • (x - y) :=
      fun y _ => by rw [hω, sub_smul]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, heq x hx, sub_self]
  have hpsd : ∀ z : ℝ² → ℝ², 0 ≤ stressForm A ω z z := by
    intro z
    have h := hsign lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq z
    have h2 : stressForm A ω z z = ∑ x ∈ A, ∑ y ∈ A, lam x y * ‖z x - z y‖ ^ 2 -
        ∑ x ∈ A, ∑ y ∈ A, mu x y * ‖z x - z y‖ ^ 2 := by
      unfold stressForm
      rw [Finset.sum_product, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [hω, real_inner_self_eq_norm_sq]
      ring
    rw [h2]
    linarith
  -- the rows: the unit pairs and the diametral pairs of the skeleton
  have hrowU : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      Sum.inl s(p, q) ∈ (Erdos99.unitEdges (skeleton A)).disjSum
        (Erdos99.diamPairs (skeleton A)) := by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_one hp hq hpq
    exact Finset.inl_mem_disjSum.mpr (mk_mem_unitEdges.mpr ⟨hpS, hqS, hpq⟩)
  have hrowD : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      Sum.inr s(p, q) ∈ (Erdos99.unitEdges (skeleton A)).disjSum
        (Erdos99.diamPairs (skeleton A)) := by
    intro p hp q hq hpq
    obtain ⟨hpS, hqS⟩ := mem_skeleton_of_dist_eq_diam hA hp hq hpq
    have hne : p ≠ q := by
      rintro rfl
      rw [dist_self] at hpq
      exact hD.ne hpq
    exact Finset.inr_mem_disjSum.mpr
      (mk_mem_diamPairs hpS hqS hne (hpq.trans (ehyp_diam_skeleton hA).symm))
  obtain ⟨lamS, hlamS⟩ : ∃ c : Sym2 ℝ² → ℝ, ∀ p q, c s(p, q) = lam p q :=
    ⟨Sym2.lift ⟨lam, hlams⟩, fun p q => Sym2.lift_mk _ p q⟩
  obtain ⟨muS, hmuS⟩ : ∃ c : Sym2 ℝ² → ℝ, ∀ p q, c s(p, q) = mu p q :=
    ⟨Sym2.lift ⟨mu, hmus⟩, fun p q => Sym2.lift_mk _ p q⟩
  obtain ⟨a, haU, haD⟩ : ∃ a : Sym2 ℝ² ⊕ Sym2 ℝ² → ((skeleton A → ℝ²) →ₗ[ℝ] ℝ),
      (∀ e u, a (Sum.inl e) u = edgeFunSym e (L u)) ∧
        ∀ e u, a (Sum.inr e) u = edgeFunSym e (L u) :=
    ⟨Sum.elim (fun e => (edgeFunSym e).comp L) (fun e => (edgeFunSym e).comp L),
      fun _ _ => rfl, fun _ _ => rfl⟩
  -- the map from the first-order flexes to the relations between the rows
  obtain ⟨Φ, hΦU, hΦD⟩ : ∃ Φ : Sym2 ℝ² ⊕ Sym2 ℝ² → ((skeleton A → ℝ²) →ₗ[ℝ] ℝ),
      (∀ e u, Φ (Sum.inl e) u = -lamS e * turnFunSym e (L u)) ∧
        ∀ e u, Φ (Sum.inr e) u = muS e / diam (A : Set ℝ²) ^ 2 * turnFunSym e (L u) :=
    ⟨Sum.elim (fun e => (-lamS e) • (turnFunSym e).comp L)
      (fun e => (muS e / diam (A : Set ℝ²) ^ 2) • (turnFunSym e).comp L),
      fun _ _ => rfl, fun _ _ => rfl⟩
  have hflex : ∀ v : skeleton A → ℝ²,
      (∀ e ∈ (Erdos99.unitEdges (skeleton A)).disjSum (Erdos99.diamPairs (skeleton A)),
        a e v = 0) → IsFlex A (L v) := by
    intro v hv
    refine ⟨fun p hp q hq hpq => ?_, fun p hp q hq hpq => ?_⟩
    · have h := hv _ (hrowU p hp q hq hpq)
      rw [haU, edgeFunSym_mk] at h
      exact h
    · have h := hv _ (hrowD p hp q hq hpq)
      rw [haD, edgeFunSym_mk] at h
      exact h
  have hcount := finrank_le_of_stress_map
    ((Erdos99.unitEdges (skeleton A)).disjSum (Erdos99.diamPairs (skeleton A))) a Φ
    (LinearMap.proj (⟨p₀, hp₀S⟩ : skeleton A) : (skeleton A → ℝ²) →ₗ[ℝ] ℝ²)
    (by
      intro v hv u
      have hfl := hflex v hv
      rw [Finset.sum_disjSum]
      simp only [haU, haD, hΦU, hΦD]
      rw [unitEdges_skeleton, diamPairs_edges_skeleton hA]
      have h1 := two_mul_sum_unitEdges hlamS hlam1 hfl.1 (L u)
      have h2 := two_mul_sum_diamPairs hmuS hmuD hD hfl.2 (L u)
      have h3 := stressForm_flex_eq_zero hA hext hsymm hsupp heqω hpsd hfl
        (fun x => quarterTurn (L u x))
      have h4 : stressForm A ω (L v) (fun x => quarterTurn (L u x)) =
          ∑ z ∈ A ×ˢ A, lam z.1 z.2 *
              ⟪L v z.1 - L v z.2, quarterTurn (L u z.1) - quarterTurn (L u z.2)⟫_ℝ -
            ∑ z ∈ A ×ˢ A, mu z.1 z.2 *
              ⟪L v z.1 - L v z.2, quarterTurn (L u z.1) - quarterTurn (L u z.2)⟫_ℝ := by
        unfold stressForm
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hω]
        ring
      linarith)
    (by
      intro v hv hΦv hgv
      -- a flex in the kernel of the map is constant along every unit pair
      have hedge : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → L v p = L v q := by
        intro p hp q hq hpq
        have hne : p - q ≠ 0 := by
          intro h0
          rw [sub_eq_zero] at h0
          rw [h0, dist_self] at hpq
          exact zero_ne_one hpq
        have h1 := hv _ (hrowU p hp q hq hpq)
        rw [haU, edgeFunSym_mk] at h1
        have h2 := hΦv _ (hrowU p hp q hq hpq)
        rw [hΦU, turnFunSym_mk, hlamS] at h2
        have h3 : ⟪p - q, quarterTurn (L v p - L v q)⟫_ℝ = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · exact absurd (neg_eq_zero.mp h) (hlampos p hp q hq hpq).ne'
          · exact h
        exact sub_eq_zero.mp (eq_zero_of_inner_quarterTurn_eq_zero hne h1 h3)
      -- so it is constant on the skeleton, which is connected
      have hconst : ∀ x y : skeleton A,
          (Erdos99.contactGraph (skeleton A)).Reachable x y → L v x.1 = L v y.1 := by
        rintro x y ⟨w⟩
        induction w with
        | nil => rfl
        | @cons x y z hadj _ ih =>
          have hd : dist (x : ℝ²) y = 1 := hadj
          exact (hedge _ (skeleton_subset A x.2) _ (skeleton_subset A y.2) hd).trans ih
      funext i
      have h := hconst i ⟨p₀, hp₀S⟩ ((skeleton_connected hA).preconnected _ _)
      rw [hL1 v i.1 i.2, hL1 v p₀ hp₀S] at h
      exact h.trans hgv)
  rw [finrank_fun_plane, Nat.card_eq_fintype_card, Fintype.card_coe,
    finrank_euclideanSpace_fin, Finset.card_disjSum] at hcount
  omega

/-- **H8** (field `rowCount`) **for the skeleton of a contact-minimal minimizer**, from three
hypotheses that this file does not derive: a strict equilibrium stress in pointwise form
(`HasPointwiseStress A`), the conclusion of N. Stewart's theorem `stress_sign` for `A`
(`StressSign A`) and the conclusion of his theorem `secondOrder_extension` for `A`
(`SecondOrderExtension A`). Then `2 * |S| ≤ m + t + 2`, where `m` is the number of unit pairs and
`t` the number of diametral pairs of the skeleton `S`. -/
theorem skeleton_rowCount_of_stress {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hstress : HasPointwiseStress A) (hsign : StressSign A) (hext : SecondOrderExtension A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 := by
  obtain ⟨lam, mu, hlam0, hmu0, hlams, hmus, hlam1, hmuD, hlampos, -, heq⟩ := hstress
  exact skeleton_rowCount_of_stress_aux hA hsign hext lam mu hlam0 hmu0 hlams hmus hlam1 hmuD
    hlampos heq

/- ### Part 9: the hypotheses of Theorem E -/

/-- **The skeleton of a contact-minimal minimizer has the hypotheses of Theorem E**, given the
two of them that this file does not derive: H3 (`density`) and H8 (`rowCount`). The fields
`separated`, `noUnitTriangle`, `notCollinear`, `boundary`, `fan`, `connected` and `pinnedCount`
of `Erdos99.EHyp (skeleton A)` hold for every contact-minimal minimizer with at least three
points. -/
theorem skeleton_ehyp {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hrow : 2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2) :
    Erdos99.EHyp (skeleton A) where
  separated := skeleton_isSeparated hA.1
  noUnitTriangle := skeleton_noUnitTriangle hA.1
  density := hdensity
  notCollinear := skeleton_not_collinear hA hn
  boundary := skeleton_boundary hA
  fan := skeleton_fan hA
  connected := skeleton_connected hA
  pinnedCount := fun h => @skeleton_pinnedCount n A hA (fun _ => Classical.propDecidable _) h
  rowCount := hrow

/-- **The skeleton of a contact-minimal minimizer with a first-order rigid skeleton has the
hypotheses of Theorem E**, given H3 (`density`). First-order rigidity is a hypothesis of this
theorem; it is not derived in this file. -/
theorem skeleton_ehyp_of_rigid {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hrigid : IsFirstOrderRigid A) : Erdos99.EHyp (skeleton A) :=
  skeleton_ehyp hA hn hdensity (skeleton_rowCount_of_rigid hA hrigid)

/-- **The skeleton of a contact-minimal minimizer has the hypotheses of Theorem E**, given H3
(`density`) and the three hypotheses of `skeleton_rowCount_of_stress`: `HasPointwiseStress A`,
`StressSign A` and `SecondOrderExtension A`. None of the four is derived in this file. -/
theorem skeleton_ehyp_of_stress {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hstress : HasPointwiseStress A) (hsign : StressSign A) (hext : SecondOrderExtension A) :
    Erdos99.EHyp (skeleton A) :=
  skeleton_ehyp hA hn hdensity (skeleton_rowCount_of_stress hA hstress hsign hext)

end E99.Skeleton
