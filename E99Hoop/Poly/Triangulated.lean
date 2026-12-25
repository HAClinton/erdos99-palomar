module

public import E99Hoop.Poly.Hoop
public import E99Hoop.Delaunay.Adm
public import Erdos99Lean.MinWidth
public import Erdos99Lean.DiamBounds

@[expose] public section

/-!
# The polygon of a bare hoop 6: the triangulated hoop (Lean push HPOLY)

`A` is a bare hoop with `k` sides, `D` its diameter.
* `Hoop.rim_card`: the points of `A` on the boundary of its hull are the `k` corners.
* `Hoop.cover`, `Hoop.cover_without` (**C3**): if `A` is a minimal optimum, every point of the hull is within 1 of `A`, even of `A` without
  one corner.
* `Hoop.admissible` (C3 with C1): every triangle of every Delaunay triangulation of `A` is admissible, and its excess is at least 0.
* `pi_mul_sq_le_card` (C4 (c)): an optimum has `|A| ≥ π D² / (2√3)`. `Hoop.le_area`: the hull of a bare hoop that is a minimal optimum has area at
  least `π D² / 4 - (√3/4)(k + 2)` (the text says this of every optimum, by Oler's inequality, which isn't used here).
* `Hoop.Ex_le` (C4 (d)): `0 ≤ Ex ≤ (√3/4)(k + 2) ≤ (√3/4)(π D + 2)`.
* `Hoop.triangulated`: the interface "triangulated hoop" of h4's RESULT.md, section 10, item 1. No lower bound on `D` is needed.

Credit: push HDEL's Delaunay library (existence, count, area, C1); `IsMinimalOptimum.l5a`, `IsOptimal.diam_le_sharp` of `Erdos99Lean`; the
isodiametric inequality `volume_le_of_isCompact` of the vendored Factory chain (Apache-2.0).
-/

open scoped EuclideanGeometry
open Real Set MeasureTheory

namespace E99Hoop

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²}

/-- A point of `A` on the boundary of the hull is a corner. -/
theorem Hoop.corner_of_frontier (h : Hoop A k v) {y : ℝ²} (hy : y ∈ A) (hf : y ∈ frontier (convexHull ℝ (A : Set ℝ²))) :
    ∃ i, v i = y := by
  obtain ⟨i, hi⟩ := h.frontier_hull hf
  by_contra hno
  push Not at hno
  have h1 := h.left i y hy (hno i).symm (hno (i + 1)).symm
  obtain ⟨s, t, _, _, hst, rfl⟩ := hi
  have h2 := ori_comb2 (v i) (v (i + 1)) (v i) (v (i + 1)) hst
  rw [ori_left, ori_right, mul_zero, mul_zero, add_zero] at h2
  exact h1.ne' h2

theorem Hoop.rim_card (h : Hoop A k v) : (IsDelaunay.rim A).card = k := by
  have := h.neZero
  rw [← h.card_corners]
  congr 1
  ext y
  simp only [IsDelaunay.rim, Finset.mem_filter, mem_corners]
  constructor
  · rintro ⟨h1, h2⟩
    exact h.corner_of_frontier h1 h2
  · rintro ⟨i, rfl⟩
    exact ⟨h.mem i, h.segment_subset_frontier i (left_mem_segment ℝ _ _)⟩

theorem Hoop.interior_nonempty (h : Hoop A k v) : (interior (convexHull ℝ (A : Set ℝ²))).Nonempty := by
  have h1 : 0 < ori (v 0) (v (0 + 1)) (v (0 + 1 + 1)) :=
    h.left 0 _ (h.mem _) (h.succ_succ_ne 0) (h.ne_succ (0 + 1)).symm
  refine (interior_tri_nonempty h1).mono (interior_mono (convexHull_mono ?_))
  rintro x (rfl | rfl | rfl) <;> exact Finset.mem_coe.2 (h.mem _)

/-- **C3.** The points of `A` other than one corner cover the hull. -/
theorem Hoop.cover_without (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) (i : ZMod k) {x : ℝ²}
    (hx : x ∈ convexHull ℝ (A : Set ℝ²)) : ∃ y ∈ A, y ≠ v i ∧ dist x y ≤ 1 :=
  hA.l5a ((Erdos99Lean.mem_core A (v i)).2 ⟨h.mem i, v (i + 1), h.mem _, h.side i⟩) (Erdos99Lean.convexHull_subset_omegaD A hx)

theorem Hoop.cover (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) {x : ℝ²}
    (hx : x ∈ convexHull ℝ (A : Set ℝ²)) : ∃ y ∈ A, dist x y ≤ 1 := by
  obtain ⟨y, hy, -, hd⟩ := h.cover_without hA 0 hx
  exact ⟨y, hy, hd⟩

/-- **C3 with C1.** -/
theorem Hoop.admissible (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) {𝒯 : Finset (Finset ℝ²)}
    (h𝒯 : IsDelaunay A 𝒯) : (∀ T ∈ 𝒯, AdmissibleF T) ∧ 0 ≤ Ex 𝒯 := by
  refine h𝒯.admissible_of_short_sides (fun p hp q hq => h.sep p hp q hq) (fun x hx => ?_) fun x hx => h.cover hA hx
  obtain ⟨i, hi⟩ := h.frontier_hull hx
  exact ⟨v i, h.mem i, v (i + 1), h.mem _, hi, (h.side i).le⟩

/-- (0.1) for a bare hoop. -/
theorem Hoop.Ex_eq (h : Hoop A k v) {𝒯 : Finset (Finset ℝ²)} (h𝒯 : IsDelaunay A 𝒯) :
    Ex 𝒯 = (volume (convexHull ℝ (A : Set ℝ²))).toReal - √3 / 4 * (2 * (A.card : ℝ) - k - 2) := by
  rw [h𝒯.Ex_eq ⟨v 0, h.mem 0⟩, h.rim_card]

/-- **C4 (c)**, the number of points. -/
theorem pi_mul_sq_le_card {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) :
    π * Metric.diam (A : Set ℝ²) ^ 2 / 4 ≤ √3 / 4 * (2 * (A.card : ℝ)) := by
  have h1 := pow_le_pow_left₀ Metric.diam_nonneg hA.diam_le_sharp 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ pi_pos] at h1
  rw [hA.1]
  linarith

/-- The isodiametric inequality for the hull. -/
theorem Hoop.area_le (h : Hoop A k v) :
    (volume (convexHull ℝ (A : Set ℝ²))).toReal ≤ π * Metric.diam (A : Set ℝ²) ^ 2 / 4 := by
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  exact E99.DensityBound.volume_le_of_isCompact (A.finite_toSet.isCompact_convexHull ℝ) ⟨_, subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem 0))⟩
    Metric.diam_nonneg fun p hp q hq => h.dist_le_diam hp hq

/-- **C4 (c)**, the area, for minimal optima. -/
theorem Hoop.le_area (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) :
    π * Metric.diam (A : Set ℝ²) ^ 2 / 4 - √3 / 4 * (k + 2) ≤ (volume (convexHull ℝ (A : Set ℝ²))).toReal := by
  obtain ⟨𝒯, h𝒯⟩ := exists_isDelaunay h.interior_nonempty
  have h1 := (h.admissible hA h𝒯).2
  rw [h.Ex_eq h𝒯] at h1
  have h2 := pi_mul_sq_le_card hA.1
  linarith

/-- **C4 (d)**, upper half: only optimality is used. -/
theorem Hoop.Ex_le (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset ℝ²)} (h𝒯 : IsDelaunay A 𝒯) :
    Ex 𝒯 ≤ √3 / 4 * (k + 2) := by
  rw [h.Ex_eq h𝒯]
  have h1 := h.area_le
  have h2 := pi_mul_sq_le_card hA
  linarith

theorem Hoop.Ex_le_diam (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset ℝ²)} (h𝒯 : IsDelaunay A 𝒯) :
    Ex 𝒯 ≤ √3 / 4 * (π * Metric.diam (A : Set ℝ²) + 2) :=
  (h.Ex_le hA h𝒯).trans (mul_le_mul_of_nonneg_left (by linarith [h.card_le_pi_mul_diam]) (by positivity))

/-- **Triangulated hoop** (the interface for Sections 2, 3, 5, 6). -/
theorem Hoop.triangulated (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) :
    ∃ 𝒯, IsDelaunay A 𝒯 ∧ (∀ T ∈ 𝒯, AdmissibleF T) ∧ 𝒯.card + k + 2 = 2 * A.card ∧
      Ex 𝒯 = (volume (convexHull ℝ (A : Set ℝ²))).toReal - √3 / 4 * (2 * (A.card : ℝ) - k - 2) ∧
      0 ≤ Ex 𝒯 ∧ Ex 𝒯 ≤ √3 / 4 * (π * Metric.diam (A : Set ℝ²) + 2) := by
  obtain ⟨𝒯, h𝒯⟩ := exists_isDelaunay h.interior_nonempty
  have h1 := h.admissible hA h𝒯
  have h2 := h𝒯.card_eq ⟨v 0, h.mem 0⟩
  rw [h.rim_card] at h2
  exact ⟨𝒯, h𝒯, h1.1, h2, h.Ex_eq h𝒯, h1.2, h.Ex_le_diam hA.1 h𝒯⟩

end E99Hoop
