module

public import Erdos99Lean.LBon4Tri

@[expose] public section

/-! # Lean push LBON4: the fan of a finite point set

Rows proposed (the registry holds the reviewed verdict): none. This module is a step toward the
classical support-function area formula `SupportAreaInterior` (LBon3Shift) that the G3(o) chain names.

A fan partition of the circle for a finite set `A` is a list of angles `0 = s 0 < s 1 < ... < s m = 2 pi`
and points `c 0, ..., c m` of `A` with `c m = c 0`, such that on each closed piece `[s j, s (j+1)]` the
point `c j` attains the support function of the hull of `A`.

Plain-word statements:
- `unitVec_add_two_pi`: the unit vector at angle theta plus two pi is the unit vector at theta.
- `unitVec_toIcoMod`: reducing an angle into the interval from 0 to two pi does not change its unit vector.
- `inner_unitVec_add`: the coordinate of a point along angle s plus t is cos t times its coordinate along
  s plus sin t times its coordinate along s plus pi/2 (rotation formula).
- `eq_of_inner_eq_two`: two points with the same coordinates along two perpendicular unit vectors are equal.
- `isBounded_hull`: the convex hull of a finite set is bounded.
- `inner_le_hullSupp`: every point of the hull has coordinate along a unit vector at most the support value.
- `hullSupp_pos`: if the origin is an interior point of the hull, every support value is positive.
- `IsFanPartition.s_mono`: the angles of a fan partition increase.
- `IsFanPartition.exists_piece`: every angle in the closed interval from 0 to two pi lies in a piece.
- `IsFanPartition.exists_support`: for every angle some point of the fan attains the support value.
- `IsFanPartition.supp_left`: each fan point (index at most m) attains the support value at its own
  starting angle.
- `IsFanPartition.inner_eq_next`: consecutive fan points have equal coordinates along the shared angle.
- `IsFanPartition.det_eq`: the determinant of consecutive fan points is the support value at the shared
  angle times the difference of their perpendicular coordinates there.
- `IsFanPartition.det_nonneg`: if the origin is interior, consecutive fan points have nonnegative
  determinant (they turn counterclockwise).
- `IsFanPartition.integral_piece`: the support integrand integrates over one piece to the arc formula of
  that piece's fan point.
- `IsFanPartition.integral_eq_sum_det`: the integral of the support function squared minus its derivative
  squared over the full circle is the sum of the determinants of consecutive fan points.

Credits: LBON3 (`integral_arc`, `det_eq_of_inner_eq`, `hasDerivAt_innerUnit`, `continuous_hullSupp`,
`intervalIntegrable_deriv_hullSupp`); Mathlib (`intervalIntegral.sum_integral_adjacent_intervals`,
`Finset.sum_range_sub'`, `toIcoMod`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Real Filter Topology MeasureTheory

/-- A fan partition of the circle for `A`: angles `s`, fan points `c`, `m` pieces. -/
structure IsFanPartition (A : Finset ℝ²) (m : ℕ) (s : ℕ → ℝ) (c : ℕ → ℝ²) : Prop where
  one_le : 1 ≤ m
  s_zero : s 0 = 0
  s_last : s m = 2 * π
  s_lt : ∀ j < m, s j < s (j + 1)
  mem : ∀ j ≤ m, c j ∈ A
  c_last : c m = c 0
  supp : ∀ j < m, ∀ θ ∈ Set.Icc (s j) (s (j + 1)),
    inner ℝ (c j) (Erdos99.unitVec θ) = hullSupp A θ

theorem unitVec_add_two_pi (θ : ℝ) : Erdos99.unitVec (θ + 2 * π) = Erdos99.unitVec θ := by
  simp only [Erdos99.unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem unitVec_toIcoMod (θ : ℝ) :
    Erdos99.unitVec (toIcoMod Real.two_pi_pos 0 θ) = Erdos99.unitVec θ := by
  have hper : Function.Periodic Erdos99.unitVec (2 * π) := unitVec_add_two_pi
  conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ]
  exact (hper.zsmul _ _).symm

theorem inner_unitVec_add (d : ℝ²) (s t : ℝ) :
    inner ℝ d (Erdos99.unitVec (s + t)) =
      Real.cos t * inner ℝ d (Erdos99.unitVec s) +
        Real.sin t * inner ℝ d (Erdos99.unitVec (s + π / 2)) := by
  simp only [Erdos99.inner_unitVec, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ring

theorem eq_of_inner_eq_two {p q : ℝ²} {s : ℝ}
    (h1 : inner ℝ p (Erdos99.unitVec s) = inner ℝ q (Erdos99.unitVec s))
    (h2 : inner ℝ p (Erdos99.unitVec (s + π / 2)) = inner ℝ q (Erdos99.unitVec (s + π / 2))) :
    p = q := by
  simp only [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h1 h2
  have hcs := Real.cos_sq_add_sin_sq s
  have e0 : p 0 = q 0 := by
    linear_combination Real.cos s * h1 - Real.sin s * h2 - (p 0 - q 0) * hcs
  have e1 : p 1 = q 1 := by
    linear_combination Real.sin s * h1 + Real.cos s * h2 - (p 1 - q 1) * hcs
  refine PiLp.ext (fun i => ?_)
  fin_cases i
  · exact e0
  · exact e1

theorem isBounded_hull (A : Finset ℝ²) : Bornology.IsBounded (convexHull ℝ (A : Set ℝ²)) :=
  isBounded_convexHull.2 A.finite_toSet.isBounded

theorem inner_le_hullSupp {A : Finset ℝ²} {x : ℝ²} (hx : x ∈ convexHull ℝ (A : Set ℝ²)) (θ : ℝ) :
    inner ℝ x (Erdos99.unitVec θ) ≤ hullSupp A θ :=
  inner_le_supportFn (isBounded_hull A) hx _

theorem hullSupp_pos {A : Finset ℝ²} (h0 : (0 : ℝ²) ∈ interior (convexHull ℝ (A : Set ℝ²)))
    (θ : ℝ) : 0 < hullSupp A θ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  have hx : (ε / 2) • Erdos99.unitVec θ ∈ convexHull ℝ (A : Set ℝ²) := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Erdos99.norm_unitVec, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  have h := inner_le_hullSupp hx θ
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, Erdos99.norm_unitVec, one_pow,
    mul_one] at h
  linarith

/-- The arc term of fan point `j` at its starting angle. -/
noncomputable def arcT (c : ℕ → ℝ²) (s : ℕ → ℝ) (j : ℕ) : ℝ :=
  inner ℝ (c j) (Erdos99.unitVec (s j)) * inner ℝ (c j) (Erdos99.unitVec (s j + π / 2))

namespace IsFanPartition

variable {A : Finset ℝ²} {m : ℕ} {s : ℕ → ℝ} {c : ℕ → ℝ²}

theorem s_mono (P : IsFanPartition A m s c) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ m) : s j ≤ s k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (ih (by omega)).trans (P.s_lt k (by omega)).le

theorem exists_piece (P : IsFanPartition A m s c) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * π)) :
    ∃ j < m, θ ∈ Set.Icc (s j) (s (j + 1)) := by
  classical
  have hm : θ ≤ s m := by rw [P.s_last]; exact hθ.2
  have hex : ∃ k, θ ≤ s k := ⟨m, hm⟩
  have hk_le : Nat.find hex ≤ m := Nat.find_min' hex hm
  have hk := Nat.find_spec hex
  rcases hcase : Nat.find hex with _ | j
  · refine ⟨0, P.one_le, ?_, ?_⟩
    · rw [P.s_zero]; exact hθ.1
    · rw [hcase, P.s_zero] at hk
      have := P.s_lt 0 P.one_le
      rw [P.s_zero] at this
      linarith
  · rw [hcase] at hk hk_le
    have hmin : ¬ θ ≤ s j := Nat.find_min hex (by rw [hcase]; omega)
    exact ⟨j, by omega, le_of_lt (not_le.1 hmin), hk⟩

theorem exists_support (P : IsFanPartition A m s c) (θ : ℝ) :
    ∃ j < m, inner ℝ (c j) (Erdos99.unitVec θ) = hullSupp A θ := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  rw [zero_add] at hmem
  obtain ⟨j, hj, hθj⟩ := P.exists_piece ⟨hmem.1, hmem.2.le⟩
  refine ⟨j, hj, ?_⟩
  have h := P.supp j hj _ hθj
  have hu := unitVec_toIcoMod θ
  simp only [hullSupp] at h ⊢
  rw [← hu]
  exact h

theorem supp_left (P : IsFanPartition A m s c) {j : ℕ} (hj : j ≤ m) :
    inner ℝ (c j) (Erdos99.unitVec (s j)) = hullSupp A (s j) := by
  rcases Nat.lt_or_ge j m with hlt | hge
  · exact P.supp j hlt (s j) ⟨le_rfl, (P.s_lt j hlt).le⟩
  · rw [le_antisymm hj hge]
    have h0 := P.supp 0 P.one_le (s 0) ⟨le_rfl, (P.s_lt 0 P.one_le).le⟩
    rw [P.c_last, P.s_last]
    rw [P.s_zero] at h0
    have hu : Erdos99.unitVec (2 * π) = Erdos99.unitVec 0 := by
      simpa using unitVec_add_two_pi 0
    simp only [hullSupp] at h0 ⊢
    rw [hu]
    exact h0

theorem inner_eq_next (P : IsFanPartition A m s c) {j : ℕ} (hj : j < m) :
    inner ℝ (c j) (Erdos99.unitVec (s (j + 1))) =
      inner ℝ (c (j + 1)) (Erdos99.unitVec (s (j + 1))) := by
  rw [P.supp j hj (s (j + 1)) ⟨(P.s_lt j hj).le, le_rfl⟩, P.supp_left (by omega)]

theorem det_eq (P : IsFanPartition A m s c) {j : ℕ} (hj : j < m) :
    c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0 =
      hullSupp A (s (j + 1)) *
        (inner ℝ (c (j + 1)) (Erdos99.unitVec (s (j + 1) + π / 2)) -
          inner ℝ (c j) (Erdos99.unitVec (s (j + 1) + π / 2))) := by
  rw [det_eq_of_inner_eq _ _ _ (P.inner_eq_next hj),
    P.supp j hj (s (j + 1)) ⟨(P.s_lt j hj).le, le_rfl⟩]

theorem det_nonneg (P : IsFanPartition A m s c)
    (h0 : (0 : ℝ²) ∈ interior (convexHull ℝ (A : Set ℝ²))) {j : ℕ} (hj : j < m) :
    0 ≤ c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0 := by
  rw [P.det_eq hj]
  refine mul_nonneg (hullSupp_pos h0 _).le ?_
  have hlt : s j < s (j + 1) := P.s_lt j hj
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (s j - s (j + 1)) / 4 := ⟨_, rfl⟩
  have ht0 : t < 0 := by rw [ht]; linarith
  have htpi : -π < t := by
    have h1 : 0 ≤ s j := by
      have := P.s_mono (Nat.zero_le j) hj.le
      rw [P.s_zero] at this
      exact this
    have h2 : s (j + 1) ≤ 2 * π := by
      have := P.s_mono (j := j + 1) (k := m) (by omega) le_rfl
      rw [P.s_last] at this
      exact this
    rw [ht]; linarith [Real.pi_pos]
  have hsin : Real.sin t < 0 := Real.sin_neg_of_neg_of_neg_pi_lt ht0 htpi
  have hmem : s (j + 1) + t ∈ Set.Icc (s j) (s (j + 1)) := by
    constructor
    · rw [ht]; linarith
    · linarith
  have hp := P.supp j hj (s (j + 1) + t) hmem
  have hq : inner ℝ (c (j + 1)) (Erdos99.unitVec (s (j + 1) + t)) ≤ hullSupp A (s (j + 1) + t) :=
    inner_le_hullSupp (subset_convexHull ℝ _ (Finset.mem_coe.2 (P.mem (j + 1) (by omega)))) _
  rw [← hp, inner_unitVec_add (c (j + 1)) (s (j + 1)) t, inner_unitVec_add (c j) (s (j + 1)) t,
    ← P.inner_eq_next hj] at hq
  by_contra hneg
  push_neg at hneg
  have := mul_pos_of_neg_of_neg hsin hneg
  nlinarith

theorem integral_piece (P : IsFanPartition A m s c) {j : ℕ} (hj : j < m) :
    ∫ θ in (s j)..(s (j + 1)), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) =
      inner ℝ (c j) (Erdos99.unitVec (s j)) * inner ℝ (c j) (Erdos99.unitVec (s j + π / 2)) -
        inner ℝ (c j) (Erdos99.unitVec (s (j + 1))) *
          inner ℝ (c j) (Erdos99.unitVec (s (j + 1) + π / 2)) := by
  rw [← integral_arc (c j) (s j) (s (j + 1))]
  refine intervalIntegral.integral_congr_Ioo_of_le (P.s_lt j hj).le (fun θ hθ => ?_)
  show hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2 =
    inner ℝ (c j) (Erdos99.unitVec θ) ^ 2 - inner ℝ (c j) (Erdos99.unitVec (θ + π / 2)) ^ 2
  have hg : hullSupp A =ᶠ[𝓝 θ] fun y => inner ℝ (c j) (Erdos99.unitVec y) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hθ.1 hθ.2)
      (fun y hy => (P.supp j hj y (Set.Ioo_subset_Icc_self hy)).symm)
  have hd : deriv (hullSupp A) θ = inner ℝ (c j) (Erdos99.unitVec (θ + π / 2)) := by
    rw [hg.deriv_eq]
    exact (hasDerivAt_innerUnit (c j) θ).deriv
  rw [hd, ← P.supp j hj θ (Set.Ioo_subset_Icc_self hθ)]

theorem integral_eq_sum_det (P : IsFanPartition A m s c) :
    ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) =
      ∑ j ∈ Finset.range m, (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) := by
  have hA : A.Nonempty := ⟨c 0, P.mem 0 (Nat.zero_le m)⟩
  have hint : ∀ k < m, IntervalIntegrable
      (fun θ => hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) volume (s k) (s (k + 1)) := by
    intro k _
    exact (((continuous_hullSupp hA).pow 2).intervalIntegrable _ _).sub
      (intervalIntegrable_deriv_hullSupp hA _ _).2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [P.s_zero, P.s_last] at hsum
  rw [← hsum]
  have hterm : ∀ j ∈ Finset.range m,
      ∫ θ in (s j)..(s (j + 1)), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) =
        (arcT c s j - arcT c s (j + 1)) + (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) := by
    intro j hjr
    have hj := Finset.mem_range.1 hjr
    rw [P.integral_piece hj, det_eq_of_inner_eq _ _ _ (P.inner_eq_next hj)]
    simp only [arcT]
    rw [P.inner_eq_next hj]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_sub']
  have hfm : arcT c s m = arcT c s 0 := by
    simp only [arcT]
    rw [P.c_last, P.s_last, P.s_zero]
    have hu : Erdos99.unitVec (2 * π) = Erdos99.unitVec 0 := by
      simpa using unitVec_add_two_pi 0
    have hu2 : Erdos99.unitVec (2 * π + π / 2) = Erdos99.unitVec (0 + π / 2) := by
      rw [zero_add, add_comm]
      exact unitVec_add_two_pi _
    rw [hu, hu2]
  rw [hfm, sub_self, zero_add]

end IsFanPartition

end Erdos99Lean
