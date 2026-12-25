module

public import E99Hoop.LargeCell.Seq
public import Erdos99Lean.HullFrontier
public import Erdos99Lean.Separation

@[expose] public section

/-!
# E99Hoop, Section 1: one large cell (Lean push HLARGE, helper CASEA): the walk round a polygon, and three facts about polygons

* `ca_walk`: a 1-Lipschitz function that is at most α at a corner and at least β at another takes values between α - 1/2 and β + 1/2 at the
  midpoints of at least β - α sides, if at most one side isn't unit.
* `ca_exists_far`: a polygon with k sides, all of length at least 1, has from each corner a corner at distance at least k/(2π).
* `ca_ball_subset`: a polygon with short sides, all corners far from o and one point near o contains the disk between.
* `ca_perimeter`: a polygon that contains a disk of radius r has perimeter at least 2πr.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_iterate_mem)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

/-- The walk on the line: from below α to above β in steps of length at most 1 takes at least β - α steps in between. -/
theorem ca_walk_real {k : ℕ} {g : ℕ → ℝ} (hg : ∀ m, m + 1 < k → |g m - g (m + 1)| ≤ 1) {i j : ℕ} (hi : i < k) (hj : j < k) {α β : ℝ}
    (h : g i ≤ α) (h' : β ≤ g j) :
    β - α ≤ (((Finset.range (k - 1)).filter (fun m => ¬ (g m ≤ α ∧ g (m + 1) ≤ α) ∧ ¬ (β ≤ g m ∧ β ≤ g (m + 1)))).card : ℝ) := by
  rcases le_total β α with hαβ | hαβ
  · exact le_trans (by linarith) (Nat.cast_nonneg _)
  set c : ℝ → ℝ := fun t => max α (min β t) with hc
  have hci : c (g i) = α := by simp only [hc]; rw [max_eq_left]; exact (min_le_right _ _).trans h
  have hcj : c (g j) = β := by simp only [hc]; rw [min_eq_left h', max_eq_right hαβ]
  have hstep : ∀ m, m + 1 < k → dist (c (g m)) (c (g (m + 1))) ≤
      if (¬ (g m ≤ α ∧ g (m + 1) ≤ α) ∧ ¬ (β ≤ g m ∧ β ≤ g (m + 1))) then 1 else 0 := by
    intro m hm
    split_ifs with hif
    · refine le_trans ?_ (hg m hm)
      rw [Real.dist_eq]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
    · rw [not_and_or, not_not, not_not] at hif
      rcases hif with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [hc]
        rw [max_eq_left ((min_le_right _ _).trans h1), max_eq_left ((min_le_right _ _).trans h2), dist_self]
      · simp only [hc]
        rw [min_eq_left h1, min_eq_left h2, dist_self]
  have key : ∀ a b, a ≤ b → b < k → dist (c (g a)) (c (g b)) ≤
      (((Finset.range (k - 1)).filter (fun m => ¬ (g m ≤ α ∧ g (m + 1) ≤ α) ∧ ¬ (β ≤ g m ∧ β ≤ g (m + 1)))).card : ℝ) := by
    intro a b hab hb
    have h2 := dist_le_Ico_sum_of_dist_le (f := fun m => c (g m)) hab
      (d := fun m => if (¬ (g m ≤ α ∧ g (m + 1) ≤ α) ∧ ¬ (β ≤ g m ∧ β ≤ g (m + 1))) then (1 : ℝ) else 0)
      (fun {m} _ hm => hstep m (by omega))
    refine h2.trans ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ => by split_ifs <;> norm_num)
    have := Finset.mem_Ico.1 hm
    exact Finset.mem_range.2 (by omega)
  have hd : β - α ≤ dist (c (g i)) (c (g j)) := by
    rw [hci, hcj, Real.dist_eq, abs_sub_comm]
    exact le_abs_self _
  rcases le_total i j with hij | hij
  · exact hd.trans (key i j hij hj)
  · rw [dist_comm] at hd
    exact hd.trans (key j i hij hi)

/-- **The walk lemma.** -/
theorem ca_walk {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : (addedSides X).card ≤ 1) {f : ℝ² → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ dist x y) {a b : ℝ²} (ha : a ∈ X) (hb : b ∈ X) {α β : ℝ} (h : f a ≤ α) (h' : β ≤ f b) :
    β - α ≤ (((ccwSides X).filter (fun p => α - 1 / 2 ≤ f (midpt p) ∧ f (midpt p) ≤ β + 1 / 2)).card : ℝ) := by
  obtain ⟨d, hd, hstep⟩ := exists_unit_start hX h3 h1
  have hidx : ∀ z ∈ X, ∃ i, i < X.card ∧ (polySucc X)^[i] d = z := by
    intro z hz
    obtain ⟨i, hi⟩ := Erdos99Lean.polySucc_cycle hX h3 hd hz
    refine ⟨i % X.card, Nat.mod_lt _ (by omega), ?_⟩
    rw [← hi]
    conv_lhs => rw [← Erdos99Lean.polySucc_minimalPeriod hX h3 hd]
    exact Function.iterate_mod_minimalPeriod_eq
  obtain ⟨i, hi, rfl⟩ := hidx a ha
  obtain ⟨j, hj, rfl⟩ := hidx b hb
  refine (ca_walk_real (g := fun m => f ((polySucc X)^[m] d)) (fun m hm => (hf _ _).trans (hstep m hm).le) hi hj h h').trans ?_
  norm_cast
  refine Finset.card_le_card_of_injOn (fun m => ((polySucc X)^[m] d, (polySucc X)^[m + 1] d)) ?_ ?_
  · intro m hm
    obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    have hmk : m + 1 < X.card := by have := Finset.mem_range.1 hm1; omega
    have hs := isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hd m)
    rw [← Function.iterate_succ_apply' (polySucc X) m d] at hs
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_ccwSides.2 hs, ?_⟩)
    have hu := hstep m hmk
    set x := (polySucc X)^[m] d
    set y := (polySucc X)^[m + 1] d
    have hx : dist (midpt (x, y)) x = 1 / 2 := by
      have e1 : midpt (x, y) - x = (1 / 2 : ℝ) • (y - x) := by unfold midpt; module
      rw [dist_eq_norm, e1, norm_smul, ← dist_eq_norm, dist_comm, hu]
      norm_num
    have hy : dist (midpt (x, y)) y = 1 / 2 := by
      have e1 : midpt (x, y) - y = (1 / 2 : ℝ) • (x - y) := by unfold midpt; module
      rw [dist_eq_norm, e1, norm_smul, ← dist_eq_norm, hu]
      norm_num
    have h4 := abs_le.1 ((hf (midpt (x, y)) x).trans hx.le)
    have h5 := abs_le.1 ((hf (midpt (x, y)) y).trans hy.le)
    rw [not_and_or, not_le, not_le] at hm2 hm3
    constructor
    · rcases hm2 with h6 | h6 <;> linarith [h4.1, h5.1]
    · rcases hm3 with h6 | h6 <;> linarith [h4.2, h5.2]
  · intro m hm m' hm' he
    have hm1 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).1
    have hm2 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hm')).1
    have hp := Erdos99Lean.polySucc_minimalPeriod hX h3 hd
    exact Function.iterate_injOn_Iio_minimalPeriod (f := polySucc X) (x := d) (by rw [Set.mem_Iio, hp]; omega) (by rw [Set.mem_Iio, hp]; omega)
      (Prod.ext_iff.1 he).1

/-- A polygon with k sides of length at least 1 has from each corner a far corner. -/
theorem ca_exists_far {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : ∀ p ∈ ccwSides X, 1 ≤ dist p.1 p.2) (x : ℝ²) :
    ∃ y ∈ X, X.card / (2 * Real.pi) ≤ dist y x := by
  by_contra hno
  push Not at hno
  have hk : 0 < X.card := by omega
  have hpi := Real.pi_pos
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image X (fun y => dist y x) (Finset.card_pos.1 hk)
  have hd : Metric.diam (X : Set ℝ²) ≤ 2 * dist y x := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
    have h4 := hmax u (Finset.mem_coe.1 hu)
    have h5 := hmax v (Finset.mem_coe.1 hv)
    have h6 := dist_triangle_right u v x
    linarith
  have h6 := sum_ccwSides_dist_le hX h3
  have h7 : (X.card : ℝ) ≤ ∑ p ∈ ccwSides X, dist p.1 p.2 := by
    rw [← card_ccwSides hX h3]
    have := Finset.card_nsmul_le_sum (ccwSides X) (fun p => dist p.1 p.2) 1 h1
    simpa using this
  have h8 := hno y hy
  rw [lt_div_iff₀ (by positivity)] at h8
  have h9 : Real.pi * Metric.diam (X : Set ℝ²) ≤ Real.pi * (2 * dist y x) := mul_le_mul_of_nonneg_left hd hpi.le
  linarith

/-- A polygon with sides of length at most ℓ, corners at distance more than `r + ℓ` from o and a point within r of o contains the disk of radius r. -/
theorem ca_ball_subset {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {o m : ℝ²} {r ℓ : ℝ}
    (hs : ∀ p ∈ ccwSides X, dist p.1 p.2 ≤ ℓ) (hc : ∀ x ∈ X, r + ℓ < dist x o) (hm : m ∈ convexHull ℝ (X : Set ℝ²)) (hmo : dist m o ≤ r) :
    Metric.closedBall o r ⊆ convexHull ℝ (X : Set ℝ²) := by
  intro z hz
  by_contra hzn
  obtain ⟨y, hy1, hy2⟩ := Erdos99Lean.meets_frontier_of_isPreconnected (convex_closedBall o r).isPreconnected
    (Metric.mem_closedBall.2 hmo) hm hz hzn
  obtain ⟨a, ha, hya⟩ := Erdos99Lean.frontier_subset_sides hX h3 hy2
  have hside := isSide_polySucc hX h3 ha
  have h1 := hs (a, polySucc X a) (mem_ccwSides.2 hside)
  have h2 : dist a y ≤ dist a (polySucc X a) := by
    have := dist_add_dist_of_mem_segment hya
    linarith [dist_nonneg (x := y) (y := polySucc X a)]
  have h4 := hc a ha
  have h5 := dist_triangle a y o
  rw [Metric.mem_closedBall] at hy1
  simp only at h1
  linarith

/-- **The perimeter of a polygon that contains a disk of radius r is at least 2πr.** -/
theorem ca_perimeter {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {o : ℝ²} {r : ℝ} (hr : 0 ≤ r)
    (h : Metric.closedBall o r ⊆ convexHull ℝ (X : Set ℝ²)) : 2 * Real.pi * r ≤ ∑ p ∈ ccwSides X, dist p.1 p.2 := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hw : ∀ u : ℝ², ‖u‖ = 1 → 4 * r ≤ Erdos99Lean.projSum X u := by
    intro u hu
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image X (fun x => (inner ℝ u x : ℝ)) hne
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image X (fun x => (inner ℝ u x : ℝ)) hne
    have hb : ∀ s : ℝ, |s| ≤ r → o + s • u ∈ convexHull ℝ (X : Set ℝ²) := by
      intro s hs
      apply h
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs]
      exact hs
    have h1 := Erdos99Lean.inner_le_of_mem_convexHullR hmax (hb r (abs_of_nonneg hr).le)
    have h2 := Erdos99Lean.le_inner_of_mem_convexHullR hmin (hb (-r) (by rw [abs_neg, abs_of_nonneg hr]))
    have h4 := Erdos99Lean.two_inner_le_projSum hX h3 hx hy u
    have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    rw [inner_add_right, inner_smul_right, huu] at h1 h2
    rw [inner_sub_left, real_inner_comm, real_inner_comm u y] at h4
    linarith
  have h1 : ∫ _θ in (0 : ℝ)..Real.pi, 4 * r ≤ ∫ θ in (0 : ℝ)..Real.pi, Erdos99Lean.projSum X (Erdos99.unitVec θ) :=
    intervalIntegral.integral_mono Real.pi_pos.le (by simp) ((Erdos99Lean.continuous_projSum X).intervalIntegrable _ _)
      fun θ => hw _ (Erdos99.norm_unitVec θ)
  rw [Erdos99Lean.integral_projSum, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [sum_ccwSides hX h3]
  have h2 : Erdos99Lean.cornerPerimeter X = ∑ a ∈ X, dist a (polySucc X a) := by
    unfold Erdos99Lean.cornerPerimeter
    exact Finset.sum_congr rfl fun a _ => by rw [dist_comm, dist_eq_norm]
  rw [h2] at h1
  linarith

end E99Hoop.LargeC
