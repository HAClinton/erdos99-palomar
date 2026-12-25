module

public import E99Hoop.Block.GeoHull

@[expose] public section

/-!
# The column of a run at the scale `√D` (Lean push HBLK, helper A)

* `Ge.cross_ray`: the cross product with the radius at a corner `c` is the difference of the positions, if the radius is nearly upright.
* `Ge.phi_lt`: for large `n` the run is seen from the centre under an angle less than `π`.
* `column : Column`.

Used: `Rim/Hull.lean` (push HFLAT: `mem_sector`, `le_infDist_ray`, `le_depth`, `depth_le`).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Ge

/-- The cross product with a nearly upright radius. -/
theorem cross_ray {O c z z₀ : ℝ²} {x r φ κ : ℝ} (hc : c - O = r • e x) (h : ‖e x - e (φ + π / 2)‖ ≤ κ) :
    |cross (e x) (z - O) + (pos z₀ φ z - pos z₀ φ c)| ≤ κ * dist z c := by
  have h1 : cross (e x) (z - O) = inner ℝ (J (e x)) (z - c) := by
    rw [show z - O = (z - c) + (c - O) by abel, hc, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero, inner_J_left]
  have h2 : e φ = -J (e (φ + π / 2)) := by
    rw [neg_J_e]
    congr 1
    ring
  have h3 : cross (e x) (z - O) + (pos z₀ φ z - pos z₀ φ c) = inner ℝ (J (e x - e (φ + π / 2))) (z - c) := by
    rw [h1, pos_sub, real_inner_comm (e φ) (z - c), h2, J_sub, inner_sub_left, inner_neg_left]
    ring
  rw [h3, dist_eq_norm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_J]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable (S : Runs)

theorem one_le_N (n : ℕ) : 1 ≤ S.N n := by
  have h1 := S.lo n
  have h2 := S.hi n
  omega

/-- The run is seen from the centre under a small angle. -/
theorem phi_lt : ∀ᶠ n in atTop, (S.H n).φ (S.a n + S.N n) < (S.H n).φ (S.a n) + π := by
  filter_upwards [ev_N S one_pos, ev_R S (4 * (S.lam + 1))] with n h1 h2
  have hR := R_pos S n
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 ((S.H n).φ_sub_le (S.a n) (S.N n))).2
  have h5 : 9 / √(S.H n).D ≤ 1 := by
    have := R_ge S n
    change 9 / S.R n ≤ 1
    rw [div_le_one hR]
    linarith
  have h6 : 2 * (S.N n : ℝ) / (S.H n).D ≤ 1 / 2 := by
    rw [← R_sq S n, div_le_iff₀ (by positivity)]
    nlinarith
  have h7 : 0 ≤ 2 * (S.N n : ℝ) / (S.H n).D := by
    rw [← R_sq S n]
    positivity
  have h8 := mul_le_mul_of_nonneg_left h5 h7
  linarith [Real.pi_gt_three]

/-- The points of the column, far from the end radii. -/
theorem in_column {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), ε * S.R n ≤ pos (S.o n) S.φ z → pos (S.o n) S.φ z ≤ (S.lam - ε) * S.R n →
    -(M * S.R n) ≤ lvl (S.o n) S.φ z →
    z ∈ Rim.sector (S.H n).o ((S.H n).φ (S.a n)) ((S.H n).φ (S.a n + S.N n)) ∧ z ∈ (S.H n).ends (S.a n) (S.N n) := by
  have hlam := S.lam_pos
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * S.lam + M + 4 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨κ, hκ0, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ ε / 8 ∧ κ * B ≤ ε / 4 :=
    ⟨min 1 (min (ε / 8) (ε / 4 / B)), lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (le_div_iff₀ hB0).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  filter_upwards [near S (M := S.lam + 1) (by positivity) hκ0, ev_N S hκ0, hull_under S (M := S.lam) hlam one_pos, ev_R S (20 / ε), phi_lt S] with n h1 h2 h3 h4 h5 z hz p1 p2 l1
  have hR := R_pos S n
  rw [div_le_iff₀ hε] at h4
  have h2' := abs_le.1 h2
  have hεR : 0 < ε * S.R n := by positivity
  have p2' : pos (S.o n) S.φ z ≤ S.lam * S.R n - ε * S.R n := by linarith
  have hlR : 0 < S.lam * S.R n := by positivity
  have hMR : 0 < M * S.R n := by positivity
  have k1 : κ * S.R n ≤ S.R n := by nlinarith
  have k2 : κ * S.R n ≤ ε * S.R n / 8 := by nlinarith
  have k3 : κ * (B * S.R n) ≤ ε * S.R n / 4 := by nlinarith
  have hBR : B * S.R n = 2 * (S.lam * S.R n) + M * S.R n + 4 * S.R n := by rw [hB]; ring
  have l2 := h3 z hz (abs_le.2 ⟨by linarith, by linarith⟩)
  have hN0 : (0 : ℝ) ≤ S.N n := Nat.cast_nonneg _
  obtain ⟨-, a2, a3⟩ := h1 (S.a n) (by rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hN0]; linarith)
  obtain ⟨-, b2, -⟩ := h1 (S.a n + S.N n) (by push_cast; rw [sub_self, abs_zero]; positivity)
  rw [add_sub_cancel_left] at a3
  obtain ⟨a4, a5⟩ := coords a3
  have a6 := abs_le.1 a4
  have a7 := abs_le.1 a5
  have ob : pos (S.o n) S.φ ((S.H n).c (S.a n + S.N n)) = 0 := by
    change pos (S.o n) S.φ (S.o n) = 0
    simp [pos]
  have ob' : lvl (S.o n) S.φ ((S.H n).c (S.a n + S.N n)) = 0 := by
    change lvl (S.o n) S.φ (S.o n) = 0
    simp [lvl]
  -- the two distances
  have da : dist z ((S.H n).c (S.a n)) ≤ B * S.R n := by
    refine (Price.dist_le_pos_lvl (S.o n) S.φ _ _).trans ?_
    have u1 : |pos (S.o n) S.φ z - pos (S.o n) S.φ ((S.H n).c (S.a n))| ≤ S.lam * S.R n + 2 * S.R n := by
      rw [abs_le]
      constructor <;> linarith [a6.1, a6.2, h2'.1, h2'.2]
    have u2 : |lvl (S.o n) S.φ z - lvl (S.o n) S.φ ((S.H n).c (S.a n))| ≤ M * S.R n + 2 * S.R n := by
      rw [abs_le]
      constructor <;> linarith [a7.1, a7.2]
    linarith
  have db : dist z ((S.H n).c (S.a n + S.N n)) ≤ B * S.R n := by
    refine (Price.dist_le_pos_lvl (S.o n) S.φ _ _).trans ?_
    rw [ob, ob', sub_zero, sub_zero]
    have u1 : |pos (S.o n) S.φ z| ≤ S.lam * S.R n := by
      rw [abs_le]
      constructor <;> linarith
    have u2 : |lvl (S.o n) S.φ z| ≤ M * S.R n + S.R n := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have ca := abs_le.1 ((cross_ray (z := z) (z₀ := S.o n) ((S.H n).c_polar (S.a n)) a2).trans (mul_le_mul_of_nonneg_left da hκ0.le))
  have cb := abs_le.1 ((cross_ray (z := z) (z₀ := S.o n) ((S.H n).c_polar (S.a n + S.N n)) b2).trans (mul_le_mul_of_nonneg_left db hκ0.le))
  rw [ob, sub_zero] at cb
  have ca' : ε * S.R n / 2 ≤ cross (e ((S.H n).φ (S.a n))) (z - (S.H n).o) := by linarith [ca.1, a6.1, h2'.1]
  have cb' : cross (e ((S.H n).φ (S.a n + S.N n))) (z - (S.H n).o) ≤ -(ε * S.R n / 2) := by linarith [cb.2]
  refine ⟨Rim.mem_sector ((S.H n).φ_mono (by have := one_le_N S n; omega)) h5 (by linarith) (by rw [cross_swap]; linarith), ?_, ?_⟩
  · exact Rim.le_infDist_ray ((S.H n).c_polar (S.a n)) (by rw [abs_of_pos (by linarith)]; linarith)
  · exact Rim.le_infDist_ray ((S.H n).c_polar (S.a n + S.N n)) (by rw [abs_of_neg (by linarith)]; linarith)

/-- The depth is nearly the level. -/
theorem depth_near {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), |pos (S.o n) S.φ z| ≤ M * S.R n → -(M * S.R n) ≤ lvl (S.o n) S.φ z →
    |depth (S.A n) z + lvl (S.o n) S.φ z| ≤ ε * S.R n := by
  filter_upwards [hull_under S hM (half_pos hε), under_hull S (M := 2 * M) (by positivity) hε] with n h1 h2 z hz p1 l1
  have hR := R_pos S n
  have hεR : 0 < ε * S.R n := by positivity
  have l2 := h1 z hz p1
  have p2 := abs_le.1 p1
  rw [abs_le]
  constructor
  · have h3 : -lvl (S.o n) S.φ z - ε * S.R n ≤ depth (S.A n) z := by
      refine Rim.le_depth (S.H n).frontier_nonempty fun w hw => ?_
      rw [Metric.mem_ball] at hw
      have k1 := abs_le.1 ((Price.abs_pos_sub_le (S.o n) S.φ w z).trans hw.le)
      have k2 := abs_le.1 ((Price.abs_lvl_sub_le (S.o n) S.φ w z).trans hw.le)
      exact h2 w (abs_le.2 ⟨by linarith [k1.1], by linarith [k1.2]⟩) (by linarith [k2.1]) (by linarith [k2.2])
    linarith
  · have h3 : Price.pt (S.o n) S.φ (pos (S.o n) S.φ z) (3 / 4 * (ε * S.R n)) ∉ hull (S.A n) := by
      intro h4
      have h5 := h1 _ h4 (by rwa [Price.pos_pt])
      rw [Price.lvl_pt] at h5
      linarith
    have h4 := (Rim.depth_le hz h3).trans (Price.dist_le_pos_lvl (S.o n) S.φ _ _)
    rw [Price.pos_pt, Price.lvl_pt, sub_self, abs_zero, zero_add, abs_of_nonpos (by linarith)] at h4
    linarith

end Ge

/-- **The column of the run is nearly the upright strip over it**, and the depth is nearly the level. -/
theorem column : Column := by
  intro S M ε hM hε
  have hlam := S.lam_pos
  filter_upwards [Ge.in_column S hM hε, Ge.depth_near S (M := M + S.lam) (by positivity) hε] with n h1 h2 z hz p1 p2 l1
  have hR := Ge.R_pos S n
  have k1 : 0 < ε * S.R n := by positivity
  have k2 : 0 < M * S.R n := by positivity
  have k3 : 0 < S.lam * S.R n := by positivity
  obtain ⟨h3, h4⟩ := h1 z hz p1 p2 l1
  exact ⟨h3, h4, h2 z hz (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)⟩

end

end E99Hoop.Block
