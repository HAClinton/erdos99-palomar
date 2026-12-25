module

public import E99Hoop.Rim.Hull
public import E99Hoop.Interfaces.RimFacts
public import E99Hoop.Wall.RepeatTools

@[expose] public section

/-!
# (6.1), part 1: radial coordinates near the rim (Lean push HFLAT, helper D)

`St.W H i s` is the point at distance `s` under the corner `i`, on the radius of this corner. Everything in the strip of a run is described by the points `W i s`.
* `ball_W`, `depth_W`: the disk of radius `(4/5) s` round `W i s` lies in the hull, so `(4/5) s ≤ depth (W i s) ≤ s`. Reason: the hull holds the corner and the disk of
  radius `D/2 - 1.1 √D` round the centre, so it holds the cone over them; its opening at the corner is wide enough already for `D ≥ 400`. (No corners at a distance are needed.)
* `exists_W`: every point of the hull in the column of a run is within 5 of a `W i u` with `i` a corner of the run.
* `dist_W_W`: `W` is 2-Lipschitz in `i` and 1-Lipschitz in `s`.
* `cross_lo`, `cross_hi`: the distances of a point near `W i s` from the end radii of a run; `mem_sector_W`: it is in the sector of the run.
* `card_end_le`: a 1-separated set near the points `W i u`, `|i - j| ≤ m`, `0 ≤ u ≤ U`, has at most `4 (4m + 11)(U + 4m + 11)` points.

Used: `Rim/Hull.lean` (push HFLAT), `Poly/Round.lean`, `Poly/Polar.lean` (push HPOLY), `Rep.card_le` (push HWALL), `Price/Coords.lean` (push HPRICE).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

namespace St

noncomputable section

variable {A : Finset ℝ²} (H : RimData A)

/-- The point at distance `s` under the corner `i`, on its radius. -/
def W (i : ℤ) (s : ℝ) : ℝ² := H.c i - s • e (H.φ i)

/- ### Numbers -/

theorem D_pos : 0 < H.D := by linarith [H.D_ge]

theorem sqrt_D_le : √H.D ≤ H.D / 20 := by
  obtain ⟨h1, h2⟩ := sqrt_facts H.D_ge
  nlinarith

theorem radius_lo (i : ℤ) : 445 / 1000 * H.D ≤ ‖H.c i - H.o‖ := by
  linarith [(H.radius_bounds i).1, sqrt_D_le H]

theorem radius_hi (i : ℤ) : ‖H.c i - H.o‖ ≤ 555 / 1000 * H.D := by
  linarith [(H.radius_bounds i).2, sqrt_D_le H]

/-- The disk round the centre. -/
theorem ball_o : Metric.closedBall H.o (445 / 1000 * H.D) ⊆ hull A := by
  refine (Metric.closedBall_subset_closedBall ?_).trans H.round.inside
  have h := sqrt_D_le H
  change _ ≤ H.D / 2 - 11 / 10 * √H.D
  linarith

theorem dist_o_le {z : ℝ²} (hz : z ∈ hull A) : dist z H.o ≤ 555 / 1000 * H.D := by
  have h := H.round.outer z hz
  change _ ≤ H.D / 2 + 11 / 10 * √H.D at h
  linarith [sqrt_D_le H]

/-- The polar angles of the corners. -/
theorem angle_bounds {i j : ℤ} (hij : i ≤ j) : 11 / 10 * ((j : ℝ) - i) / H.D ≤ H.φ j - H.φ i ∧ H.φ j - H.φ i ≤ 29 / 10 * ((j : ℝ) - i) / H.D := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
  have hD := D_pos H
  have h1 := abs_le.1 (H.φ_sub_le i n)
  have h2 : 9 / √H.D ≤ 9 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sqrt_facts H.D_ge).1
  have h3 : 2 * (n : ℝ) / H.D * (9 / √H.D) ≤ 2 * n / H.D * (9 / 20) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e1 : 11 / 10 * (((i + n : ℤ) : ℝ) - i) / H.D = 2 * n / H.D - 2 * n / H.D * (9 / 20) := by
    push_cast
    ring
  have e2 : 29 / 10 * (((i + n : ℤ) : ℝ) - i) / H.D = 2 * n / H.D + 2 * n / H.D * (9 / 20) := by
    push_cast
    ring
  rw [e1, e2]
  constructor <;> linarith [h1.1, h1.2]

theorem abs_angle_le (i j : ℤ) : |H.φ i - H.φ j| ≤ 29 / 10 * |(i : ℝ) - j| / H.D := by
  have hD := D_pos H
  rcases le_total i j with h | h
  · obtain ⟨h1, h2⟩ := angle_bounds H h
    have h3 : (i : ℝ) ≤ j := by exact_mod_cast h
    have h4 := H.φ_mono.monotone h
    rwa [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
  · obtain ⟨h1, h2⟩ := angle_bounds H h
    have h3 : (j : ℝ) ≤ i := by exact_mod_cast h
    have h4 := H.φ_mono.monotone h
    rwa [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]

theorem norm_e_sub_le (a b : ℝ) : ‖e a - e b‖ ≤ |a - b| := by
  rw [← dist_eq_norm, dist_e_e]
  have h := Real.abs_sin_le_abs (x := (a - b) / 2)
  rw [abs_div, abs_two] at h
  linarith

theorem norm_c_sub_le (i j : ℤ) : ‖H.c i - H.c j‖ ≤ |(i : ℝ) - j| := by
  have key : ∀ (i : ℤ) (n : ℕ), ‖H.c (i + n) - H.c i‖ ≤ n := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (i + (n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring,
        show H.c (i + n + 1) - H.c i = (H.c (i + n + 1) - H.c (i + n)) + (H.c (i + n) - H.c i) by abel, H.c_step]
      refine (norm_add_le _ _).trans ?_
      rw [norm_e]
      push_cast
      linarith
  rcases le_total i j with h | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
    rw [norm_sub_rev, abs_sub_comm]
    refine (key i n).trans ?_
    push_cast
    rw [add_sub_cancel_left]
    exact le_abs_self _
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = j + n := ⟨(i - j).toNat, by omega⟩
    refine (key j n).trans ?_
    push_cast
    rw [add_sub_cancel_left]
    exact le_abs_self _

/- ### The points `W i s` -/

theorem dist_c_W (i : ℤ) {s : ℝ} (hs : 0 ≤ s) : dist (W H i s) (H.c i) = s := by
  rw [dist_eq_norm, W, sub_sub_cancel_left, norm_neg, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hs]

theorem W_sub_o (i : ℤ) (s : ℝ) : W H i s - H.o = (‖H.c i - H.o‖ - s) • e (H.φ i) := by
  rw [sub_smul, ← H.c_polar, W]
  abel

/-- A cone over the central disk: with a point `z` of the hull, the hull holds the disk of radius `t · 0.445 D` round `(1 - t) z + t o`. -/
theorem cone {z : ℝ²} (hz : z ∈ hull A) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {q : ℝ²} (hq : dist q ((1 - t) • z + t • H.o) ≤ t * (445 / 1000 * H.D)) :
    q ∈ hull A := by
  rcases h0.eq_or_lt with h | h
  · subst h
    rw [zero_mul] at hq
    have := dist_le_zero.1 hq
    rw [this]
    simpa using hz
  · have h2 : H.o + t⁻¹ • (q - ((1 - t) • z + t • H.o)) ∈ hull A := by
      refine ball_o H ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg h0, ← dist_eq_norm, inv_mul_le_iff₀ h]
      exact hq
    have h3 := comb_mem (convex_convexHull ℝ (A : Set ℝ²)) hz h2 h0 h1
    convert h3 using 1
    rw [smul_add, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    abel

/-- **The disk round `W i s`.** -/
theorem ball_W (i : ℤ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ ‖H.c i - H.o‖) : Metric.closedBall (W H i s) (4 / 5 * s) ⊆ hull A := by
  intro q hq
  have hD := D_pos H
  have h1 := radius_lo H i
  have h2 := radius_hi H i
  set R := ‖H.c i - H.o‖ with hR
  have hR0 : 0 < R := by linarith
  refine cone H (H.c_mem_hull i) (t := s / R) (by positivity) ((div_le_one hR0).2 hs') ?_
  have h3 : (1 - s / R) • H.c i + (s / R) • H.o = W H i s := by
    have h4 : (s / R) • (H.c i - H.o) = s • e (H.φ i) := by
      conv_lhs => rw [H.c_polar i]
      rw [← hR, smul_smul, div_mul_cancel₀ _ hR0.ne']
    rw [W, ← h4]
    module
  rw [h3]
  refine (Metric.mem_closedBall.1 hq).trans ?_
  rw [div_mul_eq_mul_div s R, le_div_iff₀ hR0]
  nlinarith

theorem depth_W (i : ℤ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ ‖H.c i - H.o‖) : 4 / 5 * s ≤ depth A (W H i s) ∧ depth A (W H i s) ≤ s := by
  refine ⟨le_depth H.frontier_nonempty (Metric.ball_subset_closedBall.trans (ball_W H i hs hs')), ?_⟩
  exact (Metric.infDist_le_dist_of_mem (H.c_frontier i)).trans (dist_c_W H i hs).le

theorem dist_W_W (i j : ℤ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ H.D / 40) : dist (W H i s) (W H j t) ≤ 2 * |(i : ℝ) - j| + |s - t| := by
  have hD := D_pos H
  have h1 : W H i s - W H j t = (H.c i - H.c j) - (s - t) • e (H.φ i) - t • (e (H.φ i) - e (H.φ j)) := by
    rw [W, W]
    module
  rw [dist_eq_norm, h1]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_e, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg ht]
  have h2 := norm_c_sub_le H i j
  have h3 := (norm_e_sub_le (H.φ i) (H.φ j)).trans (abs_angle_le H i j)
  have h4 : t * ‖e (H.φ i) - e (H.φ j)‖ ≤ H.D / 40 * (29 / 10 * |(i : ℝ) - j| / H.D) := mul_le_mul ht' h3 (norm_nonneg _) (by positivity)
  have h5 : H.D / 40 * (29 / 10 * |(i : ℝ) - j| / H.D) = 29 / 400 * |(i : ℝ) - j| := by
    field_simp
    ring
  linarith [abs_nonneg ((i : ℝ) - j)]

/- ### Every point of a column -/

/-- An index with `φ i < ψ ≤ φ (i + 1)`. -/
theorem exists_index {a : ℤ} {N : ℕ} {ψ : ℝ} (h1 : H.φ a < ψ) (h2 : ψ ≤ H.φ (a + N)) : ∃ i, a ≤ i ∧ i < a + N ∧ H.φ i < ψ ∧ ψ ≤ H.φ (i + 1) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at h2
    exact absurd h1 (not_lt.2 h2)
  | succ n ih =>
    by_cases h : ψ ≤ H.φ (a + n)
    · obtain ⟨i, h3, h4, h5⟩ := ih h
      exact ⟨i, h3, by push_cast; omega, h5⟩
    · refine ⟨a + n, by omega, by push_cast; omega, not_le.1 h, ?_⟩
      rwa [show (a + n + 1 : ℤ) = a + (n + 1 : ℕ) by push_cast; ring]

/-- **Every point of the hull in the column of a run is within 5 of a point `W i u` with `i` in the run.** -/
theorem exists_W {a : ℤ} {N : ℕ} {z : ℝ²} (hz : z ∈ hull A) (hs : z ∈ sector H.o (H.φ a) (H.φ (a + N))) :
    ∃ i, a ≤ i ∧ i < a + N ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ ‖H.c i - H.o‖ ∧ dist z (W H i u) ≤ 5 := by
  obtain ⟨ρ, hρ, ψ, h1, h2, h3⟩ := hs
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := exists_index H h1 h2
  have hD := D_pos H
  refine ⟨i, hi1, hi2, ?_⟩
  set R := ‖H.c i - H.o‖ with hR
  have hR1 := radius_lo H i
  have hρ' : ρ ≤ 555 / 1000 * H.D := by
    have := dist_o_le H hz
    rwa [h3, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hρ.le] at this
  -- the point on the radius of the corner
  have h4 : W H i (R - ρ) = H.o + ρ • e (H.φ i) := by
    rw [← sub_eq_iff_eq_add', W_sub_o, ← hR, sub_sub_cancel]
  have h5 : dist z (W H i (R - ρ)) ≤ 2 := by
    rw [h4, h3, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le]
    have h6 := norm_e_sub_le ψ (H.φ i)
    rw [abs_of_pos (by linarith)] at h6
    have h7 := (angle_bounds H (show i ≤ i + 1 by omega)).2
    push_cast at h7
    rw [add_sub_cancel_left, mul_one] at h7
    calc ρ * ‖e ψ - e (H.φ i)‖ ≤ 555 / 1000 * H.D * (29 / 10 / H.D) := mul_le_mul hρ' (by linarith) (norm_nonneg _) (by positivity)
      _ = 555 / 1000 * (29 / 10) := by field_simp
      _ ≤ 2 := by norm_num
  rcases le_total 0 (R - ρ) with h6 | h6
  · exact ⟨R - ρ, h6, by linarith, by linarith⟩
  -- the point is hardly outside of the corner
  · have h7 : ρ - R ≤ 5 / 2 := by
      by_contra hc
      rw [not_le] at hc
      have t0 : 0 ≤ (ρ - R) / ρ := by
        have : 0 ≤ ρ - R := by linarith
        positivity
      have t1 : (ρ - R) / ρ ≤ 1 := by
        rw [div_le_one hρ]
        linarith
      have hR0 : 0 < R := by linarith
      have h8 : (1 - (ρ - R) / ρ) • (H.o + ρ • e (H.φ i)) + ((ρ - R) / ρ) • H.o = H.c i := by
        have h9 : H.c i = H.o + R • e (H.φ i) := by
          rw [← H.c_polar]
          abel
        have h10 : 1 - (ρ - R) / ρ = R / ρ := by field_simp; ring
        have h11 : (ρ - R) / ρ = 1 - R / ρ := by field_simp
        rw [h9, h10, h11, smul_add, smul_smul, div_mul_cancel₀ _ hρ.ne']
        module
      have h9 : dist (H.c i) ((1 - (ρ - R) / ρ) • z + ((ρ - R) / ρ) • H.o) ≤ 2 := by
        conv_lhs => rw [← h8]
        rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg (by linarith)]
        rw [h4, dist_comm] at h5
        nlinarith [dist_nonneg (x := H.o + ρ • e (H.φ i)) (y := z)]
      have h10 : 2 < (ρ - R) / ρ * (445 / 1000 * H.D) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hρ]
        nlinarith
      refine (H.c_frontier i).2 (mem_interior.2 ⟨Metric.ball ((1 - (ρ - R) / ρ) • z + ((ρ - R) / ρ) • H.o) ((ρ - R) / ρ * (445 / 1000 * H.D)),
        fun q hq => cone H hz t0 t1 (Metric.mem_ball.1 hq).le, Metric.isOpen_ball, Metric.mem_ball.2 (by linarith)⟩)
    refine ⟨0, le_rfl, norm_nonneg _, ?_⟩
    have h8 : dist (W H i (R - ρ)) (W H i 0) ≤ 5 / 2 := by
      have := dist_W_W H i i (R - ρ) le_rfl (by positivity)
      rw [sub_self, abs_zero, mul_zero, zero_add, sub_zero, abs_of_nonpos h6] at this
      linarith
    linarith [dist_triangle z (W H i (R - ρ)) (W H i 0)]

/- ### The end radii -/

theorem abs_cross_e_le (x : ℝ) (v : ℝ²) : |cross (e x) v| ≤ ‖v‖ := by
  rw [← inner_J_left, J_e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_e, one_mul]

/-- The sine of the angle between two corners at most `D/100` sides apart, times the distance from the centre. -/
theorem sin_lo {i j : ℤ} (hij : i ≤ j) (hN : (j : ℝ) - i ≤ H.D / 100) {s : ℝ} (hs' : s ≤ H.D / 40) (l : ℤ) :
    ((j : ℝ) - i) / 4 ≤ (‖H.c l - H.o‖ - s) * Real.sin (H.φ j - H.φ i) := by
  have hD := D_pos H
  obtain ⟨h1, h2⟩ := angle_bounds H hij
  have h0 : (0 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  set x := H.φ j - H.φ i
  have hx0 : 0 ≤ x := le_trans (by positivity) h1
  have hx1 : x ≤ 1 := by
    refine h2.trans ?_
    rw [div_le_one hD]
    linarith
  have h3 : 3 / 4 * x ≤ Real.sin x := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h]
      simp
    · have := Real.sin_gt_sub_cube h
      nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1), mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.2 hx1)]
  have h4 := radius_lo H l
  have h5 : 42 / 100 * H.D ≤ ‖H.c l - H.o‖ - s := by linarith
  calc ((j : ℝ) - i) / 4 ≤ 42 / 100 * H.D * (3 / 4 * (11 / 10 * ((j : ℝ) - i) / H.D)) := by
        have : 42 / 100 * H.D * (3 / 4 * (11 / 10 * ((j : ℝ) - i) / H.D)) = 3465 / 10000 * ((j : ℝ) - i) := by
          field_simp
          ring
        rw [this]
        linarith
    _ ≤ _ := mul_le_mul h5 (by linarith) (by positivity) (by linarith)

theorem cross_lo {a i : ℤ} (h : a ≤ i) (hN : (i : ℝ) - a ≤ H.D / 100) {s : ℝ} (hs' : s ≤ H.D / 40) {z : ℝ²} {r : ℝ} (hz : dist z (W H i s) ≤ r) :
    ((i : ℝ) - a) / 4 - r ≤ cross (e (H.φ a)) (z - H.o) := by
  have h1 : z - H.o = (W H i s - H.o) + (z - W H i s) := by abel
  rw [h1, cross_add_right, W_sub_o, cross_smul_right, cross_e_e]
  have h2 := sin_lo H h hN hs' i
  have h3 := abs_le.1 ((abs_cross_e_le (H.φ a) (z - W H i s)).trans ((dist_eq_norm _ _).symm.le.trans hz))
  linarith [h3.1]

theorem cross_hi {i b : ℤ} (h : i ≤ b) (hN : (b : ℝ) - i ≤ H.D / 100) {s : ℝ} (hs' : s ≤ H.D / 40) {z : ℝ²} {r : ℝ} (hz : dist z (W H i s) ≤ r) :
    ((b : ℝ) - i) / 4 - r ≤ cross (z - H.o) (e (H.φ b)) := by
  have h1 : z - H.o = (W H i s - H.o) + (z - W H i s) := by abel
  rw [h1, cross_add_left, W_sub_o, cross_smul_left, cross_e_e]
  have h2 := sin_lo H h hN hs' i
  have h3 := abs_le.1 ((abs_cross_e_le (H.φ b) (z - W H i s)).trans ((dist_eq_norm _ _).symm.le.trans hz))
  rw [cross_swap (e (H.φ b))]
  linarith [h3.2]

/-- **Inside the sector of the run.** -/
theorem mem_sector_W {a i : ℤ} {N : ℕ} (hN : (N : ℝ) ≤ H.D / 100) {s r : ℝ} (hs' : s ≤ H.D / 40) (hr : 0 ≤ r) (h1 : 4 * r < (i : ℝ) - a)
    (h2 : 4 * r < (a : ℝ) + N - i) {z : ℝ²} (hz : dist z (W H i s) ≤ r) : z ∈ sector H.o (H.φ a) (H.φ (a + N)) := by
  have h3 : a < i := by
    have : (a : ℝ) < i := by linarith
    exact_mod_cast this
  have h4 : i < a + N := by
    have : (i : ℝ) < ((a + N : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hD := D_pos H
  have h5 := cross_lo H h3.le (by linarith) hs' hz
  have h6 := cross_hi H h4.le (by push_cast; linarith) hs' hz
  push_cast at h6
  refine mem_sector (H.φ_mono (by omega)) ?_ (by linarith) (by linarith)
  have h7 := (angle_bounds H (show a ≤ a + N by omega)).2
  push_cast at h7
  rw [add_sub_cancel_left] at h7
  have h8 : 29 / 10 * (N : ℝ) / H.D ≤ 1 := by
    rw [div_le_one hD]
    linarith
  linarith [Real.pi_gt_three]

/-- At distance at least 10 from the end radii. -/
theorem mem_ends_W {a i : ℤ} {N : ℕ} (hN : (N : ℝ) ≤ H.D / 100) {s r : ℝ} (hs' : s ≤ H.D / 40) (hr : 0 ≤ r) (h1 : 4 * r + 40 ≤ (i : ℝ) - a)
    (h2 : 4 * r + 40 ≤ (a : ℝ) + N - i) {z : ℝ²} (hz : dist z (W H i s) ≤ r) : z ∈ H.ends a N := by
  have h3 : a < i := by
    have : (a : ℝ) < i := by linarith
    exact_mod_cast this
  have h4 : i < a + N := by
    have : (i : ℝ) < ((a + N : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h5 := cross_lo H h3.le (by linarith) hs' hz
  have h6 := cross_hi H h4.le (by push_cast; linarith) hs' hz
  push_cast at h6
  refine ⟨le_infDist_ray (H.c_polar a) (le_trans ?_ (le_abs_self _)), le_infDist_ray (H.c_polar (a + N)) ?_⟩
  · linarith
  · rw [cross_swap, abs_neg]
    exact le_trans (by linarith) (le_abs_self _)

/- ### Counting near an end radius -/

/-- A 1-separated set in a rectangle in any position. -/
theorem card_frame_le {F : Finset ℝ²} (hF : Sep (F : Set ℝ²)) (z₀ : ℝ²) (γ : ℝ) {a b P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ p ∈ F, a ≤ pos z₀ γ p ∧ pos z₀ γ p ≤ a + P ∧ b ≤ lvl z₀ γ p ∧ lvl z₀ γ p ≤ b + Q) : (F.card : ℝ) ≤ 4 * (P + 1) * (Q + 1) := by
  classical
  let f : ℝ² → ℝ² := fun z => !₂[pos z₀ γ z, lvl z₀ γ z]
  have hd : ∀ p q, dist (f p) (f q) = dist p q := by
    intro p q
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, Price.dist_sq_pos_lvl z₀ γ p q]
    simp [f]
  have hi : Function.Injective f := fun p q hpq => by
    rw [← dist_eq_zero, ← hd, hpq, dist_self]
  rw [← Finset.card_image_of_injective F hi]
  refine Rep.card_le (a := a) (b := b) ?_ hP hQ fun p hp => ?_
  · rw [Finset.coe_image]
    exact hF.image hd
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact h q hq

/-- **Near an end radius.** -/
theorem card_end_le {F : Finset ℝ²} (hF : Sep (F : Set ℝ²)) (j : ℤ) {m U : ℝ} (hm : 0 ≤ m) (hU : 0 ≤ U) (hU' : U ≤ H.D / 40)
    (h : ∀ p ∈ F, ∃ i : ℤ, |(i : ℝ) - j| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist p (W H i u) ≤ 5) :
    (F.card : ℝ) ≤ 4 * (4 * m + 11) * (U + 4 * m + 11) := by
  have hD := D_pos H
  have key : ∀ p ∈ F, -(U + 2 * m + 5) ≤ pos (H.c j) (H.φ j) p ∧ pos (H.c j) (H.φ j) p ≤ -(U + 2 * m + 5) + (U + 4 * m + 10) ∧
      -(2 * m + 5) ≤ lvl (H.c j) (H.φ j) p ∧ lvl (H.c j) (H.φ j) p ≤ -(2 * m + 5) + (4 * m + 10) := by
    intro p hp
    obtain ⟨i, hi, u, hu0, hu1, hd⟩ := h p hp
    -- compare with the point at distance `u` under the corner `j`
    have h1 : dist p (W H j u) ≤ 2 * m + 5 := by
      have h2 := dist_W_W H i j u hu0 (hu1.trans hU')
      rw [sub_self, abs_zero, add_zero] at h2
      linarith [dist_triangle p (W H i u) (W H j u)]
    have h2 := abs_le.1 ((Price.abs_pos_sub_le (H.c j) (H.φ j) p (W H j u)).trans h1)
    have h3 := abs_le.1 ((Price.abs_lvl_sub_le (H.c j) (H.φ j) p (W H j u)).trans h1)
    have h4 : pos (H.c j) (H.φ j) (W H j u) = -u := by
      rw [pos, W, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one]
    have h5 : lvl (H.c j) (H.φ j) (W H j u) = 0 := by
      rw [lvl, W, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, inner_e_e, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two,
        mul_zero, neg_zero]
    rw [h4] at h2
    rw [h5] at h3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h1 := card_frame_le hF (H.c j) (H.φ j) (by positivity) (by positivity) key
  exact h1.trans (le_of_eq (by ring))

end

end St

end Rim

end E99Hoop
