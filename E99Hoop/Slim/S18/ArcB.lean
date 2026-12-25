module

public import E99Hoop.Slim.S18.DStmt

@[expose] public section

/-!
# The four derivatives of `B(A) = arccos(R·sin A)` for `R < 1` (D2 of `SideFourStmt`)

With `c = R·sin A`, `q = R·cos A`, `i = 1/sin B`: `c' = q`, `q' = -c`, `i' = c·q·i³`, and `i²(1 - c²) = 1`, `q² + c² = R²`. So every derivative is a
polynomial in `c, q, i`, and the closed forms follow from the two relations.
-/

open Real E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

/-- `q = R·cos A`. -/
def aqo (R A : ℝ) : ℝ := R * Real.cos A
/-- `i = 1/sin B`. -/
def aiv (R A : ℝ) : ℝ := (asi R A)⁻¹

theorem aco_pos {R : ℝ} (h0 : 0 < R) (h1 : R < 1) (A : ℝ) : 0 < 1 - aco R A ^ 2 := by
  have h2 : aco R A ^ 2 ≤ R ^ 2 * 1 := by
    rw [aco, mul_pow]
    exact mul_le_mul_of_nonneg_left (Real.sin_sq_le_one A) (sq_nonneg R)
  have h3 : R ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  linarith

theorem aiv_sq {R : ℝ} (h0 : 0 < R) (h1 : R < 1) (A : ℝ) : aiv R A ^ 2 * (1 - aco R A ^ 2) = 1 := by
  have h := aco_pos h0 h1 A
  rw [aiv, inv_pow, asi, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem aqo_sq (R A : ℝ) : aqo R A ^ 2 + aco R A ^ 2 = R ^ 2 := by
  rw [aqo, aco]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq A

theorem hasDerivAt_aco (R A : ℝ) : HasDerivAt (aco R) (aqo R A) A := (Real.hasDerivAt_sin A).const_mul R

theorem hasDerivAt_aqo (R A : ℝ) : HasDerivAt (aqo R) (-aco R A) A := by
  refine ((Real.hasDerivAt_cos A).const_mul R).congr_deriv ?_
  rw [aco]
  ring

theorem hasDerivAt_asi {R : ℝ} (h0 : 0 < R) (h1 : R < 1) (A : ℝ) : HasDerivAt (asi R) (-(2 * (aco R A * aqo R A)) / (2 * asi R A)) A := by
  have d1 : HasDerivAt (fun x : ℝ => 1 - aco R x ^ 2) (-(2 * (aco R A * aqo R A))) A := by
    rw [show (fun x : ℝ => 1 - aco R x ^ 2) = fun x : ℝ => 1 - aco R x * aco R x from funext fun x => by ring]
    refine (((hasDerivAt_aco R A).mul (hasDerivAt_aco R A)).const_sub 1).congr_deriv ?_
    ring
  exact d1.sqrt (aco_pos h0 h1 A).ne'

theorem hasDerivAt_aiv {R : ℝ} (h0 : 0 < R) (h1 : R < 1) (A : ℝ) :
    HasDerivAt (aiv R) (aco R A * aqo R A * (aiv R A * aiv R A * aiv R A)) A := by
  refine ((hasDerivAt_asi h0 h1 A).inv (Real.sqrt_pos.2 (aco_pos h0 h1 A)).ne').congr_deriv ?_
  rw [aiv]
  ring

/-- **D2.** -/
theorem arcStmt : ArcStmt := by
  intro R h0 h1
  have hc := hasDerivAt_aco R
  have hq := hasDerivAt_aqo R
  have hi := hasDerivAt_aiv h0 h1
  have k1 := aiv_sq h0 h1
  have k2 := aqo_sq R
  have e1 : arc1 R = fun A : ℝ => -(aqo R A * aiv R A) := funext fun A => by rw [arc1, arh, aqo, aiv, div_eq_mul_inv]
  have e2 : arc2 R = fun A : ℝ => (1 - R ^ 2) * (aco R A * (aiv R A * aiv R A * aiv R A)) := funext fun A => by
    rw [arc2, aiv]
    ring
  have e3 : arc3 R = fun A : ℝ => (1 - R ^ 2) * (aqo R A * (aiv R A * aiv R A * aiv R A * aiv R A * aiv R A) * (1 + 2 * (aco R A * aco R A))) :=
    funext fun A => by
      rw [arc3, arh, aqo, aiv]
      ring
  have e4 : arc4 R = fun A : ℝ => (1 - R ^ 2) * (4 * aco R A * (aqo R A * aiv R A) ^ 2 * (2 + aco R A ^ 2) * aiv R A ^ 5 -
      (1 - R ^ 2) * aco R A * (1 + 2 * aco R A ^ 2) * aiv R A ^ 7) := funext fun A => by
    rw [arc4, arh, aqo, aiv]
    ring
  refine ⟨fun A => ?_, fun A => ?_, fun A => ?_, fun A => ?_⟩
  · have h := aco_pos h0 h1 A
    have n1 : aco R A ≠ -1 := fun hh => by
      rw [hh] at h
      norm_num at h
    have n2 : aco R A ≠ 1 := fun hh => by
      rw [hh] at h
      norm_num at h
    refine ((Real.hasDerivAt_arccos n1 n2).comp A (hc A)).congr_deriv ?_
    rw [arc1, arh, ← asi, aqo]
    ring
  · rw [e1, e2]
    refine (((hq A).mul (hi A)).neg).congr_deriv ?_
    linear_combination (-(aco R A * aiv R A)) * k1 A - aco R A * aiv R A ^ 3 * k2 A
  · rw [e2, e3]
    refine (((hc A).mul (((hi A).mul (hi A)).mul (hi A))).const_mul (1 - R ^ 2)).congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination (-((1 - R ^ 2) * aqo R A * aiv R A ^ 3)) * k1 A
  · rw [e3, e4]
    refine ((((hq A).mul ((((hi A).mul (hi A)).mul (hi A)).mul (hi A) |>.mul (hi A))).mul
      ((((hc A).mul (hc A)).const_mul 2).const_add 1)).const_mul (1 - R ^ 2)).congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination ((1 - R ^ 2) * aco R A * ((1 + 2 * aco R A ^ 2) * aiv R A ^ 5 - 4 * aqo R A ^ 2 * aiv R A ^ 5)) * k1 A +
      (1 - R ^ 2) * aco R A * (1 + 2 * aco R A ^ 2) * aiv R A ^ 7 * k2 A

end

end E99Hoop.Slim.S18
