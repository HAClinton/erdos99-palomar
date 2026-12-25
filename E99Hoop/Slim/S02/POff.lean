module

public import E99Hoop.Slim.S02.CircS
public import E99Hoop.Cert.SmallRows

@[expose] public section

/-!
# The offsets of the circle of radius 1 (piece 5)

`o_pi`: `π√3` to `2^-92`, from the sine of `30°/2^62` in the kernel's own table.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02

open E99Hoop.PairCert

theorem o_step : (stepC 62).s = 165935075541487390153681296415 := by decide +kernel

theorem o_pi : |π * √3 - 7952612221854180428156873215033002147388781540663 * uu| ≤ 1 / 2 ^ 92 := by
  have h := (parts_of_norm (stepC_err (J := 62) le_rfl)).2
  rw [o_step, Nat.cast_ofNat] at h
  obtain ⟨x, hx⟩ : ∃ x, x = π / 6 / 2 ^ 62 := ⟨_, rfl⟩
  rw [← hx] at h
  have hp : π = 6 * 2 ^ 62 * x := by rw [hx]; field_simp
  have h0 : 0 < x := by rw [hx]; positivity
  have h1 : x ≤ 1 / 2 ^ 62 := by rw [hx]; gcongr; linarith [Real.pi_lt_four]
  have h2 := Real.sin_le h0.le
  have h3 := Real.sin_gt_sub_cube h0
  have h4 := pow_le_pow_left₀ h0.le h1 3
  obtain ⟨l, u⟩ := abs_le.1 h
  unfold uu at l u ⊢
  have lo : 6 * 2 ^ 62 * (165935075541487390153681296410 / 2 ^ 160) ≤ π := by rw [hp]; linarith
  have hi : π ≤ 6 * 2 ^ 62 * (165935075541487390153681296420001 / 1000 / 2 ^ 160) := by rw [hp]; linarith
  have r1 : √3 ≤ (7952612221854180428156873215033002147388781540663 / 2 ^ 160 + 1 / 2 ^ 92) / (6 * 2 ^ 62 * (165935075541487390153681296420001 / 1000 / 2 ^ 160)) := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  have r2 : (7952612221854180428156873215033002147388781540663 / 2 ^ 160 - 1 / 2 ^ 92) / (6 * 2 ^ 62 * (165935075541487390153681296410 / 2 ^ 160)) ≤ √3 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have k1 := mul_le_mul hi r1 (Real.sqrt_nonneg 3) (by positivity)
  have k2 := mul_le_mul lo r2 (by norm_num) Real.pi_pos.le
  rw [mul_div_cancel₀ _ (by positivity)] at k1 k2
  rw [abs_le]
  constructor <;> linarith

/-- The rounded quotient, for any numeral `p` near `2^160 π√3` and `D = 2^320`. -/
theorem o_num {su v p D : ℕ} {c : ℝ} (hp : |π * √3 - p * uu| ≤ 1 / 2 ^ 92) (hD : (D : ℝ) = 2 ^ 160 * 2 ^ 160) (hsu : su ≤ 90) (hc : |c| ≤ 1)
    (hv : |(v : ℝ) * uu - c| ≤ 512 * uu) : |(((2 ^ (su + 1) * p * v + 3 * D) / (6 * D) : ℕ) : ℝ) - 2 ^ (su + 1) * (4 * π * 1 / √3 / 8) * c| ≤ 1 := by
  have hD0 : 0 < D := by
    have : (0 : ℝ) < D := by rw [hD]; positivity
    exact_mod_cast this
  have h1 := Nat.div_mul_le_self (2 ^ (su + 1) * p * v + 3 * D) (6 * D)
  have h2 := (Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((2 ^ (su + 1) * p * v + 3 * D) / (6 * D))) (by positivity)).le
  generalize (2 ^ (su + 1) * p * v + 3 * D) / (6 * D) = d at *
  rw [← Nat.cast_le (α := ℝ)] at h1 h2
  push_cast at h1 h2
  have e : (2 : ℝ) ^ (su + 1) * p * v = 2 ^ (su + 1) / 6 * (p * uu * (v * uu)) * (6 * D) := by rw [hD]; unfold uu; field_simp
  have hD' : (0 : ℝ) < 6 * D := by positivity
  have k1 := le_of_mul_le_mul_right (by linarith : ((d : ℝ) - 1 / 2) * (6 * D) ≤ 2 ^ (su + 1) / 6 * (p * uu * (v * uu)) * (6 * D)) hD'
  have k2 := le_of_mul_le_mul_right (by linarith : 2 ^ (su + 1) / 6 * (p * uu * (v * uu)) * (6 * D) ≤ ((d : ℝ) + 1 / 2) * (6 * D)) hD'
  have h3 : 1 / √3 = √3 / 3 := by rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [show (2 : ℝ) ^ (su + 1) * (4 * π * 1 / √3 / 8) * c = 2 ^ (su + 1) / 6 * (3 * π * (1 / √3) * c) by ring, h3, show 3 * π * (√3 / 3) = π * √3 by ring]
  have hB : π * √3 ≤ 4 * 2 := mul_le_mul Real.pi_lt_four.le (by rw [Real.sqrt_le_left] <;> norm_num) (Real.sqrt_nonneg 3) (by norm_num)
  have hq : (2 : ℝ) ^ (su + 1) ≤ 2 ^ 91 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hu := uu_pos
  have hA : (0 : ℝ) ≤ p * uu := mul_nonneg (Nat.cast_nonneg p) hu.le
  have k : |p * uu * (v * uu) - π * √3 * c| ≤ 1 / 2 ^ 91 := by
    rw [show p * uu * (v * uu) - π * √3 * c = p * uu * (v * uu - c) - (π * √3 - p * uu) * c by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (p * uu), abs_mul (π * √3 - _), abs_of_nonneg hA]
    have m1 := mul_le_mul (by linarith [(abs_le.1 hp).1] : p * uu ≤ 9) hv (abs_nonneg _) (by norm_num)
    have m2 := mul_le_mul hp hc (abs_nonneg _) (by positivity)
    have m3 : 9 * (512 * uu) ≤ 1 / 2 ^ 92 := by unfold uu; norm_num
    linarith
  have m : 2 ^ (su + 1) / 6 * |p * uu * (v * uu) - π * √3 * c| ≤ 2 ^ 91 / 6 * (1 / 2 ^ 91) := by gcongr
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (su + 1) / 6), ← abs_mul, mul_sub] at m
  have := abs_le.1 m
  rw [abs_le]
  constructor <;> linarith

/-- **Piece 5.** The offsets for the circle of radius 1. -/
theorem offF_ok {Q : Par} (hsu : Q.su ≤ 90) {f : ℕ} (hf : f ≤ 3145728) : OffOK Q 1 (offF Q f) :=
  have hD : ((2 ^ 320 : ℕ) : ℝ) = 2 ^ 160 * 2 ^ 160 := (Nat.cast_pow 2 320).trans (by rw [Nat.cast_ofNat]; exact pow_add 2 160 160)
  have hp : |π * √3 - (7952612221854180428156873215033002147388781540663 : ℕ) * uu| ≤ 1 / 2 ^ 92 := by rw [Nat.cast_ofNat]; exact o_pi
  ⟨o_num hp hD hsu (Real.abs_cos_le_one _) (parts_of_norm (csU_err hf)).1, o_num hp hD hsu (Real.abs_sin_le_one _) (parts_of_norm (csU_err hf)).2⟩

end E99Hoop.Slim.S02
