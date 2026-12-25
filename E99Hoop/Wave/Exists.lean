module

public import E99Hoop.Wave.Tables
public import E99Hoop.Wave.Turn

@[expose] public section

/-!
# Corollary 3.6 from (C) for the two tables

* `wavesR`, `wavesA`: from (C) for the table, one constant `C` and, for every unit lattice as frame and each of its six row directions `θ`,
  a `Wave` with the vector `|P_R|·e(θ + 90°)`, resp. `|P_A|·e(θ)`;
* `existsWave_of_condC`: **from (C) for `Φ_R` and `Φ_A`, `ExistsWave 0.2044`**;
* `wave_across_row`: `.2124023` for a normal orthogonal to a row, from (C) for `Φ_R` alone.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

theorem pA_ge : (0.2110002 : ℝ) ≤ pA := by
  rw [pA, le_div_iff₀ (by norm_num)]
  linarith [Real.pi_gt_d6]

theorem pR_ge : (0.2124023 : ℝ) ≤ pR := by
  have h3 : √3 ≤ 1.7320509 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [pR, le_div_iff₀ (by positivity)]
  linarith [Real.pi_gt_d6]

/-- Table R in every frame. -/
theorem wavesR (hR : CondC phiR) : ∃ C : ℝ, ∀ (θ : ℝ) (o : ℝ²) (j : ℤ),
    Wave θ o (turnPhi (θ + j * (π / 3)) o phiR) (pR • e (θ + j * (π / 3) + π / 2)) C := by
  obtain ⟨C, hC⟩ := exists_preWave_table (tableR.map IntWave.toCoef)
  refine ⟨C, fun θ o j => Wave.turn_sixty j ?_⟩
  have h := hC.toWave hR (θ + j * (π / 3)) o
  rwa [tableP_R, rot_smul, rot_e, add_comm (π / 2)] at h

/-- Table A in every frame. -/
theorem wavesA (hA : CondC phiA) : ∃ C : ℝ, ∀ (θ : ℝ) (o : ℝ²) (j : ℤ),
    Wave θ o (turnPhi (θ + j * (π / 3)) o phiA) (pA • e (θ + j * (π / 3))) C := by
  obtain ⟨C, hC⟩ := exists_preWave_table (tableA.map IntWave.toCoef)
  refine ⟨C, fun θ o j => Wave.turn_sixty j ?_⟩
  have h := hC.toWave hA (θ + j * (π / 3)) o
  rwa [tableP_A, rot_smul, rot_e, zero_add] at h

/-- The 12 directions: every angle `x` is near a multiple of 60°, or near 30° plus one. -/
theorem twelve_directions (x : ℝ) :
    (∃ j : ℤ, (0.2044 : ℝ) ≤ pA * Real.cos (j * (π / 3) - x)) ∨ ∃ j : ℤ, (0.2044 : ℝ) ≤ pR * Real.cos (j * (π / 3) + π / 2 - x) := by
  obtain ⟨n, hn⟩ := exists_near x
  have h6 := tiltDist_le_pi_div_six x 0
  have h0 := tiltDist_nonneg x 0
  have hpi := Real.pi_lt_d6
  have hA := pA_ge
  have hR := pR_ge
  generalize tiltDist x 0 = d at *
  rcases le_total d 0.2497 with hd | hd
  · left
    refine ⟨n, ?_⟩
    rw [show (n : ℝ) * (π / 3) - x = -(x - n * (π / 3)) by ring, Real.cos_neg, ← Real.cos_abs, hn]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := d)
    have h2 : (0.9688 : ℝ) ≤ Real.cos d := by nlinarith
    calc (0.2044 : ℝ) ≤ 0.2110002 * 0.9688 := by norm_num
      _ ≤ pA * Real.cos d := mul_le_mul hA h2 (by norm_num) (by linarith)
  · right
    have h1 := Real.one_sub_sq_div_two_le_cos (x := π / 6 - d)
    have h2 : (0.96245 : ℝ) ≤ Real.cos (π / 6 - d) := by nlinarith
    have h3 : (0.2044 : ℝ) ≤ pR * Real.cos (π / 6 - d) := by
      calc (0.2044 : ℝ) ≤ 0.2124023 * 0.96245 := by norm_num
        _ ≤ pR * Real.cos (π / 6 - d) := mul_le_mul hR h2 (by norm_num) (by linarith)
    rcases abs_cases (x - n * (π / 3)) with ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨n - 1, ?_⟩
      rw [show ((n - 1 : ℤ) : ℝ) * (π / 3) + π / 2 - x = π / 6 - d by push_cast; linarith]
      exact h3
    · refine ⟨n - 2, ?_⟩
      rw [show ((n - 2 : ℤ) : ℝ) * (π / 3) + π / 2 - x = -(π / 6 - d) by push_cast; linarith, Real.cos_neg]
      exact h3

/-- **Corollary 3.6 with Proposition 3.3: from (C) for the two tables, a wave function with flux `≥ .2044` across every unit vector, for
every unit lattice as frame, all with one constant.** The two hypotheses are what the certificate has to supply. -/
theorem existsWave_of_condC (hR : CondC phiR) (hA : CondC phiA) : ExistsWave 0.2044 := by
  obtain ⟨C, hC⟩ := wavesR hR
  obtain ⟨D, hD⟩ := wavesA hA
  refine ⟨max C D, fun θ o ν hν => ?_⟩
  obtain ⟨φ, -, rfl⟩ := exists_e_eq hν
  rcases twelve_directions (φ - θ) with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨_, _, (hD θ o j).mono (le_max_right _ _), ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + j * (π / 3) - φ = j * (π / 3) - (φ - θ) by ring]
    exact hj
  · refine ⟨_, _, (hC θ o j).mono (le_max_left _ _), ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + j * (π / 3) + π / 2 - φ = j * (π / 3) + π / 2 - (φ - θ) by ring]
    exact hj

/-- **Corollary 3.6, second sentence:** for a normal orthogonal to a row the flux is `≥ .2124023`, from (C) for `Φ_R` alone. -/
theorem wave_across_row (hR : CondC phiR) : ∃ C : ℝ, ∀ (θ : ℝ) (o ν : ℝ²), ‖ν‖ = 1 → inner ℝ ν (e θ) = 0 →
    ∃ (Φ : ℝ² → ℝ² → ℝ) (P : ℝ²), Wave θ o Φ P C ∧ 0.2124023 ≤ inner ℝ P ν := by
  obtain ⟨C, hC⟩ := wavesR hR
  refine ⟨C, fun θ o ν hν h0 => ?_⟩
  obtain ⟨φ, -, rfl⟩ := exists_e_eq hν
  rw [inner_e_e] at h0
  have h1 : Real.sin (φ - θ) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (φ - θ)
    rw [h0] at this
    linarith
  have hR := pR_ge
  have h2 : (Real.sin (φ - θ) - 1) * (Real.sin (φ - θ) + 1) = 0 := by linarith [sq (Real.sin (φ - θ))]
  rcases mul_eq_zero.1 h2 with h | h
  · refine ⟨_, _, hC θ o 0, ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + ((0 : ℤ) : ℝ) * (π / 3) + π / 2 - φ = π / 2 - (φ - θ) by push_cast; ring,
      Real.cos_pi_div_two_sub, show Real.sin (φ - θ) = 1 by linarith, mul_one]
    exact hR
  · refine ⟨_, _, hC θ o 3, ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + ((3 : ℤ) : ℝ) * (π / 3) + π / 2 - φ = π / 2 - (φ - θ) + π by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_two_sub, show Real.sin (φ - θ) = -1 by linarith]
    linarith

end

end E99Hoop
