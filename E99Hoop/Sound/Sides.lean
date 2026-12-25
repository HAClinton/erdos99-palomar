module

public import E99Hoop.Sound.Step

@[expose] public section

/-!
# The sum round a triangle as three sides, and the symmetries of a claim (push HSOUND)

* `chord_eq_sideVal`, `circSum_sides`: the sum round the triangle of a shape is the sum of three `sideVal`;
* `AngleShape.side`: a side has `1/2 ≤ R·sin A ≤ 1`, so `B = arccos(R·sin A)` lies in `[0, π/3]`;
* `Claim.rot`: a claim about `(A₁, A₂, A₃)` is one about `(A₂, A₃, A₁)`; `Claim.mono`;
* `claimSymm_R`, `claimSymm_A`: `ClaimSymm` for the two tables, from their mirrors;
* `claim_rhomb`, `claim_unit`: the two zero shapes have the margin 0.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

/- ### Three sides -/

/-- `Φ` on a chord of a circle, between the angles `ψ - A` and `ψ + A`. -/
theorem chord_eq_sideVal (ws : List WaveCoef) (O : ℝ²) (R ψ A : ℝ) {B : ℝ} (hB : |B| < π / 2) (hc : Real.cos B = R * Real.sin A) :
    tablePhi ws (O + R • e (ψ - A)) (O + R • e (ψ + A)) = sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) B := by
  rw [← tablePhi_eq_sideVal ws _ _ hB, hc]
  congr 1
  · apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.sin_add_pi_div_two]
      ring
  · apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring

/-- **The sum round the triangle of a shape as three sides.** Side `i` lies opposite `A_i`; `cos B_i = R·sin A_i` is half its length. -/
theorem circSum_sides (ws : List WaveCoef) (O : ℝ²) (ω α : ℝ) {A₁ A₂ A₃ B₁ B₂ B₃ : ℝ} (hs : A₁ + A₂ + A₃ = π)
    (h1 : |B₁| < π / 2) (h2 : |B₂| < π / 2) (h3 : |B₃| < π / 2) (c1 : Real.cos B₁ = circR α * Real.sin A₁)
    (c2 : Real.cos B₂ = circR α * Real.sin A₂) (c3 : Real.cos B₃ = circR α * Real.sin A₃) :
    circSum (tablePhi ws) O ω α A₁ A₃ =
      sideVal ws (O + (circR α * Real.cos A₃) • e (ω + A₃)) (ω + A₃ + π / 2) B₃ +
      sideVal ws (O + (circR α * Real.cos A₁) • e (ω + 2 * A₃ + A₁)) (ω + 2 * A₃ + A₁ + π / 2) B₁ +
      sideVal ws (O + (circR α * Real.cos A₂) • e (ω + 2 * A₃ + 2 * A₁ + A₂)) (ω + 2 * A₃ + 2 * A₁ + A₂ + π / 2) B₂ := by
  rw [← chord_eq_sideVal ws O _ _ _ h1 c1, ← chord_eq_sideVal ws O _ _ _ h2 c2, ← chord_eq_sideVal ws O _ _ _ h3 c3, circSum,
    show ω + A₃ - A₃ = ω by ring, show ω + A₃ + A₃ = ω + 2 * A₃ by ring, show ω + 2 * A₃ + A₁ - A₁ = ω + 2 * A₃ by ring,
    show ω + 2 * A₃ + A₁ + A₁ = ω + 2 * A₃ + 2 * A₁ by ring, show ω + 2 * A₃ + 2 * A₁ + A₂ - A₂ = ω + 2 * A₃ + 2 * A₁ by ring,
    show ω + 2 * A₃ + 2 * A₁ + A₂ + A₂ = ω + 2 * π by linarith, e_add_two_pi]

/-- Half a side: `1/2 ≤ R·sin A ≤ R`. -/
theorem _root_.E99Hoop.AngleShape.side {α A₁ A₂ A₃ : ℝ} (h : AngleShape α A₁ A₂ A₃) :
    (1 / 2 ≤ circR α * Real.sin A₁ ∧ circR α * Real.sin A₁ ≤ 1) ∧ (1 / 2 ≤ circR α * Real.sin A₂ ∧ circR α * Real.sin A₂ ≤ 1) ∧
      1 / 2 ≤ circR α * Real.sin A₃ ∧ circR α * Real.sin A₃ ≤ 1 := by
  obtain ⟨-, -, hR, hR1, hRs, s1, s2, s3⟩ := h.basic
  have key : ∀ A : ℝ, Real.sin α ≤ Real.sin A → 1 / 2 ≤ circR α * Real.sin A ∧ circR α * Real.sin A ≤ 1 := by
    intro A hA
    constructor
    · have := mul_le_mul_of_nonneg_left hA hR.le
      linarith
    · have := mul_le_mul_of_nonneg_left (Real.sin_le_one A) hR.le
      linarith
  exact ⟨key _ s1, key _ s2, key _ s3⟩

/-- `B = arccos c` for a half length `c ∈ [1/2, 1]`. -/
theorem arccos_side {c : ℝ} (h0 : 1 / 2 ≤ c) (h1 : c ≤ 1) :
    0 ≤ Real.arccos c ∧ Real.arccos c ≤ π / 3 ∧ |Real.arccos c| < π / 2 ∧ Real.cos (Real.arccos c) = c := by
  have h2 := Real.arccos_nonneg c
  have h3 : Real.arccos c ≤ π / 3 := by
    rw [← Real.arccos_cos (by positivity : 0 ≤ π / 3) (by linarith [Real.pi_pos]), Real.cos_pi_div_three]
    exact Real.arccos_le_arccos h0
  refine ⟨h2, h3, ?_, Real.cos_arccos (by linarith) h1⟩
  rw [abs_of_nonneg h2]
  linarith [Real.pi_pos]

/- ### Symmetries of a claim -/

theorem _root_.E99Hoop.PairCert.Claim.mono {Φ : ℝ² → ℝ² → ℝ} {α A₁ A₂ m m' : ℝ} (h : Claim Φ α A₁ A₂ m) (hm : m' ≤ m) : Claim Φ α A₁ A₂ m' :=
  fun O ω => (h O ω).trans (by linarith)

theorem excess_rot (α A₁ A₂ : ℝ) : excess α A₂ (π - A₁ - A₂) = excess α A₁ A₂ := by
  rw [excess, excess, show π - A₂ - (π - A₁ - A₂) = A₁ by ring]
  ring

/-- The angles may be turned round. -/
theorem _root_.E99Hoop.PairCert.Claim.rot {Φ : ℝ² → ℝ² → ℝ} {α A₁ A₂ m : ℝ} (h : Claim Φ α A₁ A₂ m) : Claim Φ α A₂ (π - A₁ - A₂) m := by
  intro O ω
  rw [excess_rot]
  refine le_trans (le_of_eq ?_) (h O (ω - 2 * (π - A₁ - A₂)))
  have e1 : e (ω - 2 * (π - A₁ - A₂)) = e (ω + 2 * A₁ + 2 * A₂) := by
    rw [← e_add_two_pi]
    congr 1
    ring
  rw [circSum, circSum, show π - A₂ - (π - A₁ - A₂) = A₁ by ring, e1, show ω - 2 * (π - A₁ - A₂) + 2 * (π - A₁ - A₂) = ω by ring]
  ring

/-- For an odd `Φ` with a mirror that turns the direction `θ` into `κ - θ` the order of two angles doesn't matter. -/
theorem claimSymm_of_mirror {Φ : ℝ² → ℝ² → ℝ} (hodd : ∀ p q : ℝ², Φ q p = -Φ p q) (σ : ℝ² → ℝ²) (κ : ℝ)
    (hσ : ∀ (O : ℝ²) (R θ : ℝ), σ (O + R • e θ) = σ O + R • e (κ - θ)) (hΦ : ∀ p q : ℝ², Φ (σ p) (σ q) = -Φ p q) : ClaimSymm Φ := by
  intro α A₁ A₂ m h O ω
  have h1 := h (σ O) (κ - ω - 2 * (π - A₁ - A₂))
  have hx : excess α A₂ A₁ = excess α A₁ A₂ := by
    rw [excess, excess, show π - A₂ - A₁ = π - A₁ - A₂ by ring]
    ring
  rw [hx]
  refine le_trans (le_of_eq ?_) h1
  have e1 : e (κ - ω - 2 * (π - A₁ - A₂) + 2 * (π - A₁ - A₂) + 2 * A₁) = e (κ - (ω + 2 * (π - A₂ - A₁) + 2 * A₂)) := by
    rw [← e_add_two_pi (κ - (ω + 2 * (π - A₂ - A₁) + 2 * A₂))]
    congr 1
    ring
  rw [circSum, circSum, e1, show κ - ω - 2 * (π - A₁ - A₂) + 2 * (π - A₁ - A₂) = κ - ω by ring,
    show κ - ω - 2 * (π - A₁ - A₂) = κ - (ω + 2 * (π - A₂ - A₁)) by ring, ← hσ, ← hσ, ← hσ, hΦ, hΦ, hΦ, ← hodd, ← hodd, ← hodd]
  ring

theorem claimSymm_A : ClaimSymm phiA := by
  refine claimSymm_of_mirror (tablePhi_odd _) mirX 0 (fun O R θ => ?_) phiA_mirror
  rw [mirX_add, mirX_smul]
  congr 2
  apply ext2 <;> simp

theorem claimSymm_R : ClaimSymm phiR := by
  refine claimSymm_of_mirror (tablePhi_odd _) (fun v => -mirX v) π (fun O R θ => ?_) phiR_mirror
  change -mirX (O + R • e θ) = -mirX O + R • e (π - θ)
  rw [mirX_add, mirX_smul, neg_add, ← smul_neg]
  congr 2
  apply ext2 <;> simp [Real.cos_pi_sub, Real.sin_pi_sub]

/- ### The two zero shapes -/

theorem circR_thirty : circR (π / 6) = 1 := by rw [circR, Real.sin_pi_div_six]; norm_num

theorem circR_sixty : circR (π / 3) = 1 / √3 := by
  rw [circR, Real.sin_pi_div_three]
  field_simp

/-- **The shape (1, 1, √3)** has the margin 0. -/
theorem claim_rhomb (ws : List WaveCoef) : Claim (tablePhi ws) (π / 6) (π / 6) (π / 6) 0 := by
  intro O ω
  have hx : excess (π / 6) (π / 6) (π / 6) = 0 := by
    rw [excess, circR_thirty, show π - π / 6 - π / 6 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_six, Real.sin_pi_div_three]
    ring
  rw [hx, sub_zero, circSum, circR_thirty, one_smul, one_smul, one_smul, show π - π / 6 - π / 6 = 2 * π / 3 by ring]
  -- the corners in the order: second, third, first
  have h := tablePhi_rhomb_triangle ws (O + e (ω + 2 * (2 * π / 3))) (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3)
  have k1 : O + e (ω + 2 * (2 * π / 3)) + e (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3) = O + e (ω + 2 * (2 * π / 3) + 2 * (π / 6)) := by
    have h1 := e_add_two_pi_div_three (ω + 2 * (2 * π / 3))
    rw [show ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3 = ω + 2 * (2 * π / 3) + π / 3 + π / 3 by ring, h1,
      show ω + 2 * (2 * π / 3) + 2 * (π / 6) = ω + 2 * (2 * π / 3) + π / 3 by ring]
    abel
  have k2 : O + e (ω + 2 * (2 * π / 3) + 2 * (π / 6)) + e (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3 + π / 3) = O + e ω := by
    have h1 := e_add_two_pi_div_three (ω + 2 * (2 * π / 3) + 2 * (π / 6))
    have h2 : e (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3) = e ω := by
      rw [← e_add_two_pi ω]
      congr 1
      ring
    rw [h1, h2]
    abel
  rw [k1, k2] at h
  linarith

/-- **The unit triangle** has the margin 0. -/
theorem claim_unit (ws : List WaveCoef) : Claim (tablePhi ws) (π / 3) (π / 3) (π / 3) 0 := by
  intro O ω
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := by positivity
  have hx : excess (π / 3) (π / 3) (π / 3) = 0 := by
    rw [excess, circR_sixty, show π - π / 3 - π / 3 = π / 3 by ring, Real.sin_pi_div_three, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linear_combination (√3 / 12) * h3
  rw [hx, sub_zero, circSum, circR_sixty, show π - π / 3 - π / 3 = π / 3 by ring]
  have h := tablePhi_unit_triangle ws (O + (1 / √3) • e ω) (ω + 5 * π / 6)
  have k : ∀ θ : ℝ, (1 / √3) • e θ + e (θ + 5 * π / 6) = (1 / √3) • e (θ + 2 * (π / 3)) := by
    intro θ
    have c1 : Real.cos (5 * π / 6) = -(√3 / 2) := by
      rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
    have s1 : Real.sin (5 * π / 6) = 1 / 2 := by rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
    have c2 : Real.cos (2 * (π / 3)) = -(1 / 2) := by
      rw [show 2 * (π / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have s2 : Real.sin (2 * (π / 3)) = √3 / 2 := by rw [show 2 * (π / 3) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    have h4 : 1 / √3 = √3 / 3 := by
      rw [div_eq_div_iff h30 (by norm_num)]
      linarith
    rw [h4]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, c1, s1, c2, s2]
      linear_combination (Real.sin θ / 6) * h3
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, c1, s1, c2, s2]
      linear_combination (-Real.cos θ / 6) * h3
  have k1 : O + (1 / √3) • e ω + e (ω + 5 * π / 6) = O + (1 / √3) • e (ω + 2 * (π / 3)) := by rw [add_assoc, k]
  have k2 : O + (1 / √3) • e ω + e (ω + 5 * π / 6 + π / 3) = O + (1 / √3) • e (ω + 2 * (π / 3) + 2 * (π / 3)) := by
    have h5 := k (ω + 2 * (π / 3))
    have h6 := e_add_two_pi_div_three (ω + 5 * π / 6)
    have h7 : e (ω + 2 * (π / 3) + 5 * π / 6) = e (ω + 5 * π / 6 + π / 3) - e (ω + 5 * π / 6) := by
      rw [← h6]
      congr 1
      ring
    rw [← h5, ← k, h7]
    abel
  rw [k1, k2] at h
  linarith

end

end E99Hoop.Sound
