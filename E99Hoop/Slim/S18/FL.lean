module

public import E99Hoop.Slim.S04.LevelStmt

@[expose] public section

/-!
# `fL` is `F - ex`

`flStmt : FLStmt`: the three functions of two corners are the three sides of `circSum_sides` (two of them turned by `2π`), and their shares of the
excess add up by `Σ sin 2Aᵢ = 4 Π sin Aᵢ`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

/-- `Bs` is a half opening of a side: what `circSum_sides` asks for. -/
theorem Bs_spec {R A : ℝ} (hR : R ≤ 1) (h : 1 / 2 ≤ R * Real.sin A ∧ R * Real.sin A ≤ 1) (h0 : 0 < A) (h1 : A < π) :
    |Bs R A| < π / 2 ∧ Real.cos (Bs R A) = R * Real.sin A := by
  rcases hR.lt_or_eq with hR | rfl
  · rw [Bs, if_pos hR]
    exact (arccos_side h.1 h.2).2.2
  · rw [Bs, if_neg (lt_irrefl _), one_mul, Real.cos_pi_div_two_sub]
    exact ⟨abs_lt.2 ⟨by linarith only [h1], by linarith only [h0]⟩, rfl⟩

/-- A side doesn't change when its direction goes once round. -/
theorem side_per (ws : List WaveCoef) (O : ℝ²) (R ψ A : ℝ) {B : ℝ} (hB : |B| < π / 2) (hc : Real.cos B = R * Real.sin A) :
    sideVal ws (O + (R * Real.cos A) • e (ψ + 2 * π)) (ψ + 2 * π + π / 2) B = sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) B := by
  rw [← chord_eq_sideVal ws O R (ψ + 2 * π) A hB hc, ← chord_eq_sideVal ws O R ψ A hB hc, show ψ + 2 * π - A = ψ - A + 2 * π by ring,
    show ψ + 2 * π + A = ψ + A + 2 * π by ring, e_add_two_pi, e_add_two_pi]

/-- `Gs` by the half arc and the middle direction. -/
theorem Gs_eq (ws : List WaveCoef) (O : ℝ²) (R : ℝ) {u v A ψ : ℝ} (hA : (v - u) / 2 = A) (hψ : (u + v) / 2 = ψ) :
    Gs ws O R u v = sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) (Bs R A) - R ^ 2 / 2 * Real.sin (2 * A) + √3 / 12 := by
  rw [Gs, hA, hψ, show v - u = 2 * A by linarith only [hA]]

/-- `Σ sin 2Aᵢ = 4 Π sin Aᵢ` for the angles of a triangle. -/
theorem sin_two_sum (A₁ A₂ : ℝ) : Real.sin (2 * A₁) + Real.sin (2 * A₂) + Real.sin (2 * (π - A₁ - A₂)) =
    4 * (Real.sin A₁ * Real.sin A₂ * Real.sin (π - A₁ - A₂)) := by
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add,
    Real.cos_add]
  linear_combination (-2 * Real.sin A₁ * Real.cos A₁) * Real.sin_sq_add_cos_sq A₂ + (-2 * Real.sin A₂ * Real.cos A₂) * Real.sin_sq_add_cos_sq A₁

/-- **`fL` is the sum round the triangle less the excess.** -/
theorem flStmt : FLStmt := by
  intro ws O α b₁ b₂ t hs
  obtain ⟨-, -, -, hR1, -⟩ := hs.basic
  obtain ⟨s1, s2, s3⟩ := hs.side
  obtain ⟨g0, g1, g2, g3, -⟩ := id hs
  have hpi := Real.pi_pos
  obtain ⟨B1, C1⟩ := Bs_spec hR1 s1 (by linarith only [g0, g1, hpi]) (by linarith only [g0, g2, g3, hpi])
  obtain ⟨B2, C2⟩ := Bs_spec hR1 s2 (by linarith only [g0, g2, hpi]) (by linarith only [g0, g1, g3, hpi])
  obtain ⟨B3, C3⟩ := Bs_spec hR1 s3 (by linarith only [g0, g3, hpi]) (by linarith only [g0, g1, g2, hpi])
  have m1 : t + 2 * α + 2 * b₂ + 2 * (π - (α + b₁) - (α + b₂)) + (α + b₁) = t - (α + b₁) + 2 * π := by ring
  have m2 : t + 2 * α + 2 * b₂ + 2 * (π - (α + b₁) - (α + b₂)) + 2 * (α + b₁) + (α + b₂) = t + (α + b₂) + 2 * π := by ring
  have G2 := Gs_eq ws O (circR α) (u := t) (v := t + 2 * α + 2 * b₂) (A := α + b₂) (ψ := t + (α + b₂)) (by ring) (by ring)
  have G3 := Gs_eq ws O (circR α) (u := t + 2 * α + 2 * b₂) (v := t - 2 * α - 2 * b₁ + 2 * π) (A := π - (α + b₁) - (α + b₂))
    (ψ := t + 2 * α + 2 * b₂ + (π - (α + b₁) - (α + b₂))) (by ring) (by ring)
  have G1 := Gs_eq ws O (circR α) (u := t - 2 * α - 2 * b₁) (v := t) (A := α + b₁) (ψ := t - (α + b₁)) (by ring) (by ring)
  rw [circSum_sides ws O _ α hs.2.2.2.2 B1 B2 B3 C1 C2 C3, m1, m2, side_per ws O (circR α) _ _ B1 C1, side_per ws O (circR α) _ _ B2 C2, fL, G2, G3, G1,
    excess]
  linear_combination (-(circR α ^ 2 / 2)) * sin_two_sum (α + b₁) (α + b₂)

end

end E99Hoop.Slim.S18
