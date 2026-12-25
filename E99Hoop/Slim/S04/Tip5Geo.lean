module

public import E99Hoop.Slim.S04.Tip5Def
public import E99Hoop.Slim.S18.ArcB
public import E99Hoop.Slim.S18.FL
public import E99Hoop.Sound.Turn

@[expose] public section

/-!
# The turn error near the two tips: geometry

* `three_shape`: `fL` is the sum over the three sides of `three` less the excess; `three_tip_unit`, `three_tip_zero`: the sum round a tip triangle is 0;
* `near_unit`, `near_zero`: a shape near the unit triangle or near `(1, 1, √3)` lies side by side with a tip triangle that has the same apex and is turned by
  `(b₂ - b₁)/2`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04.Tip5

noncomputable section

namespace Geo_

/- ### The sums round the triangles -/

theorem sideT_move (ws : List WaveCoef) (O v : ℝ²) (c φ δ B t : ℝ) :
    sideT ws O (c • e φ + v) δ B t = sideVal ws (O + rot t v + c • e (t + φ)) (t + δ) B := by
  rw [sideT, rot_add, rot_smul, rot_e, add_comm φ t, add_assoc O, add_comm (rot t v)]

/-- `three` is the sum round the triangle of a shape: centre `O + rot t v`, turn `t + θ`. -/
theorem three_circ {α A₁ A₂ : ℝ} (hs : AngleShape α A₁ A₂ (π - A₁ - A₂)) (ws : List WaveCoef) (O v : ℝ²) (θ t : ℝ) :
    three ws O v (circR α) A₁ A₂ θ t = circSum (tablePhi ws) (O + rot t v) (t + θ + 2 * A₂) α A₁ (π - A₁ - A₂) := by
  obtain ⟨s1, s2, s3⟩ := hs.side
  obtain ⟨-, -, B1, C1⟩ := arccos_side s1.1 s1.2
  obtain ⟨-, -, B2, C2⟩ := arccos_side s2.1 s2.2
  obtain ⟨-, -, B3, C3⟩ := arccos_side s3.1 s3.2
  have m1 : t + θ + 2 * A₂ + 2 * (π - A₁ - A₂) + A₁ = t + (θ - A₁) + 2 * π := by ring
  have m2 : t + θ + 2 * A₂ + 2 * (π - A₁ - A₂) + 2 * A₁ + A₂ = t + (θ + A₂) + 2 * π := by ring
  have m3 : t + θ + 2 * A₂ + (π - A₁ - A₂) = t + (θ + π + A₂ - A₁) := by ring
  rw [circSum_sides ws _ _ α hs.2.2.2.2 B1 B2 B3 C1 C2 C3, m1, m2, m3, S18.side_per ws _ (circR α) _ _ B1 C1, S18.side_per ws _ (circR α) _ _ B2 C2]
  simp only [three, mY, mF, mX, dY, dF, dX, op, sideT_move]
  simp only [← add_assoc]
  ring

/-- The sum round the unit triangle is 0. -/
theorem circ_unit (ws : List WaveCoef) (O : ℝ²) (ω : ℝ) : circSum (tablePhi ws) O ω (π / 3) (π / 3) (π - π / 3 - π / 3) = 0 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := by positivity
  rw [circSum, circR_sixty, show π - π / 3 - π / 3 = π / 3 by ring]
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

/-- The sum round the shape `(1, 1, √3)` is 0. -/
theorem circ_zero (ws : List WaveCoef) (O : ℝ²) (ω : ℝ) : circSum (tablePhi ws) O ω (π / 6) (π / 6) (π - π / 6 - π / 6) = 0 := by
  rw [circSum, circR_thirty, one_smul, one_smul, one_smul, show π - π / 6 - π / 6 = 2 * π / 3 by ring]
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

/- ### The midpoints seen from the apex -/

theorem norm_e_sub_le (α β : ℝ) : ‖e α - e β‖ ≤ |α - β| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sub_sq_real, norm_e, norm_e, inner_e_e]
  have := Real.one_sub_sq_div_two_le_cos (x := α - β)
  linarith

theorem mY_apex (R A θ : ℝ) : mY R A θ = R • e θ + (R * Real.sin A) • e (dY A θ) := by
  have h := Real.sin_sq_add_cos_sq A
  rw [mY, dY]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination (R * Real.cos θ) * h
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination (R * Real.sin θ) * h

theorem mX_apex (R A θ : ℝ) : mX R A θ = R • e θ - (R * Real.sin A) • e (dX A θ) := by
  have h := Real.sin_sq_add_cos_sq A
  rw [mX, dX]
  apply ext2
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    linear_combination (R * Real.cos θ) * h
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    linear_combination (R * Real.sin θ) * h

theorem mF_apex (R A₁ A₂ θ : ℝ) :
    mF R A₁ A₂ θ = R • e θ + (R * Real.sin A₂) • e (dY A₂ θ) - (R * Real.sin A₁) • e (dX A₁ θ) := by
  have h1 := Real.sin_sq_add_cos_sq A₁
  have h2 := Real.sin_sq_add_cos_sq A₂
  rw [mF, dY, dX]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
    linear_combination (R * (Real.cos θ * Real.cos A₂ ^ 2 - Real.sin θ * Real.cos A₂ * Real.sin A₂)) * h1 +
      (R * (Real.cos θ * (1 - Real.sin A₁ ^ 2) + Real.sin θ * Real.cos A₁ * Real.sin A₁)) * h2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
    linear_combination (R * (Real.sin θ * Real.cos A₂ ^ 2 + Real.cos θ * Real.cos A₂ * Real.sin A₂)) * h1 +
      (R * (Real.sin θ * (1 - Real.sin A₁ ^ 2) - Real.cos θ * Real.cos A₁ * Real.sin A₁)) * h2

theorem dist_seg (r d d' : ℝ) : 2 * ‖r • e d - (1 / 2 : ℝ) • e d'‖ ≤ |2 * r - 1| + |d - d'| := by
  have h1 : r • e d - (1 / 2 : ℝ) • e d' = (r - 1 / 2) • e d + (1 / 2 : ℝ) • (e d - e d') := by
    rw [sub_smul, smul_sub]
    abel
  have h2 := norm_add_le ((r - 1 / 2) • e d) ((1 / 2 : ℝ) • (e d - e d'))
  have h3 : ‖(1 / 2 : ℝ) • (e d - e d')‖ = 1 / 2 * ‖e d - e d'‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h4 : |2 * r - 1| = 2 * |r - 1 / 2| := by
    rw [show 2 * r - 1 = 2 * (r - 1 / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h3, norm_e_mul] at h2
  rw [h1, h4]
  linarith [norm_e_sub_le d d']

theorem nY {R₀ α₀ : ℝ} (h₀ : R₀ * Real.sin α₀ = 1 / 2) (R A θ : ℝ) :
    2 * ‖mY R A 0 - (mY R₀ α₀ θ + (R • e 0 - R₀ • e θ))‖ ≤ |2 * (R * Real.sin A) - 1| + |dY A 0 - dY α₀ θ| := by
  have h : mY R A 0 - (mY R₀ α₀ θ + (R • e 0 - R₀ • e θ)) = (R * Real.sin A) • e (dY A 0) - (1 / 2 : ℝ) • e (dY α₀ θ) := by
    rw [mY_apex, mY_apex, h₀]
    abel
  rw [h]
  exact dist_seg _ _ _

theorem nX {R₀ α₀ : ℝ} (h₀ : R₀ * Real.sin α₀ = 1 / 2) (R A θ : ℝ) :
    2 * ‖mX R A 0 - (mX R₀ α₀ θ + (R • e 0 - R₀ • e θ))‖ ≤ |2 * (R * Real.sin A) - 1| + |dX A 0 - dX α₀ θ| := by
  have h : mX R A 0 - (mX R₀ α₀ θ + (R • e 0 - R₀ • e θ)) = (1 / 2 : ℝ) • e (dX α₀ θ) - (R * Real.sin A) • e (dX A 0) := by
    rw [mX_apex, mX_apex, h₀]
    abel
  rw [h, norm_sub_rev]
  exact dist_seg _ _ _

theorem nF {R₀ α₀ : ℝ} (h₀ : R₀ * Real.sin α₀ = 1 / 2) (R A₁ A₂ θ : ℝ) :
    2 * ‖mF R A₁ A₂ 0 - (mF R₀ α₀ α₀ θ + (R • e 0 - R₀ • e θ))‖ ≤
      (|2 * (R * Real.sin A₂) - 1| + |dY A₂ 0 - dY α₀ θ|) + (|2 * (R * Real.sin A₁) - 1| + |dX A₁ 0 - dX α₀ θ|) := by
  have h : mF R A₁ A₂ 0 - (mF R₀ α₀ α₀ θ + (R • e 0 - R₀ • e θ)) = ((R * Real.sin A₂) • e (dY A₂ 0) - (1 / 2 : ℝ) • e (dY α₀ θ)) -
      ((R * Real.sin A₁) • e (dX A₁ 0) - (1 / 2 : ℝ) • e (dX α₀ θ)) := by
    rw [mF_apex, mF_apex, h₀]
    abel
  rw [h]
  have h1 := norm_sub_le ((R * Real.sin A₂) • e (dY A₂ 0) - (1 / 2 : ℝ) • e (dY α₀ θ)) ((R * Real.sin A₁) • e (dX A₁ 0) - (1 / 2 : ℝ) • e (dX α₀ θ))
  linarith [dist_seg (R * Real.sin A₂) (dY A₂ 0) (dY α₀ θ), dist_seg (R * Real.sin A₁) (dX A₁ 0) (dX α₀ θ)]

theorem v_norm {R₀ : ℝ} (h₀ : 0 ≤ R₀) (R θ : ℝ) : ‖R • e 0 - R₀ • e θ‖ ≤ |R - R₀| + R₀ * |θ| := by
  have h1 : R • e 0 - R₀ • e θ = (R - R₀) • e 0 + R₀ • (e 0 - e θ) := by
    rw [sub_smul, smul_sub]
    abel
  have h2 := norm_add_le ((R - R₀) • e 0) (R₀ • (e 0 - e θ))
  have h3 : ‖R₀ • (e 0 - e θ)‖ = R₀ * ‖e 0 - e θ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀]
  have h4 := norm_e_sub_le 0 θ
  rw [zero_sub, abs_neg] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 h₀
  rw [h3, norm_e_mul] at h2
  rw [h1]
  linarith

/- ### The openings -/

theorem op_at {R α : ℝ} (h : R * Real.sin α = 1 / 2) : op R α = π / 3 := by
  rw [op, h, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem op_far {R α : ℝ} (h : R * Real.sin α = 1 / 2) (h0 : 0 ≤ α) (h1 : α ≤ π) : op R (π - α - α) = α := by
  have h2 : R * Real.sin (π - α - α) = Real.cos α := by
    rw [show π - α - α = π - 2 * α by ring, Real.sin_pi_sub, Real.sin_two_mul]
    linear_combination (2 * Real.cos α) * h
  rw [op, h2, Real.arccos_cos h0 h1]

theorem sin_ge {α A : ℝ} (h0 : 0 ≤ α) (hA : α ≤ A) (hA' : A ≤ π - α) : Real.sin α ≤ Real.sin A := by
  have hpi := Real.pi_pos
  rcases le_total A (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hA
  · rw [← Real.sin_pi_sub A]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

theorem arc1_le {R κ A : ℝ} (h0 : 0 < R) (h1 : R < 1) (hκ : 0 ≤ κ) (h : (R * Real.cos A) ^ 2 ≤ κ ^ 2 * (1 - (R * Real.sin A) ^ 2)) :
    |S18.arc1 R A| ≤ κ := by
  have hp : 0 < 1 - (R * Real.sin A) ^ 2 := S18.aco_pos h0 h1 A
  have hq := Real.sqrt_pos.2 hp
  have h2 : |R * Real.cos A| ≤ κ * √(1 - (R * Real.sin A) ^ 2) := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hκ hq.le)
    rw [mul_pow κ, Real.sq_sqrt hp.le]
    exact h
  have h3 : S18.arc1 R A = -(R * Real.cos A / √(1 - (R * Real.sin A) ^ 2)) := rfl
  rw [h3, abs_neg, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact h2

theorem op_lip {R κ lo hi x y : ℝ} (h0 : 0 < R) (h1 : R < 1) (hκ : 0 ≤ κ)
    (h : ∀ A : ℝ, lo ≤ A → A ≤ hi → (R * Real.cos A) ^ 2 ≤ κ ^ 2 * (1 - (R * Real.sin A) ^ 2)) (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    |op R x - op R y| ≤ κ * |x - y| := by
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun A : ℝ => Real.arccos (R * Real.sin A)) (f' := S18.arc1 R) (C := κ)
    (s := Set.Icc lo hi) (x := y) (y := x) (fun z _ => ((S18.arcStmt R h0 h1).d1 z).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact arc1_le h0 h1 hκ (h z hz.1 hz.2)) (convex_Icc lo hi) hy hx
  simp only [Real.norm_eq_abs] at k
  exact k

theorem op_one {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ π) : op 1 A = |π / 2 - A| := by
  have hpi := Real.pi_pos
  have h2 : |π / 2 - A| ≤ π := abs_le.2 ⟨by linarith, by linarith⟩
  rw [op, one_mul, ← Real.cos_pi_div_two_sub, ← Real.cos_abs (π / 2 - A), Real.arccos_cos (abs_nonneg _) h2]

theorem op_one_lip {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ π) (hy : 0 ≤ y ∧ y ≤ π) : |op 1 x - op 1 y| ≤ |x - y| := by
  rw [op_one hx.1 hx.2, op_one hy.1 hy.2]
  have h1 := abs_sub_abs_le_abs_sub (π / 2 - x) (π / 2 - y)
  have h2 := abs_sub_abs_le_abs_sub (π / 2 - y) (π / 2 - x)
  rw [show π / 2 - x - (π / 2 - y) = -(x - y) by ring, abs_neg] at h1
  rw [show π / 2 - y - (π / 2 - x) = x - y by ring] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The opening changes at most as fast as the half arc. -/
theorem lip_one {R α x y : ℝ} (h0 : 0 < R) (h1 : R ≤ 1) (hα : 0 ≤ α) (hx : α ≤ x ∧ x ≤ π - α) (hy : α ≤ y ∧ y ≤ π - α) :
    |op R x - op R y| ≤ |x - y| := by
  rcases h1.lt_or_eq with h1 | rfl
  · have h5 : ∀ A : ℝ, α ≤ A → A ≤ π - α → (R * Real.cos A) ^ 2 ≤ 1 ^ 2 * (1 - (R * Real.sin A) ^ 2) := by
      intro A _ _
      have h2 := Real.sin_sq_add_cos_sq A
      have h3 : (R * Real.cos A) ^ 2 + (R * Real.sin A) ^ 2 = R ^ 2 := by linear_combination R ^ 2 * h2
      have h4 : R ^ 2 ≤ 1 := by nlinarith
      linarith
    have k := op_lip h0 h1 zero_le_one h5 hx hy
    rwa [one_mul] at k
  · exact op_one_lip ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- Near the unit triangle half as fast. -/
theorem lip_half {R α x y : ℝ} (h0 : 0 < R) (h1 : R ^ 2 ≤ 7 / 16) (hs : R * Real.sin α = 1 / 2) (hα : 0 ≤ α) (hx : α ≤ x ∧ x ≤ π - α)
    (hy : α ≤ y ∧ y ≤ π - α) : |op R x - op R y| ≤ 1 / 2 * |x - y| := by
  refine op_lip (lo := α) (hi := π - α) h0 (by nlinarith) (by norm_num) (fun A ha hb => ?_) hx hy
  have h2 := Real.sin_sq_add_cos_sq A
  have h3 : (R * Real.cos A) ^ 2 + (R * Real.sin A) ^ 2 = R ^ 2 := by linear_combination R ^ 2 * h2
  have h4 := mul_le_mul_of_nonneg_left (sin_ge hα ha hb) h0.le
  rw [hs] at h4
  have h5 : 1 / 4 ≤ (R * Real.sin A) ^ 2 := by nlinarith
  linarith

/- ### The radii -/

theorem nsq (x φ c ψ : ℝ) : ‖x • e φ + c • e ψ‖ ^ 2 = x ^ 2 + c ^ 2 + 2 * x * c * Real.cos (φ - ψ) := by
  rw [norm_sq_eq, Real.cos_sub]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord]
  linear_combination x ^ 2 * Real.sin_sq_add_cos_sq φ + c ^ 2 * Real.sin_sq_add_cos_sq ψ

theorem stepR {x φ c ψ P : ℝ} (hP : 0 ≤ P) (h : 4 * (x ^ 2 + c ^ 2 + 2 * x * c * Real.cos (φ - ψ)) ≤ P ^ 2) : 2 * ‖x • e φ + c • e ψ‖ ≤ P := by
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hP)
  rw [mul_pow, nsq]
  linarith

theorem rad_of {x φ B P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h1 : 4 * (x ^ 2 + 1 / 4 - x * Real.sin B) ≤ P ^ 2)
    (h2 : 4 * (x ^ 2 + 1 / 4 + x * Real.sin B) ≤ Q ^ 2) : Rad (x • e φ) (φ + π / 2) B P Q := by
  have c1 : Real.cos (φ - (φ + π / 2 - B)) = Real.sin B := by
    rw [show φ - (φ + π / 2 - B) = -(π / 2 - B) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have c2 : Real.cos (φ - (φ + π / 2 + B)) = -Real.sin B := by
    rw [show φ - (φ + π / 2 + B) = -(B + π / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]
  have m : ∀ ψ : ℝ, x • e φ - (1 / 2 : ℝ) • e ψ = x • e φ + (-(1 / 2 : ℝ)) • e ψ := fun ψ => by rw [neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [m]
    exact stepR hP (by rw [c1]; linarith)
  · exact stepR hQ (by rw [c1]; linarith)
  · rw [m]
    exact stepR hQ (by rw [c2]; linarith)
  · exact stepR hP (by rw [c2]; linarith)

theorem rad_shift {m v : ℝ²} {δ B P Q P' Q' ε : ℝ} (h : Rad m δ B P Q) (hv : 2 * ‖v‖ ≤ ε) (hP : P + ε ≤ P') (hQ : Q + ε ≤ Q') :
    Rad (m + v) δ B P' Q' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have k1 : ∀ w : ℝ², ‖m + v - w‖ ≤ ‖m - w‖ + ‖v‖ := fun w => by
    rw [show m + v - w = m - w + v by abel]
    exact norm_add_le _ _
  have k2 : ∀ w : ℝ², ‖m + v + w‖ ≤ ‖m + w‖ + ‖v‖ := fun w => by
    rw [show m + v + w = m + w + v by abel]
    exact norm_add_le _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [k1 ((1 / 2 : ℝ) • e (δ - B))]
  · linarith [k2 ((1 / 2 : ℝ) • e (δ - B))]
  · linarith [k1 ((1 / 2 : ℝ) • e (δ + B))]
  · linarith [k2 ((1 / 2 : ℝ) • e (δ + B))]

theorem rad_facts {R A : ℝ} (h0 : 1 / 2 ≤ R * Real.sin A) (h1 : R * Real.sin A ≤ 1) (hR : R ^ 2 ≤ 1) :
    0 ≤ Real.sin (op R A) ∧ Real.sin (op R A) ^ 2 ≤ 3 / 4 ∧ (R * Real.cos A) ^ 2 ≤ R ^ 2 - 1 / 4 ∧ (R * Real.cos A) ^ 2 ≤ Real.sin (op R A) ^ 2 := by
  obtain ⟨b0, -, -, hc⟩ := arccos_side h0 h1
  have e1 : (R * Real.cos A) ^ 2 = R ^ 2 - (R * Real.sin A) ^ 2 := by linear_combination R ^ 2 * Real.sin_sq_add_cos_sq A
  have e2 := Real.sin_sq_add_cos_sq (op R A)
  have e3 : Real.cos (op R A) = R * Real.sin A := hc
  rw [e3] at e2
  have e4 : 1 / 4 ≤ (R * Real.sin A) ^ 2 := by nlinarith
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi b0 (Real.arccos_le_pi _), by linarith, by linarith, by linarith⟩

/-- The radii of a side of a shape that has the centre on its inner side. -/
theorem radPos {R A P Q : ℝ} (φ : ℝ) (h0 : 1 / 2 ≤ R * Real.sin A) (h1 : R * Real.sin A ≤ 1) (hR : R ^ 2 ≤ 1) (hx : 0 ≤ R * Real.cos A) (hP : 1 ≤ P)
    (hQ : 0 ≤ Q) (hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ R ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ Q ^ 2) :
    Rad ((R * Real.cos A) • e φ) (φ + π / 2) (op R A) P Q := by
  obtain ⟨f0, f1, f2, f3⟩ := rad_facts h0 h1 hR
  have f4 := (le_abs_self _).trans (abs_le_of_sq_le_sq f3 f0)
  refine rad_of (by linarith) hQ ?_ (hq _ _ hx f0 f2 f1)
  have f5 := mul_le_mul_of_nonneg_left f4 hx
  have f6 : 1 ≤ P ^ 2 := by nlinarith
  have f7 : (R * Real.cos A) ^ 2 = R * Real.cos A * (R * Real.cos A) := sq _
  linarith

/-- The radii of a side of a shape that has the centre on its outer side. -/
theorem radNeg {R A P Q : ℝ} (φ : ℝ) (h0 : 1 / 2 ≤ R * Real.sin A) (h1 : R * Real.sin A ≤ 1) (hR : R ^ 2 ≤ 1) (hx : R * Real.cos A ≤ 0) (hP : 1 ≤ P)
    (hQ : 0 ≤ Q) (hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ R ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ Q ^ 2) :
    Rad ((R * Real.cos A) • e φ) (φ + π / 2) (op R A) Q P := by
  obtain ⟨f0, f1, f2, f3⟩ := rad_facts h0 h1 hR
  have f4 := (neg_le_abs _).trans (abs_le_of_sq_le_sq f3 f0)
  have hx' : 0 ≤ -(R * Real.cos A) := by linarith
  have k := hq (-(R * Real.cos A)) _ hx' f0 (by rw [neg_sq]; exact f2) f1
  rw [neg_sq] at k
  refine rad_of hQ (by linarith) (by linarith) ?_
  have f5 := mul_le_mul_of_nonneg_left f4 hx'
  have f6 : 1 ≤ P ^ 2 := by nlinarith
  have f7 : (R * Real.cos A) ^ 2 = -(R * Real.cos A) * -(R * Real.cos A) := by ring
  linarith

/- ### The tip triangles -/

theorem circR_mul {α : ℝ} (h : Real.sin α ≠ 0) : circR α * Real.sin α = 1 / 2 := by
  rw [circR]
  field_simp

theorem tipU_mul : circR (π / 3) * Real.sin (π / 3) = 1 / 2 := circR_mul (by rw [Real.sin_pi_div_three]; positivity)
theorem tipZ_mul : circR (π / 6) * Real.sin (π / 6) = 1 / 2 := circR_mul (by rw [Real.sin_pi_div_six]; norm_num)

theorem r_mul : circR (π / 3) * √3 = 1 := by
  have h := tipU_mul
  rw [Real.sin_pi_div_three] at h
  linarith

theorem r_sq : circR (π / 3) ^ 2 = 1 / 3 := by
  rw [circR_sixty, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem tipU {A : ℝ} (hA : A = π / 3) (φ : ℝ) :
    Rad ((circR (π / 3) * Real.cos A) • e φ) (φ + π / 2) (op (circR (π / 3)) A) (289 / 500) (191 / 125) := by
  rw [hA, op_at tipU_mul]
  have h1 := r_mul
  have h2 := r_sq
  refine rad_of (by norm_num) (by norm_num) ?_ ?_
  · rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith
  · rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith

theorem tipZ (φ : ℝ) :
    Rad ((circR (π / 6) * Real.cos (π / 6)) • e φ) (φ + π / 2) (op (circR (π / 6)) (π / 6)) 1 (1323 / 500) := by
  rw [op_at tipZ_mul, circR_thirty, one_mul]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine rad_of (by norm_num) (by norm_num) ?_ ?_
  · rw [Real.cos_pi_div_six, Real.sin_pi_div_three]
    nlinarith
  · rw [Real.cos_pi_div_six, Real.sin_pi_div_three]
    nlinarith

theorem tipZF (φ : ℝ) :
    Rad ((circR (π / 6) * Real.cos (π - π / 6 - π / 6)) • e φ) (φ + π / 2) (op (circR (π / 6)) (π - π / 6 - π / 6)) (1323 / 500) 1 := by
  have hpi := Real.pi_pos
  rw [op_far tipZ_mul (by positivity) (by linarith), circR_thirty, one_mul, show π - π / 6 - π / 6 = π - π / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  refine rad_of (by norm_num) (by norm_num) ?_ ?_
  · rw [Real.sin_pi_div_six]
    norm_num
  · rw [Real.sin_pi_div_six]
    norm_num

/- ### Both cases at once -/

/-- `0 ≤ 2R·sin(α + b) - 1 ≤ 2R·cos α·b`. -/
theorem chord_le {R α b c : ℝ} (hR : 0 < R) (hs : R * Real.sin α = 1 / 2) (hα : 0 ≤ α) (hα' : α ≤ π / 2) (hb : 0 ≤ b) (hb' : α + b ≤ π - α)
    (hc : 2 * (R * Real.cos α) ≤ c) : |2 * (R * Real.sin (α + b)) - 1| ≤ c * b := by
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left (sin_ge hα (by linarith : α ≤ α + b) hb') hR.le
  rw [hs] at h1
  have s0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith)
  have c0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hα'
  have h2 : Real.sin (α + b) ≤ Real.sin α + Real.cos α * b := by
    rw [Real.sin_add]
    have h3 := mul_le_mul_of_nonneg_left (Real.cos_le_one b) s0
    have h4 := mul_le_mul_of_nonneg_left (Real.sin_le hb) c0
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 hR.le
  have h6 : R * (Real.sin α + Real.cos α * b) = 1 / 2 + R * Real.cos α * b := by rw [mul_add, hs]; ring
  have h7 := mul_le_mul_of_nonneg_right hc hb
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem near_core {Z₁ Z₂ α₀ α b₁ b₂ c D β₁ β₂ β₃ U W : ℝ} (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)))
    (h₀ : circR α₀ * Real.sin α₀ = 1 / 2) (hc : 2 * (circR α * Real.cos α) ≤ c) (hD : |α - α₀ + (b₁ + b₂) / 2| ≤ D)
    (hB2 : |op (circR α) (α + b₂) - op (circR α₀) α₀| ≤ β₂) (hB1 : |op (circR α) (α + b₁) - op (circR α₀) α₀| ≤ β₁)
    (hB3 : |op (circR α) (π - (α + b₁) - (α + b₂)) - op (circR α₀) (π - α₀ - α₀)| ≤ β₃)
    (rY : Rad (mY (circR α) (α + b₂) 0) (dY (α + b₂) 0) (op (circR α) (α + b₂)) Z₁ Z₂ ∧
      Rad (mY (circR α₀) α₀ ((b₂ - b₁) / 2) + (circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2))) (dY α₀ ((b₂ - b₁) / 2)) (op (circR α₀) α₀) Z₁ Z₂)
    (rX : Rad (mX (circR α) (α + b₁) 0) (dX (α + b₁) 0) (op (circR α) (α + b₁)) Z₁ Z₂ ∧
      Rad (mX (circR α₀) α₀ ((b₂ - b₁) / 2) + (circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2))) (dX α₀ ((b₂ - b₁) / 2)) (op (circR α₀) α₀) Z₁ Z₂)
    (rF : (Rad (mF (circR α) (α + b₁) (α + b₂) 0) (dF (α + b₁) (α + b₂) 0) (op (circR α) (π - (α + b₁) - (α + b₂))) Z₁ Z₂ ∧
        Rad (mF (circR α₀) α₀ α₀ ((b₂ - b₁) / 2) + (circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2))) (dF α₀ α₀ ((b₂ - b₁) / 2))
          (op (circR α₀) (π - α₀ - α₀)) Z₁ Z₂) ∨
      (Rad (mF (circR α) (α + b₁) (α + b₂) 0) (dF (α + b₁) (α + b₂) 0) (op (circR α) (π - (α + b₁) - (α + b₂))) Z₂ Z₁ ∧
        Rad (mF (circR α₀) α₀ α₀ ((b₂ - b₁) / 2) + (circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2))) (dF α₀ α₀ ((b₂ - b₁) / 2))
          (op (circR α₀) (π - α₀ - α₀)) Z₂ Z₁))
    (hU : 2 * D + β₁ + β₂ + β₃ + (b₁ + b₂) / 2 ≤ U) (hW : 6 * D + β₁ + β₂ + β₃ + (b₁ + b₂) / 2 + 2 * (c * (b₁ + b₂)) ≤ W) :
    TipNear Z₁ Z₂ α₀ α b₁ b₂ U W := by
  have hpi := Real.pi_pos
  obtain ⟨hα, -, hR, -, hRs, -⟩ := h.basic
  obtain ⟨g0, g1, g2, g3, -⟩ := id h
  have hs : circR α * Real.sin α = 1 / 2 := by linarith
  have x2 : |2 * (circR α * Real.sin (α + b₂)) - 1| ≤ c * b₂ := chord_le hR hs (by linarith) (by linarith) (by linarith) (by linarith) hc
  have x1 : |2 * (circR α * Real.sin (α + b₁)) - 1| ≤ c * b₁ := chord_le hR hs (by linarith) (by linarith) (by linarith) (by linarith) hc
  have d2 : |dY (α + b₂) 0 - dY α₀ ((b₂ - b₁) / 2)| ≤ D := by
    rw [dY, dY, show 0 + (α + b₂) + π / 2 - ((b₂ - b₁) / 2 + α₀ + π / 2) = α - α₀ + (b₁ + b₂) / 2 by ring]
    exact hD
  have d1 : |dX (α + b₁) 0 - dX α₀ ((b₂ - b₁) / 2)| ≤ D := by
    rw [dX, dX, show 0 - (α + b₁) + π / 2 - ((b₂ - b₁) / 2 - α₀ + π / 2) = -(α - α₀ + (b₁ + b₂) / 2) by ring, abs_neg]
    exact hD
  have d3 : |dF (α + b₁) (α + b₂) 0 - dF α₀ α₀ ((b₂ - b₁) / 2)| ≤ (b₁ + b₂) / 2 := by
    rw [dF, dF, show 0 + π + (α + b₂) - (α + b₁) + π / 2 - ((b₂ - b₁) / 2 + π + α₀ - α₀ + π / 2) = (b₂ - b₁) / 2 by ring]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have n2 := nY h₀ (circR α) (α + b₂) ((b₂ - b₁) / 2)
  have n1 := nX h₀ (circR α) (α + b₁) ((b₂ - b₁) / 2)
  have n3 := nF h₀ (circR α) (α + b₁) (α + b₂) ((b₂ - b₁) / 2)
  refine ⟨(b₂ - b₁) / 2, circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2), D + β₂, (b₁ + b₂) / 2 + β₃, D + β₁, c * b₂ + D + (D + β₂),
    c * b₁ + c * b₂ + 2 * D + ((b₁ + b₂) / 2 + β₃), c * b₁ + D + (D + β₁), ⟨?_, ?_, Or.inl rY⟩, ⟨?_, ?_, rF⟩, ⟨?_, ?_, Or.inl rX⟩, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end Geo_

open Geo_

/-- **`fL` is the sum over the three turning sides less the excess.** -/
theorem three_shape (ws : List WaveCoef) (O : ℝ²) {α b₁ b₂ : ℝ} (t : ℝ) (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) :
    fL ws O α t (2 * b₁) (2 * b₂) = three ws O 0 (circR α) (α + b₁) (α + b₂) 0 t - excess α (α + b₁) (α + b₂) := by
  have h1 := S18.flStmt ws O α b₁ b₂ t h
  have e1 : O + rot t 0 = O := by simp [rot]
  have e2 : t + 0 + 2 * (α + b₂) = t + 2 * α + 2 * b₂ := by ring
  rw [h1, three_circ h, e1, e2]

/-- **The sum round the unit triangle**, at every centre and turn. -/
theorem three_tip_unit (ws : List WaveCoef) (O v : ℝ²) (θ t : ℝ) : three ws O v (circR (π / 3)) (π / 3) (π / 3) θ t = 0 := by
  have hpi := Real.pi_pos
  have h : AngleShape (π / 3) (π / 3) (π / 3) (π - π / 3 - π / 3) := ⟨by linarith, le_rfl, le_rfl, by linarith, by ring⟩
  rw [three_circ h]
  exact circ_unit ws _ _

/-- **The sum round the shape `(1, 1, √3)`**, at every centre and turn. -/
theorem three_tip_zero (ws : List WaveCoef) (O v : ℝ²) (θ t : ℝ) : three ws O v (circR (π / 6)) (π / 6) (π / 6) θ t = 0 := by
  have hpi := Real.pi_pos
  have h : AngleShape (π / 6) (π / 6) (π / 6) (π - π / 6 - π / 6) := ⟨le_rfl, le_rfl, le_rfl, by linarith, by ring⟩
  rw [three_circ h]
  exact circ_zero ws _ _

/-- **Near the shape `(1, 1, √3)`.** -/
theorem near_zero {α b₁ b₂ : ℝ} (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) (hα : α ≤ π / 6 + π / 180)
    (hs : b₁ + b₂ ≤ π / 180) :
    TipNear (27 / 25) (273 / 100) (π / 6) α b₁ b₂ (3 * (α - π / 6) + 7 / 2 * (b₁ + b₂)) (7 * (α - π / 6) + 9 * (b₁ + b₂)) := by
  have hpi := Real.pi_pos
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨hα3, -, hR, hR1, hRs, -⟩ := h.basic
  obtain ⟨s1, s2, s3⟩ := h.side
  obtain ⟨g0, g1, g2, g3, -⟩ := id h
  have b1 : 0 ≤ b₁ := by linarith
  have b2 : 0 ≤ b₂ := by linarith
  have hsα : circR α * Real.sin α = 1 / 2 := by linarith
  have hR2 : circR α ^ 2 ≤ 1 := by nlinarith
  -- the radius
  have hR3 : 9704 / 10000 ≤ circR α := by
    have k1 : Real.sin α ≤ 5152 / 10000 := by
      have k2 : Real.sin α = 1 / 2 * Real.cos (α - π / 6) + √3 / 2 * Real.sin (α - π / 6) := by
        rw [← Real.sin_pi_div_six, ← Real.cos_pi_div_six, ← Real.sin_add]
        congr 1
        ring
      have k3 := Real.cos_le_one (α - π / 6)
      have k4 := Real.sin_le (by linarith : 0 ≤ α - π / 6)
      have k5 : √3 ≤ 17321 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have k6 := Real.sqrt_nonneg 3
      have k7 := mul_le_mul_of_nonneg_left k4 k6
      have k8 := mul_le_mul k5 (by linarith : α - π / 6 ≤ 17454 / 1000000) (by linarith) (by norm_num : (0 : ℝ) ≤ 17321 / 10000)
      linarith
    have k9 := mul_le_mul_of_nonneg_left k1 hR.le
    linarith
  have hθ : |(b₂ - b₁) / 2| ≤ π / 360 := abs_le.2 ⟨by linarith, by linarith⟩
  have hv : 2 * ‖circR α • e 0 - circR (π / 6) • e ((b₂ - b₁) / 2)‖ ≤ 2 / 25 := by
    have k := v_norm (R₀ := circR (π / 6)) (by rw [circR_thirty]; norm_num) (circR α) ((b₂ - b₁) / 2)
    have k1 : |circR α - circR (π / 6)| ≤ 296 / 10000 := by
      rw [circR_thirty]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : circR (π / 6) * |(b₂ - b₁) / 2| ≤ π / 360 := by
      rw [circR_thirty, one_mul]
      exact hθ
    linarith
  -- the radii of the shape
  have hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ circR α ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ (273 / 100 : ℝ) ^ 2 := by
    intro x y _ _ hx hy
    nlinarith [sq_nonneg (x - y)]
  have cY : 0 ≤ circR α * Real.cos (α + b₂) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cX : 0 ≤ circR α * Real.cos (α + b₁) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cF : circR α * Real.cos (π - (α + b₁) - (α + b₂)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hR.le (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
  -- the openings
  have o1 := op_at hsα
  have o2 := op_at tipZ_mul
  have o3 := op_far hsα (by linarith) (by linarith)
  have o4 := op_far tipZ_mul (by linarith) (by linarith)
  refine near_core (c := 17321 / 10000) (D := α - π / 6 + (b₁ + b₂) / 2) (β₁ := b₁) (β₂ := b₂) (β₃ := α - π / 6 + (b₁ + b₂)) h tipZ_mul ?_ ?_ ?_ ?_ ?_
    ⟨radPos _ s2.1 s2.2 hR2 cY (by norm_num) (by norm_num) hq, rad_shift (tipZ _) hv (by norm_num) (by norm_num)⟩
    ⟨radPos _ s1.1 s1.2 hR2 cX (by norm_num) (by norm_num) hq, rad_shift (tipZ _) hv (by norm_num) (by norm_num)⟩
    (Or.inr ⟨radNeg _ s3.1 s3.2 hR2 cF (by norm_num) (by norm_num) hq, rad_shift (tipZF _) hv (by norm_num) (by norm_num)⟩) (by linarith) (by linarith)
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by norm_num))
    have k : (2 * (circR α * Real.cos α)) ^ 2 = 4 * circR α ^ 2 - 1 := by
      linear_combination 4 * circR α ^ 2 * Real.sin_sq_add_cos_sq α - (4 * (circR α * Real.sin α) + 2) * hsα
    rw [k]
    linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [o2, ← o1]
    refine (lip_one hR hR1 (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b2]
  · rw [o2, ← o1]
    refine (lip_one hR hR1 (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b1]
  · have k := lip_one (R := circR α) (α := α) (x := π - (α + b₁) - (α + b₂)) (y := π - α - α) hR hR1 (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    rw [o3, show π - (α + b₁) - (α + b₂) - (π - α - α) = -(b₁ + b₂) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ b₁ + b₂)] at k
    rw [o4]
    rw [abs_le] at k ⊢
    constructor <;> linarith [k.1, k.2]

/-- **Near the unit triangle.** -/
theorem near_unit {α b₁ b₂ : ℝ} (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) (hα : 3 * π / 10 ≤ α) :
    TipNear 1 (9 / 5) (π / 3) α b₁ b₂ (3 * (π / 3 - α) + 7 / 6 * (b₁ + b₂)) (7 * (π / 3 - α) + 2 * (b₁ + b₂)) := by
  have hpi := Real.pi_pos
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨hα3, -, hR, hR1, hRs, -⟩ := h.basic
  obtain ⟨s1, s2, s3⟩ := h.side
  obtain ⟨g0, g1, g2, g3, -⟩ := id h
  have b1 : 0 ≤ b₁ := by linarith
  have b2 : 0 ≤ b₂ := by linarith
  have hsα : circR α * Real.sin α = 1 / 2 := by linarith
  -- the radius
  have hR3 : circR α ≤ 61805 / 100000 := by
    have k1 : 809 / 1000 ≤ Real.sin α := by
      have k2 : Real.sin (3 * π / 10) = (1 + √5) / 4 := by
        rw [← Real.cos_pi_div_five, ← Real.cos_pi_div_two_sub]
        congr 1
        ring
      have k3 : 2236 / 1000 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
      have k4 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π / 2) ≤ 3 * π / 10) (by linarith) hα
      linarith
    have k9 := mul_le_mul_of_nonneg_left k1 hR.le
    linarith
  have hR4 : circR α ^ 2 ≤ 382 / 1000 := by nlinarith
  have hR2 : circR α ^ 2 ≤ 1 := by linarith
  have r0 : 0 < circR (π / 3) := by rw [circR_sixty]; positivity
  have r1 : 5773 / 10000 ≤ circR (π / 3) := by nlinarith [r_sq]
  have r2 : circR (π / 3) ≤ 5774 / 10000 := by nlinarith [r_sq]
  have r3 : circR (π / 3) ≤ circR α := by
    have k1 : Real.sin α ≤ √3 / 2 := by
      rw [← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα3
    have k2 := mul_le_mul_of_nonneg_left k1 hR.le
    have k3 : 0 < √3 := by positivity
    have k4 := r_mul
    refine le_of_mul_le_mul_right ?_ k3
    linarith
  have hθ : |(b₂ - b₁) / 2| ≤ π / 20 := abs_le.2 ⟨by linarith, by linarith⟩
  have hv : 2 * ‖circR α • e 0 - circR (π / 3) • e ((b₂ - b₁) / 2)‖ ≤ 34 / 125 := by
    have k := v_norm r0.le (circR α) ((b₂ - b₁) / 2)
    have k1 : |circR α - circR (π / 3)| ≤ 4075 / 100000 := abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : circR (π / 3) * |(b₂ - b₁) / 2| ≤ 5774 / 10000 * (15708 / 100000) := mul_le_mul r2 (by linarith) (abs_nonneg _) (by norm_num)
    linarith
  -- the radii of the shape
  have hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ circR α ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ (9 / 5 : ℝ) ^ 2 := by
    intro x y _ _ hx hy
    nlinarith [sq_nonneg (2 * x - y)]
  have cY : 0 ≤ circR α * Real.cos (α + b₂) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cX : 0 ≤ circR α * Real.cos (α + b₁) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cF : 0 ≤ circR α * Real.cos (π - (α + b₁) - (α + b₂)) :=
    mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  -- the openings
  have o1 := op_at hsα
  have o2 := op_at tipU_mul
  have o3 := op_far hsα (by linarith) (by linarith)
  have o4 := op_far tipU_mul (by linarith) (by linarith)
  have hR7 : circR α ^ 2 ≤ 7 / 16 := by linarith
  refine near_core (c := 73 / 100) (D := π / 3 - α - (b₁ + b₂) / 6) (β₁ := b₁ / 2) (β₂ := b₂ / 2) (β₃ := π / 3 - α + (b₁ + b₂) / 2) h tipU_mul
    ?_ ?_ ?_ ?_ ?_
    ⟨radPos _ s2.1 s2.2 hR2 cY (by norm_num) (by norm_num) hq, rad_shift (tipU rfl _) hv (by norm_num) (by norm_num)⟩
    ⟨radPos _ s1.1 s1.2 hR2 cX (by norm_num) (by norm_num) hq, rad_shift (tipU rfl _) hv (by norm_num) (by norm_num)⟩
    (Or.inl ⟨radPos _ s3.1 s3.2 hR2 cF (by norm_num) (by norm_num) hq, rad_shift (tipU (by ring) _) hv (by norm_num) (by norm_num)⟩)
    (by linarith) (by linarith)
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by norm_num))
    have k : (2 * (circR α * Real.cos α)) ^ 2 = 4 * circR α ^ 2 - 1 := by
      linear_combination 4 * circR α ^ 2 * Real.sin_sq_add_cos_sq α - (4 * (circR α * Real.sin α) + 2) * hsα
    rw [k]
    linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [o2, ← o1]
    refine (lip_half hR hR7 hsα (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b2]
    linarith
  · rw [o2, ← o1]
    refine (lip_half hR hR7 hsα (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b1]
    linarith
  · have k := lip_half (R := circR α) (α := α) (x := π - (α + b₁) - (α + b₂)) (y := π - α - α) hR hR7 hsα (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    rw [o3, show π - (α + b₁) - (α + b₂) - (π - α - α) = -(b₁ + b₂) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ b₁ + b₂)] at k
    rw [o4]
    rw [abs_le] at k ⊢
    constructor <;> linarith [k.1, k.2]

end

end E99Hoop.Slim.S04.Tip5
