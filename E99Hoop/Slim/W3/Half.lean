module

public import E99Hoop.Slim.W3.HalfGen

@[expose] public section

/-!
# The half lengths along a ray from a tip

`shortZ_ok : ShortZStmt`, `farZ_ok : FarZStmt`, `sideU_ok : SideUStmt`: the values at the tip and the bounds of `cot` put into `Half_.side_of`.
-/

open Real E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S04.V2

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

namespace Half_

theorem r3 : √3 ^ 2 = 3 ∧ 173205 / 100000 < √3 ∧ √3 < 173206 / 100000 :=
  ⟨Real.sq_sqrt (by norm_num), (Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem kt6 : S18.kt (π / 6) = √3 := by
  rw [S18.kt, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

theorem kt3 : S18.kt (π / 3) = √3 / 3 := by
  have h := r3
  rw [S18.kt, Real.cos_pi_div_three, Real.sin_pi_div_three, div_eq_iff (by linarith only [h.2.1])]
  linear_combination (-1 / 6) * h.1

/-- From 30° on. -/
theorem above {a : ℝ} (h0 : π / 6 ≤ a) (h1 : a ≤ π / 2) :
    1 / 2 ≤ Real.sin a ∧ 0 ≤ Real.cos a ∧ Real.cos a ≤ √3 / 2 ∧ 0 ≤ S18.kt a ∧ S18.kt a ≤ √3 := by
  have hpi := Real.pi_pos
  have x0 : 1 / 2 ≤ Real.sin a := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hpi]) h1 h0
  have y0 : 0 ≤ Real.cos a := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [hpi, h0]) h1
  have y1 : Real.cos a ≤ √3 / 2 := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [hpi]) (by linarith only [hpi, h1]) h0
  have hx : 0 < Real.sin a := by linarith only [x0]
  refine ⟨x0, y0, y1, div_nonneg y0 hx.le, ?_⟩
  rw [S18.kt, div_le_iff₀ hx]
  have h2 := mul_le_mul_of_nonneg_left x0 (Real.sqrt_nonneg 3)
  linarith only [h2, y1]

/-- Below 60°. -/
theorem below {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 25) : 0 < Real.sin (π / 3 - d) ∧ 0 ≤ S18.kt (π / 3 - d) ∧ S18.kt (π / 3 - d) ≤ 634 / 1000 := by
  obtain ⟨-, r1, r2⟩ := r3
  have s1 : Real.sin d ≤ 1 / 25 := (Real.sin_le h0).trans h1
  have s0 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, Real.pi_gt_three])
  have c0 : 9992 / 10000 ≤ Real.cos d := by
    have h2 := Real.one_sub_sq_div_two_le_cos (x := d)
    nlinarith only [h2, h0, h1]
  have c1 := Real.cos_le_one d
  have m1 : 173205 / 100000 * (9992 / 10000) ≤ √3 * Real.cos d := mul_le_mul r1.le c0 (by norm_num) (Real.sqrt_nonneg 3)
  have m2 : √3 * Real.sin d ≤ 173206 / 100000 * (1 / 25) := mul_le_mul r2.le s1 s0 (by norm_num)
  have m3 : 0 ≤ √3 * Real.sin d := mul_nonneg (Real.sqrt_nonneg 3) s0
  have hx : Real.sin (π / 3 - d) = √3 * Real.cos d / 2 - Real.sin d / 2 := by
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have hy : Real.cos (π / 3 - d) = Real.cos d / 2 + √3 * Real.sin d / 2 := by
    rw [Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have x0 : 0 < Real.sin (π / 3 - d) := by
    rw [hx]
    linarith only [m1, s1]
  refine ⟨x0, div_nonneg (by rw [hy]; linarith only [m3, c0]) x0.le, ?_⟩
  rw [S18.kt, div_le_iff₀ x0, hx, hy]
  linarith only [m1, m2, c1, s1]

theorem i_half : (2 * √3 / 3) ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) = 1 := by linear_combination (1 / 3) * r3.1

theorem i_pos : 0 < 2 * √3 / 3 := by linarith only [r3.2.1]

end Half_

open Half_

/-- **The short sides near `(1, 1, √3)`.** -/
theorem shortZ_ok : ShortZStmt := by
  intro S D b Δ β hΔ0 hΔ hβ0 hβ hD hb hS0 hS
  obtain ⟨r2, r1, r0⟩ := r3
  have hpi := Real.pi_gt_three
  have hs : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → _ := fun s s0 s1 => above (a := π / 6 + Δ * s) (by linarith only [mul_nonneg hΔ0 s0])
    (by linarith only [mul_le_of_le_one_right hΔ0 s1, hΔ, hD, hpi])
  have hx : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sin (π / 6 + Δ * s) ≠ 0 := fun s s0 s1 => by
    have h := (hs s s0 s1).1
    exact ne_of_gt (by linarith only [h])
  have v0 : chA (π / 6) Δ β 0 0 = 1 / 2 := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero]
  have v1 : chA (π / 6) Δ β 0 1 = √3 / 2 * β := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, S18.kD, kt6]
    ring
  have v2 : chA (π / 6) Δ β 0 2 = -((β ^ 2 + 8 * (Δ * β)) / 2) := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, S18.kD, kt6]
    linear_combination (-(Δ * β)) * r2
  have m0 := mul_nonneg hΔ0 hβ0
  have m1 : Δ * β ≤ D * b := mul_le_mul hΔ hβ hβ0 (hΔ0.trans hΔ)
  have m2 : β ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have m3 := sq_nonneg β
  refine side_of (c := chA (π / 6) Δ β) (i0 := 2 * √3 / 3) (isCh_A hx) (fun s s0 s1 => ?_) hS0 hS ?_ ?_ ?_ (fun s s0 s1 => ?_) i_pos ?_ ?_ ?_
  · show circR (π / 6 + Δ * s) * Real.sin (π / 6 + (Δ + β) * s) = _
    rw [show π / 6 + (Δ + β) * s = π / 6 + Δ * s + β * s by ring]
    exact (Chains.first (hx s s0 s1) (β * s)).1
  · rw [v0, abs_of_pos (by norm_num)]
  · rw [v1, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le hβ0, hβ, hβ0]
  · rw [v2, abs_neg, abs_of_nonneg (by linarith only [m0, m3])]
    linarith only [m1, m2]
  · obtain ⟨-, -, -, k0, k1⟩ := hs s s0 s1
    refine (chA3_le (P := D) (b := b) (K0 := 17321 / 10000) (K1 := 4) (K2 := 4157 / 300) (K3 := 80) (by rwa [abs_of_nonneg hΔ0]) hβ0 hβ s0 s1
      (kD_le k0 k1 (by linarith only [r0]) (by rw [r2]; norm_num) (by rw [r2]; linarith only [r0]) (by rw [r2]; norm_num))).trans (le_of_eq ?_)
    ring
  · rw [v0]
    exact i_half
  · rw [v1]
    linear_combination (-β / 3) * r2
  · rw [v0, v1, v2, show -((β ^ 2 + 8 * (Δ * β)) / 2) * (2 * √3 / 3) + 1 / 2 * (√3 / 2 * β) ^ 2 * (2 * √3 / 3) ^ 3 = -(8 / 3 * (√3 * (Δ * β))) by
      linear_combination (√3 * β ^ 2 / 27 * (√3 ^ 2 + 3)) * r2, abs_neg, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le m0, m1, m0]

/-- **A side near the unit triangle.** -/
theorem sideU_ok : SideUStmt := by
  intro S W b g w β γ hw0 hw hβ0 hβ hγ0 hγ e hW hS0 hS
  obtain ⟨r2, r1, r0⟩ := r3
  have hs : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < Real.sin (π / 3 + -w * s) ∧ 0 ≤ S18.kt (π / 3 + -w * s) ∧ S18.kt (π / 3 + -w * s) ≤ 634 / 1000 := fun s s0 s1 => by
    rw [show π / 3 + -w * s = π / 3 - w * s by ring]
    exact below (mul_nonneg hw0 s0) ((mul_le_of_le_one_right hw0 s1).trans (hw.trans hW))
  have hx : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sin (π / 3 + -w * s) ≠ 0 := fun s s0 s1 => (hs s s0 s1).1.ne'
  have v0 : chA (π / 3) (-w) β 0 0 = 1 / 2 := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero]
  have v1 : chA (π / 3) (-w) β 0 1 = √3 / 6 * β := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, S18.kD, kt3]
    ring
  have v2 : chA (π / 3) (-w) β 0 2 = 4 / 9 * (β * γ) - β ^ 2 / 18 := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, S18.kD, kt3]
    linear_combination (w * β / 9) * r2 + (4 * β / 9) * e
  have m0 := mul_nonneg hβ0 hγ0
  have m1 : β * γ ≤ b * g := mul_le_mul hβ hγ hγ0 (hβ0.trans hβ)
  have m2 : β ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have m3 := sq_nonneg β
  refine side_of (c := chA (π / 3) (-w) β) (i0 := 2 * √3 / 3) (isCh_A hx) (fun s s0 s1 => ?_) hS0 hS ?_ ?_ ?_ (fun s s0 s1 => ?_) i_pos ?_ ?_ ?_
  · show circR (π / 3 - w * s) * Real.sin (π / 3 + (β - w) * s) = _
    rw [show π / 3 + (β - w) * s = π / 3 + -w * s + β * s by ring, show π / 3 - w * s = π / 3 + -w * s by ring]
    exact (Chains.first (hx s s0 s1) (β * s)).1
  · rw [v0, abs_of_pos (by norm_num)]
  · rw [v1, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le hβ0, hβ, hβ0]
  · rw [v2]
    exact abs_le.2 ⟨by linarith only [m0, m1, m2, m3], by linarith only [m0, m1, m2, m3]⟩
  · obtain ⟨-, k0, k1⟩ := hs s s0 s1
    refine (chA3_le (P := W) (b := b) (K0 := 634 / 1000) (K1 := 1402 / 1000) (K2 := 1778 / 1000) (K3 := 619 / 100) (by rwa [abs_neg, abs_of_nonneg hw0]) hβ0 hβ s0 s1
      (kD_le k0 k1 le_rfl (by norm_num) (by norm_num) (by norm_num))).trans (le_of_eq ?_)
    ring
  · rw [v0]
    exact i_half
  · rw [v1]
    linear_combination (-β / 9) * r2
  · rw [v0, v1, v2, show (4 / 9 * (β * γ) - β ^ 2 / 18) * (2 * √3 / 3) + 1 / 2 * (√3 / 6 * β) ^ 2 * (2 * √3 / 3) ^ 3 = 8 / 27 * (√3 * (β * γ)) by
      linear_combination (√3 * β ^ 2 / 243 * (√3 ^ 2 + 3)) * r2, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le m0, m1, m0]

namespace Half_

theorem circ_sin {a : ℝ} (h : Real.sin a ≠ 0) : circR a * Real.sin a = 1 / 2 := by
  unfold circR
  field_simp

/-- The product form of the far side. -/
theorem far_id {a : ℝ} (h : Real.sin a ≠ 0) (θ : ℝ) : circR a * Real.sin (2 * a + θ) = Real.cos a * Real.cos θ + (circR a - Real.sin a) * Real.sin θ := by
  have h1 := circ_sin h
  have h2 : Real.cos (2 * a) = 1 - 2 * Real.sin a ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  rw [Real.sin_add, Real.sin_two_mul, h2]
  linear_combination (2 * Real.cos a * Real.cos θ - 2 * Real.sin a * Real.sin θ) * h1

/-- `sin`, `cos` and `R - sin` with its derivatives just above 30°. -/
theorem near {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 20) : 0 < Real.sin (π / 6 + d) ∧ |Real.sin (π / 6 + d)| ≤ 11 / 20 ∧ |Real.cos (π / 6 + d)| ≤ 13 / 15 ∧
    |gD (π / 6 + d) 0| ≤ 1 / 2 ∧ |gD (π / 6 + d) 1| ≤ 13 / 5 ∧ |gD (π / 6 + d) 2| ≤ 755 / 100 ∧ |gD (π / 6 + d) 3| ≤ 40 := by
  obtain ⟨r2, r1, r0⟩ := r3
  have hpi := Real.pi_gt_three
  obtain ⟨x0, y0, y1, k0, k1⟩ := above (a := π / 6 + d) (by linarith only [h0]) (by linarith only [h1, hpi])
  have x1 : Real.sin (π / 6 + d) ≤ 11 / 20 := by
    have s1 : Real.sin d ≤ 1 / 20 := (Real.sin_le h0).trans h1
    have s0 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, hpi])
    have m : √3 * Real.sin d ≤ 173206 / 100000 * (1 / 20) := mul_le_mul r0.le s1 s0 (by norm_num)
    rw [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
    linarith only [m, Real.cos_le_one d]
  have hx : 0 < Real.sin (π / 6 + d) := by linarith only [x0]
  have R1 : circR (π / 6 + d) ≤ 1 := by
    rw [circR, div_le_one (by linarith only [hx])]
    linarith only [x0]
  have R0 : 10 / 11 ≤ circR (π / 6 + d) := by
    rw [circR, le_div_iff₀ (by linarith only [hx])]
    linarith only [x1]
  have e0 : gD (π / 6 + d) 0 = circR (π / 6 + d) - Real.sin (π / 6 + d) := rfl
  have e1 : gD (π / 6 + d) 1 = -(circR (π / 6 + d) * S18.kt (π / 6 + d)) - Real.cos (π / 6 + d) := rfl
  have e2 : gD (π / 6 + d) 2 = circR (π / 6 + d) * (1 + 2 * S18.kt (π / 6 + d) ^ 2) + Real.sin (π / 6 + d) := rfl
  have e3 : gD (π / 6 + d) 3 = -(circR (π / 6 + d) * S18.kt (π / 6 + d) * (5 + 6 * S18.kt (π / 6 + d) ^ 2)) + Real.cos (π / 6 + d) := rfl
  rw [e0, e1, e2, e3]
  generalize circR (π / 6 + d) = R at *
  generalize S18.kt (π / 6 + d) = k at *
  generalize Real.sin (π / 6 + d) = x at *
  generalize Real.cos (π / 6 + d) = y at *
  have R00 : 0 ≤ R := by linarith only [R0]
  have kk : k ^ 2 ≤ 3 := (pow_le_pow_left₀ k0 k1 2).trans_eq r2
  have p1 : R * k ≤ 1 * √3 := mul_le_mul R1 k1 k0 zero_le_one
  have p0 : 0 ≤ R * k := mul_nonneg R00 k0
  have q1 : R * (1 + 2 * k ^ 2) ≤ 1 * 7 := mul_le_mul R1 (by linarith only [kk]) (by positivity) zero_le_one
  have q0 : 0 ≤ R * (1 + 2 * k ^ 2) := by positivity
  have t1 : R * k * (5 + 6 * k ^ 2) ≤ 1 * √3 * 23 := mul_le_mul p1 (by linarith only [kk]) (by positivity) (by positivity)
  have t0 : 0 ≤ R * k * (5 + 6 * k ^ 2) := by positivity
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_le.2 ⟨by linarith only [hx], x1⟩
  · exact abs_le.2 ⟨by linarith only [y0], by linarith only [y1, r0]⟩
  · exact abs_le.2 ⟨by linarith only [R0, x1], by linarith only [R1, x0]⟩
  · exact abs_le.2 ⟨by linarith only [p1, y1, r0], by linarith only [p0, y0]⟩
  · exact abs_le.2 ⟨by linarith only [q0, hx], by linarith only [q1, x1]⟩
  · exact abs_le.2 ⟨by linarith only [t1, y0, r0], by linarith only [t0, y1, r0]⟩

end Half_

/-- **The far side near `(1, 1, √3)`.** -/
theorem farZ_ok : FarZStmt := by
  intro S D t l Δ σ hΔ0 hΔ hσ0 hσ hl hD ht hS0 hS
  obtain ⟨r2, r1, r0⟩ := r3
  have hs : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → _ := fun s s0 s1 => near (d := Δ * s) (mul_nonneg hΔ0 s0) ((mul_le_of_le_one_right hΔ0 s1).trans (hΔ.trans hD))
  have hR : circR (π / 6) = 1 := by
    rw [circR, Real.sin_pi_div_six]
    norm_num
  have v0 : chB (π / 6) Δ σ 0 0 = √3 / 2 := by
    simp only [chB, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, Real.cos_pi_div_six, mul_one]
  have v1 : chB (π / 6) Δ σ 0 1 = (σ - Δ) / 2 := by
    simp only [chB, gD, S18.rD, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, Real.cos_pi_div_six, Real.sin_pi_div_six, hR]
    ring
  have v2 : chB (π / 6) Δ σ 0 2 = -(√3 / 2 * (Δ ^ 2 + 6 * (Δ * σ) + σ ^ 2)) := by
    simp only [chB, gD, S18.rD, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, Real.cos_pi_div_six, Real.sin_pi_div_six, hR, kt6]
    ring
  have m0 := mul_nonneg hΔ0 hσ0
  have m1 : Δ * σ ≤ D * t := mul_le_mul hΔ hσ hσ0 (hΔ0.trans hΔ)
  have m2 : σ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hσ0 hσ 2
  have m3 : Δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hΔ0 hΔ 2
  have m4 : 0 ≤ Δ ^ 2 + 6 * (Δ * σ) + σ ^ 2 := by positivity
  have t4 : 0 ≤ t ^ 4 := by positivity
  refine side_of (c := chB (π / 6) Δ σ) (i0 := 2) (isCh_B fun s s0 s1 => (hs s s0 s1).1) (fun s s0 s1 => ?_) hS0 hS ?_ ?_ ?_ (fun s s0 s1 => ?_) two_pos ?_ ?_ ?_
  · show circR (π / 6 + Δ * s) * Real.sin (π / 3 + (2 * Δ + σ) * s) = _
    rw [show π / 3 + (2 * Δ + σ) * s = 2 * (π / 6 + Δ * s) + σ * s by ring]
    exact far_id (hs s s0 s1).1.ne' (σ * s)
  · rw [v0, abs_of_nonneg (by positivity)]
    linarith only [r0]
  · rw [v1, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith only [hl]
  · rw [v2, abs_neg, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le m4, m1, m2, m3, m4]
  · obtain ⟨-, hX, hY, hg⟩ := hs s s0 s1
    refine (chB3_le (P := D) (t := t) (by rwa [abs_of_nonneg hΔ0]) hσ0 hσ s0 s1 hX hY hg).trans ?_
    linarith only [t4]
  · rw [v0]
    linear_combination (-1) * r2
  · rw [v1]
    ring
  · rw [v0, v1, v2, show -(√3 / 2 * (Δ ^ 2 + 6 * (Δ * σ) + σ ^ 2)) * 2 + √3 / 2 * ((σ - Δ) / 2) ^ 2 * 2 ^ 3 = -(8 * (√3 * (Δ * σ))) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le m0, m1, m0]

end

end E99Hoop.Slim.W3
