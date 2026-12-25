module

public import E99Hoop.Sound.TipBounds

@[expose] public section

/-!
# Lines from the unit triangle: the sides and the area along the motion (push HSOUND, helper TIP)

* `moving_side`: a side with half length `hc t`, direction turning with the speed `p`, midpoint `m - hc t' s • e(θ₀ + q·s)`;
* `fixed_side`: the side whose direction and midpoint are fixed;
* `area_path`: the second derivative of the excess is at most `1/2`;
* `total_le`: the sum of the costs is at most `boundTip`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.TipH

noncomputable section

theorem norm_sq_mix (x y θ : ℝ) : ‖x • J (e θ) + y • e θ‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The cost of a moving side in the numbers of `rate_bounds`, `arc_bounds`. -/
def cst (C : StepConst) (t t' p q : ℝ) : ℝ :=
  C.s0 * (2 * (p ^ 2 + 0.1117 * t ^ 2)) + 8 * C.a02 * ((0.2893 * t') ^ 2 + 0.2504 * q ^ 2) +
    2 * C.a11 * (0.7 * (2 * (p ^ 2 + 0.1117 * t ^ 2)) +
      (2 * ((0.2893 * t') ^ 2 + 0.2504 * q ^ 2) + 2 * (p ^ 2 + 0.1117 * t ^ 2) / 4) / 0.7) +
    C.l0 * (0.52 * t - 0.51 * t ^ 2 + 0.002) + 4 * C.a01 * (0.4449 * t' - 0.4999 * t' ^ 2 + 0.5003 * q ^ 2 + 0.5786 * t' * |q|)

/-- The square root by the two means. -/
theorem sqrt_mean {P Y : ℝ} (hP : 0 ≤ P) (hY : 0 ≤ Y) : √(P * Y) ≤ (0.7 * P + Y / 0.7) / 2 := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h := sq_nonneg ((0.7 * P - Y / 0.7) / 2)
  have e1 : ((0.7 * P + Y / 0.7) / 2) ^ 2 - ((0.7 * P - Y / 0.7) / 2) ^ 2 = P * Y := by
    field_simp
    ring
  linarith

theorem cost_le {C : StepConst} (h0 : 0 ≤ C.s0) (hl : 0 ≤ C.l0) (h11 : 0 ≤ C.a11) (h02 : 0 ≤ C.a02) (h01 : 0 ≤ C.a01)
    {x P N M B D n W : ℝ} (hx : 0 ≤ x) (hP : 2 * x ≤ P) (hN : N ^ 2 ≤ M) (hD : |B| ≤ D) (hW : n ≤ W) :
    C.s0 * (2 * x) + 8 * C.a02 * N ^ 2 + 4 * C.a11 * √(2 * x * (2 * N ^ 2 + 2 * x / 4)) + C.l0 * |B| + 4 * C.a01 * n ≤
      C.s0 * P + 8 * C.a02 * M + 2 * C.a11 * (0.7 * P + (2 * M + P / 4) / 0.7) + C.l0 * D + 4 * C.a01 * W := by
  have h1 := sqrt_mean (by positivity : 0 ≤ 2 * x) (by positivity : 0 ≤ 2 * N ^ 2 + 2 * x / 4)
  have h2 : √(2 * x * (2 * N ^ 2 + 2 * x / 4)) ≤ (0.7 * P + (2 * M + P / 4) / 0.7) / 2 := by
    refine h1.trans ?_
    have h3 : (2 * N ^ 2 + 2 * x / 4) / 0.7 ≤ (2 * M + P / 4) / 0.7 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith
  have a1 := mul_le_mul_of_nonneg_left hP h0
  have a2 := mul_le_mul_of_nonneg_left hN h02
  have a3 := mul_le_mul_of_nonneg_left h2 h11
  have a4 := mul_le_mul_of_nonneg_left hD hl
  have a5 := mul_le_mul_of_nonneg_left hW h01
  linarith

theorem const_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) :
    0 ≤ C.s0 ∧ 0 ≤ C.l0 ∧ 0 ≤ C.a11 ∧ 0 ≤ C.a02 ∧ 0 ≤ C.a01 := by
  obtain ⟨h20, h10, h11, h02, h01⟩ := StepBounds.nonneg hC
  refine ⟨?_, ?_, h11, h02, h01⟩
  · rw [StepConst.s0]
    linarith
  · rw [StepConst.l0]
    linarith

/-- **A moving side.** -/
theorem moving_side {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m : ℝ²) (θ₀ q φ₀ p : ℝ) {t t' : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (t0' : 0 ≤ t') (t1' : t' ≤ 1 / 2) :
    ∃ F1 F2 : ℝ → ℝ, Path2 Ip (fun s : ℝ => sideVal ws (m - hc t' s • e (θ₀ + q * s)) (φ₀ + p * s) (Real.arccos (hc t s))) F1 F2 ∧
      ∀ s ∈ Ip, |F2 s| ≤ cst C t t' p q := by
  obtain ⟨h0, hl, h11, h02, h01⟩ := const_nonneg hC
  have hY := (Path2.const (I := Ip) m).sub ((hc_path t').smul (Path2.lin (I := Ip) θ₀ q).e)
  obtain ⟨F1, F2, hF, hb, -⟩ := sideVal_path hC hY (Path2.lin φ₀ p) (arccos_path (hc_path t) fun s hs => hc_lt_one hs t0 t1)
  refine ⟨F1, F2, hF, fun s hs => (hb s).trans ?_⟩
  obtain ⟨b1, b2⟩ := arc_bounds hs t0 t1
  obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, f0, f1⟩ := rate_bounds hs t0' (by linarith : t' ≤ 1)
  have d0' : 0 ≤ hc1 t' s := le_trans (by positivity) d0
  have f0' : 0 ≤ hc2 t' s := le_trans (by nlinarith) f0
  have hc0 : 0 ≤ hc t' s := by linarith
  refine cost_le h0 hl h11 h02 h01 (by positivity) (by linarith) ?_ b2 ?_
  · rw [zero_sub, norm_neg, smul_smul, norm_sq_mix, mul_pow]
    have k1 := pow_le_pow_left₀ hc0 c1 2
    have k2 := pow_le_pow_left₀ d0' d1 2
    have k3 := mul_le_mul_of_nonneg_right k1 (sq_nonneg q)
    nlinarith [sq_nonneg q]
  · rw [zero_sub, norm_neg, zero_smul, zero_sub]
    have n1 : ‖hc t' s • -(q ^ 2 • e (θ₀ + q * s))‖ = hc t' s * q ^ 2 := by
      rw [norm_smul, norm_neg, norm_e_mul, Real.norm_eq_abs, abs_of_nonneg hc0, abs_of_nonneg (sq_nonneg q)]
    have n2 : ‖(2 * hc1 t' s) • q • J (e (θ₀ + q * s))‖ = 2 * hc1 t' s * |q| := by
      rw [norm_smul, norm_Je_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * hc1 t' s)]
    have n3 : ‖hc2 t' s • e (θ₀ + q * s)‖ = hc2 t' s := by rw [norm_e_mul, abs_of_nonneg f0']
    refine (norm_add₃_le).trans ?_
    rw [n1, n2, n3]
    have k1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg q)
    have k2 := mul_le_mul_of_nonneg_right d1 (abs_nonneg q)
    linarith

/-- **The side with fixed direction and midpoint.** -/
theorem fixed_side {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m : ℝ²) (φ₀ : ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∃ F1 F2 : ℝ → ℝ, Path2 Ip (fun s : ℝ => sideVal ws m φ₀ (Real.arccos (hc t s))) F1 F2 ∧
      ∀ s ∈ Ip, |F2 s| ≤ C.g2 * 0.1117 + C.l0 * (0.52 * t - 0.51 * t ^ 2 + 0.002) := by
  obtain ⟨h0, hl, h11, h02, h01⟩ := const_nonneg hC
  obtain ⟨F1, F2, hF, -, hb⟩ := sideVal_path hC (Path2.const (I := Ip) m) (Path2.const (I := Ip) φ₀)
    (arccos_path (hc_path t) fun s hs => hc_lt_one hs t0 t1)
  refine ⟨F1, F2, hF, fun s hs => (hb s rfl).trans ?_⟩
  obtain ⟨b1, b2⟩ := arc_bounds hs t0 t1
  have hg : 0 ≤ C.g2 := by
    rw [StepConst.g2]
    linarith
  have b0 := sq_nonneg (-(hc1 t s / √(1 - hc t s ^ 2)))
  generalize (-(hc1 t s / √(1 - hc t s ^ 2))) ^ 2 = b at *
  have b3 : b ≤ 0.1117 := by nlinarith
  have k1 := mul_le_mul_of_nonneg_left b3 hg
  have k2 := mul_le_mul_of_nonneg_left b2 hl
  have e1 : |(0 : ℝ) ^ 2 - b| = b := by
    rw [show (0 : ℝ) ^ 2 - b = -b by ring, abs_neg, abs_of_nonneg b0]
  rw [e1, norm_zero]
  rw [StepConst.g2] at k1 ⊢
  linarith

/-- **The excess** along the motion. -/
theorem area_path {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ 1 - t₁ - t₂) :
    ∃ E1 E2 : ℝ → ℝ, Path2 Ip (fun s : ℝ => 2 * (hc t₁ s * hc t₂ s * Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s)) - √3 / 4) E1 E2 ∧
      ∀ s ∈ Ip, E2 s ≤ 0.5 := by
  have h := ((((hc_path t₁).mul (hc_path t₂)).mul (Path2.lin (I := Ip) (π / 3) (2 / 3 - t₁ - t₂)).sin).const_smul (2 : ℝ)).sub
    (Path2.const (√3 / 4))
  refine ⟨_, _, h, fun s hs => ?_⟩
  obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, f0, f1⟩ := rate_bounds hs h1 (by linarith)
  obtain ⟨⟨c0', c1'⟩, ⟨d0', d1'⟩, f0', f1'⟩ := rate_bounds hs (h1.trans h12) (by linarith)
  have g0 : 0 ≤ hc2 t₁ s := le_trans (by nlinarith) f0
  have g0' : 0 ≤ hc2 t₂ s := le_trans (by nlinarith) f0'
  have h2 : 0 ≤ t₂ := h1.trans h12
  have q0 : 0 ≤ 2 / 3 - t₁ - t₂ := by linarith
  have q1 : 2 / 3 - t₁ - t₂ ≤ 1 := by linarith
  have hpi := Real.pi_gt_three
  have x0 : 0 ≤ (2 / 3 - t₁ - t₂) * s := mul_nonneg q0 hs.1
  have x1 : (2 / 3 - t₁ - t₂) * s ≤ 1 * (1 / 1000) := mul_le_mul q1 hs.2 hs.1 (by norm_num)
  have S0 : 0 ≤ Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have S1 := Real.sin_le_one (π / 3 + (2 / 3 - t₁ - t₂) * s)
  have X1 : Real.cos (π / 3 + (2 / 3 - t₁ - t₂) * s) ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  simp only [smul_eq_mul]
  generalize Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s) = S at *
  generalize Real.cos (π / 3 + (2 / 3 - t₁ - t₂) * s) = X at *
  have d0a : 0 ≤ hc1 t₁ s := le_trans (by positivity) d0
  have d0b : 0 ≤ hc1 t₂ s := le_trans (by positivity) d0'
  generalize hc t₁ s = c at *
  generalize hc t₂ s = c' at *
  generalize hc1 t₁ s = d at *
  generalize hc1 t₂ s = d' at *
  generalize hc2 t₁ s = f at *
  generalize hc2 t₂ s = f' at *
  have p2 : f * c' + 2 * d * d' + c * f' ≤ 0.5003 * (0.4449 * (t₁ + t₂) - 0.4999 * (t₁ ^ 2 + t₂ ^ 2)) + 0.1674 * (t₁ * t₂) := by
    have a1 : f * c' ≤ (0.4449 * t₁ - 0.4999 * t₁ ^ 2) * 0.5003 := mul_le_mul f1 c1' (by linarith) (g0.trans f1)
    have a2 : c * f' ≤ 0.5003 * (0.4449 * t₂ - 0.4999 * t₂ ^ 2) := mul_le_mul c1 f1' g0' (by norm_num)
    have a3 : d * d' ≤ (0.2893 * t₁) * (0.2893 * t₂) := mul_le_mul d1 d1' d0b (by positivity)
    have a4 : 0 ≤ t₁ * t₂ := mul_nonneg h1 h2
    linarith
  have p20 : 0 ≤ f * c' + 2 * d * d' + c * f' := by
    have : 0 ≤ c := by linarith
    have : 0 ≤ c' := by linarith
    positivity
  have p1 : d * c' + c * d' ≤ 0.1448 * (t₁ + t₂) := by
    have a1 : d * c' ≤ (0.2893 * t₁) * 0.5003 := mul_le_mul d1 c1' (by linarith) (by positivity)
    have a2 : c * d' ≤ 0.5003 * (0.2893 * t₂) := mul_le_mul c1 d1' d0b (by norm_num)
    linarith
  have p10 : 0 ≤ d * c' + c * d' := by
    have : 0 ≤ c := by linarith
    have : 0 ≤ c' := by linarith
    positivity
  have cc : 0 ≤ c * c' := mul_nonneg (by linarith) (by linarith)
  generalize f * c' + 2 * d * d' + c * f' = Q at *
  generalize d * c' + c * d' = R at *
  have k1 : Q * S ≤ Q * 1 := mul_le_mul_of_nonneg_left S1 p20
  have k2 : R * ((2 / 3 - t₁ - t₂) * X) ≤ R * ((2 / 3 - t₁ - t₂) * (1 / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left X1 q0) p10
  have k3 : R * ((2 / 3 - t₁ - t₂) * (1 / 2)) ≤ 0.1448 * (t₁ + t₂) * ((2 / 3 - t₁ - t₂) * (1 / 2)) :=
    mul_le_mul_of_nonneg_right p1 (by positivity)
  have k4 : 0 ≤ c * c' * ((2 / 3 - t₁ - t₂) ^ 2 * S) := mul_nonneg cc (mul_nonneg (sq_nonneg _) S0)
  have k5 : 0.5003 * (0.4449 * (t₁ + t₂) - 0.4999 * (t₁ ^ 2 + t₂ ^ 2)) + 0.1674 * (t₁ * t₂) +
      2 * (0.1448 * (t₁ + t₂) * ((2 / 3 - t₁ - t₂) * (1 / 2))) ≤ 0.25 := by
    nlinarith [sq_nonneg (t₁ - t₂), sq_nonneg (t₁ + t₂ - 2 / 3), mul_nonneg h1 h2]
  have e1 : 2 * (Q * S + 2 * R * ((2 / 3 - t₁ - t₂) * X) + c * c' * (0 * X - (2 / 3 - t₁ - t₂) ^ 2 * S)) - 0 =
      2 * (Q * S) + 4 * (R * ((2 / 3 - t₁ - t₂) * X)) - 2 * (c * c' * ((2 / 3 - t₁ - t₂) ^ 2 * S)) := by ring
  rw [e1]
  linarith

/-- **The sum of the costs.** -/
theorem total_le {C : StepConst} (h0 : 0 ≤ C.s0) (hl : 0 ≤ C.l0) (h11 : 0 ≤ C.a11) (h02 : 0 ≤ C.a02) (h01 : 0 ≤ C.a01)
    {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ 1 - t₁ - t₂) :
    (C.g2 * 0.1117 + C.l0 * (0.52 * (1 - t₁ - t₂) - 0.51 * (1 - t₁ - t₂) ^ 2 + 0.002)) + cst C t₁ t₂ (-(t₂ - 1 / 3)) (t₁ - 1 / 3) +
      cst C t₂ t₁ (t₁ - 1 / 3) (-(t₂ - 1 / 3)) + 0.5 ≤ boundTip C := by
  have hg : 0 ≤ C.g2 := by
    rw [StepConst.g2]
    linarith
  have hb : 0 ≤ t₂ - t₁ := by linarith
  have ha : 0 ≤ 1 - t₁ - 2 * t₂ := by linarith
  have ab := mul_nonneg ha hb
  have ac := mul_nonneg ha h1
  have bc := mul_nonneg hb h1
  have aq1 : |t₁ - 1 / 3| = 1 / 3 - t₁ := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have aq2 : |-(t₂ - 1 / 3)| ≤ 1 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have aq3 := mul_le_mul_of_nonneg_left aq2 h1
  have i1 : 2 * ((-(t₂ - 1 / 3)) ^ 2 + 0.1117 * t₁ ^ 2) + 2 * ((t₁ - 1 / 3) ^ 2 + 0.1117 * t₂ ^ 2) ≤ 0.57 := by nlinarith
  have i2 : 8 * ((0.2893 * t₂) ^ 2 + 0.2504 * (t₁ - 1 / 3) ^ 2) + 8 * ((0.2893 * t₁) ^ 2 + 0.2504 * (-(t₂ - 1 / 3)) ^ 2) ≤ 0.82 := by nlinarith
  have i3 : 2 * (0.7 * (2 * ((-(t₂ - 1 / 3)) ^ 2 + 0.1117 * t₁ ^ 2)) +
        (2 * ((0.2893 * t₂) ^ 2 + 0.2504 * (t₁ - 1 / 3) ^ 2) + 2 * ((-(t₂ - 1 / 3)) ^ 2 + 0.1117 * t₁ ^ 2) / 4) / 0.7) +
      2 * (0.7 * (2 * ((t₁ - 1 / 3) ^ 2 + 0.1117 * t₂ ^ 2)) +
        (2 * ((0.2893 * t₁) ^ 2 + 0.2504 * (-(t₂ - 1 / 3)) ^ 2) + 2 * ((t₁ - 1 / 3) ^ 2 + 0.1117 * t₂ ^ 2) / 4) / 0.7) ≤ 1.8 := by
    have j1 : (2 * ((0.2893 * t₂) ^ 2 + 0.2504 * (t₁ - 1 / 3) ^ 2) + 2 * ((-(t₂ - 1 / 3)) ^ 2 + 0.1117 * t₁ ^ 2) / 4) +
        (2 * ((0.2893 * t₁) ^ 2 + 0.2504 * (-(t₂ - 1 / 3)) ^ 2) + 2 * ((t₁ - 1 / 3) ^ 2 + 0.1117 * t₂ ^ 2) / 4) ≤ 0.25 := by nlinarith
    have j2 : ∀ x : ℝ, x / 0.7 = 10 / 7 * x := fun x => by
      rw [div_eq_iff (by norm_num)]
      ring
    rw [j2, j2]
    linarith
  have i4 : (0.52 * (1 - t₁ - t₂) - 0.51 * (1 - t₁ - t₂) ^ 2 + 0.002) + (0.52 * t₁ - 0.51 * t₁ ^ 2 + 0.002) +
      (0.52 * t₂ - 0.51 * t₂ ^ 2 + 0.002) ≤ 0.5 := by
    nlinarith [sq_nonneg (t₁ - 1 / 3), sq_nonneg (t₂ - 1 / 3), sq_nonneg (t₁ + t₂ - 2 / 3)]
  have i5 : 4 * (0.4449 * t₂ - 0.4999 * t₂ ^ 2 + 0.5003 * (t₁ - 1 / 3) ^ 2 + 0.5786 * t₂ * |t₁ - 1 / 3|) +
      4 * (0.4449 * t₁ - 0.4999 * t₁ ^ 2 + 0.5003 * (-(t₂ - 1 / 3)) ^ 2 + 0.5786 * t₁ * |-(t₂ - 1 / 3)|) ≤ 1.7 := by
    rw [aq1]
    nlinarith [mul_nonneg h1 (h1.trans h12)]
  have k1 := mul_le_mul_of_nonneg_left i1 h0
  have k2 := mul_le_mul_of_nonneg_left i2 h02
  have k3 := mul_le_mul_of_nonneg_left i3 h11
  have k4 := mul_le_mul_of_nonneg_left i4 hl
  have k5 := mul_le_mul_of_nonneg_left i5 h01
  rw [cst, cst, boundTip]
  linarith

end

end E99Hoop.Sound.TipH
