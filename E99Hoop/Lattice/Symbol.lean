module

public import E99Hoop.Lattice.Statements

@[expose] public section

/-!
# One lattice on a clean disk: the symbols of the wave argument (Lean push HD2, helper hc)

- `ph_zero`, `ph_one`, `ph_two`: the three phases along a step, in `cos δ` and `sin δ`; `ph_sum`: they add up to 0.
- `ztLip : ZtLip`: the factors `zt δ k` are Lipschitz in the tilt `δ`.
- `lawSymbol : LawSymbol`: `chi δ (zt δ 0 - 1) = (zt δ 1 - zt δ 2)² g δ` with `g` bounded, Lipschitz, and 0 where `chi` is 0.
- `avgSymbol : AvgSymbol`: the symbol of the double average along all three directions is a real number in `[0, 1]`, and where it is
  at least 1/2 (and the tilt at most 1/3) the tilt is at most a constant over the length of the average.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### The phases -/

theorem cos_third : Real.cos (2 * π * (1 : ℝ) / 3) = -(1 / 2) := by
  rw [show 2 * π * (1 : ℝ) / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

theorem sin_third : Real.sin (2 * π * (1 : ℝ) / 3) = √3 / 2 := by
  rw [show 2 * π * (1 : ℝ) / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem cos_two_third : Real.cos (2 * π * (2 : ℝ) / 3) = -(1 / 2) := by
  rw [show 2 * π * (2 : ℝ) / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]

theorem sin_two_third : Real.sin (2 * π * (2 : ℝ) / 3) = -(√3 / 2) := by
  rw [show 2 * π * (2 : ℝ) / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]

theorem sqrt3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem one_lt_sqrt3 : 1 < √3 := by nlinarith [sqrt3_pos, sqrt3_sq]

theorem two_div_sqrt3 : 2 / √3 = 2 * √3 / 3 := by
  have h := sqrt3_pos
  have h2 := sqrt3_sq
  rw [div_eq_div_iff h.ne' (by norm_num)]
  nlinarith

theorem ph_zero (δ : ℝ) : ph δ 0 = -(2 * (2 * π * √3 / 3 * (1 - Real.cos δ))) := by
  simp only [ph, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero, Real.cos_zero, two_div_sqrt3]
  ring

theorem ph_one (δ : ℝ) : ph δ 1 = 2 * π * √3 / 3 * (1 - Real.cos δ) - 2 * π * Real.sin δ := by
  simp only [ph, Fin.val_one, Nat.cast_one, Real.cos_add, cos_third, sin_third, two_div_sqrt3]
  linear_combination (-(2 * π * Real.sin δ) / 3) * sqrt3_sq

theorem ph_two (δ : ℝ) : ph δ 2 = 2 * π * √3 / 3 * (1 - Real.cos δ) + 2 * π * Real.sin δ := by
  simp only [ph, Fin.val_two, Nat.cast_ofNat, Real.cos_add, cos_two_third, sin_two_third, two_div_sqrt3]
  linear_combination ((2 * π * Real.sin δ) / 3) * sqrt3_sq

theorem ph_sum (δ : ℝ) : ph δ 0 + ph δ 1 + ph δ 2 = 0 := by
  rw [ph_zero, ph_one, ph_two]
  ring

theorem zt_prod (δ : ℝ) : zt δ 0 * zt δ 1 * zt δ 2 = 1 := by
  rw [zt, zt, zt, ← Complex.exp_add, ← Complex.exp_add, ← mul_add, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_add, ph_sum,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- Unit numbers differ by at most the difference of their phases. -/
theorem norm_cexp_sub_le (a b : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem ztLip : ZtLip := by
  refine ⟨2 * π * (2 / √3), by positivity, fun δ δ' k => ?_⟩
  refine (norm_cexp_sub_le _ _).trans ?_
  have h : ph δ k - ph δ' k = 2 * π * (2 / √3) * (Real.cos (δ + 2 * π * (k.val : ℝ) / 3) - Real.cos (δ' + 2 * π * (k.val : ℝ) / 3)) := by
    simp only [ph]
    ring
  rw [h, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * (2 / √3))]
  refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)) (by positivity)
  congr 1
  ring

/- ### The symbol of the second-order law -/

/-- `(exp w - 1)/w`, with value 1 at 0. -/
def eF (w : ℂ) : ℂ := dslope Complex.exp 0 w

theorem eF_mul (w : ℂ) : w * eF w = Complex.exp w - 1 := by
  have h := sub_smul_dslope Complex.exp 0 w
  rwa [sub_zero, smul_eq_mul, Complex.exp_zero] at h

theorem contDiff_eF : ContDiff ℝ 2 eF := by
  have h : Differentiable ℂ eF := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 Complex.differentiable_exp.differentiableOn
  exact (h.contDiff (n := 2)).restrict_scalars ℝ

theorem eF_ne_zero {b : ℝ} (hb : |b| < 2 * π) : eF (Complex.I * b) ≠ 0 := by
  intro h
  have h1 := eF_mul (Complex.I * b)
  rw [h, mul_zero, eq_comm, sub_eq_zero, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : b = n * (2 * π) := by
    have h3 : (b : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [hn]
      push_cast
      ring
    exact_mod_cast h3
  have h4 : n = 0 := by
    by_contra h5
    have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h5
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at hb
    nlinarith [Real.two_pi_pos]
  rw [h2, h4] at h
  simp [eF, dslope_same] at h

/-- The factor of the law. -/
def gS (δ : ℝ) : ℂ := (chi δ : ℂ) * (Complex.I * eF (Complex.I * (ph δ 0 : ℝ))) /
  (((4 * π * √3 * (1 + Real.cos δ) : ℝ) : ℂ) * (zt δ 2 ^ 2 * eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) ^ 2))

theorem den_ne {δ : ℝ} (hδ : |δ| < 2 / 5) :
    ((4 * π * √3 * (1 + Real.cos δ) : ℝ) : ℂ) * (zt δ 2 ^ 2 * eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) ^ 2) ≠ 0 := by
  have h1 : 0 < Real.cos δ := by
    have := Real.one_sub_sq_div_two_le_cos (x := δ)
    have h2 := abs_lt.1 hδ
    nlinarith [h2.1, h2.2]
  have h3 : 0 < 4 * π * √3 * (1 + Real.cos δ) := by
    have := sqrt3_pos
    positivity
  have h4 : |-(4 * π * Real.sin δ)| < 2 * π := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 4 * π)]
    have h5 : |Real.sin δ| < 2 / 5 := Real.abs_sin_le_abs.trans_lt hδ
    nlinarith [Real.pi_pos]
  refine mul_ne_zero (by exact_mod_cast h3.ne') (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (pow_ne_zero _ (eF_ne_zero h4)))

theorem gS_eq_zero {δ : ℝ} (h : chi δ = 0) : gS δ = 0 := by
  simp [gS, h]

theorem contDiff_ph (k : Fin 3) : ContDiff ℝ 2 fun δ => ph δ k := by
  unfold ph
  fun_prop

theorem contDiff_I_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 fun δ => Complex.I * ((f δ : ℝ) : ℂ) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf)

theorem contDiff_gS : ContDiff ℝ 2 gS := by
  rw [contDiff_iff_contDiffAt]
  intro δ
  rcases lt_or_ge |δ| (2 / 5) with h | h
  · have h1 : ContDiff ℝ 2 fun δ : ℝ => (chi δ : ℂ) * (Complex.I * eF (Complex.I * (ph δ 0 : ℝ))) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_chi).mul (contDiff_const.mul (contDiff_eF.comp (contDiff_I_mul (contDiff_ph 0))))
    have h2 : ContDiff ℝ 2 fun δ : ℝ => ((4 * π * √3 * (1 + Real.cos δ) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.add Real.contDiff_cos))
    have h3 : ContDiff ℝ 2 fun δ : ℝ => zt δ 2 := by
      unfold zt
      exact (contDiff_I_mul (contDiff_ph 2)).cexp
    have h4 : ContDiff ℝ 2 fun δ : ℝ => eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) :=
      contDiff_eF.comp (contDiff_I_mul (contDiff_const.mul Real.contDiff_sin).neg)
    have h5 := h1.contDiffAt.mul ((h2.mul ((h3.pow 2).mul (h4.pow 2))).contDiffAt.inv (den_ne h))
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [gS, div_eq_mul_inv, Pi.inv_apply]
  · have h1 : gS =ᶠ[nhds δ] fun _ => 0 := by
      have h2 : ∀ᶠ x in nhds δ, 1 / 3 < |x| := continuous_abs.continuousAt.eventually_const_lt (by linarith)
      exact h2.mono fun x hx => gS_eq_zero (chi_eq_zero hx.le)
    exact contDiffAt_const.congr_of_eventuallyEq h1

theorem hasCompactSupport_gS : HasCompactSupport gS := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (1 / 3)) fun x hx => gS_eq_zero (chi_eq_zero ?_)
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

/-- The algebra of the law: `P = -B²/(4π√3(1 + cos δ))`. -/
theorem gS_law (δ : ℝ) : (chi δ : ℂ) * (zt δ 0 - 1) = (zt δ 1 - zt δ 2) ^ 2 * gS δ := by
  by_cases h : chi δ = 0
  · rw [gS_eq_zero h, h]
    simp
  have hd := den_ne (lt_trans (abs_lt_of_chi_ne h) (by norm_num))
  have hz : zt δ 1 - zt δ 2 = zt δ 2 * (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ) * eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ))) := by
    rw [eF_mul, mul_sub, mul_one, zt, zt, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    congr 4
    rw [ph_one, ph_two]
    ring
  have h0 : zt δ 0 - 1 = Complex.I * (ph δ 0 : ℝ) * eF (Complex.I * (ph δ 0 : ℝ)) := by rw [eF_mul, zt]
  have hr : ph δ 0 * (4 * π * √3 * (1 + Real.cos δ)) = -(4 * π * Real.sin δ) ^ 2 := by
    rw [ph_zero, mul_pow, Real.sin_sq]
    linear_combination (-(16 * π ^ 2 / 3) * (1 - Real.cos δ) * (1 + Real.cos δ)) * sqrt3_sq
  have hc : ((ph δ 0 : ℝ) : ℂ) * ((4 * π * √3 * (1 + Real.cos δ) : ℝ) : ℂ) = -((-(4 * π * Real.sin δ) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, hr]
    push_cast
    ring
  rw [gS, ← mul_div_assoc, eq_div_iff hd, hz, h0]
  linear_combination ((chi δ : ℂ) * Complex.I * eF (Complex.I * (ph δ 0 : ℝ)) * zt δ 2 ^ 2 *
    eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) ^ 2) * hc -
    ((chi δ : ℂ) * Complex.I * eF (Complex.I * (ph δ 0 : ℝ)) * zt δ 2 ^ 2 *
    eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) ^ 2 * ((-(4 * π * Real.sin δ) : ℝ) : ℂ) ^ 2) * Complex.I_sq

theorem lawSymbol : LawSymbol := by
  obtain ⟨C₁, h₁⟩ := hasCompactSupport_gS.exists_bound_of_continuous contDiff_gS.continuous
  obtain ⟨C₂, h₂⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hasCompactSupport_gS contDiff_gS (by norm_num)
  refine ⟨gS, max C₁ C₂, fun δ => (h₁ δ).trans (le_max_left _ _), fun δ δ' => ?_, fun δ h => gS_eq_zero h, gS_law⟩
  have h := h₂.dist_le_mul δ δ'
  rw [dist_eq_norm, Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/- ### The symbol of the average -/

theorem conj_zt_mul (δ : ℝ) (k : Fin 3) : (starRingEnd ℂ) (zt δ k) * zt δ k = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zt]
  norm_num

/-- Reversing the sum: `conj (geo m δ k) = conj(z)^(m-1) geo m δ k`. -/
theorem conj_geo (m : ℕ) (δ : ℝ) (k : Fin 3) : (starRingEnd ℂ) (geo m δ k) = (starRingEnd ℂ) (zt δ k) ^ (m - 1) * geo m δ k := by
  have h : ∑ t ∈ Finset.range m, (starRingEnd ℂ) (zt δ k) ^ t = (starRingEnd ℂ) (zt δ k) ^ (m - 1) * ∑ t ∈ Finset.range m, zt δ k ^ t := by
    rw [← Finset.sum_range_reflect (fun t => zt δ k ^ t) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ m - 1 := by
      have := Finset.mem_range.1 ht
      omega
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht'
    rw [hs, Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow, conj_zt_mul, one_pow, mul_one]
  simp only [geo, map_mul, map_sum, map_pow, map_div₀, map_one, map_natCast]
  rw [h]
  ring

theorem norm_geo_le (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (k : Fin 3) : ‖geo m δ k‖ ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : ‖∑ t ∈ Finset.range m, zt δ k ^ t‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_zt]
  rw [geo, norm_mul, norm_div, norm_one, Complex.norm_natCast, div_mul_eq_mul_div, one_mul, div_le_one hm']
  exact h

theorem norm_geo_mul_le (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (k : Fin 3) : ‖geo m δ k‖ * (m * ‖zt δ k - 1‖) ≤ 2 := by
  have hm' : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have h : geo m δ k * (m * (zt δ k - 1)) = zt δ k ^ m - 1 := by
    rw [← geom_sum_mul, geo]
    field_simp
  rw [← Complex.norm_natCast (n := m), ← norm_mul, ← norm_mul, h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_zt, one_pow, norm_one]
  norm_num

/-- For tilts up to 1/3 the first phase is at least `3|δ|` and at most `π` in modulus. -/
theorem ph_one_bounds {δ : ℝ} (h : |δ| ≤ 1 / 3) : 3 * |δ| ≤ |ph δ 1| ∧ |ph δ 1| ≤ π := by
  have hp := Real.pi_gt_three
  have hp' := Real.pi_lt_d2
  have h0 := abs_nonneg δ
  have hs3 : √3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hq0 : 0 ≤ 2 * π * √3 / 3 * (1 - Real.cos δ) :=
    mul_nonneg (by positivity) (by linarith [Real.cos_le_one δ])
  have hq1 : 2 * π * √3 / 3 * (1 - Real.cos δ) ≤ 2 / 3 * |δ| := by
    have h1 : 1 - Real.cos δ ≤ |δ| / 6 := by
      have h2 := Real.one_sub_sq_div_two_le_cos (x := δ)
      rw [← sq_abs] at h2
      nlinarith
    have h3 : 2 * π * √3 / 3 ≤ 4 := by nlinarith [sqrt3_pos]
    have h4 : 0 ≤ 1 - Real.cos δ := by linarith [Real.cos_le_one δ]
    nlinarith
  have hs1 : 4 * |δ| ≤ |2 * π * Real.sin δ| := by
    have h1 := Real.mul_abs_le_abs_sin (x := δ) (by linarith)
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    calc 4 * |δ| = 2 * π * (2 / π * |δ|) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
  have hs2 : |2 * π * Real.sin δ| ≤ 2 * π * |δ| := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs Real.two_pi_pos.le
  rw [ph_one]
  have ha := abs_sub_abs_le_abs_sub (2 * π * Real.sin δ) (2 * π * √3 / 3 * (1 - Real.cos δ))
  have hb := abs_sub (2 * π * √3 / 3 * (1 - Real.cos δ)) (2 * π * Real.sin δ)
  rw [abs_sub_comm, abs_of_nonneg hq0] at ha
  rw [abs_of_nonneg hq0] at hb
  constructor
  · linarith
  · nlinarith

theorem avgSymbol : AvgSymbol := by
  refine ⟨3, by norm_num, fun m δ hm => ?_⟩
  set p := geo m δ 0 * geo m δ 1 * geo m δ 2 with hp
  have hconj : (starRingEnd ℂ) p = p := by
    have h1 : (starRingEnd ℂ) (zt δ 0) ^ (m - 1) * (starRingEnd ℂ) (zt δ 1) ^ (m - 1) * (starRingEnd ℂ) (zt δ 2) ^ (m - 1) = 1 := by
      rw [← mul_pow, ← mul_pow, ← map_mul, ← map_mul, zt_prod, map_one, one_pow]
    rw [hp, map_mul, map_mul, conj_geo, conj_geo, conj_geo]
    linear_combination (geo m δ 0 * geo m δ 1 * geo m δ 2) * h1
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hconj
  have g0 := norm_geo_le m hm δ 0
  have g1 := norm_geo_le m hm δ 1
  have g2 := norm_geo_le m hm δ 2
  have hr1 : |r| ≤ ‖geo m δ 1‖ := by
    have h1 : |r| = ‖geo m δ 0‖ * ‖geo m δ 1‖ * ‖geo m δ 2‖ := by
      rw [← norm_mul, ← norm_mul, ← hp, hr, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    calc _ ≤ 1 * ‖geo m δ 1‖ * 1 := by gcongr
      _ = _ := by ring
  have hr2 : |r| ≤ 1 := hr1.trans g1
  have hsq : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  refine ⟨r ^ 2, ?_, sq_nonneg r, by rw [hsq]; nlinarith [abs_nonneg r], fun hf hδ => ?_⟩
  · rw [fm, ← hp, hr]
    push_cast
    ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 1 / 2 ≤ ‖geo m δ 1‖ := by
    rw [hsq] at hf
    nlinarith [abs_nonneg r]
  have h2 := norm_geo_mul_le m hm δ 1
  obtain ⟨h3, h4⟩ := ph_one_bounds hδ
  have h5 : 2 / π * |ph δ 1| ≤ ‖zt δ 1 - 1‖ := by
    rw [zt, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    have h6 := Real.mul_abs_le_abs_sin (x := ph δ 1 / 2) (by rw [abs_div, abs_two]; linarith)
    rw [abs_div, abs_two] at h6
    linarith
  have h7 : 1 / 2 * |ph δ 1| ≤ 2 / π * |ph δ 1| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_le_four]
  have h8 : m * ‖zt δ 1 - 1‖ ≤ 4 := by
    have : 0 ≤ m * ‖zt δ 1 - 1‖ := by positivity
    nlinarith
  rw [le_div_iff₀ hm']
  have h9 : 3 / 2 * |δ| ≤ ‖zt δ 1 - 1‖ := by linarith
  nlinarith

end

end E99Hoop.Lat
