module

public import Mathlib.Analysis.Calculus.Rademacher
public import E99Hoop.Dens.Translate

@[expose] public section

/-! # Two analytic tools for Lipschitz functions

* `tendsto_setIntegral_deriv`: if Lipschitz functions on the line with one constant converge uniformly, the integrals of their derivatives over a
  fixed set of finite measure converge.
* `moll`: smoothing of a Lipschitz function in the plane keeps the Lipschitz constant, and that of differences.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology
open scoped Manifold ContDiff

namespace E99Hoop.Dens

lemma exists_bump_line {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ z ∉ U, φ z = 0) ∧ (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ 1) ∧ ∀ z ∈ K, φ z = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (1 : ℕ∞)) 𝓘(ℝ, ℝ)
    (isOpen_thickening (δ := δ) (E := K)).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 (self_subset_thickening hδ K))
  have h0 : ∀ z ∉ cthickening δ K, f z = 0 := fun z hz => hf0 fun h => hz (thickening_subset_cthickening _ _ h)
  have hs : tsupport f ⊆ cthickening δ K := closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) isClosed_cthickening
  exact ⟨f, f.contMDiff.contDiff, hK.cthickening.of_isClosed_subset (isClosed_tsupport f) hs, fun z hz => h0 z fun h => hz (hδU h),
    fun z => (hf z).1, fun z => (hf z).2, fun z hz => hf1 hz⟩

section line

variable {Λ : NNReal} {w : ℝ → ℝ}

/-- Integration by parts against a test function. -/
lemma integral_deriv_mul (hw : LipschitzWith Λ w) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ t, deriv w t * φ t = ∫ t, (-deriv φ t) * w t := by
  obtain ⟨D, hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by norm_num)
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure ℝ)) hw hD hφc 1
  have h1 : ∫ t, deriv w t * φ t = ∫ t, lineDeriv ℝ w t 1 * φ t := by
    refine integral_congr_ae ?_
    filter_upwards [hw.ae_differentiableAt] with t ht
    rw [ht.lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  rw [h1, h]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [(hφ.differentiable (by norm_num) t).lineDeriv_eq_fderiv, map_neg, fderiv_apply_one_eq_deriv]

lemma integral_deriv_near (hw : LipschitzWith Λ w) {F K U : Set ℝ} (hK : MeasurableSet K) (hF : MeasurableSet F) (hU : MeasurableSet U)
    (hFK : F ⊆ K) (hKU : K ⊆ U) (hUf : volume U ≠ ⊤) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφU : ∀ z ∉ U, φ z = 0)
    (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) (hφF : ∀ z ∈ F, φ z = 1) :
    |(∫ t in K, deriv w t) - ∫ t, deriv w t * φ t| ≤ Λ * volume.real (U \ F) := by
  have hd : ∀ t, ‖deriv w t‖ ≤ Λ := fun t => norm_deriv_le_of_lipschitz hw
  have hΛ : (0 : ℝ) ≤ Λ := Λ.2
  have hdm : AEStronglyMeasurable (deriv w) volume := (measurable_deriv w).aestronglyMeasurable
  have hUi : Integrable (U.indicator fun _ => (Λ : ℝ)) volume := (integrable_indicator_iff hU).2 (integrableOn_const hUf)
  have i1 : Integrable (K.indicator (deriv w)) volume := by
    refine hUi.mono' (hdm.indicator hK) (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ K
    · rw [indicator_of_mem ht, indicator_of_mem (hKU ht)]
      exact hd t
    · rw [indicator_of_notMem ht, norm_zero]
      exact indicator_nonneg (fun _ _ => hΛ) t
  have i2 : Integrable (fun t => deriv w t * φ t) volume := by
    refine hUi.mono' (hdm.mul hφ.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht, norm_mul, Real.norm_of_nonneg (h0 t)]
      exact (mul_le_mul (hd t) (h1 t) (h0 t) hΛ).trans_eq (mul_one _)
    · rw [hφU t ht, mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => hΛ) t
  have hUF : volume (U \ F) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hUf.lt_top).ne
  have i3 : Integrable ((U \ F).indicator fun _ => (Λ : ℝ)) volume := (integrable_indicator_iff (hU.diff hF)).2 (integrableOn_const hUF)
  rw [← integral_indicator hK, ← integral_sub i1 i2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i3 (ae_of_all _ fun t => ?_)).trans (le_of_eq ?_)
  · by_cases ht : t ∈ F
    · rw [indicator_of_mem (hFK ht), hφF t ht, mul_one, sub_self, norm_zero]
      exact indicator_nonneg (fun _ _ => hΛ) t
    by_cases htU : t ∈ U
    · rw [indicator_of_mem (show t ∈ U \ F from ⟨htU, ht⟩)]
      have h2 : K.indicator (deriv w) t - deriv w t * φ t = deriv w t * (K.indicator (fun _ => (1 : ℝ)) t - φ t) := by
        by_cases htK : t ∈ K
        · rw [indicator_of_mem htK, indicator_of_mem htK]
          ring
        · rw [indicator_of_notMem htK, indicator_of_notMem htK]
          ring
      have h3 : ‖K.indicator (fun _ => (1 : ℝ)) t - φ t‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        by_cases htK : t ∈ K
        · rw [indicator_of_mem htK]
          constructor <;> linarith [h0 t, h1 t]
        · rw [indicator_of_notMem htK]
          constructor <;> linarith [h0 t, h1 t]
      rw [h2, norm_mul]
      exact (mul_le_mul (hd t) h3 (norm_nonneg _) hΛ).trans_eq (mul_one _)
    · rw [indicator_of_notMem (fun h => htU (hKU h)), hφU t htU, mul_zero, sub_self, norm_zero]
      exact indicator_nonneg (fun _ _ => hΛ) t
  · rw [integral_indicator (hU.diff hF), setIntegral_const, smul_eq_mul, mul_comm]

/-- Uniform convergence with one Lipschitz constant gives weak convergence of the derivatives. -/
theorem tendsto_setIntegral_deriv {v : ℝ → ℝ} {W : ℕ → ℝ → ℝ} (hW : ∀ n, LipschitzWith Λ (W n)) (hv : LipschitzWith Λ v) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hWv : ∀ n t, |W n t - v t| ≤ η n) {K : Set ℝ} (hK : MeasurableSet K) (hKf : volume K ≠ ⊤) :
    Tendsto (fun n => ∫ t in K, deriv (W n) t) atTop (𝓝 (∫ t in K, deriv v t)) := by
  have hΛ : (0 : ℝ) ≤ Λ := Λ.2
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set ε' := ε / (4 * (Λ + 1)) with hε'
  have hε0 : 0 < ε' := by positivity
  have hεne : ENNReal.ofReal (ε' / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨F, hFK, hFc, hFv⟩ := hK.exists_isCompact_sdiff_lt hKf hεne
  obtain ⟨U, hKU, hUo, hUv⟩ := K.exists_isOpen_lt_add hKf hεne
  have hUf : volume U ≠ ⊤ := (hUv.trans (ENNReal.add_lt_top.2 ⟨hKf.lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have hUF : volume.real (U \ F) ≤ ε' := by
    have h1 : volume.real (U \ K) ≤ ε' / 2 := by
      rw [measureReal_sdiff hKU hK hUf]
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKf, ENNReal.ofReal_ne_top⟩) hUv.le
      rw [ENNReal.toReal_add hKf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h3
      simp only [measureReal_def]
      linarith
    have h2 : volume.real (K \ F) ≤ ε' / 2 := by
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFv.le
      rwa [ENNReal.toReal_ofReal (by linarith)] at h3
    have h3 : U \ F ⊆ (U \ K) ∪ (K \ F) := fun z hz => by
      by_cases h : z ∈ K
      · exact Or.inr ⟨h, hz.2⟩
      · exact Or.inl ⟨hz.1, h⟩
    have h4 : volume ((U \ K) ∪ (K \ F)) ≠ ⊤ :=
      ((measure_mono (union_subset sdiff_subset (sdiff_subset.trans hKU))).trans_lt hUf.lt_top).ne
    exact (measureReal_mono h3 h4).trans ((measureReal_union_le _ _).trans (by linarith))
  obtain ⟨φ, hφ, hφc, hφU, h0, h1, hφF⟩ := exists_bump_line hFc hUo (hFK.trans hKU)
  have hdc : Continuous fun t => -deriv φ t := (hφ.continuous_deriv (by norm_num)).neg
  have hdcs : HasCompactSupport fun t => -deriv φ t := hφc.deriv.comp_left (g := fun x : ℝ => -x) neg_zero
  have hdi : Integrable (fun t => -deriv φ t) volume := hdc.integrable_of_hasCompactSupport hdcs
  set M := ∫ t, ‖-deriv φ t‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hmid : ∀ n, |(∫ t, deriv (W n) t * φ t) - ∫ t, deriv v t * φ t| ≤ η n * M := by
    intro n
    have hi : ∀ {w : ℝ → ℝ}, Continuous w → Integrable (fun t => (-deriv φ t) * w t) volume := fun hw =>
      (hdc.mul hw).integrable_of_hasCompactSupport hdcs.mul_right
    rw [integral_deriv_mul (hW n) hφ hφc, integral_deriv_mul hv hφ hφc, ← integral_sub (hi (hW n).continuous) (hi hv.continuous),
      ← Real.norm_eq_abs, hM, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hdi.norm.const_mul _) (ae_of_all _ fun t => ?_)
    rw [← mul_sub, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hWv n t) (norm_nonneg _)
  have hηM : Tendsto (fun n => η n * M) atTop (𝓝 0) := by simpa using hη.mul_const M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hηM.eventually_lt_const (show 0 < ε / 2 by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have a1 := integral_deriv_near (hW n) hK hFc.measurableSet hUo.measurableSet hFK hKU hUf hφ.continuous hφU h0 h1 hφF
  have a2 := integral_deriv_near hv hK hFc.measurableSet hUo.measurableSet hFK hKU hUf hφ.continuous hφU h0 h1 hφF
  have a3 := hmid n
  have a4 := hN n hn
  have a5 : (Λ : ℝ) * volume.real (U \ F) < ε / 4 := by
    refine (mul_le_mul_of_nonneg_left hUF hΛ).trans_lt ?_
    rw [hε', mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [Real.dist_eq]
  rw [abs_le] at a1 a2 a3
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end line

/-- `f` averaged with the weight `ρ`. -/
noncomputable def moll (ρ : ContDiffBump (0 : Pl)) (f : Pl → ℝ) (x : Pl) : ℝ := ∫ t, ρ.normed volume t * f (x - t)

section moll

variable (ρ : ContDiffBump (0 : Pl)) {f : Pl → ℝ} {Λ : NNReal}

lemma moll_integrable (hf : Continuous f) (x : Pl) : Integrable (fun t => ρ.normed volume t * f (x - t)) :=
  (ρ.continuous_normed.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.mul_right

lemma moll_contDiff (hf : Continuous f) : ContDiff ℝ 2 (moll ρ f) := by
  have h1 : HasCompactSupport (ρ.normed (volume : Measure Pl)) := ρ.hasCompactSupport_normed
  have h2 : ContDiff ℝ (2 : ℕ∞) (ρ.normed (volume : Measure Pl)) := ρ.contDiff_normed
  exact h1.contDiff_convolution_left (μ := (volume : Measure Pl)) (ContinuousLinearMap.lsmul ℝ ℝ) h2 hf.locallyIntegrable

lemma moll_sub {f' : Pl → ℝ} (hf : Continuous f) (hf' : Continuous f') (x : Pl) :
    moll ρ f x - moll ρ f' x = moll ρ (fun z => f z - f' z) x := by
  rw [moll, moll, moll, ← integral_sub (moll_integrable ρ hf x) (moll_integrable ρ hf' x)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  ring

lemma moll_le {f' : Pl → ℝ} (hf : Continuous f) (hf' : Continuous f') {x y : Pl} {D : ℝ}
    (h : ∀ t, ‖t‖ ≤ ρ.rOut → |f (x - t) - f' (y - t)| ≤ D) : |moll ρ f x - moll ρ f' y| ≤ D := by
  have hD : ∫ t, ρ.normed volume t * D = D := by rw [integral_mul_const, ρ.integral_normed, one_mul]
  rw [moll, moll, ← integral_sub (moll_integrable ρ hf x) (moll_integrable ρ hf' y), ← Real.norm_eq_abs, ← hD]
  refine norm_integral_le_of_norm_le (ρ.integrable_normed.mul_const D) (ae_of_all _ fun t => ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed (μ := (volume : Measure Pl)) t)]
  by_cases ht : t ∈ ball (0 : Pl) ρ.rOut
  · exact mul_le_mul_of_nonneg_left (h t (by rw [mem_ball, dist_zero_right] at ht; exact ht.le)) (ρ.nonneg_normed t)
  · have h0 : ρ.normed volume t = 0 := by
      by_contra h1
      have h2 : t ∈ Function.support (ρ.normed volume) := h1
      rw [ρ.support_normed_eq (μ := (volume : Measure Pl))] at h2
      exact ht h2
    rw [h0, zero_mul, zero_mul]

lemma moll_lipschitz (hf : LipschitzWith Λ f) : LipschitzWith Λ (moll ρ f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  refine moll_le ρ hf.continuous hf.continuous fun t _ => ?_
  have := hf.dist_le_mul (x - t) (y - t)
  rwa [dist_sub_right, Real.dist_eq] at this

lemma moll_near (hf : LipschitzWith Λ f) (x : Pl) : |moll ρ f x - f x| ≤ Λ * ρ.rOut := by
  have h1 : moll ρ (fun _ => f x) x = f x := by rw [moll, integral_mul_const, ρ.integral_normed, one_mul]
  conv_lhs => rw [← h1]
  refine moll_le ρ hf.continuous continuous_const fun t ht => ?_
  have h2 := hf.dist_le_mul (x - t) x
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left ht Λ.2)

end moll

end E99Hoop.Dens
