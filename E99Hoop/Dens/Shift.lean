module

public import E99Hoop.Dens.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-! # Test functions, and the integral over a set of a moved test function

`shiftInt E f u = ∫_{z ∈ E} f (z + u)`. For a continuous `f` with compact support it is continuous in `u`; for a `C¹` function
its derivative at `u` in direction `v` is the flux `∫_{z ∈ E} D f (z + u) v`.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

/-- A `C¹` function with compact support inside `G`. -/
structure IsTest (G : Set Pl) (φ : Pl → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ G

namespace IsTest

variable {G : Set Pl} {φ : Pl → ℝ}

lemma cont (h : IsTest G φ) : Continuous φ := h.smooth.continuous

lemma diff (h : IsTest G φ) : Differentiable ℝ φ := h.smooth.differentiable one_ne_zero

lemma cont_fderiv (h : IsTest G φ) : Continuous (fderiv ℝ φ) := h.smooth.continuous_fderiv one_ne_zero

lemma cont_fderiv_apply (h : IsTest G φ) (v : Pl) : Continuous fun z => fderiv ℝ φ z v :=
  h.cont_fderiv.clm_apply continuous_const

lemma compact_fderiv (h : IsTest G φ) : HasCompactSupport (fderiv ℝ φ) := h.compact.fderiv ℝ

lemma compact_fderiv_apply (h : IsTest G φ) (v : Pl) : HasCompactSupport fun z => fderiv ℝ φ z v :=
  h.compact.fderiv_apply ℝ v

lemma integrable (h : IsTest G φ) (μ : Measure Pl) [IsFiniteMeasureOnCompacts μ] : Integrable φ μ :=
  h.cont.integrable_of_hasCompactSupport h.compact

lemma integrable_fderiv_apply (h : IsTest G φ) (v : Pl) : Integrable fun z => fderiv ℝ φ z v :=
  (h.cont_fderiv_apply v).integrable_of_hasCompactSupport (h.compact_fderiv_apply v)

lemma mono (h : IsTest G φ) {G' : Set Pl} (hG : G ⊆ G') : IsTest G' φ := ⟨h.smooth, h.compact, h.supp.trans hG⟩

lemma eq_zero (h : IsTest G φ) {z : Pl} (hz : z ∉ G) : φ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hz (h.supp h')

lemma fderiv_eq_zero (h : IsTest G φ) {z : Pl} (hz : z ∉ G) : fderiv ℝ φ z = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ) fun h' => hz (h.supp (tsupport_fderiv_subset ℝ h'))

end IsTest

/-- The integral over `E` of the function moved by `-u`. -/
noncomputable def shiftInt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (E : Set Pl) (f : Pl → F) (u : Pl) : F :=
  ∫ z in E, f (z + u)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
lemma exists_shift_bound {f : Pl → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 ≤ R ∧ ∀ u z : Pl, ∀ U : ℝ, ‖u‖ ≤ U → ‖f (z + u)‖ ≤ (closedBall (0 : Pl) (R + U)).indicator (fun _ => M) z := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Pl)
  refine ⟨max M 0, max R 0, le_max_right _ _, le_max_right _ _, fun u z U hu => ?_⟩
  by_cases hz : z ∈ closedBall (0 : Pl) (max R 0 + U)
  · rw [indicator_of_mem hz]
    exact (hM _).trans (le_max_left _ _)
  · rw [indicator_of_notMem hz]
    have : z + u ∉ tsupport f := fun h => hz <| by
      have h1 := hR h
      rw [mem_closedBall, dist_zero_right] at h1 ⊢
      calc ‖z‖ = ‖z + u - u‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖z + u‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ max R 0 + U := add_le_add (h1.trans (le_max_left _ _)) hu
    rw [image_eq_zero_of_notMem_tsupport this, norm_zero]

lemma integrable_ball_indicator (M R : ℝ) (μ : Measure Pl) [IsFiniteMeasureOnCompacts μ] :
    Integrable ((closedBall (0 : Pl) R).indicator fun _ => M) μ :=
  (integrable_indicator_iff isClosed_closedBall.measurableSet).2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)

lemma continuous_shiftInt (E : Set Pl) {f : Pl → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (shiftInt E f) := by
  obtain ⟨M, R, -, -, h⟩ := exists_shift_bound hf hc
  rw [continuous_iff_continuousAt]
  intro u
  refine continuousAt_of_dominated (bound := (closedBall (0 : Pl) (R + (‖u‖ + 1))).indicator fun _ => M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u' => (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds u one_pos] with u' hu'
    refine ae_of_all _ fun z => h u' z _ ?_
    have h1 := norm_sub_norm_le u' u
    have h2 : ‖u' - u‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hu'
    linarith
  · exact (integrable_ball_indicator _ _ _).integrableOn
  · exact ae_of_all _ fun z => (hf.comp (continuous_const.add continuous_id)).continuousAt

lemma hasFDerivAt_shiftInt (E : Set Pl) {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (u : Pl) :
    HasFDerivAt (shiftInt E φ) (shiftInt E (fderiv ℝ φ) u) u := by
  obtain ⟨M, R, -, -, h⟩ := exists_shift_bound hφ.cont_fderiv hφ.compact_fderiv
  have hcm : ∀ u' : Pl, Continuous fun z : Pl => z + u' := fun u' => continuous_id.add continuous_const
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun u z => φ (z + u)) (F' := fun u z => fderiv ℝ φ (z + u))
    (s := ball u 1) (bound := (closedBall (0 : Pl) (R + (‖u‖ + 1))).indicator fun _ => M) (ball_mem_nhds u one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u' => (hφ.cont.comp (hcm u')).aestronglyMeasurable
  · exact ((hφ.integrable volume).comp_add_right u).integrableOn
  · exact (hφ.cont_fderiv.comp (hcm u)).aestronglyMeasurable
  · refine ae_of_all _ fun z u' hu' => h u' z _ ?_
    have h1 := norm_sub_norm_le u' u
    have h2 : ‖u' - u‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hu'
    linarith
  · exact (integrable_ball_indicator _ _ _).integrableOn
  · refine ae_of_all _ fun z u' _ => ?_
    have h1 := (hφ.diff (z + u')).hasFDerivAt
    have h2 := h1.comp u' ((hasFDerivAt_id u').const_add z)
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2

lemma shiftInt_apply (E : Set Pl) {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (u v : Pl) :
    shiftInt E (fderiv ℝ φ) u v = shiftInt E (fun z => fderiv ℝ φ z v) u := by
  have h : Integrable (fun z => fderiv ℝ φ (z + u)) (volume.restrict E) :=
    ((hφ.cont_fderiv.integrable_of_hasCompactSupport hφ.compact_fderiv).comp_add_right u).integrableOn
  exact ContinuousLinearMap.integral_apply h v

/-- Moving the function is moving the set. -/
lemma shiftInt_eq_integral_indicator {E : Set Pl} (hE : MeasurableSet E) (φ : Pl → ℝ) (u : Pl) :
    shiftInt E φ u = ∫ y, E.indicator (fun _ => (1 : ℝ)) (y - u) * φ y := by
  rw [shiftInt, ← integral_indicator hE, 
    ← integral_add_right_eq_self (fun y => E.indicator (fun _ => (1 : ℝ)) (y - u) * φ y) u]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ E <;> simp [hz]

/-- A fixed bump: nonnegative, integral 1, supported in the unit disk, smooth. -/
lemma exists_bump : ∃ ρ : Pl → ℝ, ∃ L : ℝ, 0 ≤ L ∧ IsTest univ ρ ∧ (∀ w, 0 ≤ ρ w) ∧ ∫ w, ρ w = 1 ∧
    (∀ w v : Pl, |fderiv ℝ ρ w v| ≤ (ball (0 : Pl) 1).indicator (fun _ => L) w * ‖v‖) := by
  let b : ContDiffBump (0 : Pl) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have ht : IsTest univ (b.normed volume) := ⟨(b.contDiff_normed (n := 1)), b.hasCompactSupport_normed, subset_univ _⟩
  obtain ⟨L, hL⟩ := ht.compact_fderiv.exists_bound_of_continuous ht.cont_fderiv
  refine ⟨b.normed volume, L, (norm_nonneg _).trans (hL 0), ht, b.nonneg_normed, b.integral_normed, fun w v => ?_⟩
  by_cases hw : w ∈ ball (0 : Pl) 1
  · rw [indicator_of_mem hw, ← Real.norm_eq_abs]
    exact ((fderiv ℝ (b.normed volume) w).le_opNorm v).trans (by gcongr; exact hL w)
  · have : fderiv ℝ (b.normed volume) w = 0 := by
      refine image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (b.normed volume)) fun h' => hw ?_
      have := tsupport_fderiv_subset ℝ h'
      rw [b.tsupport_normed_eq] at this
      exact closedBall_subset_ball (by norm_num) this
    rw [this, indicator_of_notMem hw]
    simp

/-- The integral of a derivative of a test function is 0. -/
lemma integral_fderiv_eq_zero {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (v : Pl) : ∫ z, fderiv ℝ φ z v = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Pl)) (f := fun _ => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using hφ.integrable_fderiv_apply v) (by simpa using hφ.integrable volume)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.diff x)
  simpa using h

/-- The mollified flux, integrated by parts. -/
lemma mollified_flux (E : Set Pl) {G : Set Pl} {φ ρ : Pl → ℝ} (hφ : IsTest G φ) (hρ : IsTest univ ρ) (v : Pl) (r : ℝ) :
    r * ∫ w, ρ w * shiftInt E (fun z => fderiv ℝ φ z v) (r • w) = - ∫ w, fderiv ℝ ρ w v * shiftInt E φ (r • w) := by
  have hs : Continuous fun w : Pl => r • w := continuous_const_smul r
  have hd : ∀ w, HasFDerivAt (fun w : Pl => shiftInt E φ (r • w))
      ((shiftInt E (fderiv ℝ φ) (r • w)).comp (r • ContinuousLinearMap.id ℝ Pl)) w := fun w =>
    (hasFDerivAt_shiftInt E hφ (r • w)).comp w ((hasFDerivAt_id w).const_smul r)
  have hdv : ∀ w, fderiv ℝ (fun w : Pl => shiftInt E φ (r • w)) w v = r * shiftInt E (fun z => fderiv ℝ φ z v) (r • w) := by
    intro w
    rw [(hd w).fderiv, ← shiftInt_apply E hφ]
    simp
  have hc1 : Continuous fun w : Pl => shiftInt E φ (r • w) := (continuous_shiftInt E hφ.cont hφ.compact).comp hs
  have hc2 : Continuous fun w : Pl => shiftInt E (fun z => fderiv ℝ φ z v) (r • w) :=
    (continuous_shiftInt E (hφ.cont_fderiv_apply v) (hφ.compact_fderiv_apply v)).comp hs
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Pl)) (f := ρ)
    (g := fun w : Pl => shiftInt E φ (r • w)) (v := v)
    (((hρ.cont_fderiv_apply v).mul hc1).integrable_of_hasCompactSupport (hρ.compact_fderiv_apply v).mul_right)
    (by
      simp_rw [hdv]
      exact (hρ.cont.mul (continuous_const.mul hc2)).integrable_of_hasCompactSupport hρ.compact.mul_right)
    ((hρ.cont.mul hc1).integrable_of_hasCompactSupport hρ.compact.mul_right)
    (fun x _ => hρ.diff x) (fun x _ => (hd x).differentiableAt)
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hdv]
  ring

/-- The mollified flux tends to the flux. -/
lemma tendsto_mollified (E : Set Pl) {f ρ : Pl → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hρ : IsTest univ ρ)
    (h1 : ∫ w, ρ w = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, ρ w * shiftInt E f (r n • w)) atTop (𝓝 (∫ z in E, f z)) := by
  have hcs := continuous_shiftInt E hf hc
  have hlim : ∫ w, ρ w * shiftInt E f 0 = ∫ z in E, f z := by
    rw [integral_mul_const, h1, one_mul]
    simp [shiftInt]
  have hb : ∀ u, ‖shiftInt E f u‖ ≤ ∫ z, ‖f z‖ := by
    intro u
    calc ‖shiftInt E f u‖ ≤ ∫ z in E, ‖f (z + u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖f (z + u)‖ := setIntegral_le_integral
          ((hf.integrable_of_hasCompactSupport hc).norm.comp_add_right u) (ae_of_all _ fun _ => norm_nonneg _)
      _ = ∫ z, ‖f z‖ := integral_add_right_eq_self (fun z => ‖f z‖) u
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun w => ‖ρ w‖ * ∫ z, ‖f z‖) ?_ ?_ ?_ ?_
  · exact fun n => (hρ.cont.mul (hcs.comp (continuous_const_smul (r n)))).aestronglyMeasurable
  · exact (hρ.integrable volume).norm.mul_const _
  · intro n
    refine ae_of_all _ fun w => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · refine ae_of_all _ fun w => Tendsto.const_mul _ ?_
    have h2 : Tendsto (fun n => r n • w) atTop (𝓝 (0 : Pl)) := by simpa using hr.smul_const w
    exact (hcs.tendsto 0).comp h2

end E99Hoop.Dens
