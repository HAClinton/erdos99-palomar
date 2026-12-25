module

public import E99Hoop.Box.VertShift
public import E99Hoop.Dens.WeakDeriv

@[expose] public section

/-!
# Vertical fluxes, 3: the length of a class at the level `y` (Lean push HBOX, helper C)

`flux_level`: `∫_A η'(z₁) dz = ∫_{rect} η(z₁) (g z)₁ dm` for `η ∈ C¹` with compact support in `(0, Hb)`: the fields `χ_k(x) η(y) e_y`, `χ_k ↑ 1`.
`level_formula`: so (Fubini, du Bois-Reymond) the length of `A` at almost every level `y` is `c + ∫_{rect, z₁ ≥ y} (g z)₁ dm` with one constant `c`.
-/

open scoped EuclideanGeometry Topology ContDiff
open Real Filter MeasureTheory Set

namespace E99Hoop.Box.Ve

noncomputable section

open Dens

variable {m : Measure ℝ²}

/-- A compact subset of an interval lies in a closed interval inside it. -/
theorem exists_Icc {a b : ℝ} (hab : a < b) {K : Set ℝ} (hK : IsCompact K) (h : K ⊆ Ioo a b) : ∃ c d, a < c ∧ d < b ∧ K ⊆ Icc c d := by
  have h1 : IsCompact (insert ((a + b) / 2) K) := hK.insert _
  have h2 : insert ((a + b) / 2) K ⊆ Ioo a b := insert_subset ⟨by linarith, by linarith⟩ h
  obtain ⟨c, hc, hc'⟩ := h1.exists_isLeast (insert_nonempty _ _)
  obtain ⟨d, hd, hd'⟩ := h1.exists_isGreatest (insert_nonempty _ _)
  exact ⟨c, d, (h2 hc).1, (h2 hd).2, fun x hx => ⟨hc' (mem_insert_of_mem _ hx), hd' (mem_insert_of_mem _ hx)⟩⟩

/-- Smooth functions that increase to 1 on `(0, 1)`. -/
theorem exists_cut : ∃ χ : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ 1 (χ k)) ∧ (∀ k, tsupport (χ k) ⊆ Ioo 0 1) ∧ (∀ k x, 0 ≤ χ k x) ∧ (∀ k x, χ k x ≤ 1) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, χ k x = 1 := by
  have h : ∀ k : ℕ, ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ tsupport χ ⊆ Ioo 0 1 ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      ∀ x ∈ Icc (1 / ((k : ℝ) + 1)) (1 - 1 / ((k : ℝ) + 1)), χ x = 1 := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨φ, h1, _, h3, h4, h5, h6⟩ := exists_bump_line (K := Icc (1 / ((k : ℝ) + 1)) (1 - 1 / ((k : ℝ) + 1)))
      (U := Ioo (1 / ((k : ℝ) + 1) / 2) (1 - 1 / ((k : ℝ) + 1) / 2)) isCompact_Icc isOpen_Ioo
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    refine ⟨φ, h1, ?_, h4, h5, h6⟩
    have h7 : tsupport φ ⊆ Icc (1 / ((k : ℝ) + 1) / 2) (1 - 1 / ((k : ℝ) + 1) / 2) :=
      closure_minimal (fun x hx => by_contra fun h8 => hx (h3 x fun h9 => h8 (Ioo_subset_Icc_self h9))) isClosed_Icc
    exact h7.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  choose χ h1 h2 h3 h4 h5 using h
  refine ⟨χ, h1, h2, h3, h4, fun x hx => ?_⟩
  have hh0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hh0.eventually_lt_const hx.1, hh0.eventually_lt_const (show 0 < 1 - x by linarith [hx.2])] with k h6 h7
  exact h5 k x ⟨h6.le, by linarith⟩

/-- The product of functions of the two coordinates, as a test function. -/
theorem prod_test {Hb : ℝ} {χ η : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hη : ContDiff ℝ 1 η) (hχs : tsupport χ ⊆ Ioo 0 1) (hηs : tsupport η ⊆ Ioo 0 Hb) :
    IsTest (rect Hb) (fun z => χ (z 0) * η (z 1)) ∧ ∀ z, fderiv ℝ (fun z : ℝ² => χ (z 0) * η (z 1)) z (pt 0 1) = χ (z 0) * deriv η (z 1) := by
  have h0 : ∀ k : Fin 2, ContDiff ℝ 1 fun z : ℝ² => z k := fun k => (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).contDiff
  have hsub : tsupport (fun z : ℝ² => χ (z 0) * η (z 1)) ⊆ rect Hb := by
    have h1 : tsupport (fun z : ℝ² => χ (z 0) * η (z 1)) ⊆ (fun z : ℝ² => z 0) ⁻¹' tsupport χ ∩ (fun z : ℝ² => z 1) ⁻¹' tsupport η := by
      refine closure_minimal (fun z hz => ⟨subset_tsupport _ fun h => hz ?_, subset_tsupport _ fun h => hz ?_⟩)
        (((isClosed_tsupport χ).preimage (continuous_coord 0)).inter ((isClosed_tsupport η).preimage (continuous_coord 1)))
      · change χ (z 0) * η (z 1) = 0
        rw [h, zero_mul]
      · change χ (z 0) * η (z 1) = 0
        rw [h, mul_zero]
    rw [rect_eq, band_eq]
    exact h1.trans (inter_subset_inter (preimage_mono hχs) (preimage_mono hηs))
  refine ⟨⟨(hχ.comp (h0 0)).mul (hη.comp (h0 1)), ?_, hsub⟩, fun z => ?_⟩
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((isBounded_band 0 Hb).subset hsub)
  · have a1 : HasFDerivAt (fun z : ℝ² => χ (z 0)) (deriv χ (z 0) • (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ)) z :=
      HasDerivAt.comp_hasFDerivAt z (hχ.differentiable one_ne_zero (z 0)).hasDerivAt (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).hasFDerivAt
    have a2 : HasFDerivAt (fun z : ℝ² => η (z 1)) (deriv η (z 1) • (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ)) z :=
      HasDerivAt.comp_hasFDerivAt z (hη.differentiable one_ne_zero (z 1)).hasDerivAt (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).hasFDerivAt
    refine (congrArg (fun L : ℝ² →L[ℝ] ℝ => L (pt 0 1)) (a1.mul a2).fderiv).trans ?_
    simp [pt_zero, pt_one]

/-- **The vertical flux** of `η(z₁) e_y`, up to the sides of the rectangle. -/
theorem flux_level [IsFiniteMeasure m] {Hb : ℝ} {A : Set ℝ²} (hAs : A ⊆ rect Hb) (hA : MeasurableSet A) {g : ℝ² → ℝ²} (hgi : Integrable g m)
    (hg : HasFlux (rect Hb) m A g) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηs : tsupport η ⊆ Ioo 0 Hb) (hηc : HasCompactSupport η) :
    ∫ z in A, deriv η (z 1) = ∫ z in rect Hb, η (z 1) * g z 1 ∂m := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_cut
  have hR : MeasurableSet (rect Hb) := (isOpen_band 0 Hb).measurableSet
  have hAf : volume A ≠ ⊤ := ((measure_mono hAs).trans_lt (isBounded_band 0 Hb).measure_lt_top).ne
  have hk : ∀ k, ∫ z in A, χ k (z 0) * deriv η (z 1) = ∫ z, χ k (z 0) * η (z 1) * g z 1 ∂m := fun k => by
    obtain ⟨a1, a2⟩ := prod_test (h1 k) hη (h2 k) hηs
    have a3 := hg _ (pt 0 1) a1
    simp only [a2] at a3
    rw [a3]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [inner_eq_sum, pt_zero, pt_one, zero_mul, one_mul, zero_add]
  have hd : Continuous (deriv η) := hη.continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := hηc.deriv.exists_bound_of_continuous hd
  obtain ⟨M, hM⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hc0 := continuous_coord 0
  have hc1 := continuous_coord 1
  have hg1 : Integrable (fun z => g z 1) m := (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).integrable_comp hgi
  have L1 : Tendsto (fun k => ∫ z in A, χ k (z 0) * deriv η (z 1)) atTop (𝓝 (∫ z in A, deriv η (z 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => D) (fun k => ?_) (integrableOn_const hAf) (fun k => ae_of_all _ fun z => ?_) ?_
    · exact (((h1 k).continuous.comp hc0).mul (hd.comp hc1)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (h3 k _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h4 k _)).trans (hD _)
    · refine (ae_restrict_iff' hA).2 (ae_of_all _ fun z hz => ?_)
      have h6 := hAs hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h5 (z 0) ⟨h6.1, h6.2.1⟩] with k h7
      rw [h7, one_mul]
  have L2 : Tendsto (fun k => ∫ z, χ k (z 0) * η (z 1) * g z 1 ∂m) atTop (𝓝 (∫ z in rect Hb, η (z 1) * g z 1 ∂m)) := by
    rw [← integral_indicator hR]
    refine tendsto_integral_of_dominated_convergence (fun z => M * ‖g z 1‖) (fun k => ?_) (hg1.norm.const_mul M) (fun k => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · exact (((h1 k).continuous.comp hc0).mul (hη.continuous.comp hc1)).aestronglyMeasurable.mul hg1.1
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (h3 k _)]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) (h4 k _)).trans (hM _)) (norm_nonneg _)
    · by_cases hz0 : z 0 ∈ Ioo (0 : ℝ) 1
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h5 (z 0) hz0] with k h7
        rw [h7, one_mul]
        by_cases hz1 : z 1 ∈ Ioo 0 Hb
        · rw [indicator_of_mem (show z ∈ rect Hb from ⟨hz0.1, hz0.2, hz1.1, hz1.2⟩)]
        · rw [indicator_of_notMem (fun h : z ∈ rect Hb => hz1 ⟨h.2.2.1, h.2.2.2⟩), image_eq_zero_of_notMem_tsupport fun h => hz1 (hηs h), zero_mul]
      · rw [indicator_of_notMem (fun h : z ∈ rect Hb => hz0 ⟨h.1, h.2.1⟩)]
        refine tendsto_const_nhds.congr fun k => ?_
        rw [image_eq_zero_of_notMem_tsupport fun h => hz0 (h2 k h), zero_mul, zero_mul]
  simp only [hk] at L1
  exact tendsto_nhds_unique L1 L2

/-- The primitive of a function with integral 0 and compact support in `(0, Hb)`. -/
theorem primitive {Hb : ℝ} (hHb : 0 < Hb) {w : ℝ → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ioo 0 Hb) (h0 : ∫ t, w t = 0) :
    ContDiff ℝ 1 (fun y => ∫ t in Iic y, w t) ∧ tsupport (fun y => ∫ t in Iic y, w t) ⊆ Ioo 0 Hb ∧ HasCompactSupport (fun y => ∫ t in Iic y, w t) ∧
      ∀ y, deriv (fun y => ∫ t in Iic y, w t) y = w y := by
  have hi : Integrable w := hw.integrable_of_hasCompactSupport hwc
  have hd : ∀ y, HasDerivAt (fun y => ∫ t in Iic y, w t) (w y) y := fun y => by
    have h1 : (fun y => ∫ t in Iic y, w t) = fun y => (∫ t in Iic 0, w t) + ∫ t in (0 : ℝ)..y, w t := by
      funext y
      rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
      ring
    rw [h1]
    exact (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _) (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt).const_add _
  have hd' : deriv (fun y => ∫ t in Iic y, w t) = w := funext fun y => (hd y).deriv
  obtain ⟨c, d, hc, hd1, hcd⟩ := exists_Icc hHb hwc hws
  have hz : ∀ t, t ∉ Icc c d → w t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (hcd h)
  have hs : tsupport (fun y => ∫ t in Iic y, w t) ⊆ Icc c d := by
    refine closure_minimal (fun y hy => ?_) isClosed_Icc
    by_contra h1
    refine hy ?_
    change ∫ t in Iic y, w t = 0
    rw [mem_Icc, not_and_or, not_le, not_le] at h1
    rcases h1 with h1 | h1
    · exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hz t fun h2 => absurd (h2.1.trans ht) (not_le.2 h1)
    · have h3 : ∫ t in Iic y, w t = ∫ t, w t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hz t fun h2 => ht (mem_Iic.2 (h2.2.trans h1.le))
      rw [h3, h0]
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun y => (hd y).differentiableAt, by rw [hd']; exact hw⟩, hs.trans fun x hx => ⟨hc.trans_le hx.1, hx.2.trans_lt hd1⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs, fun y => (hd y).deriv⟩

/-- Fubini for a function of the level. -/
theorem integral_level {Hb : ℝ} {A : Set ℝ²} (hAs : A ⊆ rect Hb) (hA : MeasurableSet A) {w : ℝ → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) :
    ∫ z in A, w (z 1) = ∫ y, w y * volume.real (slice A y) := by
  have hAf : volume A ≠ ⊤ := ((measure_mono hAs).trans_lt (isBounded_band 0 Hb).measure_lt_top).ne
  obtain ⟨M, hM⟩ := hwc.exists_bound_of_continuous hw
  have h1 : Integrable (A.indicator fun z : ℝ² => w (z 1)) := by
    rw [integrable_indicator_iff hA]
    exact (integrableOn_const (C := M) hAf).mono' (hw.comp (continuous_coord 1)).aestronglyMeasurable (ae_of_all _ fun z => hM _)
  have h2 : Integrable (fun p : ℝ × ℝ => A.indicator (fun z : ℝ² => w (z 1)) (pt p.1 p.2)) (volume.prod volume) := (mp_pt.integrable_comp h1.1).2 h1
  rw [← integral_indicator hA]
  have h3 : ∫ z, A.indicator (fun z : ℝ² => w (z 1)) z = ∫ p : ℝ × ℝ, A.indicator (fun z : ℝ² => w (z 1)) (pt p.1 p.2) ∂(volume.prod volume) := by
    rw [← integral_map mp_pt.measurable.aemeasurable (by rw [mp_pt.map_eq]; exact h1.1), mp_pt.map_eq]
  rw [h3, integral_prod_symm _ h2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  have h4 : (fun x => A.indicator (fun z : ℝ² => w (z 1)) (pt x y)) = (slice A y).indicator fun _ => w y := by
    funext x
    by_cases hx : pt x y ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ slice A y from hx), pt_one]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ slice A y from hx)]
  rw [h4, integral_indicator (measurableSet_slice hA y), setIntegral_const, smul_eq_mul, mul_comm]

/-- Fubini for the primitive against the density. -/
theorem integral_primitive [IsFiniteMeasure m] {R : Set ℝ²} {f : ℝ² → ℝ} (hf : Integrable f m) {w : ℝ → ℝ} (hw : Integrable w) :
    ∫ z in R, (∫ t in Iic (z 1), w t) * f z ∂m = ∫ y, w y * ∫ z in R, {z : ℝ² | y ≤ z 1}.indicator f z ∂m := by
  have hS : MeasurableSet {p : ℝ² × ℝ | p.2 ≤ p.1 1} := (isClosed_le continuous_snd ((continuous_coord 1).comp continuous_fst)).measurableSet
  have h1 : Integrable (fun p : ℝ² × ℝ => f p.1 * w p.2) ((m.restrict R).prod volume) := hf.integrableOn.mul_prod hw
  have h2 := h1.indicator hS
  have h3 := integral_integral_swap (f := fun (z : ℝ²) (y : ℝ) => {p : ℝ² × ℝ | p.2 ≤ p.1 1}.indicator (fun p : ℝ² × ℝ => f p.1 * w p.2) (z, y)) h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (h3.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  · simp only
    rw [← integral_indicator measurableSet_Iic, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    by_cases ht : t ≤ z 1
    · rw [indicator_of_mem (mem_Iic.2 ht), indicator_of_mem (show (z, t) ∈ {p : ℝ² × ℝ | p.2 ≤ p.1 1} from ht), mul_comm]
    · rw [indicator_of_notMem (fun h => ht (mem_Iic.1 h)), indicator_of_notMem (show (z, t) ∉ {p : ℝ² × ℝ | p.2 ≤ p.1 1} from ht), zero_mul]
  · simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    by_cases ht : y ≤ z 1
    · rw [indicator_of_mem (show z ∈ {z : ℝ² | y ≤ z 1} from ht), indicator_of_mem (show (z, y) ∈ {p : ℝ² × ℝ | p.2 ≤ p.1 1} from ht), mul_comm]
    · rw [indicator_of_notMem (show z ∉ {z : ℝ² | y ≤ z 1} from ht), indicator_of_notMem (show (z, y) ∉ {p : ℝ² × ℝ | p.2 ≤ p.1 1} from ht), mul_zero]

/-- **The length of `A` at almost every level** is a constant plus the vertical flux density of `A` above the level. -/
theorem level_formula [IsFiniteMeasure m] {Hb : ℝ} (hHb : 0 < Hb) {A : Set ℝ²} (hAs : A ⊆ rect Hb) (hA : MeasurableSet A) {g : ℝ² → ℝ²}
    (hgm : Measurable g) (hgi : Integrable g m) (hg : HasFlux (rect Hb) m A g) :
    ∃ c : ℝ, ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → volume.real (slice A y) = c + ∫ z in rect Hb, {z : ℝ² | y ≤ z 1}.indicator (fun z => g z 1) z ∂m := by
  set N : ℝ → ℝ := fun y => ∫ z in rect Hb, {z : ℝ² | y ≤ z 1}.indicator (fun z => g z 1) z ∂m with hN
  have hg1 : Integrable (fun z => g z 1) m := (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).integrable_comp hgi
  have hg1m : Measurable fun z => g z 1 := (continuous_coord 1).measurable.comp hgm
  have hNm : StronglyMeasurable N := by
    have hS : MeasurableSet {p : ℝ × ℝ² | p.1 ≤ p.2 1} := (isClosed_le continuous_fst ((continuous_coord 1).comp continuous_snd)).measurableSet
    have h1 : Measurable ({p : ℝ × ℝ² | p.1 ≤ p.2 1}.indicator fun p => g p.2 1) := (hg1m.comp measurable_snd).indicator hS
    exact h1.stronglyMeasurable.integral_prod_right' (ν := m.restrict (rect Hb))
  have hNb : ∀ y, ‖N y‖ ≤ ∫ z in rect Hb, ‖g z 1‖ ∂m := fun y =>
    norm_integral_le_of_norm_le hg1.norm.integrableOn (ae_of_all _ fun z => norm_indicator_le_norm_self _ _)
  have hsl : ∀ y, slice A y ⊆ Ioo 0 1 := fun y x hx => by
    have h1 := hAs hx
    rw [← pt_zero x y]
    exact ⟨h1.1, h1.2.1⟩
  have hMb : ∀ y, ‖volume.real (slice A y)‖ ≤ 1 := fun y => by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (measureReal_mono (hsl y) measure_Ioo_lt_top.ne).trans (le_of_eq ?_)
    simp
  have hMm : Measurable fun y => volume.real (slice A y) := (measurable_slice hA).ennreal_toReal
  set f : ℝ → ℝ := fun y => volume.real (slice A y) - N y with hf
  have hfm : AEStronglyMeasurable f volume := (hMm.stronglyMeasurable.sub hNm).aestronglyMeasurable
  set C := 1 + ∫ z in rect Hb, ‖g z 1‖ ∂m with hC
  have hfb : ∀ y, ‖f y‖ ≤ C := fun y => (norm_sub_le _ _).trans (add_le_add (hMb y) (hNb y))
  -- the flux identity for functions with integral 0
  have key : ∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ Ioo 0 Hb → ∫ t, w t = 0 → ∫ y, w y * f y = 0 := by
    intro w h1 h2 h3 h4
    obtain ⟨p1, p2, p3, p4⟩ := primitive hHb h1 h2 h3 h4
    have h5 := flux_level hAs hA hgi hg p1 p2 p3
    simp only [p4] at h5
    have hwi : Integrable w := h1.integrable_of_hasCompactSupport h2
    rw [integral_level hAs hA h1 h2, integral_primitive hg1 hwi] at h5
    have i1 : Integrable fun y => w y * volume.real (slice A y) := hwi.mul_bdd (c := 1) hMm.aestronglyMeasurable (ae_of_all _ hMb)
    have i2 : Integrable fun y => w y * N y := hwi.mul_bdd (c := _) hNm.aestronglyMeasurable (ae_of_all _ hNb)
    simp only [hf, mul_sub]
    rw [integral_sub i1 i2, h5, sub_self]
  -- a fixed bump
  let ρ : ContDiffBump (Hb / 2) := ⟨Hb / 8, Hb / 4, by positivity, by linarith⟩
  have hρs : tsupport (ρ.normed volume) ⊆ Ioo 0 Hb := by
    rw [ρ.tsupport_normed_eq]
    intro x hx
    change x ∈ Metric.closedBall (Hb / 2) (Hb / 4) at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨∫ y, ρ.normed volume y * f y, ?_⟩
  set c := ∫ y, ρ.normed volume y * f y with hc
  have hmain : ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → f y - c = 0 := by
    have hli : LocallyIntegrable (fun y => f y - c) volume :=
      (locallyIntegrable_const (C + ‖c‖)).mono (hfm.sub aestronglyMeasurable_const) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ C + ‖c‖)]
        exact (norm_sub_le _ _).trans (add_le_add (hfb y) le_rfl))
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo (hli.locallyIntegrableOn _) fun ψ h1 h2 h3 => ?_
    have hψi : Integrable ψ := h1.continuous.integrable_of_hasCompactSupport h2
    have hρi : Integrable (ρ.normed volume) := ρ.integrable_normed
    have h4 := key (fun y => ψ y - (∫ t, ψ t) * ρ.normed volume y) (h1.continuous.sub (continuous_const.mul ρ.continuous_normed))
      (h2.sub ρ.hasCompactSupport_normed.mul_left)
      ((tsupport_sub _ _).trans (union_subset h3 ((closure_mono (Function.support_mul_subset_right _ _)).trans hρs)))
      (by rw [integral_sub hψi (hρi.const_mul _), integral_const_mul, ρ.integral_normed, mul_one, sub_self])
    have i1 : Integrable fun y => ψ y * f y := hψi.mul_bdd (c := C) hfm (ae_of_all _ hfb)
    have i2 : Integrable fun y => ρ.normed volume y * f y := hρi.mul_bdd (c := C) hfm (ae_of_all _ hfb)
    simp only [sub_mul, mul_assoc] at h4
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul, ← hc] at h4
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub i1 (hψi.mul_const _), integral_mul_const]
    exact h4
  filter_upwards [hmain] with y h1 h2
  have h3 := h1 h2
  simp only [hf] at h3
  linarith

end

end E99Hoop.Box.Ve
