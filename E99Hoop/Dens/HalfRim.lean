module

public import E99Hoop.Dens.Rim

@[expose] public section

/-! # A straight rim satisfies `IsRim`

`G = G' ∩ {⟨z - x₀, ν⟩ < 0}` for a bounded open `G'`, `σ` = length on the line `⟨z - x₀, ν⟩ = 0` inside `G'`, outer normal `ν`, `c₀ = 1`.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

/-- The open half plane behind the line through `x₀` normal to `ν`. -/
def halfPlane (x₀ ν : Pl) : Set Pl := {z | inner ℝ (z - x₀) ν < 0}

/-- Length on the line `x₀ + ℝ τ`, inside `G'`. -/
noncomputable def lineMeasure (x₀ τ : Pl) (G' : Set Pl) : Measure Pl :=
  (Measure.map (fun t : ℝ => x₀ + t • τ) volume).restrict G'

variable {τ ν x₀ : Pl}

lemma isOpen_halfPlane (x₀ ν : Pl) : IsOpen (halfPlane x₀ ν) :=
  isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

lemma line_continuous (x₀ τ : Pl) : Continuous fun t : ℝ => x₀ + t • τ :=
  continuous_const.add (continuous_id.smul continuous_const)

lemma frontier_halfPlane (hν : ‖ν‖ = 1) (x₀ : Pl) : frontier (halfPlane x₀ ν) = {z | inner ℝ (z - x₀) ν = 0} := by
  refine Subset.antisymm (frontier_lt_subset_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const) ?_
  intro z hz
  have hz : inner ℝ (z - x₀) ν = 0 := hz
  rw [frontier_eq (isOpen_halfPlane x₀ ν)]
  refine ⟨?_, fun h => ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨z - (ε / 2) • ν, ?_, ?_⟩
    · change inner ℝ (z - (ε / 2) • ν - x₀) ν < 0
      rw [show z - (ε / 2) • ν - x₀ = (z - x₀) - (ε / 2) • ν by abel, inner_sub_left, hz, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν]
      linarith
    · rw [dist_eq_norm, sub_sub_cancel, norm_smul, hν, Real.norm_of_nonneg (by positivity)]
      linarith
  · have h : inner ℝ (z - x₀) ν < 0 := h
    exact absurd hz h.ne

/-- The flux of `φ τ` through a half plane whose boundary is parallel to `τ` is 0. -/
lemma flux_half_tangent (hτ : IsFrame τ ν) {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (x₀ : Pl) :
    ∫ z in halfPlane x₀ ν, fderiv ℝ φ z τ = 0 := by
  have hm := (isOpen_halfPlane x₀ ν).measurableSet
  have h1 : ∀ u : ℝ, shiftInt (halfPlane x₀ ν) φ (u • τ) = shiftInt (halfPlane x₀ ν) φ 0 := by
    intro u
    rw [shiftInt_eq_integral_indicator hm, shiftInt_eq_integral_indicator hm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h2 : y - u • τ ∈ halfPlane x₀ ν ↔ y - 0 ∈ halfPlane x₀ ν := by
      change inner ℝ (y - u • τ - x₀) ν < 0 ↔ inner ℝ (y - 0 - x₀) ν < 0
      rw [show y - u • τ - x₀ = (y - x₀) - u • τ by abel, inner_sub_left, real_inner_smul_left, hτ.orth, mul_zero, sub_zero, sub_zero]
    change (halfPlane x₀ ν).indicator (fun _ => (1 : ℝ)) (y - u • τ) * φ y = (halfPlane x₀ ν).indicator (fun _ => (1 : ℝ)) (y - 0) * φ y
    by_cases h : y - 0 ∈ halfPlane x₀ ν
    · rw [indicator_of_mem h, indicator_of_mem (h2.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (h2.1 h')]
  have h3 : HasDerivAt (fun u : ℝ => shiftInt (halfPlane x₀ ν) φ (u • τ)) (shiftInt (halfPlane x₀ ν) (fderiv ℝ φ) ((0 : ℝ) • τ) τ) 0 := by
    have h4 := hasFDerivAt_shiftInt (halfPlane x₀ ν) hφ ((0 : ℝ) • τ)
    have h5 : HasDerivAt (fun u : ℝ => u • τ) τ (0 : ℝ) := by
      have := (hasDerivAt_id (0 : ℝ)).smul_const τ
      rw [one_smul] at this
      exact this
    exact HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => u • τ) 0 h4 h5
  have h6 : HasDerivAt (fun u : ℝ => shiftInt (halfPlane x₀ ν) φ (u • τ)) 0 0 := by
    simp_rw [h1]
    exact hasDerivAt_const _ _
  have h7 := h3.unique h6
  rw [shiftInt_apply _ hφ] at h7
  simpa [shiftInt] using h7

lemma integral_line {G' : Set Pl} (hG' : IsOpen G') {f : Pl → ℝ} (hf : Continuous f) (h0 : ∀ z ∉ G', f z = 0) (x₀ τ : Pl) :
    ∫ z, f z ∂(lineMeasure x₀ τ G') = ∫ t : ℝ, f (x₀ + t • τ) := by
  rw [lineMeasure, ← integral_indicator hG'.measurableSet]
  have h1 : G'.indicator f = f := by
    refine indicator_eq_self.2 fun z hz => ?_
    by_contra h
    exact hz (h0 z h)
  rw [h1, integral_map (line_continuous x₀ τ).measurable.aemeasurable hf.aestronglyMeasurable]

lemma lineMeasure_apply {G' S : Set Pl} (hS : MeasurableSet S) (hG' : MeasurableSet G') (x₀ τ : Pl) :
    lineMeasure x₀ τ G' S = volume {t : ℝ | x₀ + t • τ ∈ S ∩ G'} := by
  rw [lineMeasure, Measure.restrict_apply hS, Measure.map_apply (line_continuous x₀ τ).measurable (hS.inter hG')]
  rfl

lemma lineMeasure_finite (hτ : ‖τ‖ = 1) {G' : Set Pl} (hG' : IsOpen G') (hb : Bornology.IsBounded G') (x₀ : Pl) :
    IsFiniteMeasure (lineMeasure x₀ τ G') := by
  refine ⟨?_⟩
  rw [lineMeasure_apply MeasurableSet.univ hG'.measurableSet, univ_inter]
  obtain ⟨R, hR⟩ := hb.subset_closedBall x₀
  refine (measure_mono (t := Icc (-R) R) fun t ht => ?_).trans_lt (by simp)
  have h1 := hR ht
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hτ, mul_one] at h1
  exact abs_le.1 h1

/-- **A straight rim.** -/
theorem isRim_half (hτ : IsFrame τ ν) (x₀ : Pl) {G' : Set Pl} (hG' : IsOpen G') (hb : Bornology.IsBounded G') :
    IsRim (halfPlane x₀ ν ∩ G') G' (lineMeasure x₀ τ G') (fun _ => ν) 1 := by
  have hfr : G' ∩ frontier (halfPlane x₀ ν ∩ G') = {z | inner ℝ (z - x₀) ν = 0} ∩ G' := by
    rw [inter_comm, frontier_inter_open_inter hG', frontier_halfPlane hτ.norm_right]
  have hlin : ∀ t : ℝ, inner ℝ (x₀ + t • τ - x₀) ν = 0 := fun t => by
    rw [add_sub_cancel_left, real_inner_smul_left, hτ.orth, mul_zero]
  have hlm : MeasurableSet {z : Pl | inner ℝ (z - x₀) ν = 0} :=
    (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  have hfin := lineMeasure_finite hτ.norm_left hG' hb x₀
  refine ⟨(isOpen_halfPlane x₀ ν).inter hG', hG', inter_subset_right, ?_, ?_, measurable_const,
    ae_of_all _ fun _ => hτ.norm_right, ?_, ?_⟩
  · rw [hfr]
    obtain ⟨R, hR⟩ := hb.subset_ball_lt 0 x₀
    have h1 := hτ.strip_le x₀ hR.1.le le_rfl
    rw [mul_zero] at h1
    have h2 : volume.real {z | z ∈ ball x₀ R ∧ |inner ℝ (z - x₀) ν| ≤ 0} = 0 := le_antisymm h1 measureReal_nonneg
    have h3 : volume {z | z ∈ ball x₀ R ∧ |inner ℝ (z - x₀) ν| ≤ 0} ≠ ⊤ :=
      ((measure_mono (show {z | z ∈ ball x₀ R ∧ |inner ℝ (z - x₀) ν| ≤ 0} ⊆ ball x₀ R from fun z hz => hz.1)).trans_lt (measure_ball_lt_top (x := x₀) (r := R))).ne
    refine measure_mono_null ?_ ((measureReal_eq_zero_iff h3).1 h2)
    rintro z ⟨hz1, hz2⟩
    exact ⟨hR.2 hz2, by rw [show inner ℝ (z - x₀) ν = 0 from hz1, abs_zero]⟩
  · rw [hfr, lineMeasure_apply (hlm.inter hG'.measurableSet).compl hG'.measurableSet]
    have : {t : ℝ | x₀ + t • τ ∈ ({z | inner ℝ (z - x₀) ν = 0} ∩ G')ᶜ ∩ G'} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun t ht => ht.1 ⟨hlin t, ht.2⟩
    rw [this, measure_empty]
  · intro p hp ρ hρ hpρ
    rw [hfr] at hp
    have hp0 : inner ℝ (p - x₀) ν = 0 := hp.1
    set t₀ := inner ℝ τ (p - x₀) with ht₀
    have hpe : p = x₀ + t₀ • τ := by
      have h1 := hτ.expand (p - x₀)
      rw [real_inner_comm (p - x₀) ν, hp0, zero_smul, add_zero] at h1
      rw [ht₀, ← h1]
      abel
    have h2 : Icc (t₀ - ρ) (t₀ + ρ) ⊆ {t : ℝ | x₀ + t • τ ∈ closedBall p ρ ∩ G'} := by
      intro t ht
      have h3 : x₀ + t • τ ∈ closedBall p ρ := by
        rw [mem_closedBall, dist_eq_norm, hpe, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hτ.norm_left, mul_one,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      exact ⟨h3, hpρ h3⟩
    have h4 := measure_mono (μ := (volume : Measure ℝ)) h2
    rw [← lineMeasure_apply isClosed_closedBall.measurableSet hG'.measurableSet, Real.volume_Icc] at h4
    have h5 := ENNReal.toReal_mono (measure_ne_top _ _) h4
    rw [ENNReal.toReal_ofReal (by linarith)] at h5
    rw [measureReal_def]
    linarith
  · intro φ v hφ
    have hi := hφ.integrable_fderiv_apply
    have hHm := (isOpen_halfPlane x₀ ν).measurableSet
    have e1 : ∫ z in halfPlane x₀ ν ∩ G', fderiv ℝ φ z v = ∫ z in halfPlane x₀ ν, fderiv ℝ φ z v := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hHm inter_subset_left fun z hz => ?_).symm
      rw [hφ.fderiv_eq_zero fun h => hz.2 ⟨hz.1, h⟩]
      rfl
    have e2 : ∀ z, fderiv ℝ φ z v = inner ℝ τ v * fderiv ℝ φ z τ + inner ℝ ν v * fderiv ℝ φ z ν := by
      intro z
      conv_lhs => rw [hτ.expand v]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [e1]
    simp_rw [e2]
    rw [integral_add ((hi τ).const_mul _).integrableOn ((hi ν).const_mul _).integrableOn, integral_const_mul, integral_const_mul,
      flux_half_tangent hτ hφ, mul_zero, zero_add, show ∫ z in halfPlane x₀ ν, fderiv ℝ φ z ν = ∫ t : ℝ, φ (x₀ + t • τ) from
        hτ.flux_half hφ x₀, integral_mul_const, integral_line hG' hφ.cont (fun z hz => hφ.eq_zero hz), real_inner_comm, mul_comm]

end E99Hoop.Dens
