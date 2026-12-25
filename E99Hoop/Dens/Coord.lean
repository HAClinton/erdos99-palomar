module

public import E99Hoop.Dens.Shift
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! # Coordinates along and across a line: the flux through a half plane, the area of a strip

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

/-- `τ`, `ν` are orthonormal, and `(t, s) ↦ t τ + s ν` preserves area. -/
structure IsFrame (τ ν : Pl) : Prop where
  norm_left : ‖τ‖ = 1
  norm_right : ‖ν‖ = 1
  orth : inner ℝ τ ν = 0
  expand : ∀ z : Pl, z = inner ℝ τ z • τ + inner ℝ ν z • ν
  mp : MeasurePreserving (fun p : ℝ × ℝ => p.1 • τ + p.2 • ν) volume volume

lemma exists_frame {ν : Pl} (hν : ‖ν‖ = 1) : ∃ τ, IsFrame τ ν := by
  have h0 : Orthonormal ℝ (({1} : Set (Fin 2)).domRestrict fun _ => ν) := by
    constructor
    · intro i
      exact hν
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := h0.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb1 : b 1 = ν := hb 1 rfl
  refine ⟨b 0, b.norm_eq_one 0, hν, ?_, fun z => ?_, ?_⟩
  · rw [← hb1]
    exact b.orthonormal.2 (by decide)
  · have h2 := b.sum_repr' z
    rw [Fin.sum_univ_two, hb1] at h2
    exact h2.symm
  · have h1 := (b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin 2))).comp
      (volume_preserving_finTwoArrow ℝ).symm
    convert h1 using 1
    ext1 p
    simp only [Function.comp_apply]
    rw [← b.sum_repr_symm, Fin.sum_univ_two, hb1]
    rfl

namespace IsFrame

variable {τ ν : Pl}

lemma inner_right (h : IsFrame τ ν) (t s : ℝ) : inner ℝ (t • τ + s • ν) ν = s := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h.orth, real_inner_self_eq_norm_sq, h.norm_right]
  ring

lemma inner_left (h : IsFrame τ ν) (t s : ℝ) : inner ℝ (t • τ + s • ν) τ = t := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm τ ν, h.orth, real_inner_self_eq_norm_sq, h.norm_left]
  ring

lemma mp_add (h : IsFrame τ ν) (x : Pl) : MeasurePreserving (fun p : ℝ × ℝ => x + (p.1 • τ + p.2 • ν)) volume volume :=
  (measurePreserving_add_left (volume : Measure Pl) x).comp h.mp

/-- The flux of `φ ν` through a half plane is the integral of `φ` over the line. -/
lemma flux_half (h : IsFrame τ ν) {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (x : Pl) :
    ∫ z in {z | inner ℝ (z - x) ν < 0}, fderiv ℝ φ z ν = ∫ t : ℝ, φ (x + t • τ) := by
  have hHm : MeasurableSet {z : Pl | inner ℝ (z - x) ν < 0} :=
    (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  set f : Pl → ℝ := {z : Pl | inner ℝ (z - x) ν < 0}.indicator fun z => fderiv ℝ φ z ν with hf
  have hfi : Integrable f := (hφ.integrable_fderiv_apply ν).indicator hHm
  have hmp := h.mp_add x
  have h1 : ∫ z, f z = ∫ p : ℝ × ℝ, f (x + (p.1 • τ + p.2 • ν)) := by
    rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hfi.1), hmp.map_eq]
  have h2 : Integrable (fun p : ℝ × ℝ => f (x + (p.1 • τ + p.2 • ν))) (volume.prod volume) :=
    (hmp.integrable_comp hfi.1).2 hfi
  rw [← integral_indicator hHm, h1, Measure.volume_eq_prod, integral_prod _ h2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  let q : ℝ → ℝ := fun s => φ (x + (t • τ + s • ν))
  have hl : ∀ s, HasDerivAt (fun s : ℝ => x + (t • τ + s • ν)) ν s := fun s => by
    simpa using (((hasDerivAt_id s).smul_const ν).const_add (t • τ)).const_add x
  have hd : ∀ s, HasDerivAt q (fderiv ℝ φ (x + (t • τ + s • ν)) ν) s := fun s =>
    (hφ.diff _).hasFDerivAt.comp_hasDerivAt s (hl s)
  have hqs : ContDiff ℝ 1 q :=
    hφ.smooth.comp (contDiff_const.add (contDiff_const.add (contDiff_id.smul contDiff_const)))
  have hqc : HasCompactSupport q := by
    obtain ⟨R, hR⟩ := hφ.compact.isCompact.isBounded.subset_closedBall x
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun s hs => ?_
    change φ (x + (t • τ + s • ν)) = 0
    refine image_eq_zero_of_notMem_tsupport fun hmem => hs ?_
    have h3 := hR hmem
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at h3
    have h4 := abs_real_inner_le_norm (t • τ + s • ν) ν
    rw [h.inner_right, h.norm_right, mul_one] at h4
    exact abs_le.1 (h4.trans h3)
  have h5 := hqc.integral_Iic_deriv_eq hqs 0
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio] at h5
  have h6 : q 0 = φ (x + t • τ) := by simp [q]
  change ∫ s, f (x + (t • τ + s • ν)) = φ (x + t • τ)
  rw [← h6, ← h5]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have h7 : inner ℝ (x + (t • τ + s • ν) - x) ν = s := by rw [add_sub_cancel_left, h.inner_right]
  by_cases hs : s < 0
  · have h8 : x + (t • τ + s • ν) ∈ {z : Pl | inner ℝ (z - x) ν < 0} := by
      change inner ℝ (x + (t • τ + s • ν) - x) ν < 0
      rwa [h7]
    simp only [hf]
    rw [indicator_of_mem h8, indicator_of_mem (mem_Iio.2 hs), (hd s).deriv]
  · have h8 : x + (t • τ + s • ν) ∉ {z : Pl | inner ℝ (z - x) ν < 0} := by
      change ¬ inner ℝ (x + (t • τ + s • ν) - x) ν < 0
      rwa [h7]
    simp only [hf]
    rw [indicator_of_notMem h8, indicator_of_notMem (fun h9 => hs (mem_Iio.1 h9))]

/-- The area of the part of a disk close to a line through its centre. -/
lemma strip_le (h : IsFrame τ ν) (x : Pl) {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) :
    volume.real {z | z ∈ ball x r ∧ |inner ℝ (z - x) ν| ≤ k} ≤ 4 * r * k := by
  have hm1 : MeasurableSet {z : Pl | |inner ℝ (z - x) ν| ≤ k} :=
    (isClosed_le ((continuous_id.sub continuous_const).inner continuous_const).abs continuous_const).measurableSet
  have hm : MeasurableSet {z : Pl | z ∈ ball x r ∧ |inner ℝ (z - x) ν| ≤ k} := isOpen_ball.measurableSet.inter hm1
  have h1 := (h.mp_add x).measure_preimage hm.nullMeasurableSet
  have h2 : (fun p : ℝ × ℝ => x + (p.1 • τ + p.2 • ν)) ⁻¹' {z : Pl | z ∈ ball x r ∧ |inner ℝ (z - x) ν| ≤ k} ⊆
      Icc (-r) r ×ˢ Icc (-k) k := by
    rintro ⟨t, s⟩ ⟨h3, h4⟩
    simp only at h3 h4
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at h3
    rw [add_sub_cancel_left, h.inner_right] at h4
    have h5 := abs_real_inner_le_norm (t • τ + s • ν) τ
    rw [h.inner_left, h.norm_left, mul_one] at h5
    exact ⟨abs_le.1 (h5.trans h3.le), abs_le.1 h4⟩
  rw [measureReal_def, ← h1]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono h2).trans (le_of_eq ?_))
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

end IsFrame

end E99Hoop.Dens
