module

public import E99Hoop.Block.CalibFn

@[expose] public section

/-!
# The calibration: length on the rim of the block (helper C of Lean push HBLK)

* `isRim`: the rim of the block satisfies `Dens.IsRim` (from `Dens.isRim_half`).
* `sigma_univ`, `sigma_ball`: its length is `lam`, and small disks round a rim point have length `2 r`.
* `tendsto_density`: a finite measure has a density along the rim at almost every rim point, its derivative against length (Besicovitch; the
  model is `Limit.tendsto_rim_density` for the circle), and `inner_zero`: the part inside the block has density 0 there (model: `Price.inner_mass_zero`).
* `density_mass`: the integral of the density and the mass of the block add up to at most the total mass.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block.Ca

noncomputable section

variable (S : Runs) {ι : ℝ}

theorem G'_eq (ι : ℝ) : S.G' ι = rect S.φ 0 S.lam (-(3 * ι * S.lam)) 1 := by
  ext z
  simp only [Runs.G', rect, Set.mem_ofPred_eq, Set.mem_Ioo]
  tauto

theorem mem_half (z : ℝ²) : z ∈ Dens.halfPlane 0 S.ν ↔ lvl 0 S.φ z < 0 := Iff.rfl

theorem G_eq (ι : ℝ) : S.G ι = rect S.φ 0 S.lam (-(3 * ι * S.lam)) 0 := by
  ext z
  rw [Runs.G, Set.mem_inter_iff, mem_half, G'_eq]
  simp only [rect, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h2, h3, h1⟩
  · rintro ⟨h2, h3, h1⟩
    exact ⟨h1, h2, h3, by linarith⟩

theorem isOpen_G' (ι : ℝ) : IsOpen (S.G' ι) := by
  rw [G'_eq]
  exact isOpen_rect _ _ _ _ _

theorem bounded_G' (ι : ℝ) : Bornology.IsBounded (S.G' ι) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := S.lam + (|3 * ι * S.lam| + 1))).subset fun z hz => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have h5 := Price.dist_le_pos_lvl 0 S.φ z 0
  have h6 : pos 0 S.φ 0 = 0 := by rw [pos, sub_zero, inner_zero_left]
  have h7 : lvl 0 S.φ 0 = 0 := by rw [lvl, sub_zero, inner_zero_left]
  rw [h6, h7, sub_zero, sub_zero, abs_of_pos h1] at h5
  have h8 : |lvl 0 S.φ z| ≤ |3 * ι * S.lam| + 1 := by
    rw [abs_le]
    have := le_abs_self (3 * ι * S.lam)
    have := abs_nonneg (3 * ι * S.lam)
    constructor <;> linarith
  rw [Metric.mem_closedBall]
  linarith

/-- **The rim of the block.** -/
theorem isRim (ι : ℝ) : Dens.IsRim (S.G ι) (S.G' ι) (S.σ ι) (fun _ => S.ν) 1 :=
  Dens.isRim_half (isFrame_e S.φ) 0 (isOpen_G' S ι) (bounded_G' S ι)

theorem sigma_finite (ι : ℝ) : IsFiniteMeasure (S.σ ι) :=
  Dens.lineMeasure_finite (norm_e _) (isOpen_G' S ι) (bounded_G' S ι) 0

theorem pos_line (t : ℝ) : pos 0 S.φ ((0 : ℝ²) + t • e S.φ) = t := by
  rw [pos, sub_zero, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e]
  ring

theorem lvl_line (t : ℝ) : lvl 0 S.φ ((0 : ℝ²) + t • e S.φ) = 0 := by
  rw [lvl, sub_zero, zero_add, real_inner_smul_left, (isFrame_e S.φ).orth, mul_zero]

theorem eq_line {x : ℝ²} (hx : lvl 0 S.φ x = 0) : x = (0 : ℝ²) + pos 0 S.φ x • e S.φ := by
  have h := (isFrame_e S.φ).expand x
  rw [real_inner_comm x (e S.φ), real_inner_comm x (e (S.φ + π / 2))] at h
  rw [lvl, sub_zero] at hx
  rw [hx, zero_smul, add_zero] at h
  rw [zero_add, pos, sub_zero]
  exact h

/-- The length of the rim. -/
theorem sigma_univ (hι : 0 < ι) : (S.σ ι).real Set.univ = S.lam := by
  have hl := S.lam_pos
  have h : {t : ℝ | (0 : ℝ²) + t • e S.φ ∈ Set.univ ∩ S.G' ι} = Set.Ioo 0 S.lam := by
    ext t
    simp only [Set.univ_inter, Runs.G', Set.mem_ofPred_eq, pos_line, lvl_line, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, by have : 0 < 3 * ι * S.lam := by positivity
                        linarith, one_pos⟩
  rw [measureReal_def, Runs.σ, Dens.lineMeasure_apply MeasurableSet.univ (isOpen_G' S ι).measurableSet, h, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hl.le]

/-- Almost all of the length lies on the rim. -/
theorem ae_rim (ι : ℝ) : ∀ᵐ x ∂(S.σ ι), x ∈ S.G' ι ∧ lvl 0 S.φ x = 0 := by
  have hm : MeasurableSet {x : ℝ² | x ∈ S.G' ι ∧ lvl 0 S.φ x = 0} :=
    (isOpen_G' S ι).measurableSet.inter (isClosed_eq (continuous_lvl _) continuous_const).measurableSet
  rw [ae_iff, show {x : ℝ² | ¬(x ∈ S.G' ι ∧ lvl 0 S.φ x = 0)} = {x : ℝ² | x ∈ S.G' ι ∧ lvl 0 S.φ x = 0}ᶜ from rfl, Runs.σ,
    Dens.lineMeasure_apply hm.compl (isOpen_G' S ι).measurableSet]
  convert measure_empty (μ := (volume : Measure ℝ))
  exact iff_of_false (fun ht => ht.1 ⟨ht.2, lvl_line S _⟩) (Set.notMem_empty _)

/-- Small disks round a rim point. -/
theorem sigma_ball {x : ℝ²} (hx : x ∈ S.G' ι) (h0 : lvl 0 S.φ x = 0) : ∀ᶠ r : ℝ in 𝓝[>] 0, (S.σ ι).real (Metric.closedBall x r) = 2 * r := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (isOpen_G' S ι) x hx
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have h1 : Metric.closedBall x r ⊆ S.G' ι := (Metric.closedBall_subset_ball hr.2).trans hb
  have h2 : {t : ℝ | (0 : ℝ²) + t • e S.φ ∈ Metric.closedBall x r ∩ S.G' ι} = Metric.closedBall (pos 0 S.φ x) r := by
    rw [Set.inter_eq_left.2 h1]
    ext t
    rw [Set.mem_ofPred_eq, Metric.mem_closedBall, Metric.mem_closedBall]
    conv_lhs => rw [eq_line S h0]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, norm_e, mul_one, Real.dist_eq, Real.norm_eq_abs]
  rw [measureReal_def, Runs.σ, Dens.lineMeasure_apply Metric.isClosed_closedBall.measurableSet (isOpen_G' S ι).measurableSet, h2,
    ← measureReal_def, Real.volume_real_closedBall hr.1.le]

/-- **The density along the rim** is the derivative against length. -/
theorem tendsto_density (ι : ℝ) (μ : Measure ℝ²) [IsFiniteMeasure μ] : ∀ᵐ x ∂(S.σ ι),
    Tendsto (fun r : ℝ => μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 (μ.rnDeriv (S.σ ι) x).toReal) := by
  have := sigma_finite S ι
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ (S.σ ι), Measure.rnDeriv_lt_top μ (S.σ ι), ae_rim S ι] with x h1 h2 h3
  refine ((ENNReal.tendsto_toReal h2.ne).comp h1).congr' ?_
  filter_upwards [sigma_ball S h3.1 h3.2] with r hr
  rw [Function.comp_apply, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, hr]

/-- **The block has density 0** at almost every rim point. -/
theorem inner_zero (ι : ℝ) (μ : Measure ℝ²) [IsFiniteMeasure μ] : ∀ᵐ x ∂(S.σ ι),
    Tendsto (fun r : ℝ => (μ.restrict (S.G ι)).real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
  have := sigma_finite S ι
  have hG := (isRim S ι).isOpen.measurableSet
  have hsing : (μ.restrict (S.G ι)).MutuallySingular (S.σ ι) := by
    refine ⟨(S.G ι)ᶜ, hG.compl, ?_, ?_⟩
    · rw [Measure.restrict_apply hG.compl, Set.compl_inter_self, measure_empty]
    · rw [compl_compl, measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_rim S ι] with x hx h
      have h1 : lvl 0 S.φ x < 0 := (mem_half S x).1 h.1
      exact h1.ne hx.2
  filter_upwards [tendsto_density S ι (μ.restrict (S.G ι)), hsing.rnDeriv_ae_eq_zero] with x h1 h2
  rwa [h2, Pi.zero_apply, ENNReal.toReal_zero] at h1

theorem integrable_density (ι : ℝ) (μ : Measure ℝ²) [IsFiniteMeasure μ] : Integrable (fun x => (μ.rnDeriv (S.σ ι) x).toReal) (S.σ ι) :=
  have := sigma_finite S ι
  Measure.integrable_toReal_rnDeriv

/-- **The masses add up.** -/
theorem density_mass (ι : ℝ) (μ : Measure ℝ²) [IsFiniteMeasure μ] :
    ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + μ.real (S.G ι) ≤ μ.real Set.univ := by
  have := sigma_finite S ι
  have hG := (isRim S ι).isOpen.measurableSet
  have h0 : S.σ ι (S.G ι) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_rim S ι] with x hx h
    have h1 : lvl 0 S.φ x < 0 := (mem_half S x).1 h.1
    exact h1.ne hx.2
  have h1 : (S.σ ι).restrict (S.G ι)ᶜ = S.σ ι := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [measure_eq_zero_iff_ae_notMem] at h0
    exact h0
  have h2 := Measure.setIntegral_toReal_rnDeriv_le (μ := μ) (ν := S.σ ι) (s := (S.G ι)ᶜ) (measure_ne_top _ _)
  rw [h1] at h2
  have h3 := measureReal_add_measureReal_compl (μ := μ) hG
  linarith

end

end E99Hoop.Block.Ca
