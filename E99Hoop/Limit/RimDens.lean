module

public import E99Hoop.Interfaces.RimFacts

@[expose] public section

/-!
# Section 2.5: the density on the unit circle exists (Lean push HLIM)

`exists_rim_density`: for a finite measure `μ` on the plane, at almost every angle `α` the quotient `μ(B̄(e α, r)) / 2r` has a limit as `r → 0`.
Besicovitch differentiation of `μ` against arc length (`arcLen`, `arcLen_ball`, `near_angle` of push HBASE's `RimFacts`), then periodicity.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Limit

noncomputable section

/-- In one turn the density is the derivative against arc length. -/
theorem tendsto_rim_density (μ : Measure ℝ²) [IsFiniteMeasure μ] : ∀ᵐ α ∂(volume.restrict turn),
    Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 (μ.rnDeriv arcLen (e α)).toReal) := by
  have h1 : ∀ᵐ α ∂(volume.restrict turn), Tendsto (fun r : ℝ => μ (Metric.closedBall (e α) r) / arcLen (Metric.closedBall (e α) r)) (𝓝[>] 0)
      (𝓝 (μ.rnDeriv arcLen (e α))) := ae_of_ae_map continuous_e.measurable.aemeasurable (Besicovitch.ae_tendsto_rnDeriv μ arcLen)
  have h2 : ∀ᵐ α ∂(volume.restrict turn), μ.rnDeriv arcLen (e α) < ⊤ :=
    ae_of_ae_map continuous_e.measurable.aemeasurable (Measure.rnDeriv_lt_top μ arcLen)
  filter_upwards [h1, h2, ae_Ioo] with α h1 h2 h4
  have h5 := ((ENNReal.tendsto_toReal h2.ne).comp h1).mul (arcLen_ball h4)
  rw [mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [near_angle h4, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have hpos : 0 < arcLen.real (Metric.closedBall (e α) r) := by
    rw [arcLen_real Metric.isClosed_closedBall.measurableSet]
    have := measureReal_mono (μ := volume) hr.1 ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
    rw [Real.volume_real_closedBall hr0.le] at this
    linarith
  simp only [Function.comp_apply, ENNReal.toReal_div]
  rw [← measureReal_def, ← measureReal_def]
  field_simp

/-- A property of the points of the circle that holds at almost every angle of one turn holds at almost every angle. -/
theorem ae_of_ae_turn {p : ℝ² → Prop} (h : ∀ᵐ α ∂(volume.restrict turn), p (e α)) : ∀ᵐ α : ℝ, p (e α) := by
  have h0 : volume ({α : ℝ | ¬ p (e α)} ∩ turn) = 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h
    exact h
  have h1 : {α : ℝ | ¬ p (e α)} ⊆ ⋃ k : ℤ, (fun α : ℝ => α + k * (2 * π)) ⁻¹' ({α : ℝ | ¬ p (e α)} ∩ turn) := by
    intro α hα
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc (show (0 : ℝ) < 2 * π by positivity) α 0
    rw [zsmul_eq_mul, zero_add] at hk
    refine Set.mem_iUnion.2 ⟨k, ?_, hk⟩
    change ¬ p (e (α + k * (2 * π)))
    rwa [e_add_int_two_pi]
  rw [ae_iff]
  refine measure_mono_null h1 (measure_iUnion_null fun k => ?_)
  rw [measure_preimage_add_right]
  exact h0

/-- **The density on the circle.** -/
theorem exists_rim_density (μ : Measure ℝ²) [IsFiniteMeasure μ] : ∃ a : ℝ → ℝ,
    ∀ᵐ α, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a α)) :=
  ⟨fun α => (μ.rnDeriv arcLen (e α)).toReal,
    ae_of_ae_turn (p := fun x => Tendsto (fun r : ℝ => μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 (μ.rnDeriv arcLen x).toReal))
      (tendsto_rim_density μ)⟩

end

end E99Hoop.Limit
