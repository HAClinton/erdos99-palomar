module

public import E99Hoop.Interfaces.HoopLimit
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

/-!
# The rim of the limit object: two statements that need no hoops

* `rimMass : RimMass`: the density `a` of `μ` on the unit circle is integrable, and `∫ a + μ(open disk) ≤ μ(closed disk)`. The measure `μ` is
  differentiated against length on the circle (Besicovitch).
* `measurableSet_trace`: the set of the angles at which a measurable set has the trace is measurable (the text's remark in 2.5: rational radii are enough).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

noncomputable section

theorem continuous_e : Continuous e := by
  unfold e
  fun_prop

theorem dist_e_e (α β : ℝ) : dist (e α) (e β) = 2 * |Real.sin ((α - β) / 2)| := by
  have h1 := Real.cos_two_mul ((α - β) / 2)
  rw [show 2 * ((α - β) / 2) = α - β by ring] at h1
  have h2 := Real.sin_sq_add_cos_sq ((α - β) / 2)
  refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [dist_eq_norm, norm_sub_sq_real, norm_e, norm_e, inner_e_e, mul_pow, sq_abs]
  linarith

theorem neg_le_sin {x : ℝ} (h : 0 ≤ x) : -x ≤ Real.sin x := by
  rcases le_total x π with h1 | h1
  · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h h1]
  · linarith [Real.neg_one_le_sin x, Real.pi_gt_three]

theorem abs_sin_le_self (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_le]
    exact ⟨neg_le_sin h, Real.sin_le h⟩
  · have h' : 0 ≤ -x := neg_nonneg.2 h
    rw [← abs_neg (Real.sin x), ← Real.sin_neg, abs_of_nonpos h, abs_le]
    exact ⟨neg_le_sin h', Real.sin_le h'⟩

/-- Length on the unit circle, as a measure on the plane. -/
def arcLen : Measure ℝ² := (volume.restrict turn).map e

instance : IsFiniteMeasure arcLen := by
  unfold arcLen
  infer_instance

theorem arcLen_real {B : Set ℝ²} (hB : MeasurableSet B) : arcLen.real B = volume.real (e ⁻¹' B ∩ turn) := by
  rw [arcLen, map_measureReal_apply continuous_e.measurable hB, measureReal_restrict_apply (continuous_e.measurable hB)]

/-- The part of the turn that `e` maps into a small disk round `e α` is nearly the interval of the same radius. -/
theorem near_angle {α : ℝ} (hα : α ∈ Set.Ioo 0 (2 * π)) : ∀ᶠ r : ℝ in 𝓝[>] 0,
    Metric.closedBall α r ⊆ e ⁻¹' Metric.closedBall (e α) r ∩ turn ∧
      e ⁻¹' Metric.closedBall (e α) r ∩ turn ⊆ Metric.closedBall α (2 * Real.arcsin (r / 2)) := by
  have hπ := Real.pi_pos
  set m := max α (2 * π - α) with hm
  have hm2 : m < 2 * π := max_lt hα.2 (by linarith [hα.1])
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min α (2 * π - α) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min hα.1 (by linarith [hα.2])))
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 2 := nhdsWithin_le_nhds (eventually_lt_nhds two_pos)
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, Real.arcsin (r / 2) < π - m / 2 := by
    have hc : Tendsto (fun r : ℝ => Real.arcsin (r / 2)) (𝓝 0) (𝓝 (Real.arcsin (0 / 2))) :=
      (Real.continuous_arcsin.comp (continuous_id.div_const 2)).tendsto 0
    rw [zero_div, Real.arcsin_zero] at hc
    exact nhdsWithin_le_nhds (hc.eventually_lt_const (by linarith))
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with r hr1 hr2 hr3 hr0
  have hr0 : 0 < r := hr0
  constructor
  · intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    have h4 := abs_le.1 ht
    have h5 := lt_min_iff.1 hr1
    refine ⟨?_, by constructor <;> linarith⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_e_e]
    have h6 := abs_sin_le_self ((t - α) / 2)
    rw [abs_div, abs_two] at h6
    linarith
  · rintro t ⟨ht1, ht2⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_e_e] at ht1
    rw [Metric.mem_closedBall, Real.dist_eq]
    set y := |t - α| / 2 with hy
    have hy0 : 0 ≤ y := by positivity
    have hym : y ≤ m / 2 := by
      have : |t - α| ≤ m := abs_le.2 ⟨by linarith [le_max_left α (2 * π - α), ht2.1], by linarith [le_max_right α (2 * π - α), ht2.2]⟩
      linarith
    have hsin : Real.sin y ≤ r / 2 := by
      have h4 : |Real.sin ((t - α) / 2)| = |Real.sin y| := by
        rw [hy]
        rcases abs_cases (t - α) with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]
        · rw [h, neg_div, Real.sin_neg, abs_neg]
      rw [h4] at ht1
      linarith [le_abs_self (Real.sin y)]
    have hs0 : 0 ≤ Real.arcsin (r / 2) := Real.arcsin_nonneg.2 (by positivity)
    have hs1 : Real.sin (Real.arcsin (r / 2)) = r / 2 := Real.sin_arcsin (by linarith) (by linarith)
    by_contra hlt
    have hlt : Real.arcsin (r / 2) < y := by linarith [not_le.1 hlt]
    rcases le_total y (π / 2) with h7 | h7
    · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h7 hlt
      linarith
    · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := Real.arcsin (r / 2)) (y := π - y) (by linarith) (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at this
      linarith

theorem arcLen_ball {α : ℝ} (hα : α ∈ Set.Ioo 0 (2 * π)) :
    Tendsto (fun r : ℝ => arcLen.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun r : ℝ => 2 * Real.arcsin (r / 2)) 1 0 := by
    have h1 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) 0 := (hasDerivAt_id (0 : ℝ)).div_const 2
    have h2 : HasDerivAt Real.arcsin (1 / √(1 - (0 / 2 : ℝ) ^ 2)) (0 / 2 : ℝ) := Real.hasDerivAt_arcsin (by norm_num) (by norm_num)
    refine ((h2.comp (0 : ℝ) h1).const_mul 2).congr_deriv ?_
    norm_num
  have hs : Tendsto (fun r : ℝ => 2 * Real.arcsin (r / 2) / r) (𝓝[>] 0) (𝓝 1) := by
    have := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun z hz h => (Set.mem_Ioi.1 hz).ne' (Set.mem_singleton_iff.1 h)))
    refine this.congr fun r => ?_
    simp [slope_def_field]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [near_angle hα, self_mem_nhdsWithin] with r hr hr0
    have hr0 : 0 < r := hr0
    rw [arcLen_real Metric.isClosed_closedBall.measurableSet, le_div_iff₀ (by positivity), one_mul]
    have := measureReal_mono (μ := volume) hr.1 ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
    rwa [Real.volume_real_closedBall hr0.le] at this
  · filter_upwards [near_angle hα, self_mem_nhdsWithin] with r hr hr0
    have hr0 : 0 < r := hr0
    have h0 : 0 ≤ Real.arcsin (r / 2) := Real.arcsin_nonneg.2 (by positivity)
    rw [arcLen_real Metric.isClosed_closedBall.measurableSet, div_le_div_iff₀ (by positivity) hr0]
    have := measureReal_mono (μ := volume) hr.2 (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_real_closedBall (by positivity)] at this
    nlinarith

theorem ae_Ioo : ∀ᵐ α ∂(volume.restrict turn), α ∈ Set.Ioo 0 (2 * π) := by
  have h : ∀ᵐ α : ℝ, α ≠ 2 * π := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h] with α h1 h2
  exact ⟨h1.1, lt_of_le_of_ne h1.2 h2⟩

/-- The density on the circle is the derivative of `μ` with respect to length. -/
theorem density_eq (μ : Measure ℝ²) [IsFiniteMeasure μ] {a : ℝ → ℝ}
    (ha : ∀ᵐ α, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a α))) :
    ∀ᵐ α ∂(volume.restrict turn), a α = (μ.rnDeriv arcLen (e α)).toReal := by
  have h1 : ∀ᵐ α ∂(volume.restrict turn), Tendsto (fun r : ℝ => μ (Metric.closedBall (e α) r) / arcLen (Metric.closedBall (e α) r)) (𝓝[>] 0)
      (𝓝 (μ.rnDeriv arcLen (e α))) := ae_of_ae_map continuous_e.measurable.aemeasurable (Besicovitch.ae_tendsto_rnDeriv μ arcLen)
  have h2 : ∀ᵐ α ∂(volume.restrict turn), μ.rnDeriv arcLen (e α) < ⊤ :=
    ae_of_ae_map continuous_e.measurable.aemeasurable (Measure.rnDeriv_lt_top μ arcLen)
  filter_upwards [h1, h2, ae_restrict_of_ae ha, ae_Ioo] with α h1 h2 h3 h4
  have h5 := ((ENNReal.tendsto_toReal h2.ne).comp h1).mul (arcLen_ball h4)
  rw [mul_one] at h5
  refine tendsto_nhds_unique h3 (h5.congr' ?_)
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

/-- **`RimMass` holds.** -/
theorem rimMass : RimMass := by
  intro A L
  have hd := density_eq L.μ L.a_lim
  have hm : AEMeasurable e (volume.restrict turn) := continuous_e.measurable.aemeasurable
  have hi : Integrable (fun x => (L.μ.rnDeriv arcLen x).toReal) arcLen := Measure.integrable_toReal_rnDeriv
  have hi' : IntegrableOn L.a turn := ((integrable_map_measure hi.aestronglyMeasurable hm).1 hi).congr (hd.mono fun α h => h.symm)
  refine ⟨hi', ?_⟩
  have h1 : ∫ α in turn, L.a α = ∫ x, (L.μ.rnDeriv arcLen x).toReal ∂arcLen := by
    rw [integral_congr_ae hd]
    exact (integral_map hm hi.aestronglyMeasurable).symm
  have h2 : ∀ᵐ x ∂arcLen, x ∈ Metric.sphere (0 : ℝ²) 1 := by
    refine (ae_map_iff hm Metric.isClosed_sphere.measurableSet).2 (Eventually.of_forall fun α => ?_)
    change dist (e α) 0 = 1
    rw [dist_zero_right, norm_e]
  have h3 : ∫ x, (L.μ.rnDeriv arcLen x).toReal ∂arcLen ≤ L.μ.real (Metric.sphere (0 : ℝ²) 1) := by
    have := Measure.setIntegral_toReal_rnDeriv_le (μ := L.μ) (ν := arcLen) (s := Metric.sphere (0 : ℝ²) 1) (measure_ne_top _ _)
    rwa [Measure.restrict_eq_self_of_ae_mem h2] at this
  have h4 : L.μ.real (Metric.sphere (0 : ℝ²) 1) + L.μ.real (Metric.ball (0 : ℝ²) 1) = L.μ.real (Metric.closedBall (0 : ℝ²) 1) := by
    rw [← Metric.sphere_union_ball, measureReal_union Metric.sphere_disjoint_ball Metric.isOpen_ball.measurableSet]
  rw [h1]
  unfold HoopLimit.inner HoopLimit.mass
  linarith

/- Trace sets are measurable. -/

/-- The area near `e α` that is missing from `E`. -/
def gapArea (E : Set ℝ²) (α r : ℝ) : ℝ := volume.real ((Metric.ball 0 1 ∩ Metric.ball (e α) r) \ E)

theorem gapArea_mono (E : Set ℝ²) (α : ℝ) {r r' : ℝ} (h : r ≤ r') : gapArea E α r ≤ gapArea E α r' :=
  measureReal_mono (Set.sdiff_subset_sdiff_left (Set.inter_subset_inter_right _ (Metric.ball_subset_ball h)))
    ((measure_mono (Set.sdiff_subset.trans Set.inter_subset_left)).trans_lt measure_ball_lt_top).ne

theorem measurable_gapArea {E : Set ℝ²} (hE : MeasurableSet E) (r : ℝ) : Measurable fun α => gapArea E α r := by
  have h : MeasurableSet {p : ℝ × ℝ² | p.2 ∈ Metric.ball (0 : ℝ²) 1 \ E ∧ dist p.2 (e p.1) < r} :=
    (measurable_snd (Metric.isOpen_ball.measurableSet.diff hE)).inter
      (isOpen_lt (continuous_snd.dist (continuous_e.comp continuous_fst)) continuous_const).measurableSet
  have h2 := (measurable_measure_prodMk_left (ν := (volume : Measure ℝ²)) h).ennreal_toReal
  convert h2 using 2 with α
  rw [gapArea, measureReal_def]
  congr 2
  ext z
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Metric.mem_ball, Set.mem_preimage, Set.mem_ofPred_eq]
  tauto

theorem hasTrace_iff (E : Set ℝ²) (α : ℝ) :
    HasTrace E α ↔ ∀ k : ℕ, ∃ j : ℕ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / (j + 1) → gapArea E α q ≤ 1 / (k + 1) * (q : ℝ) ^ 2 := by
  constructor
  · intro h k
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, gapArea E α r / r ^ 2 < 1 / ((k : ℝ) + 1) := h.eventually_lt_const (by positivity)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < u from hu)
    refine ⟨j, fun q hq0 hq1 => ?_⟩
    have h2 : gapArea E α q / (q : ℝ) ^ 2 < 1 / ((k : ℝ) + 1) := hsub ⟨hq0, hq1.trans hj⟩
    rw [div_lt_iff₀ (by positivity)] at h2
    exact h2.le
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
    obtain ⟨j, hj⟩ := h k
    have hj0 : (0 : ℝ) < 1 / ((j : ℝ) + 1) / 2 := by positivity
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hj0), self_mem_nhdsWithin] with r hr1 hr0
    have hr0 : 0 < r := hr0
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < 2 * r by linarith)
    have h1 := hj q (hr0.trans hq1) (by linarith)
    have h2 := gapArea_mono E α hq1.le
    have h3 : (q : ℝ) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (hr0.trans hq1).le hq2.le 2
    have h4 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h5 : gapArea E α r < ε * r ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_left h3 h4.le
      have h7 := mul_lt_mul_of_pos_right hk (show 0 < (2 * r) ^ 2 by positivity)
      linarith [show ε / 4 * (2 * r) ^ 2 = ε * r ^ 2 by ring]
    have h8 : 0 ≤ gapArea E α r := measureReal_nonneg
    change dist (gapArea E α r / r ^ 2) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    exact h5

theorem measurableSet_trace {E : Set ℝ²} (hE : MeasurableSet E) : MeasurableSet {α | HasTrace E α} := by
  have h : {α | HasTrace E α} = ⋂ k : ℕ, ⋃ j : ℕ, ⋂ (q : ℚ) (_ : 0 < (q : ℝ)) (_ : (q : ℝ) < 1 / (j + 1)),
      {α | gapArea E α q ≤ 1 / (k + 1) * (q : ℝ) ^ 2} := by
    ext α
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact hasTrace_iff E α
  rw [h]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_gapArea hE q) measurable_const

/-- **Lemma 2.2 (b)**, what is left of it: at almost every angle some class has the trace. -/
def TraceCover : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ L : HoopLimit A, ∀ᵐ α, ∃ i, α ∈ L.K i

theorem traceParts_of_cover (h : TraceCover) : TraceParts := fun A hA L => ⟨fun i => measurableSet_trace (L.meas i), h A hA L⟩

end

end E99Hoop
