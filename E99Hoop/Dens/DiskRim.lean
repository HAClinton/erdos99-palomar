module

public import E99Hoop.Basic
public import E99Hoop.Dens.Rim

@[expose] public section

/-! # Circles and arcs satisfy `IsRim`

`G = B(c, R) ∩ G'` for an open `G' ⊆ B(c, 2 R)`, `σ` = arc length on the circle inside `G'`, outer normal `(z - c) / R`, `c₀ = 1`. With
`G' = B(c, 2 R)` this is the whole disk; a smaller `G'` gives an arc. The Gauss–Green formula for the disk (`green_disk`) comes from
polar coordinates and the fundamental theorem of calculus in both variables.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

/-- The point of the circle of radius `R` round `c` in direction `e α`. -/
noncomputable def circ (c : Pl) (R α : ℝ) : Pl := c + R • e α

/-- Arc length on the circle of radius `R` round `c`, inside `G'`. -/
noncomputable def arcMeasure (c : Pl) (R : ℝ) (G' : Set Pl) : Measure Pl :=
  (Measure.map (circ c R) (ENNReal.ofReal R • volume.restrict (Ioc (-Real.pi) Real.pi))).restrict G'

lemma e_eq (α : ℝ) : e α = Real.cos α • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + Real.sin α • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [e]

lemma J_e_eq (α : ℝ) : J (e α) = (-Real.sin α) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + Real.cos α • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [e, J]

lemma hasDerivAt_e (α : ℝ) : HasDerivAt e (J (e α)) α := by
  have h1 : e = fun α => Real.cos α • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + Real.sin α • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext e_eq
  rw [J_e_eq, h1]
  exact ((Real.hasDerivAt_cos α).smul_const _).add ((Real.hasDerivAt_sin α).smul_const _)

lemma hasDerivAt_J_e (α : ℝ) : HasDerivAt (fun α => J (e α)) (-e α) α := by
  have h1 : (fun α => J (e α)) = fun α => (-Real.sin α) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.cos α • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext J_e_eq
  have h2 : -e α = (-Real.cos α) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + (-Real.sin α) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [e_eq, neg_add, neg_smul, neg_smul]
  rw [h1, h2]
  exact ((Real.hasDerivAt_sin α).neg.smul_const _).add ((Real.hasDerivAt_cos α).smul_const _)

lemma continuous_e : Continuous e := continuous_iff_continuousAt.2 fun α => (hasDerivAt_e α).continuousAt

lemma continuous_J_e : Continuous fun α => J (e α) := continuous_iff_continuousAt.2 fun α => (hasDerivAt_J_e α).continuousAt

lemma continuous_circ (c : Pl) (R : ℝ) : Continuous (circ c R) := continuous_const.add (continuous_e.const_smul R)

lemma expand_e (α : ℝ) (v : Pl) : v = inner ℝ v (e α) • e α + inner ℝ v (J (e α)) • J (e α) := by
  have h := Real.sin_sq_add_cos_sq α
  ext k
  fin_cases k
  · simp [E99Hoop.inner_eq]
    linear_combination (-v 0) * h
  · simp [E99Hoop.inner_eq]
    linear_combination (-v 1) * h

/-- Integration in polar coordinates round `c`. -/
lemma integral_polar (c : Pl) (f : Pl → ℝ) :
    ∫ z, f z = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f (circ c p.1 p.2) := by
  let T : ℝ × ℝ → Pl := fun p => WithLp.toLp 2 ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p)
  have hT : MeasurePreserving T volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hTe : MeasurableEmbedding T :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.comp (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
  have h1 : ∫ z, f z = ∫ z, f (c + z) := (integral_add_left_eq_self f c).symm
  rw [h1, ← hT.integral_comp hTe, ← integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ => ?_
  simp only [smul_eq_mul]
  congr 2
  rw [circ]
  congr 1
  ext k
  fin_cases k <;> simp [T, e, MeasurableEquiv.finTwoArrow]

/-- **The Gauss–Green formula for the disk.** -/
theorem green_disk (c : Pl) {R : ℝ} (hR : 0 < R) {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (v : Pl) :
    ∫ z in ball c R, fderiv ℝ φ z v = R * ∫ α in (-Real.pi)..Real.pi, φ (circ c R α) * inner ℝ v (e α) := by
  have hpi := Real.pi_pos
  -- the two derivatives
  let A : ℝ → ℝ → ℝ := fun ρ α => φ (circ c ρ α) * inner ℝ v (e α) + ρ * (fderiv ℝ φ (circ c ρ α) (e α) * inner ℝ v (e α))
  let B : ℝ → ℝ → ℝ := fun ρ α => ρ * fderiv ℝ φ (circ c ρ α) (J (e α)) * inner ℝ v (J (e α)) - φ (circ c ρ α) * inner ℝ v (e α)
  have hAB : ∀ ρ α, ρ * fderiv ℝ φ (circ c ρ α) v = A ρ α + B ρ α := by
    intro ρ α
    simp only [A, B]
    conv_lhs => rw [expand_e α v]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hcirc : Continuous fun p : ℝ × ℝ => circ c p.1 p.2 :=
    continuous_const.add (continuous_fst.smul (continuous_e.comp continuous_snd))
  have he2 : Continuous fun p : ℝ × ℝ => e p.2 := continuous_e.comp continuous_snd
  have hJ2 : Continuous fun p : ℝ × ℝ => J (e p.2) := continuous_J_e.comp continuous_snd
  have hφ2 : Continuous fun p : ℝ × ℝ => φ (circ c p.1 p.2) := hφ.cont.comp hcirc
  have hD2 : Continuous fun p : ℝ × ℝ => fderiv ℝ φ (circ c p.1 p.2) := hφ.cont_fderiv.comp hcirc
  have hAc : Continuous fun p : ℝ × ℝ => A p.1 p.2 :=
    (hφ2.mul (continuous_const.inner he2)).add (continuous_fst.mul ((hD2.clm_apply he2).mul (continuous_const.inner he2)))
  have hBc : Continuous fun p : ℝ × ℝ => B p.1 p.2 :=
    ((continuous_fst.mul (hD2.clm_apply hJ2)).mul (continuous_const.inner hJ2)).sub (hφ2.mul (continuous_const.inner he2))
  -- polar coordinates
  have h1 : ∫ z in ball c R, fderiv ℝ φ z v = ∫ p in Ioc 0 R ×ˢ Ioc (-Real.pi) Real.pi, (A p.1 p.2 + B p.1 p.2) := by
    rw [← integral_indicator isOpen_ball.measurableSet, integral_polar c]
    have hdist : ∀ p : ℝ × ℝ, 0 < p.1 → dist (circ c p.1 p.2) c = p.1 := fun p hp => by
      rw [dist_eq_norm, circ, add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hp.le]
    have h2 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * (ball c R).indicator (fun z => fderiv ℝ φ z v) (circ c p.1 p.2) =
        ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, (A p.1 p.2 + B p.1 p.2) := by
      rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo), ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
      · have hp1 : 0 < p.1 := hp.1
        rw [indicator_of_mem hp]
        by_cases hpR : p.1 < R
        · rw [indicator_of_mem (show p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi from ⟨⟨hp1, hpR⟩, hp.2⟩),
            indicator_of_mem (show circ c p.1 p.2 ∈ ball c R by rw [mem_ball, hdist p hp1]; exact hpR), ← hAB]
        · rw [indicator_of_notMem (fun h : p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi => hpR h.1.2),
            indicator_of_notMem (show circ c p.1 p.2 ∉ ball c R by rw [mem_ball, hdist p hp1]; exact hpR), mul_zero]
      · rw [indicator_of_notMem hp, indicator_of_notMem fun h : p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi => hp ⟨h.1.1, h.2⟩]
    rw [h2]
    refine setIntegral_congr_set ?_
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc
  have hint : ∀ {F : ℝ × ℝ → ℝ}, Continuous F → IntegrableOn F (Ioc 0 R ×ˢ Ioc (-Real.pi) Real.pi) (volume.prod volume) := fun hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hda : ∀ ρ α, HasDerivAt (fun ρ => circ c ρ α) (e α) ρ := fun ρ α => by
    have := ((hasDerivAt_id ρ).smul_const (e α)).const_add c
    rw [one_smul] at this
    exact this
  have hdb : ∀ ρ α, HasDerivAt (fun α => circ c ρ α) (ρ • J (e α)) α := fun ρ α => ((hasDerivAt_e α).const_smul ρ).const_add c
  -- the radial part
  have hA : ∫ p in Ioc 0 R ×ˢ Ioc (-Real.pi) Real.pi, A p.1 p.2 = R * ∫ α in (-Real.pi)..Real.pi, φ (circ c R α) * inner ℝ v (e α) := by
    have h0 := hint hAc
    rw [IntegrableOn, ← Measure.prod_restrict] at h0
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ h0, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith)]
    refine integral_congr_ae (ae_of_all _ fun α => ?_)
    simp only
    rw [← intervalIntegral.integral_of_le hR.le]
    have hd : ∀ ρ ∈ uIcc 0 R, HasDerivAt (fun ρ => ρ * (φ (circ c ρ α) * inner ℝ v (e α))) (A ρ α) ρ := by
      intro ρ _
      have h3 : HasDerivAt (fun ρ => φ (circ c ρ α)) (fderiv ℝ φ (circ c ρ α) (e α)) ρ :=
        HasFDerivAt.comp_hasDerivAt (f := fun ρ => circ c ρ α) ρ (hφ.diff _).hasFDerivAt (hda ρ α)
      refine ((hasDerivAt_id ρ).mul (h3.mul_const (inner ℝ v (e α)))).congr_deriv ?_
      simp only [A, id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hAc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    ring
  -- the angular part
  have hB : ∫ p in Ioc 0 R ×ˢ Ioc (-Real.pi) Real.pi, B p.1 p.2 = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (hint hBc)]
    refine (integral_congr_ae (ae_of_all _ fun ρ => ?_)).trans (integral_zero _ _)
    simp only
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ α ∈ uIcc (-Real.pi) Real.pi, HasDerivAt (fun α => φ (circ c ρ α) * inner ℝ v (J (e α))) (B ρ α) α := by
      intro α _
      have h3 : HasDerivAt (fun α => φ (circ c ρ α)) (fderiv ℝ φ (circ c ρ α) (ρ • J (e α))) α :=
        HasFDerivAt.comp_hasDerivAt (f := fun α => circ c ρ α) α (hφ.diff _).hasFDerivAt (hdb ρ α)
      have h4 : HasDerivAt (fun α => inner ℝ v (J (e α))) (inner ℝ v (-e α)) α := by
        have := (hasDerivAt_const α v).inner ℝ (hasDerivAt_J_e α)
        rw [inner_zero_left, add_zero] at this
        exact this
      refine (h3.mul h4).congr_deriv ?_
      simp only [B, map_smul, smul_eq_mul, inner_neg_right]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hBc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    have h5 : e (-Real.pi) = e Real.pi := by
      have := e_add_two_pi (-Real.pi)
      rw [← this]
      congr 1
      ring
    simp only [circ, h5, sub_self]
  rw [h1, integral_add, hA, hB, add_zero]
  · have := hint hAc
    rwa [← Measure.volume_eq_prod] at this
  · have := hint hBc
    rwa [← Measure.volume_eq_prod] at this

lemma arcMeasure_apply (c : Pl) (R : ℝ) {G' S : Set Pl} (hS : MeasurableSet S) (hG' : MeasurableSet G') :
    arcMeasure c R G' S = ENNReal.ofReal R * volume ({α : ℝ | circ c R α ∈ S ∩ G'} ∩ Ioc (-Real.pi) Real.pi) := by
  have hm : MeasurableSet {α : ℝ | circ c R α ∈ S ∩ G'} := (continuous_circ c R).measurable (hS.inter hG')
  rw [arcMeasure, Measure.restrict_apply hS, Measure.map_apply (continuous_circ c R).measurable (hS.inter hG'), Measure.smul_apply,
    smul_eq_mul]
  congr 1
  exact Measure.restrict_apply hm

instance arcMeasure_finite (c : Pl) (R : ℝ) (G' : Set Pl) : IsFiniteMeasure (arcMeasure c R G') := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal R • (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [arcMeasure]
  infer_instance

/-- Integrals against arc length. -/
lemma integral_arc (c : Pl) {R : ℝ} (hR : 0 < R) {G' : Set Pl} (hG' : IsOpen G') {f : Pl → ℝ} (hf : Continuous f)
    (h0 : ∀ z ∉ G', f z = 0) : ∫ z, f z ∂(arcMeasure c R G') = R * ∫ α in (-Real.pi)..Real.pi, f (circ c R α) := by
  have hpi := Real.pi_pos
  rw [arcMeasure, ← integral_indicator hG'.measurableSet]
  have h1 : G'.indicator f = f := by
    refine indicator_eq_self.2 fun z hz => ?_
    by_contra h
    exact hz (h0 z h)
  rw [h1, integral_map (continuous_circ c R).measurable.aemeasurable hf.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal hR.le, intervalIntegral.integral_of_le (by linarith), smul_eq_mul]

/-- **Circles and arcs.** -/
theorem isRim_disk (c : Pl) {R : ℝ} (hR : 0 < R) {G' : Set Pl} (hG' : IsOpen G') (hsub : G' ⊆ ball c (2 * R)) :
    IsRim (ball c R ∩ G') G' (arcMeasure c R G') (fun z => R⁻¹ • (z - c)) 1 := by
  have hpi := Real.pi_pos
  have hfr : G' ∩ frontier (ball c R ∩ G') = sphere c R ∩ G' := by
    rw [inter_comm, frontier_inter_open_inter hG', frontier_ball c hR.ne']
  have hsph : ∀ α, circ c R α ∈ sphere c R := fun α => by
    rw [mem_sphere, dist_eq_norm, circ, add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hR.le]
  have hconc : arcMeasure c R G' (G' ∩ frontier (ball c R ∩ G'))ᶜ = 0 := by
    rw [hfr, arcMeasure_apply c R (isClosed_sphere.measurableSet.inter hG'.measurableSet).compl hG'.measurableSet]
    have : {α : ℝ | circ c R α ∈ (sphere c R ∩ G')ᶜ ∩ G'} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun α hα => hα.1 ⟨hsph α, hα.2⟩
    rw [this, empty_inter, measure_empty, mul_zero]
  have hnc : Continuous fun z : Pl => R⁻¹ • (z - c) := (continuous_id.sub continuous_const).const_smul R⁻¹
  refine ⟨isOpen_ball.inter hG', hG', inter_subset_right, ?_, hconc, hnc.measurable, ?_, ?_, ?_⟩
  · rw [hfr]
    exact measure_mono_null inter_subset_left (Measure.addHaar_sphere _ c R)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hconc] with z hz
    rw [hfr] at hz
    have h1 := (not_not.1 hz).1
    rw [mem_sphere, dist_eq_norm] at h1
    rw [norm_smul, h1, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_cancel₀ hR.ne']
  · intro p hp ρ hρ hpρ
    rw [hfr] at hp
    have hpn : ‖p - c‖ = R := by rw [← dist_eq_norm]; exact hp.1
    -- the radius is less than `R`
    have hρR : ρ < R := by
      have h1 : p + (ρ / R) • (p - c) ∈ closedBall p ρ := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hpn, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hR.ne']
      have h2 := hsub (hpρ h1)
      rw [mem_ball, dist_eq_norm, show p + (ρ / R) • (p - c) - c = (1 + ρ / R) • (p - c) by rw [add_smul, one_smul]; abel,
        norm_smul, hpn, Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hR.ne'] at h2
      linarith
    -- the angle of `p`
    obtain ⟨β, hβ, hpβ⟩ : ∃ β ∈ Ioc (-Real.pi) Real.pi, p = circ c R β := by
      let w : ℂ := ⟨(p - c) 0, (p - c) 1⟩
      have hw : ‖w‖ = R := by
        rw [← hpn, EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
        congr 1
        simp only [w, Real.norm_eq_abs, sq_abs]
        ring
      refine ⟨Complex.arg w, Complex.arg_mem_Ioc w, ?_⟩
      have h1 := Complex.norm_mul_cos_arg w
      have h2 := Complex.norm_mul_sin_arg w
      rw [hw] at h1 h2
      have h3 : p - c = R • e (Complex.arg w) := by
        ext k
        have h4 : (p - c) 0 = R * Real.cos (Complex.arg w) := h1.symm
        have h5 : (p - c) 1 = R * Real.sin (Complex.arg w) := h2.symm
        fin_cases k
        · simpa [e] using h4
        · simpa [e] using h5
      rw [circ, ← h3]
      abel
    have hlip : ∀ α, dist (circ c R α) p ≤ R * |α - β| := by
      intro α
      have h1 : dist (e α) (e β) ≤ 1 * dist α β := by
        have h2 : LipschitzWith 1 e := by
          refine lipschitzWith_of_nnnorm_deriv_le (fun α => (hasDerivAt_e α).differentiableAt) fun α => ?_
          rw [(hasDerivAt_e α).deriv, ← NNReal.coe_le_coe, coe_nnnorm]
          have h3 : ‖J (e α)‖ ^ 2 = 1 := by
            rw [norm_sq_eq]
            simp
          have h4 := norm_nonneg (J (e α))
          have : ‖J (e α)‖ ≤ 1 := by nlinarith
          simpa using this
        exact h2.dist_le_mul α β
      rw [hpβ, dist_eq_norm, circ, circ, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, ← dist_eq_norm]
      rw [one_mul, Real.dist_eq] at h1
      exact mul_le_mul_of_nonneg_left h1 hR.le
    set k := ρ / R with hk
    have hk0 : 0 < k := by positivity
    have hk1 : k < 1 := (div_lt_one hR).2 hρR
    have hRk : R * k = ρ := by rw [hk]; field_simp
    have hpi3 := Real.two_le_pi
    have hsubset : ∀ α, |α - β| ≤ k → circ c R α ∈ closedBall p ρ ∩ G' := by
      intro α hα
      have h1 : circ c R α ∈ closedBall p ρ := by
        rw [mem_closedBall]
        exact (hlip α).trans ((mul_le_mul_of_nonneg_left hα hR.le).trans hRk.le)
      exact ⟨h1, hpρ h1⟩
    have hlen : ENNReal.ofReal k ≤ volume ({α : ℝ | circ c R α ∈ closedBall p ρ ∩ G'} ∩ Ioc (-Real.pi) Real.pi) := by
      rcases le_total β 0 with h0 | h0
      · refine le_trans (le_of_eq ?_) (measure_mono (s := Ioc β (β + k)) fun α hα => ⟨hsubset α ?_, ?_⟩)
        · rw [Real.volume_Ioc]
          congr 1
          ring
        · exact abs_le.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩
        · exact ⟨by linarith [hα.1, hβ.1], by linarith [hα.2]⟩
      · refine le_trans (le_of_eq ?_) (measure_mono (s := Ioc (β - k) β) fun α hα => ⟨hsubset α ?_, ?_⟩)
        · rw [Real.volume_Ioc]
          congr 1
          ring
        · exact abs_le.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩
        · exact ⟨by linarith [hα.1], hα.2.trans hβ.2⟩
    have h6 : ENNReal.ofReal ρ ≤ arcMeasure c R G' (closedBall p ρ) := by
      rw [arcMeasure_apply c R isClosed_closedBall.measurableSet hG'.measurableSet]
      calc ENNReal.ofReal ρ = ENNReal.ofReal R * ENNReal.ofReal k := by rw [← ENNReal.ofReal_mul hR.le, hRk]
        _ ≤ _ := by gcongr
    have h7 := ENNReal.toReal_mono (measure_ne_top _ _) h6
    rw [ENNReal.toReal_ofReal hρ.le] at h7
    rw [measureReal_def, one_mul]
    exact h7
  · intro φ v hφ
    have e1 : ∫ z in ball c R ∩ G', fderiv ℝ φ z v = ∫ z in ball c R, fderiv ℝ φ z v := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet inter_subset_left fun z hz => ?_).symm
      rw [hφ.fderiv_eq_zero fun h => hz.2 ⟨hz.1, h⟩]
      rfl
    rw [e1, green_disk c hR hφ v, integral_arc (f := fun z => φ z * inner ℝ v (R⁻¹ • (z - c))) c hR hG' (hφ.cont.mul (continuous_const.inner hnc))
      (fun z hz => by rw [hφ.eq_zero hz, zero_mul])]
    congr 1
    refine intervalIntegral.integral_congr fun α _ => ?_
    simp only [circ]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

end E99Hoop.Dens
