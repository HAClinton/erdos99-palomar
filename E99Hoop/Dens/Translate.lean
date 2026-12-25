module

public import E99Hoop.Dens.Shift
public import E99Hoop.Dens.Flux
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! # The translation estimate and the double count

`A` a set whose flux has the density `g` with respect to `m` on `G`, `W ⊆ G` open and convex, `⟨v, c⟩ ≤ 0`. Then the area of the
`z ∈ W` with `z ∈ A`, `z + v ∈ W \ A` is at most `‖v‖ ∫_W ‖g - c‖ dm` (`translate_le`): move the test function along `v`; the derivative is
a flux. `double_count` turns such bounds into a bound for the product of two areas. Together they replace the blow-up in P3
and give the Poincaré inequality of P5.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology
open scoped Manifold ContDiff

namespace E99Hoop.Dens

variable {G : Set Pl} {m : Measure Pl}

/-- The flux of test functions through the boundary of `A` has the density `g`. -/
def HasFlux (G : Set Pl) (m : Measure Pl) (A : Set Pl) (g : Pl → Pl) : Prop :=
  ∀ φ v, IsTest G φ → ∫ z in A, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (g z) ∂m

/-- A smooth function that is 1 on a compact set and supported in an open set round it. -/
lemma exists_test_one {K U : Set Pl} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : Pl → ℝ, IsTest U φ ∧ (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ 1) ∧ ∀ z ∈ K, φ z = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (1 : ℕ∞)) 𝓘(ℝ, Pl)
    (isOpen_thickening (δ := δ) (E := K)).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 (self_subset_thickening hδ K))
  have hs : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun z hz => ?_) isClosed_cthickening
    by_contra h
    exact hz (hf0 fun h' => h (thickening_subset_cthickening _ _ h'))
  refine ⟨f, ⟨f.contMDiff.contDiff, ?_, hs.trans hδU⟩, fun z => (hf z).1, fun z => (hf z).2, fun z hz => hf1 hz⟩
  exact hK.cthickening.of_isClosed_subset (isClosed_tsupport f) hs

/-- The translation estimate for one test function. -/
lemma translate_test [IsFiniteMeasure m] {A W : Set Pl} {g : Pl → Pl} (hgi : Integrable g m) (hg : HasFlux G m A g)
    (hW : IsOpen W) (hWc : Convex ℝ W) (hWG : W ⊆ G) {v c : Pl} (hvc : inner ℝ v c ≤ 0)
    {φ : Pl → ℝ} (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) (hφ : IsTest {z | z ∈ W ∧ z + v ∈ W} φ) :
    (∫ z in A, φ z) - ∫ z in A, φ (z - v) ≤ ‖v‖ * ∫ z in W, ‖g z - c‖ ∂m := by
  have hφu : IsTest univ φ := hφ.mono (subset_univ _)
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(s • v)) (-v) s := fun s => by
    have h := ((hasDerivAt_id s).smul_const v).neg
    rw [one_smul] at h
    exact h
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => shiftInt A φ (-(s • v))) (shiftInt A (fderiv ℝ φ) (-(s • v)) (-v)) s := fun s => by
    have h2 := hasFDerivAt_shiftInt A hφu (-(s • v))
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => -(s • v)) s h2 (hl s)
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt).continuousOn (fun s _ => hd s)
  -- the moved test function
  let φs : Pl → ℝ := fun z => φ (z + -(s • v))
  have hφs : IsTest W φs := by
    have hh : IsCompact ((fun z => z + s • v) '' tsupport φ) := hφ.compact.isCompact.image (continuous_id.add continuous_const)
    have hsub : tsupport φs ⊆ (fun z => z + s • v) '' tsupport φ := by
      refine closure_minimal (fun z hz => ⟨z + -(s • v), subset_tsupport _ hz, by simp⟩) hh.isClosed
    refine ⟨hφ.smooth.comp (contDiff_id.add contDiff_const), hh.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h3 := hφ.supp hz
    have h4 : z + s • v = (1 - s) • z + s • (z + v) := by
      rw [smul_add, sub_smul, one_smul]
      abel
    change z + s • v ∈ W
    rw [h4]
    exact hWc h3.1 h3.2 (by linarith [hs.2]) hs.1.le (by ring)
  have hder : ∀ z, fderiv ℝ φs z v = fderiv ℝ φ (z + -(s • v)) v := fun z => by
    simp only [φs]
    rw [fderiv_comp_add_right]
  have hflux : shiftInt A (fderiv ℝ φ) (-(s • v)) v = ∫ z, φs z * inner ℝ v (g z) ∂m := by
    rw [shiftInt_apply A hφu, ← hg φs v (hφs.mono hWG)]
    exact integral_congr_ae (ae_of_all _ fun z => (hder z).symm)
  have hle : ∫ z, φs z * inner ℝ v (g z) ∂m ≤ ‖v‖ * ∫ z in W, ‖g z - c‖ ∂m := by
    have hgc : Integrable (fun z => ‖g z - c‖) m := (hgi.sub (integrable_const c)).norm
    rw [← integral_indicator hW.measurableSet, ← integral_const_mul]
    refine integral_mono ?_ ((hgc.indicator hW.measurableSet).const_mul _) fun z => ?_
    · obtain ⟨M, hM⟩ := hφs.compact.exists_bound_of_continuous hφs.cont
      exact (hgi.const_inner v).bdd_mul hφs.cont.aestronglyMeasurable (ae_of_all _ hM)
    · by_cases hz : z ∈ W
      · simp only [indicator_of_mem hz]
        have h5 : inner ℝ v (g z) ≤ ‖v‖ * ‖g z - c‖ := by
          have h6 := real_inner_le_norm v (g z - c)
          rw [inner_sub_right] at h6
          linarith
        have h7 : 0 ≤ ‖v‖ * ‖g z - c‖ := by positivity
        have h8 : φs z ≤ 1 := h1 _
        have h9 : 0 ≤ φs z := h0 _
        calc φs z * inner ℝ v (g z) ≤ φs z * (‖v‖ * ‖g z - c‖) := mul_le_mul_of_nonneg_left h5 h9
          _ ≤ ‖v‖ * ‖g z - c‖ := mul_le_of_le_one_left h7 h8
      · simp only [indicator_of_notMem hz, mul_zero, hφs.eq_zero hz, zero_mul, le_refl]
  have e0 : shiftInt A φ (-((0 : ℝ) • v)) = ∫ z in A, φ z := by simp [shiftInt]
  have e1 : shiftInt A φ (-((1 : ℝ) • v)) = ∫ z in A, φ (z - v) := by simp [shiftInt, sub_eq_add_neg]
  rw [map_neg, hflux, e0, e1, sub_zero, div_one] at hslope
  linarith

/-- **The translation estimate.** -/
theorem translate_le [IsFiniteMeasure m] {A W : Set Pl} (hA : MeasurableSet A) {g : Pl → Pl} (hgi : Integrable g m)
    (hg : HasFlux G m A g) (hW : IsOpen W) (hWc : Convex ℝ W) (hWb : Bornology.IsBounded W) (hWG : W ⊆ G) {v c : Pl}
    (hvc : inner ℝ v c ≤ 0) :
    volume.real {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} ≤ ‖v‖ * ∫ z in W, ‖g z - c‖ ∂m := by
  set U : Set Pl := {z | z ∈ W ∧ z + v ∈ W} with hU
  set S : Set Pl := {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} with hS
  have hc : Continuous fun z : Pl => z + v := continuous_id.add continuous_const
  have hUo : IsOpen U := hW.inter (hW.preimage hc)
  have hSm : MeasurableSet S := hUo.measurableSet.inter (hA.inter (hc.measurable hA.compl))
  have hWfin : volume W < ⊤ := hWb.measure_lt_top
  have hSfin : volume S ≠ ⊤ := ((measure_mono (show S ⊆ W from fun z hz => hz.1.1)).trans_lt hWfin).ne
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using hε
  obtain ⟨K, hKS, hK, hKv⟩ := hSm.exists_isCompact_sdiff_lt hSfin hε2
  obtain ⟨V, hKV, hVo, hVv⟩ := hK.exists_isOpen_lt_add (μ := (volume : Measure Pl)) hε2
  obtain ⟨φ, hφ, h0, h1, hφK⟩ := exists_test_one hK (hUo.inter hVo) (subset_inter (hKS.trans fun z hz => hz.1) hKV)
  have hφU : IsTest U φ := hφ.mono inter_subset_left
  have hmain := translate_test hgi hg hW hWc hWG hvc h0 h1 hφU
  have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hVfin : volume V ≠ ⊤ := (hVv.trans (ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have hVK : volume.real (V \ K) ≤ ε / 2 := by
    rw [measureReal_sdiff hKV hK.measurableSet hVfin]
    have h2 : volume.real V ≤ volume.real K + ε / 2 := by
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKfin, ENNReal.ofReal_ne_top⟩) hVv.le
      rwa [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h3
    linarith
  have hSK : volume.real S ≤ volume.real K + ε / 2 := by
    have h2 : volume.real (S \ K) ≤ ε / 2 := by
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKv.le
      rwa [ENNReal.toReal_ofReal (by linarith)] at h3
    rw [measureReal_sdiff hKS hK.measurableSet hSfin] at h2
    linarith
  -- both integrals over the plane
  have e1 : ∫ z in A, φ z = ∫ y, ind A y * φ y := by
    have := shiftInt_eq_integral_indicator hA φ 0
    simpa [shiftInt, ind] using this
  have e2 : ∫ z in A, φ (z - v) = ∫ y, ind A (y + v) * φ y := by
    have := shiftInt_eq_integral_indicator hA φ (-v)
    simpa [shiftInt, ind, sub_eq_add_neg] using this
  have hi : ∀ w : Pl, Integrable (fun y => ind A (y + w) * φ y) := fun w =>
    (hφ.integrable volume).bdd_mul (c := 1)
      ((measurable_ind hA).comp (continuous_id.add continuous_const).measurable).aestronglyMeasurable
      (ae_of_all _ fun y => by
        change ‖ind A (y + w)‖ ≤ 1
        rw [Real.norm_of_nonneg (ind_nonneg _ _)]
        exact ind_le_one _ _)
  have hi0 : Integrable (fun y => ind A y * φ y) := by simpa using hi 0
  have hVKm : MeasurableSet (V \ K) := hVo.measurableSet.diff hK.measurableSet
  have hiK : Integrable (ind K) := (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hKfin)
  have hiV : Integrable (ind (V \ K)) :=
    (integrable_indicator_iff hVKm).2 (integrableOn_const ((measure_mono sdiff_subset).trans_lt hVfin.lt_top).ne)
  have hv : ∀ B : Set Pl, MeasurableSet B → ∫ y, ind B y = volume.real B := fun B hB => by
    change ∫ y, B.indicator (fun _ => (1 : ℝ)) y = _
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hlow : volume.real K - volume.real (V \ K) ≤ (∫ z in A, φ z) - ∫ z in A, φ (z - v) := by
    rw [e1, e2, ← integral_sub hi0 (hi v), ← hv K hK.measurableSet, ← hv _ hVKm, ← integral_sub hiK hiV]
    refine integral_mono (hiK.sub hiV) (hi0.sub (hi v)) fun y => ?_
    simp only
    have a0 := ind_nonneg A y
    have a1 := ind_le_one A (y + v)
    have a2 := ind_nonneg A (y + v)
    by_cases hyK : y ∈ K
    · have hyS := hKS hyK
      rw [ind_of_mem hyK, ind_of_notMem (fun h : y ∈ V \ K => h.2 hyK), ind_of_mem hyS.2.1, ind_of_notMem hyS.2.2, hφK y hyK]
      norm_num
    · by_cases hyV : y ∈ V
      · rw [ind_of_notMem hyK, ind_of_mem (show y ∈ V \ K from ⟨hyV, hyK⟩)]
        nlinarith [h0 y, h1 y, mul_nonneg a0 (h0 y), mul_le_mul a1 (h1 y) (h0 y) zero_le_one]
      · rw [ind_of_notMem hyK, ind_of_notMem (fun h : y ∈ V \ K => hyV h.1), hφ.eq_zero fun h => hyV h.2]
        norm_num
  linarith

/-- **The double count.** If for every `v` the points of `A` that `v` moves into `F` have area at most `K`, and none is moved into `F`
by a `v` longer than `D`, then the product of the two areas is at most `K` times the area of the disk of radius `D`. -/
theorem double_count {A F : Set Pl} (hA : MeasurableSet A) (hF : MeasurableSet F) (hAfin : volume A ≠ ⊤) {K D : ℝ}
    (hD : 0 ≤ D) (h1 : ∀ v a, a ∈ A → a + v ∈ F → ‖v‖ ≤ D) (h2 : ∀ v, ‖v‖ ≤ D → volume.real {a | a ∈ A ∧ a + v ∈ F} ≤ K) :
    volume.real A * volume.real F ≤ K * (Real.pi * D ^ 2) := by
  have hK : 0 ≤ K := measureReal_nonneg.trans (h2 0 (by simpa using hD))
  have hm : Measurable fun p : Pl × Pl => p.1 + p.2 := (continuous_fst.add continuous_snd).measurable
  have hS : MeasurableSet {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} := (measurable_fst hA).inter (hm hF)
  have e1 : (volume.prod volume) {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} = volume A * volume F := by
    rw [Measure.prod_apply hS]
    have h3 : ∀ a : Pl, volume (Prod.mk a ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F}) = A.indicator (fun _ => volume F) a := by
      intro a
      by_cases ha : a ∈ A
      · rw [indicator_of_mem ha]
        have : Prod.mk a ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} = (fun v => a + v) ⁻¹' F := by
          ext v
          simp [ha]
        rw [this, measure_preimage_add]
      · rw [indicator_of_notMem ha]
        have : Prod.mk a ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} = ∅ := by
          ext v
          simp [ha]
        rw [this, measure_empty]
    simp_rw [h3]
    rw [lintegral_indicator hA, setLIntegral_const, mul_comm]
  have e2 : (volume.prod volume) {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} ≤
      ENNReal.ofReal K * volume (closedBall (0 : Pl) D) := by
    rw [Measure.prod_apply_symm hS]
    calc ∫⁻ v, volume ((fun a => (a, v)) ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F})
        ≤ ∫⁻ v, (closedBall (0 : Pl) D).indicator (fun _ => ENNReal.ofReal K) v := by
          refine lintegral_mono fun v => ?_
          by_cases hv : v ∈ closedBall (0 : Pl) D
          · rw [indicator_of_mem hv]
            have hfin : volume {a | a ∈ A ∧ a + v ∈ F} ≠ ⊤ := ((measure_mono (show {a | a ∈ A ∧ a + v ∈ F} ⊆ A from fun a ha => ha.1)).trans_lt hAfin.lt_top).ne
            change volume {a | a ∈ A ∧ a + v ∈ F} ≤ _
            rw [← ofReal_measureReal hfin]
            exact ENNReal.ofReal_le_ofReal (h2 v (by simpa using hv))
          · rw [indicator_of_notMem hv]
            have : (fun a => (a, v)) ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} = ∅ := by
              ext a
              simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
              exact fun ha haF => hv (by simpa using h1 v a ha haF)
            rw [this, measure_empty]
      _ = _ := by rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]
  rw [e1] at e2
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) e2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at h4
  have h5 := volume_real_closedBall (0 : Pl) hD
  rw [measureReal_def] at h5
  rwa [h5] at h4

end E99Hoop.Dens
