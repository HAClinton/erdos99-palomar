module

public import E99Hoop.Box.VertLine
public import E99Hoop.Dens.Translate
public import E99Hoop.Interfaces.WallCosts

@[expose] public section

/-!
# Vertical fluxes, 2: the levels that a class fills in part (Lean push HBOX, helper C)

`translate_pos`: the translation estimate of `Dens/Translate.lean` (push HDENS; the proof is theirs) with the positive part of `⟨v, g⟩` on the right, so that the
estimates for `v` and `-v` add up without a factor 2 (`jump_le`). `mixed_le`: if a set `A` has the flux density `g₀`, `‖g₀‖ ≤ K` on the band `W` between two levels, then the levels
of the band that `A` fills neither to 0 nor to 1 have measure at most `K m(W)`: the shift by `h` across, Fubini, Fatou, `one_le_liminf`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory Set

namespace E99Hoop.Box.Ve

noncomputable section

open Dens

variable {G : Set ℝ²} {m : Measure ℝ²}


/-- The translation estimate for one test function (after `Dens.translate_test`). -/
theorem translate_test_pos [IsFiniteMeasure m] {A W : Set ℝ²} {g : ℝ² → ℝ²} (hgi : Integrable g m) (hg : HasFlux G m A g)
    (hW : IsOpen W) (hWc : Convex ℝ W) (hWG : W ⊆ G) {v : ℝ²}
    {φ : ℝ² → ℝ} (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) (hφ : IsTest {z | z ∈ W ∧ z + v ∈ W} φ) :
    (∫ z in A, φ z) - ∫ z in A, φ (z - v) ≤ ∫ z in W, max (inner ℝ v (g z)) 0 ∂m := by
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
  let φs : ℝ² → ℝ := fun z => φ (z + -(s • v))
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
  have hle : ∫ z, φs z * inner ℝ v (g z) ∂m ≤ ∫ z in W, max (inner ℝ v (g z)) 0 ∂m := by
    rw [← integral_indicator hW.measurableSet]
    refine integral_mono ?_ ((hgi.const_inner v).pos_part.indicator hW.measurableSet) fun z => ?_
    · obtain ⟨M, hM⟩ := hφs.compact.exists_bound_of_continuous hφs.cont
      exact (hgi.const_inner v).bdd_mul hφs.cont.aestronglyMeasurable (ae_of_all _ hM)
    · by_cases hz : z ∈ W
      · simp only [indicator_of_mem hz]
        have h7 : 0 ≤ max (inner ℝ v (g z)) 0 := le_max_right _ _
        have h8 : φs z ≤ 1 := h1 _
        have h9 : 0 ≤ φs z := h0 _
        exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) h9).trans (mul_le_of_le_one_left h7 h8)
      · simp only [indicator_of_notMem hz, hφs.eq_zero hz, zero_mul, le_refl]
  have e0 : shiftInt A φ (-((0 : ℝ) • v)) = ∫ z in A, φ z := by simp [shiftInt]
  have e1 : shiftInt A φ (-((1 : ℝ) • v)) = ∫ z in A, φ (z - v) := by simp [shiftInt, sub_eq_add_neg]
  rw [map_neg, hflux, e0, e1, sub_zero, div_one] at hslope
  linarith

/-- **The translation estimate** with the positive part (after `Dens.translate_le`). -/
theorem translate_pos [IsFiniteMeasure m] {A W : Set ℝ²} (hA : MeasurableSet A) {g : ℝ² → ℝ²} (hgi : Integrable g m)
    (hg : HasFlux G m A g) (hW : IsOpen W) (hWc : Convex ℝ W) (hWb : Bornology.IsBounded W) (hWG : W ⊆ G) (v : ℝ²) :
    volume.real {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} ≤ ∫ z in W, max (inner ℝ v (g z)) 0 ∂m := by
  set U : Set ℝ² := {z | z ∈ W ∧ z + v ∈ W} with hU
  set S : Set ℝ² := {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} with hS
  have hc : Continuous fun z : ℝ² => z + v := continuous_id.add continuous_const
  have hUo : IsOpen U := hW.inter (hW.preimage hc)
  have hSm : MeasurableSet S := hUo.measurableSet.inter (hA.inter (hc.measurable hA.compl))
  have hWfin : volume W < ⊤ := hWb.measure_lt_top
  have hSfin : volume S ≠ ⊤ := ((measure_mono (show S ⊆ W from fun z hz => hz.1.1)).trans_lt hWfin).ne
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using hε
  obtain ⟨K, hKS, hK, hKv⟩ := hSm.exists_isCompact_sdiff_lt hSfin hε2
  obtain ⟨V, hKV, hVo, hVv⟩ := hK.exists_isOpen_lt_add (μ := (volume : Measure ℝ²)) hε2
  obtain ⟨φ, hφ, h0, h1, hφK⟩ := exists_test_one hK (hUo.inter hVo) (subset_inter (hKS.trans fun z hz => hz.1) hKV)
  have hφU : IsTest U φ := hφ.mono inter_subset_left
  have hmain := translate_test_pos hgi hg hW hWc hWG h0 h1 hφU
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
  have e1 : ∫ z in A, φ z = ∫ y, ind A y * φ y := by
    have := shiftInt_eq_integral_indicator hA φ 0
    simpa [shiftInt, ind] using this
  have e2 : ∫ z in A, φ (z - v) = ∫ y, ind A (y + v) * φ y := by
    have := shiftInt_eq_integral_indicator hA φ (-v)
    simpa [shiftInt, ind, sub_eq_add_neg] using this
  have hi : ∀ w : ℝ², Integrable (fun y => ind A (y + w) * φ y) := fun w =>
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
  have hv : ∀ B : Set ℝ², MeasurableSet B → ∫ y, ind B y = volume.real B := fun B hB => by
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

/-- **The jumps under a shift** by `v`, both kinds, inside `W`: their area is at most `‖v‖ K m(W)` when `‖g‖ ≤ K` on `W`. -/
theorem jump_le [IsFiniteMeasure m] {A W : Set ℝ²} (hA : MeasurableSet A) {g : ℝ² → ℝ²} (hgi : Integrable g m)
    (hg : HasFlux G m A g) (hW : IsOpen W) (hWc : Convex ℝ W) (hWb : Bornology.IsBounded W) (hWG : W ⊆ G) {K : ℝ}
    (hK : ∀ᵐ z ∂m, z ∈ W → ‖g z‖ ≤ K) (v : ℝ²) :
    volume.real {z | (z ∈ W ∧ z + v ∈ W) ∧ ¬(z ∈ A ↔ z + v ∈ A)} ≤ ‖v‖ * K * m.real W := by
  have h1 := translate_pos hA hgi hg hW hWc hWb hWG v
  have h2 := translate_pos hA hgi hg hW hWc hWb hWG (-v)
  set S₁ : Set ℝ² := {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} with hS₁
  set S₂ : Set ℝ² := {z | (z ∈ W ∧ z + -v ∈ W) ∧ z ∈ A ∧ z + -v ∉ A} with hS₂
  have hfin : ∀ S : Set ℝ², S ⊆ W → volume S ≠ ⊤ := fun S hS => ((measure_mono hS).trans_lt hWb.measure_lt_top).ne
  have h3 : volume.real ((fun z => z + v) ⁻¹' S₂) = volume.real S₂ := by
    rw [measureReal_def, measureReal_def, measure_preimage_add_right]
  have h4 : {z | (z ∈ W ∧ z + v ∈ W) ∧ ¬(z ∈ A ↔ z + v ∈ A)} ⊆ S₁ ∪ (fun z => z + v) ⁻¹' S₂ := by
    rintro z ⟨⟨a, b⟩, c⟩
    by_cases hz : z ∈ A
    · exact Or.inl ⟨⟨a, b⟩, hz, fun h => c ⟨fun _ => h, fun _ => hz⟩⟩
    · refine Or.inr ?_
      have h5 : z + v + -v = z := by abel
      refine ⟨⟨b, ?_⟩, ?_, ?_⟩
      · rw [h5]
        exact a
      · by_contra h
        exact c ⟨fun h' => absurd h' hz, fun h' => absurd h' h⟩
      · rw [h5]
        exact hz
  have h6 : volume (S₁ ∪ (fun z => z + v) ⁻¹' S₂) ≠ ⊤ := by
    refine (measure_union_lt_top (hfin S₁ fun z hz => hz.1.1).lt_top ?_).ne
    rw [measure_preimage_add_right]
    exact (hfin S₂ fun z hz => hz.1.1).lt_top
  have h7 := (measureReal_mono h4 h6).trans (measureReal_union_le _ _)
  rw [h3] at h7
  have hi1 := (hgi.const_inner v).pos_part.integrableOn (s := W)
  have hi2 := (hgi.const_inner (-v)).pos_part.integrableOn (s := W)
  have h8 : (∫ z in W, max (inner ℝ v (g z)) 0 ∂m) + ∫ z in W, max (inner ℝ (-v) (g z)) 0 ∂m ≤ ‖v‖ * K * m.real W := by
    rw [← integral_add hi1 hi2]
    have h9 : ∫ _z in W, ‖v‖ * K ∂m = ‖v‖ * K * m.real W := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h9]
    refine setIntegral_mono_on_ae (hi1.add hi2) (integrableOn_const (measure_ne_top _ _)) hW.measurableSet ?_
    filter_upwards [hK] with z hz hzW
    have h10 := (abs_real_inner_le_norm v (g z)).trans (mul_le_mul_of_nonneg_left (hz hzW) (norm_nonneg v))
    rw [abs_le] at h10
    rw [inner_neg_left]
    rcases le_total (inner ℝ v (g z)) 0 with h11 | h11
    · rw [max_eq_right h11, max_eq_left (by linarith)]
      linarith
    · rw [max_eq_left h11, max_eq_right (by linarith)]
      linarith
  linarith

/-- The point with the coordinates `x`, `y`. -/
def pt (x y : ℝ) : ℝ² := !₂[x, y]

theorem pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]

theorem pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

theorem pt_add (x y h : ℝ) : pt x y + pt h 0 = pt (x + h) y := by
  apply ext2 <;> simp [pt]

theorem norm_pt (h : ℝ) (hh : 0 ≤ h) : ‖pt h 0‖ = h := by
  have h1 := norm_sq_eq (pt h 0)
  rw [pt_zero, pt_one] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) hh).1 (by rw [h1]; ring)

theorem mp_pt : MeasurePreserving (fun p : ℝ × ℝ => pt p.1 p.2) (volume.prod volume) volume := mp_coords

theorem measurable_pt : Measurable fun p : ℝ × ℝ => pt p.1 p.2 := mp_pt.measurable

theorem measurable_pt_left (y : ℝ) : Measurable fun x : ℝ => pt x y := measurable_pt.comp (measurable_id.prodMk measurable_const)

theorem continuous_coord (k : Fin 2) : Continuous fun z : ℝ² => z k := (EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).continuous

/-- The area by horizontal slices. -/
theorem volume_eq_slices {S : Set ℝ²} (hS : MeasurableSet S) : volume S = ∫⁻ y : ℝ, volume {x : ℝ | pt x y ∈ S} := by
  rw [← mp_pt.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (measurable_pt hS)]
  rfl

theorem measurable_slice {S : Set ℝ²} (hS : MeasurableSet S) : Measurable fun y : ℝ => volume {x : ℝ | pt x y ∈ S} :=
  measurable_measure_prodMk_right (measurable_pt hS)

theorem band_eq (y₁ y₂ : ℝ) : band y₁ y₂ = (fun z : ℝ² => z 0) ⁻¹' Ioo 0 1 ∩ (fun z : ℝ² => z 1) ⁻¹' Ioo y₁ y₂ := by
  ext z
  simp only [band, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo]
  tauto

theorem rect_eq (Hb : ℝ) : rect Hb = band 0 Hb := rfl

theorem isOpen_band (y₁ y₂ : ℝ) : IsOpen (band y₁ y₂) := by
  rw [band_eq]
  exact (isOpen_Ioo.preimage (continuous_coord 0)).inter (isOpen_Ioo.preimage (continuous_coord 1))

theorem convex_band (y₁ y₂ : ℝ) : Convex ℝ (band y₁ y₂) := by
  rw [band_eq]
  exact ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).toLinearMap).inter
    ((convex_Ioo y₁ y₂).linear_preimage (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).toLinearMap)

theorem isBounded_band (y₁ y₂ : ℝ) : Bornology.IsBounded (band y₁ y₂) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := 1 + |y₁| + |y₂|)).subset fun z hz => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have h5 := norm_sq_eq z
  have h6 : |z 1| ≤ |y₁| + |y₂| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le y₁, le_abs_self y₂, abs_nonneg y₁, abs_nonneg y₂]
  have h7 : z 1 ^ 2 ≤ (|y₁| + |y₂|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h6 2
  have h8 : 0 ≤ |y₁| + |y₂| := by positivity
  refine le_of_not_gt fun h9 => ?_
  nlinarith [norm_nonneg z]

theorem band_mono {y₁ y₂ y₃ y₄ : ℝ} (h : y₃ ≤ y₁) (h' : y₂ ≤ y₄) : band y₁ y₂ ⊆ band y₃ y₄ :=
  fun _ hz => ⟨hz.1, hz.2.1, h.trans_lt hz.2.2.1, hz.2.2.2.trans_le h'⟩

/-- The slice of `A` at the level `y`. -/
def slice (A : Set ℝ²) (y : ℝ) : Set ℝ := {x | pt x y ∈ A}

theorem measurableSet_slice {A : Set ℝ²} (hA : MeasurableSet A) (y : ℝ) : MeasurableSet (slice A y) := measurable_pt_left y hA

/-- **The levels that `A` fills in part** have measure at most `K m(W)`, `W` the band. -/
theorem mixed_le [IsFiniteMeasure m] {A : Set ℝ²} (hA : MeasurableSet A) (hAs : ∀ y, slice A y ⊆ Ioo 0 1) {g : ℝ² → ℝ²} (hgi : Integrable g m)
    (hg : HasFlux G m A g) {y₁ y₂ : ℝ} (hWG : band y₁ y₂ ⊆ G) {K : ℝ} (hK : ∀ᵐ z ∂m, z ∈ band y₁ y₂ → ‖g z‖ ≤ K) :
    volume {y | y ∈ Ioo y₁ y₂ ∧ volume (slice A y) ≠ 0 ∧ volume (Ioo (0 : ℝ) 1 \ slice A y) ≠ 0} ≤ ENNReal.ofReal (K * m.real (band y₁ y₂)) := by
  let S : ℕ → Set ℝ² := fun n => {z | (z ∈ band y₁ y₂ ∧ z + pt (1 / ((n : ℝ) + 1)) 0 ∈ band y₁ y₂) ∧ ¬(z ∈ A ↔ z + pt (1 / ((n : ℝ) + 1)) 0 ∈ A)}
  let F : ℕ → ℝ → ENNReal := fun n y => ENNReal.ofReal ((n : ℝ) + 1) * volume {x : ℝ | pt x y ∈ S n}
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    have ha : Measurable fun z : ℝ² => z + pt (1 / ((n : ℝ) + 1)) 0 := measurable_id.add_const _
    exact ((isOpen_band _ _).measurableSet.inter (ha (isOpen_band _ _).measurableSet)).inter (MeasurableSet.iff hA (ha hA)).compl
  have hFm : ∀ n, Measurable (F n) := fun n => (measurable_slice (hSm n)).const_mul _
  have hFi : ∀ n, ∫⁻ y, F n y ≤ ENNReal.ofReal (K * m.real (band y₁ y₂)) := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := jump_le hA hgi hg (isOpen_band y₁ y₂) (convex_band y₁ y₂) (isBounded_band y₁ y₂) hWG hK (pt (1 / ((n : ℝ) + 1)) 0)
    rw [norm_pt _ (by positivity)] at h1
    have h2 : volume (S n) ≠ ⊤ := ((measure_mono (show S n ⊆ band y₁ y₂ from fun z hz => hz.1.1)).trans_lt (isBounded_band y₁ y₂).measure_lt_top).ne
    simp only [F]
    rw [lintegral_const_mul _ (measurable_slice (hSm n)), ← volume_eq_slices (hSm n), ← ENNReal.ofReal_toReal h2, ← ENNReal.ofReal_mul hn.le]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h1 hn.le).trans (le_of_eq ?_))
    field_simp
  have hle : ∫⁻ y, liminf (fun n => F n y) atTop ≤ ENNReal.ofReal (K * m.real (band y₁ y₂)) :=
    (lintegral_liminf_le hFm).trans ((liminf_le_liminf (Eventually.of_forall hFi)).trans (liminf_const _).le)
  have hlm : Measurable fun y => liminf (fun n => F n y) atTop := Measurable.liminf hFm
  have hmk := mul_meas_ge_le_lintegral (μ := (volume : Measure ℝ)) hlm 1
  rw [one_mul] at hmk
  refine ((measure_mono ?_).trans hmk).trans hle
  rintro y ⟨hy, h0, h1⟩
  refine (one_le_liminf (measurableSet_slice hA y) (hAs y) h0 h1).trans (le_of_eq ?_)
  refine congrArg (fun f : ℕ → ENNReal => liminf f atTop) (funext fun n => ?_)
  simp only [F]
  congr 2
  ext x
  simp only [jump, S, slice, band, mem_ofPred_eq, mem_Ioo, pt_add, pt_zero, pt_one]
  have := hy.1
  have := hy.2
  tauto

end

end E99Hoop.Box.Ve
