module

public import E99Hoop.Exchange.Tile
public import E99Hoop.Wall.Ramp

@[expose] public section

/-!
# The tiles over a ramp (Lean push HEXCH, helper A)

* `cellAt P x`: the tile `P` moved to the site `x`; its area, and that different sites have tiles with a common part of area 0.
* `Tile.mean_affine`, `Tile.mean_any`: the mean of the ramp over a tile is its value at the site where the ramp is affine, and at least that value less `1/K` always.
* `lattice_side`: the area of the tiles of the sites of depth ≤ `T`, and `√3/2` times the ramp over the deeper sites, are together at most the area `N(T + K/2)` under the
  ramp, up to `15N/K + 6K + 20`.

From push HWALL: `card_rect_le`, `volume_rect`, `integral_stretch` (`Wall/LatSum.lean`), `ramp_affine`, `abs_ramp_sub_le`, `integral_ramp` (`Wall/Ramp.lean`).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

/-- The tile `P` moved to `x`. -/
def cellAt (P : Set ℝ²) (x : ℝ²) : Set ℝ² := {z | z - x ∈ P}

namespace Tile

variable {θ : ℝ} {P : Set ℝ²}

theorem measurableSet_cellAt (h : Tile θ P) (x : ℝ²) : MeasurableSet (cellAt P x) := by
  have c : Measurable fun z : ℝ² => z - x := by fun_prop
  exact c h.meas

theorem volume_cellAt (h : Tile θ P) (x : ℝ²) : volume (cellAt P x) = ENNReal.ofReal (√3 / 2) := by
  rw [← h.vol]
  exact (measurePreserving_sub_right volume x).measure_preimage h.meas.nullMeasurableSet

/-- The tiles of two different sites have a common part of area 0. -/
theorem cellAt_null (h : Tile θ P) {o x y : ℝ²} (hx : x ∈ unitLattice θ o) (hy : y ∈ unitLattice θ o) (hne : x ≠ y) :
    volume (cellAt P x ∩ cellAt P y) = 0 := by
  have h1 : cellAt P x ∩ cellAt P y = (fun z => z - x) ⁻¹' (P ∩ {z | z - (y - x) ∈ P}) := by
    ext z
    simp only [cellAt, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, sub_sub_sub_cancel_right]
  have c : Measurable fun z : ℝ² => z - (y - x) := by fun_prop
  have m : MeasurableSet (P ∩ {z | z - (y - x) ∈ P}) := h.meas.inter (c h.meas)
  rw [h1, (measurePreserving_sub_right volume x).measure_preimage m.nullMeasurableSet]
  exact h.null _ (sub_mem_latVec hy hx) (sub_ne_zero.2 hne.symm)

theorem coord_le (h : Tile θ P) {x z : ℝ²} (hz : z ∈ cellAt P x) : |z 0 - x 0| ≤ 1 ∧ |z 1 - x 1| ≤ 1 := by
  obtain ⟨h1, h2⟩ := LatK.abs_coord_le (z - x)
  rw [PiLp.sub_apply] at h1 h2
  exact ⟨h1.trans (h.small _ hz), h2.trans (h.small _ hz)⟩

/-- A tile has no first moment. -/
theorem integral_height (h : Tile θ P) (a : ℝ) : ∫ w in P, a * w 1 = 0 := by
  rw [← integral_indicator h.meas]
  have h1 := integral_neg_eq_self (P.indicator fun w : ℝ² => a * w 1) volume
  have h2 : (fun w : ℝ² => P.indicator (fun w : ℝ² => a * w 1) (-w)) = fun w => -(P.indicator (fun w : ℝ² => a * w 1) w) := by
    funext w
    by_cases hw : w ∈ P
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (h.symm w hw), PiLp.neg_apply]
      ring
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem fun hw2 => hw (by simpa using h.symm _ hw2), neg_zero]
  rw [h2, integral_neg] at h1
  linarith

theorem integral_cellAt (x : ℝ²) (φ : ℝ → ℝ) : ∫ z in cellAt P x, φ (z 1) = ∫ w in P, φ (x 1 + w 1) := by
  have h1 := (measurePreserving_sub_right volume x).setIntegral_preimage_emb (Homeomorph.subRight x).measurableEmbedding (fun w : ℝ² => φ (x 1 + w 1)) P
  rw [← h1]
  change _ = ∫ z in cellAt P x, φ (x 1 + (z - x) 1)
  congr 1
  funext z
  rw [PiLp.sub_apply, add_sub_cancel]

theorem integrableOn_const' (h : Tile θ P) (c : ℝ) : IntegrableOn (fun _ : ℝ² => c) P := integrableOn_const h.volume_ne_top

theorem integrableOn_height (h : Tile θ P) (a : ℝ) : IntegrableOn (fun w : ℝ² => a * w 1) P := by
  have c1 : Continuous fun w : ℝ² => a * w 1 := by fun_prop
  refine Measure.integrableOn_of_bounded (M := |a|) h.volume_ne_top c1.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem h.meas] with w hw
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((LatK.abs_coord_le w).2.trans (h.small w hw))

theorem integrableOn_ramp (h : Tile θ P) (T K y : ℝ) : IntegrableOn (fun w : ℝ² => ramp T K (-(y + w 1))) P := by
  have c1 : Continuous fun w : ℝ² => ramp T K (-(y + w 1)) := (continuous_ramp T K).comp (by fun_prop)
  refine Measure.integrableOn_of_bounded (M := 1) h.volume_ne_top c1.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
  exact ramp_le_one _ _ _

/-- The mean over a tile where the ramp is affine. -/
theorem mean_affine (h : Tile θ P) {T K : ℝ} (hK : 0 < K) {x : ℝ²} (h1 : 2 < |-x 1 - T|) (h2 : 2 < |-x 1 - (T + K)|) :
    √3 / 2 * ramp T K (-x 1) = ∫ z in cellAt P x, ramp T K (-z 1) := by
  obtain ⟨a, b, hab⟩ := ramp_affine hK h1 h2
  rw [integral_cellAt x fun y => ramp T K (-y)]
  have h3 : ∫ w in P, ramp T K (-(x 1 + w 1)) = ∫ w in P, (ramp T K (-x 1) + -a * w 1) := by
    refine setIntegral_congr_fun h.meas fun w hw => ?_
    have hw1 := (LatK.abs_coord_le w).2.trans (h.small w hw)
    change ramp T K (-(x 1 + w 1)) = ramp T K (-x 1) + -a * w 1
    rw [hab (-(x 1 + w 1)) (by
      rw [show -(x 1 + w 1) - -x 1 = -(w 1) by ring, abs_neg]
      linarith), hab (-x 1) (by simp)]
    ring
  rw [h3, integral_add (h.integrableOn_const' _) (h.integrableOn_height _), h.integral_height, setIntegral_const, h.real, smul_eq_mul, add_zero]

/-- The mean over any tile. -/
theorem mean_any (h : Tile θ P) {T K : ℝ} (hK : 0 < K) (x : ℝ²) :
    √3 / 2 * ramp T K (-x 1) ≤ (∫ z in cellAt P x, ramp T K (-z 1)) + √3 / 2 * (1 / K) := by
  rw [integral_cellAt x fun y => ramp T K (-y)]
  have h1 : ∫ _w in P, (ramp T K (-x 1) - 1 / K) ≤ ∫ w in P, ramp T K (-(x 1 + w 1)) := by
    refine setIntegral_mono_on (h.integrableOn_const' _) (h.integrableOn_ramp T K _) h.meas fun w hw => ?_
    have hw1 := (LatK.abs_coord_le w).2.trans (h.small w hw)
    have h2 := abs_ramp_sub_le (T := T) hK (-x 1) (-(x 1 + w 1))
    rw [show -x 1 - -(x 1 + w 1) = w 1 by ring] at h2
    have h3 : 1 / K * |w 1| ≤ 1 / K := mul_le_of_le_one_right (by positivity) hw1
    linarith [(abs_le.1 (h2.trans h3)).2]
  rw [setIntegral_const, h.real, smul_eq_mul] at h1
  linarith

end Tile

theorem half_sqrt3_le : √3 / 2 ≤ 1 := by
  have : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

/-- The area under the ramp over a stretch, as an integral over the plane. -/
theorem integral_under_ramp {T K D : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (hD : T + K ≤ D) (s : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∫ z : ℝ², (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-D) 0).indicator (fun y => ramp T K (-y)) (z 1) = N * (T + K / 2) := by
  have c : Continuous fun y => ramp T K (-y) := (continuous_ramp T K).comp continuous_neg
  rw [integral_stretch _ (c.measurable.indicator measurableSet_Icc) s hN, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_neg (fun d => ramp T K d), neg_neg, neg_zero, integral_ramp hT hK hD]

theorem integrable_rect (x₀ x₁ y₀ y₁ : ℝ) : Integrable ((rect x₀ x₁ y₀ y₁).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff (measurableSet_rect _ _ _ _)).2 (integrableOn_const (by
    rw [volume_rect]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

theorem integral_rect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    ∫ z, (rect x₀ x₁ y₀ y₁).indicator (fun _ => (1 : ℝ)) z = (x₁ - x₀) * (y₁ - y₀) := by
  rw [integral_indicator (measurableSet_rect _ _ _ _), setIntegral_const, measureReal_def, volume_rect, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]

open Classical in
/-- **The tiles over a ramp.** The area over `[s, s + N]` in the tiles of the sites of depth ≤ `T`, and `√3/2` times the ramp over deeper sites, are at most the area
under the ramp, up to `15N/K + 6K + 20`. -/
theorem lattice_side {τ : ℝ} {o : ℝ²} {P : Set ℝ²} (hP : Tile τ P) {T K : ℝ} (hT : 2 ≤ T) (hK : 1 ≤ K) (s : ℝ) {N : ℝ} (hN : 0 ≤ N) (A : Finset ℝ²)
    (hA : ∀ x ∈ A, x ∈ unitLattice τ o ∧ (s ≤ x 0 ∧ x 0 ≤ s + N) ∧ -(T + K) ≤ x 1 ∧ x 1 < -T) :
    volume.real (tileArea τ o P s N T) + √3 / 2 * ∑ x ∈ A, ramp T K (-x 1) ≤ N * (T + K / 2) + 15 * (N / K) + 6 * K + 20 := by
  have k0 : 0 < K := by linarith
  have h30 : 0 ≤ √3 / 2 := by positivity
  have h31 := half_sqrt3_le
  have hsep := sep_unitLattice τ o
  -- the sites near the surface
  have hEfin := rect_finite hsep (s - 1) (s + N + 1) (-T) 1
  set E := hEfin.toFinset with hE
  have mE : ∀ x, x ∈ E ↔ x ∈ unitLattice τ o ∧ (s - 1 ≤ x 0 ∧ x 0 ≤ s + N + 1) ∧ -T ≤ x 1 ∧ x 1 ≤ 1 := fun x => by
    rw [hE, Set.Finite.mem_toFinset]
    rfl
  -- the deeper sites with the whole tile over the stretch
  set A' := A.filter fun x => s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1 with hA'
  set D := T + K + 2 with hD
  set U : Set ℝ² := rect s (s + N) (-D) 0 ∩ ⋃ x ∈ E, cellAt P x with hU
  have hUm : MeasurableSet U := (measurableSet_rect _ _ _ _).inter (Finset.measurableSet_biUnion E fun x _ => hP.measurableSet_cellAt x)
  have hUfin : volume U ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
    rw [volume_rect]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hsub : tileArea τ o P s N T ⊆ U := by
    rintro z ⟨h1, h2, h3, x, hx, hzx, hx1⟩
    obtain ⟨d0, d1⟩ := hP.coord_le (x := x) (z := z) hzx
    rw [abs_le] at d0 d1
    exact ⟨⟨⟨h1, h2⟩, by linarith, h3⟩, Set.mem_iUnion₂.2 ⟨x, (mE x).2 ⟨hx, ⟨by linarith, by linarith⟩, hx1, by linarith⟩, hzx⟩⟩
  have hV : volume.real (tileArea τ o P s N T) ≤ volume.real U := measureReal_mono hsub hUfin
  -- the integrals
  set G : ℝ² → ℝ := fun z => ramp T K (-z 1) with hG
  have hGc : Continuous G := (continuous_ramp T K).comp (by fun_prop)
  have hG0 : ∀ z, 0 ≤ G z := fun z => ramp_nonneg _ _ _
  set R := rect s (s + N) (-(T + 1)) (-T) with hR
  set H : ℝ² → ℝ := fun z => (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-D) 0).indicator (fun y => ramp T K (-y)) (z 1) with hH
  have hcell : ∀ x, IntegrableOn G (cellAt P x) := fun x => by
    refine Measure.integrableOn_of_bounded (M := 1) (by rw [hP.volume_cellAt]; exact ENNReal.ofReal_ne_top) hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
    exact ramp_le_one _ _ _
  have hUi : Integrable (U.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hUm).2 (integrableOn_const hUfin)
  have hCi : ∀ x, Integrable ((cellAt P x).indicator G) := fun x => (integrable_indicator_iff (hP.measurableSet_cellAt x)).2 (hcell x)
  have hHm : Measurable H := by
    have c0 : Measurable fun z : ℝ² => z 0 := by fun_prop
    have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
    have c : Continuous fun y => ramp T K (-y) := (continuous_ramp T K).comp continuous_neg
    exact ((measurable_const.indicator measurableSet_Ico).comp c0).mul ((c.measurable.indicator measurableSet_Icc).comp c1)
  have hHi : Integrable H := by
    refine (integrable_rect s (s + N) (-D) 0).mono' hHm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    by_cases h0 : z 0 ∈ Set.Ico s (s + N)
    · by_cases h1 : z 1 ∈ Set.Icc (-D) 0
      · rw [Set.indicator_of_mem (show z ∈ rect s (s + N) (-D) 0 from ⟨⟨h0.1, h0.2.le⟩, h1⟩)]
        simp only [hH, Set.indicator_of_mem h0, Set.indicator_of_mem h1, one_mul]
        rw [abs_of_nonneg (ramp_nonneg _ _ _)]
        exact ramp_le_one _ _ _
      · simp only [hH, Set.indicator_of_notMem h1, mul_zero, abs_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · simp only [hH, Set.indicator_of_notMem h0, zero_mul, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  -- almost every point lies in one tile only
  have hB : ∀ x ∈ E ∪ A', x ∈ unitLattice τ o := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact ((mE x).1 hx).1
    · exact (hA x (Finset.mem_filter.1 hx).1).1
  have hone : ∀ᵐ z : ℝ², ∀ x ∈ E ∪ A', ∀ y ∈ E ∪ A', x ≠ y → ¬(z ∈ cellAt P x ∧ z ∈ cellAt P y) := by
    refine (Filter.eventually_all_finset _).2 fun x hx => (Filter.eventually_all_finset _).2 fun y hy => ?_
    by_cases hne : x = y
    · exact Filter.Eventually.of_forall fun z h => absurd hne h
    · have h1 := hP.cellAt_null (hB x hx) (hB y hy) hne
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with z hz _ hz2
      exact hz hz2
  have hline : ∀ᵐ z : ℝ², z ∉ rect (s + N) (s + N) (-D) 0 := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [volume_rect, sub_self, ENNReal.ofReal_zero, zero_mul]
  have key : ∀ᵐ z : ℝ², U.indicator (fun _ => (1 : ℝ)) z + ∑ x ∈ A', (cellAt P x).indicator G z ≤ H z + 1 / K * R.indicator (fun _ => (1 : ℝ)) z := by
    filter_upwards [hone, hline] with z h1 h2
    have r0 : 0 ≤ 1 / K * R.indicator (fun _ => (1 : ℝ)) z := mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hval : z ∈ rect s (s + N) (-D) 0 → H z = G z := fun hz => by
      have h3 : z 0 ≠ s + N := fun h3 => h2 ⟨⟨h3.ge, h3.le⟩, hz.2⟩
      simp only [hH]
      rw [Set.indicator_of_mem (show z 0 ∈ Set.Ico s (s + N) from ⟨hz.1.1, lt_of_le_of_ne hz.1.2 h3⟩), Set.indicator_of_mem (show z 1 ∈ Set.Icc (-D) 0 from hz.2), one_mul]
    have inR : ∀ x ∈ A', z ∈ cellAt P x → z ∈ rect s (s + N) (-D) 0 := fun x hx hz => by
      obtain ⟨hx, h3, h4⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, -, h5, h6⟩ := hA x hx
      obtain ⟨d0, d1⟩ := hP.coord_le hz
      rw [abs_le] at d0 d1
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hH0 : 0 ≤ H z := mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => ramp_nonneg _ _ _) _)
    by_cases hzU : z ∈ U
    · obtain ⟨hzr, hz⟩ := hzU
      obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 hz
      have hz0 : ∑ x ∈ A', (cellAt P x).indicator G z = 0 := by
        refine Finset.sum_eq_zero fun x hx => Set.indicator_of_notMem (fun hzx => ?_) _
        have hne : x ≠ y := fun h => by
          have h3 := (hA x (Finset.mem_filter.1 hx).1).2.2.2
          have h4 := ((mE y).1 hy).2.2.1
          rw [h] at h3
          linarith
        exact h1 x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy) hne ⟨hzx, hzy⟩
      rw [hz0, add_zero, Set.indicator_of_mem (show z ∈ U from ⟨hzr, hz⟩), hval hzr]
      have h4 := ((mE y).1 hy).2.2.1
      have d1 := abs_le.1 (hP.coord_le hzy).2
      rcases le_or_gt (-z 1) T with h5 | h5
      · have h6 : G z = 1 := ramp_eq_one k0 h5
        linarith
      · rw [Set.indicator_of_mem (show z ∈ R from ⟨hzr.1, by linarith, by linarith⟩), mul_one]
        have h6 := (abs_le.1 (abs_ramp_sub_le (T := T) k0 T (-z 1))).2
        rw [ramp_eq_one k0 le_rfl, abs_of_nonpos (by linarith)] at h6
        have h7 : 1 / K * -(T - -z 1) ≤ 1 / K := mul_le_of_le_one_right (by positivity) (by linarith)
        change 1 ≤ ramp T K (-z 1) + 1 / K
        linarith
    · rw [Set.indicator_of_notMem hzU, zero_add]
      by_cases hex : ∃ x ∈ A', z ∈ cellAt P x
      · obtain ⟨x, hx, hzx⟩ := hex
        rw [Finset.sum_eq_single_of_mem x hx fun y hy hne => Set.indicator_of_notMem (fun hzy =>
          h1 y (Finset.mem_union_right _ hy) x (Finset.mem_union_right _ hx) hne ⟨hzy, hzx⟩) _, Set.indicator_of_mem hzx, hval (inR x hx hzx)]
        linarith
      · push Not at hex
        rw [Finset.sum_eq_zero fun x hx => Set.indicator_of_notMem (hex x hx) _]
        linarith
  have hint := integral_mono_ae (hUi.add (integrable_finsetSum A' fun x _ => hCi x)) (hHi.add ((integrable_rect s (s + N) (-(T + 1)) (-T)).const_mul (1 / K))) key
  have e1 : ∫ z, (U.indicator (fun _ => (1 : ℝ)) + fun z => ∑ x ∈ A', (cellAt P x).indicator G z) z = volume.real U + ∑ x ∈ A', ∫ z in cellAt P x, G z := by
    refine (integral_add hUi (integrable_finsetSum A' fun x _ => hCi x)).trans ?_
    rw [integral_finsetSum _ fun x _ => hCi x, integral_indicator hUm, setIntegral_const, smul_eq_mul, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun x _ => integral_indicator (hP.measurableSet_cellAt x)
  have e2 : ∫ z, (H + fun z => 1 / K * (rect s (s + N) (-(T + 1)) (-T)).indicator (fun _ => (1 : ℝ)) z) z = N * (T + K / 2) + N / K := by
    refine (integral_add hHi ((integrable_rect s (s + N) (-(T + 1)) (-T)).const_mul (1 / K))).trans ?_
    rw [integral_const_mul, integral_rect (by linarith) (by linarith), integral_under_ramp (by linarith) k0 (by linarith) s hN]
    ring
  have main : volume.real U + ∑ x ∈ A', ∫ z in cellAt P x, G z ≤ N * (T + K / 2) + N / K := by
    rw [← e1, ← e2]
    exact hint
  -- the sites near a kink
  have near : ∀ k : ℝ, ((A'.filter fun x => |-x 1 - k| ≤ 2).card : ℝ) ≤ 4 / 3 * ((N + 1) * (4 + 1)) := fun k => by
    refine card_rect_le (x₀ := s) (y₀ := -k - 2) (hsep.mono fun x hx => ?_) hN (by norm_num) fun x hx => ?_
    · exact (hA x (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1).1
    · obtain ⟨hx, hk⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, h1, -⟩ := hA x (Finset.mem_filter.1 hx).1
      rw [abs_le] at hk
      exact ⟨h1, by linarith [hk.2], by linarith [hk.1]⟩
  set j : ℝ → ℝ² → ℝ := fun k x => if |-x 1 - k| ≤ 2 then 1 else 0 with hj
  have hjs : ∀ k, ∑ x ∈ A', j k x ≤ 4 / 3 * ((N + 1) * (4 + 1)) := fun k => by
    refine le_trans (le_of_eq ?_) (near k)
    rw [hj, Finset.sum_boole]
  have term : ∀ x ∈ A', √3 / 2 * ramp T K (-x 1) ≤ (∫ z in cellAt P x, G z) + (j T x + j (T + K) x) * (1 / K) := by
    intro x _
    have p0 : 0 ≤ 1 / K := by positivity
    have any := hP.mean_any (T := T) k0 x
    have any' : √3 / 2 * ramp T K (-x 1) ≤ (∫ z in cellAt P x, G z) + 1 / K := by
      have := mul_le_of_le_one_left p0 h31
      linarith
    by_cases c1 : |-x 1 - T| ≤ 2
    · have c2 : 0 ≤ j (T + K) x := by
        simp only [hj]
        split_ifs <;> norm_num
      have c3 : j T x = 1 := if_pos c1
      rw [c3]
      nlinarith
    · by_cases c2 : |-x 1 - (T + K)| ≤ 2
      · have c3 : j T x = 0 := if_neg c1
        have c4 : j (T + K) x = 1 := if_pos c2
        rw [c3, c4]
        linarith
      · have c3 : j T x = 0 := if_neg c1
        have c4 : j (T + K) x = 0 := if_neg c2
        rw [c3, c4, hP.mean_affine k0 (not_le.1 c1) (not_le.1 c2)]
        linarith
  have hsum : √3 / 2 * ∑ x ∈ A', ramp T K (-x 1) ≤ ∑ x ∈ A', (∫ z in cellAt P x, G z) + 14 * (N / K) + 14 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum term).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
    have h1 := hjs T
    have h2 := hjs (T + K)
    have h3 : (∑ x ∈ A', j T x + ∑ x ∈ A', j (T + K) x) * (1 / K) ≤ (14 * N + 14) * (1 / K) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : (14 * N + 14) * (1 / K) = 14 * (N / K) + 14 * (1 / K) := by ring
    have h5 : 1 / K ≤ 1 := (div_le_one k0).2 hK
    linarith
  -- the sites near the ends
  have ends : ∀ (x₀ : ℝ) (B : Finset ℝ²), B ⊆ A → (∀ x ∈ B, x₀ ≤ x 0 ∧ x 0 ≤ x₀ + 1) → (B.card : ℝ) ≤ 4 / 3 * ((1 + 1) * (K + 1)) := fun x₀ B hB h => by
    refine card_rect_le (x₀ := x₀) (y₀ := -(T + K)) (hsep.mono fun x hx => (hA x (hB hx)).1) (by norm_num) k0.le fun x hx => ?_
    obtain ⟨-, -, h1, h2⟩ := hA x (hB hx)
    exact ⟨h x hx, h1, by linarith⟩
  have hrest : ∑ x ∈ A.filter (fun x => ¬(s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1)), ramp T K (-x 1) ≤ 16 / 3 * (K + 1) := by
    set B₁ := A.filter fun x => x 0 < s + 1 with hB₁
    set B₂ := A.filter fun x => s + N - 1 < x 0 with hB₂
    have h1 := ends s B₁ (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨(hA x hx).2.1.1, h2.le⟩
    have h2 := ends (s + N - 1) B₂ (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨h2.le, by linarith [(hA x hx).2.1.2]⟩
    have h3 : A.filter (fun x => ¬(s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1)) ⊆ B₁ ∪ B₂ := by
      intro x hx
      obtain ⟨hx, h4⟩ := Finset.mem_filter.1 hx
      by_cases h5 : x 0 < s + 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h5⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, ?_⟩)
        by_contra h6
        exact h4 ⟨not_lt.1 h5, not_lt.1 h6⟩
    have h4 : ((A.filter (fun x => ¬(s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1))).card : ℝ) ≤ B₁.card + B₂.card := by
      exact_mod_cast (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => ramp_le_one _ _ _).trans ?_
    rw [nsmul_eq_mul, mul_one]
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun x => s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1) fun x => ramp T K (-x 1)
  have hr0 : 0 ≤ ∑ x ∈ A.filter (fun x => ¬(s + 1 ≤ x 0 ∧ x 0 ≤ s + N - 1)), ramp T K (-x 1) := Finset.sum_nonneg fun _ _ => ramp_nonneg _ _ _
  have hr1 := mul_le_mul h31 hrest hr0 zero_le_one
  rw [← hsplit, mul_add]
  linarith

end

end Exchange

end E99Hoop
