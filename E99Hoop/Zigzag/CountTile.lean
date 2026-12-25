module

public import E99Hoop.Exchange.FiniteWallLat

@[expose] public section

/-!
# The ramp over one tile, from above (Lean push HZIG, helper D)

* `tile_upper`: the integral of the ramp over the tile of a site is at most `√3/2` times the ramp at the site, plus `1/K` if the site is near a kink of the ramp.
* `tile_row`: of the tile of a site on the line `y = 0` at most half lies below the line.
* `site_le`, `sites_sum`: both together, for one site and for a finite set of sites.

`Exchange/FiniteWallLat.lean` (push HEXCH) has the opposite bound; `mean_affine`, `integral_cellAt` and the technique come from there.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

namespace Wc

open Exchange

noncomputable section

/-- The open lower half plane. -/
def low : Set ℝ² := {z | z 1 < 0}

theorem measurableSet_low : MeasurableSet low := by
  have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
  exact c1 measurableSet_Iio

/-- The ramp on the plane. -/
def rmp (T K : ℝ) (z : ℝ²) : ℝ := ramp T K (-z 1)

theorem continuous_rmp (T K : ℝ) : Continuous (rmp T K) := (continuous_ramp T K).comp (by fun_prop)

theorem rmp_nonneg (T K : ℝ) (z : ℝ²) : 0 ≤ rmp T K z := ramp_nonneg _ _ _

theorem rmp_le_one (T K : ℝ) (z : ℝ²) : rmp T K z ≤ 1 := ramp_le_one _ _ _

theorem integrableOn_rmp (T K : ℝ) {S : Set ℝ²} (hS : volume S ≠ ⊤) : IntegrableOn (rmp T K) S := by
  refine Measure.integrableOn_of_bounded (M := 1) hS (continuous_rmp T K).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rmp_nonneg T K z)]
  exact rmp_le_one T K z

/-- 1 if the site is within 2 of the depth `k`, else 0. -/
def kink (k : ℝ) (x : ℝ²) : ℝ := if |-x 1 - k| ≤ 2 then 1 else 0

theorem kink_nonneg (k : ℝ) (x : ℝ²) : 0 ≤ kink k x := by
  unfold kink
  split_ifs <;> norm_num

variable {θ : ℝ} {P : Set ℝ²}

theorem cell_ne_top (h : Tile θ P) (x : ℝ²) : volume (cellAt P x) ≠ ⊤ := by
  rw [h.volume_cellAt]
  exact ENNReal.ofReal_ne_top

/-- The integral over any tile, from above. -/
theorem tile_any (h : Tile θ P) {T K : ℝ} (hK : 0 < K) (x : ℝ²) :
    ∫ z in cellAt P x, rmp T K z ≤ √3 / 2 * ramp T K (-x 1) + 1 / K := by
  have e : ∫ z in cellAt P x, rmp T K z = ∫ w in P, ramp T K (-(x 1 + w 1)) := Tile.integral_cellAt x fun y => ramp T K (-y)
  rw [e]
  have h1 : ∫ w in P, ramp T K (-(x 1 + w 1)) ≤ ∫ _w in P, (ramp T K (-x 1) + 1 / K) := by
    refine setIntegral_mono_on (h.integrableOn_ramp T K _) (h.integrableOn_const' _) h.meas fun w hw => ?_
    have hw1 := (LatK.abs_coord_le w).2.trans (h.small w hw)
    have h2 := abs_ramp_sub_le (T := T) hK (-x 1) (-(x 1 + w 1))
    rw [show -x 1 - -(x 1 + w 1) = w 1 by ring] at h2
    have h3 : 1 / K * |w 1| ≤ 1 / K := mul_le_of_le_one_right (by positivity) hw1
    linarith [(abs_le.1 (h2.trans h3)).1]
  rw [setIntegral_const, h.real, smul_eq_mul] at h1
  have h4 : √3 / 2 * (1 / K) ≤ 1 / K := mul_le_of_le_one_left (by positivity) half_sqrt3_le
  linarith

/-- **The integral of the ramp over a tile**: no error away from the kinks. -/
theorem tile_upper (h : Tile θ P) {T K : ℝ} (hK : 0 < K) (x : ℝ²) :
    ∫ z in cellAt P x, rmp T K z ≤ √3 / 2 * ramp T K (-x 1) + (kink T x + kink (T + K) x) * (1 / K) := by
  have p0 : 0 ≤ 1 / K := by positivity
  have any := tile_any h (T := T) hK x
  by_cases c1 : |-x 1 - T| ≤ 2
  · have c3 : kink T x = 1 := if_pos c1
    have c4 := mul_nonneg (kink_nonneg (T + K) x) p0
    rw [c3, add_mul, one_mul]
    linarith
  · by_cases c2 : |-x 1 - (T + K)| ≤ 2
    · have c3 : kink (T + K) x = 1 := if_pos c2
      have c4 := mul_nonneg (kink_nonneg T x) p0
      rw [c3, add_mul, one_mul]
      linarith
    · have c3 : kink T x = 0 := if_neg c1
      have c4 : kink (T + K) x = 0 := if_neg c2
      rw [c3, c4, h.mean_affine hK (not_le.1 c1) (not_le.1 c2), add_zero, zero_mul, add_zero]
      exact le_rfl

/-- **At most half of the tile** of a site on the line lies below the line. -/
theorem half_tile (h : Tile θ P) {x : ℝ²} (hx : x 1 = 0) : volume.real (cellAt P x ∩ low) ≤ √3 / 4 := by
  have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
  have m1 : MeasurableSet (P ∩ low) := h.meas.inter measurableSet_low
  have e1 : cellAt P x ∩ low = (fun z => z - x) ⁻¹' (P ∩ low) := by
    ext z
    simp only [cellAt, low, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, PiLp.sub_apply, hx, sub_zero]
  have e2 : volume (cellAt P x ∩ low) = volume (P ∩ low) := by
    rw [e1, (measurePreserving_sub_right volume x).measure_preimage m1.nullMeasurableSet]
  have e3 : volume ((fun z : ℝ² => -z) ⁻¹' (P ∩ low)) = volume (P ∩ low) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ²)).measure_preimage m1.nullMeasurableSet
  have f1 : volume (P ∩ low) ≠ ⊤ := ne_top_of_le_ne_top h.volume_ne_top (measure_mono Set.inter_subset_left)
  have hd : Disjoint (P ∩ low) ((fun z : ℝ² => -z) ⁻¹' (P ∩ low)) := by
    rw [Set.disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    have h1' : z 1 < 0 := h1
    have h2' : (-z) 1 < 0 := h2
    rw [PiLp.neg_apply] at h2'
    linarith
  have hsub : (P ∩ low) ∪ ((fun z : ℝ² => -z) ⁻¹' (P ∩ low)) ⊆ P := by
    rintro z (hz | hz)
    · exact hz.1
    · have := h.symm _ hz.1
      rwa [neg_neg] at this
  have h1 := measureReal_mono (μ := volume) hsub h.volume_ne_top
  rw [measureReal_union hd (measurable_neg m1) f1 (by rw [e3]; exact f1), h.real, measureReal_def, measureReal_def, e3] at h1
  rw [measureReal_def, e2]
  linarith

/-- 1 on the line `y = 0`, else 0. -/
def onRow (x : ℝ²) : ℝ := if x 1 = 0 then 1 else 0

/-- The part of the tile of one site below the line `y = 0`, under the ramp. -/
theorem site_le (h : Tile θ P) {T K : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (x : ℝ²) :
    ∫ z in cellAt P x ∩ low, rmp T K z ≤ √3 / 2 * ramp T K (-x 1) + (kink T x + kink (T + K) x) * (1 / K) - √3 / 4 * onRow x := by
  have f0 := cell_ne_top h x
  by_cases hx : x 1 = 0
  · have f1 : volume (cellAt P x ∩ low) ≠ ⊤ := ne_top_of_le_ne_top f0 (measure_mono Set.inter_subset_left)
    have h1 : ∫ z in cellAt P x ∩ low, rmp T K z ≤ ∫ _z in cellAt P x ∩ low, (1 : ℝ) :=
      setIntegral_mono_on (integrableOn_rmp T K f1) (integrableOn_const f1) ((h.measurableSet_cellAt x).inter measurableSet_low) fun z _ => rmp_le_one T K z
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    have h2 := half_tile h hx
    have h3 : onRow x = 1 := if_pos hx
    have h4 : ramp T K (-x 1) = 1 := ramp_eq_one hK (by rw [hx]; linarith)
    have h5 : 0 ≤ (kink T x + kink (T + K) x) * (1 / K) := mul_nonneg (add_nonneg (kink_nonneg _ _) (kink_nonneg _ _)) (by positivity)
    rw [h3, h4]
    linarith
  · have h3 : onRow x = 0 := if_neg hx
    have h1 : ∫ z in cellAt P x ∩ low, rmp T K z ≤ ∫ z in cellAt P x, rmp T K z :=
      setIntegral_mono_set (integrableOn_rmp T K f0) (Filter.Eventually.of_forall fun z => rmp_nonneg T K z)
        (Filter.Eventually.of_forall fun z hz => hz.1)
    have h2 := tile_upper h (T := T) hK x
    rw [h3]
    linarith

/-- At most `7(N + 3)` sites of a stretch are near a kink. -/
theorem sum_kink_le {A : Finset ℝ²} (hA : Sep (A : Set ℝ²)) {N : ℝ} (hN : 0 ≤ N) (h : ∀ x ∈ A, -1 ≤ x 0 ∧ x 0 ≤ N + 1) (k : ℝ) :
    ∑ x ∈ A, kink k x ≤ 7 * (N + 3) := by
  classical
  have h1 : ((A.filter fun x => |-x 1 - k| ≤ 2).card : ℝ) ≤ 4 / 3 * ((N + 2 + 1) * (4 + 1)) := by
    refine card_rect_le (x₀ := -1) (y₀ := -k - 2) (hA.mono fun x hx => (Finset.mem_filter.1 hx).1) (by linarith) (by norm_num) fun x hx => ?_
    obtain ⟨hx, hk⟩ := Finset.mem_filter.1 hx
    obtain ⟨h2, h3⟩ := h x hx
    rw [abs_le] at hk
    exact ⟨⟨h2, by linarith⟩, by linarith [hk.2], by linarith [hk.1]⟩
  have h2 : ∑ x ∈ A, kink k x = ((A.filter fun x => |-x 1 - k| ≤ 2).card : ℝ) := by
    unfold kink
    rw [Finset.sum_boole]
  rw [h2]
  linarith

/-- **The tiles of finitely many sites over a stretch, under the ramp.** -/
theorem sites_sum (h : Tile θ P) {T K N : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 0 ≤ N) {A : Finset ℝ²} (hA : Sep (A : Set ℝ²))
    (hx : ∀ x ∈ A, -1 ≤ x 0 ∧ x 0 ≤ N + 1) :
    ∑ x ∈ A, ∫ z in cellAt P x ∩ low, rmp T K z ≤ √3 / 2 * ∑ x ∈ A, ramp T K (-x 1) + (14 * (N / K) + 42) - √3 / 4 * ∑ x ∈ A, onRow x := by
  have k0 : 0 < K := by linarith
  refine (Finset.sum_le_sum fun x _ => site_le h hT k0 x).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
  have h1 := sum_kink_le hA hN hx T
  have h2 := sum_kink_le hA hN hx (T + K)
  have h3 : (∑ x ∈ A, kink T x + ∑ x ∈ A, kink (T + K) x) * (1 / K) ≤ (14 * N + 42) * (1 / K) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 : (14 * N + 42) * (1 / K) = 14 * (N / K) + 42 * (1 / K) := by ring
  have h5 : 1 / K ≤ 1 := (div_le_one k0).2 hK
  linarith

end

end Wc

end Zigzag

end E99Hoop
