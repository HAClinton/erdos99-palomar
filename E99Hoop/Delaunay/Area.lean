module

public import E99Hoop.Delaunay.Count
public import Erdos99Lean.LBon4Tri

@[expose] public section

/-!
# Delaunay library 8: areas (Lean push HDEL)

- `volume_convexHull_tri` (L12a): the measure of the hull of three points is `triArea`, degenerate triples (area 0) included. The upper bound for
  the standard triangle is `Erdos99Lean.volume_stdTri_le` (Lean push LBON4, our older project).
- `triVol_eq`, `exF_eq`: the shared definitions for vertex sets agree with those for corners.
- `IsDelaunay.sum_triVol`: the areas add up to the area of the hull; `IsDelaunay.sum_triVol_sub`: for a subfamily, to the area of its union.
- `IsDelaunay.Ex_eq` ((0.1) of the text): `Ex 𝒯 = area(conv Y) - (√3/4)(2|Y| - k - 2)`.
- `IsDelaunay.card_mul_le`: triangles of area at least `√3/4` inside a disk of radius `R` number at most `π R² / (√3/4)`.
-/

open scoped EuclideanGeometry
open Real Set MeasureTheory

namespace E99Hoop

noncomputable section

theorem volume_stdTri : volume Erdos99Lean.stdTri = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm Erdos99Lean.volume_stdTri_le ?_
  set f : ℝ → ℝ := fun _ => 0 with hf
  set g : ℝ → ℝ := fun x => 1 - x with hg
  have hfc : Continuous f := continuous_const
  have hgc : Continuous g := continuous_const.sub continuous_id
  have hsub : (fun p : ℝ² => (p 0, p 1)) ⁻¹' regionBetween f g (Icc 0 1) ⊆ Erdos99Lean.stdTri := by
    rintro v ⟨⟨h0, -⟩, h2, h3⟩
    refine ⟨h0, le_of_lt h2, ?_⟩
    have : v 1 < 1 - v 0 := h3
    linarith
  have hreg : MeasurableSet (regionBetween f g (Icc (0 : ℝ) 1)) :=
    measurableSet_regionBetween hfc.measurable hgc.measurable measurableSet_Icc
  have hvol : volume (regionBetween f g (Icc (0 : ℝ) 1)) = ENNReal.ofReal (1 / 2) := by
    rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral hfc.integrableOn_Icc hgc.integrableOn_Icc measurableSet_Icc
      (fun y hy => by simp only [hf, hg]; linarith [hy.2])]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hfg : ∀ y, (g - f) y = 1 - y := by
      intro y
      simp only [Pi.sub_apply, hf, hg, sub_zero]
    simp_rw [hfg]
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [← hvol, ← Erdos99Lean.measurePreserving_coord.measure_preimage hreg.nullMeasurableSet]
  exact measure_mono hsub

theorem convexHull_tri_eq (a b c : ℝ²) :
    convexHull ℝ ({a, b, c} : Set ℝ²) = (fun z => -a + z) ⁻¹' (Erdos99Lean.fanLin (b - a) (c - a) '' Erdos99Lean.stdTri) := by
  apply subset_antisymm
  · refine convexHull_min ?_ ?_
    · rintro x (rfl | rfl | rfl)
      · refine ⟨0, ⟨by simp, by simp, by simp⟩, ?_⟩
        rw [Erdos99Lean.fanLin_apply]
        simp
      · refine ⟨!₂[1, 0], ⟨by simp, by simp, by simp⟩, ?_⟩
        rw [Erdos99Lean.fanLin_apply]
        simp
        abel
      · refine ⟨!₂[0, 1], ⟨by simp, by simp, by simp⟩, ?_⟩
        rw [Erdos99Lean.fanLin_apply]
        simp
        abel
    · rintro x ⟨v, ⟨v0, v1, v2⟩, hv⟩ y ⟨w, ⟨w0, w1, w2⟩, hw⟩ s t hs ht hst
      refine ⟨s • v + t • w, ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        positivity
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        positivity
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [mul_nonneg hs (sub_nonneg.2 v2), mul_nonneg ht (sub_nonneg.2 w2)]
      · rw [map_add, map_smul, map_smul, hv, hw]
        obtain rfl : s = 1 - t := by linarith
        simp only
        module
  · rintro x ⟨v, ⟨v0, v1, v2⟩, hv⟩
    have hsub := subset_convexHull ℝ ({a, b, c} : Set ℝ²)
    have hx : x = (1 - v 0 - v 1) • a + v 0 • b + v 1 • c := by
      rw [Erdos99Lean.fanLin_apply] at hv
      have : x = a + (v 0 • (b - a) + v 1 • (c - a)) := by
        rw [hv]
        simp
      rw [this]
      module
    rw [hx]
    exact comb3_mem (convex_convexHull ℝ _) (hsub (by simp)) (hsub (by simp)) (hsub (by simp)) (by linarith) v0 v1 (by ring)

/-- **The area of a triangle.** -/
theorem volume_convexHull_tri (a b c : ℝ²) : volume (convexHull ℝ ({a, b, c} : Set ℝ²)) = ENNReal.ofReal (triArea a b c) := by
  rw [convexHull_tri_eq, measure_preimage_add, Measure.addHaar_image_linearMap, volume_stdTri, Erdos99Lean.det_fanLin,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [triArea, cross]
  ring

theorem triVol_eq {T : Finset ℝ²} {a b c : ℝ²} (h : (T : Set ℝ²) = {a, b, c}) : triVol T = triArea a b c := by
  rw [triVol, h, volume_convexHull_tri, ENNReal.toReal_ofReal (triArea_nonneg _ _ _)]

theorem exF_eq {T : Finset ℝ²} {a b c : ℝ²} (h : (T : Set ℝ²) = {a, b, c}) : exF T = ex a b c := by
  rw [exF, triVol_eq h, ex]

theorem TriOf.triVol_eq_ori {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) : triVol T = ori a b c / 2 := by
  rw [triVol_eq h.1, triArea_eq_ori, abs_of_pos h.2]

theorem triVol_nonneg (T : Finset ℝ²) : 0 ≤ triVol T := ENNReal.toReal_nonneg

theorem volume_hull_ne_top (T : Finset ℝ²) : volume (convexHull ℝ (T : Set ℝ²)) ≠ ⊤ :=
  (T.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne

namespace IsDelaunay

variable {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)}

/-- The areas of the triangles of a region add up. -/
theorem sum_triVol_sub (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) :
    ∑ T ∈ 𝒮, triVol T = (volume (⋃ T ∈ 𝒮, convexHull ℝ (T : Set ℝ²))).toReal := by
  have hd : Set.Pairwise (𝒮 : Set (Finset ℝ²)) (Function.onFun (AEDisjoint volume) fun T => convexHull ℝ (T : Set ℝ²)) := by
    intro S hS T hT hne
    have h1 := h.disj S (h𝒮 hS) T (h𝒮 hT) hne
    have hsub : convexHull ℝ (S : Set ℝ²) ∩ convexHull ℝ (T : Set ℝ²) ⊆
        frontier (convexHull ℝ (S : Set ℝ²)) ∪ frontier (convexHull ℝ (T : Set ℝ²)) := by
      rintro x ⟨hx1, hx2⟩
      by_cases h2 : x ∈ interior (convexHull ℝ (S : Set ℝ²))
      · right
        exact ⟨subset_closure hx2, fun h3 => Set.disjoint_left.1 h1 h2 h3⟩
      · exact Or.inl ⟨subset_closure hx1, h2⟩
    exact measure_mono_null hsub (measure_union_null ((convex_convexHull ℝ _).addHaar_frontier volume)
      ((convex_convexHull ℝ _).addHaar_frontier volume))
  rw [measure_biUnion_finset₀ hd (fun T _ => (T.finite_toSet.isClosed_convexHull ℝ).measurableSet.nullMeasurableSet),
    ENNReal.toReal_sum (fun T _ => volume_hull_ne_top T)]
  rfl

theorem sum_triVol (h : IsDelaunay Y 𝒯) : ∑ T ∈ 𝒯, triVol T = (volume (convexHull ℝ (Y : Set ℝ²))).toReal := by
  rw [h.sum_triVol_sub subset_rfl, h.cover]

/-- **(0.1).** The excess of the whole triangulation. -/
theorem Ex_eq (h : IsDelaunay Y 𝒯) (hY : Y.Nonempty) :
    Ex 𝒯 = (volume (convexHull ℝ (Y : Set ℝ²))).toReal - √3 / 4 * (2 * (Y.card : ℝ) - (rim Y).card - 2) := by
  have h1 : (𝒯.card : ℝ) + (rim Y).card + 2 = 2 * Y.card := by exact_mod_cast h.card_eq hY
  have h2 : (2 * (Y.card : ℝ) - (rim Y).card - 2) = 𝒯.card := by linarith
  rw [h2, Ex, ← h.sum_triVol]
  simp only [exF]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The number of triangles of area at least `√3/4` in a disk. -/
theorem card_mul_le (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {z : ℝ²} {R : ℝ} (hR : 0 ≤ R) (h1 : ∀ T ∈ 𝒮, √3 / 4 ≤ triVol T)
    (h2 : ∀ T ∈ 𝒮, ∀ t ∈ T, dist t z ≤ R) : (𝒮.card : ℝ) * (√3 / 4) ≤ π * R ^ 2 := by
  have h3 : (𝒮.card : ℝ) * (√3 / 4) ≤ ∑ T ∈ 𝒮, triVol T := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ h1
  refine h3.trans ?_
  rw [h.sum_triVol_sub h𝒮]
  have hsub : (⋃ T ∈ 𝒮, convexHull ℝ (T : Set ℝ²)) ⊆ Metric.closedBall z R :=
    iUnion₂_subset fun T hT => convexHull_min (fun t ht => h2 T hT t ht) (convex_closedBall z R)
  have h4 : volume (Metric.closedBall z R) = ENNReal.ofReal (π * R ^ 2) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  calc (volume (⋃ T ∈ 𝒮, convexHull ℝ (T : Set ℝ²))).toReal ≤ (volume (Metric.closedBall z R)).toReal :=
        ENNReal.toReal_mono (by rw [h4]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
    _ = π * R ^ 2 := by rw [h4, ENNReal.toReal_ofReal (by positivity)]

end IsDelaunay

end

end E99Hoop
