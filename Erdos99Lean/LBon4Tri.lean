module

public import Erdos99Lean.LBon3Arc

@[expose] public section

/-!
# Lean push LBON4: the area of a fan triangle

Rows proposed (the registry holds the reviewed verdict): none. These are classical facts of plane measure, the
first module of the fan-of-triangles proof of `SupportAreaInterior` (LBON3 report, section 5).

Plain-word statements:

* **`measurePreserving_coord`**: the coordinate map of the plane, p to (p 0, p 1), carries the plane's volume to the
  product volume of the real line with itself.
* **`volume_stdTri_le`**: the closed standard triangle with corners (0,0), (1,0), (0,1) has area at most 1/2.
* **`fanLin_apply`**: the linear map `fanLin p q` sends v to v 0 p + v 1 q (its definition).
* **`det_fanLin`**: the linear map sending (a, b) to a p + b q has determinant p 0 * q 1 - p 1 * q 0.
* **`volume_fanTri_le`**: the closed triangle with corners 0, p, q has area at most half the absolute value of that
  determinant.
* **`mem_fanTri`**: a point a p + b q with a, b at least 0 and a + b at most 1 lies in that triangle.

Credits: the area of a triangle is classical; the Lean proof uses Mathlib's change of variables for linear maps
(`addHaar_image_linearMap`) and its region-between-graphs volume (`volume_regionBetween_eq_integral`), in the way
`Tube.lean` (an earlier push of ours) bounds a tube.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Real Filter Topology MeasureTheory

/-- The closed standard triangle with corners (0,0), (1,0), (0,1). -/
noncomputable def stdTri : Set ℝ² := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 1}

theorem measurePreserving_coord :
    MeasurePreserving (fun p : ℝ² => (p 0, p 1)) volume volume := by
  have h := (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hfun : (fun p : ℝ² => (p 0, p 1)) =
      (fun p : ℝ² => MeasurableEquiv.finTwoArrow (WithLp.ofLp p)) := by
    funext p
    simp only [MeasurableEquiv.finTwoArrow_apply]
  rw [hfun]
  exact h

theorem volume_stdTri_le : volume stdTri ≤ ENNReal.ofReal (1 / 2) := by
  have hbound : ∀ δ : ℝ, 0 < δ → volume stdTri ≤ ENNReal.ofReal (1 / 2 + 2 * δ) := by
    intro δ hδ
    set f : ℝ → ℝ := fun _ => -δ with hf
    set g : ℝ → ℝ := fun x => 1 - x + δ with hg
    have hfc : Continuous f := continuous_const
    have hgc : Continuous g := (continuous_const.sub continuous_id).add continuous_const
    have hsub : stdTri ⊆ (fun p : ℝ² => (p 0, p 1)) ⁻¹' regionBetween f g (Set.Icc 0 1) := by
      rintro v ⟨h0, h1, h2⟩
      refine ⟨⟨h0, by linarith⟩, ?_, ?_⟩
      · show -δ < v 1
        linarith
      · show v 1 < 1 - v 0 + δ
        linarith
    have hreg : MeasurableSet (regionBetween f g (Set.Icc (0 : ℝ) 1)) :=
      measurableSet_regionBetween hfc.measurable hgc.measurable measurableSet_Icc
    calc volume stdTri ≤ volume ((fun p : ℝ² => (p 0, p 1)) ⁻¹' regionBetween f g (Set.Icc 0 1)) :=
          measure_mono hsub
      _ = volume (regionBetween f g (Set.Icc (0 : ℝ) 1)) :=
          measurePreserving_coord.measure_preimage hreg.nullMeasurableSet
      _ = ENNReal.ofReal (∫ y in Set.Icc (0 : ℝ) 1, (g - f) y) := by
          rw [Measure.volume_eq_prod]
          exact volume_regionBetween_eq_integral hfc.integrableOn_Icc hgc.integrableOn_Icc
            measurableSet_Icc (fun y hy => by simp only [hf, hg]; linarith [hy.2])
      _ = ENNReal.ofReal (1 / 2 + 2 * δ) := by
          congr 1
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
          have hfg : ∀ y, (g - f) y = (1 + 2 * δ) - y := by
            intro y
            simp only [Pi.sub_apply, hf, hg]
            ring
          simp_rw [hfg]
          rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
            intervalIntegral.integral_const, integral_id]
          simp only [smul_eq_mul]
          ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hδ : (0 : ℝ) < (ε : ℝ) / 4 := by positivity
  refine (hbound _ hδ).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by norm_num) (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- The linear map sending (a, b) to a p + b q. -/
noncomputable def fanLin (p q : ℝ²) : ℝ² →ₗ[ℝ] ℝ² where
  toFun v := v 0 • p + v 1 • q
  map_add' v w := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

theorem fanLin_apply (p q v : ℝ²) : fanLin p q v = v 0 • p + v 1 • q := rfl

theorem det_fanLin (p q : ℝ²) : LinearMap.det (fanLin p q) = p 0 * q 1 - p 1 * q 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, fanLin_apply]
  ring

/-- The closed triangle with corners 0, p and q. -/
noncomputable def fanTri (p q : ℝ²) : Set ℝ² := fanLin p q '' stdTri

theorem volume_fanTri_le (p q : ℝ²) :
    volume (fanTri p q) ≤ ENNReal.ofReal (|p 0 * q 1 - p 1 * q 0| / 2) := by
  rw [fanTri, MeasureTheory.Measure.addHaar_image_linearMap, det_fanLin]
  calc ENNReal.ofReal |p 0 * q 1 - p 1 * q 0| * volume stdTri
        ≤ ENNReal.ofReal |p 0 * q 1 - p 1 * q 0| * ENNReal.ofReal (1 / 2) :=
          by gcongr; exact volume_stdTri_le
    _ = ENNReal.ofReal (|p 0 * q 1 - p 1 * q 0| / 2) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg _)]
          congr 1
          ring

theorem mem_fanTri {p q x : ℝ²} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hx : x = a • p + b • q) : x ∈ fanTri p q := by
  refine ⟨!₂[a, b], ?_, ?_⟩
  · show 0 ≤ (!₂[a, b] : ℝ²) 0 ∧ 0 ≤ (!₂[a, b] : ℝ²) 1 ∧ (!₂[a, b] : ℝ²) 0 + (!₂[a, b] : ℝ²) 1 ≤ 1
    simp [ha, hb, hab]
  · rw [fanLin_apply, hx]
    simp

end Erdos99Lean
