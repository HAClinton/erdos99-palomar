module

public import E99Hoop.ShortRun.Parts
public import E99Hoop.ShortRun.ColumnReal
public import E99Hoop.Interfaces.WallCosts

@[expose] public section

/-!
# Columns and levels that meet a set and its complement (helper A of Lean push HRIM)

**`columnVar : ColumnVar`**: if `E` has perimeter measure at most `μ/b` in an open rectangle, then a set `T` of columns (or of levels) that all meet both `E` and its complement
in positive length costs `μ(box) ≥ b |T|`. The flux inequality is used for products `α(t) β(y)` only; `Bk.column_core` (`ColumnReal.lean`) does the rest.

Uses `mp_coords` (`Interfaces/WallCosts.lean`: coordinates preserve area). Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry Topology
open MeasureTheory Filter Set

namespace E99Hoop.ShortRun

noncomputable section

namespace Bk

/-- A pair of coordinates in one of the two orders: `P (t, y)` has the coordinate `i` equal to `t` and `j` equal to `y`. -/
structure Coords (i j : Fin 2) (P : ℝ × ℝ → ℝ²) : Prop where
  cont : Continuous P
  mp : MeasurePreserving P volume volume
  fst : ∀ p, P p i = p.1
  snd : ∀ p, P p j = p.2
  pt : ∀ z : ℝ², P (z i, z j) = z
  ne : i ≠ j

theorem coords₀ : Coords 0 1 fun p => !₂[p.1, p.2] where
  cont := by fun_prop
  mp := mp_coords
  fst := fun _ => rfl
  snd := fun _ => rfl
  pt := fun _ => ext2 rfl rfl
  ne := by decide

theorem coords₁ : Coords 1 0 fun p => !₂[p.2, p.1] where
  cont := by fun_prop
  mp := mp_coords.comp Measure.measurePreserving_swap
  fst := fun _ => rfl
  snd := fun _ => rfl
  pt := fun _ => ext2 rfl rfl
  ne := by decide

/-- The rectangle in these coordinates. -/
def rct (i j : Fin 2) (t₁ t₂ y₁ y₂ : ℝ) : Set ℝ² := {z | z i ∈ Ioo t₁ t₂ ∧ z j ∈ Ioo y₁ y₂}

variable {i j : Fin 2} {P : ℝ × ℝ → ℝ²} {t₁ t₂ y₁ y₂ : ℝ} {α β : ℝ → ℝ}

theorem isOpen_rct : IsOpen (rct i j t₁ t₂ y₁ y₂) :=
  (isOpen_Ioo.preimage (show Continuous fun z : ℝ² => z i by fun_prop)).inter (isOpen_Ioo.preimage (show Continuous fun z : ℝ² => z j by fun_prop))

/-- Products of test functions are test functions. -/
theorem isTest_mul (hP : Coords i j P) (a1 : ContDiff ℝ 1 α) (a2 : HasCompactSupport α) (a3 : tsupport α ⊆ Ioo t₁ t₂) (b1 : ContDiff ℝ 1 β) (b2 : HasCompactSupport β)
    (b3 : tsupport β ⊆ Ioo y₁ y₂) : Dens.IsTest (rct i j t₁ t₂ y₁ y₂) fun z : ℝ² => α (z i) * β (z j) := by
  have hK : IsCompact (P '' (tsupport α ×ˢ tsupport β)) := (a2.isCompact.prod b2.isCompact).image hP.cont
  have hsub : tsupport (fun z : ℝ² => α (z i) * β (z j)) ⊆ P '' (tsupport α ×ˢ tsupport β) := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    have h1 := mul_ne_zero_iff.1 hz
    exact ⟨(z i, z j), ⟨subset_tsupport _ h1.1, subset_tsupport _ h1.2⟩, hP.pt z⟩
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
  · exact (a1.comp (contDiff_euclidean.1 contDiff_id i)).mul (b1.comp (contDiff_euclidean.1 contDiff_id j))
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hP.fst]
      exact a3 hp.1
    · rw [hP.snd]
      exact b3 hp.2

/-- The derivative of a product along the second coordinate. -/
theorem fderiv_mul (hP : Coords i j P) (a1 : ContDiff ℝ 1 α) (b1 : ContDiff ℝ 1 β) (z : ℝ²) :
    fderiv ℝ (fun z : ℝ² => α (z i) * β (z j)) z (EuclideanSpace.single j 1) = α (z i) * deriv β (z j) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ² => α (z i) * β (z j)) z :=
    ((a1.comp (contDiff_euclidean.1 contDiff_id i)).mul (b1.comp (contDiff_euclidean.1 contDiff_id j))).differentiable one_ne_zero z
  have h1 : HasDerivAt (fun s : ℝ => z + s • (EuclideanSpace.single j 1 : ℝ²)) (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1 : ℝ²)).const_add z
  have h2 : HasDerivAt (fun s : ℝ => α ((z + s • (EuclideanSpace.single j 1 : ℝ²)) i) * β ((z + s • (EuclideanSpace.single j 1 : ℝ²)) j))
      (fderiv ℝ (fun z : ℝ² => α (z i) * β (z j)) z (EuclideanSpace.single j 1)) 0 := by
    have h3 : HasFDerivAt (fun z : ℝ² => α (z i) * β (z j)) (fderiv ℝ (fun z : ℝ² => α (z i) * β (z j)) z) (z + (0 : ℝ) • (EuclideanSpace.single j 1 : ℝ²)) := by
      rw [zero_smul, add_zero]
      exact hd.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h1
  have h4 : (fun s : ℝ => α ((z + s • (EuclideanSpace.single j 1 : ℝ²)) i) * β ((z + s • (EuclideanSpace.single j 1 : ℝ²)) j)) = fun s : ℝ => α (z i) * β (z j + s) := by
    funext s
    simp [hP.ne]
  rw [h4] at h2
  have h5 : HasDerivAt (fun s : ℝ => α (z i) * β (z j + s)) (α (z i) * deriv β (z j)) 0 := by
    have h6 : HasDerivAt β (deriv β (z j)) (z j + 0) := by
      rw [add_zero]
      exact (b1.differentiable one_ne_zero _).hasDerivAt
    exact (h6.comp_const_add (z j) 0).const_mul _
  exact h2.unique h5

/-- **One of the two halves of `ColumnVar`.** -/
theorem column_half (hP : Coords i j P) {b : ℝ} {μ : Measure ℝ²} {E : Set ℝ²} (hb : 0 < b) [IsFiniteMeasure μ] (hE : MeasurableSet E)
    (hflux : FluxLe b (rct i j t₁ t₂ y₁ y₂) μ E) {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioo t₁ t₂)
    (h : ∀ᵐ t, t ∈ T → volume {y ∈ Ioo y₁ y₂ | P (t, y) ∈ E} ≠ 0 ∧ volume {y ∈ Ioo y₁ y₂ | P (t, y) ∉ E} ≠ 0) :
    b * volume.real T ≤ μ.real (rct i j t₁ t₂ y₁ y₂) := by
  have hG : MeasurableSet (rct i j t₁ t₂ y₁ y₂) := isOpen_rct.measurableSet
  have hci : Continuous fun z : ℝ² => z i := by fun_prop
  have hEm : MeasurableSet (P ⁻¹' E) := hP.mp.measurable hE
  have h0 : ((μ.restrict (rct i j t₁ t₂ y₁ y₂)).map fun z : ℝ² => z i).real univ = μ.real (rct i j t₁ t₂ y₁ y₂) := by
    rw [measureReal_def, Measure.map_apply hci.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, measureReal_def]
  rw [← h0]
  refine column_core (E := P ⁻¹' E) hb hEm (fun α β a1 a2 a3 a4 a5 b1 b2 b3 b4 => ?_) hT hTs h
  have hf := isTest_mul hP a1 a2 a3 b1 b2 b3
  have h1 := hflux _ hf (fun z => mul_nonneg (a4 _) (b4 _).1) (EuclideanSpace.single j 1) (by simp)
  simp only [fderiv_mul hP a1 b1] at h1
  -- the left side
  have h2 : ∫ z in E, α (z i) * deriv β (z j) = ∫ t, α t * ∫ y in {y | (t, y) ∈ P ⁻¹' E}, deriv β y := by
    have hi : Integrable (E.indicator fun z : ℝ² => α (z i) * deriv β (z j)) := by
      refine Integrable.indicator ?_ hE
      have h3 := hf.integrable_fderiv_apply (EuclideanSpace.single j 1)
      simpa only [fderiv_mul hP a1 b1] using h3
    have h3 : ∫ z, E.indicator (fun z : ℝ² => α (z i) * deriv β (z j)) z = ∫ p : ℝ × ℝ, E.indicator (fun z : ℝ² => α (z i) * deriv β (z j)) (P p) := by
      rw [← integral_map hP.mp.measurable.aemeasurable (by rw [hP.mp.map_eq]; exact hi.1), hP.mp.map_eq]
    have h4 : Integrable (fun p : ℝ × ℝ => E.indicator (fun z : ℝ² => α (z i) * deriv β (z j)) (P p)) (volume.prod volume) :=
      (hP.mp.integrable_comp hi.1).2 hi
    rw [← integral_indicator hE, h3, Measure.volume_eq_prod, integral_prod _ h4]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hs : MeasurableSet {y | (t, y) ∈ P ⁻¹' E} := measurable_prodMk_left hEm
    change ∫ y, E.indicator (fun z : ℝ² => α (z i) * deriv β (z j)) (P (t, y)) = α t * ∫ y in {y | (t, y) ∈ P ⁻¹' E}, deriv β y
    rw [← integral_const_mul, ← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change E.indicator (fun z : ℝ² => α (z i) * deriv β (z j)) (P (t, y)) = {y | (t, y) ∈ P ⁻¹' E}.indicator (fun y => α t * deriv β y) y
    by_cases hy : P (t, y) ∈ E
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | (t, y) ∈ P ⁻¹' E} from hy), hP.fst, hP.snd]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ {y | (t, y) ∈ P ⁻¹' E} from hy)]
  -- the right side
  have h3 : ∫ z, α (z i) * β (z j) ∂μ ≤ ∫ t, α t ∂((μ.restrict (rct i j t₁ t₂ y₁ y₂)).map fun z : ℝ² => z i) := by
    have hα : Integrable α ((μ.restrict (rct i j t₁ t₂ y₁ y₂)).map fun z : ℝ² => z i) := a1.continuous.integrable_of_hasCompactSupport a2
    rw [integral_map hci.measurable.aemeasurable a1.continuous.aestronglyMeasurable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := rct i j t₁ t₂ y₁ y₂) (fun z hz => hf.eq_zero hz)]
    exact integral_mono (hf.integrable μ).integrableOn ((integrable_map_measure a1.continuous.aestronglyMeasurable hci.measurable.aemeasurable).1 hα)
      fun z => mul_le_of_le_one_right (a4 _) (b4 _).2
  rw [← h2]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

theorem box_eq₀ (t₁ t₂ y₁ y₂ : ℝ) : box t₁ t₂ y₁ y₂ = rct 0 1 t₁ t₂ y₁ y₂ := rfl

theorem box_eq₁ (t₁ t₂ y₁ y₂ : ℝ) : box t₁ t₂ y₁ y₂ = rct 1 0 y₁ y₂ t₁ t₂ := Set.ext fun _ => and_comm

end Bk

/-- **Columns and levels that meet `E` and its complement cost `b` each.** -/
theorem columnVar : ColumnVar := by
  intro b μ E t₁ t₂ y₁ y₂ hb _ hE _ _ hflux
  refine ⟨fun T hT hTs h => ?_, fun T hT hTs h => ?_⟩
  · rw [Bk.box_eq₀] at hflux ⊢
    exact Bk.column_half Bk.coords₀ hb hE hflux hT hTs h
  · rw [Bk.box_eq₁] at hflux ⊢
    exact Bk.column_half Bk.coords₁ hb hE hflux hT hTs h

end

end E99Hoop.ShortRun
