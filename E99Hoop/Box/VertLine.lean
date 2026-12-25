module

public import E99Hoop.Box.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-!
# Vertical fluxes, 1: a set on the unit interval that is neither null nor full (Lean push HBOX, helper C)

`one_le_liminf`: if `U ⊆ (0, 1)` has measure neither 0 nor 1, the points `x` at which exactly one of `x`, `x + h` lies in `U` have measure at least `h (1 - o(1))`
as `h = 1/(n+1) → 0`: compare the means over `(p, p + h)` and `(q, q + h)`, `p`, `q` Lebesgue points in and off `U`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory Set

namespace E99Hoop.Box.Ve

noncomputable section

/-- The `x` at which exactly one of `x`, `x + h` lies in `U`, both in `(0, 1)`. -/
def jump (U : Set ℝ) (h : ℝ) : Set ℝ := {x | (x ∈ Ioo (0 : ℝ) 1 ∧ x + h ∈ Ioo (0 : ℝ) 1) ∧ ¬(x ∈ U ↔ x + h ∈ U)}

theorem measurableSet_jump {U : Set ℝ} (hU : MeasurableSet U) (h : ℝ) : MeasurableSet (jump U h) := by
  have ha : Measurable fun x : ℝ => x + h := measurable_id.add_const h
  have h1 : MeasurableSet {x : ℝ | x + h ∈ U} := ha hU
  have h2 : MeasurableSet {x : ℝ | x + h ∈ Ioo (0 : ℝ) 1} := ha measurableSet_Ioo
  have h3 : MeasurableSet {x : ℝ | x ∈ U ↔ x + h ∈ U} := MeasurableSet.iff hU h1
  exact (measurableSet_Ioo.inter h2).inter h3.compl

/-- The difference of the lengths of `U` in `(p, p + h)` and `(q, q + h)` is at most the length of the jumps. -/
theorem abs_sub_le_jump {U : Set ℝ} (hU : MeasurableSet U) {p q h : ℝ} (hp : 0 < p) (hq : 0 < q) (hh : 0 < h) (hp1 : p + h < 1) (hq1 : q + h < 1) :
    |(∫ x in p..p + h, U.indicator (fun _ => (1 : ℝ)) x) - ∫ x in q..q + h, U.indicator (fun _ => (1 : ℝ)) x| ≤ volume.real (jump U h) := by
  set f : ℝ → ℝ := U.indicator (fun _ => (1 : ℝ)) with hf
  have hfl : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).indicator hU
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b =>
    intervalIntegrable_iff.2 ((LocallyIntegrable.integrableOn_isCompact hfl isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hi' : ∀ a b, IntervalIntegrable (fun x => f (x + h)) volume a b := fun a b => by
    have h1 := (hi (a + h) (b + h)).comp_add_right h
    simpa using h1
  have hJ := measurableSet_jump hU h
  have hJf : volume (jump U h) ≠ ⊤ := ((measure_mono (show jump U h ⊆ Ioo (0 : ℝ) 1 from fun x hx => hx.1.1)).trans_lt (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 1))).ne
  rw [intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _), ← intervalIntegral.integral_comp_add_right,
    ← intervalIntegral.integral_sub (hi _ _) (hi' _ _), ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have h3 : volume.real (jump U h) = ∫ x, (jump U h).indicator (fun _ => (1 : ℝ)) x := by
    rw [integral_indicator hJ, setIntegral_const, smul_eq_mul, mul_one]
  rw [h3, ← integral_indicator measurableSet_uIoc]
  have hg : Integrable ((jump U h).indicator fun _ => (1 : ℝ)) volume := (integrable_indicator_iff hJ).2 (integrableOn_const hJf)
  refine integral_mono_of_nonneg (ae_of_all _ fun x => indicator_nonneg (fun _ _ => norm_nonneg _) x) hg (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ uIoc p q
  · rw [indicator_of_mem hx]
    have hx2 := mem_uIoc.1 hx
    have hx3 : x ∈ Ioo (0 : ℝ) 1 ∧ x + h ∈ Ioo (0 : ℝ) 1 := by
      simp only [mem_Ioo]
      rcases hx2 with h4 | h4 <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h4.1, h4.2]
    by_cases h5 : x ∈ U ↔ x + h ∈ U
    · have h6 : f x - f (x + h) = 0 := by
        by_cases h7 : x ∈ U
        · rw [hf, indicator_of_mem h7, indicator_of_mem (h5.1 h7), sub_self]
        · rw [hf, indicator_of_notMem h7, indicator_of_notMem (fun h8 => h7 (h5.2 h8)), sub_self]
      rw [h6, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) x
    · rw [indicator_of_mem (show x ∈ jump U h from ⟨hx3, h5⟩)]
      have a1 : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) x
      have a2 : 0 ≤ f (x + h) := indicator_nonneg (fun _ _ => zero_le_one) _
      have a3 : f x ≤ 1 := indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) x
      have a4 : f (x + h) ≤ 1 := indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  · rw [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) x

/-- **A set that is neither null nor full jumps at least once**, at every small scale. -/
theorem one_le_liminf {U : Set ℝ} (hU : MeasurableSet U) (hUs : U ⊆ Ioo 0 1) (h0 : volume U ≠ 0) (h1 : volume (Ioo (0 : ℝ) 1 \ U) ≠ 0) :
    1 ≤ liminf (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1) * volume (jump U (1 / ((n : ℝ) + 1)))) atTop := by
  set f : ℝ → ℝ := U.indicator (fun _ => (1 : ℝ)) with hf
  have hfl : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).indicator hU
  have hD := LocallyIntegrable.ae_hasDerivAt_integral hfl
  obtain ⟨p, hpU, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h0 (ae_restrict_of_ae hD)
  obtain ⟨q, hqU, hq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h1 (ae_restrict_of_ae hD)
  have hp0 := hUs hpU
  have hq0 := hqU.1
  have hh0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun n => mem_Ioi.2 (by positivity)⟩
  have key : ∀ x, (∀ c, HasDerivAt (fun x => ∫ t in c..x, f t) (f x) x) →
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∫ t in x..x + 1 / ((n : ℝ) + 1), f t) atTop (𝓝 (f x)) := by
    intro x hx
    refine ((hx x).tendsto_slope_zero_right.comp hh).congr fun n => ?_
    simp [Function.comp_apply]
  have hfp : f p = 1 := indicator_of_mem hpU _
  have hfq : f q = 0 := indicator_of_notMem hqU.2 _
  have hlim := ((key p hp).sub (key q hq)).abs
  rw [hfp, hfq, sub_zero, abs_one] at hlim
  have hlim2 := (ENNReal.continuous_ofReal.tendsto _).comp hlim
  rw [ENNReal.ofReal_one] at hlim2
  rw [← hlim2.liminf_eq]
  refine liminf_le_liminf ?_
  have e1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < 1 - p := hh0.eventually_lt_const (by linarith [hp0.2])
  have e2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < 1 - q := hh0.eventually_lt_const (by linarith [hq0.2])
  filter_upwards [e1, e2] with n h3 h4
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h5 := abs_sub_le_jump hU hp0.1 hq0.1 (h := 1 / ((n : ℝ) + 1)) (by positivity) (by linarith) (by linarith)
  have hJf : volume (jump U (1 / ((n : ℝ) + 1))) ≠ ⊤ := ((measure_mono (show jump U (1 / ((n : ℝ) + 1)) ⊆ Ioo (0 : ℝ) 1 from fun x hx => hx.1.1)).trans_lt (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 1))).ne
  rw [← ENNReal.ofReal_toReal hJf, ← ENNReal.ofReal_mul hn.le]
  refine ENNReal.ofReal_le_ofReal ?_
  beta_reduce
  rw [← mul_sub, abs_mul, abs_of_pos hn]
  exact mul_le_mul_of_nonneg_left h5 hn.le

end

end E99Hoop.Box.Ve
