module

public import E99Hoop.Block.Defs
public import E99Hoop.Price.Coords
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The calibration: cut-offs on the line and integrals in the frame of the rim (helper C of Lean push HBLK)

* `up a b`: a smooth function that rises from 0 at `a` to 1 at `b`, with a derivative at most `C / (b - a)`.
* `isFrame_e`: `e φ`, `e (φ + 90°)` are a frame of the density calculus (`Dens.IsFrame`), from `Dens.exists_frame`.
* `integral_rect`: the integral of `a (pos z) * b (lvl z)` over an open rectangle is the product of the two integrals.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block.Ca

noncomputable section

/-- A smooth step from 0 at `a` to 1 at `b`. -/
def up (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

variable {a b t : ℝ}

theorem up_contDiff (a b : ℝ) : ContDiff ℝ 1 (up a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem up_diff (a b : ℝ) : Differentiable ℝ (up a b) := (up_contDiff a b).differentiable one_ne_zero

theorem up_nonneg (a b t : ℝ) : 0 ≤ up a b t := Real.smoothTransition.nonneg _

theorem up_le_one (a b t : ℝ) : up a b t ≤ 1 := Real.smoothTransition.le_one _

theorem up_zero (h : a < b) (ht : t ≤ a) : up a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem up_one (h : a < b) (ht : b ≤ t) : up a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem up_mono (h : a < b) : Monotone (up a b) := fun s t hst =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem deriv_up_nonneg (h : a < b) (t : ℝ) : 0 ≤ deriv (up a b) t := (up_mono h).deriv_nonneg

theorem deriv_up_left (h : a < b) (ht : t ≤ a) : deriv (up a b) t = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  rw [up_zero h ht]
  exact up_nonneg a b s

theorem deriv_up_right (h : a < b) (ht : b ≤ t) : deriv (up a b) t = 0 := by
  refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  rw [up_one h ht]
  exact up_le_one a b s

theorem deriv_up_continuous (a b : ℝ) : Continuous (deriv (up a b)) := (up_contDiff a b).continuous_deriv le_rfl

/-- The derivative of a step is at most an absolute constant divided by its width. -/
theorem exists_deriv_up_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b t : ℝ, a < b → deriv (up a b) t ≤ C / (b - a) := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hc.continuous_deriv le_rfl).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by constructor <;> norm_num))
  refine ⟨C, hC0, fun a b t h => ?_⟩
  have hab : 0 < b - a := by linarith
  by_cases h1 : t ≤ a
  · rw [deriv_up_left h h1]
    positivity
  by_cases h2 : b ≤ t
  · rw [deriv_up_right h h2]
    positivity
  push Not at h1 h2
  have h3 : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) t := ((hasDerivAt_id t).sub_const a).div_const _
  have h4 := ((hc.differentiable one_ne_zero) ((t - a) / (b - a))).hasDerivAt.comp t h3
  have h5 : deriv (up a b) t = deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a)) := h4.deriv
  have h6 := hC ((t - a) / (b - a)) ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩
  rw [h5, mul_one_div]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans h6) hab.le

/-- The integral of the derivative of a step. -/
theorem integral_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {l r : ℝ} (hlr : l ≤ r) : ∫ t in Set.Ioo l r, deriv f t = f r - f l := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlr]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable one_ne_zero x)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)

theorem integrable_Ioo {f : ℝ → ℝ} (hf : Continuous f) (l r : ℝ) : IntegrableOn f (Set.Ioo l r) :=
  (hf.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self

/-- **The frame of the rim.** -/
theorem isFrame_e (φ : ℝ) : Dens.IsFrame (e φ) (e (φ + π / 2)) := by
  obtain ⟨τ, hτ⟩ := Dens.exists_frame (norm_e (φ + π / 2))
  have h0 : (inner ℝ (e φ) (e (φ + π / 2)) : ℝ) = 0 := by
    rw [inner_e_e, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two]
  have h1 := hτ.expand (e φ)
  rw [real_inner_comm (e φ) (e (φ + π / 2)), h0, zero_smul, add_zero] at h1
  set c : ℝ := inner ℝ τ (e φ) with hc
  have h2 : c = 1 ∨ c = -1 := by
    have := congrArg norm h1
    rw [norm_smul, hτ.norm_left, norm_e, mul_one, Real.norm_eq_abs] at this
    exact eq_or_eq_neg_of_abs_eq this.symm
  have hcc : c * c = 1 := by rcases h2 with h | h <;> rw [h] <;> norm_num
  refine ⟨norm_e _, norm_e _, h0, fun z => ?_, ?_⟩
  · have h3 : (inner ℝ (e φ) z : ℝ) • e φ = (inner ℝ τ z : ℝ) • τ := by
      rw [h1, real_inner_smul_left, smul_smul, show c * inner ℝ τ z * c = c * c * inner ℝ τ z by ring, hcc, one_mul]
    rw [h3]
    exact hτ.expand z
  · rcases h2 with h | h
    · rw [h1, h, one_smul]
      exact hτ.mp
    · have h4 : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2)) volume volume :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
      have h5 := hτ.mp.comp h4
      convert h5 using 1
      ext1 p
      simp only [Function.comp_apply]
      rw [h1, h]
      module

theorem continuous_pos (φ : ℝ) : Continuous (pos 0 φ) := (continuous_id.sub continuous_const).inner continuous_const

theorem continuous_lvl (φ : ℝ) : Continuous (lvl 0 φ) := (continuous_id.sub continuous_const).inner continuous_const

/-- An open rectangle in the frame `φ` at 0. -/
def rect (φ l r c d : ℝ) : Set ℝ² := {z | pos 0 φ z ∈ Set.Ioo l r ∧ lvl 0 φ z ∈ Set.Ioo c d}

theorem isOpen_rect (φ l r c d : ℝ) : IsOpen (rect φ l r c d) :=
  (isOpen_Ioo.preimage (continuous_pos φ)).inter (isOpen_Ioo.preimage (continuous_lvl φ))

/-- **Fubini in the frame.** -/
theorem integral_rect (φ l r c d : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ z in rect φ l r c d, f (pos 0 φ z) * g (lvl 0 φ z) = (∫ t in Set.Ioo l r, f t) * ∫ t in Set.Ioo c d, g t := by
  have hF := isFrame_e φ
  have hm := (isOpen_rect φ l r c d).measurableSet
  have hFm : Continuous fun z => f (pos 0 φ z) * g (lvl 0 φ z) := (hf.comp (continuous_pos φ)).mul (hg.comp (continuous_lvl φ))
  have hp : ∀ p : ℝ × ℝ, pos 0 φ (p.1 • e φ + p.2 • e (φ + π / 2)) = p.1 := fun p => by rw [pos, sub_zero, hF.inner_left]
  have hl : ∀ p : ℝ × ℝ, lvl 0 φ (p.1 • e φ + p.2 • e (φ + π / 2)) = p.2 := fun p => by rw [lvl, sub_zero, hF.inner_right]
  have h1 : ∫ z, (rect φ l r c d).indicator (fun z => f (pos 0 φ z) * g (lvl 0 φ z)) z =
      ∫ p : ℝ × ℝ, (rect φ l r c d).indicator (fun z => f (pos 0 φ z) * g (lvl 0 φ z)) (p.1 • e φ + p.2 • e (φ + π / 2)) := by
    rw [← integral_map (μ := volume) hF.mp.measurable.aemeasurable (by rw [hF.mp.map_eq]; exact (hFm.stronglyMeasurable.indicator hm).aestronglyMeasurable),
      hF.mp.map_eq]
  have h2 : ∀ p : ℝ × ℝ, (rect φ l r c d).indicator (fun z => f (pos 0 φ z) * g (lvl 0 φ z)) (p.1 • e φ + p.2 • e (φ + π / 2)) =
      (Set.Ioo l r ×ˢ Set.Ioo c d).indicator (fun p : ℝ × ℝ => f p.1 * g p.2) p := by
    intro p
    have h3 : p.1 • e φ + p.2 • e (φ + π / 2) ∈ rect φ l r c d ↔ p ∈ Set.Ioo l r ×ˢ Set.Ioo c d := by
      rw [rect, Set.mem_ofPred_eq, hp, hl]
      rfl
    by_cases h : p ∈ Set.Ioo l r ×ˢ Set.Ioo c d
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h3.2 h), hp, hl]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h3.1 h')]
  rw [← integral_indicator hm, h1]
  simp_rw [h2]
  rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), Measure.volume_eq_prod, setIntegral_prod_mul]

end

end E99Hoop.Block.Ca
