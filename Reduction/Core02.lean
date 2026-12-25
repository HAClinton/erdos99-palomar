/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
/-
This file is cut down and adapted from a file of
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source file: Erdos99Proof/Core02.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: this file and the five other files named Core01 to Core05 and Solution in this folder are
the six Lean files of the source, changed together as follows. Converted from Lean 4.35.0-rc2 with the
module system to Lean 4.33.1 without it. Cut down to the declarations that the final theorem needs.
Module names and import lines changed. The lemmas about optimal sets that feed the end of the proof
replaced by explicit hypotheses on one finite set. Eight definitions moved to
SRC/SkeletonChain/Interface.lean. The density hypothesis c * D^2 <= n weakened to
c * D^2 <= n + 19 * D, with twelve proofs adapted. Two hypotheses removed, with two proofs replaced
and three declarations deleted. One structure renamed (EHyp to EHypR).
-/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib
public import Reduction.Core01

@[expose] public section

section FanConvexity

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

namespace Erdos99

variable {ι : Type*}

def cross3 (a b : Space3) : Space3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

variable {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)} {W : ι → ι → ℝ}
  {g : Finset ι → Space3}

end Erdos99
end

end FanConvexity

section LiftedFan

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

namespace Erdos99

def liftPt (x : Plane) : Space3 := !₂[x 0, x 1, 1]

end Erdos99
end

end LiftedFan

section Isodiametric

open scoped Real
open MeasureTheory Set

noncomputable section

namespace Erdos99

lemma lintegral_ray_le {S : Set ℝ} {a : ℝ} (ha : 0 ≤ a) (hS : ∀ r ∈ S, 0 < r → r ≤ a) :
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * S.indicator 1 r ≤ ENNReal.ofReal (a ^ 2 / 2) := by
  calc ∫⁻ r in Ioi 0, ENNReal.ofReal r * S.indicator 1 r
      ≤ ∫⁻ r in Ioi 0, (Iic a).indicator (fun r => ENNReal.ofReal r) r := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        by_cases hrS : r ∈ S
        · have : r ∈ Iic a := hS r hrS hr
          simp [hrS, this]
        · simp [hrS]
    _ = ∫⁻ r in Ioc 0 a, ENNReal.ofReal r := by
        rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Set.Iic_inter_Ioi]
    _ = ENNReal.ofReal (a ^ 2 / 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [← intervalIntegral.integral_of_le ha, integral_id]; ring_nf
        · exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hr.1.le

lemma sSup_sq_add_sSup_sq_le {S T : Set ℝ} {d : ℝ} (hd : 0 ≤ d) (hS : ∀ r ∈ S, 0 < r ∧ r ≤ d)
    (hT : ∀ r ∈ T, 0 < r ∧ r ≤ d) (hST : ∀ r ∈ S, ∀ s ∈ T, r ^ 2 + s ^ 2 ≤ d ^ 2) :
    sSup S ^ 2 + sSup T ^ 2 ≤ d ^ 2 ∧ 0 ≤ sSup S ∧ 0 ≤ sSup T := by
  have h0S : 0 ≤ sSup S := Real.sSup_nonneg fun r hr => (hS r hr).1.le
  have h0T : 0 ≤ sSup T := Real.sSup_nonneg fun r hr => (hT r hr).1.le
  have hleS : sSup S ≤ d := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, Real.sSup_empty]; exact hd
    · exact csSup_le h fun r hr => (hS r hr).2
  have hleT : sSup T ≤ d := by
    rcases T.eq_empty_or_nonempty with h | h
    · rw [h, Real.sSup_empty]; exact hd
    · exact csSup_le h fun r hr => (hT r hr).2
  refine ⟨?_, h0S, h0T⟩
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe, Real.sSup_empty]; nlinarith
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, Real.sSup_empty]; nlinarith

  have key : ∀ s ∈ T, s ^ 2 ≤ d ^ 2 - sSup S ^ 2 := by
    intro s hs
    have : sSup S ≤ √(d ^ 2 - s ^ 2) :=
      csSup_le hSne fun r hr => Real.le_sqrt_of_sq_le (by linarith [hST r hr s hs])
    have h2 := pow_le_pow_left₀ h0S this 2
    rw [Real.sq_sqrt (by nlinarith [hST _ hSne.some_mem s hs, sq_nonneg (hSne.some)])] at h2
    linarith
  have : sSup T ≤ √(d ^ 2 - sSup S ^ 2) :=
    csSup_le hTne fun s hs => Real.le_sqrt_of_sq_le (key s hs)
  have h2 := pow_le_pow_left₀ h0T this 2
  rw [Real.sq_sqrt (by nlinarith)] at h2
  linarith

theorem volume_le_of_sq_dist_le {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {d : ℝ} (hd : 0 ≤ d)
    (hdist : ∀ p ∈ A, ∀ q ∈ A, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ d ^ 2)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ A) (hlow : ∀ p ∈ A, x₀.2 ≤ p.2) :
    volume A ≤ ENNReal.ofReal (π * d ^ 2 / 4) := by
  set A' := (fun p => p + x₀) ⁻¹' A with hA'def
  have hA' : MeasurableSet A' := hA.preimage (measurable_id.add_const _)
  have hvol : volume A' = volume A := measure_preimage_add_right _ _ _
  have h0 : (0 : ℝ × ℝ) ∈ A' := by simp [A', hx₀]
  have hup : ∀ p ∈ A', 0 ≤ p.2 := fun p hp => by
    have := hlow _ hp; simp at this; linarith
  have hd' : ∀ p ∈ A', ∀ q ∈ A', (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ d ^ 2 := by
    intro p hp q hq
    have := hdist _ hp _ hq
    simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] at this
    exact this

  set P : ℝ → ℝ → ℝ × ℝ := fun r θ => (r * Real.cos θ, r * Real.sin θ) with hP
  set F : ℝ → ENNReal := fun θ =>
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * {r | P r θ ∈ A'}.indicator 1 r with hF
  have hmeas : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * A'.indicator 1 (P q.1 q.2)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact (measurable_one.indicator hA').comp (by fun_prop)
  have hpolar : volume A' = ∫⁻ θ in Ioo (-π) π, F θ := by
    classical
    rw [← lintegral_indicator_one hA', ← lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ ?_]
    · rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun θ => lintegral_congr fun r => ?_
        simp only [_root_.polarCoord_symm_apply, smul_eq_mul, P, Set.indicator, Set.mem_setOf_eq,
          Pi.one_apply]
      · exact hmeas.aemeasurable.congr
          (Filter.Eventually.of_forall fun q => by
            simp only [Function.uncurry, _root_.polarCoord_symm_apply, smul_eq_mul, P])
    · exact hmeas.aemeasurable.congr (Filter.Eventually.of_forall fun q => by
        simp only [_root_.polarCoord_symm_apply, smul_eq_mul, P])

  have hray : ∀ θ r, P r θ ∈ A' → 0 < r → r ≤ d := by
    intro θ r hr hr0
    have := hd' _ hr _ h0
    simp only [P, Prod.fst_zero, Prod.snd_zero, sub_zero] at this
    have e : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [e] at this
    exact (pow_le_pow_iff_left₀ hr0.le hd two_ne_zero).1 this

  have hneg : ∀ θ ∈ Ioo (-π) 0, F θ = 0 := by
    intro θ hθ
    have hs : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
    refine setLIntegral_eq_zero_iff' measurableSet_Ioi ?_ |>.2 ?_
    · exact (ENNReal.measurable_ofReal.mul ((measurable_one.indicator hA').comp
        (by fun_prop))).aemeasurable
    · refine Filter.Eventually.of_forall fun r hr => ?_
      have : P r θ ∉ A' := fun h => by
        have := hup _ h; simp only [P] at this; nlinarith [mem_Ioi.1 hr]
      simp [Set.indicator, this]

  have hpair : ∀ θ, F θ + F (θ + π / 2) ≤ ENNReal.ofReal (d ^ 2 / 2) := by
    intro θ
    set S := {r | P r θ ∈ A'} ∩ Ioi 0
    set T := {r | P r (θ + π / 2) ∈ A'} ∩ Ioi 0
    obtain ⟨hsum, h0S, h0T⟩ := sSup_sq_add_sSup_sq_le (S := S) (T := T) hd
      (fun r hr => ⟨hr.2, hray θ r hr.1 hr.2⟩)
      (fun r hr => ⟨hr.2, hray _ r hr.1 hr.2⟩) (by
        intro r hr s hs
        have := hd' _ hr.1 _ hs.1
        simp only [P, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this
        nlinarith [Real.sin_sq_add_cos_sq θ])
    have b1 : F θ ≤ ENNReal.ofReal (sSup S ^ 2 / 2) := lintegral_ray_le h0S fun r hr hr0 =>
      le_csSup ⟨d, fun x hx => hray θ x hx.1 hx.2⟩ ⟨hr, hr0⟩
    have b2 : F (θ + π / 2) ≤ ENNReal.ofReal (sSup T ^ 2 / 2) :=
      lintegral_ray_le h0T fun r hr hr0 =>
        le_csSup ⟨d, fun x hx => hray _ x hx.1 hx.2⟩ ⟨hr, hr0⟩
    calc F θ + F (θ + π / 2) ≤ ENNReal.ofReal (sSup S ^ 2 / 2) + ENNReal.ofReal (sSup T ^ 2 / 2) :=
          add_le_add b1 b2
      _ = ENNReal.ofReal (sSup S ^ 2 / 2 + sSup T ^ 2 / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (d ^ 2 / 2) := ENNReal.ofReal_le_ofReal (by linarith)

  rw [← hvol, hpolar]
  have hsplit : Ioo (-π) π = Ioo (-π) 0 ∪ (Ico 0 (π / 2) ∪ Ico (π / 2) π) := by
    ext θ; simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : θ < 0
      · left; exact ⟨h1, h⟩
      · right; by_cases h' : θ < π / 2
        · left; exact ⟨le_of_not_gt h, h'⟩
        · right; exact ⟨le_of_not_gt h', h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Real.pi_pos]
  have hshift : ∫⁻ θ in Ico (π / 2) π, F θ = ∫⁻ θ in Ico 0 (π / 2), F (θ + π / 2) := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self (μ := volume) _ (π / 2)]
    refine lintegral_congr fun θ => ?_
    by_cases h : θ ∈ Ico 0 (π / 2)
    · have h' : θ + π / 2 ∈ Ico (π / 2) π := by
        obtain ⟨h1, h2⟩ := h; constructor <;> linarith
      simp [Set.indicator, h, h']
    · have h' : θ + π / 2 ∉ Ico (π / 2) π := by
        intro ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩
      simp [Set.indicator, h, h']
  calc ∫⁻ θ in Ioo (-π) π, F θ
      ≤ (∫⁻ θ in Ioo (-π) 0, F θ) + ((∫⁻ θ in Ico 0 (π / 2), F θ) +
          ∫⁻ θ in Ico (π / 2) π, F θ) := by
        rw [hsplit]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ = (∫⁻ θ in Ico 0 (π / 2), F θ) + ∫⁻ θ in Ico 0 (π / 2), F (θ + π / 2) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo hneg, lintegral_zero, zero_add, hshift]
    _ ≤ ∫⁻ θ in Ico 0 (π / 2), (F θ + F (θ + π / 2)) := le_lintegral_add _ _
    _ ≤ ∫⁻ θ in Ico 0 (π / 2), ENNReal.ofReal (d ^ 2 / 2) := lintegral_mono fun θ => hpair θ
    _ = ENNReal.ofReal (π * d ^ 2 / 4) := by
        rw [setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

end Erdos99

namespace Erdos99

theorem volume_le_of_isCompact {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) {d : ℝ}
    (hd : 0 ≤ d) (hdist : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ d) :
    volume K ≤ ENNReal.ofReal (π * d ^ 2 / 4) := by
  set e : Plane → ℝ × ℝ := fun p => (p 0, p 1) with he
  have hpres : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))
  have hcont : Continuous e := by fun_prop
  have hinj : Function.Injective e := fun p q h => by
    simp only [e, Prod.mk.injEq] at h
    ext i; fin_cases i
    · exact h.1
    · exact h.2
  set A := e '' K
  have hA : IsCompact A := hK.image hcont
  obtain ⟨x₀, hx₀, hmin⟩ := hA.exists_isMinOn (hne.image e) continuous_snd.continuousOn
  have hpre : e ⁻¹' A = K := hinj.preimage_image K
  rw [← hpre, hpres.measure_preimage hA.isClosed.measurableSet.nullMeasurableSet]
  refine volume_le_of_sq_dist_le hA.isClosed.measurableSet hd ?_ hx₀ fun p hp => hmin hp
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  have h := dist_sq_coord p q
  have h2 := pow_le_pow_left₀ dist_nonneg (hdist p hp q hq) 2
  simp only [e]
  linarith

theorem volume_convexHull_le (X : Finset Plane) (hX : X.Nonempty) :
    volume (convexHull ℝ (X : Set Plane)) ≤ ENNReal.ofReal (π * diam X ^ 2 / 4) := by
  have hK : IsCompact (convexHull ℝ (X : Set Plane)) := X.finite_toSet.isCompact_convexHull ℝ
  refine volume_le_of_isCompact hK ((Finset.coe_nonempty.2 hX).mono (subset_convexHull ℝ _))
    Metric.diam_nonneg fun p hp q hq => ?_
  have hb : Bornology.IsBounded (X : Set Plane) := X.finite_toSet.isBounded
  have := Metric.dist_le_diam_of_mem (isBounded_convexHull.2 hb) hp hq
  rwa [convexHull_diam] at this

end Erdos99
end

end Isodiametric

section Density

open Real MeasureTheory Set

noncomputable section

namespace Erdos99
def tdot (θ : ℝ) (y : ℝ × ℝ) : ℝ := cos θ * y.1 + sin θ * y.2
def nsq (y : ℝ × ℝ) : ℝ := y.1 ^ 2 + y.2 ^ 2

def capLoss (y : ℝ × ℝ) (θ : ℝ) : ℝ :=
  if √3 / 2 * nsq y < tdot θ y then 1 / 6 - nsq y ^ 2 / (8 * tdot θ y ^ 2) else 0
def capAct (y : ℝ × ℝ) (θ : ℝ) : ℝ := if √3 / 2 * nsq y < tdot θ y then 1 else 0

lemma cos_gt_iff {α x : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ π) (hx1 : -π ≤ x) (hx2 : x ≤ π) :
    cos α < cos x ↔ x ∈ Ioo (-α) α := by
  have key : ∀ y, 0 ≤ y → y ≤ π → (cos α < cos y ↔ y < α) := by
    intro y hy0 hyπ
    constructor
    · intro h; by_contra hc; push_neg at hc
      rcases hc.lt_or_eq with hc | rfl
      · exact absurd h (not_lt.2 (cos_lt_cos_of_nonneg_of_le_pi hα0 hyπ hc).le)
      · exact lt_irrefl _ h
    · intro h; exact cos_lt_cos_of_nonneg_of_le_pi hy0 hαπ h
  rcases le_total 0 x with hx | hx
  · rw [key x hx hx2]; constructor
    · intro h; exact ⟨by linarith, h⟩
    · intro h; exact h.2
  · rw [← cos_neg x, key (-x) (by linarith) (by linarith)]; constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · intro h; linarith [h.1]

lemma integral_indicator_Ioo {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ π) (F : ℝ → ℝ) :
    ∫ x in (-π)..π, (if cos α < cos x then F x else 0) = ∫ x in (-α)..α, F x := by
  have hπ := pi_pos
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∀ x ∈ Ioc (-π) π, (if cos α < cos x then F x else 0) = (Ioo (-α) α).indicator F x := by
    intro x hx
    by_cases h : cos α < cos x
    · rw [if_pos h, indicator_of_mem ((cos_gt_iff hα0 hαπ hx.1.le hx.2).1 h)]
    · rw [if_neg h, indicator_of_notMem (fun hm => h ((cos_gt_iff hα0 hαπ hx.1.le hx.2).2 hm))]
  rw [setIntegral_congr_fun measurableSet_Ioc h1, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have : Ioo (-α) α ∩ Ioc (-π) π = Ioo (-α) α := by
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]; constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, by linarith [h.1], by linarith [h.2]⟩
  rw [this, integral_Ioc_eq_integral_Ioo]

lemma cap_integral_le {c : ℝ} (hc1 : √3 / 2 ≤ c) (hc2 : c < 1) :
    ∫ x in (-π)..π, (if c < cos x then 1 / 6 - c ^ 2 / (6 * cos x ^ 2) else 0) ≤
      (2 * π - 3 * √3) / (12 * π) * ∫ x in (-π)..π, (if c < cos x then (1 : ℝ) else 0) := by
  have hπ := pi_pos
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < c := by linarith
  set α := arccos c with hαdef
  have hcα : cos α = c := cos_arccos (by linarith) hc2.le
  have hα0 : 0 < α := arccos_pos.2 hc2
  have hα6 : α ≤ π / 6 := by
    have : arccos c ≤ arccos (√3 / 2) := arccos_le_arccos hc1
    rwa [show √3 / 2 = cos (π / 6) by rw [cos_pi_div_six], arccos_cos (by positivity)
      (by linarith)] at this
  have hαπ : α ≤ π := by linarith
  have e1 := integral_indicator_Ioo hα0.le hαπ (fun x => 1 / 6 - c ^ 2 / (6 * cos x ^ 2))
  have e2 := integral_indicator_Ioo hα0.le hαπ (fun _ => (1 : ℝ))
  rw [hcα] at e1 e2
  rw [e1, e2]

  have hcos : ∀ x ∈ uIcc (-α) α, 0 < cos x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htan : ∫ x in (-α)..α, 1 / cos x ^ 2 = tan α - tan (-α) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx; exact hasDerivAt_tan (hcos x hx).ne'
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div continuousOn_const (continuous_cos.pow 2).continuousOn
      intro x hx; exact pow_ne_zero _ (hcos x hx).ne'
  have hint : ∫ x in (-α)..α, (1 / 6 - c ^ 2 / (6 * cos x ^ 2)) =
      α / 3 - c ^ 2 / 6 * (2 * tan α) := by
    have hi : IntervalIntegrable (fun x => 1 / cos x ^ 2) volume (-α) α := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div continuousOn_const (continuous_cos.pow 2).continuousOn
      intro x hx; exact pow_ne_zero _ (hcos x hx).ne'
    have : (fun x => 1 / 6 - c ^ 2 / (6 * cos x ^ 2)) =
        fun x => 1 / 6 - c ^ 2 / 6 * (1 / cos x ^ 2) := by
      ext x; field_simp
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
      intervalIntegral.integral_const_mul, htan, intervalIntegral.integral_const, tan_neg]
    simp; ring
  rw [hint, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one, sub_neg_eq_add]

  rw [hαdef, tan_arccos]
  have hs : 0 ≤ √(1 - c ^ 2) := Real.sqrt_nonneg _
  have hsin : sin (2 * α) = 2 * c * √(1 - c ^ 2) := by
    rw [sin_two_mul, hαdef, sin_arccos, cos_arccos (by linarith) hc2.le]; ring
  have hconc : 3 * √3 / π * α ≤ sin (2 * α) := by
    have hcon := strictConcaveOn_sin_Icc.concaveOn
    have ht0 : 0 ≤ 6 * α / π := by positivity
    have ht1 : 6 * α / π ≤ 1 := by rw [div_le_one hπ]; linarith
    have := hcon.2 (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, hπ.le⟩)
      (show π / 3 ∈ Icc 0 π from ⟨by positivity, by linarith⟩)
      (show 0 ≤ 1 - 6 * α / π by linarith) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_three] at this
    have e : 6 * α / π * (π / 3) = 2 * α := by field_simp; ring
    rw [e] at this
    have e2 : 3 * √3 / π * α = 6 * α / π * (√3 / 2) := by field_simp; ring
    linarith
  rw [hsin] at hconc
  rw [← hαdef]
  have e3 : c ^ 2 / 6 * (2 * (√(1 - c ^ 2) / c)) = c * √(1 - c ^ 2) / 3 := by
    field_simp; ring
  rw [e3]
  have e4 : (2 * π - 3 * √3) / (12 * π) * (α + α) = α / 3 - √3 / (2 * π) * α := by
    field_simp; ring
  rw [e4]
  have e5 : 3 * √3 / π * α = 6 * (√3 / (2 * π) * α) := by field_simp; ring
  linarith

lemma exists_polar (y : ℝ × ℝ) : ∃ φ, y.1 = √(nsq y) * cos φ ∧ y.2 = √(nsq y) * sin φ := by
  refine ⟨Complex.arg ⟨y.1, y.2⟩, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg (⟨y.1, y.2⟩ : ℂ)
    rw [Complex.norm_eq_sqrt_sq_add_sq] at this
    simpa [nsq] using this.symm
  · have := Complex.norm_mul_sin_arg (⟨y.1, y.2⟩ : ℂ)
    rw [Complex.norm_eq_sqrt_sq_add_sq] at this
    simpa [nsq] using this.symm

lemma tdot_polar {y : ℝ × ℝ} {φ R : ℝ} (h1 : y.1 = R * cos φ) (h2 : y.2 = R * sin φ)
    (θ : ℝ) : tdot θ y = R * cos (θ - φ) := by
  rw [tdot, h1, h2, cos_sub]; ring

lemma periodic_shift_integral {G : ℝ → ℝ} (hG : Function.Periodic G (2 * π)) (φ : ℝ) :
    ∫ θ in (-π)..π, G (θ - φ) = ∫ x in (-π)..π, G x := by
  rw [intervalIntegral.integral_comp_sub_right]
  have e1 : π - φ = (-π - φ) + 2 * π := by ring
  have e2 : π = -π + 2 * π := by ring
  rw [e1, hG.intervalIntegral_add_eq (-π - φ) (-π), ← e2]

lemma capLoss_integral_le {y : ℝ × ℝ} (hy : 1 ≤ nsq y) :
    ∫ θ in (-π)..π, capLoss y θ ≤
      (2 * π - 3 * √3) / (12 * π) * ∫ θ in (-π)..π, capAct y θ := by
  obtain ⟨φ, h1, h2⟩ := exists_polar y
  set R := √(nsq y) with hR
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_sqrt.2 hy
  have hRsq : nsq y = R ^ 2 := by rw [hR, Real.sq_sqrt (by linarith)]
  clear_value R
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ge : √3 / 2 ≤ √3 / 2 * R := by nlinarith
  have hcond : ∀ θ, (√3 / 2 * nsq y < tdot θ y ↔ √3 / 2 * R < cos (θ - φ)) := by
    intro θ
    rw [tdot_polar h1 h2, hRsq]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  by_cases hc : 1 ≤ √3 / 2 * R
  · have hz : ∀ θ, ¬ (√3 / 2 * nsq y < tdot θ y) := by
      intro θ h; rw [hcond] at h; linarith [cos_le_one (θ - φ)]
    simp [capLoss, capAct, hz]
  push_neg at hc
  set c := √3 / 2 * R with hcdef
  set G : ℝ → ℝ := fun x => if c < cos x then 1 / 6 - c ^ 2 / (6 * cos x ^ 2) else 0
  set A : ℝ → ℝ := fun x => if c < cos x then 1 else 0
  have hL : ∀ θ, capLoss y θ = G (θ - φ) := by
    intro θ
    simp only [capLoss, G]
    by_cases h : c < cos (θ - φ)
    · rw [if_pos ((hcond θ).2 h), if_pos h, tdot_polar h1 h2, hRsq, hcdef]
      have hcos : 0 < cos (θ - φ) := by linarith
      field_simp
      rw [h33]; ring
    · rw [if_neg (fun h' => h ((hcond θ).1 h')), if_neg h]
  have hA : ∀ θ, capAct y θ = A (θ - φ) := by
    intro θ
    simp only [capAct, A]
    by_cases h : c < cos (θ - φ)
    · rw [if_pos ((hcond θ).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((hcond θ).1 h')), if_neg h]
  have hGp : Function.Periodic G (2 * π) := fun x => by simp only [G, cos_add_two_pi]
  have hAp : Function.Periodic A (2 * π) := fun x => by simp only [A, cos_add_two_pi]
  simp_rw [hL, hA]
  rw [periodic_shift_integral hGp, periodic_shift_integral hAp]
  exact cap_integral_le h3ge hc

lemma act_unique {y1 y2 : ℝ × ℝ} {θ : ℝ} (hn1 : 1 ≤ nsq y1) (hn2 : 1 ≤ nsq y2)
    (h12 : 1 ≤ nsq (y1 - y2)) (ha1 : √3 / 2 * nsq y1 < tdot θ y1)
    (ha2 : √3 / 2 * nsq y2 < tdot θ y2) : False := by
  have hs : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := sin_sq_add_cos_sq θ
  have m1 := mul_lt_mul_of_pos_left ha1 hs
  have m2 := mul_lt_mul_of_pos_left ha2 hs
  have hsq := add_nonneg (sq_nonneg (3 * cos θ - √3 * (y1.1 + y2.1)))
    (sq_nonneg (3 * sin θ - √3 * (y1.2 + y2.2)))
  simp only [nsq, tdot, Prod.fst_sub, Prod.snd_sub] at *
  nlinarith

lemma not_act_lt {y : ℝ × ℝ} {θ r : ℝ} (hn : 1 ≤ nsq y) (hr : 0 < r) (hr3 : r ^ 2 < 1 / 3)
    (hna : ¬ √3 / 2 * nsq y < tdot θ y) : 2 * r * tdot θ y < nsq y := by
  push_neg at hna
  have hs : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases le_or_gt (tdot θ y) 0 with ht | ht
  · nlinarith
  · have h1 : √3 * r < 1 := by nlinarith
    nlinarith

lemma capLoss_nonneg (y : ℝ × ℝ) (θ : ℝ) (hn : 1 ≤ nsq y) : 0 ≤ capLoss y θ := by
  unfold capLoss
  split_ifs with h
  · have hs : (0 : ℝ) < √3 := by positivity
    have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have ht : 0 < tdot θ y := by nlinarith
    have h2 : 3 * nsq y ^ 2 < 4 * tdot θ y ^ 2 := by
      have h0 : 0 ≤ √3 * nsq y := by nlinarith
      have := pow_lt_pow_left₀ (show √3 * nsq y < 2 * tdot θ y by linarith) h0 two_ne_zero
      nlinarith
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  · exact le_rfl

lemma capLoss_le (y : ℝ × ℝ) (θ : ℝ) : capLoss y θ ≤ 1 / 6 := by
  unfold capLoss
  split_ifs with h
  · have : 0 ≤ nsq y ^ 2 / (8 * tdot θ y ^ 2) := by positivity
    linarith
  · norm_num

lemma measurable_capLoss (y : ℝ × ℝ) : Measurable (capLoss y) := by
  unfold capLoss tdot
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
    measurable_const

lemma measurable_capAct (y : ℝ × ℝ) : Measurable (capAct y) := by
  unfold capAct tdot
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
    measurable_const

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_iff).2 ?_
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by simpa using hM x

lemma ray_ge {S : Set ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hS : Ioo 0 ρ ⊆ S) :
    ENNReal.ofReal (ρ ^ 2 / 2) ≤ ∫⁻ r in Ioi 0, ENNReal.ofReal r * S.indicator 1 r := by
  calc ENNReal.ofReal (ρ ^ 2 / 2) = ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ, integral_id]
          ring_nf
        · exact (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hr.1.le
    _ = ∫⁻ r in Ioi 0, (Ioo 0 ρ).indicator (fun r => ENNReal.ofReal r) r := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.2 Ioo_subset_Ioi_self]
    _ ≤ _ := by
        refine lintegral_mono fun r => ?_
        by_cases hr : r ∈ Ioo 0 ρ
        · simp [hr, hS hr]
        · simp [hr]

def cellSet (Y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | nsq z < 1 / 3 ∧ ∀ y ∈ Y, 2 * (z.1 * y.1 + z.2 * y.2) < nsq y}

lemma mem_cellSet_ray (Y : Finset (ℝ × ℝ)) (r θ : ℝ) :
    (r * cos θ, r * sin θ) ∈ cellSet Y ↔ r ^ 2 < 1 / 3 ∧ ∀ y ∈ Y, 2 * r * tdot θ y < nsq y := by
  have e1 : nsq (r * cos θ, r * sin θ) = r ^ 2 := by
    simp only [nsq]; nlinarith [sin_sq_add_cos_sq θ]
  have e2 : ∀ y : ℝ × ℝ, 2 * ((r * cos θ, r * sin θ).1 * y.1 + (r * cos θ, r * sin θ).2 * y.2) =
      2 * r * tdot θ y := fun y => by simp only [tdot]; ring
  simp only [cellSet, mem_setOf_eq, e1, e2]

section
variable {Y : Finset (ℝ × ℝ)} (hY1 : ∀ y ∈ Y, 1 ≤ nsq y)
  (hY2 : ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 → 1 ≤ nsq (y1 - y2))
include hY1 hY2

lemma not_act_of_act {y y' : ℝ × ℝ} {θ : ℝ} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y' ≠ y)
    (ha : √3 / 2 * nsq y < tdot θ y) : ¬ √3 / 2 * nsq y' < tdot θ y' := fun ha' =>
  act_unique (hY1 y' hy') (hY1 y hy) (hY2 y' hy' y hy hne) ha' ha

lemma exists_rho (θ : ℝ) : ∃ ρ, 0 ≤ ρ ∧ Ioo 0 ρ ⊆ {r | (r * cos θ, r * sin θ) ∈ cellSet Y} ∧
    ρ ^ 2 / 2 = 1 / 6 - ∑ y ∈ Y, capLoss y θ := by
  have hs : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases h : ∃ y ∈ Y, √3 / 2 * nsq y < tdot θ y
  · obtain ⟨y, hy, ha⟩ := h
    have hn := hY1 y hy
    have ht : 0 < tdot θ y := by nlinarith
    have hlt : √3 * nsq y < 2 * tdot θ y := by linarith
    have hsum : ∑ y' ∈ Y, capLoss y' θ = capLoss y θ := by
      refine Finset.sum_eq_single_of_mem y hy fun y' hy' hne => ?_
      simp only [capLoss, if_neg (not_act_of_act hY1 hY2 hy hy' hne ha)]
    refine ⟨nsq y / (2 * tdot θ y), by positivity, ?_, ?_⟩
    · intro r hr
      obtain ⟨hr0, hr1⟩ := hr
      rw [lt_div_iff₀ (by positivity)] at hr1
      have hr3 : r ^ 2 < 1 / 3 := by
        have : √3 * r < 1 := by nlinarith
        nlinarith
      refine (mem_cellSet_ray Y r θ).2 ⟨hr3, fun y' hy' => ?_⟩
      by_cases hne : y' = y
      · subst hne; linarith
      · exact not_act_lt (hY1 y' hy') hr0 hr3 (not_act_of_act hY1 hY2 hy hy' hne ha)
    · rw [hsum, capLoss, if_pos ha]
      field_simp
      ring
  · push_neg at h
    have hsum : ∑ y' ∈ Y, capLoss y' θ = 0 :=
      Finset.sum_eq_zero fun y' hy' => by simp only [capLoss, if_neg (not_lt.2 (h y' hy'))]
    refine ⟨1 / √3, by positivity, ?_, ?_⟩
    · intro r hr
      obtain ⟨hr0, hr1⟩ := hr
      rw [lt_div_iff₀ hs] at hr1
      have hr3 : r ^ 2 < 1 / 3 := by nlinarith
      exact (mem_cellSet_ray Y r θ).2 ⟨hr3, fun y' hy' =>
        not_act_lt (hY1 y' hy') hr0 hr3 (not_lt.2 (h y' hy'))⟩
    · rw [hsum, div_pow, h33]; ring

lemma sum_capAct_le (θ : ℝ) : ∑ y ∈ Y, capAct y θ ≤ 1 := by
  by_cases h : ∃ y ∈ Y, √3 / 2 * nsq y < tdot θ y
  · obtain ⟨y, hy, ha⟩ := h
    rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => by
      simp only [capAct, if_neg (not_act_of_act hY1 hY2 hy hy' hne ha)]]
    simp only [capAct, if_pos ha, le_refl]
  · push_neg at h
    rw [Finset.sum_eq_zero fun y' hy' => by simp only [capAct, if_neg (not_lt.2 (h y' hy'))]]
    norm_num

end

theorem volume_cellSet_ge {Y : Finset (ℝ × ℝ)} (hY1 : ∀ y ∈ Y, 1 ≤ nsq y)
    (hY2 : ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 → 1 ≤ nsq (y1 - y2)) :
    ENNReal.ofReal (√3 / 2) ≤ volume (cellSet Y) := by
  have hπ := pi_gt_three
  have hs : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmeas : MeasurableSet (cellSet Y) := by
    have : cellSet Y = {z | nsq z < 1 / 3} ∩
        ⋂ y ∈ Y, {z : ℝ × ℝ | 2 * (z.1 * y.1 + z.2 * y.2) < nsq y} := by
      ext z; simp [cellSet]
    rw [this]
    exact (measurableSet_lt (by unfold nsq; fun_prop) measurable_const).inter
      (Finset.measurableSet_biInter Y fun y _ => measurableSet_lt (by fun_prop) measurable_const)
  set A' := cellSet Y
  set P : ℝ → ℝ → ℝ × ℝ := fun r θ => (r * Real.cos θ, r * Real.sin θ) with hP
  set F : ℝ → ENNReal := fun θ =>
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * {r | P r θ ∈ A'}.indicator 1 r with hF
  have hmeas2 : Measurable
      (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * A'.indicator 1 (P q.1 q.2)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact (measurable_one.indicator hmeas).comp (by fun_prop)
  have hpolar : volume A' = ∫⁻ θ in Ioo (-π) π, F θ := by
    classical
    rw [← lintegral_indicator_one hmeas, ← lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ ?_]
    · rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun θ => lintegral_congr fun r => ?_
        simp only [_root_.polarCoord_symm_apply, smul_eq_mul, P, Set.indicator, Set.mem_setOf_eq,
          Pi.one_apply]
      · exact hmeas2.aemeasurable.congr
          (Filter.Eventually.of_forall fun q => by
            simp only [Function.uncurry, _root_.polarCoord_symm_apply, smul_eq_mul, P])
    · exact hmeas2.aemeasurable.congr (Filter.Eventually.of_forall fun q => by
        simp only [_root_.polarCoord_symm_apply, smul_eq_mul, P])
  set h : ℝ → ℝ := fun θ => 1 / 6 - ∑ y ∈ Y, capLoss y θ with hhdef
  have hFge : ∀ θ, ENNReal.ofReal (h θ) ≤ F θ := by
    intro θ
    obtain ⟨ρ, hρ0, hS, hρ⟩ := exists_rho hY1 hY2 θ
    show ENNReal.ofReal (1 / 6 - ∑ y ∈ Y, capLoss y θ) ≤ F θ
    rw [← hρ]; exact ray_ge hρ0 hS
  have hh0 : ∀ θ, 0 ≤ h θ := by
    intro θ
    obtain ⟨ρ, hρ0, hS, hρ⟩ := exists_rho hY1 hY2 θ
    show 0 ≤ 1 / 6 - ∑ y ∈ Y, capLoss y θ
    rw [← hρ]; positivity
  have hLi : ∀ y ∈ Y, IntervalIntegrable (capLoss y) volume (-π) π := fun y hy =>
    intervalIntegrable_of_bdd (measurable_capLoss y) (1 / 6) (fun θ => by
      rw [abs_of_nonneg (capLoss_nonneg y θ (hY1 y hy))]; exact capLoss_le y θ) _ _
  have hAi : ∀ y ∈ Y, IntervalIntegrable (capAct y) volume (-π) π := fun y _ =>
    intervalIntegrable_of_bdd (measurable_capAct y) 1 (fun θ => by
      unfold capAct; split_ifs <;> norm_num) _ _
  have hSi : IntervalIntegrable (fun θ => ∑ y ∈ Y, capLoss y θ) volume (-π) π := by
    have := IntervalIntegrable.sum Y hLi
    convert this using 1 <;> first | (ext θ; simp [Finset.sum_apply]) | rfl
  have hSA : IntervalIntegrable (fun θ => ∑ y ∈ Y, capAct y θ) volume (-π) π := by
    have := IntervalIntegrable.sum Y hAi
    convert this using 1 <;> first | (ext θ; simp [Finset.sum_apply]) | rfl
  have hint : IntervalIntegrable h volume (-π) π :=
    IntervalIntegrable.sub intervalIntegrable_const hSi
  have hK : 0 ≤ (2 * π - 3 * √3) / (12 * π) := by
    apply div_nonneg _ (by positivity)
    nlinarith
  have hcalc : √3 / 2 ≤ ∫ θ in (-π)..π, h θ := by
    show √3 / 2 ≤ ∫ θ in (-π)..π, (1 / 6 - ∑ y ∈ Y, capLoss y θ)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hSi,
      intervalIntegral.integral_finsetSum hLi, intervalIntegral.integral_const]
    have h1 : ∑ y ∈ Y, ∫ θ in (-π)..π, capLoss y θ ≤
        (2 * π - 3 * √3) / (12 * π) * ∫ θ in (-π)..π, ∑ y ∈ Y, capAct y θ := by
      rw [intervalIntegral.integral_finsetSum hAi, Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => capLoss_integral_le (hY1 y hy)
    have h2 : ∫ θ in (-π)..π, ∑ y ∈ Y, capAct y θ ≤ ∫ θ in (-π)..π, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) hSA
        intervalIntegrable_const fun θ _ => sum_capAct_le hY1 hY2 θ
    rw [intervalIntegral.integral_const] at h2
    simp only [smul_eq_mul, mul_one, sub_neg_eq_add] at h2 ⊢
    have h3 := mul_le_mul_of_nonneg_left h2 hK
    have e : (2 * π - 3 * √3) / (12 * π) * (π + π) = π / 3 - √3 / 2 := by
      field_simp; ring
    rw [e] at h3
    linarith
  have hIoo : IntegrableOn h (Ioo (-π) π) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 hint
  calc ENNReal.ofReal (√3 / 2) ≤ ENNReal.ofReal (∫ θ in Ioo (-π) π, h θ) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
        exact hcalc
    _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (h θ) :=
        ofReal_integral_eq_lintegral_ofReal hIoo (Filter.Eventually.of_forall hh0)
    _ ≤ ∫⁻ θ in Ioo (-π) π, F θ := lintegral_mono hFge
    _ = volume A' := hpolar.symm

lemma measurableSet_cellSet (Y : Finset (ℝ × ℝ)) : MeasurableSet (cellSet Y) := by
  have : cellSet Y = {z | nsq z < 1 / 3} ∩
      ⋂ y ∈ Y, {z : ℝ × ℝ | 2 * (z.1 * y.1 + z.2 * y.2) < nsq y} := by
    ext z; simp [cellSet]
  rw [this]
  exact (measurableSet_lt (by unfold nsq; fun_prop) measurable_const).inter
    (Finset.measurableSet_biInter Y fun y _ => measurableSet_lt (by fun_prop) measurable_const)

def voronoiCell (X : Finset Plane) (p : Plane) : Set Plane :=
  {z | dist z p ^ 2 < 1 / 3 ∧ ∀ q ∈ X, q ≠ p → dist z p < dist z q}

def toR2 (z : Plane) : ℝ × ℝ := (z 0, z 1)

lemma nsq_toR2_sub (z p : Plane) : nsq (toR2 (z - p)) = dist z p ^ 2 := by
  rw [dist_sq_coord]; simp [nsq, toR2]

lemma measurableSet_voronoiCell (X : Finset Plane) (p : Plane) :
    MeasurableSet (voronoiCell X p) := by
  have : voronoiCell X p = {z | dist z p ^ 2 < 1 / 3} ∩
      ⋂ q ∈ X.erase p, {z : Plane | dist z p < dist z q} := by
    ext z; simp only [voronoiCell, mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun q ⟨hq, hqX⟩ => h2 q hqX hq⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun q hqX hq => h2 q ⟨hq, hqX⟩⟩
  rw [this]
  exact (measurableSet_lt (by fun_prop) measurable_const).inter
    (Finset.measurableSet_biInter _ fun q _ => measurableSet_lt (by fun_prop) (by fun_prop))

theorem volume_voronoiCell_ge {X : Finset Plane} (hX : IsSeparated X) {p : Plane} (hp : p ∈ X) :
    ENNReal.ofReal (√3 / 2) ≤ volume (voronoiCell X p) := by
  set Y := (X.erase p).image (fun q => toR2 (q - p)) with hYdef
  have hY1 : ∀ y ∈ Y, 1 ≤ nsq y := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hqp, hqX⟩ := Finset.mem_erase.1 hq
    rw [nsq_toR2_sub]
    have := hX q hqX p hp hqp
    nlinarith
  have hY2 : ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 → 1 ≤ nsq (y1 - y2) := by
    intro y1 h1 y2 h2 hne
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨q2, hq2, rfl⟩ := Finset.mem_image.1 h2
    have hq : q1 ≠ q2 := by rintro rfl; exact hne rfl
    have e : toR2 (q1 - p) - toR2 (q2 - p) = toR2 (q1 - q2) := by
      simp only [toR2, PiLp.sub_apply, Prod.mk_sub_mk]; congr 1 <;> ring
    rw [e, nsq_toR2_sub]
    have := hX q1 (Finset.mem_erase.1 hq1).2 q2 (Finset.mem_erase.1 hq2).2 hq
    nlinarith
  set g : Plane → ℝ × ℝ := fun z => toR2 (z - p) with hg
  have hgm : MeasurePreserving g volume volume :=
    ((volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))).comp
      (measurePreserving_sub_right volume p)
  have hsub : g ⁻¹' cellSet Y ⊆ voronoiCell X p := by
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    simp only [g] at h1 h2
    rw [nsq_toR2_sub] at h1
    refine ⟨h1, fun q hqX hqp => ?_⟩
    have hy : toR2 (q - p) ∈ Y := Finset.mem_image.2 ⟨q, Finset.mem_erase.2 ⟨hqp, hqX⟩, rfl⟩
    have h3 := h2 _ hy
    rw [nsq_toR2_sub] at h3
    have e1 := dist_sq_coord z p
    have e2 := dist_sq_coord z q
    have e3 := dist_sq_coord q p
    simp only [toR2, PiLp.sub_apply] at h3
    have : dist z p ^ 2 < dist z q ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg this
  calc ENNReal.ofReal (√3 / 2) ≤ volume (cellSet Y) := volume_cellSet_ge hY1 hY2
    _ = volume (g ⁻¹' cellSet Y) :=
        (hgm.measure_preimage (measurableSet_cellSet Y).nullMeasurableSet).symm
    _ ≤ volume (voronoiCell X p) := measure_mono hsub

end Erdos99
end

end Density

section Directions

open scoped BigOperators Real ComplexConjugate

noncomputable section

open Classical

namespace Erdos99

def dir6 (u : Plane) : ℂ := (toC u / (‖u‖ : ℂ)) ^ 6

lemma norm_toC (u : Plane) : ‖toC u‖ = ‖u‖ := toC.norm_map u

lemma dir6_neg (u : Plane) : dir6 (-u) = dir6 u := by
  simp only [dir6, map_neg, norm_neg, neg_div]
  exact Even.neg_pow ⟨3, rfl⟩ _

lemma norm_dir6 {u : Plane} (hu : u ≠ 0) : ‖dir6 u‖ = 1 := by
  have h : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  simp [dir6, norm_pow, h]

lemma dir6_of_norm_eq_one {u : Plane} (hu : ‖u‖ = 1) : dir6 u = (toC u) ^ 6 := by
  simp [dir6, hu]

lemma dir6_eq_of_sameDir {e f : Sym2 Plane} (h : SameDir e f) : dir6 (dv e) = dir6 (dv f) := by
  rcases h with h | h <;> rw [h]; rw [dir6_neg]

lemma sq_div_norm_add {z1 z2 : ℂ} (h1 : ‖z1‖ = 1) (h2 : ‖z2‖ = 1) (hs : z1 + z2 ≠ 0) :
    ((z1 + z2) / (‖z1 + z2‖ : ℂ)) ^ 2 = z1 * z2 := by
  have hc1 : z1 * conj z1 = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  have hc2 : z2 * conj z2 = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; simp
  have hr : ((‖z1 + z2‖ : ℝ) : ℂ) ^ 2 = (z1 + z2) * conj (z1 + z2) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hr0 : ((‖z1 + z2‖ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have : ‖z1 + z2‖ ≠ 0 := norm_ne_zero_iff.2 hs
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 this)
  rw [div_pow, div_eq_iff hr0, hr, map_add]
  linear_combination -(z1 + z2) * z2 * hc1 - (z1 + z2) * z1 * hc2

lemma dir6_add_sq {u1 u2 : Plane} (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (hs : u1 + u2 ≠ 0) :
    dir6 (u1 + u2) ^ 2 = dir6 u1 * dir6 u2 := by
  rw [dir6_of_norm_eq_one h1, dir6_of_norm_eq_one h2, dir6, map_add,
    show ‖u1 + u2‖ = ‖toC u1 + toC u2‖ by rw [← map_add, norm_toC]]
  have hs' : toC u1 + toC u2 ≠ 0 := by
    rw [← map_add]; exact (map_ne_zero_iff _ toC.injective).2 hs
  have key := sq_div_norm_add (by rwa [norm_toC]) (by rwa [norm_toC]) hs'
  rw [← pow_mul, show 6 * 2 = 2 * 6 by rfl, pow_mul, key]
  ring

def sqrtC (c : ℂ) : ℂ := c ^ ((↑(2 : ℕ) : ℂ)⁻¹)

lemma sqrtC_sq (c : ℂ) : sqrtC c ^ 2 = c := Complex.cpow_nat_inv_pow c (by norm_num)

lemma dir6_chord {u1 u2 : Plane} (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (hs : u1 + u2 ≠ 0)
    {c1 c2 : ℂ} (hc1 : ‖c1‖ = 1) (hc2 : ‖c2‖ = 1) {ρ : ℝ}
    (d1 : ‖dir6 u1 - c1‖ ≤ ρ) (d2 : ‖dir6 u2 - c2‖ ≤ ρ) :
    ‖dir6 (u1 + u2) - sqrtC (c1 * c2)‖ ≤ 2 * ρ ∨
      ‖dir6 (u1 + u2) - -sqrtC (c1 * c2)‖ ≤ 2 * ρ := by
  set z := dir6 (u1 + u2)
  set ξ := sqrtC (c1 * c2)
  have hz : ‖z‖ = 1 := norm_dir6 hs
  have hξ2 : ξ ^ 2 = c1 * c2 := sqrtC_sq _
  have hξ : ‖ξ‖ = 1 := by
    have : ‖ξ‖ ^ 2 = 1 := by rw [← norm_pow, hξ2, norm_mul, hc1, hc2, one_mul]
    have h0 := norm_nonneg ξ
    nlinarith
  have hu2 : ‖dir6 u2‖ = 1 := norm_dir6 (by rintro rfl; simp at h2)
  have hsq : ‖z ^ 2 - ξ ^ 2‖ ≤ 2 * ρ := by
    rw [dir6_add_sq h1 h2 hs, hξ2,
      show dir6 u1 * dir6 u2 - c1 * c2 = (dir6 u1 - c1) * dir6 u2 + c1 * (dir6 u2 - c2) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hu2, hc1]
    linarith
  have hfac : z ^ 2 - ξ ^ 2 = (z - ξ) * (z + ξ) := by ring
  rw [hfac, norm_mul] at hsq
  have htri : 2 ≤ ‖z - ξ‖ + ‖z + ξ‖ := by
    have := norm_sub_le (z + ξ) (z - ξ)
    rw [show z + ξ - (z - ξ) = 2 * ξ by ring, norm_mul, hξ] at this
    norm_num at this
    linarith
  have n1 := norm_nonneg (z - ξ)
  have n2 := norm_nonneg (z + ξ)
  rcases le_total ‖z - ξ‖ ‖z + ξ‖ with h | h
  · left; nlinarith
  · right; rw [sub_neg_eq_add]; nlinarith

end Erdos99
end

end Directions

section Clustering

open scoped BigOperators Real

noncomputable section

open Classical

namespace Erdos99

def defectTriples (Q : Finset Plane) : Finset (Plane × Plane × Plane) :=
  (Q ×ˢ Q ×ˢ Q).filter (fun t => dist t.1 t.2.1 = 1 ∧ dist t.2.1 t.2.2 = 1 ∧ t.1 ≠ t.2.2)

def rhombusDefect (Q : Finset Plane) : ℝ :=
  ∑ t ∈ defectTriples Q, ‖dir6 (t.1 - t.2.1) - dir6 (t.2.2 - t.2.1)‖

lemma rhombusDefect_nonneg (Q : Finset Plane) : 0 ≤ rhombusDefect Q :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

def tdir (T : Finset (Sym2 Plane)) : ℂ := if h : T.Nonempty then dir6 (dv h.choose) else 0

lemma tdir_eq {X : Finset Plane} {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X)
    {e : Sym2 Plane} (he : e ∈ T) : tdir T = dir6 (dv e) := by
  have hne : T.Nonempty := ⟨e, he⟩
  rw [tdir, dif_pos hne]
  have h2 : ∀ f ∈ T, f ∈ trackOf X e := fun f hf => (eq_trackOf_of_mem hT he) ▸ hf
  exact dir6_eq_of_sameDir (sameDir_of_mem_trackOf (h2 _ hne.choose_spec))

lemma norm_tdir {X : Finset Plane} {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X) :
    ‖tdir T‖ = 1 := by
  obtain ⟨e, he, hu⟩ := exists_rep_of_mem_tracks hT
  rw [tdir_eq hT he]
  have h1 := norm_dv_of_mem_unitEdges hu
  exact norm_dir6 (fun h => by rw [h, norm_zero] at h1; norm_num at h1)

lemma dir6_dv_mk (x y : Plane) : dir6 (dv s(x, y)) = dir6 (x - y) := by
  rcases dv_mk x y with h | h <;> rw [h]
  rw [← neg_sub, dir6_neg]

lemma norm_tdir_sub_le_defect {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {Q : Finset Plane} (hQ : Q ∈ rhombi X)
    {T T' : Finset (Sym2 Plane)} (hT : T ∈ tracks X) (hT' : T' ∈ tracks X) (hne : T ≠ T')
    (hc : Crosses T Q) (hc' : Crosses T' Q) : ‖tdir T - tdir T'‖ ≤ rhombusDefect Q := by
  obtain ⟨a, b, c, d, h⟩ := exists_rhombusData hX htri hQ
  have h1 : tdir (trackOf X s(a, b)) = dir6 (a - b) := by
    rw [tdir_eq (Finset.mem_image_of_mem _ h.rhombusEdge_ab) (mem_trackOf_self h.rhombusEdge_ab),
      dir6_dv_mk]
  have h2 : tdir (trackOf X s(b, c)) = dir6 (c - b) := by
    rw [tdir_eq (Finset.mem_image_of_mem _ h.rotate.rhombusEdge_ab)
      (mem_trackOf_self h.rotate.rhombusEdge_ab), dir6_dv_mk, ← neg_sub, dir6_neg]
  have ha : a ∈ Q := by rw [h.eq]; simp
  have hb : b ∈ Q := by rw [h.eq]; simp
  have hc0 : c ∈ Q := by rw [h.eq]; simp
  have hmem : (a, b, c) ∈ defectTriples Q :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, Finset.mem_product.2 ⟨hb, hc0⟩⟩,
      h.hab, h.hbc, h.distinct.2.1⟩
  have hle : ‖dir6 (a - b) - dir6 (c - b)‖ ≤ rhombusDefect Q := by
    have := Finset.single_le_sum (f := fun t : Plane × Plane × Plane =>
      ‖dir6 (t.1 - t.2.1) - dir6 (t.2.2 - t.2.1)‖) (fun _ _ => norm_nonneg _) hmem
    exact this
  rcases h.crosses hT hc with e1 | e1 <;> rcases h.crosses hT' hc' with e2 | e2
  · exact absurd (e1.trans e2.symm) hne
  · rw [e1, e2, h1, h2]; exact hle
  · rw [e1, e2, h1, h2, norm_sub_rev]; exact hle
  · exact absurd (e1.trans e2.symm) hne

lemma sum_card_filter_crosses {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {B : Finset (Finset Plane)} (hB : B ⊆ rhombi X) :
    ∑ T ∈ tracks X, (B.filter (Crosses T)).card = 2 * B.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [← Finset.card_filter]
  obtain ⟨T, hT, T', hT', hne, hiff⟩ := rhombus_two_tracks_of_separated hX htri (hB hR)
  have : (tracks X).filter (fun T'' => Crosses T'' R) = {T, T'} := by
    ext T''
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact (hiff T'' h1).1 h2
    · rintro (rfl | rfl)
      · exact ⟨hT, (hiff _ hT).2 (Or.inl rfl)⟩
      · exact ⟨hT', (hiff _ hT').2 (Or.inr rfl)⟩
  rw [this, Finset.card_pair hne]

def SepFam (ε : ℝ) (F : Finset (Finset (Sym2 Plane))) : Prop :=
  ∀ T1 ∈ F, ∀ T2 ∈ F, T1 ≠ T2 → 2 * ε < ‖tdir T1 - tdir T2‖

theorem track_clustering {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {K ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (hK : ∑ Q ∈ rhombi X, rhombusDefect Q ≤ K) :
    ∃ Disc ⊆ tracks X, ∃ Cs : Finset ℂ, (∀ c ∈ Cs, ‖c‖ = 1) ∧
      (Disc.card : ℝ) * (ε * L) ≤ 4 * K ∧ (Cs.card : ℝ) * L ≤ 2 * (tracks X).card ∧
      ∀ T ∈ tracks X, T ∉ Disc → L ≤ trackLength X T → ∃ c ∈ Cs, ‖tdir T - c‖ ≤ 2 * ε := by
  set bad := (rhombi X).filter (fun Q => ε < rhombusDefect Q)
  have hbad : (bad.card : ℝ) * ε ≤ K := by
    have h1 : ∑ Q ∈ bad, ε ≤ ∑ Q ∈ bad, rhombusDefect Q :=
      Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.1 hQ).2.le
    have h2 : ∑ Q ∈ bad, rhombusDefect Q ≤ ∑ Q ∈ rhombi X, rhombusDefect Q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun Q _ _ => rhombusDefect_nonneg Q)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  set Disc := (tracks X).filter (fun T => L ≤ trackLength X T ∧
    L / 2 ≤ ((bad.filter (Crosses T)).card : ℝ))
  have hDisc : (Disc.card : ℝ) * (ε * L) ≤ 4 * K := by
    have h1 : (Disc.card : ℝ) * (L / 2) ≤ ∑ T ∈ Disc, ((bad.filter (Crosses T)).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun T hT => (Finset.mem_filter.1 hT).2.2
    have h2 : ∑ T ∈ Disc, ((bad.filter (Crosses T)).card : ℝ) ≤
        ∑ T ∈ tracks X, ((bad.filter (Crosses T)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have h3 : ∑ T ∈ tracks X, ((bad.filter (Crosses T)).card : ℝ) = 2 * bad.card := by
      exact_mod_cast sum_card_filter_crosses hX htri (Finset.filter_subset _ _)
    have h4 : (Disc.card : ℝ) * (L / 2) ≤ 2 * bad.card := by linarith
    have h5 : (Disc.card : ℝ) * (ε * L) = 2 * ε * ((Disc.card : ℝ) * (L / 2)) := by ring
    rw [h5]
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * ε)
    linarith
  set Surv := (tracks X).filter (fun T => T ∉ Disc ∧ L ≤ trackLength X T)

  set Nb : Finset (Sym2 Plane) → Finset (Finset (Sym2 Plane)) := fun T =>
    (tracks X).filter (fun T' => T' ≠ T ∧ ∃ Q ∈ rhombi X, rhombusDefect Q ≤ ε ∧ Crosses T Q ∧
      Crosses T' Q)
  have hNb_close : ∀ T ∈ tracks X, ∀ T' ∈ Nb T, ‖tdir T - tdir T'‖ ≤ ε := by
    intro T hT T' hT'
    obtain ⟨hT'1, hne, Q, hQ, hdef, hc, hc'⟩ := Finset.mem_filter.1 hT'
    exact (norm_tdir_sub_le_defect hX htri hQ hT hT'1 (Ne.symm hne) hc hc').trans hdef
  have hNb_card : ∀ T ∈ Surv, L / 2 ≤ ((Nb T).card : ℝ) := by
    intro T hT
    obtain ⟨hT, hnd, hlong⟩ := Finset.mem_filter.1 hT
    have hfew : ((bad.filter (Crosses T)).card : ℝ) < L / 2 := by
      by_contra h
      push_neg at h
      exact hnd (Finset.mem_filter.2 ⟨hT, hlong, h⟩)
    set G := (rhombi X).filter (fun Q => Crosses T Q ∧ rhombusDefect Q ≤ ε)
    have hsplit : trackLength X T = (bad.filter (Crosses T)).card + G.card := by
      unfold trackLength
      rw [← Finset.card_filter_add_card_filter_not (fun Q => ε < rhombusDefect Q)]
      congr 1
      · congr 1; ext Q; simp only [bad, Finset.mem_filter]; tauto
      · congr 1; ext Q; simp only [G, Finset.mem_filter, not_lt]; tauto
    have hG : L / 2 < (G.card : ℝ) := by
      have : (trackLength X T : ℝ) = (bad.filter (Crosses T)).card + G.card := by
        exact_mod_cast hsplit
      linarith
    have hGN : G.card ≤ (Nb T).card := by
      refine Finset.card_le_card_of_forall_subsingleton
        (fun Q T' => Crosses T' Q ∧ T' ≠ T) ?_ ?_
      · intro Q hQ
        obtain ⟨hQ, hc, hdef⟩ := Finset.mem_filter.1 hQ
        obtain ⟨T1, hT1, T2, hT2, hne, hiff⟩ := rhombus_two_tracks_of_separated hX htri hQ
        rcases (hiff T hT).1 hc with rfl | rfl
        · have c2 := (hiff T2 hT2).2 (Or.inr rfl)
          exact ⟨T2, Finset.mem_filter.2 ⟨hT2, Ne.symm hne, Q, hQ, hdef, hc, c2⟩, c2, Ne.symm hne⟩
        · have c1 := (hiff T1 hT1).2 (Or.inl rfl)
          exact ⟨T1, Finset.mem_filter.2 ⟨hT1, hne, Q, hQ, hdef, hc, c1⟩, c1, hne⟩
      · intro T' hT' Q1 hQ1 Q2 hQ2
        have hT'1 := (Finset.mem_filter.1 hT').1
        have hsub := tracks_cross_at_most_once_of_separated hX htri hT hT'1
          (Ne.symm hQ1.2.2)
        have m1 : Q1 ∈ (rhombi X).filter (fun R => Crosses T R ∧ Crosses T' R) :=
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hQ1.1).1,
            (Finset.mem_filter.1 hQ1.1).2.1, hQ1.2.1⟩
        have m2 : Q2 ∈ (rhombi X).filter (fun R => Crosses T R ∧ Crosses T' R) :=
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hQ2.1).1,
            (Finset.mem_filter.1 hQ2.1).2.1, hQ2.2.1⟩
        exact Finset.card_le_one.1 hsub _ m1 _ m2
    have : (G.card : ℝ) ≤ (Nb T).card := by exact_mod_cast hGN
    linarith

  set Sep := Surv.powerset.filter (SepFam ε)
  have hSep : Sep.Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp [SepFam]⟩⟩
  obtain ⟨F, hF, hFmax⟩ := Sep.exists_max_image Finset.card hSep
  obtain ⟨hFsub, hFsep⟩ := Finset.mem_filter.1 hF
  unfold SepFam at hFsep
  rw [Finset.mem_powerset] at hFsub
  have hcover : ∀ T ∈ Surv, ∃ T0 ∈ F, ‖tdir T - tdir T0‖ ≤ 2 * ε := by
    intro T hT
    by_contra hno
    push_neg at hno
    have hTF : T ∉ F := fun h => by have := hno T h; rw [sub_self, norm_zero] at this; linarith
    have hins : insert T F ∈ Sep := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hT hFsub), ?_⟩
      unfold SepFam
      intro T1 hT1 T2 hT2 hne
      rw [Finset.mem_insert] at hT1 hT2
      rcases hT1 with rfl | hT1 <;> rcases hT2 with rfl | hT2
      · exact absurd rfl hne
      · exact hno T2 hT2
      · rw [norm_sub_rev]; exact hno T1 hT1
      · exact hFsep T1 hT1 T2 hT2 hne
    have := hFmax _ hins
    rw [Finset.card_insert_of_notMem hTF] at this
    omega
  have hdisj : (F : Set (Finset (Sym2 Plane))).PairwiseDisjoint Nb := by
    intro T1 hT1 T2 hT2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T' h1 h2
    have hT1t := (Finset.mem_filter.1 (hFsub hT1)).1
    have hT2t := (Finset.mem_filter.1 (hFsub hT2)).1
    have a1 := hNb_close T1 hT1t T' h1
    have a2 := hNb_close T2 hT2t T' h2
    have := hFsep T1 hT1 T2 hT2 hne
    have := norm_sub_le_norm_sub_add_norm_sub (tdir T1) (tdir T') (tdir T2)
    rw [norm_sub_rev (tdir T') (tdir T2)] at this
    linarith
  have hFcard : (F.card : ℝ) * L ≤ 2 * (tracks X).card := by
    have h1 : (F.card : ℝ) * (L / 2) ≤ ∑ T ∈ F, ((Nb T).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun T hT => hNb_card T (hFsub hT)
    have h2 : ∑ T ∈ F, (Nb T).card = (F.biUnion Nb).card := (Finset.card_biUnion hdisj).symm
    have h3 : (F.biUnion Nb).card ≤ (tracks X).card :=
      Finset.card_le_card (Finset.biUnion_subset.2 fun T _ => Finset.filter_subset _ _)
    have h4 : ∑ T ∈ F, ((Nb T).card : ℝ) ≤ (tracks X).card := by
      have : ∑ T ∈ F, (Nb T).card ≤ (tracks X).card := h2 ▸ h3
      exact_mod_cast this
    linarith
  refine ⟨Disc, Finset.filter_subset _ _, F.image tdir, ?_, hDisc, ?_, ?_⟩
  · intro c hc
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hc
    exact norm_tdir (Finset.mem_filter.1 (hFsub hT)).1
  · have : ((F.image tdir).card : ℝ) ≤ F.card := by exact_mod_cast Finset.card_image_le
    nlinarith
  · intro T hT hnd hlong
    obtain ⟨T0, hT0, hclose⟩ := hcover T (Finset.mem_filter.2 ⟨hT, hnd, hlong⟩)
    exact ⟨tdir T0, Finset.mem_image_of_mem _ hT0, hclose⟩

end Erdos99
end

end Clustering

section RhombusArea

open scoped BigOperators Real
open MeasureTheory Set

noncomputable section

open Classical

namespace Erdos99

def cr (u w : Plane) : ℝ := u 0 * w 1 - u 1 * w 0

def paraOpen (a u w : Plane) : Set Plane :=
  {z | ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ z = a + s • u + t • w}

def paraClosed (a u w : Plane) : Set Plane :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ z = a + s • u + t • w}

lemma cr_coords (a u w : Plane) (s t : ℝ) :
    cr (a + s • u + t • w - a) w = s * cr u w ∧ cr u (a + s • u + t • w - a) = t * cr u w := by
  simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

lemma eq_of_cr {a u w z : Plane} (h : cr u w ≠ 0) :
    z = a + (cr (z - a) w / cr u w) • u + (cr u (z - a) / cr u w) • w := by
  have k0 : (z - a) 0 * cr u w = cr (z - a) w * u 0 + cr u (z - a) * w 0 := by
    simp only [cr, PiLp.sub_apply]; ring
  have k1 : (z - a) 1 * cr u w = cr (z - a) w * u 1 + cr u (z - a) * w 1 := by
    simp only [cr, PiLp.sub_apply]; ring
  simp only [PiLp.sub_apply] at k0 k1
  rw [plane_ext_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · field_simp; linear_combination k0
  · field_simp; linear_combination k1

lemma paraOpen_eq {a u w : Plane} (h : cr u w ≠ 0) :
    paraOpen a u w = {z | 0 < cr (z - a) w / cr u w ∧ cr (z - a) w / cr u w < 1 ∧
      0 < cr u (z - a) / cr u w ∧ cr u (z - a) / cr u w < 1} := by
  ext z
  constructor
  · rintro ⟨s, t, h1, h2, h3, h4, rfl⟩
    obtain ⟨e1, e2⟩ := cr_coords a u w s t
    simp only [mem_setOf_eq, e1, e2, mul_div_cancel_right₀ _ h]
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨_, _, h1, h2, h3, h4, eq_of_cr h⟩

lemma paraClosed_eq {a u w : Plane} (h : cr u w ≠ 0) :
    paraClosed a u w = {z | 0 ≤ cr (z - a) w / cr u w ∧ cr (z - a) w / cr u w ≤ 1 ∧
      0 ≤ cr u (z - a) / cr u w ∧ cr u (z - a) / cr u w ≤ 1} := by
  ext z
  constructor
  · rintro ⟨s, t, h1, h2, h3, h4, rfl⟩
    obtain ⟨e1, e2⟩ := cr_coords a u w s t
    simp only [mem_setOf_eq, e1, e2, mul_div_cancel_right₀ _ h]
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨_, _, h1, h2, h3, h4, eq_of_cr h⟩

lemma continuous_cr_left (a w : Plane) : Continuous fun z : Plane => cr (z - a) w := by
  unfold cr; fun_prop

lemma continuous_cr_right (a u : Plane) : Continuous fun z : Plane => cr u (z - a) := by
  unfold cr; fun_prop

lemma isOpen_paraOpen {a u w : Plane} (h : cr u w ≠ 0) : IsOpen (paraOpen a u w) := by
  rw [paraOpen_eq h]
  have c1 := (continuous_cr_left a w).div_const (cr u w)
  have c2 := (continuous_cr_right a u).div_const (cr u w)
  have k : Continuous fun _ : Plane => (0 : ℝ) := continuous_const
  have k1 : Continuous fun _ : Plane => (1 : ℝ) := continuous_const
  have := ((isOpen_lt k c1).inter (isOpen_lt c1 k1)).inter ((isOpen_lt k c2).inter (isOpen_lt c2 k1))
  convert this using 1
  ext z; simp [and_assoc]

lemma isClosed_paraClosed {a u w : Plane} (h : cr u w ≠ 0) : IsClosed (paraClosed a u w) := by
  rw [paraClosed_eq h]
  have c1 := (continuous_cr_left a w).div_const (cr u w)
  have c2 := (continuous_cr_right a u).div_const (cr u w)
  have k : Continuous fun _ : Plane => (0 : ℝ) := continuous_const
  have k1 : Continuous fun _ : Plane => (1 : ℝ) := continuous_const
  have := ((isClosed_le k c1).inter (isClosed_le c1 k1)).inter
    ((isClosed_le k c2).inter (isClosed_le c2 k1))
  convert this using 1
  ext z; simp [and_assoc]

lemma paraOpen_subset_paraClosed (a u w : Plane) : paraOpen a u w ⊆ paraClosed a u w := by
  rintro z ⟨s, t, h1, h2, h3, h4, rfl⟩
  exact ⟨s, t, h1.le, h2.le, h3.le, h4.le, rfl⟩

lemma convex_paraOpen (a u w : Plane) : Convex ℝ (paraOpen a u w) := by
  rintro _ ⟨s, t, h1, h2, h3, h4, rfl⟩ _ ⟨s', t', h1', h2', h3', h4', rfl⟩ α β hα hβ hαβ
  obtain ⟨c1, c2⟩ := convex_Ioo (0 : ℝ) 1 ⟨h1, h2⟩ ⟨h1', h2'⟩ hα hβ hαβ
  obtain ⟨c3, c4⟩ := convex_Ioo (0 : ℝ) 1 ⟨h3, h4⟩ ⟨h3', h4'⟩ hα hβ hαβ
  simp only [smul_eq_mul] at c1 c2 c3 c4
  refine ⟨α * s + β * s', α * t + β * t', c1, c2, c3, c4, ?_⟩
  rw [plane_ext_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · linear_combination (a 0) * hαβ
  · linear_combination (a 1) * hαβ

lemma paraClosed_subset_closure (a u w : Plane) : paraClosed a u w ⊆ closure (paraOpen a u w) := by
  rintro _ ⟨s, t, h1, h2, h3, h4, rfl⟩
  set f : ℝ → Plane := fun ε => a + ((1 - ε) * s + ε / 2) • u + ((1 - ε) * t + ε / 2) • w
  have hf : Continuous f := by fun_prop
  have hlim : Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (a + s • u + t • w)) := by
    have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [f] using this
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
  obtain ⟨e1, e2⟩ := hε
  exact ⟨_, _, by nlinarith, by nlinarith, by nlinarith, by nlinarith, rfl⟩

lemma add_smul_mem_segment (x v : Plane) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    x + θ • v ∈ segment ℝ x (x + v) :=
  ⟨1 - θ, θ, by linarith, h0, by ring, by module⟩

lemma coords_unique {a u w : Plane} (h : cr u w ≠ 0) {s t s' t' : ℝ}
    (he : a + s • u + t • w = a + s' • u + t' • w) : s = s' ∧ t = t' := by
  obtain ⟨e1, e2⟩ := cr_coords a u w s t
  obtain ⟨e1', e2'⟩ := cr_coords a u w s' t'
  rw [he] at e1 e2
  exact ⟨mul_right_cancel₀ h (e1.symm.trans e1'), mul_right_cancel₀ h (e2.symm.trans e2')⟩

lemma mem_sides_of_mem_paraClosed {a u w z : Plane} (hz : z ∈ paraClosed a u w)
    (hz' : z ∉ paraOpen a u w) :
    z ∈ segment ℝ a (a + u) ∨ z ∈ segment ℝ (a + u) (a + u + w) ∨
      z ∈ segment ℝ (a + w) (a + u + w) ∨ z ∈ segment ℝ a (a + w) := by
  obtain ⟨s, t, h1, h2, h3, h4, rfl⟩ := hz
  rcases h1.lt_or_eq with h1 | rfl
  · rcases h2.lt_or_eq with h2 | rfl
    · rcases h3.lt_or_eq with h3 | rfl
      · rcases h4.lt_or_eq with h4 | rfl
        · exact absurd ⟨s, t, h1, h2, h3, h4, rfl⟩ hz'
        · right; right; left
          have := add_smul_mem_segment (a + w) u h1.le h2.le
          rw [show a + w + u = a + u + w by abel] at this
          convert this using 1; module
      · left
        convert add_smul_mem_segment a u h1.le h2.le using 1; module
    · right; left
      convert add_smul_mem_segment (a + u) w h3 h4 using 1; module
  · right; right; right
    convert add_smul_mem_segment a w h3 h4 using 1; module

lemma not_mem_paraOpen_of_mem_sides {a u w z : Plane} (h : cr u w ≠ 0)
    (hz : z ∈ segment ℝ a (a + u) ∨ z ∈ segment ℝ (a + u) (a + u + w) ∨
      z ∈ segment ℝ (a + w) (a + u + w) ∨ z ∈ segment ℝ a (a + w)) :
    z ∉ paraOpen a u w := by
  rintro ⟨s, t, h1, h2, h3, h4, rfl⟩
  rcases hz with hz | hz | hz | hz <;> rw [segment_eq_image'] at hz <;>
    obtain ⟨θ, -, hθ⟩ := hz
  · have := (coords_unique h (s' := θ) (t' := 0) (hθ.symm.trans (by module))).2
    linarith
  · have := (coords_unique h (s' := 1) (t' := θ) (hθ.symm.trans (by module))).1
    linarith
  · have := (coords_unique h (s' := θ) (t' := 1) (hθ.symm.trans (by module))).2
    linarith
  · have := (coords_unique h (s' := 0) (t' := θ) (hθ.symm.trans (by module))).1
    linarith

lemma near_vertex_aux {s t u0 u1 w0 w1 : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ 1) (h3 : 0 ≤ t) (h4 : t ≤ 1)
    (hu2 : u0 ^ 2 + u1 ^ 2 = 1) (hw2 : w0 ^ 2 + w1 ^ 2 = 1)
    (ea : 1 ≤ (s * u0 + t * w0) ^ 2 + (s * u1 + t * w1) ^ 2)
    (eb : 1 ≤ ((s - 1) * u0 + t * w0) ^ 2 + ((s - 1) * u1 + t * w1) ^ 2)
    (ed : 1 ≤ (s * u0 + (t - 1) * w0) ^ 2 + (s * u1 + (t - 1) * w1) ^ 2)
    (ec : 1 ≤ ((s - 1) * u0 + (t - 1) * w0) ^ 2 + ((s - 1) * u1 + (t - 1) * w1) ^ 2) :
    False := by
  have iden : (1 - s) * (1 - t) * ((s * u0 + t * w0) ^ 2 + (s * u1 + t * w1) ^ 2) +
      s * (1 - t) * (((s - 1) * u0 + t * w0) ^ 2 + ((s - 1) * u1 + t * w1) ^ 2) +
      (1 - s) * t * ((s * u0 + (t - 1) * w0) ^ 2 + (s * u1 + (t - 1) * w1) ^ 2) +
      s * t * (((s - 1) * u0 + (t - 1) * w0) ^ 2 + ((s - 1) * u1 + (t - 1) * w1) ^ 2) =
      s * (1 - s) + t * (1 - t) := by
    linear_combination (s * (1 - s)) * hu2 + (t * (1 - t)) * hw2
  have k1 := mul_le_mul_of_nonneg_left ea
    (mul_nonneg (by linarith : 0 ≤ 1 - s) (by linarith : 0 ≤ 1 - t))
  have k2 := mul_le_mul_of_nonneg_left eb (mul_nonneg h1 (by linarith : 0 ≤ 1 - t))
  have k3 := mul_le_mul_of_nonneg_left ed (mul_nonneg (by linarith : 0 ≤ 1 - s) h3)
  have k4 := mul_le_mul_of_nonneg_left ec (mul_nonneg h1 h3)
  nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg (t - 1 / 2)]

lemma exists_near_vertex {a u w z : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hz : z ∈ paraClosed a u w) :
    dist z a < 1 ∨ dist z (a + u) < 1 ∨ dist z (a + w) < 1 ∨ dist z (a + u + w) < 1 := by
  obtain ⟨s, t, h1, h2, h3, h4, rfl⟩ := hz
  by_contra hc
  push_neg at hc
  obtain ⟨da, db, dd, dc⟩ := hc
  have sq : ∀ x : Plane, 1 ≤ dist (a + s • u + t • w) x → 1 ≤ dist (a + s • u + t • w) x ^ 2 :=
    fun x hx => by nlinarith
  have ea := sq _ da; have eb := sq _ db; have ed := sq _ dd; have ec := sq _ dc
  have hu2 := norm_sq_coord u; have hw2 := norm_sq_coord w
  rw [hu] at hu2; rw [hw] at hw2
  rw [dist_sq_coord] at ea eb ed ec
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ea eb ed ec
  exact near_vertex_aux (u0 := u 0) (u1 := u 1) (w0 := w 0) (w1 := w 1) h1 h2 h3 h4
    (by linarith) (by linarith) (ea.trans_eq (by ring))
    (eb.trans_eq (by ring)) (ed.trans_eq (by ring)) (ec.trans_eq (by ring))

lemma paraClosed_subset_convexHull (a u w : Plane) :
    paraClosed a u w ⊆ convexHull ℝ {a, a + u, a + w, a + u + w} := by
  rintro _ ⟨s, t, h1, h2, h3, h4, rfl⟩
  have hc := convex_convexHull ℝ ({a, a + u, a + w, a + u + w} : Set Plane)
  have m : ∀ x ∈ ({a, a + u, a + w, a + u + w} : Set Plane),
      x ∈ convexHull ℝ ({a, a + u, a + w, a + u + w} : Set Plane) :=
    fun x hx => subset_convexHull ℝ _ hx
  have p1 := hc (m a (by simp)) (m (a + u) (by simp)) (by linarith : 0 ≤ 1 - s) h1
    (by ring : 1 - s + s = 1)
  have p2 := hc (m (a + w) (by simp)) (m (a + u + w) (by simp)) (by linarith : 0 ≤ 1 - s) h1
    (by ring : 1 - s + s = 1)
  have p3 := hc p1 p2 (by linarith : 0 ≤ 1 - t) h3 (by ring : 1 - t + t = 1)
  convert p3 using 1
  module

lemma volume_paraOpen (a u w : Plane) :
    volume (paraOpen a u w) = ENNReal.ofReal |cr u w| := by
  let M : Plane →L[ℝ] Plane :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight u +
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight w
  have hM : ∀ t : Plane, M t = t 0 • u + t 1 • w := fun t => rfl
  set S0 : Set Plane := {t | 0 < t 0 ∧ t 0 < 1 ∧ 0 < t 1 ∧ t 1 < 1}
  have hS : paraOpen a u w = (fun x => a + x) '' (M '' S0) := by
    ext z; constructor
    · rintro ⟨s, t, h1, h2, h3, h4, rfl⟩
      refine ⟨s • u + t • w, ⟨!₂[s, t], ⟨by simpa using h1, by simpa using h2, by simpa using h3,
        by simpa using h4⟩, ?_⟩, by simp [add_assoc]⟩
      rw [hM]; simp
    · rintro ⟨_, ⟨t, ⟨h1, h2, h3, h4⟩, rfl⟩, rfl⟩
      exact ⟨t 0, t 1, h1, h2, h3, h4, by rw [hM, add_assoc]⟩
  have hS0 : volume S0 = 1 := by
    have : S0 = (WithLp.ofLp) ⁻¹' (Set.pi univ fun _ => Ioo (0:ℝ) 1) := by
      ext t; simp [S0, Fin.forall_fin_two, and_assoc]
    rw [this, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
    simp
  have hdet : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = cr u w := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hM, cr]
    ring
  rw [hS, image_add_left, measure_preimage_add, Measure.addHaar_image_continuousLinearMap, hS0,
    mul_one, hdet]

lemma unit_seg_inter {X : Finset Plane} (hX : IsSeparated X) {p q v w y : Plane}
    (hp : p ∈ X) (hq : q ∈ X) (hv : v ∈ X) (hw : w ∈ X) (hpq : dist p q = 1)
    (hvw : dist v w = 1) (hne : s(p, q) ≠ s(v, w)) (hy : y ∈ segment ℝ p q)
    (hy' : y ∈ segment ℝ v w) : y = p ∨ y = q := by
  have hXC : ∀ x ∈ X.image toC, ∀ y ∈ X.image toC, x ≠ y → 1 ≤ dist x y := by
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [dist_toC]; exact hX x hx y hy (fun h => hne (h ▸ rfl))
  have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hXC
  have he : s(toC p, toC q) ∈ EstablishedExternalResults.unitPairs (X.image toC) :=
    EstablishedExternalResults.mem_unitPairs.2 ⟨Finset.mem_image_of_mem _ hp,
      Finset.mem_image_of_mem _ hq, by rw [dist_toC]; exact hpq⟩
  have he' : s(toC v, toC w) ∈ EstablishedExternalResults.unitPairs (X.image toC) :=
    EstablishedExternalResults.mem_unitPairs.2 ⟨Finset.mem_image_of_mem _ hv,
      Finset.mem_image_of_mem _ hw, by rw [dist_toC]; exact hvw⟩
  have hne' : s(toC p, toC q) ≠ s(toC v, toC w) := by
    intro h; apply hne
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [toC.injective h1, toC.injective h2]
    · rw [toC.injective h1, toC.injective h2, Sym2.eq_swap]
  have hy1 : toC y ∈ EstablishedExternalResults.edgeSeg s(toC p, toC q) := by
    have h := image_segment ℝ (toC.toLinearEquiv.toLinearMap.toAffineMap) p q
    simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv] at h
    rw [EstablishedExternalResults.edgeSeg_mk, ← h]; exact Set.mem_image_of_mem _ hy
  have hy2 : toC y ∈ EstablishedExternalResults.edgeSeg s(toC v, toC w) := by
    have h := image_segment ℝ (toC.toLinearEquiv.toLinearMap.toAffineMap) v w
    simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv] at h
    rw [EstablishedExternalResults.edgeSeg_mk, ← h]; exact Set.mem_image_of_mem _ hy'
  rcases Sym2.mem_iff.1 (hP.inter _ he _ he' hne' _ hy1 hy2) with h | h
  · exact Or.inl (toC.injective h)
  · exact Or.inr (toC.injective h)

lemma rhombus_rep {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {Q : Finset Plane} (hQ : Q ∈ rhombi X) :
    ∃ a u w : Plane, Q = {a, a + u, a + w, a + u + w} ∧ ‖u‖ = 1 ∧ ‖w‖ = 1 ∧
      |inner ℝ u w| < 1 / 2 := by
  have hQ' := hQ
  obtain ⟨hP, a, b, c, d, rfl, hab, hbc, hcd, hda⟩ := Finset.mem_filter.1 hQ
  obtain ⟨-, hac, -, -, hbd, -⟩ := distinct_of_card_four (Finset.mem_powersetCard.1 hP).2
  obtain ⟨d1, d2⟩ := rhombus_diagonals_gt_one hX htri hQ' hab hbc hcd hda
  have hpar := rhombus_parallelogram hac hbd hab hbc hcd hda
  refine ⟨a, b - a, d - a, ?_, ?_, ?_, ?_⟩
  · have e1 : a + (b - a) = b := by abel
    have e2 : a + (d - a) = d := by abel
    have e3 : a + (b - a) + (d - a) = c := by
      have : c = b + d - a := by rw [← hpar]; abel
      rw [this]; abel
    rw [e3, e1, e2]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rw [← dist_eq_norm, dist_comm]; exact hab
  · rw [← dist_eq_norm]; exact hda
  · have hu : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hab
    have hw : ‖d - a‖ = 1 := by rw [← dist_eq_norm]; exact hda
    have h1 : ‖(b - a) - (d - a)‖ ^ 2 > 1 := by
      rw [show (b - a) - (d - a) = b - d by abel, ← dist_eq_norm]; nlinarith
    have h2 : ‖(b - a) + (d - a)‖ ^ 2 > 1 := by
      have hc : c = b + d - a := by rw [← hpar]; abel
      rw [show (b - a) + (d - a) = c - a by rw [hc]; abel,
        ← dist_eq_norm, dist_comm]; nlinarith
    rw [norm_sub_sq_real, hu, hw] at h1
    rw [norm_add_sq_real, hu, hw] at h2
    rw [abs_lt]; constructor <;> linarith

lemma cr_sq_add_inner_sq (u w : Plane) :
    cr u w ^ 2 + inner ℝ u w ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_sq_coord, norm_sq_coord, inner_coord, cr]; ring

lemma cr_ne_zero_of_rep {u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |inner ℝ u w| < 1 / 2) : cr u w ≠ 0 := by
  intro h
  have := cr_sq_add_inner_sq u w
  rw [h, hu, hw] at this
  have h2 : inner ℝ u w ^ 2 < 1 / 4 := by
    have := sq_lt_sq' (by linarith [abs_nonneg (inner ℝ u w)]) hi
    rw [sq_abs] at this; linarith
  linarith

lemma mem_of_mem_paraClosed {X : Finset Plane} (hX : IsSeparated X) {a u w z : Plane}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hQ : ({a, a + u, a + w, a + u + w} : Finset Plane) ⊆ X)
    (hz : z ∈ X) (hzP : z ∈ paraClosed a u w) :
    z ∈ ({a, a + u, a + w, a + u + w} : Finset Plane) := by
  have mem : ∀ v ∈ ({a, a + u, a + w, a + u + w} : Finset Plane), dist z v < 1 →
      z ∈ ({a, a + u, a + w, a + u + w} : Finset Plane) := by
    intro v hv hd
    by_contra hne
    have hzv : z ≠ v := fun h => hne (h ▸ hv)
    linarith [hX z hz v (hQ hv) hzv]
  rcases exists_near_vertex hu hw hzP with h | h | h | h
  · exact mem _ (by simp) h
  · exact mem _ (by simp) h
  · exact mem _ (by simp) h
  · exact mem _ (by simp) h

def OnSides (a u w y : Plane) : Prop :=
  y ∈ segment ℝ a (a + u) ∨ y ∈ segment ℝ (a + u) (a + u + w) ∨
    y ∈ segment ℝ (a + w) (a + u + w) ∨ y ∈ segment ℝ a (a + w)

lemma vertices_mem_paraClosed {a u w v : Plane}
    (hv : v ∈ ({a, a + u, a + w, a + u + w} : Finset Plane)) : v ∈ paraClosed a u w := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, by simp⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, by simp⟩
  · exact ⟨1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by simp⟩

lemma onSides_of_mem_segment {a u w p q y : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |inner ℝ u w| < 1 / 2)
    (hp : p ∈ ({a, a + u, a + w, a + u + w} : Finset Plane))
    (hq : q ∈ ({a, a + u, a + w, a + u + w} : Finset Plane)) (hpq : dist p q = 1)
    (hy : y ∈ segment ℝ p q) : OnSides a u w y := by
  have h1 : 1 < ‖u + w‖ := by
    have := norm_add_sq_real u w
    rw [hu, hw] at this
    have : 1 < ‖u + w‖ ^ 2 := by rw [abs_lt] at hi; nlinarith
    nlinarith [norm_nonneg (u + w)]
  have h2 : 1 < ‖u - w‖ := by
    have := norm_sub_sq_real u w
    rw [hu, hw] at this
    have : 1 < ‖u - w‖ ^ 2 := by rw [abs_lt] at hi; nlinarith
    nlinarith [norm_nonneg (u - w)]
  have hd1 : dist a (a + u + w) ≠ 1 := by
    rw [dist_eq_norm, show a - (a + u + w) = -(u + w) by abel, norm_neg]; linarith
  have hd2 : dist (a + u + w) a ≠ 1 := by
    rw [dist_eq_norm, show a + u + w - a = u + w by abel]; linarith
  have hd3 : dist (a + u) (a + w) ≠ 1 := by
    rw [dist_eq_norm, show a + u - (a + w) = u - w by abel]; linarith
  have hd4 : dist (a + w) (a + u) ≠ 1 := by
    rw [dist_eq_norm, show a + w - (a + u) = -(u - w) by abel, norm_neg]; linarith
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  unfold OnSides
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    try simp only [dist_self, zero_ne_one] at hpq
  all_goals first
    | (left; exact hy)
    | (right; left; exact hy)
    | (right; right; left; exact hy)
    | (right; right; right; exact hy)
    | (left; rw [segment_symm]; exact hy)
    | (right; left; rw [segment_symm]; exact hy)
    | (right; right; left; rw [segment_symm]; exact hy)
    | (right; right; right; rw [segment_symm]; exact hy)
    | skip
  all_goals exfalso
  all_goals first | exact hd1 hpq | exact hd2 hpq | exact hd3 hpq | exact hd4 hpq

lemma exists_side_of_onSides {a u w y : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hy : OnSides a u w y) :
    ∃ v₁ ∈ ({a, a + u, a + w, a + u + w} : Finset Plane),
      ∃ v₂ ∈ ({a, a + u, a + w, a + u + w} : Finset Plane),
        dist v₁ v₂ = 1 ∧ y ∈ segment ℝ v₁ v₂ := by
  rcases hy with hy | hy | hy | hy
  · exact ⟨a, by simp, a + u, by simp, by rw [dist_eq_norm]; simp [hu], hy⟩
  · exact ⟨a + u, by simp, a + u + w, by simp, by rw [dist_eq_norm]; simp [hw], hy⟩
  · exact ⟨a + w, by simp, a + u + w, by simp,
      by rw [dist_eq_norm, show a + w - (a + u + w) = -u by abel, norm_neg, hu], hy⟩
  · exact ⟨a, by simp, a + w, by simp, by rw [dist_eq_norm]; simp [hw], hy⟩

lemma eq_of_mem_segment_of_mem_segment {p q y : Plane} (hy : y ∈ segment ℝ p q)
    (hq : q ∈ segment ℝ y p) : y = q := by
  have e1 := dist_add_dist_of_mem_segment hy
  have e2 := dist_add_dist_of_mem_segment hq
  rw [dist_comm y p] at e2
  rw [dist_comm p y] at e1
  have : dist y q = 0 := by linarith [dist_nonneg (x := y) (y := q), dist_comm q p, dist_comm p y]
  exact dist_eq_zero.1 this

lemma exists_mem_segment_diff {a u w y x : Plane} (h : cr u w ≠ 0) (hy : y ∈ paraOpen a u w)
    (hx : x ∉ paraOpen a u w) :
    ∃ y₁ ∈ segment ℝ y x, y₁ ∈ paraClosed a u w ∧ y₁ ∉ paraOpen a u w := by
  by_contra hc
  push_neg at hc
  have hsub : segment ℝ y x ⊆ paraOpen a u w ∪ (paraClosed a u w)ᶜ := by
    intro z hz
    by_cases hzc : z ∈ paraClosed a u w
    · exact Or.inl (by_contra fun h' => h' (hc z hz hzc))
    · exact Or.inr hzc
  have := (convex_segment y x).isPreconnected.subset_left_of_subset_union (isOpen_paraOpen h)
    (isClosed_paraClosed h).isOpen_compl
    (disjoint_compl_right.mono_left (paraOpen_subset_paraClosed a u w)) hsub
    ⟨y, left_mem_segment ℝ y x, hy⟩
  exact hx (this (right_mem_segment ℝ y x))

lemma unit_seg_disjoint_paraOpen {X : Finset Plane} (hX : IsSeparated X) {a u w : Plane}
    (hV : ({a, a + u, a + w, a + u + w} : Finset Plane) ⊆ X) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |inner ℝ u w| < 1 / 2) {p q : Plane} (hp : p ∈ X) (hq : q ∈ X) (hpq : dist p q = 1) :
    Disjoint (segment ℝ p q) (paraOpen a u w) := by
  have h := cr_ne_zero_of_rep hu hw hi
  set V : Finset Plane := {a, a + u, a + w, a + u + w}
  have notX : ∀ x ∈ X, x ∉ paraOpen a u w := by
    intro x hx hxo
    have hxV := mem_of_mem_paraClosed hX hu hw hV hx (paraOpen_subset_paraClosed a u w hxo)
    have hxs : OnSides a u w x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxV
      unfold OnSides
      rcases hxV with rfl | rfl | rfl | rfl
      · exact Or.inl (left_mem_segment ℝ _ _)
      · exact Or.inl (right_mem_segment ℝ _ _)
      · exact Or.inr (Or.inr (Or.inr (right_mem_segment ℝ _ _)))
      · exact Or.inr (Or.inl (right_mem_segment ℝ _ _))
    exact not_mem_paraOpen_of_mem_sides h hxs hxo

  have claim : ∀ p q : Plane, p ∈ X → q ∈ X → dist p q = 1 → ∀ y ∈ segment ℝ p q,
      y ∈ paraOpen a u w → p ∈ V := by
    intro p q hp hq hpq y hy hyo
    obtain ⟨y₁, hy₁, hy₁c, hy₁o⟩ := exists_mem_segment_diff h hyo (notX p hp)
    have hsides := mem_sides_of_mem_paraClosed hy₁c hy₁o
    obtain ⟨v₁, hv₁, v₂, hv₂, hv12, hy₁v⟩ := exists_side_of_onSides hu hw hsides
    have hy₁pq : y₁ ∈ segment ℝ p q :=
      (convex_segment p q).segment_subset hy (left_mem_segment ℝ p q) hy₁
    by_cases he : s(p, q) = s(v₁, v₂)
    · exfalso
      have : y ∈ segment ℝ v₁ v₂ := by
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy
        · rw [segment_symm]; exact hy
      exact not_mem_paraOpen_of_mem_sides h
        (onSides_of_mem_segment hu hw hi hv₁ hv₂ hv12 this) hyo
    have e1 := unit_seg_inter hX hp hq (hV hv₁) (hV hv₂) hpq hv12 he hy₁pq hy₁v
    have e2 := unit_seg_inter hX (hV hv₁) (hV hv₂) hp hq hv12 hpq (Ne.symm he) hy₁v hy₁pq
    rcases e1 with rfl | rfl
    · rcases e2 with rfl | rfl
      · exact hv₁
      · exact hv₂
    · exfalso
      have := eq_of_mem_segment_of_mem_segment hy hy₁
      subst this
      exact notX _ hq hyo
  rw [Set.disjoint_left]
  intro y hy hyo
  have hpV := claim p q hp hq hpq y hy hyo
  have hqV := claim q p hq hp (by rw [dist_comm]; exact hpq) y (by rw [segment_symm]; exact hy) hyo
  exact not_mem_paraOpen_of_mem_sides h (onSides_of_mem_segment hu hw hi hpV hqV hpq hy) hyo

lemma paraOpen_disjoint {X : Finset Plane} (hX : IsSeparated X)
    {a u w a' u' w' : Plane}
    (hV : ({a, a + u, a + w, a + u + w} : Finset Plane) ⊆ X) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |inner ℝ u w| < 1 / 2)
    (hV' : ({a', a' + u', a' + w', a' + u' + w'} : Finset Plane) ⊆ X) (hu' : ‖u'‖ = 1)
    (hw' : ‖w'‖ = 1) (hi' : |inner ℝ u' w'| < 1 / 2)
    (hcard : ({a', a' + u', a' + w', a' + u' + w'} : Finset Plane).card = 4)
    (hne : ({a, a + u, a + w, a + u + w} : Finset Plane) ≠
      ({a', a' + u', a' + w', a' + u' + w'} : Finset Plane)) :
    Disjoint (paraOpen a u w) (paraOpen a' u' w') := by
  have h := cr_ne_zero_of_rep hu hw hi
  have h' := cr_ne_zero_of_rep hu' hw' hi'
  rw [Set.disjoint_left]
  intro z hz hz'

  have hsub : paraOpen a' u' w' ⊆ paraOpen a u w ∪ (paraClosed a u w)ᶜ := by
    intro x hx
    by_cases hxc : x ∈ paraClosed a u w
    · left
      by_contra hxo
      obtain ⟨v₁, hv₁, v₂, hv₂, hv12, hxv⟩ :=
        exists_side_of_onSides hu hw (mem_sides_of_mem_paraClosed hxc hxo)
      exact Set.disjoint_left.1 (unit_seg_disjoint_paraOpen hX hV' hu' hw' hi' (hV hv₁) (hV hv₂)
        hv12) hxv hx
    · exact Or.inr hxc
  have hin : paraOpen a' u' w' ⊆ paraOpen a u w :=
    (convex_paraOpen a' u' w').isPreconnected.subset_left_of_subset_union (isOpen_paraOpen h)
      (isClosed_paraClosed h).isOpen_compl
      (disjoint_compl_right.mono_left (paraOpen_subset_paraClosed a u w)) hsub ⟨z, hz', hz⟩
  have hsub2 : ({a', a' + u', a' + w', a' + u' + w'} : Finset Plane) ⊆
      ({a, a + u, a + w, a + u + w} : Finset Plane) := by
    intro v hv
    have h1 : v ∈ closure (paraOpen a' u' w') :=
      paraClosed_subset_closure a' u' w' (vertices_mem_paraClosed hv)
    have h2 : v ∈ paraClosed a u w :=
      (closure_minimal (hin.trans (paraOpen_subset_paraClosed a u w)) (isClosed_paraClosed h)) h1
    exact mem_of_mem_paraClosed hX hu hw hV (hV' hv) h2
  have hcard0 : ({a, a + u, a + w, a + u + w} : Finset Plane).card ≤ 4 := Finset.card_le_four
  exact hne (Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard]; exact hcard0)).symm

lemma norm_one_sub_pow_six_le {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hc : c ^ 2 ≤ 1 / 4) :
    ‖(1 : ℂ) - (⟨c, s⟩ : ℂ) ^ 6‖ ≤ 16 * (|s| - √3 / 2) := by
  set ζ : ℂ := ⟨c, s⟩
  have hfac : (1 : ℂ) - ζ ^ 6 = (1 - ζ ^ 2) * ζ ^ 2 * ((1 + 2 * (c ^ 2 - s ^ 2) : ℝ) : ℂ) := by
    have e : (1 : ℂ) + ζ ^ 2 + ζ ^ 4 = ζ ^ 2 * ((1 + 2 * (c ^ 2 - s ^ 2) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ζ, pow_succ, Complex.mul_re, Complex.mul_im] <;>
        first | ring1 | linear_combination (-(1 + c ^ 2 + s ^ 2)) * h
    rw [mul_assoc, ← e]; ring
  have hn1 : ‖(1 : ℂ) - ζ ^ 2‖ = 2 * |s| := by
    have : ‖(1 : ℂ) - ζ ^ 2‖ ^ 2 = (2 * |s|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [ζ, pow_succ, Complex.mul_re, Complex.mul_im]
      have hs : |s| * |s| = s * s := abs_mul_abs_self s
      linear_combination (c ^ 2 + s ^ 2 - 1) * h - 4 * hs
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  have hn2 : ‖ζ ^ 2‖ = 1 := by
    rw [norm_pow]
    have : ‖ζ‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [ζ]; rw [← sq, ← sq, h]
    rw [this]; simp
  have h3 : |1 + 2 * (c ^ 2 - s ^ 2)| = 1 - 4 * c ^ 2 := by
    rw [abs_of_nonpos (by nlinarith)]; linarith
  rw [hfac, norm_mul, norm_mul, hn1, hn2, Complex.norm_real, Real.norm_eq_abs, h3, mul_one]
  have hs1 : |s| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3l : √3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hss : |s| ^ 2 = 1 - c ^ 2 := by rw [sq_abs]; linarith
  have hge : √3 / 2 ≤ |s| := by nlinarith [Real.sqrt_nonneg 3]
  nlinarith [Real.sqrt_nonneg 3]

lemma norm_dir6_sub_le {u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |inner ℝ u w| ≤ 1 / 2) :
    ‖dir6 u - dir6 w‖ ≤ 16 * (|cr u w| - aStar) := by
  rw [dir6_of_norm_eq_one hu, dir6_of_norm_eq_one hw]
  set c := inner ℝ u w with hcdef
  set s := cr u w with hsdef
  have hu2 := norm_sq_coord u; have hw2 := norm_sq_coord w
  rw [hu] at hu2; rw [hw] at hw2
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have := cr_sq_add_inner_sq u w; rw [hu, hw] at this; linarith
  have hc : c ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (by linarith [abs_nonneg c, neg_abs_le c, le_abs_self c]) hi
    rw [sq_abs] at this; linarith
  have hW : toC w = (⟨c, s⟩ : ℂ) * toC u := by
    apply Complex.ext
    · simp only [Complex.mul_re, toC, hcdef, hsdef, cr, inner_coord]
      simp
      linear_combination (w 0) * hu2
    · simp only [Complex.mul_im, toC, hcdef, hsdef, cr, inner_coord]
      simp
      linear_combination (w 1) * hu2
  have hU : ‖toC u‖ = 1 := by rw [norm_toC, hu]
  rw [hW, mul_pow, ← one_sub_mul, norm_mul, norm_pow, hU, one_pow, mul_one]
  exact norm_one_sub_pow_six_le hcs hc

lemma aStar_le_abs_cr {u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |inner ℝ u w| < 1 / 2) : aStar ≤ |cr u w| := by
  have h := cr_sq_add_inner_sq u w
  rw [hu, hw] at h
  have hc : inner ℝ u w ^ 2 < 1 / 4 := by
    have := sq_lt_sq' (by linarith [abs_nonneg (inner ℝ u w)]) hi
    rw [sq_abs] at this; linarith
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : (√3 / 2) ^ 2 ≤ |cr u w| ^ 2 := by rw [sq_abs]; nlinarith
  unfold aStar
  exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).1 this

lemma rhombusDefect_le {a u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |inner ℝ u w| < 1 / 2) :
    rhombusDefect {a, a + u, a + w, a + u + w} ≤ 1024 * (|cr u w| - aStar) := by
  have B := norm_dir6_sub_le hu hw hi.le
  have hpos : 0 ≤ |cr u w| - aStar := by linarith [aStar_le_abs_cr hu hw hi]
  have h1' : 1 < ‖u + w‖ := by
    have := norm_add_sq_real u w
    rw [hu, hw] at this
    have : 1 < ‖u + w‖ ^ 2 := by rw [abs_lt] at hi; nlinarith
    nlinarith [norm_nonneg (u + w)]
  have h2' : 1 < ‖u - w‖ := by
    have := norm_sub_sq_real u w
    rw [hu, hw] at this
    have : 1 < ‖u - w‖ ^ 2 := by rw [abs_lt] at hi; nlinarith
    nlinarith [norm_nonneg (u - w)]
  have hd1 : dist a (a + u + w) ≠ 1 := by
    rw [dist_eq_norm, show a - (a + u + w) = -(u + w) by abel, norm_neg]; linarith
  have hd2 : dist (a + u + w) a ≠ 1 := by
    rw [dist_eq_norm, show a + u + w - a = u + w by abel]; linarith
  have hd3 : dist (a + u) (a + w) ≠ 1 := by
    rw [dist_eq_norm, show a + u - (a + w) = u - w by abel]; linarith
  have hd4 : dist (a + w) (a + u) ≠ 1 := by
    rw [dist_eq_norm, show a + w - (a + u) = -(u - w) by abel, norm_neg]; linarith
  have f1 : a + u - a = u := by abel
  have f2 : a - (a + u) = -u := by abel
  have f3 : a + w - a = w := by abel
  have f4 : a - (a + w) = -w := by abel
  have f5 : a + u + w - (a + u) = w := by abel
  have f6 : a + u - (a + u + w) = -w := by abel
  have f7 : a + u + w - (a + w) = u := by abel
  have f8 : a + w - (a + u + w) = -u := by abel
  set Q : Finset Plane := {a, a + u, a + w, a + u + w} with hQ
  have hterm : ∀ t ∈ defectTriples Q,
      ‖dir6 (t.1 - t.2.1) - dir6 (t.2.2 - t.2.1)‖ ≤ 16 * (|cr u w| - aStar) := by
    rintro ⟨x, y, z⟩ ht
    simp only [defectTriples, Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨hx, hy, hz⟩, e1, e2, hxz⟩ := ht
    simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl
    all_goals first
      | (simp only [dist_self] at e1; norm_num at e1)
      | (simp only [dist_self] at e2; norm_num at e2)
      | (with_reducible exact absurd e1 hd1) | (with_reducible exact absurd e1 hd2)
      | (with_reducible exact absurd e1 hd3) | (with_reducible exact absurd e1 hd4)
      | (with_reducible exact absurd e2 hd1) | (with_reducible exact absurd e2 hd2)
      | (with_reducible exact absurd e2 hd3) | (with_reducible exact absurd e2 hd4)
      | (with_reducible exact absurd rfl hxz)
      | (simp only [f1, f2, f3, f4, f5, f6, f7, f8, dir6_neg]
         first | exact B | (rw [norm_sub_rev]; exact B))
  have hcardT : (defectTriples Q).card ≤ 64 := by
    calc (defectTriples Q).card ≤ (Q ×ˢ Q ×ˢ Q).card := Finset.card_filter_le _ _
      _ = Q.card * (Q.card * Q.card) := by rw [Finset.card_product, Finset.card_product]
      _ ≤ 4 * (4 * 4) := by
          have := Finset.card_le_four (a := a) (b := a + u) (c := a + w) (d := a + u + w)
          gcongr
      _ = 64 := by norm_num
  unfold rhombusDefect
  calc ∑ t ∈ defectTriples Q, ‖dir6 (t.1 - t.2.1) - dir6 (t.2.2 - t.2.1)‖
      ≤ ∑ t ∈ defectTriples Q, 16 * (|cr u w| - aStar) := Finset.sum_le_sum hterm
    _ = (defectTriples Q).card * (16 * (|cr u w| - aStar)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 64 * (16 * (|cr u w| - aStar)) := by
        gcongr
        exact_mod_cast hcardT
    _ = 1024 * (|cr u w| - aStar) := by ring

theorem sum_rhombusDefect_le {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) (hne : X.Nonempty) :
    ∑ Q ∈ rhombi X, rhombusDefect Q ≤
      1024 * (π * diam X ^ 2 / 4 - aStar * (rhombi X).card) := by
  have hrepQ := fun Q (hQ : Q ∈ rhombi X) => rhombus_rep hX htri hQ
  choose! A U W hrep hu hw hi using hrepQ
  have hsubX : ∀ Q ∈ rhombi X, Q ⊆ X ∧ Q.card = 4 := fun Q hQ =>
    Finset.mem_powersetCard.1 (Finset.mem_filter.1 hQ).1

  have hdisj : (↑(rhombi X) : Set (Finset Plane)).PairwiseDisjoint
      (fun Q => paraOpen (A Q) (U Q) (W Q)) := by
    intro Q hQ Q' hQ' hne
    have h1 := hsubX Q hQ; have h2 := hsubX Q' hQ'
    rw [hrep Q hQ] at h1 hne
    rw [hrep Q' hQ'] at h2 hne
    exact paraOpen_disjoint hX h1.1 (hu Q hQ) (hw Q hQ) (hi Q hQ) h2.1 (hu Q' hQ') (hw Q' hQ')
      (hi Q' hQ') h2.2 hne
  have hsub : (⋃ Q ∈ rhombi X, paraOpen (A Q) (U Q) (W Q)) ⊆ convexHull ℝ (X : Set Plane) := by
    refine Set.iUnion₂_subset fun Q hQ => ?_
    refine (paraOpen_subset_paraClosed _ _ _).trans
      ((paraClosed_subset_convexHull _ _ _).trans (convexHull_mono ?_))
    intro v hv
    have h1 := (hsubX Q hQ).1
    rw [hrep Q hQ] at h1
    exact h1 (by simpa using hv)
  have hvol : ∑ Q ∈ rhombi X, ENNReal.ofReal |cr (U Q) (W Q)| ≤
      ENNReal.ofReal (π * diam X ^ 2 / 4) := by
    calc ∑ Q ∈ rhombi X, ENNReal.ofReal |cr (U Q) (W Q)|
        = ∑ Q ∈ rhombi X, volume (paraOpen (A Q) (U Q) (W Q)) :=
          Finset.sum_congr rfl fun Q _ => (volume_paraOpen _ _ _).symm
      _ = volume (⋃ Q ∈ rhombi X, paraOpen (A Q) (U Q) (W Q)) :=
          (measure_biUnion_finset hdisj fun Q hQ =>
            (isOpen_paraOpen (cr_ne_zero_of_rep (hu Q hQ) (hw Q hQ) (hi Q hQ))).measurableSet).symm
      _ ≤ volume (convexHull ℝ (X : Set Plane)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (π * diam X ^ 2 / 4) := volume_convexHull_le X hne
  have hsum : ∑ Q ∈ rhombi X, |cr (U Q) (W Q)| ≤ π * diam X ^ 2 / 4 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun Q _ => abs_nonneg _)] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hvol
  calc ∑ Q ∈ rhombi X, rhombusDefect Q
      ≤ ∑ Q ∈ rhombi X, 1024 * (|cr (U Q) (W Q)| - aStar) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        exact (congrArg rhombusDefect (hrep Q hQ)).le.trans
          (rhombusDefect_le (hu Q hQ) (hw Q hQ) (hi Q hQ))
    _ = 1024 * (∑ Q ∈ rhombi X, |cr (U Q) (W Q)| - aStar * (rhombi X).card) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 1024 * (π * diam X ^ 2 / 4 - aStar * (rhombi X).card) := by
        gcongr

end Erdos99
end

end RhombusArea

section Annulus

open scoped BigOperators Real
open MeasureTheory Set

noncomputable section

open Classical

namespace Erdos99

def longTracks (X : Finset Plane) (L : ℝ) : Finset (Finset (Sym2 Plane)) :=
  (tracks X).filter (fun T => L ≤ (trackLength X T : ℝ))

def IsSelectedTrack (O : Plane) (D η : ℝ) (T : Finset (Sym2 Plane)) : Prop :=
  ∃ e ∈ T, ∃ ν n : Plane, ‖ν‖ = 1 ∧ (n = rot (dv e) ∨ n = -rot (dv e)) ∧
    ‖mid e - O - (D / 2) • ν‖ ≤ η * D ∧ -η ≤ inner ℝ n ν ∧
    ∀ f ∈ T, 0 ≤ inner ℝ (mid f - mid e) n

lemma spine_alg_pos {D η a b p q : ℝ} (hD : 0 ≤ D) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hab : a ^ 2 + b ^ 2 = 1) (ha : -η ≤ a) (hb : 0 ≤ b) (hc : √3 * |q| ≤ p) :
    D ^ 2 / 4 * (1 - (1 / 2 + η) ^ 2) ≤ (D * a / 2 + p) ^ 2 + (D * b / 2 + q) ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  have h32 : √3 < 2 := by nlinarith
  have hp : 0 ≤ p := le_trans (by positivity) hc
  have hqb : -|q| * b ≤ q * b := mul_le_mul_of_nonneg_right (neg_abs_le q) hb
  rcases le_or_gt (1/2) a with ha2 | ha2
  · have hb2 : b ^ 2 ≤ 3 * a ^ 2 := by nlinarith
    have hb3 : b ≤ √3 * a := by
      have : b ^ 2 ≤ (√3 * a) ^ 2 := by rw [mul_pow, h3]; linarith
      exact (abs_le_of_sq_le_sq' this (by positivity)).2
    have hpq : 0 ≤ p * a + q * b := by
      have h1 := mul_le_mul_of_nonneg_left hb3 (abs_nonneg q)
      have h2 := mul_le_mul_of_nonneg_right hc (by linarith : (0:ℝ) ≤ a)
      nlinarith
    have e : (D * a / 2 + p) * a + (D * b / 2 + q) * b = D / 2 + (p * a + q * b) := by
      linear_combination (D / 2) * hab
    nlinarith [sq_nonneg ((D * a / 2 + p) * b - (D * b / 2 + q) * a)]
  · have hb1 : 3 / 4 ≤ b ^ 2 := by nlinarith
    have hbb : √3 / 2 ≤ b := by
      have : (√3 / 2) ^ 2 ≤ b ^ 2 := by rw [div_pow, h3]; linarith
      exact (abs_le_of_sq_le_sq' this hb).2
    have hb1' : b ≤ 1 := by nlinarith
    have e2 : √3 / 2 * (√3 / 2) = 3 / 4 := by linear_combination (1 / 4) * h3
    have hsq : 1 - (1 / 2 + η) ^ 2 ≤ (a / 2 + √3 / 2 * b) ^ 2 := by
      have e : (a / 2 + √3 / 2 * b) ^ 2 = 3 / 4 - a ^ 2 / 2 + √3 / 2 * a * b := by
        linear_combination (b ^ 2 / 4) * h3 + (3 / 4) * hab
      rw [e]
      rcases le_or_gt 0 a with ha0 | ha0
      · have : √3 / 2 * (√3 / 2) * a ≤ √3 / 2 * a * b := by
          have := mul_le_mul_of_nonneg_left hbb (by positivity : 0 ≤ √3 / 2 * a)
          linarith
        rw [e2] at this
        nlinarith
      · have h1 : √3 / 2 * a ≤ √3 / 2 * a * b := by
          have := mul_le_mul_of_nonpos_left hb1' (by nlinarith : √3 / 2 * a ≤ 0)
          linarith
        have h2 : 0 ≤ (1 - √3 / 2) * (-a) := mul_nonneg (by linarith) (by linarith)
        have h4 : a ^ 2 ≤ η ^ 2 := by nlinarith
        nlinarith
    have hcs : (D * a / 2 + p) ^ 2 + (D * b / 2 + q) ^ 2 =
        ((D * a / 2 + p) / 2 + √3 / 2 * (D * b / 2 + q)) ^ 2 +
          (√3 / 2 * (D * a / 2 + p) - (D * b / 2 + q) / 2) ^ 2 := by
      linear_combination (-(((D * a / 2 + p)) ^ 2 + (D * b / 2 + q) ^ 2) / 4) * h3
    have et : (D * a / 2 + p) / 2 + √3 / 2 * (D * b / 2 + q) =
        D / 2 * (a / 2 + √3 / 2 * b) + (p / 2 + √3 / 2 * q) := by ring
    have hq1 : 0 ≤ p / 2 + √3 / 2 * q := by
      have := mul_nonneg h3p.le (by linarith [neg_abs_le q] : 0 ≤ q + |q|)
      linarith
    have hab0 : 0 ≤ a / 2 + √3 / 2 * b := by
      have := mul_le_mul_of_nonneg_left hbb (by positivity : 0 ≤ √3 / 2)
      linarith
    have h0 : 0 ≤ D / 2 * (a / 2 + √3 / 2 * b) := by positivity
    rw [hcs, et]
    calc D ^ 2 / 4 * (1 - (1 / 2 + η) ^ 2) ≤ (D / 2) ^ 2 * (a / 2 + √3 / 2 * b) ^ 2 := by
          rw [show (D / 2) ^ 2 = D ^ 2 / 4 by ring]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (D / 2 * (a / 2 + √3 / 2 * b)) ^ 2 := by ring
      _ ≤ (D / 2 * (a / 2 + √3 / 2 * b) + (p / 2 + √3 / 2 * q)) ^ 2 :=
          pow_le_pow_left₀ h0 (le_add_of_nonneg_right hq1) 2
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)

lemma spine_alg {D η a b p q : ℝ} (hD : 0 ≤ D) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hab : a ^ 2 + b ^ 2 = 1) (ha : -η ≤ a) (hc : √3 * |q| ≤ p) :
    D ^ 2 / 4 * (1 - (1 / 2 + η) ^ 2) ≤ (D * a / 2 + p) ^ 2 + (D * b / 2 + q) ^ 2 := by
  rcases le_total 0 b with hb | hb
  · exact spine_alg_pos hD hη0 hη1 hab ha hb hc
  · have := spine_alg_pos (b := -b) (p := p) (q := -q) hD hη0 hη1 (by rw [neg_sq]; exact hab) ha
      (by linarith) (by rwa [abs_neg])
    calc _ ≤ _ := this
      _ = _ := by ring

lemma length_alg_A {D η A s : ℝ} (hD : 0 ≤ D) (hη0 : 0 ≤ η) (hs0 : 0 ≤ s) (hsA : s ≤ A)
    (h : 3 * A ^ 2 + s ^ 2 - D * s - 2 * D * η * A ≤ (2 * η + 4 * η ^ 2) * D ^ 2) :
    A ≤ (1 / 4 + 10 * η) * D := by
  by_contra hA
  push_neg at hA
  set P := (1 / 4 + 10 * η) * D with hP
  have hP0 : 0 ≤ P := by positivity
  rcases le_or_gt (s + A) D with hsD | hsD
  · have h1 : D * s - s ^ 2 ≤ A * D - A ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hsA) (by linarith : 0 ≤ D - A - s)]
    have h2 : 0 < (A - P) * (4 * (A + P) - D * (1 + 2 * η)) :=
      mul_pos (by linarith) (by nlinarith)
    have h3 : 0 ≤ D ^ 2 * (15 / 2 * η + 376 * η ^ 2) := by positivity
    nlinarith
  · have h1 : D * s - s ^ 2 ≤ D ^ 2 / 4 := by nlinarith [sq_nonneg (s - D / 2)]
    have hAD : D / 2 < A := by linarith
    rcases le_or_gt η (1 / 40) with hη | hη
    · have h2 : 0 < (A - D / 2) * (3 * (A + D / 2) - 2 * D * η) :=
        mul_pos (by linarith) (by nlinarith)
      have h3 : 0 ≤ D ^ 2 * (1 / 2 - 3 * η - 4 * η ^ 2) := mul_nonneg (sq_nonneg D) (by nlinarith)
      nlinarith
    · have h2 : 0 < (A - P) * (3 * (A + P) - 2 * D * η) := mul_pos (by linarith) (by nlinarith)
      have h3 : 0 ≤ D ^ 2 * (-1 / 16 + 25 / 2 * η + 276 * η ^ 2) :=
        mul_nonneg (sq_nonneg D) (by nlinarith)
      nlinarith

lemma length_alg {D η a b p q : ℝ} (hD : 0 ≤ D) (hη0 : 0 ≤ η)
    (hab : a ^ 2 + b ^ 2 = 1) (ha : -η ≤ a) (hc : √3 * |q| ≤ p)
    (hy : (D * a / 2 + p) ^ 2 + (D * b / 2 + q) ^ 2 ≤ ((1 / 2 + 2 * η) * D) ^ 2) :
    p ≤ √3 / 2 * ((1 / 2 + 20 * η) * D) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  have h32 : √3 < 2 := by nlinarith
  have hp : 0 ≤ p := le_trans (by positivity) hc
  set A := p / √3 with hA
  have hpA : p = √3 * A := by rw [hA]; field_simp
  have hsA : |q| ≤ A := by rw [hA, le_div_iff₀ h3p]; linarith
  have hA0 : 0 ≤ A := le_trans (abs_nonneg q) hsA
  have hbq : -|q| ≤ b * q := by
    have : |b * q| ≤ |q| := by
      rw [abs_mul]
      have : |b| ≤ 1 := abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith : b ^ 2 ≤ 1 ^ 2) zero_le_one)
      nlinarith [abs_nonneg q]
    linarith [neg_abs_le (b * q)]
  have hap : -(2 * η * A) ≤ a * p := by
    rw [hpA]
    have h1 : -η * (√3 * A) ≤ a * (√3 * A) := mul_le_mul_of_nonneg_right ha (by positivity)
    have h2 : η * (√3 * A) ≤ η * (2 * A) := mul_le_mul_of_nonneg_left (by nlinarith) hη0
    linarith
  have hexp : (D * a / 2 + p) ^ 2 + (D * b / 2 + q) ^ 2 =
      D ^ 2 / 4 + D * (a * p + b * q) + p ^ 2 + q ^ 2 := by
    linear_combination (D ^ 2 / 4) * hab
  have hp2 : p ^ 2 = 3 * A ^ 2 := by rw [hpA, mul_pow, h3]
  have hq2 : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
  have key : 3 * A ^ 2 + |q| ^ 2 - D * |q| - 2 * D * η * A ≤ (2 * η + 4 * η ^ 2) * D ^ 2 := by
    have := mul_le_mul_of_nonneg_left (add_le_add hap hbq) hD
    nlinarith
  have := length_alg_A hD hη0 (abs_nonneg q) hsA key
  rw [hpA]
  nlinarith

lemma mid_sub_of_rhombusData {X R : Finset Plane} {a b c d : Plane}
    (h : RhombusData X R a b c d) : mid s(c, d) - mid s(a, b) = d - a := by
  rw [mid_mk, mid_mk, h.c_eq]; module

lemma cone_step {u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : |inner ℝ w u| < 1 / 2)
    (hpos : 0 < inner ℝ w (rot u)) : √3 * |inner ℝ w u| ≤ inner ℝ w (rot u) := by
  have e := inner_sq_add_inner_rot_sq u w
  rw [hu, hw] at e
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : inner ℝ w u ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ w u)]
  have : (√3 * |inner ℝ w u|) ^ 2 ≤ inner ℝ w (rot u) ^ 2 := by
    rw [mul_pow, h3, sq_abs]; nlinarith
  exact (abs_le_of_sq_le_sq' this hpos.le).2

lemma track_cone {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X) {u : Plane} (hu : ‖u‖ = 1)
    (hdir : ∀ e ∈ T, DirOf u e) {e : Sym2 Plane} (he : e ∈ T)
    (hmin : ∀ f ∈ T, ht u e ≤ ht u f) :
    ∀ f ∈ T, √3 * |inner ℝ (mid f - mid e) u| ≤ inner ℝ (mid f - mid e) (rot u) := by
  intro f hf
  obtain ⟨k, rfl⟩ := mem_range_iterate hX htri hT hu hdir he hmin hf
  clear hf
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set x := (upE X u)^[k] e
    have hx : x ∈ T := iterate_upE_mem (u := u) hT he k
    by_cases h : upE X u x = x
    · rw [h]; exact ih
    · obtain ⟨o, hlt⟩ := upE_spec h
      obtain ⟨a, b, c, d, hR, hxe, hye⟩ := oppositeSides_data hX htri o
      obtain ⟨g, i, n⟩ := hR.step (hxe ▸ hdir x hx)
      have hm : mid (upE X u x) - mid e = (mid x - mid e) + (d - a) := by
        rw [← mid_sub_of_rhombusData hR, ← hxe, ← hye]; abel
      have hpos : 0 < inner ℝ (d - a) (rot u) := by
        rw [← g, ← hxe, ← hye]; linarith
      have hw := cone_step hu n i hpos
      rw [hm, inner_add_left, inner_add_left]
      calc √3 * |inner ℝ (mid x - mid e) u + inner ℝ (d - a) u|
          ≤ √3 * (|inner ℝ (mid x - mid e) u| + |inner ℝ (d - a) u|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ ≤ _ := by linarith

lemma selected_setup {X : Finset Plane} {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X)
    {O : Plane} {D η : ℝ} (hsel : IsSelectedTrack O D η T) :
    ∃ e ∈ T, ∃ ν u : Plane, ‖ν‖ = 1 ∧ ‖u‖ = 1 ∧ (∀ f ∈ T, DirOf u f) ∧
      ‖mid e - O - (D / 2) • ν‖ ≤ η * D ∧ -η ≤ inner ℝ (rot u) ν ∧
      ∀ f ∈ T, ht u e ≤ ht u f := by
  obtain ⟨e, he, ν, n, hν, hn, hm, hnν, hf⟩ := hsel
  have hTe := eq_trackOf_of_mem hT he
  have hunit : e ∈ unitEdges X := by
    have he' := he
    rw [hTe] at he'
    exact (Finset.mem_filter.1 (mem_trackOf.1 he').1).1
  have hdv : ‖dv e‖ = 1 := norm_dv_of_mem_unitEdges hunit
  have hdir : ∀ f ∈ T, DirOf (dv e) f := fun f hf => by
    rw [hTe] at hf; exact sameDir_of_mem_trackOf hf
  have hht : ∀ u, rot u = n → ∀ f ∈ T, ht u e ≤ ht u f := fun u hu f hfT => by
    have := hf f hfT
    rw [← hu, inner_sub_left] at this
    unfold ht; linarith
  rcases hn with rfl | rfl
  · exact ⟨e, he, ν, dv e, hν, hdv, hdir, hm, hnν, hht _ rfl⟩
  · refine ⟨e, he, ν, -dv e, hν, by rw [norm_neg]; exact hdv, fun f hf => ?_, hm,
      by rwa [rot_neg], hht _ (rot_neg _)⟩
    rcases hdir f hf with h | h
    · right; rw [neg_neg]; exact h
    · left; exact h

lemma norm_sq_frame {u : Plane} (hu : ‖u‖ = 1) (y : Plane) :
    ‖y‖ ^ 2 = inner ℝ y (rot u) ^ 2 + inner ℝ y u ^ 2 := by
  have := inner_sq_add_inner_rot_sq u y
  rw [hu] at this; linarith

lemma inner_frame_add (D : ℝ) (ν v w : Plane) :
    inner ℝ ((D / 2) • ν + v) w = D * inner ℝ ν w / 2 + inner ℝ v w := by
  rw [inner_add_left, real_inner_smul_left]; ring

lemma mem_unitEdges_of_mem_tracks {X : Finset Plane} {T : Finset (Sym2 Plane)}
    (hT : T ∈ tracks X) {f : Sym2 Plane} (hf : f ∈ T) : f ∈ unitEdges X := by
  rw [eq_trackOf_of_mem hT hf] at hf
  exact (Finset.mem_filter.1 (mem_trackOf.1 hf).1).1

theorem selected_trackLength_le {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X) {O : Plane}
    {D η : ℝ} (hD : 0 < D) (hη0 : 0 ≤ η)
    (hball : ∀ x ∈ X, dist x O ≤ D / 2 + η * D) (hsel : IsSelectedTrack O D η T) :
    (trackLength X T : ℝ) ≤ (1 / 2 + 20 * η) * D := by
  obtain ⟨e, he, ν, u, hν, hu, hdir, hm, hnν, hmin⟩ := selected_setup hT hsel
  have hcone := track_cone hX htri hT hu hdir he hmin
  have hab : inner ℝ ν (rot u) ^ 2 + inner ℝ ν u ^ 2 = 1 := by
    rw [← norm_sq_frame hu, hν, one_pow]
  have ha : -η ≤ inner ℝ ν (rot u) := by rwa [real_inner_comm]
  have hasq : aStar = √3 / 2 := rfl

  have hbound : ∀ f ∈ T, ht u f - ht u e ≤ aStar * ((1 / 2 + 20 * η) * D) := by
    intro f hf
    have hmidball : ‖mid f - O‖ ≤ D / 2 + η * D := by
      obtain ⟨⟨x, z⟩, hxz, hfe⟩ := Finset.mem_image.1 (mem_unitEdges_of_mem_tracks hT hf)
      simp only [Finset.mem_filter, Finset.mem_product] at hxz
      rw [← hfe, mid_mk]
      have h1 := hball x hxz.1.1
      have h2 := hball z hxz.1.2
      rw [dist_eq_norm] at h1 h2
      calc ‖(1 / 2 : ℝ) • (x + z) - O‖ = ‖(1 / 2 : ℝ) • ((x - O) + (z - O))‖ := by
            congr 1; module
        _ ≤ (1 / 2) * (‖x - O‖ + ‖z - O‖) := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ _ := by linarith
    have hyle : ‖(D / 2) • ν + (mid f - mid e)‖ ≤ (1 / 2 + 2 * η) * D := by
      have : (D / 2) • ν + (mid f - mid e) = (mid f - O) - (mid e - O - (D / 2) • ν) := by abel
      rw [this]
      calc _ ≤ ‖mid f - O‖ + ‖mid e - O - (D / 2) • ν‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have hy := pow_le_pow_left₀ (norm_nonneg _) hyle 2
    rw [norm_sq_frame hu, inner_frame_add, inner_frame_add] at hy
    have := length_alg hD.le hη0 hab ha (hcone f hf) hy
    have hp : inner ℝ (mid f - mid e) (rot u) = ht u f - ht u e := by
      simp only [ht, inner_sub_left]
    rw [hasq, ← hp]; exact this

  have h12 := trackLength_add_one_le_card hX htri hT
  have hap := aStar_pos
  set S := T.image (fun e => ht u e / aStar)
  have hinj : Set.InjOn (fun e => ht u e / aStar) T := fun e1 he1 f hf hef => by
    by_contra hne
    have := ht_sep hX htri hT hu hdir he1 hf hne
    simp only at hef
    rw [div_left_inj' hap.ne', ← sub_eq_zero] at hef
    rw [hef, abs_zero] at this; linarith
  have hS : S.card = T.card := Finset.card_image_of_injOn hinj
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_spread_of_separated_real S ⟨_, Finset.mem_image_of_mem _ he⟩
    (by
      simp only [S, Finset.mem_image]
      rintro _ ⟨e1, he1, rfl⟩ _ ⟨f, hf, rfl⟩ hne
      have hef : e1 ≠ f := fun h => hne (by rw [h])
      have := ht_sep hX htri hT hu hdir he1 hf hef
      rw [← sub_div, abs_div, abs_of_pos hap, le_div_iff₀ hap]; linarith)
  obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hy
  have hdiff : ht u f - ht u e1 ≤ aStar * ((1 / 2 + 20 * η) * D) := by
    linarith [hbound f hf, hmin e1 he1]
  rw [hS, ← sub_div] at hxy
  have h3 : (T.card : ℝ) - 1 ≤ (1 / 2 + 20 * η) * D := by
    refine hxy.trans ?_
    rw [div_le_iff₀ hap]; linarith
  have h4 : (trackLength X T : ℝ) + 1 ≤ T.card := by exact_mod_cast h12
  linarith

theorem selected_spine_far {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X) {O : Plane}
    {D η : ℝ} (hD : 0 < D) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hsel : IsSelectedTrack O D η T) :
    ∀ f ∈ T, D / 2 * √(1 - (1 / 2 + η) ^ 2) - η * D ≤ dist (mid f) O := by
  obtain ⟨e, he, ν, u, hν, hu, hdir, hm, hnν, hmin⟩ := selected_setup hT hsel
  have hcone := track_cone hX htri hT hu hdir he hmin
  have hab : inner ℝ ν (rot u) ^ 2 + inner ℝ ν u ^ 2 = 1 := by
    rw [← norm_sq_frame hu, hν, one_pow]
  have ha : -η ≤ inner ℝ ν (rot u) := by rwa [real_inner_comm]
  intro f hf
  have hy := spine_alg hD.le hη0 hη1 hab ha (hcone f hf)
  rw [← inner_frame_add, ← inner_frame_add, ← norm_sq_frame hu] at hy
  set y := (D / 2) • ν + (mid f - mid e)
  have hyn : D / 2 * √(1 - (1 / 2 + η) ^ 2) ≤ ‖y‖ := by
    rw [show D / 2 * √(1 - (1 / 2 + η) ^ 2) = √((D / 2) ^ 2 * (1 - (1 / 2 + η) ^ 2)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    rw [← Real.sqrt_sq (norm_nonneg y)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hdecomp : mid f - O = y + (mid e - O - (D / 2) • ν) := by simp only [y]; abel
  rw [dist_eq_norm, hdecomp]
  have := norm_sub_le (y + (mid e - O - (D / 2) • ν)) (mid e - O - (D / 2) • ν)
  rw [add_sub_cancel_right] at this
  linarith

lemma dist_midpoint_side_le {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {R : Finset Plane} (hR : R ∈ rhombi X) {p q : Plane} (hp : p ∈ R) (hq : q ∈ R)
    (hpq : dist p q = 1) : ∀ x ∈ R, dist x (midpoint ℝ p q) ≤ 3 / 2 := by
  obtain ⟨a, b, c, d, h⟩ := exists_rhombusData hX htri hR
  have hab := h.hab; have hbc := h.hbc; have hcd := h.hcd; have hda := h.hda
  have hba : dist b a = 1 := by rw [dist_comm]; exact hab
  have hcb : dist c b = 1 := by rw [dist_comm]; exact hbc
  have hdc : dist d c = 1 := by rw [dist_comm]; exact hcd
  have had : dist a d = 1 := by rw [dist_comm]; exact hda
  have hac := h.diag1; have hbd := h.diag2
  have hca : 1 < dist c a := by rw [dist_comm]; exact hac
  have hdb : 1 < dist d b := by rw [dist_comm]; exact hbd
  have key : ∀ x ∈ R, dist x p ≤ 1 ∨ dist x q ≤ 1 := by
    intro x hx
    rw [h.eq] at hp hq hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hx
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hx with rfl | rfl | rfl | rfl <;>
      first
        | exact Or.inl (by simp)
        | exact Or.inr (by simp)
        | exact Or.inl (le_of_eq (by assumption))
        | exact Or.inr (le_of_eq (by assumption))
        | (exfalso; simp at hpq)
  intro x hx
  have hmid : dist p (midpoint ℝ p q) = 1 / 2 := by
    rw [dist_left_midpoint, hpq]; norm_num
  have hmid' : dist q (midpoint ℝ p q) = 1 / 2 := by
    rw [dist_right_midpoint, hpq]; norm_num
  rcases key x hx with h1 | h1
  · linarith [dist_triangle x p (midpoint ℝ p q)]
  · linarith [dist_triangle x q (midpoint ℝ p q)]

lemma volume_annulus (O : Plane) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) :
    volume (Metric.closedBall O ρ \ Metric.ball O r) = ENNReal.ofReal (π * (ρ ^ 2 - r ^ 2)) := by
  rw [measure_diff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrρ))
      measurableSet_ball.nullMeasurableSet (measure_ball_lt_top).ne,
    EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (hr.trans hrρ), ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

theorem card_mul_aStar_le_annulus {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {S : Finset (Finset Plane)} (hS : S ⊆ rhombi X) {O : Plane}
    {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hball : ∀ x ∈ X, dist x O ≤ ρ)
    (hfar : ∀ R ∈ S, ∃ p ∈ R, ∃ q ∈ R, dist p q = 1 ∧ r + 3 / 2 ≤ dist (midpoint ℝ p q) O) :
    (S.card : ℝ) * aStar ≤ π * (ρ ^ 2 - r ^ 2) := by
  have hrepQ := fun Q (hQ : Q ∈ S) => rhombus_rep hX htri (hS hQ)
  choose! A U W hrep hu hw hi using hrepQ
  have hsubX : ∀ Q ∈ S, Q ⊆ X ∧ Q.card = 4 := fun Q hQ =>
    Finset.mem_powersetCard.1 (Finset.mem_filter.1 (hS hQ)).1
  have hdisj : (↑S : Set (Finset Plane)).PairwiseDisjoint
      (fun Q => paraOpen (A Q) (U Q) (W Q)) := by
    intro Q hQ Q' hQ' hne
    have h1 := hsubX Q hQ; have h2 := hsubX Q' hQ'
    rw [hrep Q hQ] at h1 hne
    rw [hrep Q' hQ'] at h2 hne
    exact paraOpen_disjoint hX h1.1 (hu Q hQ) (hw Q hQ) (hi Q hQ) h2.1 (hu Q' hQ') (hw Q' hQ')
      (hi Q' hQ') h2.2 hne
  have hsub : (⋃ Q ∈ S, paraOpen (A Q) (U Q) (W Q)) ⊆
      Metric.closedBall O ρ \ Metric.ball O r := by
    refine Set.iUnion₂_subset fun Q hQ => ?_
    have hconv : paraOpen (A Q) (U Q) (W Q) ⊆ convexHull ℝ (Q : Set Plane) := by
      refine (paraOpen_subset_paraClosed _ _ _).trans
        ((paraClosed_subset_convexHull _ _ _).trans (convexHull_mono ?_))
      intro v hv
      rw [hrep Q hQ]
      simpa using hv
    obtain ⟨p, hp, q, hq, hpq, hfarQ⟩ := hfar Q hQ
    have hQball : convexHull ℝ (Q : Set Plane) ⊆ Metric.closedBall O ρ :=
      convexHull_min (fun v hv => Metric.mem_closedBall.2 (hball v ((hsubX Q hQ).1 hv)))
        (convex_closedBall O ρ)
    have hQmid : convexHull ℝ (Q : Set Plane) ⊆ Metric.closedBall (midpoint ℝ p q) (3 / 2) :=
      convexHull_min (fun v hv => Metric.mem_closedBall.2
        (dist_midpoint_side_le hX htri (hS hQ) hp hq hpq v hv)) (convex_closedBall _ _)
    intro z hz
    refine ⟨hQball (hconv hz), fun hzr => ?_⟩
    have h1 := Metric.mem_closedBall.1 (hQmid (hconv hz))
    have h2 := Metric.mem_ball.1 hzr
    linarith [dist_triangle (midpoint ℝ p q) z O, dist_comm z (midpoint ℝ p q)]
  have hvol : ∑ Q ∈ S, ENNReal.ofReal |cr (U Q) (W Q)| ≤
      ENNReal.ofReal (π * (ρ ^ 2 - r ^ 2)) := by
    calc ∑ Q ∈ S, ENNReal.ofReal |cr (U Q) (W Q)|
        = ∑ Q ∈ S, volume (paraOpen (A Q) (U Q) (W Q)) :=
          Finset.sum_congr rfl fun Q _ => (volume_paraOpen _ _ _).symm
      _ = volume (⋃ Q ∈ S, paraOpen (A Q) (U Q) (W Q)) :=
          (measure_biUnion_finset hdisj fun Q hQ =>
            (isOpen_paraOpen (cr_ne_zero_of_rep (hu Q hQ) (hw Q hQ) (hi Q hQ))).measurableSet).symm
      _ ≤ volume (Metric.closedBall O ρ \ Metric.ball O r) := measure_mono hsub
      _ = ENNReal.ofReal (π * (ρ ^ 2 - r ^ 2)) := volume_annulus O hr hrρ
  have hsum : ∑ Q ∈ S, |cr (U Q) (W Q)| ≤ π * (ρ ^ 2 - r ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun Q _ => abs_nonneg _)] at hvol
    have hnn : 0 ≤ π * (ρ ^ 2 - r ^ 2) := by
      have : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr hrρ 2
      have := Real.pi_pos
      nlinarith
    exact (ENNReal.ofReal_le_ofReal_iff hnn).1 hvol
  calc (S.card : ℝ) * aStar = ∑ Q ∈ S, aStar := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ Q ∈ S, |cr (U Q) (W Q)| :=
        Finset.sum_le_sum fun Q hQ => aStar_le_abs_cr (hu Q hQ) (hw Q hQ) (hi Q hQ)
    _ ≤ _ := hsum

theorem selected_rhombi_bounds {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {O : Plane} {D η : ℝ} (hD : 0 < D) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 8) (hDη : 3 ≤ η * D) (hball : ∀ x ∈ X, dist x O ≤ D / 2 + η * D)
    {sel : Finset (Finset (Sym2 Plane))} (hsel : sel ⊆ tracks X)
    (hs : ∀ T ∈ sel, IsSelectedTrack O D η T) :
    (((rhombi X).filter (fun R => ∃ T ∈ sel, Crosses T R)).card : ℝ) ≤
        (1 / 2 + 20 * η) * D * sel.card ∧
      (((rhombi X).filter (fun R => ∃ T ∈ sel, Crosses T R)).card : ℝ) ≤
        (cDensity / 4 + 40 * η) * D ^ 2 := by
  set Sel := (rhombi X).filter (fun R => ∃ T ∈ sel, Crosses T R) with hSel_def
  constructor
  ·
    have hSel : Sel ⊆ sel.biUnion (fun T => (rhombi X).filter (Crosses T)) := by
      intro R hR
      obtain ⟨hR, T, hT, hc⟩ := Finset.mem_filter.1 hR
      exact Finset.mem_biUnion.2 ⟨T, hT, Finset.mem_filter.2 ⟨hR, hc⟩⟩
    have h1 : (Sel.card : ℝ) ≤ ∑ T ∈ sel, (trackLength X T : ℝ) := by
      have := (Finset.card_le_card hSel).trans Finset.card_biUnion_le
      exact_mod_cast this
    have h2 : ∑ T ∈ sel, (trackLength X T : ℝ) ≤ ∑ T ∈ sel, (1 / 2 + 20 * η) * D :=
      Finset.sum_le_sum fun T hT =>
        selected_trackLength_le hX htri (hsel hT) hD hη0 hball (hs T hT)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  ·
    set s := √(1 - (1 / 2 + η) ^ 2) with hs_def
    have hs2 : s ^ 2 = 1 - (1 / 2 + η) ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have hs34 : 3 / 4 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
    set r := D / 2 * s - η * D - 3 / 2 with hr_def
    have hr0 : 0 ≤ r := by nlinarith
    have hrρ : r ≤ D / 2 + η * D := by nlinarith
    have hfar : ∀ R ∈ Sel, ∃ p ∈ R, ∃ q ∈ R, dist p q = 1 ∧
        r + 3 / 2 ≤ dist (midpoint ℝ p q) O := by
      intro R hR
      obtain ⟨-, T, hT, f, hf, hfR⟩ := Finset.mem_filter.1 hR
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 (mem_unitEdges_of_mem_tracks (hsel hT) hf)
      simp only [Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨p, hfR p (by simp), q, hfR q (by simp), hpq.2, ?_⟩
      have := selected_spine_far hX htri (hsel hT) hD hη0 (by linarith) (hs T hT) _ hf
      have hmid : mid s(p, q) = midpoint ℝ p q := by
        rw [mid_mk, midpoint_eq_smul_add]; norm_num
      rw [hmid] at this
      linarith
    have hcard := card_mul_aStar_le_annulus hX htri (Finset.filter_subset _ _) hr0 hrρ hball hfar

    have hr1 : D * (s / 2 - 3 / 2 * η) ≤ r := by nlinarith
    have hr2 : 0 ≤ D * (s / 2 - 3 / 2 * η) := mul_nonneg hD.le (by nlinarith)
    have hrsq : (D * (s / 2 - 3 / 2 * η)) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr2 hr1 2
    have hdiff : (D / 2 + η * D) ^ 2 - r ^ 2 ≤ D ^ 2 * (1 / 16 + 3 * η) := by
      have : (D * (s / 2 - 3 / 2 * η)) ^ 2 = D ^ 2 * (s ^ 2 / 4 - 3 / 2 * η * s + 9 / 4 * η ^ 2) := by
        ring
      rw [this, hs2] at hrsq
      have h1 : D ^ 2 * (η * s) ≤ D ^ 2 * η := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg D); nlinarith
      nlinarith [sq_nonneg D]
    have hca : cDensity * aStar = π / 4 := by
      unfold cDensity aStar
      have : √3 ≠ 0 := by positivity
      field_simp
      norm_num
    have hap := aStar_pos
    have hpi := Real.pi_pos
    have hpi4 := Real.pi_lt_four
    have ha8 : 4 / 5 < aStar := by
      unfold aStar
      have : (8 / 5 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    have hfinal : π * ((D / 2 + η * D) ^ 2 - r ^ 2) ≤ (cDensity / 4 + 40 * η) * D ^ 2 * aStar := by
      have e : (cDensity / 4 + 40 * η) * D ^ 2 * aStar =
          D ^ 2 * (cDensity * aStar / 4 + 40 * η * aStar) := by ring
      rw [e, hca]
      have h1 := mul_le_mul_of_nonneg_left hdiff hpi.le
      have h2 : 0 ≤ D ^ 2 * η * (40 * aStar - 3 * π) :=
        mul_nonneg (by positivity) (by nlinarith)
      linarith
    exact le_of_mul_le_mul_right (hcard.trans hfinal) hap

end Erdos99
end

end Annulus

section Roundness

open scoped Real Topology
open MeasureTheory Set Filter

noncomputable section

namespace Erdos99

theorem volume_le_of_pair_deficit {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {d κ θ₁ θ₂ : ℝ}
    (hd : 0 ≤ d) (hκd : κ ≤ d ^ 2) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < π / 2)
    (hup : ∀ p ∈ A, 0 ≤ p.2)
    (hray : ∀ θ r, (r * Real.cos θ, r * Real.sin θ) ∈ A → 0 < r → r ≤ d)
    (hpair : ∀ θ r s, 0 < r → 0 < s → (r * Real.cos θ, r * Real.sin θ) ∈ A →
      (s * Real.cos (θ + π / 2), s * Real.sin (θ + π / 2)) ∈ A → r ^ 2 + s ^ 2 ≤ d ^ 2)
    (hdef : ∀ θ ∈ Icc θ₁ θ₂, ∀ r s, 0 < r → 0 < s → (r * Real.cos θ, r * Real.sin θ) ∈ A →
      (s * Real.cos (θ + π / 2), s * Real.sin (θ + π / 2)) ∈ A → r ^ 2 + s ^ 2 ≤ d ^ 2 - κ)
    (hdef₁ : ∀ θ ∈ Icc θ₁ θ₂, ∀ r, 0 < r → (r * Real.cos θ, r * Real.sin θ) ∈ A →
      r ^ 2 ≤ d ^ 2 - κ)
    (hdef₂ : ∀ θ ∈ Icc θ₁ θ₂, ∀ s, 0 < s →
      (s * Real.cos (θ + π / 2), s * Real.sin (θ + π / 2)) ∈ A → s ^ 2 ≤ d ^ 2 - κ) :
    volume A ≤ ENNReal.ofReal (π * d ^ 2 / 4 - κ * (θ₂ - θ₁) / 2) := by
  set P : ℝ → ℝ → ℝ × ℝ := fun r θ => (r * Real.cos θ, r * Real.sin θ) with hP
  set F : ℝ → ENNReal := fun θ =>
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * {r | P r θ ∈ A}.indicator 1 r with hF
  have hmeas : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * A.indicator 1 (P q.1 q.2)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact (measurable_one.indicator hA).comp (by fun_prop)
  have hpolar : volume A = ∫⁻ θ in Ioo (-π) π, F θ := by
    classical
    rw [← lintegral_indicator_one hA, ← lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ ?_]
    · rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun θ => lintegral_congr fun r => ?_
        simp only [_root_.polarCoord_symm_apply, smul_eq_mul, P, Set.indicator, Set.mem_setOf_eq,
          Pi.one_apply]
      · exact hmeas.aemeasurable.congr
          (Filter.Eventually.of_forall fun q => by
            simp only [Function.uncurry, _root_.polarCoord_symm_apply, smul_eq_mul, P])
    · exact hmeas.aemeasurable.congr (Filter.Eventually.of_forall fun q => by
        simp only [_root_.polarCoord_symm_apply, smul_eq_mul, P])

  have hneg : ∀ θ ∈ Ioo (-π) 0, F θ = 0 := by
    intro θ hθ
    have hs : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
    refine setLIntegral_eq_zero_iff' measurableSet_Ioi ?_ |>.2 ?_
    · exact (ENNReal.measurable_ofReal.mul ((measurable_one.indicator hA).comp
        (by fun_prop))).aemeasurable
    · refine Filter.Eventually.of_forall fun r hr => ?_
      have : P r θ ∉ A := fun h => by
        have := hup _ h; simp only [P] at this; nlinarith [mem_Ioi.1 hr]
      simp [Set.indicator, this]

  have hpairG : ∀ θ (e : ℝ), 0 ≤ e →
      (∀ r, 0 < r → P r θ ∈ A → r ≤ e) → (∀ s, 0 < s → P s (θ + π / 2) ∈ A → s ≤ e) →
      (∀ r s, 0 < r → 0 < s → P r θ ∈ A → P s (θ + π / 2) ∈ A → r ^ 2 + s ^ 2 ≤ e ^ 2) →
      F θ + F (θ + π / 2) ≤ ENNReal.ofReal (e ^ 2 / 2) := by
    intro θ e he h1 h2 h12
    set S := {r | P r θ ∈ A} ∩ Ioi 0
    set T := {r | P r (θ + π / 2) ∈ A} ∩ Ioi 0
    obtain ⟨hsum, h0S, h0T⟩ := sSup_sq_add_sSup_sq_le (S := S) (T := T) he
      (fun r hr => ⟨hr.2, h1 r hr.2 hr.1⟩)
      (fun r hr => ⟨hr.2, h2 r hr.2 hr.1⟩) (fun r hr s hs => h12 r s hr.2 hs.2 hr.1 hs.1)
    have b1 : F θ ≤ ENNReal.ofReal (sSup S ^ 2 / 2) := lintegral_ray_le h0S fun r hr hr0 =>
      le_csSup ⟨e, fun x hx => h1 x hx.2 hx.1⟩ ⟨hr, hr0⟩
    have b2 : F (θ + π / 2) ≤ ENNReal.ofReal (sSup T ^ 2 / 2) :=
      lintegral_ray_le h0T fun r hr hr0 =>
        le_csSup ⟨e, fun x hx => h2 x hx.2 hx.1⟩ ⟨hr, hr0⟩
    calc F θ + F (θ + π / 2) ≤ ENNReal.ofReal (sSup S ^ 2 / 2) + ENNReal.ofReal (sSup T ^ 2 / 2) :=
          add_le_add b1 b2
      _ = ENNReal.ofReal (sSup S ^ 2 / 2 + sSup T ^ 2 / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (e ^ 2 / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  have hpair1 : ∀ θ, F θ + F (θ + π / 2) ≤ ENNReal.ofReal (d ^ 2 / 2) := fun θ =>
    hpairG θ d hd (fun r hr h => hray θ r h hr) (fun s hs h => hray _ s h hs)
      (fun r s hr hs h1 h2 => hpair θ r s hr hs h1 h2)
  have he0 : 0 ≤ d ^ 2 - κ := by linarith
  have hpair2 : ∀ θ ∈ Icc θ₁ θ₂, F θ + F (θ + π / 2) ≤ ENNReal.ofReal ((d ^ 2 - κ) / 2) := by
    intro θ hθ
    have := hpairG θ √(d ^ 2 - κ) (Real.sqrt_nonneg _)
      (fun r hr h => Real.le_sqrt_of_sq_le (hdef₁ θ hθ r hr h))
      (fun s hs h => Real.le_sqrt_of_sq_le (hdef₂ θ hθ s hs h))
      (fun r s hr hs h1 h2 => by rw [Real.sq_sqrt he0]; exact hdef θ hθ r s hr hs h1 h2)
    rwa [Real.sq_sqrt he0] at this

  rw [hpolar]
  have hsplit : Ioo (-π) π = Ioo (-π) 0 ∪ (Ico 0 (π / 2) ∪ Ico (π / 2) π) := by
    ext θ; simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : θ < 0
      · left; exact ⟨h1, h⟩
      · right; by_cases h' : θ < π / 2
        · left; exact ⟨le_of_not_gt h, h'⟩
        · right; exact ⟨le_of_not_gt h', h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Real.pi_pos]
  have hshift : ∫⁻ θ in Ico (π / 2) π, F θ = ∫⁻ θ in Ico 0 (π / 2), F (θ + π / 2) := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self (μ := volume) _ (π / 2)]
    refine lintegral_congr fun θ => ?_
    by_cases h : θ ∈ Ico 0 (π / 2)
    · have h' : θ + π / 2 ∈ Ico (π / 2) π := by
        obtain ⟨h1, h2⟩ := h; constructor <;> linarith
      simp [Set.indicator, h, h']
    · have h' : θ + π / 2 ∉ Ico (π / 2) π := by
        intro ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩
      simp [Set.indicator, h, h']
  set I := Icc θ₁ θ₂ with hI
  have hIsub : I ⊆ Ico 0 (π / 2) := fun θ hθ => ⟨hθ₁.trans hθ.1, hθ.2.trans_lt hθ₂⟩
  have hbound : ∀ θ, F θ + F (θ + π / 2) ≤
      I.indicator (fun _ => ENNReal.ofReal ((d ^ 2 - κ) / 2)) θ +
        Iᶜ.indicator (fun _ => ENNReal.ofReal (d ^ 2 / 2)) θ := by
    intro θ
    by_cases h : θ ∈ I
    · simp only [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h),
        add_zero]
      exact hpair2 θ h
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), zero_add]
      exact hpair1 θ
  have hvolI : volume (Ico 0 (π / 2) ∩ I) = ENNReal.ofReal (θ₂ - θ₁) := by
    rw [Set.inter_eq_right.2 hIsub, Real.volume_Icc]
  have hvolIc : volume (Ico 0 (π / 2) ∩ Iᶜ) = ENNReal.ofReal (π / 2 - (θ₂ - θ₁)) := by
    rw [← Set.diff_eq, measure_diff hIsub measurableSet_Icc.nullMeasurableSet
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top), Real.volume_Ico, Real.volume_Icc,
      sub_zero, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ θ₂ - θ₁)]
  calc ∫⁻ θ in Ioo (-π) π, F θ
      ≤ (∫⁻ θ in Ioo (-π) 0, F θ) + ((∫⁻ θ in Ico 0 (π / 2), F θ) +
          ∫⁻ θ in Ico (π / 2) π, F θ) := by
        rw [hsplit]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ = (∫⁻ θ in Ico 0 (π / 2), F θ) + ∫⁻ θ in Ico 0 (π / 2), F (θ + π / 2) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo hneg, lintegral_zero, zero_add, hshift]
    _ ≤ ∫⁻ θ in Ico 0 (π / 2), (F θ + F (θ + π / 2)) := le_lintegral_add _ _
    _ ≤ ∫⁻ θ in Ico 0 (π / 2), (I.indicator (fun _ => ENNReal.ofReal ((d ^ 2 - κ) / 2)) θ +
          Iᶜ.indicator (fun _ => ENNReal.ofReal (d ^ 2 / 2)) θ) := lintegral_mono hbound
    _ = ENNReal.ofReal ((d ^ 2 - κ) / 2) * ENNReal.ofReal (θ₂ - θ₁) +
          ENNReal.ofReal (d ^ 2 / 2) * ENNReal.ofReal (π / 2 - (θ₂ - θ₁)) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
          lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Icc.compl,
          setLIntegral_const, setLIntegral_const, Measure.restrict_apply measurableSet_Icc,
          Measure.restrict_apply measurableSet_Icc.compl, Set.inter_comm, hvolI,
          Set.inter_comm, hvolIc]
    _ = ENNReal.ofReal (π * d ^ 2 / 4 - κ * (θ₂ - θ₁) / 2) := by
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith))
            (mul_nonneg (by positivity) (by linarith))]
        congr 1; ring

lemma pair_deficit_alg {R d B s r G cψ sψ cδ sδ sθ : ℝ} (hR : 0 < R) (hG0 : 0 < G)
    (hGdef : 4 * R ^ 2 - d ^ 2 = G) (hd0 : 0 < d) (hBd : B ≤ d)
    (hψ1 : sψ ^ 2 + cψ ^ 2 = 1) (hδ1 : sδ ^ 2 + cδ ^ 2 = 1)
    (hcψ : 0 ≤ cψ) (hψ : cψ ≤ sψ) (hsψ : 1 / 2 ≤ sψ) (hcψ1 : cψ ≤ 1) (hcδ1 : cδ ≤ 1)
    (hδs : sδ ≤ G / (4 * d ^ 2)) (hδc : 1 - cδ ≤ G / (32 * R ^ 2)) (hsδ : 0 ≤ sδ)
    (hs : 0 ≤ s) (hsd : s ≤ d) (hBψ : B = 2 * R * sψ) (hsθdef : sψ * cδ - cψ * sδ = sθ)
    (hr2 : r ^ 2 ≤ 4 * R ^ 2 * sθ ^ 2) (hq1 : s ^ 2 + B ^ 2 - 2 * s * B * sδ ≤ d ^ 2) :
    r ^ 2 + s ^ 2 ≤ d ^ 2 - sδ * G / 8 := by
  set X := 2 * R * cψ with hX
  have hX2 : X ^ 2 = 4 * R ^ 2 - B ^ 2 := by rw [hX, hBψ]; linear_combination 4 * R ^ 2 * hψ1
  have hX0 : 0 ≤ X := by positivity
  have hX2R : X ≤ 2 * R := by rw [hX]; nlinarith only [hcψ1, hR]
  have hsB : 2 * s * B * sδ ≤ G / 2 := by
    have h1 : s * B ≤ d ^ 2 := by nlinarith only [hsd, hBd, hs, hd0]
    have h2 : sδ * (4 * d ^ 2) ≤ G := by rwa [le_div_iff₀ (by positivity)] at hδs
    nlinarith only [h1, h2, hsδ, hd0]
  have hsX : s ^ 2 ≤ X ^ 2 - G / 2 := by linarith only [hsB, hq1, hX2, hGdef]
  have hGR : G ≤ 4 * R ^ 2 := by nlinarith only [hGdef, hd0]
  have hsX' : s ≤ X - G / (8 * R) := by
    have hGX : G / (8 * R) ≤ X := by
      have h1 : G / 2 ≤ X ^ 2 := by nlinarith only [hsX, hs]
      have h2 : (G / (8 * R)) ^ 2 ≤ G / 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        nlinarith only [hGR, hG0, hR]
      nlinarith only [h1, h2, hX0]
    have hY : s ^ 2 ≤ (X - G / (8 * R)) ^ 2 := by
      have e : (X - G / (8 * R)) ^ 2 = X ^ 2 - X * G / (4 * R) + (G / (8 * R)) ^ 2 := by
        field_simp; ring
      have : X * G / (4 * R) ≤ G / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hX2R, hG0, hR]
      nlinarith only [e, this, hsX, sq_nonneg (G / (8 * R))]
    exact (pow_le_pow_iff_left₀ hs (by linarith) two_ne_zero).1 hY
  have hc' : 2 * R * (1 - cδ) ≤ G / (16 * R) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hδc
    nlinarith only [hδc]
  have key : G / (32 * R) ≤ R * (sψ ^ 2 - cψ ^ 2) * sδ + 2 * R * sψ * cψ * cδ - sψ * s := by
    have h1 : 0 ≤ R * (sψ ^ 2 - cψ ^ 2) * sδ := by
      have : 0 ≤ sψ ^ 2 - cψ ^ 2 := by nlinarith only [hψ, hcψ]
      positivity
    have h2 : sψ * (G / (8 * R) - 2 * R * cψ * (1 - cδ)) ≤ 2 * R * sψ * cψ * cδ - sψ * s := by
      have : sψ * (G / (8 * R) - 2 * R * cψ * (1 - cδ)) =
          2 * R * sψ * cψ * cδ - sψ * (X - G / (8 * R)) := by rw [hX]; ring
      rw [this]
      nlinarith only [hsX', hsψ]
    have h3 : G / (16 * R) ≤ G / (8 * R) - 2 * R * cψ * (1 - cδ) := by
      have : 2 * R * cψ * (1 - cδ) ≤ 2 * R * (1 - cδ) := by
        have : 0 ≤ 1 - cδ := by linarith
        have : 0 ≤ 2 * R * (1 - cδ) := by positivity
        nlinarith only [this, hcψ1]
      have e : G / (8 * R) - G / (16 * R) = G / (16 * R) := by field_simp; ring
      linarith
    have h4 : G / (32 * R) ≤ sψ * (G / (16 * R)) := by
      have e : G / (32 * R) = 1 / 2 * (G / (16 * R)) := by field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hsψ (by positivity)
    have h5 : sψ * (G / (16 * R)) ≤ sψ * (G / (8 * R) - 2 * R * cψ * (1 - cδ)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  have hident : 4 * R ^ 2 * sθ ^ 2 - B ^ 2 =
      4 * R * sδ * (R * (cψ ^ 2 - sψ ^ 2) * sδ - 2 * R * sψ * cψ * cδ) := by
    rw [← hsθdef, hBψ]
    linear_combination (4 * R ^ 2 * sψ ^ 2) * hδ1
  have hfinal : r ^ 2 + s ^ 2 ≤ d ^ 2 - 4 * R * sδ * (R * (sψ ^ 2 - cψ ^ 2) * sδ +
      2 * R * sψ * cψ * cδ - sψ * s) := by
    rw [hBψ] at hq1 hident
    linear_combination hr2 + hq1 + hident
  have : 4 * R * sδ * (G / (32 * R)) = sδ * G / 8 := by field_simp; ring
  nlinarith only [mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 4 * R * sδ), hfinal, this]

lemma pair_deficit_geom {R d B ψ δ r s : ℝ} (hR : 0 < R)
    (hG : d ^ 2 < 4 * R ^ 2) (hB : 0 < B) (hcψ : 0 ≤ Real.cos ψ)
    (hψ : Real.cos ψ ≤ Real.sin ψ)
    (hbO : (B * Real.cos ψ) ^ 2 + (B * Real.sin ψ - R) ^ 2 = R ^ 2) (hBd : B ≤ d)
    (hδs : Real.sin δ ≤ (4 * R ^ 2 - d ^ 2) / (4 * d ^ 2))
    (hδc : 1 - Real.cos δ ≤ (4 * R ^ 2 - d ^ 2) / (32 * R ^ 2))
    (hsδ : 0 ≤ Real.sin δ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hsd : s ≤ d)
    (hp : (r * Real.cos (ψ - δ)) ^ 2 + (r * Real.sin (ψ - δ) - R) ^ 2 ≤ R ^ 2)
    (hq : (s * Real.cos (ψ - δ + π / 2) - B * Real.cos ψ) ^ 2 +
      (s * Real.sin (ψ - δ + π / 2) - B * Real.sin ψ) ^ 2 ≤ d ^ 2) :
    r ^ 2 + s ^ 2 ≤ d ^ 2 - Real.sin δ * (4 * R ^ 2 - d ^ 2) / 8 := by
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hq
  rw [Real.cos_sub] at hp hq
  rw [Real.sin_sub] at hp hq
  have hψ1 := Real.sin_sq_add_cos_sq ψ
  have hδ1 := Real.sin_sq_add_cos_sq δ
  generalize Real.cos ψ = cψ at *
  generalize Real.sin ψ = sψ at *
  generalize Real.cos δ = cδ at *
  generalize Real.sin δ = sδ at *
  generalize hGdef : 4 * R ^ 2 - d ^ 2 = G at *
  have hG0 : 0 < G := by linarith
  have hd0 : 0 < d := hB.trans_le hBd
  have e1 : (cψ * cδ + sψ * sδ) ^ 2 + (sψ * cδ - cψ * sδ) ^ 2 = 1 := by
    linear_combination (sδ ^ 2 + cδ ^ 2) * hψ1 + hδ1
  have e2 : sψ * (cψ * cδ + sψ * sδ) - cψ * (sψ * cδ - cψ * sδ) = sδ := by
    linear_combination sδ * hψ1

  have hBψ : B = 2 * R * sψ := by
    have : B * (B - 2 * R * sψ) = 0 := by linear_combination hbO - B ^ 2 * hψ1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hsψ : 1 / 2 ≤ sψ := by
    have h1 : cψ ^ 2 ≤ sψ ^ 2 := by nlinarith only [hψ, hcψ]
    nlinarith only [h1, hψ1, hψ, hcψ]
  have hcψ1 : cψ ≤ 1 := by nlinarith only [hψ1, hcψ]
  have hcδ1 : cδ ≤ 1 := by nlinarith only [hδ1]

  generalize hsθdef : sψ * cδ - cψ * sδ = sθ at *
  have hr1 : r ^ 2 ≤ 2 * R * sθ * r := by linear_combination hp - r ^ 2 * e1
  have hr2 : r ^ 2 ≤ 4 * R ^ 2 * sθ ^ 2 := by
    rcases hr.lt_or_eq with h | h
    · have : r ≤ 2 * R * sθ := le_of_mul_le_mul_right (by linarith only [hr1]) h
      nlinarith only [this, hr]
    · rw [← h]; nlinarith only [sq_nonneg (R * sθ)]

  have hq1 : s ^ 2 + B ^ 2 - 2 * s * B * sδ ≤ d ^ 2 := by
    linear_combination hq - s ^ 2 * e1 - B ^ 2 * hψ1 + 2 * s * B * e2
  have := pair_deficit_alg hR hG0 hGdef hd0 hBd hψ1 hδ1 hcψ hψ hsψ hcψ1 hcδ1 hδs hδc hsδ hs
    hsd hBψ hsθdef hr2 hq1
  linarith only [this]

lemma exists_angle_of_le {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hβ₂ : 0 < β₂) :
    ∃ ψ : ℝ, β₁ = √(β₁ ^ 2 + β₂ ^ 2) * Real.cos ψ ∧ β₂ = √(β₁ ^ 2 + β₂ ^ 2) * Real.sin ψ ∧
      π / 4 ≤ ψ ∧ ψ ≤ π / 2 ∧ 0 ≤ Real.cos ψ ∧ Real.cos ψ ≤ Real.sin ψ := by
  set B := √(β₁ ^ 2 + β₂ ^ 2) with hB
  have hB0 : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hB2 : B ^ 2 = β₁ ^ 2 + β₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hle : β₁ / B ≤ 1 := by
    rw [div_le_one hB0]
    nlinarith [sq_nonneg β₂]
  have hcos : Real.cos (Real.arccos (β₁ / B)) = β₁ / B :=
    Real.cos_arccos (by linarith [div_nonneg hβ₁ hB0.le]) hle
  have hsin : Real.sin (Real.arccos (β₁ / B)) = β₂ / B := by
    rw [Real.sin_arccos]
    have : 1 - (β₁ / B) ^ 2 = (β₂ / B) ^ 2 := by
      field_simp; linarith
    rw [this, Real.sqrt_sq (div_nonneg hβ₂.le hB0.le)]
  refine ⟨Real.arccos (β₁ / B), ?_, ?_, ?_, Real.arccos_le_pi_div_two.2 (div_nonneg hβ₁ hB0.le),
    ?_, ?_⟩
  · rw [hcos]; field_simp
  · rw [hsin]; field_simp
  · by_contra h
    push_neg at h
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (Real.arccos_nonneg _)
      (by linarith [Real.pi_pos]) h
    have h2 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos, Real.arccos_nonneg (β₁ / B)]) (by linarith [Real.pi_pos]) h
    rw [Real.cos_pi_div_four] at h1
    rw [Real.sin_pi_div_four] at h2
    rw [hcos] at h1; rw [hsin] at h2
    have : β₁ / B ≤ β₂ / B := div_le_div_of_nonneg_right hβ hB0.le
    linarith
  · rw [hcos]; positivity
  · rw [hcos, hsin]; exact div_le_div_of_nonneg_right hβ hB0.le

theorem volume_le_of_circumradius_normalized {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {d R β₁ β₂ : ℝ}
    (hdist : ∀ p ∈ A, ∀ q ∈ A, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ d ^ 2)
    (hsub : ∀ p ∈ A, p.1 ^ 2 + (p.2 - R) ^ 2 ≤ R ^ 2)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ A) (hb : (β₁, β₂) ∈ A) (hβ₁ : 0 ≤ β₁) (hβ₂ : R ≤ β₂)
    (hbO : β₁ ^ 2 + (β₂ - R) ^ 2 = R ^ 2) (hR : 0 < R) (hRd : R ≤ d)
    (hG : d ^ 2 < 4 * R ^ 2) :
    volume A ≤ ENNReal.ofReal (π * d ^ 2 / 4 -
      Real.sin ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2) / 2) * (4 * R ^ 2 - d ^ 2) *
        ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2)) / 32) := by
  have hd0 : 0 < d := hR.trans_le hRd
  have hβ : β₁ ≤ β₂ := by nlinarith
  obtain ⟨ψ, hb1, hb2, hψ4, hψ2, hcψ, hψ⟩ := exists_angle_of_le hβ₁ hβ (hR.trans_le hβ₂)
  set B := √(β₁ ^ 2 + β₂ ^ 2) with hB
  have hB0 : 0 < B := Real.sqrt_pos.2 (by nlinarith)
  have hBd : B ≤ d := by
    have := hdist _ hb _ h0
    simp only [sub_zero] at this
    exact Real.sqrt_le_iff.2 ⟨hd0.le, this⟩
  have hbO' : (B * Real.cos ψ) ^ 2 + (B * Real.sin ψ - R) ^ 2 = R ^ 2 := by
    rw [← hb1, ← hb2]; exact hbO
  set G := 4 * R ^ 2 - d ^ 2 with hGdef
  set δ₀ := G / (16 * d ^ 2) with hδ₀
  have hG0 : 0 < G := by linarith
  have hR2 : R ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hR.le hRd 2
  have hGup : G ≤ 3 * d ^ 2 := by linarith
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδ₀up : δ₀ ≤ 3 / 16 := by rw [hδ₀, div_le_iff₀ (by positivity)]; linarith
  have hδ₀s : δ₀ ≤ G / (4 * d ^ 2) := by
    rw [hδ₀]; exact div_le_div_of_nonneg_left hG0.le (by positivity) (by linarith)
  have hδ₀c : δ₀ ^ 2 / 2 ≤ G / (32 * R ^ 2) := by
    rw [hδ₀, div_pow, le_div_iff₀ (by positivity)]
    rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : G * R ^ 2 ≤ 3 * d ^ 2 * d ^ 2 := by
      have := mul_le_mul hGup hR2 (by positivity) (by positivity); linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hG0.le]
  set κ := Real.sin (δ₀ / 2) * G / 8 with hκ
  have hsin0 : 0 ≤ Real.sin (δ₀ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hκd : κ ≤ d ^ 2 := by
    have := Real.sin_le_one (δ₀ / 2)
    have : κ ≤ 1 * G / 8 := by rw [hκ]; gcongr
    linarith
  have hP : ∀ r θ : ℝ, (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := fun r θ => by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have hray : ∀ θ r, (r * Real.cos θ, r * Real.sin θ) ∈ A → 0 ≤ r → r ≤ d := by
    intro θ r h hr
    have := hdist _ h _ h0
    simp only [sub_zero, hP] at this
    exact (pow_le_pow_iff_left₀ hr hd0.le two_ne_zero).1 this

  have hgeom : ∀ θ ∈ Icc (ψ - δ₀) (ψ - δ₀ / 2), ∀ r s, 0 ≤ r → 0 ≤ s →
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ - R) ^ 2 ≤ R ^ 2 →
      (s * Real.cos (θ + π / 2) - β₁) ^ 2 + (s * Real.sin (θ + π / 2) - β₂) ^ 2 ≤ d ^ 2 →
      s ≤ d → r ^ 2 + s ^ 2 ≤ d ^ 2 - κ := by
    intro θ hθ r s hr hs hp hq hsd
    have hδ1 : δ₀ / 2 ≤ ψ - θ := by linarith [hθ.2]
    have hδ2 : ψ - θ ≤ δ₀ := by linarith [hθ.1]
    have hθe : ψ - (ψ - θ) = θ := by ring
    have hsδ0 : 0 ≤ Real.sin (ψ - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hδs : Real.sin (ψ - θ) ≤ G / (4 * d ^ 2) :=
      (Real.sin_le (by linarith)).trans (hδ2.trans hδ₀s)
    have hδc : 1 - Real.cos (ψ - θ) ≤ G / (32 * R ^ 2) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := ψ - θ)
      have h2 : (ψ - θ) ^ 2 ≤ δ₀ ^ 2 := pow_le_pow_left₀ (by linarith) hδ2 2
      linarith
    have hp' : (r * Real.cos (ψ - (ψ - θ))) ^ 2 + (r * Real.sin (ψ - (ψ - θ)) - R) ^ 2 ≤ R ^ 2 := by
      rw [hθe]; exact hp
    have hq' : (s * Real.cos (ψ - (ψ - θ) + π / 2) - B * Real.cos ψ) ^ 2 +
        (s * Real.sin (ψ - (ψ - θ) + π / 2) - B * Real.sin ψ) ^ 2 ≤ d ^ 2 := by
      rw [hθe, ← hb1, ← hb2]; exact hq
    have h := pair_deficit_geom hR hG hB0 hcψ hψ hbO' hBd hδs hδc hsδ0 hr hs hsd hp' hq'
    have hmono : Real.sin (δ₀ / 2) ≤ Real.sin (ψ - θ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_gt_three]) hδ1
    have : Real.sin (δ₀ / 2) * G / 8 ≤ Real.sin (ψ - θ) * G / 8 := by gcongr
    linarith
  have hfinal := volume_le_of_pair_deficit hA (d := d) (κ := κ) (θ₁ := ψ - δ₀)
    (θ₂ := ψ - δ₀ / 2) hd0.le hκd (by linarith [Real.pi_gt_three]) (by linarith)
    (by linarith)
    (fun p hp => by nlinarith [hsub p hp, sq_nonneg p.1])
    (fun θ r h hr => hray θ r h hr.le)
    (fun θ r s hr hs h1 h2 => by
      have := hdist _ h1 _ h2
      rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this
      linear_combination this - (r ^ 2 + s ^ 2) * Real.sin_sq_add_cos_sq θ)
    (fun θ hθ r s hr hs h1 h2 => hgeom θ hθ r s hr.le hs.le (hsub _ h1) (hdist _ h2 _ hb)
      (hray _ s h2 hs.le))
    (fun θ hθ r hr h1 => by
      have := hgeom θ hθ r 0 hr.le le_rfl (hsub _ h1)
        (by have := hdist _ hb _ h0; simp only [sub_zero] at this; simpa using this) hd0.le
      linarith)
    (fun θ hθ s hs h2 => by
      have := hgeom θ hθ 0 s le_rfl hs.le (by simp) (hdist _ h2 _ hb) (hray _ s h2 hs.le)
      linarith)
  refine hfinal.trans (le_of_eq ?_)
  congr 1
  rw [hκ]; ring

lemma exists_coord_isometry (a O b : Plane) {R : ℝ} (hR : dist a O = R) :
    ∃ Φ : Plane → ℝ × ℝ, MeasurePreserving Φ volume volume ∧ Continuous Φ ∧
      (∀ x y, ((Φ x).1 - (Φ y).1) ^ 2 + ((Φ x).2 - (Φ y).2) ^ 2 = dist x y ^ 2) ∧
      Φ a = (0, 0) ∧ Φ O = (0, R) ∧ 0 ≤ (Φ b).1 := by
  set w : Plane := R • EuclideanSpace.single 1 1 with hw
  have hnorm : ‖O - a‖ = ‖w‖ := by
    rw [hw, norm_smul, PiLp.norm_single, norm_one, mul_one, ← dist_eq_norm, dist_comm,
      hR, Real.norm_eq_abs, abs_of_nonneg (hR ▸ dist_nonneg)]
  set ρ := Submodule.reflection (ℝ ∙ ((O - a) - w))ᗮ with hρ
  have hρv : ρ (O - a) = w := Submodule.reflection_sub hnorm
  set e : Plane → ℝ × ℝ := fun p => (p 0, p 1) with he
  have hepres : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))
  set Ψ : Plane → ℝ × ℝ := fun x => e (ρ (x - a)) with hΨ
  have hΨpres : MeasurePreserving Ψ volume volume :=
    hepres.comp (ρ.measurePreserving.comp (measurePreserving_sub_right volume a))
  have hΨc : Continuous Ψ := by
    have : Continuous e := by fun_prop
    exact this.comp (ρ.continuous.comp (continuous_id.sub continuous_const))
  have hΨd : ∀ x y, ((Ψ x).1 - (Ψ y).1) ^ 2 + ((Ψ x).2 - (Ψ y).2) ^ 2 = dist x y ^ 2 := by
    intro x y
    have h1 := dist_sq_coord (ρ (x - a)) (ρ (y - a))
    rw [LinearIsometryEquiv.dist_map, dist_sub_right] at h1
    rw [h1]
  have hΨa : Ψ a = (0, 0) := by simp [hΨ, he]
  have hΨO : Ψ O = (0, R) := by
    simp only [hΨ, he, hρv, hw]
    simp
  by_cases hb : 0 ≤ (Ψ b).1
  · exact ⟨Ψ, hΨpres, hΨc, hΨd, hΨa, hΨO, hb⟩
  · set σ : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2) with hσ
    have hσpres : MeasurePreserving σ volume volume := by
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (MeasurePreserving.id (volume : Measure ℝ))
    refine ⟨σ ∘ Ψ, hσpres.comp hΨpres, (by fun_prop : Continuous σ).comp hΨc, fun x y => ?_,
      ?_, ?_, ?_⟩
    · simp only [Function.comp, hσ]
      rw [← hΨd x y]; ring
    · simp [hΨa, hσ]
    · simp [hΨO, hσ]
    · simp only [Function.comp, hσ]; linarith

theorem volume_le_of_circumradius {K : Set Plane} (hK : IsCompact K) {d R : ℝ} {O a b : Plane}
    (hdist : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ d) (hsub : ∀ x ∈ K, dist x O ≤ R)
    (ha : a ∈ K) (hb : b ∈ K) (haO : dist a O = R) (hbO : dist b O = R)
    (hab : inner ℝ (b - O) (a - O) ≤ 0) (hRd : R ≤ d) (hG : d ^ 2 < 4 * R ^ 2) :
    volume K ≤ ENNReal.ofReal (π * d ^ 2 / 4 -
      Real.sin ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2) / 2) * (4 * R ^ 2 - d ^ 2) *
        ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2)) / 32) := by
  have hd0 : 0 ≤ d := (dist_self a).symm.le.trans (hdist a ha a ha)
  have hR : 0 < R := by
    rcases (haO ▸ dist_nonneg : 0 ≤ R).lt_or_eq with h | h
    · exact h
    · rw [← h] at hG; nlinarith
  obtain ⟨Φ, hΦpres, hΦc, hΦd, hΦa, hΦO, hΦb⟩ := exists_coord_isometry a O b haO
  have hinj : Function.Injective Φ := by
    intro x y h
    have := hΦd x y
    rw [h, sub_self, sub_self] at this
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg (dist x y)]))
  set A := Φ '' K with hAdef
  have hAc : IsCompact A := hK.image hΦc
  have hvol : volume K = volume A := by
    rw [← hΦpres.measure_preimage hAc.isClosed.measurableSet.nullMeasurableSet, hAdef,
      hinj.preimage_image]
  rw [hvol]

  have hab2 : 2 * R ^ 2 ≤ dist b a ^ 2 := by
    rw [dist_eq_norm, show b - a = (b - O) - (a - O) by abel, norm_sub_sq_real, ← dist_eq_norm,
      ← dist_eq_norm, hbO, haO]
    linarith
  have hβ := hΦd b O
  have hβa := hΦd b a
  rw [hΦO, hbO] at hβ
  rw [hΦa] at hβa
  simp only [sub_zero] at hβ hβa
  refine volume_le_of_circumradius_normalized hAc.isClosed.measurableSet (β₁ := (Φ b).1)
    (β₂ := (Φ b).2) ?_ ?_ (hΦa ▸ mem_image_of_mem Φ ha) (mem_image_of_mem Φ hb) hΦb ?_ hβ hR hRd hG
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hΦd x y]
    exact pow_le_pow_left₀ dist_nonneg (hdist x hx y hy) 2
  · rintro _ ⟨x, hx, rfl⟩
    have := hΦd x O
    rw [hΦO] at this
    simp only [sub_zero] at this
    rw [this]
    exact pow_le_pow_left₀ dist_nonneg (hsub x hx) 2
  · nlinarith

lemma exists_circumcenter {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ O : Plane, ∃ R : ℝ, (∀ x ∈ K, dist x O ≤ R) ∧ (∀ O' : Plane, ∃ x ∈ K, R ≤ dist x O') ∧
      ∃ a ∈ K, ∃ b ∈ K, dist a O = R ∧ dist b O = R ∧ inner ℝ (b - O) (a - O) ≤ 0 := by
  have hmax : ∀ O : Plane, ∃ x ∈ K, ∀ y ∈ K, dist y O ≤ dist x O := fun O =>
    hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  choose g hgK hg using hmax
  set f : Plane → ℝ := fun O => dist (g O) O with hf
  have hlip : LipschitzWith 1 f := LipschitzWith.of_le_add fun O O' => by
    have h1 := hg O' (g O) (hgK O)
    have h2 := dist_triangle (g O) O' O
    simp only [hf]; rw [dist_comm O' O] at h2; linarith
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨O, hO, hOmin⟩ := (isCompact_closedBall x0 (f x0)).exists_isMinOn
    ⟨x0, Metric.mem_closedBall_self (dist_nonneg)⟩ hlip.continuous.continuousOn
  have hglob : ∀ O', f O ≤ f O' := by
    intro O'
    have h3 : f O ≤ f x0 := isMinOn_iff.1 hOmin x0 (Metric.mem_closedBall_self dist_nonneg)
    by_cases h : O' ∈ Metric.closedBall x0 (f x0)
    · exact isMinOn_iff.1 hOmin O' h
    · have h1 : f x0 < dist O' x0 := not_le.1 h
      have h2 : dist x0 O' ≤ f O' := hg O' x0 hx0
      rw [dist_comm] at h1
      linarith
  refine ⟨O, f O, hg O, fun O' => ⟨g O', hgK O', hglob O'⟩, g O, hgK O, ?_⟩

  set u := g O - O with hu
  set x : ℕ → Plane := fun n => g (O + (1 / ((n : ℝ) + 1)) • u) with hx
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := x) (fun n => hgK _)
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have key : ∀ n : ℕ, inner ℝ (x n - O) u ≤ (1 / ((n : ℝ) + 1)) * ‖u‖ ^ 2 / 2 ∧
      f O - (1 / ((n : ℝ) + 1)) * ‖u‖ ≤ dist (x n) O := by
    intro n
    set t : ℝ := 1 / ((n : ℝ) + 1)
    have ht0 : 0 < t := by positivity
    have hR : f O ≤ dist (x n) (O + t • u) := hglob _
    have hxO : dist (x n) O ≤ f O := hg O _ (hgK _)
    constructor
    · have e : dist (x n) (O + t • u) ^ 2 = dist (x n) O ^ 2 - 2 * t * inner ℝ (x n - O) u +
          t ^ 2 * ‖u‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, show x n - (O + t • u) = (x n - O) - t • u by abel,
          norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        ring
      have h1 : dist (x n) O ^ 2 ≤ dist (x n) (O + t • u) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg (hxO.trans hR) 2
      have : 2 * t * inner ℝ (x n - O) u ≤ t ^ 2 * ‖u‖ ^ 2 := by linarith
      have : t * (2 * inner ℝ (x n - O) u) ≤ t * (t * ‖u‖ ^ 2) := by linarith
      have := le_of_mul_le_mul_left this ht0
      linarith
    · have h1 := dist_triangle (x n) O (O + t • u)
      have h2 : dist O (O + t • u) = t * ‖u‖ := by
        rw [dist_eq_norm, show O - (O + t • u) = -(t • u) by abel, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht0]
      linarith
  refine ⟨b, hb, rfl, ?_, ?_⟩
  · apply le_antisymm (hg O b hb)
    have hc : Tendsto (fun n => dist ((x ∘ φ) n) O) atTop (𝓝 (dist b O)) :=
      hlim.dist tendsto_const_nhds
    have hr : Tendsto (fun n => f O - (1 / ((φ n : ℝ) + 1)) * ‖u‖) atTop
        (𝓝 (f O - 0 * ‖u‖)) :=
      tendsto_const_nhds.sub (ht.mul tendsto_const_nhds)
    simp only [zero_mul, sub_zero] at hr
    exact le_of_tendsto_of_tendsto' hr hc fun n => (key (φ n)).2
  · have hc : Tendsto (fun n => inner ℝ ((x ∘ φ) n - O) u) atTop (𝓝 (inner ℝ (b - O) u)) :=
      (hlim.sub tendsto_const_nhds).inner tendsto_const_nhds
    have hr : Tendsto (fun n => (1 / ((φ n : ℝ) + 1)) * ‖u‖ ^ 2 / 2) atTop
        (𝓝 (0 * ‖u‖ ^ 2 / 2)) :=
      (ht.mul tendsto_const_nhds).div_const 2
    simp only [zero_mul, zero_div] at hr
    exact le_of_tendsto_of_tendsto' hc hr fun n => (key (φ n)).1

lemma card_mul_le_volume_union {X : Finset Plane} (hX : IsSeparated X) :
    ENNReal.ofReal (X.card * (√3 / 2)) ≤ volume (⋃ p ∈ X, Metric.closedBall p 1) := by
  have hdisj : (X : Set Plane).PairwiseDisjoint (voronoiCell X) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro z hzp hzq
    have a := hzp.2 q hq (Ne.symm hpq)
    have b := hzq.2 p hp hpq
    linarith
  have hsub : (⋃ p ∈ X, voronoiCell X p) ⊆ ⋃ p ∈ X, Metric.closedBall p 1 := by
    refine iUnion₂_mono fun p _ z hz => Metric.mem_closedBall.2 ?_
    have h := hz.1
    have : dist z p < 1 := by nlinarith [dist_nonneg (x := z) (y := p)]
    exact this.le
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj fun p _ => measurableSet_voronoiCell X p] at hvol
  have hcard : X.card • ENNReal.ofReal (√3 / 2) ≤ ∑ p ∈ X, volume (voronoiCell X p) :=
    Finset.card_nsmul_le_sum _ _ _ fun p hp => volume_voronoiCell_ge hX hp
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcard
  exact hcard.trans hvol

lemma deficit_lower_bound {d R η' : ℝ} (hd : 0 < d) (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 2)
    (h2R : d * (1 + η') < 2 * R) (hRd : R ≤ d) :
    Real.sin (η' / 16) * η' ^ 2 / 128 * d ^ 2 ≤
      Real.sin ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2) / 2) * (4 * R ^ 2 - d ^ 2) *
        ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2)) / 32 := by
  have hG : d ^ 2 * (1 + 2 * η') ≤ 4 * R ^ 2 := by
    nlinarith [mul_self_lt_mul_self (by positivity) h2R, sq_nonneg η', sq_nonneg d]
  have hR2 : R ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by nlinarith) hRd 2
  generalize hGdef : 4 * R ^ 2 - d ^ 2 = G
  have hGlow : 2 * η' * d ^ 2 ≤ G := by rw [← hGdef]; linarith
  have hGup : G ≤ 3 * d ^ 2 := by rw [← hGdef]; linarith
  generalize hδ₀ : G / (16 * d ^ 2) = δ₀
  have hδlow : η' / 8 ≤ δ₀ := by
    rw [← hδ₀, le_div_iff₀ (by positivity)]; linarith
  have hδup : δ₀ ≤ 3 / 16 := by
    rw [← hδ₀, div_le_iff₀ (by positivity)]; linarith
  have hsin0 : 0 < Real.sin (η' / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hsin : Real.sin (η' / 16) ≤ Real.sin (δ₀ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_three]) (by linarith)
  have h2 : Real.sin (η' / 16) * (2 * η' * d ^ 2) ≤ Real.sin (δ₀ / 2) * G :=
    mul_le_mul hsin hGlow (by positivity) (hsin0.le.trans hsin)
  have h3 : Real.sin (η' / 16) * (2 * η' * d ^ 2) * (η' / 8) ≤ Real.sin (δ₀ / 2) * G * δ₀ :=
    mul_le_mul h2 hδlow (by positivity) (mul_nonneg (hsin0.le.trans hsin)
      ((by positivity : (0 : ℝ) ≤ 2 * η' * d ^ 2).trans hGlow))
  linarith only [h3]

end Erdos99
end

end Roundness
