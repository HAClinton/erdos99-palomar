/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
/-
This file contains declarations and passages of
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core02.lean (sections Isodiametric and Density, lines 6281 to 7047) and Erdos99Proof/Core01.lean (five declarations)
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: converted from Lean 4.35.0-rc2 with the module system to Lean 4.33.1 without it;
namespace changed; two lines of one proof replaced because they fail with the pinned Mathlib;
two unused declarations removed. The comment below the first lines of the file says which text is new.
-/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib

@[expose] public section

/-!
# Erdős 99: the sharp density bound for separated sets (workstream experiment E-18)

A finite set `A` of the plane whose distinct points are at distance at least 1 has
`|A| ≤ (π/(2√3)) (diam A + 2) ^ 2` (`card_le_density_mul_sq`). Expanded, with `c = π/(2√3)` and
`D = diam A`: `|A| ≤ c D ^ 2 + 4 c D + 4 c` (`card_le_density`, `card_le_density_of_hasMinDist1`),
and `|A| ≤ c D ^ 2 + 8 c D` if `A` has at least two points (`card_le_density_of_two_le`). Hence
`diam A ≥ √((2√3/π) |A|) - 2` (`sqrt_card_le_diam_add_two`,
`sqrt_sub_two_le_diam_of_hasMinDist1`). With `E99.UpperBound.density_le_card_of_isMinOn` a
minimizer of the target with `n` points has `c D ^ 2 + 1 ≤ n ≤ c (D + 2) ^ 2`.

Also in the file, as stated by Stewart (`Plane` is the plane of the target, `diam X` is
`Metric.diam` of the set, `IsSeparated X` says that distinct points are at distance at least 1):
* `volume_le_of_isCompact`: the isodiametric inequality in the plane. A compact nonempty set with
  all distances at most `d` has area at most `π d ^ 2 / 4`.
* `volume_voronoiCell_ge`: in a separated set `X` every point `p` owns the cell `voronoiCell X p`
  (the points nearer than `1/√3` to `p` and nearer to `p` than to any other point of `X`), and its
  area is at least `√3 / 2`.
* `card_mul_le_of_separated`: `|X| (√3/2) ≤ π (diam X + 2) ^ 2 / 4` for nonempty separated `X`.
* `card_le_density_of_separated`: `|X| ≤ c (diam X) ^ 2 + 8 c diam X` for `|X| ≥ 2`.

Method: the cells are disjoint and lie in the union of the closed unit balls around the points,
a compact set in which all distances are at most `diam X + 2`. The isodiametric inequality bounds
its area.

Source: sections `Isodiametric` and `Density` of `Erdos99Proof/Core02.lean` (lines 6281 to 7047)
and five declarations of `Erdos99Proof/Core01.lean` in the Lean development of Naveen Stewart
(repository Naveen18888/Erdos-99-Partial, commit d2bab08b0fbd5537310ec2e859107bbc042dd64d,
Apache-2.0, written for Lean 4.35.0-rc2). Changes made for this file: the module-system lines;
the namespace (`Erdos99` became `E99.DensityBound`); two lines in the proof of
`volume_cellSet_ge`, where `convert this using 1; ext θ; simp [Finset.sum_apply]` fails with the
pinned Mathlib and was replaced by `rw [Finset.sum_fn] at this; exact this`; two declarations
outside the dependency closure were removed (`det2`, `volume_convexHull_le`). The section
`Target` at the end is new. Ported by the E-18 agent of the Erdős 99 workstream.

Check: `python3 oma_local_check.py lemmas DensityBound.lean` on 29 Nov 2026 ended with
`PASSED: compiles as on the site; every declaration uses only propext, Classical.choice, Quot.sound`
-/

namespace E99.DensityBound

section Basic

open scoped BigOperators Real
open Filter

noncomputable section

open Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsSeparated (X : Finset Plane) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y

def diam (X : Finset Plane) : ℝ := Metric.diam (X : Set Plane)

lemma dist_le_diam {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X) :
    dist x y ≤ diam X :=
  Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy

def cDensity : ℝ := π / (2 * Real.sqrt 3)

end

end Basic

section DiamGraph

open scoped BigOperators Real
open Filter

noncomputable section

open Classical

lemma dist_sq_coord (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

end

end DiamGraph

section Isodiametric

open scoped Real
open MeasureTheory Set

noncomputable section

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

end

end Isodiametric

section Density

open Real MeasureTheory Set

noncomputable section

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
    rw [Finset.sum_fn] at this; exact this
  have hSA : IntervalIntegrable (fun θ => ∑ y ∈ Y, capAct y θ) volume (-π) π := by
    have := IntervalIntegrable.sum Y hAi
    rw [Finset.sum_fn] at this; exact this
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

theorem card_mul_le_of_separated {X : Finset Plane} (hX : IsSeparated X) (hne : X.Nonempty) :
    (X.card : ℝ) * (√3 / 2) ≤ π * (diam X + 2) ^ 2 / 4 := by
  have hdisj : (X : Set Plane).PairwiseDisjoint (voronoiCell X) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro z hzp hzq
    have a := hzp.2 q hq (Ne.symm hpq)
    have b := hzq.2 p hp hpq
    linarith
  set K := ⋃ p ∈ X, Metric.closedBall p 1 with hK
  have hKc : IsCompact K := X.finite_toSet.isCompact_biUnion fun p _ => isCompact_closedBall p 1
  obtain ⟨p0, hp0⟩ := hne
  have hKne : K.Nonempty := ⟨p0, mem_biUnion hp0 (Metric.mem_closedBall_self zero_le_one)⟩
  have hD : 0 ≤ diam X := Metric.diam_nonneg
  have hKd : ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ diam X + 2 := by
    intro a ha b hb
    obtain ⟨p, hp, hap⟩ := mem_iUnion₂.1 ha
    obtain ⟨q, hq, hbq⟩ := mem_iUnion₂.1 hb
    have h1 := Metric.mem_closedBall.1 hap
    have h2 := Metric.mem_closedBall.1 hbq
    have h3 := dist_le_diam hp hq
    have := dist_triangle4 a p q b
    rw [dist_comm q b] at this
    linarith
  have hsub : (⋃ p ∈ X, voronoiCell X p) ⊆ K := by
    refine iUnion₂_mono fun p _ z hz => Metric.mem_closedBall.2 ?_
    have h := hz.1
    have : dist z p < 1 := by nlinarith [dist_nonneg (x := z) (y := p)]
    exact this.le
  have hvol := (measure_mono (μ := volume) hsub).trans (volume_le_of_isCompact hKc hKne
    (by linarith) hKd)
  rw [measure_biUnion_finset hdisj fun p _ => measurableSet_voronoiCell X p] at hvol
  have hcard : X.card • ENNReal.ofReal (√3 / 2) ≤ ∑ p ∈ X, volume (voronoiCell X p) :=
    Finset.card_nsmul_le_sum _ _ _ fun p hp => volume_voronoiCell_ge hX hp
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcard
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hcard.trans hvol)

theorem card_le_density_of_separated {X : Finset Plane} (hX : IsSeparated X)
    (hcard : 2 ≤ X.card) :
    (X.card : ℝ) ≤ cDensity * diam X ^ 2 + 8 * cDensity * diam X := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < X.card)
  have hD : 1 ≤ diam X := (hX x hx y hy hxy).trans (dist_le_diam hx hy)
  have h := card_mul_le_of_separated hX ⟨x, hx⟩
  have hs : (0 : ℝ) < √3 := by positivity
  have hc : 0 < cDensity := by unfold cDensity; positivity
  have e : π * (diam X + 2) ^ 2 / 4 = cDensity * (diam X + 2) ^ 2 * (√3 / 2) := by
    unfold cDensity; field_simp; norm_num
  rw [e] at h
  have h2 : (X.card : ℝ) ≤ cDensity * (diam X + 2) ^ 2 :=
    le_of_mul_le_mul_right h (by positivity)
  nlinarith

end

end Density

/- ### Statements with the definitions of the target -/

section Target

open scoped Real
open EuclideanGeometry

/-- **Density bound.** A finite set `A` of the plane whose distinct points are at distance at
least 1 has at most `π/(2√3) · (diam A + 2)²` points. No lower bound on the number of points is
needed. -/
theorem card_le_density_mul_sq (A : Finset ℝ²)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    (A.card : ℝ) ≤ π / (2 * √3) * (Metric.diam (A : Set ℝ²) + 2) ^ 2 := by
  have hs : (0 : ℝ) < √3 := by positivity
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · have h : (A.card : ℝ) * (√3 / 2) ≤ π * (Metric.diam (A : Set ℝ²) + 2) ^ 2 / 4 :=
      card_mul_le_of_separated (X := A) hA hne
    have e : π * (Metric.diam (A : Set ℝ²) + 2) ^ 2 / 4
        = π / (2 * √3) * (Metric.diam (A : Set ℝ²) + 2) ^ 2 * (√3 / 2) := by
      field_simp; norm_num
    rw [e] at h
    exact le_of_mul_le_mul_right h (by positivity)

/-- **Density bound, expanded.** With `c = π/(2√3)`: `|A| ≤ c · D² + 4c · D + 4c`, where
`D = diam A` and `4c = 2π/√3 < 3.63`. -/
theorem card_le_density (A : Finset ℝ²)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    (A.card : ℝ) ≤ π / (2 * √3) * Metric.diam (A : Set ℝ²) ^ 2
      + 2 * π / √3 * Metric.diam (A : Set ℝ²) + 2 * π / √3 := by
  have h := card_le_density_mul_sq A hA
  have e : π / (2 * √3) * (Metric.diam (A : Set ℝ²) + 2) ^ 2
      = π / (2 * √3) * Metric.diam (A : Set ℝ²) ^ 2
        + 2 * π / √3 * Metric.diam (A : Set ℝ²) + 2 * π / √3 := by ring
  exact h.trans_eq e

/-- The density bound for a set with minimum distance 1 in the sense of the target. -/
theorem card_le_density_of_hasMinDist1 (A : Finset ℝ²) (hA : Erdos99.HasMinDist1 A) :
    (A.card : ℝ) ≤ π / (2 * √3) * Metric.diam (A : Set ℝ²) ^ 2
      + 2 * π / √3 * Metric.diam (A : Set ℝ²) + 2 * π / √3 :=
  card_le_density A fun p hp q hq hpq => hA.1 p hp q hq hpq

/-- Stewart's form of the density bound: with at least two points there is no constant term,
`|A| ≤ c · D² + 8c · D`, where `8c = 4π/√3`. -/
theorem card_le_density_of_two_le (A : Finset ℝ²)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h2 : 2 ≤ A.card) :
    (A.card : ℝ) ≤ π / (2 * √3) * Metric.diam (A : Set ℝ²) ^ 2
      + 4 * π / √3 * Metric.diam (A : Set ℝ²) := by
  have h : (A.card : ℝ) ≤ cDensity * diam A ^ 2 + 8 * cDensity * diam A :=
    card_le_density_of_separated (X := A) hA h2
  have e : cDensity * diam A ^ 2 + 8 * cDensity * diam A
      = π / (2 * √3) * Metric.diam (A : Set ℝ²) ^ 2
        + 4 * π / √3 * Metric.diam (A : Set ℝ²) := by
    unfold cDensity diam; ring
  exact h.trans_eq e

/-- **Lower bound for the diameter.** Every finite set with distinct points at distance at least 1
has `√((2√3/π) · |A|) ≤ diam A + 2`. -/
theorem sqrt_card_le_diam_add_two (A : Finset ℝ²)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    √(2 * √3 / π * (A.card : ℝ)) ≤ Metric.diam (A : Set ℝ²) + 2 := by
  have h := card_le_density_mul_sq A hA
  have hD : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  have hs : (0 : ℝ) < √3 := by positivity
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hk : (0 : ℝ) ≤ 2 * √3 / π := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hk
  have e : 2 * √3 / π * (π / (2 * √3) * (Metric.diam (A : Set ℝ²) + 2) ^ 2)
      = (Metric.diam (A : Set ℝ²) + 2) ^ 2 := by
    field_simp
  rw [e] at h2
  exact Real.sqrt_le_iff.2 ⟨by positivity, h2⟩

/-- The lower bound for the diameter in the form used with the target: a set of `n` points with
minimum distance 1 has diameter at least `√((2√3/π) · n) - 2`. -/
theorem sqrt_sub_two_le_diam_of_hasMinDist1 {n : ℕ} {A : Finset ℝ²} (hn : A.card = n)
    (hA : Erdos99.HasMinDist1 A) :
    √(2 * √3 / π * (n : ℝ)) - 2 ≤ Metric.diam (A : Set ℝ²) := by
  have h := sqrt_card_le_diam_add_two A fun p hp q hq hpq => hA.1 p hp q hq hpq
  rw [hn] at h
  linarith

end Target

end E99.DensityBound
