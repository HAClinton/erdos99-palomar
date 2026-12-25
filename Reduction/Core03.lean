/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
/-
This file is cut down and adapted from a file of
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source file: Erdos99Proof/Core03.lean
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
public import Reduction.Core02

@[expose] public section

section Crux

open scoped Real ComplexConjugate
open Complex Set Metric EstablishedExternalResults

noncomputable section

namespace Erdos99

def ccr (u v : ℂ) : ℝ := (conj u * v).im

lemma cr_eq (u v : ℂ) : ccr u v = u.re * v.im - u.im * v.re := by
  simp [ccr]; ring

lemma wc_im_eq (a b z : ℂ) : (wc a b z).im = ccr (b - a) (z - a) / normSq (b - a) := by
  simp only [wc, div_im, cr_eq, normSq_apply]
  ring

end Erdos99
end

end Crux

section Arc

open scoped Real ComplexConjugate
open Complex Set Metric EstablishedExternalResults

noncomputable section

namespace Erdos99

abbrev IsHV (Y : Finset ℂ) (z : ℂ) : Prop := z ∈ extremePoints ℝ (convexHull ℝ (Y : Set ℂ))

end Erdos99
end

end Arc

section RotationRelease

open scoped BigOperators Real

noncomputable section

open Classical

namespace Erdos99

lemma rot_sub (x y : Plane) : rot (x - y) = rot x - rot y := by
  rw [plane_ext_iff]; simp [rot]; ring

end Erdos99
end

end RotationRelease

section Connected

open scoped Real ComplexConjugate
open Complex Set Metric EstablishedExternalResults

noncomputable section

open Classical

namespace Erdos99

lemma isHV_toC {X : Finset Plane} {x : Plane} (hx : x ∈ hullVertices X) :
    IsHV (X.image toC) (toC x) := by
  have hxe := (Finset.mem_filter.1 hx).2
  have h1 : toC x ∈ toC '' extremePoints ℝ (convexHull ℝ (X : Set Plane)) := ⟨x, hxe, rfl⟩
  have e : toC '' convexHull ℝ (X : Set Plane) = convexHull ℝ (toC '' (X : Set Plane)) :=
    LinearMap.image_convexHull toC.toLinearEquiv.toLinearMap _
  rw [image_extremePoints, e] at h1
  rw [IsHV, Finset.coe_image]; exact h1

theorem contactGraph_connected_of_optimal {n : ℕ} (hn : 2 ≤ n) (hfm : numOptimalClasses n < ⊤)
    {X : Finset Plane} (hX : IsOptimal n X) : (contactGraph X).Connected :=
  hX.2.1.connected

end Erdos99
end

end Connected

section DirectCountAlgebra

open scoped Real

section

namespace Erdos99

namespace DirectCount

noncomputable def eR (fhi σhi ρ v d : ℝ) : ℝ := (σhi + 2 * fhi + ρ + 2 * v + |d|) / 2

noncomputable def eCharge (κG κK eFlag eCap eHCap Bf : ℝ) : ℝ :=
  κG + κK + eFlag + eCap + eHCap + 4 * Bf

end DirectCount

end Erdos99
end

end DirectCountAlgebra

section FiniteCutoff

open Filter

section

namespace Erdos99

theorem shell_disjoint {a : ℕ → ℝ} (ha : Antitone a) {D x : ℝ} (hD : 0 ≤ D) {i j : ℕ}
    (hij : i < j) (hi : a (i + 1) * D ≤ x) (hj : x < a j * D) : False := by
  have : a j * D ≤ a (i + 1) * D := mul_le_mul_of_nonneg_right (ha hij) hD
  linarith

theorem exists_sparse_shell {ι : Type*} (T : Finset ι) (len : ι → ℝ) {D δ Cs : ℝ} {J : ℕ}
    {a : ℕ → ℝ} (ha : Antitone a) (hD : 0 < D) (hcard : (T.card : ℝ) ≤ Cs * D)
    (hJ : Cs < J * δ) :
    ∃ i < J, ((T.filter fun t => a (i + 1) * D ≤ len t ∧ len t < a i * D).card : ℝ) ≤ δ * D := by
  classical
  by_contra hcon
  push_neg at hcon
  set S : ℕ → Finset ι := fun i => T.filter fun t => a (i + 1) * D ≤ len t ∧ len t < a i * D
  have hdisj : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hne
    refine Finset.disjoint_left.2 fun t hti htj => ?_
    obtain ⟨-, hi1, hi2⟩ := Finset.mem_filter.1 hti
    obtain ⟨-, hj1, hj2⟩ := Finset.mem_filter.1 htj
    rcases lt_or_gt_of_ne hne with h | h
    · exact shell_disjoint ha hD.le h hi1 hj2
    · exact shell_disjoint ha hD.le h hj1 hi2
  have hsub : (Finset.range J).biUnion S ⊆ T :=
    Finset.biUnion_subset.2 fun i _ => Finset.filter_subset _ _
  have hle : ∑ i ∈ Finset.range J, (S i).card ≤ T.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hlt : ∑ i ∈ Finset.range J, δ * D < ∑ i ∈ Finset.range J, ((S i).card : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · refine ⟨0, Finset.mem_range.2 ?_⟩
      rcases Nat.eq_zero_or_pos J with h | h
      · subst h
        have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
        have : Cs * D < 0 := by
          have := mul_lt_mul_of_pos_right (show Cs < 0 by simpa using hJ) hD
          simpa using this
        linarith
      · exact h
    · exact fun i hi => hcon i (Finset.mem_range.1 hi)
  have hle' : (∑ i ∈ Finset.range J, ((S i).card : ℝ)) ≤ T.card := by exact_mod_cast hle
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have : Cs * D < J * δ * D := mul_lt_mul_of_pos_right hJ hD
  linarith

theorem eventually_mul_rpow_le (C : ℝ) {α δ : ℝ} (hα : α < 1) (hδ : 0 < δ) :
    ∀ᶠ D : ℝ in atTop, C * D ^ α ≤ δ * D := by
  have h := (tendsto_rpow_neg_atTop (y := 1 - α) (by linarith)).const_mul (C / δ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0] with D hD hD0
  have h1 : D ^ α = D ^ (-(1 - α)) * D := by
    rw [← Real.rpow_add_one hD0.ne']; ring_nf
  have h2 : C / δ * D ^ (-(1 - α)) * δ = C * D ^ (-(1 - α)) := by field_simp
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_right hD (le_of_lt (mul_pos hδ hD0))]

end Erdos99
end

end FiniteCutoff

section QuadraticResponseAlgebra

open Filter Polynomial ComplexConjugate

section

namespace Erdos99

namespace QuadraticResponse

lemma mul_conj_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

lemma ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  rintro rfl; simp at hz

lemma conj_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (mul_conj_eq_one hz)

lemma norm_sq_eq_mul_conj (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma conj_response {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℝ) (Z : ℂ) :
    conj ((k : ℂ) * ζ + Z) = (k : ℂ) / ζ + conj Z := by
  rw [map_add, map_mul, Complex.conj_ofReal, conj_eq_inv hζ, div_eq_mul_inv]

theorem two_circle_eq {z a : ℂ} (hz : ‖z‖ = 1) (hza : ‖z - a‖ = 1) :
    conj a * z ^ 2 - a * conj a * z + a = 0 := by
  have h0 := mul_conj_eq_one hz
  have h1 := mul_conj_eq_one hza
  rw [map_sub] at h1
  linear_combination -z * h1 + z * h0 - a * h0

theorem two_circle_eq_zeta {ζ Z z : ℂ} (k : ℝ) (hζ : ‖ζ‖ = 1) (hz : ‖z‖ = 1)
    (hza : ‖z - ((k : ℂ) * ζ + Z)‖ = 1) :
    ((k : ℂ) / ζ + conj Z) * z ^ 2 - ((k : ℂ) * ζ + Z) * ((k : ℂ) / ζ + conj Z) * z +
      ((k : ℂ) * ζ + Z) = 0 := by
  have := two_circle_eq hz hza
  rwa [conj_response hζ] at this

theorem two_circle_eq_poly {ζ Z z : ℂ} (k : ℝ) (hζ : ‖ζ‖ = 1) (hz : ‖z‖ = 1)
    (hza : ‖z - ((k : ℂ) * ζ + Z)‖ = 1) :
    ((k : ℂ) + ζ * conj Z) * z ^ 2 - ((k : ℂ) * ζ + Z) * ((k : ℂ) + ζ * conj Z) * z +
      ζ * ((k : ℂ) * ζ + Z) = 0 := by
  have h := two_circle_eq_zeta k hζ hz hza
  have hζ0 := ne_zero_of_norm_eq_one hζ
  have hinv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination ζ * h + ((k : ℂ) * z * Z - (k : ℂ) * z ^ 2 + (k : ℂ) ^ 2 * ζ * z) * hinv

theorem response_factor {R : Type*} [CommRing R] {a aS z : R}
    (h : aS * z ^ 2 - a * aS * z + a = 0) : (z - a) * (aS * z - 1) = -z := by
  linear_combination h

theorem response_asymptotics {k : ℝ} (hk : 0 < k) {Z : ℂ} (hZ : Z ≠ 0) {z : ℝ → ℂ}
    (hz : ∀ᶠ T : ℝ in atTop, ((k : ℂ) / T + conj Z) * z T ^ 2 -
      ((k : ℂ) * T + Z) * ((k : ℂ) / T + conj Z) * z T + ((k : ℂ) * T + Z) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ‖z T / T - k‖ < ε ∨ ‖z T - (conj Z)⁻¹‖ < ε := by
  set c := ‖Z‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 hZ
  set M := 4 / c with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [hz, eventually_gt_atTop 0, eventually_gt_atTop (2 * k / c),
    eventually_gt_atTop ((c + M + 4 * M / (ε * c)) / k),
    eventually_gt_atTop (4 * k * M / (ε * c)), eventually_gt_atTop ((4 / c + c) / ε)]
    with T hq hT0 hT1 hT2 hT3 hT4
  set aS : ℂ := (k : ℂ) / T + conj Z with haS
  set a : ℂ := (k : ℂ) * T + Z with ha
  have hfac : (z T - a) * (aS * z T - 1) = -z T := response_factor hq
  have hnorm : ‖z T - a‖ * ‖aS * z T - 1‖ = ‖z T‖ := by rw [← norm_mul, hfac, norm_neg]
  have hkT : ‖(k : ℂ) / T‖ = k / T := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le,
      Real.norm_of_nonneg hT0.le]
  have hkT' : ‖(k : ℂ) * T‖ = k * T := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le,
      Real.norm_of_nonneg hT0.le]
  have hcZ : ‖conj Z‖ = c := Complex.norm_conj Z
  have hcZ0 : conj Z ≠ 0 := by rwa [_root_.map_ne_zero]
  by_cases hzM : ‖z T‖ ≤ M
  · right
    have ha1 : k * T - c ≤ ‖a‖ := by
      have : (k : ℂ) * T = a - Z := by rw [ha]; ring
      have h := norm_sub_le a Z
      rw [← this, hkT'] at h
      linarith
    have hza : k * T - c - M ≤ ‖z T - a‖ := by
      have h := norm_sub_le (a - z T) (-z T)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_sub_rev] at h
      linarith
    have hkT2 : c + M + 4 * M / (ε * c) < k * T := by
      have h := hT2
      rw [div_lt_iff₀ hk] at h
      linarith
    have hY : 4 * M / (ε * c) ≤ ‖z T - a‖ := by linarith
    have hY0 : 0 < 4 * M / (ε * c) := by positivity
    have h1 : ‖aS * z T - 1‖ ≤ ε * c / 4 := by
      have hx := norm_nonneg (aS * z T - 1)
      have h2 : ‖aS * z T - 1‖ * (4 * M / (ε * c)) ≤ M := by
        calc _ ≤ ‖aS * z T - 1‖ * ‖z T - a‖ := mul_le_mul_of_nonneg_left hY hx
          _ = ‖z T‖ := by rw [mul_comm, hnorm]
          _ ≤ M := hzM
      have h3 : ‖aS * z T - 1‖ * (4 * M / (ε * c)) = (‖aS * z T - 1‖ / (ε * c / 4)) * M := by
        field_simp
      rw [h3] at h2
      have h4 : ‖aS * z T - 1‖ / (ε * c / 4) ≤ 1 := by
        by_contra hcon
        push_neg at hcon
        nlinarith
      rwa [div_le_one (by positivity)] at h4
    have h2 : ‖(k : ℂ) / T * z T‖ < ε * c / 4 := by
      rw [norm_mul, hkT]
      have : k / T * ‖z T‖ ≤ k / T * M := mul_le_mul_of_nonneg_left hzM (by positivity)
      have h5 : k / T * M < ε * c / 4 := by
        rw [div_lt_iff₀ (by positivity)] at hT3
        rw [div_mul_eq_mul_div, div_lt_iff₀ hT0]
        linarith
      linarith
    have h3 : conj Z * z T - 1 = (aS * z T - 1) - (k : ℂ) / T * z T := by rw [haS]; ring
    have h4 : ‖conj Z * z T - 1‖ < ε * c / 2 := by
      rw [h3]
      have := norm_sub_le (aS * z T - 1) ((k : ℂ) / T * z T)
      linarith
    have h5 : z T - (conj Z)⁻¹ = (conj Z * z T - 1) / conj Z := by field_simp
    rw [h5, norm_div, hcZ, div_lt_iff₀ hc0]
    nlinarith
  · left
    push_neg at hzM
    have hz0 : 0 < ‖z T‖ := hM0.trans hzM
    have hkc : k / T < c / 2 := by
      rw [div_lt_iff₀ hc0] at hT1
      rw [div_lt_iff₀ hT0]
      linarith
    have haS1 : c / 2 ≤ ‖aS‖ := by
      have : conj Z = aS - (k : ℂ) / T := by rw [haS]; ring
      have h := norm_sub_le aS ((k : ℂ) / T)
      rw [← this, hcZ, hkT] at h
      linarith
    have h1 : c / 4 * ‖z T‖ ≤ ‖aS * z T - 1‖ := by
      have h := norm_sub_le (aS * z T - 1) (-1)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one, norm_mul] at h
      have h6 : c / 2 * ‖z T‖ ≤ ‖aS‖ * ‖z T‖ := mul_le_mul_of_nonneg_right haS1 hz0.le
      have h7 : 1 ≤ c / 4 * ‖z T‖ := by
        rw [hM, div_lt_iff₀ hc0] at hzM
        linarith
      linarith
    have hza : ‖z T - a‖ ≤ 4 / c := by
      have h2 : ‖z T - a‖ * (c / 4 * ‖z T‖) ≤ ‖z T‖ := by
        calc _ ≤ ‖z T - a‖ * ‖aS * z T - 1‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = ‖z T‖ := hnorm
      have h3 : ‖z T - a‖ * (c / 4) ≤ 1 := by
        have : ‖z T - a‖ * (c / 4) * ‖z T‖ ≤ 1 * ‖z T‖ := by linarith
        exact le_of_mul_le_mul_right this hz0
      rw [le_div_iff₀ hc0]
      linarith
    have h5 : z T / T - k = (z T - a + Z) / T := by
      have : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
      rw [ha]; field_simp; ring
    rw [h5, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_lt_iff₀ hT0]
    have h6 := norm_add_le (z T - a) Z
    rw [div_lt_iff₀ hε] at hT4
    linarith

theorem response_zero_Z {k T : ℝ} (hk : k ≠ 0) (hT : T ≠ 0) (z : ℂ) :
    ((k : ℂ) / T) * z ^ 2 - ((k : ℂ) * T) * ((k : ℂ) / T) * z + (k : ℂ) * T = 0 ↔
      (z / T) ^ 2 - k * (z / T) + 1 = 0 := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have key : ((k : ℂ) / T) * z ^ 2 - ((k : ℂ) * T) * ((k : ℂ) / T) * z + (k : ℂ) * T =
      ((k : ℂ) * T) * ((z / T) ^ 2 - k * (z / T) + 1) := by
    field_simp
  rw [key, mul_eq_zero, or_iff_right (mul_ne_zero hk' hT')]

theorem re_eq_of_root {k : ℝ} (hk : k ^ 2 ≤ 4) {d : ℂ} (hd : d ^ 2 - k * d + 1 = 0) :
    d.re = k / 2 := by
  have hre := congrArg Complex.re hd
  have him := congrArg Complex.im hd
  simp [pow_two] at hre him

  have him' : d.im * (2 * d.re - k) = 0 := by linarith
  rcases mul_eq_zero.1 him' with h | h
  · rw [h] at hre
    nlinarith [sq_nonneg (2 * d.re - k)]
  · linarith

theorem response_leading_re_nonneg {k : ℝ} (hk : k = 1 ∨ k = 2) {Z : ℂ} {z : ℝ → ℂ}
    (hz : ∀ᶠ T : ℝ in atTop, ((k : ℂ) / T + conj Z) * z T ^ 2 -
      ((k : ℂ) * T + Z) * ((k : ℂ) / T + conj Z) * z T + ((k : ℂ) * T + Z) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∃ ξ : ℂ, (ξ = 0 ∨ ξ = k ∨ ξ ^ 2 - k * ξ + 1 = 0) ∧ 0 ≤ ξ.re ∧
      ‖z T / T - ξ‖ < ε := by
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have hk4 : k ^ 2 ≤ 4 := by rcases hk with rfl | rfl <;> norm_num
  by_cases hZ : Z = 0
  · subst hZ
    filter_upwards [hz, eventually_gt_atTop 0] with T hq hT
    refine ⟨z T / T, Or.inr (Or.inr ?_), ?_, by simpa using hε⟩
    · refine (response_zero_Z hk0.ne' hT.ne' (z T)).1 ?_
      simpa using hq
    · have hd : (z T / T) ^ 2 - k * (z T / T) + 1 = 0 :=
        (response_zero_Z hk0.ne' hT.ne' (z T)).1 (by simpa using hq)
      rw [re_eq_of_root hk4 hd]; positivity
  · have hc0 : 0 < ‖Z‖ := norm_pos_iff.2 hZ
    filter_upwards [response_asymptotics hk0 hZ hz (ε := min ε ‖Z‖⁻¹) (by positivity),
      eventually_gt_atTop (2 / (ε * ‖Z‖))] with T h hT
    have hT0 : 0 < T := lt_of_le_of_lt (by positivity) hT
    rcases h with h | h
    · exact ⟨k, Or.inr (Or.inl rfl), by simp [hk0.le], lt_of_lt_of_le h (min_le_left _ _)⟩
    · refine ⟨0, Or.inl rfl, le_rfl, ?_⟩

      have hb : ‖z T‖ < 2 * ‖Z‖⁻¹ := by
        have h1 := norm_le_insert' (z T) (conj Z)⁻¹
        have h2 : ‖(conj Z)⁻¹‖ = ‖Z‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
        have h3 : min ε ‖Z‖⁻¹ ≤ ‖Z‖⁻¹ := min_le_right _ _
        rw [h2] at h1
        linarith
      rw [sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_lt_iff₀ hT0]
      rw [div_lt_iff₀ (by positivity)] at hT
      have : 2 * ‖Z‖⁻¹ * ‖Z‖ = 2 := by field_simp
      nlinarith

theorem hh_identity_ring {R : Type*} [CommRing R] {a a' b b' u u' : R}
    (h0 : u * u' = 1) (h1 : u * a' + u' * a + a * a' = 0) (h2 : u * b' + u' * b - b * b' = 0) :
    a * a' * (b * b') * ((a + b) * (a' + b')) + (a * b' - a' * b) ^ 2 = 0 := by
  linear_combination (-(a' * b - a * b') ^ 2) * h0 +
    (a' * b' * (a + b) * b - u * (a' * b - a * b') * b') * h1 +
    (-(a' * b' * (a + b) * a) + u * (a' * b - a * b') * a') * h2

theorem hh_identity {w a b : ℂ} (hw : ‖w‖ = 1) (ha : ‖w + a‖ = 1) (hb : ‖w - b‖ = 1) :
    a * conj a * (b * conj b) * ((a + b) * (conj a + conj b)) + (a * conj b - conj a * b) ^ 2 =
      0 := by
  have h0 := mul_conj_eq_one hw
  have h1 := mul_conj_eq_one ha
  have h2 := mul_conj_eq_one hb
  rw [map_add] at h1
  rw [map_sub] at h2
  exact hh_identity_ring h0 (by linear_combination h1 - h0) (by linear_combination h0 - h2)

noncomputable def capPoly (k : ℝ) (v Z : ℂ) : ℂ[X] :=
  (C (k : ℂ) * X + C (conj v) * X ^ 2 + C Z) * (C (k : ℂ) * X + C v + C (conj Z) * X ^ 2) - X ^ 2

theorem capPoly_eval {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℝ) (v Z : ℂ) :
    (capPoly k v Z).eval ζ = ζ ^ 2 * (((‖(k : ℂ) * ζ + ζ ^ 2 * conj v + Z‖ ^ 2 - 1 : ℝ)) : ℂ) := by
  have hζ0 := ne_zero_of_norm_eq_one hζ
  push_cast
  rw [← Complex.ofReal_pow, norm_sq_eq_mul_conj]
  simp only [capPoly, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_pow, map_add, map_mul,
    map_pow, Complex.conj_ofReal, Complex.conj_conj, conj_eq_inv hζ]
  field_simp

theorem capPoly_coeff_two (k : ℝ) (v Z : ℂ) :
    (capPoly k v Z).coeff 2 = (k : ℂ) ^ 2 + v * conj v + Z * conj Z - 1 := by
  have : capPoly k v Z = C (conj v * conj Z) * X ^ 4 + C ((k : ℂ) * conj Z + (k : ℂ) * conj v) * X ^ 3 +
      C ((k : ℂ) ^ 2 + v * conj v + Z * conj Z - 1) * X ^ 2 + C ((k : ℂ) * v + (k : ℂ) * Z) * X +
      C (Z * v) := by
    simp only [capPoly, map_add, map_mul, map_sub, map_pow, map_one]
    ring
  rw [this]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

end QuadraticResponse

end Erdos99
end

end QuadraticResponseAlgebra

section Overview

open scoped BigOperators Real
open Filter

noncomputable section

open Classical

namespace Erdos99

lemma locking_count :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      2 * n ≤ (unitEdges X).card + (diamPairs X).card + 2 := by
  refine Filter.Eventually.of_forall fun n _ X hX => ?_
  have h := hX.2.1.rowCount
  rwa [hX.1.1] at h

lemma hullVertices_card_le {n : ℕ} {X : Finset Plane} (hX : IsOptimal n X) (hn : 2 ≤ n) :
    ((hullVertices X).card : ℝ) ≤ π * diam X :=
  hullVertices_card_le_pi_mul_diam hX.1.2 (by rw [hX.1.1]; exact hn)

lemma cDensity_mul_le {n : ℕ} {X : Finset Plane} (hX : IsOptimal n X) (hn : 1 ≤ n) :
    cDensity * diam X ^ 2 ≤ n + deficitK * diam X := by
  have h := minDiam_sq_le n hn
  rw [← hX.diam_eq] at h
  have h3 : (0:ℝ) < √3 := by positivity
  unfold cDensity
  unfold aStar at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ Real.pi_pos] at h
  nlinarith

lemma rhombi_card_ge :
    ∃ C : ℝ, ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ¬ HasUnitTriangle X →
        (unitEdges X).card + 2 ≤ 2 * n ∧ (n : ℝ) - C * diam X ≤ (rhombi X).card := by
  refine ⟨6 * π, ?_⟩
  filter_upwards [locking_count, tendsto_minDiam.eventually_ge_atTop 1, eventually_ge_atTop 2]
    with n hlock hD hn hfm X hX htri
  have hcard : X.card = n := hX.1.1
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨c1, c2⟩ := unitEdges_rhombi_counts hX.1.2 htri hne
  rw [hcard] at c1 c2
  refine ⟨c1, ?_⟩
  rw [← hX.diam_eq] at hD
  have hl := hlock hfm X hX
  have ht := diamPairs_card_le_hullVertices X
  have hb := hullVertices_card_le hX hn
  have hm : 2 * n ≤ (unitEdges X).card + (hullVertices X).card + 2 := by omega
  have hm' : (2 * n : ℝ) ≤ (unitEdges X).card + (hullVertices X).card + 2 := by
    exact_mod_cast hm
  have c2' : (3 * (unitEdges X).card + 5 : ℝ) ≤ 5 * n + (rhombi X).card := by exact_mod_cast c2
  have hπD : 3 ≤ π * diam X := by
    have h1 := mul_le_mul_of_nonneg_left hD Real.pi_pos.le
    linarith [Real.pi_gt_three]
  linarith

lemma rhombi_card_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ¬ HasUnitTriangle X → (cDensity - ε) * diam X ^ 2 ≤ (rhombi X).card := by
  obtain ⟨C, hC⟩ := rhombi_card_ge
  filter_upwards [hC, tendsto_minDiam.eventually_ge_atTop ((|C| + deficitK) / ε + 1),
    eventually_ge_atTop 2] with n h1 h2 hn hfm X hX htri
  have hq := (h1 hfm X hX htri).2
  have hc := cDensity_mul_le hX (by omega)
  rw [← hX.diam_eq] at h2
  have hD : 0 < diam X := hX.diam_pos hn
  have h4 : |C| + deficitK ≤ ε * diam X := by
    have := (div_le_iff₀ hε).1 (by linarith : (|C| + deficitK) / ε ≤ diam X); linarith
  have h5 : (C + deficitK) * diam X ≤ ε * diam X ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h4) hD.le,
      mul_nonneg (sub_nonneg.2 (le_abs_self C)) hD.le]
  linarith

lemma tracks_cross_at_most_once :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      ∀ T ∈ tracks X, ∀ T' ∈ tracks X, T ≠ T' →
        ((rhombi X).filter (fun R => Crosses T R ∧ Crosses T' R)).card ≤ 1 :=
  Eventually.of_forall fun _ _ _ hX htri _ hT _ hT' hne =>
    tracks_cross_at_most_once_of_separated hX.1.2 htri hT hT' hne

lemma tracks_card_le :
    ∃ C : ℝ, ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ¬ HasUnitTriangle X → ((tracks X).card : ℝ) ≤ C * diam X := by

  obtain ⟨C, hC⟩ := rhombi_card_ge
  refine ⟨2 * C, ?_⟩
  filter_upwards [hC] with n h hfm X hX htri
  obtain ⟨hm, hq⟩ := h hfm X hX htri
  have hs := card_tracks_add_two_mul_card_rhombi_le hX.1.2 htri
  have hm' : ((unitEdges X).card : ℝ) + 2 ≤ 2 * n := by exact_mod_cast hm
  have hs' : ((tracks X).card : ℝ) + 2 * (rhombi X).card ≤ (unitEdges X).card := by
    exact_mod_cast hs
  linarith

lemma exists_sparse_track_shell :
    ∃ Cs : ℝ, ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, Cs < J * δ → ∀ a : ℕ → ℝ, Antitone a →
      ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
        ∃ i < J, ((longTracks X (a (i + 1) * diam X) \ longTracks X (a i * diam X)).card : ℝ) ≤
          δ * diam X := by
  obtain ⟨C, hC⟩ := tracks_card_le
  refine ⟨C, fun δ _ J hJ a ha => ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2] with n h hn hfm X hX htri
  obtain ⟨i, hi, hle⟩ := exists_sparse_shell (tracks X) (fun T => (trackLength X T : ℝ)) ha
    (hX.diam_pos hn) (h hfm X hX htri) hJ
  refine ⟨i, hi, le_trans ?_ hle⟩
  have hsub : longTracks X (a (i + 1) * diam X) \ longTracks X (a i * diam X) ⊆
      (tracks X).filter (fun T => a (i + 1) * diam X ≤ (trackLength X T : ℝ) ∧
        (trackLength X T : ℝ) < a i * diam X) := by
    intro T hT
    simp only [longTracks, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hT ⊢
    exact ⟨hT.1.1, hT.1.2, hT.2 hT.1.1⟩
  exact_mod_cast Finset.card_le_card hsub

lemma mantel {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by

  have h1 : G.edgeFinset.card ≤ (Fintype.card V ^ 2 - (Fintype.card V % 2) ^ 2) * (2 - 1) / (2 * 2) +
      (Fintype.card V % 2).choose 2 := (hG.card_edgeFinset_le (r := 2)).trans_eq SimpleGraph.turanNumber_eq
  have c0 : (0 : ℕ).choose 2 = 0 := by decide
  have c1 : (1 : ℕ).choose 2 = 0 := by decide
  have h2 : 4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
    rcases Nat.mod_two_eq_zero_or_one (Fintype.card V) with h | h
    · rw [h, c0] at h1; omega
    · rw [h, c1] at h1; omega
  have h3 : (4 * G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast h2
  linarith

lemma rhombi_inside_card_le :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      ∀ S ⊆ tracks X,
        (((rhombi X).filter (fun R => ∀ T ∈ tracks X, Crosses T R → T ∈ S)).card : ℝ) ≤
          (S.card : ℝ) ^ 2 / 4 := by
  filter_upwards [tracks_cross_at_most_once] with n hcross hfm X hX htri S hS
  let G : SimpleGraph {T // T ∈ S} :=
    (crossingGraph X).comap (Function.Embedding.subtype (· ∈ S))
  have hG : G.CliqueFree 3 := SimpleGraph.CliqueFree.comap
    (SimpleGraph.Embedding.comap _ _).isContained
    (crossingGraph_cliqueFree_of_separated hX.1.2 htri)
  have hM := mantel G hG
  rw [Fintype.card_coe] at hM
  refine le_trans ?_ hM
  norm_cast
  refine Finset.card_le_card_of_forall_subsingleton
    (fun R (p : Sym2 {T // T ∈ S}) => ∀ T ∈ p, Crosses T.1 R) ?_ ?_
  · intro R hR
    obtain ⟨hR, hin⟩ := Finset.mem_filter.1 hR
    obtain ⟨T, hT, T', hT', hne, hiff⟩ := rhombus_two_tracks_of_separated hX.1.2 htri hR
    have c1 := (hiff T hT).2 (Or.inl rfl)
    have c2 := (hiff T' hT').2 (Or.inr rfl)
    refine ⟨s(⟨T, hin T hT c1⟩, ⟨T', hin T' hT' c2⟩), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hne, hT, hT', R, hR, c1, c2⟩
    · intro U hU
      rcases Sym2.mem_iff.1 hU with rfl | rfl
      · exact c1
      · exact c2
  · intro p hp R1 hR1 R2 hR2
    induction p using Sym2.ind with
    | mk A B =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hp
      obtain ⟨hne, hA, hB, -⟩ := hp
      have hsub := hcross hfm X hX htri A.1 hA B.1 hB hne
      have m1 : R1 ∈ (rhombi X).filter (fun R => Crosses A.1 R ∧ Crosses B.1 R) :=
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hR1.1).1, hR1.2 A (Sym2.mem_mk_left _ _),
          hR1.2 B (Sym2.mem_mk_right _ _)⟩
      have m2 : R2 ∈ (rhombi X).filter (fun R => Crosses A.1 R ∧ Crosses B.1 R) :=
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hR2.1).1, hR2.2 A (Sym2.mem_mk_left _ _),
          hR2.2 B (Sym2.mem_mk_right _ _)⟩
      exact Finset.card_le_one.1 hsub _ m1 _ m2

structure CountingWitness (X : Finset Plane) (ε : ℝ) where

  f : ℕ

  β : ℕ

  c₂ : ℕ

  C₁ : ℕ

  A : ℕ

  long : Finset (Finset (Sym2 Plane))

  sel : Finset (Finset (Sym2 Plane))
  long_subset : long ⊆ tracks X
  sel_subset : sel ⊆ long

  abs_R_sub : |(long.card : ℝ) - ((f : ℝ) - β)| ≤ ε * diam X

  f_add_c₂_le : (f : ℝ) + c₂ ≤ π * diam X + ε * diam X

  two_fifths : 2 / 5 * (f : ℝ) + A - ε * diam X ≤ β + 2 / 5 * (sel.card : ℝ) + 2 / 5 * c₂ + 1 / 5 * C₁
  C₁_le_c₂ : C₁ ≤ c₂

  short_loss : (((rhombi X).filter
      (fun R => ∃ T ∈ tracks X, T ∉ long ∧ Crosses T R)).card : ℝ) ≤ ε * diam X ^ 2

  annular_linear : (((rhombi X).filter (fun R => ∃ T ∈ sel, Crosses T R)).card : ℝ) ≤
      diam X * sel.card / 2 + ε * diam X ^ 2

  annular_quadratic : (((rhombi X).filter (fun R => ∃ T ∈ sel, Crosses T R)).card : ℝ) ≤
      cDensity / 4 * diam X ^ 2 + ε * diam X ^ 2

lemma rhombi_short_card_le (X : Finset Plane) {L : ℝ} (hL : 0 ≤ L) :
    (((rhombi X).filter (fun R => ∃ T ∈ tracks X, T ∉ longTracks X L ∧ Crosses T R)).card : ℝ) ≤
      (tracks X).card * L := by
  set Sh := (tracks X).filter (fun T => T ∉ longTracks X L)
  have hsub : (rhombi X).filter (fun R => ∃ T ∈ tracks X, T ∉ longTracks X L ∧ Crosses T R) ⊆
      Sh.biUnion (fun T => (rhombi X).filter (Crosses T)) := by
    intro R hR
    obtain ⟨hR, T, hT, hl, hc⟩ := Finset.mem_filter.1 hR
    exact Finset.mem_biUnion.2 ⟨T, Finset.mem_filter.2 ⟨hT, hl⟩, Finset.mem_filter.2 ⟨hR, hc⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ T ∈ Sh, (((rhombi X).filter (Crosses T)).card : ℝ) ≤ L := by
    intro T hT
    obtain ⟨hT, hl⟩ := Finset.mem_filter.1 hT
    have : ¬ L ≤ (trackLength X T : ℝ) := fun h => hl (Finset.mem_filter.2 ⟨hT, h⟩)
    unfold trackLength at this
    linarith
  calc _ ≤ ((∑ T ∈ Sh, ((rhombi X).filter (Crosses T)).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∑ T ∈ Sh, (((rhombi X).filter (Crosses T)).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ T ∈ Sh, L := Finset.sum_le_sum h2
    _ = Sh.card * L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (tracks X).card * L := by
        gcongr
        exact Finset.filter_subset _ _

lemma exists_countingWitness_of_centre (C : ℝ → Finset Plane → Plane → Prop)
    (hC : ∀ η ρ : ℝ, 0 < η → 0 < ρ → ∀ᶠ n in atTop, ∀ X, IsOptimal n X →
      ∃ O : Plane, (∀ x ∈ X, dist x O ≤ diam X / 2 + η * diam X) ∧ C ρ X O)
    (htc : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
        ∀ O : Plane, (∀ x ∈ X, dist x O ≤ diam X / 2 + η * diam X) → C ρ X O →
        ∃ L : ℝ, 0 ≤ L ∧ L ≤ ε * diam X ∧ ∃ sel ⊆ longTracks X L,
          (∀ T ∈ sel, IsSelectedTrack O (diam X) η T) ∧
          ((longTracks X L).card : ℝ) - sel.card ≤ 3 / 5 * (π * diam X - sel.card) + ε * diam X)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      Nonempty (CountingWitness X ε) := by
  obtain ⟨Ct, hCt⟩ := tracks_card_le
  set C' := max Ct 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := by linarith
  set η := min (1 / 8) (ε / (40 * C')) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hηε : η * (40 * C') ≤ ε := by
    have := min_le_right (1 / 8) (ε / (40 * C'))
    rw [← hηdef] at this
    rwa [le_div_iff₀ (by positivity)] at this
  set ε' := min (ε / 2) (ε / C') with hε'def
  have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'2 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'C : ε' * C' ≤ ε := by
    have := min_le_right (ε / 2) (ε / C')
    rw [← hε'def] at this
    rwa [le_div_iff₀ hC'0] at this
  obtain ⟨ρ, hρ, htcρ⟩ := htc ε' η hε' hη
  filter_upwards [hCt, hC η ρ hη hρ, htcρ,
    tendsto_minDiam.eventually_ge_atTop (3 / η + 2 / ε), eventually_ge_atTop 2]
    with n hCn hround hcount hDbig hn hfm X hX htri
  rw [← hX.diam_eq] at hDbig
  set D := diam X with hDdef
  have hD : 0 < D := hX.diam_pos hn
  have hs : ((tracks X).card : ℝ) ≤ C' * D :=
    (hCn hfm X hX htri).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le)
  have hDη : 3 ≤ η * D := by
    have : 3 / η ≤ D := by linarith [div_pos (by norm_num : (0:ℝ) < 2) hε]
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hDε : 2 ≤ ε * D := by
    have : 2 / ε ≤ D := by linarith [div_pos (by norm_num : (0:ℝ) < 3) hη]
    rwa [div_le_iff₀ hε, mul_comm] at this
  obtain ⟨O, hO, hCO⟩ := hround X hX
  obtain ⟨L, hL0, hLε, sel, hsel, hselT, hK⟩ := hcount hfm X hX htri O hO hCO
  rw [← hDdef] at hO hLε hK hselT
  have hlongT : longTracks X L ⊆ tracks X := Finset.filter_subset _ _
  have h40 : 40 * η ≤ ε := by
    have : 40 * η * 1 ≤ 40 * η * C' := mul_le_mul_of_nonneg_left hC'1 (by positivity)
    linarith
  obtain ⟨hQ1, hQ2⟩ := selected_rhombi_bounds hX.1.2 htri hD hη.le hη8 hDη
    (by intro x hx; have := hO x hx; linarith) (hsel.trans hlongT) hselT
  set R := (longTracks X L).card
  set P := sel.card
  have hPR : (P : ℝ) ≤ R := by exact_mod_cast Finset.card_le_card hsel
  have hPs : (P : ℝ) ≤ C' * D :=
    le_trans (by exact_mod_cast Finset.card_le_card (hsel.trans hlongT)) hs

  set f := max R ⌊π * D⌋₊ with hfdef
  have hRf : R ≤ f := le_max_left _ _
  have hfl : (⌊π * D⌋₊ : ℝ) ≤ f := by exact_mod_cast le_max_right R ⌊π * D⌋₊
  have hfloor := Nat.lt_floor_add_one (π * D)
  have hfloor' := Nat.floor_le (by positivity : 0 ≤ π * D)
  have hε'D : ε' * D ≤ ε / 2 * D := mul_le_mul_of_nonneg_right hε'2 hD.le
  have hεD0 : 0 ≤ ε * D := by positivity
  have hRle : (R : ℝ) ≤ π * D + ε * D := by linarith
  have hfle : (f : ℝ) ≤ π * D + ε * D := by
    rcases max_choice R ⌊π * D⌋₊ with h | h
    · rw [hfdef, h]; exact hRle
    · rw [hfdef, h]; linarith
  have hcast : ((f - R : ℕ) : ℝ) = f - R := Nat.cast_sub hRf
  refine ⟨⟨f, f - R, 0, 0, 0, longTracks X L, sel, hlongT, hsel, ?_, ?_, ?_, le_refl 0, ?_, ?_,
    ?_⟩⟩
  · rw [hcast, sub_sub_cancel, sub_self, abs_zero]; positivity
  · simpa using hfle
  · rw [hcast]; push_cast; linarith
  · have h := rhombi_short_card_le X hL0
    have h2 : ((tracks X).card : ℝ) * L ≤ C' * D * (ε' * D) :=
      mul_le_mul hs hLε hL0 (by positivity)
    have h3 : C' * D * (ε' * D) ≤ ε * D ^ 2 := by
      have := mul_le_mul_of_nonneg_right hε'C (by positivity : 0 ≤ D ^ 2)
      calc C' * D * (ε' * D) = ε' * C' * D ^ 2 := by ring
        _ ≤ ε * D ^ 2 := this
    linarith
  · have h1 : 20 * η * D * P ≤ ε * D ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left hPs (by positivity : 0 ≤ 20 * η * D)
      have h4 : 20 * η * C' ≤ ε := by nlinarith
      have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ D ^ 2)
      calc 20 * η * D * P ≤ 20 * η * D * (C' * D) := h5
        _ = 20 * η * C' * D ^ 2 := by ring
        _ ≤ ε * D ^ 2 := h6
    calc _ ≤ (1 / 2 + 20 * η) * D * P := hQ1
      _ = D * P / 2 + 20 * η * D * P := by ring
      _ ≤ D * P / 2 + ε * D ^ 2 := by linarith
  · have := mul_le_mul_of_nonneg_right h40 (by positivity : 0 ≤ D ^ 2)
    calc _ ≤ (cDensity / 4 + 40 * η) * D ^ 2 := hQ2
      _ = cDensity / 4 * D ^ 2 + 40 * η * D ^ 2 := by ring
      _ ≤ cDensity / 4 * D ^ 2 + ε * D ^ 2 := by linarith

def finalA : ℝ := π - 5 / 3 * Real.sqrt (3 * cDensity)

lemma sqrt3_bounds : 1.732 < √3 ∧ √3 < 1.7321 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma cDensity_bounds : 0.9068 < cDensity ∧ cDensity < 0.907 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold cDensity
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

lemma eq14 {D ε R P f β c₂ C₁ A : ℝ}
    (hR : R ≤ f - β + ε * D) (hfc : f + c₂ ≤ π * D + ε * D)
    (h25 : 2 / 5 * f + A - ε * D ≤ β + 2 / 5 * P + 2 / 5 * c₂ + 1 / 5 * C₁)
    (hC : C₁ ≤ c₂) (hA : 0 ≤ A) :
    R - P ≤ 3 / 5 * (π * D - P) + 13 / 5 * ε * D := by
  linarith

lemma final_contradiction : ∃ ε > 0, ∀ D q R P QP f β c₂ C₁ A : ℝ, 0 < D →
    (cDensity - ε) * D ^ 2 ≤ q →
    R ≤ f - β + ε * D →
    f + c₂ ≤ π * D + ε * D →
    2 / 5 * f + A - ε * D ≤ β + 2 / 5 * P + 2 / 5 * c₂ + 1 / 5 * C₁ →
    C₁ ≤ c₂ → 0 ≤ A → 0 ≤ P → P ≤ R →
    QP ≤ D * P / 2 + ε * D ^ 2 →
    QP ≤ cDensity / 4 * D ^ 2 + ε * D ^ 2 →
    q - QP - ε * D ^ 2 ≤ (R - P) ^ 2 / 4 → False := by
  refine ⟨1 / 1000, by norm_num, ?_⟩
  intro D q R P QP f β c₂ C₁ A hD hq hR hfc h25 hC hA hP0 hPR hQ1 hQ2 hM
  have h14 := eq14 hR hfc h25 hC hA
  set Y := 3 / 5 * (π * D - P) + 13 / 5 * (1 / 1000) * D with hY
  have hY0 : 0 ≤ R - P := by linarith
  have hsq : (R - P) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hY0 h14 2
  obtain ⟨c1, c2⟩ := cDensity_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hD2 : 0 < D ^ 2 := by positivity
  have f1 : π ^ 2 * D ^ 2 ≤ 9.8697 * D ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hD2.le; nlinarith
  have f6 : 3.1415 * D ^ 2 ≤ π * D ^ 2 := mul_le_mul_of_nonneg_right p1.le hD2.le
  have f5 : 0.9068 * D ^ 2 ≤ cDensity * D ^ 2 := mul_le_mul_of_nonneg_right c1.le hD2.le

  by_cases hs : P ≤ 9 / 20 * D
  ·
    have f2 : π * D ^ 2 ≤ 3.1416 * D ^ 2 := mul_le_mul_of_nonneg_right p2.le hD2.le
    have f3 : 0 ≤ P * D := mul_nonneg hP0 hD.le
    have f3' : 3 * (P * D) ≤ π * (P * D) := mul_le_mul_of_nonneg_right (by linarith) f3
    have f4 : 0 ≤ P * (9 / 20 * D - P) := mul_nonneg hP0 (by linarith)
    nlinarith
  ·
    push_neg at hs
    have hY1 : Y ≤ 3 / 5 * (π - 9 / 20) * D + 13 / 5 * (1 / 1000) * D := by
      rw [hY]; nlinarith
    have hYY : Y ^ 2 ≤ (3 / 5 * (π - 9 / 20) * D + 13 / 5 * (1 / 1000) * D) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hY1 2
    have e : (3 / 5 * (π - 9 / 20) * D + 13 / 5 * (1 / 1000) * D) ^ 2 =
        9 / 25 * (π ^ 2 * D ^ 2) + (2 * (3 / 5) * (13 / 5 / 1000 - 27 / 100)) * (π * D ^ 2) +
          (13 / 5 / 1000 - 27 / 100) ^ 2 * D ^ 2 := by ring
    rw [e] at hYY
    linarith

end Erdos99
end

end Overview

section InnerRound

open scoped BigOperators Real
open Filter MeasureTheory Set

noncomputable section

open Classical

namespace Erdos99

lemma frame_coords {O ν y : Plane} {p q : ℝ} (hν : ‖ν‖ = 1) (hy : y = O + p • ν + q • rot ν) :
    inner ℝ (y - O) ν = p ∧ ‖y - O‖ ^ 2 = p ^ 2 + q ^ 2 := by
  have h := norm_sq_coord ν
  rw [hν] at h
  subst hy
  rw [inner_coord, norm_sq_coord]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot]
  simp
  constructor
  · linear_combination (-p) * h
  · linear_combination (-(p ^ 2 + q ^ 2)) * h

lemma inner_le_of_dist_le {O ν x y : Plane} (hν : ‖ν‖ = 1) (hxy : dist y x ≤ 1) :
    inner ℝ (y - O) ν ≤ inner ℝ (x - O) ν + 1 := by
  have : inner ℝ (y - O) ν = inner ℝ (x - O) ν + inner ℝ (y - x) ν := by
    rw [← inner_add_left]; congr 1; abel
  rw [this]
  have := real_inner_le_norm (y - x) ν
  rw [hν, mul_one, ← dist_eq_norm] at this
  linarith

end Erdos99
end

end InnerRound

section ConvexFaces

open scoped BigOperators Real
open EstablishedExternalResults Set Filter

noncomputable section

open Classical

namespace Erdos99

lemma mem_ccwHullSides {X : Finset Plane} {p : Plane × Plane} :
    p ∈ ccwHullSides X ↔ IsCcwHullSide X p.1 p.2 := by
  unfold ccwHullSides
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨mem_of_mem_hullVertices h.1, mem_of_mem_hullVertices h.2.1⟩, h⟩⟩

lemma convexHull_hullVertices (X : Finset Plane) :
    convexHull ℝ ((hullVertices X : Finset Plane) : Set Plane) = convexHull ℝ (X : Set Plane) := by
  have e : ((hullVertices X : Finset Plane) : Set Plane) =
      extremePoints ℝ (convexHull ℝ (X : Set Plane)) := by
    ext x
    simp only [hullVertices, Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨extremePoints_convexHull_subset h, h⟩⟩
  rw [e]
  have hc := (X.finite_toSet).isCompact_convexHull ℝ
  have h := closure_convexHull_extremePoints hc (convex_convexHull ℝ _)
  refine le_antisymm (convexHull_min (extremePoints_subset) (convex_convexHull ℝ _)) ?_
  calc convexHull ℝ (X : Set Plane) = _ := h.symm
    _ ⊆ _ := closure_minimal subset_rfl ?_
  exact ((X.finite_toSet.subset extremePoints_convexHull_subset)).isClosed_convexHull ℝ

lemma det2_nonneg_of_hullVertices {X : Finset Plane} {d v : Plane}
    (h : ∀ x ∈ hullVertices X, 0 ≤ det2 d (x - v)) : ∀ y ∈ X, 0 ≤ det2 d (y - v) := by
  intro y hy
  have hyc : y ∈ convexHull ℝ ((hullVertices X : Finset Plane) : Set Plane) := by
    rw [convexHull_hullVertices]; exact subset_convexHull ℝ _ hy
  have hconv : Convex ℝ {z : Plane | 0 ≤ det2 d (z - v)} := by
    have : {z : Plane | 0 ≤ det2 d (z - v)} = {z : Plane | det2 d v ≤ det2 d z} := by
      ext z; simp only [Set.mem_setOf_eq, det2_sub_right]; constructor <;> intro <;> linarith
    rw [this]
    refine convex_halfSpace_ge ?_ _
    refine ⟨fun a b => ?_, fun c a => ?_⟩ <;> simp [det2] <;> ring
  exact convexHull_min (fun x hx => h x hx) hconv hyc

lemma card_ccwHullSides {X : Finset Plane} (hb : 3 ≤ (hullVertices X).card) :
    (ccwHullSides X).card = (hullVertices X).card := by
  refine Finset.card_bij (fun p _ => p.1) (fun p hp => (mem_ccwHullSides.1 hp).1) ?_ ?_
  · intro p hp q hq h
    have hq' := mem_ccwHullSides.1 hq
    rw [← h] at hq'
    exact Prod.ext h ((mem_ccwHullSides.1 hp).succ_unique hq')
  · intro v hv
    have h2 := two_le_card_hullPairs_fst hv hb

    by_contra hno
    push_neg at hno
    have hright : ∀ p ∈ (hullPairs X).filter (fun p => p.1 = v),
        IsCcwHullSide X p.2 v := by
      intro p hp
      obtain ⟨hp1, rfl⟩ := Finset.mem_filter.1 hp
      obtain ⟨hoff, hside⟩ := Finset.mem_filter.1 hp1
      obtain ⟨h1, h2', hne⟩ := Finset.mem_offDiag.1 hoff
      rcases hside with hl | hr
      · exfalso
        refine hno p ?_ rfl
        exact mem_ccwHullSides.2 ⟨h1, h2', hne, det2_nonneg_of_hullVertices hl⟩
      · refine ⟨h2', h1, Ne.symm hne, det2_nonneg_of_hullVertices fun x hx => ?_⟩
        have := hr x hx
        have e : det2 (p.1 - p.2) (x - p.2) = -det2 (p.2 - p.1) (x - p.1) := by
          unfold det2; simp; ring
        linarith
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < ((hullPairs X).filter
      (fun p => p.1 = v)).card)
    have e1 := (Finset.mem_filter.1 hp).2
    have e2 := (Finset.mem_filter.1 hq).2
    have := (hright p hp).pred_unique (hright q hq)
    exact hpq (Prod.ext (e1.trans e2.symm) this)

lemma three_le_card_hullVertices {X : Finset Plane} (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    3 ≤ (hullVertices X).card := by
  by_contra hlt
  push_neg at hlt
  apply hcol
  have hsub : (X : Set Plane) ⊆ convexHull ℝ ((hullVertices X : Finset Plane) : Set Plane) := by
    rw [convexHull_hullVertices]; exact subset_convexHull ℝ _
  have hc : Collinear ℝ ((hullVertices X : Finset Plane) : Set Plane) := by
    interval_cases h : (hullVertices X).card
    · rw [Finset.card_eq_zero] at h; simp [h, collinear_empty]
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h; simp [ha, collinear_singleton]
    · obtain ⟨a, b, -, ha⟩ := Finset.card_eq_two.1 h; simp [ha, collinear_pair]
  have hA : Collinear ℝ (affineSpan ℝ ((hullVertices X : Finset Plane) : Set Plane) :
      Set Plane) := by
    show Module.rank ℝ (affineSpan ℝ _).direction ≤ 1
    rw [direction_affineSpan]; exact hc
  exact hA.subset (hsub.trans (convexHull_subset_affineSpan _))

lemma mem_segment_toC {a b : Plane} {z : ℂ} :
    z ∈ segment ℝ (toC a) (toC b) ↔ toC.symm z ∈ segment ℝ a b := by
  have h := image_segment ℝ (toC.toLinearEquiv.toLinearMap.toAffineMap) a b
  simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv] at h
  rw [← h]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h'; exact ⟨_, h', by simp⟩

lemma convex_det2_halfplane (d v : Plane) : Convex ℝ {z : Plane | 0 ≤ det2 d (z - v)} := by
  have : {z : Plane | 0 ≤ det2 d (z - v)} = {z : Plane | det2 d v ≤ det2 d z} := by
    ext z; simp only [Set.mem_setOf_eq, det2_sub_right]; constructor <;> intro <;> linarith
  rw [this]
  refine convex_halfSpace_ge ?_ _
  refine ⟨fun a b => ?_, fun c a => ?_⟩ <;> simp [det2] <;> ring

lemma hull_subset_halfplane {X : Finset Plane} {v w : Plane} (hs : IsCcwHullSide X v w) :
    convexHull ℝ (X : Set Plane) ⊆ {z : Plane | 0 ≤ det2 (w - v) (z - v)} :=
  convexHull_min (fun y hy => hs.2.2.2 y hy) (convex_det2_halfplane _ _)

lemma det2_segment_zero {v w z : Plane} (hz : z ∈ segment ℝ v w) : det2 (w - v) (z - v) = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  have : a • v + b • w - v = b • (w - v) := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  rw [this, det2_smul_right]; unfold det2; ring

lemma segment_subset_frontier {X : Finset Plane} {v w : Plane} (hs : IsCcwHullSide X v w) :
    segment ℝ v w ⊆ frontier (convexHull ℝ (X : Set Plane)) := by
  intro z hz
  have hvX := mem_of_mem_hullVertices hs.1
  have hwX := mem_of_mem_hullVertices hs.2.1
  have hzK : z ∈ convexHull ℝ (X : Set Plane) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hvX)
      (subset_convexHull ℝ _ hwX) hz
  refine ⟨subset_closure hzK, fun hint => ?_⟩
  have h0 := det2_segment_zero hz
  set d := w - v
  have hd : d ≠ 0 := sub_ne_zero.2 hs.2.2.1.symm
  have hc : Continuous fun ε : ℝ => z - ε • rot d := by fun_prop
  have hint' : z - (0 : ℝ) • rot d ∈ interior (convexHull ℝ (X : Set Plane)) := by
    rw [zero_smul, sub_zero]; exact hint
  have hev := (hc.tendsto 0).eventually (mem_interior_iff_mem_nhds.1 hint')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem := hball (y := δ / 2) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have := hmem
  have h1 := hull_subset_halfplane hs this
  simp only [Set.mem_setOf_eq] at h1
  have e : det2 d (z - (δ / 2) • rot d - v) = det2 d (z - v) - (δ / 2) * ‖d‖ ^ 2 := by
    rw [show z - (δ / 2) • rot d - v = (z - v) - (δ / 2) • rot d by abel, det2_sub_right,
      det2_smul_right, det2_rot, real_inner_self_eq_norm_sq]
  rw [e, h0] at h1
  have : 0 < ‖d‖ := norm_pos_iff.2 hd
  have := mul_pos (half_pos hδ) (pow_pos this 2)
  linarith

lemma seg_touch {d v a b z : Plane} (ha : 0 ≤ det2 d (a - v)) (hb : 0 ≤ det2 d (b - v))
    (hz : z ∈ openSegment ℝ a b) (h0 : det2 d (z - v) = 0) :
    det2 d (a - v) = 0 ∧ det2 d (b - v) = 0 := by
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hz
  have hv : v = s • v + r • v := by rw [← add_smul, hsr, one_smul]
  have e : s • a + r • b - v = s • (a - v) + r • (b - v) := by
    conv_lhs => rw [hv]
    rw [smul_sub, smul_sub]; abel
  rw [e, show det2 d (s • (a - v) + r • (b - v)) = s * det2 d (a - v) + r * det2 d (b - v) by
    simp [det2]; ring] at h0
  constructor <;> nlinarith [mul_nonneg hs.le ha, mul_nonneg hr.le hb]

lemma mem_segment_of_det2_zero {X : Finset Plane} {v w : Plane} (hs : IsCcwHullSide X v w)
    {y : Plane} (hy : y ∈ X) (h0 : det2 (w - v) (y - v) = 0) : y ∈ segment ℝ v w := by
  have hd : w - v ≠ 0 := sub_ne_zero.2 hs.2.2.1.symm
  obtain ⟨s, hs'⟩ := eq_smul_of_det2_eq_zero hd h0
  have hvX := mem_of_mem_hullVertices hs.1
  have hwX := mem_of_mem_hullVertices hs.2.1
  have hy' : y = v + s • (w - v) := by rw [← hs']; abel
  rcases lt_or_ge s 0 with hneg | hnn
  ·
    exfalso
    have hyv : y ≠ v := by
      intro h
      rw [h, sub_self] at hs'
      rcases smul_eq_zero.1 hs'.symm with h' | h'
      · linarith
      · exact hd h'
    have h1 : (1 - s) ≠ 0 := by linarith
    refine not_mem_openSegment_of_hull hs.1 hy hwX hyv ⟨1 / (1 - s), -s / (1 - s),
      by apply div_pos <;> linarith, by apply div_pos <;> linarith, by field_simp; ring, ?_⟩
    rw [hy']
    match_scalars <;> field_simp <;> ring
  rcases le_or_gt s 1 with hle | hgt
  · rw [segment_eq_image']
    exact ⟨s, ⟨hnn, hle⟩, hy'.symm⟩
  ·
    exfalso
    refine not_mem_openSegment_of_hull hs.2.1 hvX hy hs.2.2.1 ?_
    refine ⟨1 - 1 / s, 1 / s, by
      rw [sub_pos, div_lt_one (by linarith)]; exact hgt, by positivity, by ring, ?_⟩
    rw [hy']
    have hs0 : s ≠ 0 := by linarith
    match_scalars <;> field_simp <;> ring

lemma no_point_on_side {X : Finset Plane}
    (hB : ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → x ∈ hullVertices X)
    {v w : Plane} (hs : IsCcwHullSide X v w) {x : Plane} (hx : x ∈ X)
    (hxs : x ∈ segment ℝ v w) : x = v ∨ x = w := by
  by_contra h
  push_neg at h
  have hhv := hB x hx (segment_subset_frontier hs hxs)
  have hopen : x ∈ openSegment ℝ v w := by
    rw [← insert_endpoints_openSegment] at hxs
    rcases hxs with h1 | h1 | h1
    · exact absurd h1 h.1
    · exact absurd h1 h.2
    · exact h1
  exact not_mem_openSegment_of_hull hhv (mem_of_mem_hullVertices hs.1)
    (mem_of_mem_hullVertices hs.2.1) h.1.symm hopen

lemma mem_openSegment_of_ne {a b z : Plane} (hz : z ∈ segment ℝ a b) (ha : z ≠ a) (hb : z ≠ b) :
    z ∈ openSegment ℝ a b := by
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with h1 | h1 | h1
  · exact absurd h1 ha
  · exact absurd h1 hb
  · exact h1

lemma seg_inter_hull_side {X : Finset Plane}
    (hB : ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → x ∈ hullVertices X)
    {v w : Plane} (hs : IsCcwHullSide X v w) {a b : Plane} (ha : a ∈ X) (hb : b ∈ X)
    (hne : s(a, b) ≠ s(v, w)) {z : Plane} (hza : z ∈ segment ℝ a b)
    (hzs : z ∈ segment ℝ v w) : (z = a ∨ z = b) ∧ (z = v ∨ z = w) := by
  have h1 : z = a ∨ z = b := by
    by_contra hab'
    push_neg at hab'
    have hzo := mem_openSegment_of_ne hza hab'.1 hab'.2
    have hK := hull_subset_halfplane hs
    obtain ⟨da, db⟩ := seg_touch (hK (subset_convexHull ℝ _ ha)) (hK (subset_convexHull ℝ _ hb))
      hzo (det2_segment_zero hzs)
    have ha' := no_point_on_side hB hs ha (mem_segment_of_det2_zero hs ha da)
    have hb' := no_point_on_side hB hs hb (mem_segment_of_det2_zero hs hb db)
    have hab : a ≠ b := by
      rintro rfl
      rw [segment_same] at hza
      exact hab'.1 hza
    apply hne
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab
  refine ⟨h1, ?_⟩
  rcases h1 with rfl | rfl
  · exact no_point_on_side hB hs ha hzs
  · exact no_point_on_side hB hs hb hzs

lemma cUnitEdges_cases {X : Finset Plane} {e : Sym2 ℂ} (he : e ∈ cUnitEdges X) :
    ∃ a ∈ X, ∃ b ∈ X, dist a b = 1 ∧ e = s(toC a, toC b) := by
  induction e using Sym2.ind with
  | _ z w =>
  obtain ⟨hz, hw, hzw⟩ := mem_unitPairs.1 he
  refine ⟨toC.symm z, mem_cVerts.1 hz, toC.symm w, mem_cVerts.1 hw, ?_, by simp⟩
  rw [LinearIsometryEquiv.dist_map]; exact hzw

lemma hullSideEdges_cases {X : Finset Plane} {e : Sym2 ℂ} (he : e ∈ hullSideEdges X) :
    ∃ v w : Plane, IsCcwHullSide X v w ∧ e = s(toC v, toC w) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
  exact ⟨p.1, p.2, mem_ccwHullSides.1 hp, rfl⟩

lemma mem_edgeSeg_toC {a b : Plane} {z : ℂ} :
    z ∈ edgeSeg s(toC a, toC b) ↔ toC.symm z ∈ segment ℝ a b := by
  rw [edgeSeg_mk, mem_segment_toC]

lemma mem_sym2_toC {a b : Plane} {z : ℂ} (h : toC.symm z = a ∨ toC.symm z = b) :
    z ∈ s(toC a, toC b) := by
  rcases h with h | h
  · rw [← h]; simp
  · rw [← h]; simp

theorem augEdges_isPlaneGraph_of {X : Finset Plane} (hX : IsSeparated X)
    (hB : ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → x ∈ hullVertices X) :
    IsPlaneGraph (cVerts X) (augEdges X) := by
  have hP0 := cUnitEdges_isPlaneGraph hX
  have hcases : ∀ e ∈ augEdges X, e ∈ cUnitEdges X ∨ e ∈ hullSideEdges X := fun e he =>
    Finset.mem_union.1 he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he v hv
    rcases hcases e he with h | h
    · exact hP0.mem_V e h v hv
    · obtain ⟨a, b, hs, rfl⟩ := hullSideEdges_cases h
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_image_of_mem _ (mem_of_mem_hullVertices hs.1)
      · exact Finset.mem_image_of_mem _ (mem_of_mem_hullVertices hs.2.1)
  · intro e he
    rcases hcases e he with h | h
    · exact hP0.not_diag e h
    · obtain ⟨a, b, hs, rfl⟩ := hullSideEdges_cases h
      rw [Sym2.mk_isDiag_iff]
      exact fun h' => hs.2.2.1 (toC.injective h')
  · intro e he z hz hze
    rcases hcases e he with h | h
    · exact hP0.vertex_mem e h z hz hze
    · obtain ⟨a, b, hs, rfl⟩ := hullSideEdges_cases h
      exact mem_sym2_toC (no_point_on_side hB hs (mem_cVerts.1 hz) (mem_edgeSeg_toC.1 hze))
  · intro e he e' he' hne z hze hze'
    rcases hcases e he with h | h <;> rcases hcases e' he' with h' | h'
    · exact hP0.inter e h e' h' hne z hze hze'
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := cUnitEdges_cases h
      obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases h'
      have hne' : s(a, b) ≠ s(v, w) := fun h2 => hne (by
        rw [show s(toC a, toC b) = Sym2.map toC s(a, b) from rfl, h2]; rfl)
      exact mem_sym2_toC (seg_inter_hull_side hB hs ha hb hne' (mem_edgeSeg_toC.1 hze)
        (mem_edgeSeg_toC.1 hze')).1
    · obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases h
      obtain ⟨a, ha, b, hb, -, rfl⟩ := cUnitEdges_cases h'
      have hne' : s(a, b) ≠ s(v, w) := fun h2 => hne (by
        rw [show s(toC a, toC b) = Sym2.map toC s(a, b) from rfl, h2]; rfl)
      exact mem_sym2_toC (seg_inter_hull_side hB hs ha hb hne' (mem_edgeSeg_toC.1 hze')
        (mem_edgeSeg_toC.1 hze)).2
    · obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases h
      obtain ⟨v', w', hs', rfl⟩ := hullSideEdges_cases h'
      have hne' : s(v', w') ≠ s(v, w) := fun h2 => hne (by
        rw [show s(toC v', toC w') = Sym2.map toC s(v', w') from rfl, h2]; rfl)
      exact mem_sym2_toC (seg_inter_hull_side hB hs (mem_of_mem_hullVertices hs'.1)
        (mem_of_mem_hullVertices hs'.2.1) hne' (mem_edgeSeg_toC.1 hze')
        (mem_edgeSeg_toC.1 hze)).2

lemma boundary_hullVertex_eventually :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → x ∈ hullVertices X := by
  filter_upwards [eventually_not_collinear] with n hcol hfm X hX x hx hfr
  by_contra hxH
  obtain ⟨ν, hν0, hν⟩ := exists_support_vector (hcol X hX) hfr
  obtain ⟨y, hy, -, hpos⟩ := hX.2.1.fan x hx hxH ν hν0
  have h1 := hν y hy
  have e1 : inner ℝ ν y = inner ℝ y ν := real_inner_comm _ _
  have e2 : inner ℝ ν x = inner ℝ x ν := real_inner_comm _ _
  rw [inner_sub_left] at hpos
  linarith

theorem augEdges_isPlaneGraph :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      IsPlaneGraph (cVerts X) (augEdges X) := by
  filter_upwards [boundary_hullVertex_eventually] with n hB hfm X hX
  exact augEdges_isPlaneGraph_of hX.1.2 (hB hfm X hX)

lemma cUnitEdges_connected_of_optimal {n : ℕ} (hn : 2 ≤ n) (hfm : numOptimalClasses n < ⊤)
    {X : Finset Plane} (hX : IsOptimal n X) : GraphConnected (cVerts X) (cUnitEdges X) := by
  have hconn := contactGraph_connected_of_optimal hn hfm hX
  have hXne : X.Nonempty := by rw [← Finset.card_pos, hX.1.1]; omega
  refine ⟨hXne.image _, ?_⟩
  intro z hz w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩)
  have key : ∀ a b : X, (contactGraph X).Adj a b → s(toC a.1, toC b.1) ∈ cUnitEdges X := by
    intro a b hab
    have hab' : dist (a : Plane) b = 1 := hab
    unfold cUnitEdges cVerts
    rw [mem_unitPairs]
    exact ⟨Finset.mem_image_of_mem _ a.2, Finset.mem_image_of_mem _ b.2, by rw [dist_toC]; exact hab'⟩
  have h2 : Relation.ReflTransGen (fun z w => s(z, w) ∈ cUnitEdges X)
      (toC (⟨x, hx⟩ : X).1) (toC (⟨y, hy⟩ : X).1) :=
    Relation.ReflTransGen.lift (fun v : X => toC v.1) key _ _ hr
  exact h2

theorem cUnitEdges_connected :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      GraphConnected (cVerts X) (cUnitEdges X) := by
  filter_upwards [eventually_ge_atTop 2] with n hn hfm X hX
  exact cUnitEdges_connected_of_optimal hn hfm hX

end Erdos99

end

end ConvexFaces

section HullSpread

open scoped BigOperators Real ComplexConjugate
open Filter MeasureTheory

noncomputable section

open Classical

namespace Erdos99

def omega3 : ℂ := ⟨-1 / 2, √3 / 2⟩

def sixRoots : Finset ℂ := {1, omega3, omega3 ^ 2, -1, -omega3, -omega3 ^ 2}

lemma card_sixRoots_le : sixRoots.card ≤ 6 := Finset.card_le_six

lemma omega3_sq : omega3 ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega3, pow_two] <;> nlinarith

lemma omega3_rel : omega3 ^ 2 + omega3 + 1 = 0 := by
  rw [omega3_sq]; apply Complex.ext <;> simp [omega3]

lemma omega3_cube : omega3 ^ 3 = 1 := by
  have h := omega3_rel
  linear_combination (omega3 - 1) * h

lemma norm_one_sub_omega3 : ‖1 - omega3‖ = √3 := by
  rw [Complex.norm_def]; congr 1
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [Complex.normSq_apply, omega3]; nlinarith

lemma norm_one_sub_omega3_sq : ‖1 - omega3 ^ 2‖ = √3 := by
  rw [Complex.norm_def, omega3_sq]; congr 1
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [Complex.normSq_apply]; nlinarith

lemma norm_omega3 : ‖omega3‖ = 1 := by
  rw [Complex.norm_def]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have : Complex.normSq omega3 = 1 := by simp [Complex.normSq_apply, omega3]; nlinarith
  rw [this, Real.sqrt_one]

lemma norm_of_mem_sixRoots {ζ : ℂ} (h : ζ ∈ sixRoots) : ‖ζ‖ = 1 := by
  simp only [sixRoots, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [norm_omega3, norm_pow]

lemma cube_root_near {z u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : r ≤ 1 / 2)
    (h : ‖z ^ 3 - u ^ 3‖ ≤ r) :
    ‖z - u‖ ≤ 2 * r ∨ ‖z - omega3 * u‖ ≤ 2 * r ∨ ‖z - omega3 ^ 2 * u‖ ≤ 2 * r := by
  have hfac : z ^ 3 - u ^ 3 = (z - u) * (z - omega3 * u) * (z - omega3 ^ 2 * u) := by
    have h1 := omega3_rel
    have h2 := omega3_cube
    linear_combination (z ^ 2 * u - z * u ^ 2 * omega3) * h1 + u ^ 3 * h2
  rw [hfac, norm_mul, norm_mul] at h
  set d0 := ‖z - u‖
  set d1 := ‖z - omega3 * u‖
  set d2 := ‖z - omega3 ^ 2 * u‖
  have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s3p : 0 < √3 := by positivity
  have s3l : 1.7 < √3 := by nlinarith
  have t01 : √3 ≤ d0 + d1 := by
    have := norm_sub_le (z - omega3 * u) (z - u)
    rw [show z - omega3 * u - (z - u) = (1 - omega3) * u by ring, norm_mul, hu,
      norm_one_sub_omega3, mul_one] at this
    linarith
  have t02 : √3 ≤ d0 + d2 := by
    have := norm_sub_le (z - omega3 ^ 2 * u) (z - u)
    rw [show z - omega3 ^ 2 * u - (z - u) = (1 - omega3 ^ 2) * u by ring, norm_mul, hu,
      norm_one_sub_omega3_sq, mul_one] at this
    linarith
  have t12 : √3 ≤ d1 + d2 := by
    have := norm_sub_le (z - omega3 ^ 2 * u) (z - omega3 * u)
    rw [show z - omega3 ^ 2 * u - (z - omega3 * u) = omega3 * (1 - omega3) * u by ring,
      norm_mul, norm_mul, hu, norm_one_sub_omega3, norm_omega3, mul_one, one_mul] at this
    linarith
  have n0 : 0 ≤ d0 := norm_nonneg _
  have n1 : 0 ≤ d1 := norm_nonneg _
  have n2 : 0 ≤ d2 := norm_nonneg _
  by_cases c0 : d0 ≤ √3 / 2
  · left
    have h1 : √3 / 2 ≤ d1 := by linarith
    have h2 : √3 / 2 ≤ d2 := by linarith
    have : d0 * (3 / 4) ≤ d0 * d1 * d2 := by
      have : 3 / 4 ≤ d1 * d2 := by nlinarith
      nlinarith
    linarith
  by_cases c1 : d1 ≤ √3 / 2
  · right; left
    have h2 : √3 / 2 ≤ d2 := by linarith
    have : d1 * (3 / 4) ≤ d0 * d1 * d2 := by
      have : 3 / 4 ≤ d0 * d2 := by nlinarith
      nlinarith
    linarith
  by_cases c2 : d2 ≤ √3 / 2
  · right; right
    have : d2 * (3 / 4) ≤ d0 * d1 * d2 := by
      have : 3 / 4 ≤ d0 * d1 := by nlinarith
      nlinarith
    linarith
  exfalso
  push_neg at c0 c1 c2
  have : (√3 / 2) * (√3 / 2) * (√3 / 2) ≤ d0 * d1 * d2 := by
    have := mul_le_mul c0.le c1.le (by positivity) n0
    exact mul_le_mul this c2.le (by positivity) (by positivity)
  nlinarith

lemma sixth_root_near {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {r : ℝ} (hr : r ≤ 1 / 2)
    (h : ‖z ^ 6 - w ^ 6‖ ≤ r) : ∃ ζ ∈ sixRoots, ‖z - ζ * w‖ ≤ 2 * r := by
  have hfac : z ^ 6 - w ^ 6 = (z ^ 3 - w ^ 3) * (z ^ 3 + w ^ 3) := by ring
  rw [hfac, norm_mul] at h
  have hz3 : ‖z ^ 3‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hw3 : ‖w ^ 3‖ = 1 := by rw [norm_pow, hw, one_pow]
  have htri : 2 ≤ ‖z ^ 3 - w ^ 3‖ + ‖z ^ 3 + w ^ 3‖ := by
    have := norm_sub_le (z ^ 3 + w ^ 3) (z ^ 3 - w ^ 3)
    rw [show z ^ 3 + w ^ 3 - (z ^ 3 - w ^ 3) = 2 * w ^ 3 by ring, norm_mul, hw3] at this
    norm_num at this; linarith
  have n1 := norm_nonneg (z ^ 3 - w ^ 3)
  have n2 := norm_nonneg (z ^ 3 + w ^ 3)
  have hmem : ∀ ζ : ℂ, ζ = 1 ∨ ζ = omega3 ∨ ζ = omega3 ^ 2 ∨ ζ = -1 ∨ ζ = -omega3 ∨
      ζ = -omega3 ^ 2 → ζ ∈ sixRoots := by
    intro ζ hζ
    simp only [sixRoots, Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases le_total ‖z ^ 3 - w ^ 3‖ ‖z ^ 3 + w ^ 3‖ with hle | hle
  · have hA : ‖z ^ 3 - w ^ 3‖ ≤ r := by nlinarith
    rcases cube_root_near hw hr hA with h1 | h1 | h1
    · exact ⟨1, hmem _ (by tauto), by rwa [one_mul]⟩
    · exact ⟨omega3, hmem _ (by tauto), h1⟩
    · exact ⟨omega3 ^ 2, hmem _ (by tauto), h1⟩
  · have hB : ‖z ^ 3 - (-w) ^ 3‖ ≤ r := by
      rw [show z ^ 3 - (-w) ^ 3 = z ^ 3 + w ^ 3 by ring]; nlinarith
    have hw' : ‖-w‖ = 1 := by rw [norm_neg, hw]
    rcases cube_root_near hw' hr hB with h1 | h1 | h1
    · exact ⟨-1, hmem _ (by tauto), by rwa [neg_one_mul]⟩
    · exact ⟨-omega3, hmem _ (by tauto), by rwa [neg_mul, ← mul_neg]⟩
    · exact ⟨-omega3 ^ 2, hmem _ (by tauto), by rwa [neg_mul, ← mul_neg]⟩

lemma sum_abs_inner_subset_le {X : Finset Plane} {S : Finset (Plane × Plane)}
    (hS : S ⊆ hullPairs X) {n : Plane} (hn : ‖n‖ = 1) {a0 b0 : ℝ} (hle : a0 ≤ b0)
    (hab : ∀ p ∈ S, (a0 ≤ inner ℝ p.1 n ∧ inner ℝ p.1 n ≤ b0) ∧
      (a0 ≤ inner ℝ p.2 n ∧ inner ℝ p.2 n ≤ b0)) :
    ∑ p ∈ S, |inner ℝ (p.2 - p.1) n| ≤ 4 * (b0 - a0) := by
  set a : Plane × Plane → ℝ := fun p => min (inner ℝ p.1 n) (inner ℝ p.2 n)
  set b : Plane × Plane → ℝ := fun p => max (inner ℝ p.1 n) (inner ℝ p.2 n)
  have habs : ∀ p : Plane × Plane, |inner ℝ (p.2 - p.1) n| =
      ∫ t, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t := by
    intro p
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le
      (min_le_max), smul_eq_mul, mul_one, inner_sub_left, max_sub_min_eq_abs]
  simp_rw [habs]
  rw [← integral_finsetSum _ (fun p _ => integrable_indicator_one_Ioo _ _)]
  have hpt : ∀ t, ∑ p ∈ S, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t ≤
      (Set.Icc a0 b0).indicator (fun _ => (4:ℝ)) t := by
    intro t
    have hsum : ∑ p ∈ S, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t =
        ((S.filter (CrossesLvl n t)).card : ℝ) := by
      simp only [Set.indicator_apply]
      rw [Finset.sum_boole]
      congr 2
      ext p
      simp only [Finset.mem_filter, a, b, mem_Ioo_min_max_iff, CrossesLvl]
    rw [hsum]
    by_cases ht : t ∈ Set.Icc a0 b0
    · rw [Set.indicator_of_mem ht]
      have := (Finset.card_le_card (Finset.filter_subset_filter (CrossesLvl n t) hS)).trans
        (card_crossing_le (X := X) hn t)
      exact_mod_cast this
    · rw [Set.indicator_of_notMem ht]
      have : S.filter (CrossesLvl n t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hc
        unfold CrossesLvl at hc
        rw [← mem_Ioo_min_max_iff] at hc
        apply ht
        obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩⟩ := hab p hp
        exact ⟨le_trans (le_min l1 l2) hc.1.le, le_trans hc.2.le (max_le u1 u2)⟩
      rw [this]; simp
  refine (integral_mono (integrable_finsetSum _ fun p _ => integrable_indicator_one_Ioo _ _)
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) hpt).trans ?_
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hle,
    smul_eq_mul]
  linarith

lemma round_core {n : ℕ} {X : Finset Plane} (hX : IsOptimal n X) (hn : 2 ≤ n) {η' : ℝ}
    (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 2)
    (hD2 : π + √3 / 2 * deficitK ≤ Real.sin (η' / 16) * η' ^ 2 / 128 * diam X) :
    ∃ O : Plane, ∀ x ∈ X, dist x O ≤ (diam X + 2) * (1 + η') / 2 := by
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, c = Real.sin (η' / 16) * η' ^ 2 / 128 ∧ 0 < c :=
    ⟨_, rfl, by
      have := Real.sin_pos_of_pos_of_lt_pi (x := η' / 16) (by positivity)
        (by linarith [Real.pi_gt_three])
      positivity⟩
  rw [← hc] at hD2
  have hDpos : 0 < diam X := hX.diam_pos hn
  have hlat : π * diam X ^ 2 / 4 ≤ (n + deficitK * diam X) * (√3 / 2) := by
    have h := minDiam_sq_le n (by omega)
    rw [← hX.diam_eq] at h
    unfold aStar at h
    rw [le_div_iff₀ Real.pi_pos] at h
    linarith
  have hK0 : (0 : ℝ) ≤ √3 / 2 * deficitK := by unfold deficitK; positivity
  have hn0 : (0 : ℝ) < n * (√3 / 2) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hcard := card_mul_le_volume_union hX.1.2
  rw [hX.1.1] at hcard
  obtain ⟨p0, hp0⟩ : X.Nonempty := by
    rw [← Finset.card_pos, hX.1.1]; omega
  generalize hDdef : diam X = D at *
  generalize hK : (⋃ p ∈ X, Metric.closedBall p (1 : ℝ)) = K at hcard
  have hKc : IsCompact K := hK ▸ X.finite_toSet.isCompact_biUnion fun p _ => isCompact_closedBall p 1
  have hXK : ∀ x ∈ X, x ∈ K := fun x hx =>
    hK ▸ Set.mem_biUnion hx (Metric.mem_closedBall_self zero_le_one)
  have hKd : ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ D + 2 := by
    intro a ha b hb
    rw [← hK] at ha hb
    obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.1 ha
    obtain ⟨q, hq, hbq⟩ := Set.mem_iUnion₂.1 hb
    have h1 := Metric.mem_closedBall.1 hap
    have h2 := Metric.mem_closedBall.1 hbq
    have h3 := hDdef ▸ dist_le_diam hp hq
    have := dist_triangle4 a p q b
    rw [dist_comm q b] at this
    linarith
  obtain ⟨O, R, hsub, hmin, a, ha, b, hb, haO, hbO, hab⟩ :=
    exists_circumcenter hKc ⟨p0, hXK p0 hp0⟩
  by_cases hR : R ≤ (D + 2) * (1 + η') / 2
  · exact ⟨O, fun x hx => (hsub x (hXK x hx)).trans hR⟩
  exfalso
  push_neg at hR
  have hRd : R ≤ D + 2 := by
    obtain ⟨x, hx, hxR⟩ := hmin p0
    exact hxR.trans (hKd x hx p0 (hXK p0 hp0))
  have hdpos : 0 < D + 2 := by linarith
  have h2R : (D + 2) * (1 + η') < 2 * R := by linarith
  have hG' : (D + 2) ^ 2 < 4 * R ^ 2 := by
    nlinarith [mul_self_lt_mul_self (by positivity) h2R, sq_nonneg η']
  have hvol := volume_le_of_circumradius hKc hKd hsub ha hb haO hbO hab hRd hG'
  have hκ := deficit_lower_bound hdpos hη'0 hη'1 h2R hRd
  rw [← hc] at hκ
  have hfin := (ENNReal.ofReal_le_ofReal_iff').1 (hcard.trans hvol)
  have hfin' := hfin.resolve_right (not_le.2 hn0)
  have hcd : c * (D + 2) ^ 2 < (π + √3 / 2 * deficitK) * (D + 2) := by
    nlinarith only [hκ, hfin', hlat, Real.pi_pos, hK0]
  have hcd' : c * (D + 2) < π + √3 / 2 * deficitK :=
    lt_of_mul_lt_mul_right (by nlinarith only [hcd]) hdpos.le
  nlinarith only [hD2, hcd', hc0]

theorem round_center_rate : ∀ᶠ n in atTop, ∀ X, IsOptimal n X →
    ∃ O : Plane, ∀ x ∈ X, dist x O ≤ diam X / 2 + 40 * diam X ^ (-(1 / 3 : ℝ)) * diam X := by
  filter_upwards [eventually_ge_atTop 2, tendsto_minDiam.eventually_ge_atTop (80 ^ 3)]
    with n hn hD X hX
  rw [← hX.diam_eq] at hD
  set D := diam X with hDdef
  have hD0 : 0 < D := by linarith
  set s := D ^ (1 / 3 : ℝ) with hs
  have hs3 : s ^ 3 = D := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hs0 : 0 < s := by positivity
  have hs44 : 80 ≤ s := by
    by_contra h; push_neg at h
    have : s ^ 3 < 80 ^ 3 := by gcongr
    linarith
  have hneg : D ^ (-(1 / 3 : ℝ)) = s⁻¹ := by rw [Real.rpow_neg hD0.le]
  rw [hneg]
  set η' := 40 * s⁻¹ with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'1 : η' ≤ 1 / 2 := by
    rw [hη', ← div_eq_mul_inv, div_le_iff₀ hs0]; linarith
  have hsin : η' / (8 * π) ≤ Real.sin (η' / 16) := by
    have := Real.mul_le_sin (x := η' / 16) (by positivity) (by linarith [Real.pi_gt_three])
    calc η' / (8 * π) = 2 / π * (η' / 16) := by field_simp; ring
      _ ≤ _ := this
  have hη'D : η' ^ 3 * D = 40 ^ 3 := by
    rw [hη', ← hs3]; field_simp
  have hpi2 : (π + √3 / 2 * deficitK) * (1024 * π) ≤ 40 ^ 3 := by
    have hπ1 := Real.pi_lt_d2
    have hπ0 := Real.pi_pos
    have h3lt : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h30 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hππ : π * π ≤ 3.15 * 3.15 := mul_le_mul hπ1.le hπ1.le hπ0.le (by norm_num)
    have h3π : √3 * π ≤ 1.7321 * 3.15 := mul_le_mul h3lt.le hπ1.le hπ0.le (by norm_num)
    unfold deficitK
    nlinarith [hππ, h3π]
  have hcD : π + √3 / 2 * deficitK ≤ Real.sin (η' / 16) * η' ^ 2 / 128 * D := by
    have h1 : η' / (8 * π) * η' ^ 2 / 128 * D ≤ Real.sin (η' / 16) * η' ^ 2 / 128 * D := by
      gcongr
    refine le_trans ?_ h1
    have e : η' / (8 * π) * η' ^ 2 / 128 * D = 40 ^ 3 / (1024 * π) := by
      rw [← hη'D]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    exact hpi2
  obtain ⟨O, hO⟩ := round_core hX hn hη'0 hη'1 hcD
  refine ⟨O, fun x hx => (hO x hx).trans ?_⟩
  have h3 : 3 ≤ η' * D := by
    rw [hη', ← hs3]
    have : 40 * s⁻¹ * s ^ 3 = 40 * s ^ 2 := by field_simp
    rw [this]; nlinarith
  nlinarith

theorem exists_support_ge_sharp {X : Finset Plane} (hX : IsSeparated X) {O ν : Plane}
    {D η δ E : ℝ} (hν : ‖ν‖ = 1) (hD : 0 < D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hη : η ≤ δ * √δ / 25) (hηD : 1 ≤ η * D) (hE : E ≤ η * D ^ 2)
    (hlat : π * D ^ 2 / 4 ≤ X.card * (√3 / 2) + E)
    (hball : ∀ x ∈ X, dist x O ≤ D / 2 + η * D) :
    ∃ x ∈ X, D / 2 - δ * D ≤ inner ℝ (x - O) ν := by
  by_contra hcon
  push_neg at hcon
  have hη0 : 0 < η := by
    by_contra h; push_neg at h; nlinarith
  have hsδ : √δ * √δ = δ := Real.mul_self_sqrt hδ0.le
  have hsδ0 : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hsδ1 : √δ ≤ 1 := by nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = D / 2 + η * D + 1 := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ, h' = D / 2 - δ * D + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ * D / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = D * √δ / 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Set Plane, K = ⋃ p ∈ X, Metric.closedBall p (1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Set Plane,
      P = paraOpen (O + h' • ν - w • rot ν) (c • ν) ((2 * w) • rot ν) := ⟨_, rfl⟩
  have hcr : cr (c • ν) ((2 * w) • rot ν) = 2 * c * w := by
    have h := norm_sq_coord ν
    rw [hν] at h
    simp only [cr, PiLp.smul_apply, smul_eq_mul, rot]
    simp
    linear_combination (-2 * c * w) * h
  have hc0 : 0 < c := by rw [hc]; positivity
  have hw0 : 0 < w := by rw [hw]; positivity
  have hcr0 : cr (c • ν) ((2 * w) • rot ν) ≠ 0 := by rw [hcr]; positivity

  have hPpt : ∀ y ∈ P, h' < inner ℝ (y - O) ν ∧ ‖y - O‖ ≤ ρ := by
    rw [hP]
    rintro y ⟨α, β, hα0, hα1, hβ0, hβ1, rfl⟩
    have e : O + h' • ν - w • rot ν + α • (c • ν) + β • ((2 * w) • rot ν) =
        O + (h' + α * c) • ν + ((2 * β - 1) * w) • rot ν := by
      simp only [smul_smul, add_smul]; module
    obtain ⟨e1, e2⟩ := frame_coords hν e
    rw [e] at e1 e2 ⊢
    refine ⟨by rw [e1]; nlinarith only [hα0, hc0], ?_⟩
    have hh0 : 0 < h' := by rw [hh']; nlinarith only [hδ1, hD]
    have hq : ((2 * β - 1) * w) ^ 2 ≤ w ^ 2 := by
      have : (2 * β - 1) ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
      rw [mul_pow]; nlinarith only [this, sq_nonneg w]
    have hp : (h' + α * c) ^ 2 ≤ (h' + c) ^ 2 := by
      have : h' + α * c ≤ h' + c := by nlinarith only [hα1, hc0]
      exact pow_le_pow_left₀ (add_nonneg hh0.le (mul_nonneg hα0.le hc0.le)) this 2
    have hfin : (h' + c) ^ 2 + w ^ 2 ≤ ρ ^ 2 := by
      have e3 : (h' + c) ^ 2 + w ^ 2 = (D / 2 + 1) ^ 2 -
          δ * D * (D / 2 + 1 - δ * D / 4 - D / 4) := by
        subst hh' hc hw; ring_nf; rw [Real.sq_sqrt hδ0.le]; ring
      have e4 : 0 ≤ δ * D * (D / 2 + 1 - δ * D / 4 - D / 4) := by
        apply mul_nonneg (by positivity); nlinarith only [hδ1, hD, hδ0]
      have e5 : (D / 2 + 1) ^ 2 ≤ ρ ^ 2 := by
        subst hρ; nlinarith only [mul_pos hη0 hD, hD]
      linarith only [e3, e4, e5]
    have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
    have h6 : ‖O + (h' + α * c) • ν + ((2 * β - 1) * w) • rot ν - O‖ ^ 2 ≤ ρ ^ 2 := by
      linarith only [e2, hp, hq, hfin]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ0 two_ne_zero).1 h6

  have hKpt : ∀ y ∈ K, inner ℝ (y - O) ν ≤ h' ∧ dist y O ≤ ρ := by
    intro y hy
    rw [hK] at hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 hy
    have hyx' := Metric.mem_closedBall.1 hyx
    refine ⟨?_, ?_⟩
    · have := inner_le_of_dist_le (O := O) hν hyx'
      have := hcon x hx
      rw [hh']; linarith
    · have := dist_triangle y x O
      have := hball x hx
      rw [hρ]; linarith
  have hdisj : Disjoint K P := by
    rw [Set.disjoint_left]
    intro y hyK hyP
    linarith [(hKpt y hyK).1, (hPpt y hyP).1]
  have hsub : K ∪ P ⊆ Metric.closedBall O ρ := by
    rintro y (hy | hy)
    · exact Metric.mem_closedBall.2 (hKpt y hy).2
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact (hPpt y hy).2
  have hPm : MeasurableSet P := hP ▸ (isOpen_paraOpen hcr0).measurableSet
  have hvol : volume K + volume P ≤ volume (Metric.closedBall O ρ) := by
    rw [← measure_union hdisj hPm]; exact measure_mono hsub
  rw [hP, volume_paraOpen, hcr, EuclideanSpace.volume_closedBall_fin_two] at hvol
  have hcard := card_mul_le_volume_union hX
  rw [← hK] at hcard
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have h2 : ENNReal.ofReal (X.card * (√3 / 2)) + ENNReal.ofReal |2 * c * w| ≤
      ENNReal.ofReal (ρ ^ 2 * π) := by
    have e : ENNReal.ofReal (ρ ^ 2 * π) = ENNReal.ofReal ρ ^ 2 * ENNReal.ofReal π := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ0]
    rw [e]
    exact (add_le_add hcard le_rfl).trans hvol
  rw [← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity), abs_of_pos (by positivity)] at h2

  have hηD0 : 0 < η * D := by positivity
  have hD1 : D ≤ η * D ^ 2 := by nlinarith only [hηD, hD]
  have hηs : η ≤ 1 / 25 := by
    have : δ * √δ ≤ 1 := by nlinarith
    linarith
  have hηD2 : (η * D + 1) ^ 2 ≤ 4 * η * (η * D ^ 2) := by nlinarith only [hηD, hηD0]
  have hηD3 : 4 * η * (η * D ^ 2) ≤ η * D ^ 2 := by
    have : 0 ≤ η * D ^ 2 := by positivity
    nlinarith only [this, hηs]
  have hexp : ρ ^ 2 * π = π * D ^ 2 / 4 + π * (η * D ^ 2 + D + (η * D + 1) ^ 2) := by
    rw [hρ]; ring
  have hbig : π * (η * D ^ 2 + D + (η * D + 1) ^ 2) ≤ π * (3 * η * D ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    linarith only [hD1, hηD2, hηD3]
  have h3 : 2 * c * w ≤ π * (3 * η * D ^ 2) + E := by linarith only [h2, hlat, hexp, hbig]
  have h4 : π * (3 * η * D ^ 2) + E ≤ 11 * (δ * √δ / 25) * D ^ 2 := by
    have hπ1 := Real.pi_lt_d2
    have hDsq : 0 ≤ D ^ 2 := by positivity
    have hηDsq : 0 ≤ η * D ^ 2 := by positivity
    have h7 : π * (3 * η * D ^ 2) ≤ 3.15 * (3 * η * D ^ 2) :=
      mul_le_mul_of_nonneg_right hπ1.le (by positivity)
    have h8 : η * D ^ 2 ≤ δ * √δ / 25 * D ^ 2 := mul_le_mul_of_nonneg_right hη hDsq
    nlinarith only [h7, h8, hE, hηDsq]
  have h5 : 2 * c * w = δ * √δ * D ^ 2 / 2 := by rw [hc, hw]; ring
  have h6 : 0 < δ * √δ * D ^ 2 := by positivity
  linarith only [h3, h4, h5, h6]

def sideDir (p : Plane × Plane) : Plane := ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)

structure RoundData (X : Finset Plane) (O : Plane) (D η δ : ℝ) : Prop where
  ball : ∀ x ∈ X, dist x O ≤ D / 2 + η * D
  support : ∀ ν : Plane, ‖ν‖ = 1 → ∃ x ∈ X, D / 2 - δ * D ≤ inner ℝ (x - O) ν
  η_le : η ≤ δ
  η_nonneg : 0 ≤ η
  δ_le : δ ≤ 1
  D_pos : 0 < D

lemma norm_sideDir {p : Plane × Plane} (h : p.1 ≠ p.2) : ‖sideDir p‖ = 1 := by
  have h0 : ‖p.2 - p.1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm h))
  rw [sideDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]

lemma det2_smul_left (c : ℝ) (d z : Plane) : det2 (c • d) z = c * det2 d z := by
  unfold det2; simp; ring

lemma inner_sideNormal_nonpos {X : Finset Plane} {p : Plane × Plane} (hp : IsCcwHullSide X p.1 p.2)
    {y : Plane} (hy : y ∈ X) : inner ℝ (y - p.1) (-rot (sideDir p)) ≤ 0 := by
  rw [inner_neg_right, inner_rot_eq_det2, sideDir, det2_smul_left, neg_nonpos]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hp.2.2.2 y hy)

lemma inner_sideNormal_side (p : Plane × Plane) :
    inner ℝ (p.2 - p.1) (-rot (sideDir p)) = 0 := by
  rw [inner_neg_right, inner_rot_eq_det2, sideDir, det2_smul_left, neg_eq_zero]
  unfold det2; ring

lemma side_endpoint_proj {X : Finset Plane} {O : Plane} {D η δ : ℝ} (hR : RoundData X O D η δ)
    {p : Plane × Plane} (hp : IsCcwHullSide X p.1 p.2) {n : Plane} (hn : ‖n‖ = 1) {ε : ℝ}
    (hε : ‖sideDir p - n‖ ≤ ε) {x : Plane} (hx : x = p.1 ∨ x = p.2) :
    |inner ℝ (x - O) n| ≤ D * √(3 * δ) + D * ε / 2 := by
  set u := sideDir p with hu
  have hu1 : ‖u‖ = 1 := norm_sideDir hp.2.2.1
  set ν := -rot u with hν
  have hν1 : ‖ν‖ = 1 := by rw [hν, norm_neg, norm_rot, hu1]
  have hxX : x ∈ X := by
    rcases hx with rfl | rfl
    · exact mem_of_mem_hullVertices hp.1
    · exact mem_of_mem_hullVertices hp.2.1

  have hsupp : ∀ y ∈ X, inner ℝ (y - x) ν ≤ 0 := by
    intro y hy
    rcases hx with rfl | rfl
    · exact inner_sideNormal_nonpos hp hy
    · have e : y - p.2 = (y - p.1) - (p.2 - p.1) := by abel
      rw [e, inner_sub_left, inner_sideNormal_side, sub_zero]
      exact inner_sideNormal_nonpos hp hy
  obtain ⟨y, hyX, hy⟩ := hR.support ν hν1
  have hxν : D / 2 - δ * D ≤ inner ℝ (x - O) ν := by
    have e : x - O = (y - O) - (y - x) := by abel
    rw [e, inner_sub_left]
    linarith [hsupp y hyX]
  have hxO : ‖x - O‖ ≤ D / 2 + η * D := by rw [← dist_eq_norm]; exact hR.ball x hxX
  have hD := hR.D_pos

  set e := x - O - (D / 2) • ν with he
  have he2 : ‖e‖ ^ 2 ≤ 3 * δ * D ^ 2 := by
    have : ‖e‖ ^ 2 = ‖x - O‖ ^ 2 - D * inner ℝ (x - O) ν + D ^ 2 / 4 := by
      rw [he, norm_sub_sq_real, norm_smul, real_inner_smul_right, hν1, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < D / 2)]
      ring
    rw [this]
    have h1 : ‖x - O‖ ^ 2 ≤ (D / 2 + η * D) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hxO 2
    have hη := hR.η_le
    have hη0 := hR.η_nonneg
    have hδ := hR.δ_le
    have k1 : D * (D / 2 - δ * D) ≤ D * inner ℝ (x - O) ν := mul_le_mul_of_nonneg_left hxν hD.le
    have k2 : η + η ^ 2 ≤ 2 * δ := by nlinarith
    have k3 : (D / 2 + η * D) ^ 2 - D * (D / 2 - δ * D) + D ^ 2 / 4 =
        D ^ 2 * (η + η ^ 2 + δ) := by ring
    have k4 : D ^ 2 * (η + η ^ 2 + δ) ≤ D ^ 2 * (3 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg D)
    nlinarith
  have hen : ‖e‖ ≤ D * √(3 * δ) := by
    have h3 : 0 ≤ 3 * δ := by have := hR.η_nonneg; have := hR.η_le; linarith
    rw [← Real.sqrt_sq (norm_nonneg e), show D * √(3 * δ) = √(3 * δ * D ^ 2) by
      rw [Real.sqrt_mul h3, Real.sqrt_sq hD.le, mul_comm]]
    exact Real.sqrt_le_sqrt he2

  have hνn : |inner ℝ ν n| ≤ ε := by
    have e1 : inner ℝ ν n = -inner ℝ n (rot (u - n)) := by
      rw [hν, rot_sub, inner_neg_left, inner_sub_right, real_inner_comm, inner_rot_self]; ring
    rw [e1, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn, norm_rot, one_mul]; exact hε
  have hsplit : inner ℝ (x - O) n = inner ℝ e n + D / 2 * inner ℝ ν n := by
    rw [he, inner_sub_left (x - O) ((D / 2) • ν) n, real_inner_smul_left]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h1 : |inner ℝ e n| ≤ ‖e‖ := by
    have := abs_real_inner_le_norm e n; rwa [hn, mul_one] at this
  have h2 : |D / 2 * inner ℝ ν n| ≤ D * ε / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < D / 2)]
    nlinarith
  linarith

lemma side_proj_ge {X : Finset Plane} (hX : IsSeparated X) {p : Plane × Plane}
    (hp : IsCcwHullSide X p.1 p.2) {n : Plane} (hn : ‖n‖ = 1) {ε : ℝ} (hε1 : ε ≤ 3 / 4)
    (hε : ‖sideDir p - n‖ ≤ ε) : 1 / 2 ≤ |inner ℝ (p.2 - p.1) n| := by
  have hu1 : ‖sideDir p‖ = 1 := norm_sideDir hp.2.2.1
  have hL : 1 ≤ ‖p.2 - p.1‖ := by
    rw [← dist_eq_norm]
    exact hX _ (mem_of_mem_hullVertices hp.2.1) _ (mem_of_mem_hullVertices hp.1)
      (Ne.symm hp.2.2.1)
  have hun : 23 / 32 ≤ inner ℝ (sideDir p) n := by
    have h := norm_sub_sq_real (sideDir p) n
    rw [hu1, hn] at h
    have : ‖sideDir p - n‖ ^ 2 ≤ 9 / 16 := by
      have h0 := norm_nonneg (sideDir p - n)
      nlinarith
    linarith
  have e : inner ℝ (p.2 - p.1) n = ‖p.2 - p.1‖ * inner ℝ (sideDir p) n := by
    have h0 : ‖p.2 - p.1‖ ≠ 0 := by linarith
    rw [sideDir, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  rw [e]
  refine le_trans ?_ (le_abs_self _)
  nlinarith

lemma ccwHullSides_subset_hullPairs (X : Finset Plane) : ccwHullSides X ⊆ hullPairs X := by
  intro p hp
  have h := mem_ccwHullSides.1 hp
  unfold hullPairs
  exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h.1, h.2.1, h.2.2.1⟩,
    Or.inl fun x hx => h.2.2.2 x (mem_of_mem_hullVertices hx)⟩

lemma card_sides_near_dir {X : Finset Plane} (hX : IsSeparated X) {O : Plane} {D η δ : ℝ}
    (hR : RoundData X O D η δ) {n : Plane} (hn : ‖n‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 3 / 4) :
    (((ccwHullSides X).filter (fun p => ‖sideDir p - n‖ ≤ ε)).card : ℝ) ≤
      16 * (D * √(3 * δ) + D * ε / 2) := by
  set S := (ccwHullSides X).filter (fun p => ‖sideDir p - n‖ ≤ ε) with hS
  set h := D * √(3 * δ) + D * ε / 2 with hh
  have hD := hR.D_pos
  have hh0 : 0 ≤ h := by positivity
  have hmem : ∀ p ∈ S, IsCcwHullSide X p.1 p.2 ∧ ‖sideDir p - n‖ ≤ ε := fun p hp =>
    ⟨mem_ccwHullSides.1 (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩
  have hsum := sum_abs_inner_subset_le (X := X) (S := S)
    ((Finset.filter_subset _ _).trans (ccwHullSides_subset_hullPairs X)) hn
    (a0 := inner ℝ O n - h) (b0 := inner ℝ O n + h) (by linarith) (by
      intro p hp
      obtain ⟨hps, hpε⟩ := hmem p hp
      have k : ∀ x, x = p.1 ∨ x = p.2 → inner ℝ O n - h ≤ inner ℝ x n ∧
          inner ℝ x n ≤ inner ℝ O n + h := by
        intro x hx
        have := side_endpoint_proj hR hps hn hpε hx
        rw [inner_sub_left] at this
        constructor <;> linarith [abs_le.1 this]
      exact ⟨k _ (Or.inl rfl), k _ (Or.inr rfl)⟩)
  have hlow : (S.card : ℝ) * (1 / 2) ≤ ∑ p ∈ S, |inner ℝ (p.2 - p.1) n| := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp =>
      side_proj_ge hX (hmem p hp).1 hn hε1 (hmem p hp).2
  linarith

lemma dir6_eq_pow_sideDir (p : Plane × Plane) : dir6 (p.2 - p.1) = (toC (sideDir p)) ^ 6 := by
  unfold dir6 sideDir
  rw [map_smul, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]

lemma card_ccwHullSides_le (X : Finset Plane) :
    (ccwHullSides X).card ≤ (hullVertices X).card := by
  refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => (mem_ccwHullSides.1 hp).1) ?_
  intro p hp q hq h
  simp only at h
  have hq' := mem_ccwHullSides.1 hq
  rw [← h] at hq'
  exact Prod.ext h ((mem_ccwHullSides.1 hp).succ_unique hq')

lemma norm_toC_sub_eq (a : Plane) (b : ℂ) : ‖toC a - b‖ = ‖a - toC.symm b‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← toC.symm.dist_map, LinearIsometryEquiv.symm_apply_apply]

lemma card_sides_near_dir6 {X : Finset Plane} (hX : IsSeparated X) (h2 : 2 ≤ X.card) {O : Plane}
    {η δ : ℝ} (hR : RoundData X O (diam X) η δ) (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((ccwHullSides X).filter (fun p => ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℝ) ≤
      192 * diam X * (√δ + ρ) := by
  set D := diam X with hDdef
  have hD := hR.D_pos
  have hsδ := Real.sqrt_nonneg δ
  set F := (ccwHullSides X).filter (fun p => ‖dir6 (p.2 - p.1) - c‖ ≤ ρ) with hF
  by_cases hbig : 3 / 16 < ρ
  · have h1 : (F.card : ℝ) ≤ (hullVertices X).card := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_ccwHullSides_le X)
    have h3 := hullVertices_card_le_pi_mul_diam hX h2
    have hpi := Real.pi_lt_d2
    nlinarith
  push_neg at hbig
  rcases F.eq_empty_or_nonempty with hF0 | ⟨q, hq⟩
  · rw [hF0, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨hqS, hqc⟩ := Finset.mem_filter.1 hq
  have hqs := mem_ccwHullSides.1 hqS
  set w := toC (sideDir q) with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_toC, norm_sideDir hqs.2.2.1]

  have hcover : F ⊆ sixRoots.biUnion (fun ζ => (ccwHullSides X).filter
      (fun p => ‖sideDir p - toC.symm (ζ * w)‖ ≤ 4 * ρ)) := by
    intro p hp
    obtain ⟨hpS, hpc⟩ := Finset.mem_filter.1 hp
    have hps := mem_ccwHullSides.1 hpS
    have hz1 : ‖toC (sideDir p)‖ = 1 := by rw [norm_toC, norm_sideDir hps.2.2.1]
    have h6 : ‖toC (sideDir p) ^ 6 - w ^ 6‖ ≤ 2 * ρ := by
      rw [hw, ← dir6_eq_pow_sideDir, ← dir6_eq_pow_sideDir,
        show dir6 (p.2 - p.1) - dir6 (q.2 - q.1) =
          (dir6 (p.2 - p.1) - c) - (dir6 (q.2 - q.1) - c) by ring]
      refine (norm_sub_le _ _).trans ?_
      linarith
    obtain ⟨ζ, hζ, hnear⟩ := sixth_root_near hz1 hw1 (by linarith) h6
    refine Finset.mem_biUnion.2 ⟨ζ, hζ, Finset.mem_filter.2 ⟨hpS, ?_⟩⟩
    rw [← norm_toC_sub_eq]; linarith
  have hpiece : ∀ ζ ∈ sixRoots, ((((ccwHullSides X).filter
      (fun p => ‖sideDir p - toC.symm (ζ * w)‖ ≤ 4 * ρ)).card : ℕ) : ℝ) ≤
        16 * (D * √(3 * δ) + D * (4 * ρ) / 2) := by
    intro ζ hζ
    have hn : ‖toC.symm (ζ * w)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_mul, norm_of_mem_sixRoots hζ, hw1, one_mul]
    exact card_sides_near_dir hX hR hn (by positivity) (by linarith)
  have hcard : (F.card : ℝ) ≤ 6 * (16 * (D * √(3 * δ) + D * (4 * ρ) / 2)) := by
    have h1 : (F.card : ℝ) ≤ ∑ ζ ∈ sixRoots, ((((ccwHullSides X).filter
        (fun p => ‖sideDir p - toC.symm (ζ * w)‖ ≤ 4 * ρ)).card : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h2 := Finset.sum_le_sum hpiece
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (sixRoots.card : ℝ) ≤ 6 := by exact_mod_cast card_sixRoots_le
    have h4 : 0 ≤ 16 * (D * √(3 * δ) + D * (4 * ρ) / 2) := by positivity
    nlinarith
  have hs3 : √(3 * δ) ≤ 2 * √δ := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this hsδ
  have : D * √(3 * δ) ≤ D * (2 * √δ) := mul_le_mul_of_nonneg_left hs3 hD.le
  nlinarith

theorem hull_direction_spread_of_round {X : Finset Plane} (hX : IsSeparated X)
    (h2 : 2 ≤ X.card) {O : Plane} {η δ : ℝ} (hR : RoundData X O (diam X) η δ)
    (Cs : Finset ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((ccwHullSides X).filter (fun p => ∃ c ∈ Cs, ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℝ) ≤
      192 * diam X * Cs.card * (√δ + ρ) := by
  have hsub : (ccwHullSides X).filter (fun p => ∃ c ∈ Cs, ‖dir6 (p.2 - p.1) - c‖ ≤ ρ) ⊆
      Cs.biUnion (fun c => (ccwHullSides X).filter (fun p => ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)) := by
    intro p hp
    obtain ⟨hpS, c, hc, hpc⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨hpS, hpc⟩⟩
  have h1 : (((ccwHullSides X).filter (fun p => ∃ c ∈ Cs, ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℝ)
      ≤ ∑ c ∈ Cs, ((((ccwHullSides X).filter
        (fun p => ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2' := Finset.sum_le_sum fun c (_ : c ∈ Cs) => card_sides_near_dir6 hX h2 hR c hρ
  rw [Finset.sum_const, nsmul_eq_mul] at h2'
  linarith

theorem hull_direction_spread_rate : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ X, IsOptimal n X →
    ∀ (Cs : Finset ℂ) (ρ : ℝ), 0 ≤ ρ →
      (((ccwHullSides X).filter (fun p => ∃ c ∈ Cs, ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℝ) ≤
        C * diam X * Cs.card * (ρ + diam X ^ (-(1 / 9 : ℝ))) := by
  refine ⟨1920, ?_⟩
  filter_upwards [eventually_ge_atTop 2, round_center_rate,
    tendsto_minDiam.eventually_ge_atTop (20 ^ 9)] with n hn hrc hD X hX Cs ρ hρ
  rw [← hX.diam_eq] at hD
  obtain ⟨O, hO⟩ := hrc X hX
  set D := diam X with hDdef
  have hD0 : 0 < D := by linarith
  set s := D ^ (1 / 9 : ℝ) with hs
  have hs9 : s ^ 9 = D := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hs0 : 0 < s := by positivity
  have hs20 : 20 ≤ s := by
    by_contra h; push_neg at h
    have : s ^ 9 < 20 ^ 9 := by gcongr
    linarith
  have h3 : D ^ (-(1 / 3 : ℝ)) = (s ^ 3)⁻¹ := by
    have : s ^ 3 = D ^ (1 / 3 : ℝ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
    rw [Real.rpow_neg hD0.le, this]
  have h9 : D ^ (-(1 / 9 : ℝ)) = s⁻¹ := by rw [Real.rpow_neg hD0.le]
  rw [h3] at hO
  rw [h9]
  set η := 40 * (s ^ 3)⁻¹ with hη
  set δ := 100 * (s ^ 2)⁻¹ with hδ
  have hsqδ : √δ = 10 * s⁻¹ := by
    rw [hδ, show (100 : ℝ) * (s ^ 2)⁻¹ = (10 * s⁻¹) ^ 2 by field_simp; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hη0 : 0 ≤ η := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
  have hηδ : η ≤ δ := by
    rw [hη, hδ, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [pow_pos hs0 2]
  have hηδ' : η ≤ δ * √δ / 25 := by
    rw [hsqδ, hη, hδ]
    have : 100 * (s ^ 2)⁻¹ * (10 * s⁻¹) / 25 = 40 * (s ^ 3)⁻¹ := by field_simp; ring
    exact this.ge
  have hηD40 : 40 ≤ η * D := by
    rw [hη, ← hs9]
    have : 40 * (s ^ 3)⁻¹ * s ^ 9 = 40 * s ^ 6 := by field_simp
    rw [this]
    have : 1 ≤ s ^ 6 := one_le_pow₀ (by linarith)
    linarith
  have hηD : 1 ≤ η * D := by linarith
  have hE : √3 / 2 * (deficitK * D) ≤ η * D ^ 2 := by
    have h3lt : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    unfold deficitK
    nlinarith [mul_le_mul_of_nonneg_right hηD40 hD0.le,
      mul_nonneg (sub_nonneg.2 h3lt.le) hD0.le]
  have hlat : π * D ^ 2 / 4 ≤ X.card * (√3 / 2) + √3 / 2 * (deficitK * D) := by
    have h := minDiam_sq_le n (by omega)
    rw [← hX.diam_eq] at h
    unfold aStar at h
    rw [le_div_iff₀ Real.pi_pos] at h
    rw [hX.1.1]
    linarith
  have hR : RoundData X O D η δ :=
    { ball := hO
      support := fun ν hν => exists_support_ge_sharp hX.1.2 hν hD0 hδ0 hδ1 hηδ' hηD hE hlat hO
      η_le := hηδ
      η_nonneg := hη0
      δ_le := by linarith
      D_pos := hD0 }
  have key := hull_direction_spread_of_round hX.1.2 (by rw [hX.1.1]; exact hn) hR Cs hρ
  rw [hsqδ] at key
  refine key.trans (le_of_eq_of_le rfl ?_)
  have : 0 ≤ D * Cs.card := by positivity
  have hsi : 0 ≤ s⁻¹ := by positivity
  nlinarith

end Erdos99

end

end HullSpread

section PropagationLedger

open scoped BigOperators Real
open Filter Topology

noncomputable section

namespace Erdos99

namespace Propagation

def markedCap (k : ℕ) : ℝ :=
  if k ≤ 6 then 2 else if k ≤ 8 then 3 else ((k : ℝ) - 4) - ((k : ℝ) - 8) / 4

def netAbsorbed (k a : ℕ) : ℝ :=
  (a : ℝ) - (if k = 5 ∧ 2 ≤ a then 1 else 0) - (if k = 7 ∧ 3 ≤ a then 1 else 0)

def emitted (k a : ℕ) : ℕ := if (k = 5 ∧ 2 ≤ a) ∨ (k = 7 ∧ 3 ≤ a) then 1 else 0

def faceNetCap (k : ℕ) : ℝ :=
  ((k : ℝ) - 4) - (if k = 7 then 1 else 0) - (if k = 8 then 1 else 0) - ((k - 8 : ℕ) : ℝ) / 4

lemma faceNetCap_five : faceNetCap 5 = 1 := by norm_num [faceNetCap]
lemma faceNetCap_six : faceNetCap 6 = 2 := by norm_num [faceNetCap]
lemma faceNetCap_seven : faceNetCap 7 = 2 := by norm_num [faceNetCap]
lemma faceNetCap_eight : faceNetCap 8 = 3 := by norm_num [faceNetCap]

lemma faceNetCap_of_nine_le {k : ℕ} (hk : 9 ≤ k) :
    faceNetCap k = ((k : ℝ) - 4) - ((k : ℝ) - 8) / 4 := by
  unfold faceNetCap
  rw [if_neg (by omega), if_neg (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

lemma netAbsorbed_add_emitted (k a : ℕ) : netAbsorbed k a + emitted k a = a := by
  unfold netAbsorbed emitted
  by_cases h5 : k = 5 ∧ 2 ≤ a
  · have h7 : ¬ (k = 7 ∧ 3 ≤ a) := by omega
    simp [h5]
  · by_cases h7 : k = 7 ∧ 3 ≤ a
    · simp [h7]
    · simp [h5, h7]

lemma emitted_eq_zero {k a : ℕ} (hk : k ≠ 5 ∧ k ≠ 7) : emitted k a = 0 := by
  unfold emitted; rw [if_neg (by omega)]

theorem netAbsorbed_le_faceNetCap {k a : ℕ} (hk : 5 ≤ k) (ha : (a : ℝ) ≤ markedCap k) :
    netAbsorbed k a ≤ faceNetCap k := by
  unfold markedCap at ha
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ 9 ≤ k by omega) with rfl | rfl | rfl | rfl | h9
  · norm_num at ha
    have : a ≤ 2 := by exact_mod_cast ha
    rw [faceNetCap_five]; unfold netAbsorbed
    interval_cases a <;> norm_num
  · norm_num at ha
    rw [faceNetCap_six]; unfold netAbsorbed; norm_num; exact ha
  · norm_num at ha
    have : a ≤ 3 := by exact_mod_cast ha
    rw [faceNetCap_seven]; unfold netAbsorbed
    interval_cases a <;> norm_num
  · norm_num at ha
    rw [faceNetCap_eight]; unfold netAbsorbed; norm_num; exact ha
  · rw [if_neg (by omega), if_neg (by omega)] at ha
    rw [faceNetCap_of_nine_le h9]; unfold netAbsorbed
    rw [if_neg (by omega), if_neg (by omega)]; linarith

theorem sum_faceNetCap {ι : Type*} (s : Finset ι) (size : ι → ℕ) (hs : ∀ i ∈ s, 5 ≤ size i) :
    ∑ i ∈ s, faceNetCap (size i) =
      (∑ i ∈ s, ((size i - 4 : ℕ) : ℝ)) - (s.filter (fun i => size i = 7)).card
        - (s.filter (fun i => size i = 8)).card - (∑ i ∈ s, ((size i - 8 : ℕ) : ℝ)) / 4 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_div]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have := hs i hi
  unfold faceNetCap
  rw [Nat.cast_sub (by omega : 4 ≤ size i)]
  push_cast
  split_ifs <;> ring

lemma le_highIncidence {k : ℕ} (hk : 7 ≤ k) :
    (k : ℝ) ≤ 7 * (if k = 7 then 1 else 0) + 8 * (if k = 8 then 1 else 0) + 9 * ((k - 8 : ℕ) : ℝ) := by
  rcases (show k = 7 ∨ k = 8 ∨ 9 ≤ k by omega) with rfl | rfl | h9
  · norm_num
  · norm_num
  · rw [if_neg (by omega), if_neg (by omega), Nat.cast_sub (by omega)]
    have : (9 : ℝ) ≤ k := by exact_mod_cast h9
    push_cast; linarith

theorem sum_highIncidence_le {ι : Type*} (s : Finset ι) (size : ι → ℕ) :
    ∑ i ∈ s.filter (fun i => 7 ≤ size i), (size i : ℝ) ≤
      7 * (s.filter (fun i => size i = 7)).card + 8 * (s.filter (fun i => size i = 8)).card
        + 9 * ∑ i ∈ s, ((size i - 8 : ℕ) : ℝ) := by
  have h7 : (s.filter (fun i => size i = 7)) = (s.filter (fun i => 7 ≤ size i)).filter
      (fun i => size i = 7) := by
    rw [Finset.filter_filter]; congr 1; ext i; omega
  have h8 : (s.filter (fun i => size i = 8)) = (s.filter (fun i => 7 ≤ size i)).filter
      (fun i => size i = 8) := by
    rw [Finset.filter_filter]; congr 1; ext i; omega
  have hQ : ∑ i ∈ s.filter (fun i => 7 ≤ size i), ((size i - 8 : ℕ) : ℝ) ≤
      ∑ i ∈ s, ((size i - 8 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  rw [h7, h8, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  have key : ∑ i ∈ s.filter (fun i => 7 ≤ size i), (size i : ℝ) ≤
      ∑ i ∈ s.filter (fun i => 7 ≤ size i), (7 * (if size i = 7 then (1 : ℝ) else 0) +
        8 * (if size i = 8 then 1 else 0) + 9 * ((size i - 8 : ℕ) : ℝ)) :=
    Finset.sum_le_sum (fun i hi => le_highIncidence (Finset.mem_filter.1 hi).2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at key
  have hQ' : ∑ i ∈ s.filter (fun i => 7 ≤ size i), 9 * ((size i - 8 : ℕ) : ℝ) ≤
      9 * ∑ i ∈ s, ((size i - 8 : ℕ) : ℝ) := by rw [← Finset.mul_sum]; linarith
  linarith

theorem frontier_ge_of_ledger {u σ ρ Δ f₇ f₈ Q₉ Aface Acap Lost F Bsrc B₁ B₂ B₃ : ℝ}
    (hΔ : Δ = u - σ - ρ) (hcons : u - Bsrc ≤ Aface + Acap + Lost + F)
    (hface : Aface ≤ σ - f₇ - f₈ - Q₉ / 4 + B₁) (hcap : Acap ≤ 2 * ρ / 3 + B₂)
    (hlost : Lost ≤ B₃) :
    (Δ + ρ / 3 + f₇ + f₈ + Q₉ / 4) - (Bsrc + B₁ + B₂ + B₃) ≤ F := by
  subst hΔ; linarith

theorem conservation_S1 (K : ℕ) (F : ℕ → ℝ) {S B N : ℝ}
    (hF : ∀ j ∈ Finset.Icc 1 K, S - B ≤ F j) (hsum : ∑ j ∈ Finset.Icc 1 K, F j ≤ N) :
    K * S ≤ N + K * B := by
  have h := Finset.card_nsmul_le_sum (Finset.Icc 1 K) F (S - B) hF
  rw [Nat.card_Icc, nsmul_eq_mul] at h
  simp only [add_tsub_cancel_right] at h
  nlinarith

theorem stability_of_S1 {K : ℕ} (hK : 0 < K) {Δ ρ f₇ f₈ Q₉ N B D : ℝ}
    (hΔ : 0 ≤ Δ) (hρ : 0 ≤ ρ) (h7 : 0 ≤ f₇) (h8 : 0 ≤ f₈) (hQ : 0 ≤ Q₉)
    (hS1 : K * (Δ + ρ / 3 + f₇ + f₈ + Q₉ / 4) ≤ N + K * B) (hN : N ≤ π * D) :
    Δ ≤ π * D / K + B ∧ ρ / 3 ≤ π * D / K + B ∧ f₇ ≤ π * D / K + B ∧ f₈ ≤ π * D / K + B ∧
      Q₉ / 4 ≤ π * D / K + B := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hS : Δ + ρ / 3 + f₇ + f₈ + Q₉ / 4 ≤ π * D / K + B := by
    rw [div_add' _ _ _ hK'.ne', le_div_iff₀ hK']; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem stability_eventually {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 8 * π / η < K) {B : ℝ → ℝ}
    (hB : Tendsto (fun D => B D / D) atTop (𝓝 0)) :
    ∀ᶠ D in atTop, π * D / K + B D ≤ η / 4 * D := by
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hev : ∀ᶠ D in atTop, B D / D < η / 8 := (tendsto_order.1 hB).2 _ (by positivity)
  filter_upwards [hev, eventually_gt_atTop 0] with D hD hD0
  rw [div_lt_iff₀ hD0] at hD
  have h1 : π / K < η / 8 := by
    rw [div_lt_iff₀ hK0]
    rw [div_lt_iff₀ hη] at hK
    nlinarith
  have h2 : π * D / K = π / K * D := by ring
  rw [h2]
  nlinarith

def scaleExp (j : ℕ) : ℝ := 1 / (20 * 4 ^ j)

lemma scaleExp_pos (j : ℕ) : 0 < scaleExp j := by unfold scaleExp; positivity

lemma scaleExp_le (j : ℕ) : scaleExp j ≤ 1 / 20 := by
  unfold scaleExp
  apply one_div_le_one_div_of_le (by norm_num)
  have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  linarith

lemma scaleExp_succ (j : ℕ) : scaleExp j = 4 * scaleExp (j + 1) := by
  unfold scaleExp; rw [pow_succ]; field_simp

lemma scaleExp_anti {i j : ℕ} (h : i ≤ j) : scaleExp j ≤ scaleExp i := by
  unfold scaleExp
  apply one_div_le_one_div_of_le (by positivity)
  have : (4 : ℝ) ^ i ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) h
  linarith

def triDet (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

lemma triDet_move_first (p p' q r : ℝ × ℝ) :
    |triDet p q r - triDet p' q r| ≤ (|p.1 - p'.1| + |p.2 - p'.2|) * (|q.1 - r.1| + |q.2 - r.2|) := by
  have e : triDet p q r - triDet p' q r = (p.1 - p'.1) * (q.2 - r.2) - (p.2 - p'.2) * (q.1 - r.1) := by
    unfold triDet; ring
  rw [e]
  calc |(p.1 - p'.1) * (q.2 - r.2) - (p.2 - p'.2) * (q.1 - r.1)|
      ≤ |p.1 - p'.1| * |q.2 - r.2| + |p.2 - p'.2| * |q.1 - r.1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ _ := by
        have := abs_nonneg (p.1 - p'.1); have := abs_nonneg (p.2 - p'.2)
        have := abs_nonneg (q.1 - r.1); have := abs_nonneg (q.2 - r.2)
        nlinarith

lemma triDet_cycle (p q r : ℝ × ℝ) : triDet p q r = triDet q r p := by unfold triDet; ring

theorem triArea_perturb {p q r p' q' r' : ℝ × ℝ} {δ R : ℝ}
    (hp : |p.1 - p'.1| ≤ δ ∧ |p.2 - p'.2| ≤ δ) (hq : |q.1 - q'.1| ≤ δ ∧ |q.2 - q'.2| ≤ δ)
    (hr : |r.1 - r'.1| ≤ δ ∧ |r.2 - r'.2| ≤ δ)
    (hb : ∀ z ∈ ({p, q, r, p', q', r'} : Set (ℝ × ℝ)), |z.1| ≤ R ∧ |z.2| ≤ R) :
    |triDet p q r - triDet p' q' r'| ≤ 3 * (2 * δ) * (4 * R) := by
  have bd : ∀ z ∈ ({p, q, r, p', q', r'} : Set (ℝ × ℝ)), ∀ w ∈ ({p, q, r, p', q', r'} : Set (ℝ × ℝ)),
      |z.1 - w.1| + |z.2 - w.2| ≤ 4 * R := by
    intro z hz w hw
    obtain ⟨a1, a2⟩ := hb z hz; obtain ⟨b1, b2⟩ := hb w hw
    have := abs_sub z.1 w.1; have := abs_sub z.2 w.2
    linarith
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hp.1
  have m1 := triDet_move_first p p' q r
  have m2 := triDet_move_first q q' r p'
  have m3 := triDet_move_first r r' p' q'
  have b1 := bd q (by simp) r (by simp)
  have b2 := bd r (by simp) p' (by simp)
  have b3 := bd p' (by simp) q' (by simp)
  have e2 : triDet p' q r = triDet q r p' := triDet_cycle _ _ _
  have e2' : triDet p' q' r = triDet q' r p' := triDet_cycle _ _ _
  have e3 : triDet p' q' r = triDet r p' q' := by unfold triDet; ring
  have e3' : triDet p' q' r' = triDet r' p' q' := by unfold triDet; ring
  have c1 : |triDet p q r - triDet p' q r| ≤ (2 * δ) * (4 * R) :=
    m1.trans (mul_le_mul (by linarith [hp.1, hp.2]) b1 (by positivity) (by linarith))
  have c2 : |triDet p' q r - triDet p' q' r| ≤ (2 * δ) * (4 * R) := by
    rw [e2, e2']
    exact m2.trans (mul_le_mul (by linarith [hq.1, hq.2]) b2 (by positivity) (by linarith))
  have c3 : |triDet p' q' r - triDet p' q' r'| ≤ (2 * δ) * (4 * R) := by
    rw [e3, e3']
    exact m3.trans (mul_le_mul (by linarith [hr.1, hr.2]) b3 (by positivity) (by linarith))
  calc |triDet p q r - triDet p' q' r'|
      = |(triDet p q r - triDet p' q r) + (triDet p' q r - triDet p' q' r) +
          (triDet p' q' r - triDet p' q' r')| := by ring_nf
    _ ≤ |triDet p q r - triDet p' q r| + |triDet p' q r - triDet p' q' r| +
          |triDet p' q' r - triDet p' q' r'| := abs_add_three _ _ _
    _ ≤ _ := by linarith

theorem inscribed_sides_sq (x1 y1 x2 y2 x3 y3 R : ℝ) (h1 : x1^2 + y1^2 = R^2)
    (h2 : x2^2 + y2^2 = R^2) (h3 : x3^2 + y3^2 = R^2) :
    ((x1-x2)^2+(y1-y2)^2)*((x2-x3)^2+(y2-y3)^2)*((x3-x1)^2+(y3-y1)^2) =
      4*R^2*((x2-x1)*(y3-y1)-(x3-x1)*(y2-y1))^2 := by
  linear_combination (-3*R^2*x2^2 + 6*R^2*x2*x3 - 3*R^2*x3^2 + R^2*y2^2 - 2*R^2*y2*y3 + R^2*y3^2 + x1^2*x2^2 - 2*x1^2*x2*x3 + x1^2*x3^2 + x1^2*y2^2 - 2*x1^2*y2*y3 + x1^2*y3^2 - 2*x1*x2^3 + 2*x1*x2^2*x3 + 2*x1*x2*x3^2 - 2*x1*x2*y2^2 + 4*x1*x2*y2*y3 - 2*x1*x2*y3^2 - 2*x1*x3^3 - 2*x1*x3*y2^2 + 4*x1*x3*y2*y3 - 2*x1*x3*y3^2 + x2^4 - 2*x2^3*x3 + 2*x2^2*x3^2 + x2^2*y1^2 - 2*x2^2*y1*y2 - 2*x2^2*y1*y3 + 2*x2^2*y2^2 + 2*x2^2*y2*y3 + 2*x2^2*y3^2 - 2*x2*x3^3 - 2*x2*x3*y1^2 + 4*x2*x3*y1*y2 + 4*x2*x3*y1*y3 - 2*x2*x3*y2^2 - 8*x2*x3*y2*y3 - 2*x2*x3*y3^2 + x3^4 + x3^2*y1^2 - 2*x3^2*y1*y2 - 2*x3^2*y1*y3 + 2*x3^2*y2^2 + 2*x3^2*y2*y3 + 2*x3^2*y3^2 + y1^2*y2^2 - 2*y1^2*y2*y3 + y1^2*y3^2 - 2*y1*y2^3 + 2*y1*y2^2*y3 + 2*y1*y2*y3^2 - 2*y1*y3^3 + y2^4 + 2*y2^3*y3 - 6*y2^2*y3^2 + 2*y2*y3^3 + y3^4) * h1 + (2*R^4 - 4*R^2*x1^2 - 2*R^2*x1*x2 + 4*R^2*x1*x3 + R^2*x2^2 - 2*R^2*x2*x3 - R^2*x3^2 - 2*R^2*y1*y2 + R^2*y2^2 + 2*R^2*y2*y3 - 5*R^2*y3^2 + 4*x1^2*x2*x3 - 4*x1^2*y2*y3 + 8*x1^2*y3^2 - 2*x1*x2^2*x3 + 2*x1*x2*x3^2 + 4*x1*x2*y1*y3 - 2*x1*x2*y3^2 - 2*x1*x3^3 + 4*x1*x3*y1*y2 - 8*x1*x3*y1*y3 - 2*x1*x3*y2^2 + 4*x1*x3*y2*y3 - 2*x1*x3*y3^2 + x2^2*x3^2 - 2*x2^2*y1*y3 + x2^2*y3^2 - 2*x2*x3^3 + 4*x2*x3*y1*y3 - 2*x2*x3*y3^2 + x3^4 - 2*x3^2*y1*y2 + 2*x3^2*y1*y3 + x3^2*y2^2 - 2*x3^2*y2*y3 + 2*x3^2*y3^2 - 2*y1*y2^2*y3 + 2*y1*y2*y3^2 + 2*y1*y3^3 + y2^2*y3^2 - 2*y2*y3^3 + y3^4) * h2 + (-2*R^4 + 4*R^2*x1^2 + 2*R^2*x1*x2 - 4*R^2*x1*x3 + 4*R^2*x2^2 - 4*R^2*x2*x3 + 2*R^2*x3^2 + 2*R^2*y1*y2 + 2*R^2*y3^2 - 8*x1^2*x2^2 + 4*x1^2*x2*x3 - 4*x1^2*y2*y3 + 4*x1*x2^2*x3 - 2*x1*x2*x3^2 - 8*x1*x2*y1*y2 + 4*x1*x2*y1*y3 + 4*x1*x2*y2*y3 - 2*x1*x2*y3^2 + 4*x1*x3*y1*y2 - 4*x2^2*y1*y3 + 4*x2*x3*y1*y2 - 2*x3^2*y1*y2 - 2*y1*y2*y3^2) * h3

theorem triDet_inscribed_ge {p q r : ℝ × ℝ} {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (hp : p.1 ^ 2 + p.2 ^ 2 = R ^ 2) (hq : q.1 ^ 2 + q.2 ^ 2 = R ^ 2)
    (hr : r.1 ^ 2 + r.2 ^ 2 = R ^ 2)
    (hpq : s ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
    (hqr : s ^ 2 ≤ (q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2)
    (hrp : s ^ 2 ≤ (r.1 - p.1) ^ 2 + (r.2 - p.2) ^ 2) :
    s ^ 3 / (2 * R) ≤ |triDet p q r| := by
  have hid := inscribed_sides_sq p.1 p.2 q.1 q.2 r.1 r.2 R hp hq hr
  have h6 : (s ^ 3) ^ 2 ≤ (2 * R * |triDet p q r|) ^ 2 := by
    have e : (2 * R * |triDet p q r|) ^ 2 = 4 * R ^ 2 * triDet p q r ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [e]
    unfold triDet
    rw [← hid]
    have a1 : s ^ 2 * s ^ 2 ≤ ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2) :=
      mul_le_mul hpq hqr (by positivity) (by positivity)
    have a2 := mul_le_mul a1 hrp (by positivity) (by positivity)
    calc (s ^ 3) ^ 2 = s ^ 2 * s ^ 2 * s ^ 2 := by ring
      _ ≤ _ := a2
  have h3 : s ^ 3 ≤ 2 * R * |triDet p q r| :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h6
  rw [div_le_iff₀ (by positivity)]; linarith

end Propagation

end Erdos99

end

end PropagationLedger

section LocalCapacity

open scoped BigOperators Real

noncomputable section

open Classical

namespace Erdos99

open Fin.NatCast Fin.CommRing

structure UnitPolygon (k : ℕ) [NeZero k] where

  P : Fin k → Plane
  unit_edge : ∀ i, ‖P (i + 1) - P i‖ = 1
  sep : ∀ i j, i ≠ j → 1 ≤ dist (P i) (P j)

namespace UnitPolygon

variable {k : ℕ} [NeZero k] (Q : UnitPolygon k)

def edge (i : Fin k) : Plane := Q.P (i + 1) - Q.P i

lemma norm_edge (i : Fin k) : ‖Q.edge i‖ = 1 := Q.unit_edge i

lemma sum_edge : ∑ i, Q.edge i = 0 := by
  simp only [edge, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

lemma inner_edge_ge (i : Fin k) {e : Plane} (he : ‖e‖ = 1) : -1 ≤ inner ℝ (Q.edge i) e := by
  have := abs_real_inner_le_norm (Q.edge i) e
  rw [Q.norm_edge, he, one_mul] at this
  linarith [neg_abs_le (inner ℝ (Q.edge i) e)]

lemma sum_inner_edge (e : Plane) : ∑ i, inner ℝ (Q.edge i) e = 0 := by
  rw [← sum_inner, Q.sum_edge, inner_zero_left]

theorem projection_bound {e : Plane} (he : ‖e‖ = 1) {c : ℝ} {M : Finset (Fin k)}
    (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) : (M.card : ℝ) * (1 + c) ≤ k := by
  have hsum := Q.sum_inner_edge e
  rw [← Finset.sum_add_sum_compl M] at hsum
  have h1 : (M.card : ℝ) * c ≤ ∑ i ∈ M, inner ℝ (Q.edge i) e := by
    have := Finset.card_nsmul_le_sum M (fun i => inner ℝ (Q.edge i) e) c hM
    rwa [nsmul_eq_mul] at this
  have h2 : -(Mᶜ.card : ℝ) ≤ ∑ i ∈ Mᶜ, inner ℝ (Q.edge i) e := by
    have := Finset.card_nsmul_le_sum Mᶜ (fun i => inner ℝ (Q.edge i) e) (-1)
      (fun i _ => Q.inner_edge_ge i he)
    rw [nsmul_eq_mul] at this; linarith
  have h3 : (Mᶜ.card : ℝ) = k - M.card := by
    have : M.card ≤ k := by simpa using Finset.card_le_univ M
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub this]
  linarith

theorem capacity_ge_nine (hk : 9 ≤ k) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 9 / 10 ≤ c)
    {M : Finset (Fin k)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) :
    (M.card : ℝ) ≤ (k - 4) - (k - 8) / 4 := by
  have h := Q.projection_bound he hM
  have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (M.card : ℝ) * (19 / 10) ≤ k := by
    have : (M.card : ℝ) * (19 / 10) ≤ M.card * (1 + c) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  linarith

lemma exists_mem_succ_not_mem {M : Finset (Fin k)} (hne : M.Nonempty) (hnu : M ≠ Finset.univ) :
    ∃ i ∈ M, i + 1 ∉ M := by
  by_contra h
  push_neg at h
  obtain ⟨i0, hi0⟩ := hne
  have hall : ∀ n : ℕ, i0 + (n : Fin k) ∈ M := by
    intro n
    induction n with
    | zero => simpa using hi0
    | succ n ih =>
      have := h _ ih
      rwa [Nat.cast_succ, ← add_assoc]
  apply hnu
  ext j
  simp only [Finset.mem_univ, iff_true]
  have := hall (j - i0).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at this

lemma two_step_ge_one (hk : 3 ≤ k) (i : Fin k) : 1 ≤ ‖Q.edge i + Q.edge (i + 1)‖ := by
  have hne : i + 1 + 1 ≠ i := by
    intro h
    have h2 : ((2 : ℕ) : Fin k) = 0 := by
      have : i + ((2 : ℕ) : Fin k) = i + 0 := by
        rw [add_zero]; nth_rewrite 2 [← h]; push_cast; ring
      exact add_left_cancel this
    rw [Fin.natCast_eq_zero] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have := Q.sep _ _ hne
  rw [dist_eq_norm] at this
  convert this using 2 <;> first | (simp only [edge]; abel) | rfl

theorem half_marked_false (hk : 3 ≤ k) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 19 / 20 ≤ c)
    {M : Finset (Fin k)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e)
    (hhalf : 2 * M.card = k) (h4 : M.card ≤ 4) : False := by
  have hMne : M.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hMu : M ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hhalf; omega
  obtain ⟨i, hi, hi1⟩ := exists_mem_succ_not_mem hMne hMu
  set m : ℝ := (M.card : ℝ) with hm
  have hm4 : m ≤ 4 := by simp only [hm]; exact_mod_cast h4
  have hkm : (k : ℝ) = 2 * m := by simp only [hm]; exact_mod_cast hhalf.symm

  have hsum := Q.sum_inner_edge e
  rw [← Finset.sum_add_sum_compl M] at hsum
  have h1 : m * c ≤ ∑ j ∈ M, inner ℝ (Q.edge j) e := by
    have := Finset.card_nsmul_le_sum M (fun j => inner ℝ (Q.edge j) e) c hM
    rwa [nsmul_eq_mul] at this
  have hi1' : i + 1 ∈ Mᶜ := Finset.mem_compl.2 hi1
  have h2 : ∑ j ∈ Mᶜ, inner ℝ (Q.edge j) e =
      inner ℝ (Q.edge (i + 1)) e + ∑ j ∈ Mᶜ.erase (i + 1), inner ℝ (Q.edge j) e :=
    (Finset.add_sum_erase _ _ hi1').symm
  have h3 : -((Mᶜ.erase (i + 1)).card : ℝ) ≤ ∑ j ∈ Mᶜ.erase (i + 1), inner ℝ (Q.edge j) e := by
    have := Finset.card_nsmul_le_sum (Mᶜ.erase (i + 1)) (fun j => inner ℝ (Q.edge j) e) (-1)
      (fun j _ => Q.inner_edge_ge j he)
    rw [nsmul_eq_mul] at this; linarith
  have h4' : ((Mᶜ.erase (i + 1)).card : ℝ) = m - 1 := by
    rw [Finset.card_erase_of_mem hi1', Finset.card_compl, Fintype.card_fin]
    have : 1 ≤ k - M.card := by omega
    rw [Nat.cast_sub this, Nat.cast_sub (by omega)]
    push_cast; linarith
  have hx : inner ℝ (Q.edge (i + 1)) e ≤ -1 + m * (1 - c) := by linarith

  have hn1 : ‖Q.edge i - e‖ ^ 2 ≤ 2 * (1 - c) := by
    rw [norm_sub_sq_real, Q.norm_edge, he]; linarith [hM i hi]
  have hn2 : ‖Q.edge (i + 1) + e‖ ^ 2 ≤ 2 * m * (1 - c) := by
    rw [norm_add_sq_real, Q.norm_edge, he]; linarith
  have hsplit : Q.edge i + Q.edge (i + 1) = (Q.edge i - e) + (Q.edge (i + 1) + e) := by abel
  have htri := norm_add_le (Q.edge i - e) (Q.edge (i + 1) + e)
  rw [← hsplit] at htri
  have hge := Q.two_step_ge_one hk i
  set x := ‖Q.edge i - e‖
  set y := ‖Q.edge (i + 1) + e‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hx2 : x ^ 2 ≤ 1 / 10 := by nlinarith
  have hy2 : y ^ 2 ≤ 4 / 10 := by nlinarith
  have hxy : x * y ≤ 1 / 5 := by nlinarith [sq_nonneg (x * y), mul_self_nonneg (x * y - 1 / 5)]
  nlinarith

theorem capacity_five (Q : UnitPolygon 5) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 2 / 3 < c)
    {M : Finset (Fin 5)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) : M.card ≤ 2 := by
  have h := Q.projection_bound he hM
  by_contra hcon
  have : (3 : ℝ) ≤ M.card := by exact_mod_cast (show 3 ≤ M.card by omega)
  push_cast at h
  nlinarith

theorem capacity_seven (Q : UnitPolygon 7) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 3 / 4 < c)
    {M : Finset (Fin 7)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) : M.card ≤ 3 := by
  have h := Q.projection_bound he hM
  by_contra hcon
  have : (4 : ℝ) ≤ M.card := by exact_mod_cast (show 4 ≤ M.card by omega)
  push_cast at h
  nlinarith

theorem capacity_six (Q : UnitPolygon 6) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 19 / 20 ≤ c)
    {M : Finset (Fin 6)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) :
    M.card ≤ 2 := by
  by_contra hcon
  by_cases h3 : M.card = 3
  · exact Q.half_marked_false (by norm_num) he hc hM (by omega) (by omega)
  · have h := Q.projection_bound he hM
    have : (4 : ℝ) ≤ M.card := by exact_mod_cast (show 4 ≤ M.card by omega)
    push_cast at h
    nlinarith

theorem capacity_eight (Q : UnitPolygon 8) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 19 / 20 ≤ c)
    {M : Finset (Fin 8)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) :
    M.card ≤ 3 := by
  by_contra hcon
  by_cases h4 : M.card = 4
  · exact Q.half_marked_false (by norm_num) he hc hM (by omega) (by omega)
  · have h := Q.projection_bound he hM
    have : (5 : ℝ) ≤ M.card := by exact_mod_cast (show 5 ≤ M.card by omega)
    push_cast at h
    nlinarith

end UnitPolygon

namespace LocalCapacity

lemma inner_ge_of_close {u e : Plane} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) {δ : ℝ}
    (h : ‖u - e‖ ≤ δ) : 1 - δ ^ 2 / 2 ≤ inner ℝ u e := by
  have e1 := norm_sub_sq_real u e
  rw [hu, he] at e1
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

lemma inner_close {u e w : Plane} {δ : ℝ} (h : ‖u - e‖ ≤ δ) :
    |inner ℝ w u - inner ℝ w e| ≤ ‖w‖ * δ := by
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm w (u - e)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg w))

lemma inner_ge_of_sep {a u : Plane} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (h : 1 ≤ ‖a + u‖) :
    -1 / 2 ≤ inner ℝ a u := by
  have e1 := norm_add_sq_real a u
  rw [ha, hu] at e1
  have := pow_le_pow_left₀ zero_le_one h 2
  linarith

theorem return_chord_bound {j : ℕ} {P : ℕ → Plane} (hunit : ∀ i < j, ‖P (i + 1) - P i‖ = 1)
    {c : Plane} (hc : ‖c‖ = 1) (hchord : 1 ≤ inner ℝ (P j - P 0) c) {d : ℝ} {N : Finset ℕ}
    (hNj : N ⊆ Finset.range j) (hN : ∀ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ -d) :
    (1 : ℝ) ≤ j - N.card - d * N.card := by
  have htel : inner ℝ (P j - P 0) c = ∑ i ∈ Finset.range j, inner ℝ (P (i + 1) - P i) c := by
    rw [← sum_inner, Finset.sum_range_sub]
  rw [htel, ← Finset.sum_sdiff hNj] at hchord
  have h1 : ∑ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ N.card * (-d) := by
    have := Finset.sum_le_card_nsmul N _ (-d) hN
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ i ∈ Finset.range j \ N, inner ℝ (P (i + 1) - P i) c ≤ ((Finset.range j \ N).card : ℝ) := by
    have := Finset.sum_le_card_nsmul (Finset.range j \ N) (fun i => inner ℝ (P (i + 1) - P i) c) 1
      (fun i hi => by
        have hi' := Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1
        have := real_inner_le_norm (P (i + 1) - P i) c
        rw [hunit i hi', hc, one_mul] at this; exact this)
    rwa [nsmul_eq_mul, mul_one] at this
  have h3 : ((Finset.range j \ N).card : ℝ) = j - N.card := by
    rw [Finset.card_sdiff_of_subset hNj, Finset.card_range,
      Nat.cast_sub (by simpa using Finset.card_le_card hNj)]
  linarith

theorem return_capacity_le_two {j : ℕ} (hj : j ≤ 2) {P : ℕ → Plane}
    (hunit : ∀ i < j, ‖P (i + 1) - P i‖ = 1) {c : Plane} (hc : ‖c‖ = 1)
    (hchord : 1 ≤ inner ℝ (P j - P 0) c) {d : ℝ} (hd : 0 < d) {N : Finset ℕ}
    (hNj : N ⊆ Finset.range j) (hN : ∀ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ -d) : N = ∅ := by
  have h := return_chord_bound hunit hc hchord hNj hN
  rw [← Finset.card_eq_zero]
  by_contra hne
  have h1 : (1 : ℝ) ≤ N.card := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  have h2 : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  nlinarith

lemma pair_cancel {a b c : Plane} (ha : ‖a - c‖ ^ 2 ≤ 1 / 5) (hb : ‖b + c‖ ^ 2 ≤ 1 / 5) :
    ‖a + b‖ < 1 := by
  have t := norm_add_le (a - c) (b + c)
  rw [show a - c + (b + c) = a + b by abel] at t
  set x := ‖a - c‖
  set y := ‖b + c‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have h2 : (x + y) ^ 2 ≤ 4 / 5 := by nlinarith [sq_nonneg (x - y)]
  have h3 : x + y < 1 := by nlinarith
  linarith

theorem return_capacity_three {P : ℕ → Plane} (hunit : ∀ i < 3, ‖P (i + 1) - P i‖ = 1)
    (hsep : ∀ a b, a ≤ 3 → b ≤ 3 → a ≠ b → 1 ≤ ‖P a - P b‖) {c : Plane} (hc : ‖c‖ = 1)
    (hchord : 1 ≤ inner ℝ (P 3 - P 0) c) {d : ℝ} (hd : 9 / 10 ≤ d) {N : Finset ℕ}
    (hNj : N ⊆ Finset.range 3) (hN : ∀ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ -d) : N = ∅ := by
  have h := return_chord_bound hunit hc hchord hNj hN
  by_contra hne
  have hcard : N.card = 1 := by
    have h1 : 1 ≤ N.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    by_contra h2
    have : (2 : ℝ) ≤ N.card := by exact_mod_cast (show 2 ≤ N.card by omega)
    push_cast at h; nlinarith
  obtain ⟨m, rfl⟩ := Finset.card_eq_one.1 hcard
  have hm : m < 3 := Finset.mem_range.1 (hNj (Finset.mem_singleton_self m))
  have hneg := hN m (Finset.mem_singleton_self m)
  have hle1 : ∀ i < 3, inner ℝ (P (i + 1) - P i) c ≤ 1 := fun i hi => by
    have := real_inner_le_norm (P (i + 1) - P i) c; rw [hunit i hi, hc, one_mul] at this
    exact this
  have hsum : inner ℝ (P 3 - P 0) c = inner ℝ (P (0 + 1) - P 0) c +
      inner ℝ (P (1 + 1) - P 1) c + inner ℝ (P (2 + 1) - P 2) c := by
    rw [← inner_add_left, ← inner_add_left]; congr 1; simp only [Nat.reduceAdd, zero_add]; abel
  have h0 := hle1 0 (by norm_num)
  have h1 := hle1 1 (by norm_num)
  have h2 := hle1 2 (by norm_num)

  have hpos : ∀ i < 3, i ≠ m → d ≤ inner ℝ (P (i + 1) - P i) c := by
    intro i hi him
    interval_cases m <;> interval_cases i <;> first | exact absurd rfl him | linarith
  have close_pos : ∀ i < 3, d ≤ inner ℝ (P (i + 1) - P i) c →
      ‖(P (i + 1) - P i) - c‖ ^ 2 ≤ 1 / 5 := fun i hi h' => by
    rw [norm_sub_sq_real, hunit i hi, hc]; linarith
  have close_neg : ‖(P (m + 1) - P m) + c‖ ^ 2 ≤ 1 / 5 := by
    rw [norm_add_sq_real, hunit m hm, hc]; linarith
  have s02 : P 2 - P 0 = (P (0 + 1) - P 0) + (P (1 + 1) - P 1) := by
    simp only [Nat.reduceAdd, zero_add]; abel
  have s13 : P 3 - P 1 = (P (1 + 1) - P 1) + (P (2 + 1) - P 2) := by
    simp only [Nat.reduceAdd]; abel
  have hs02 := hsep 2 0 (by norm_num) (by norm_num) (by norm_num)
  have hs13 := hsep 3 1 (by norm_num) (by norm_num) (by norm_num)
  rw [s02] at hs02
  rw [s13] at hs13
  interval_cases m
  · rw [add_comm] at hs02
    exact absurd hs02 (not_le.2 (pair_cancel (close_pos 1 (by norm_num)
      (hpos 1 (by norm_num) (by norm_num))) close_neg))
  · exact absurd hs02 (not_le.2 (pair_cancel (close_pos 0 (by norm_num)
      (hpos 0 (by norm_num) (by norm_num))) close_neg))
  · exact absurd hs13 (not_le.2 (pair_cancel (close_pos 1 (by norm_num)
      (hpos 1 (by norm_num) (by norm_num))) close_neg))

theorem return_capacity {j : ℕ} (hj : 4 ≤ j) {P : ℕ → Plane}
    (hunit : ∀ i < j, ‖P (i + 1) - P i‖ = 1) {c : Plane} (hc : ‖c‖ = 1)
    (hchord : 1 ≤ inner ℝ (P j - P 0) c) {d : ℝ} (hd : 9 / 10 ≤ d) {N : Finset ℕ}
    (hNj : N ⊆ Finset.range j) (hN : ∀ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ -d) :
    (N.card : ℝ) ≤ 2 * (j - 2) / 3 := by
  have h := return_chord_bound hunit hc hchord hNj hN
  have hr : (N.card : ℝ) * (19 / 10) ≤ j - 1 := by
    have : (N.card : ℝ) * (19 / 10) ≤ N.card * (1 + d) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  rcases (show j = 4 ∨ j = 5 ∨ 6 ≤ j by omega) with rfl | rfl | h6
  · have : N.card ≤ 1 := by
      by_contra hc'
      have : (2 : ℝ) ≤ N.card := by exact_mod_cast (show 2 ≤ N.card by omega)
      push_cast at hr; linarith
    have : (N.card : ℝ) ≤ 1 := by exact_mod_cast this
    push_cast; linarith
  · have : N.card ≤ 2 := by
      by_contra hc'
      have : (3 : ℝ) ≤ N.card := by exact_mod_cast (show 3 ≤ N.card by omega)
      push_cast at hr; linarith
    have : (N.card : ℝ) ≤ 2 := by exact_mod_cast this
    push_cast; linarith
  · have : (6 : ℝ) ≤ j := by exact_mod_cast h6
    linarith

end LocalCapacity

end Erdos99
end

end LocalCapacity

section FinitePropagation

open scoped BigOperators Real
open Filter Topology EstablishedExternalResults

noncomputable section

open Classical

namespace Erdos99

open Propagation

def highExcess (X : Finset Plane) : ℕ := ∑ᶠ F ∈ exceptionalFaces X, (faceSize X F - 8)

def highIncidence (X : Finset Plane) : ℕ :=
  ∑ᶠ F ∈ {F ∈ contactFaces X | 7 ≤ faceSize X F}, faceSize X F

def stabilityDefect (X : Finset Plane) : ℝ :=
  (lockingDefect X : ℝ) + (returnExcess X : ℝ) / 3 + faceCount X 7 + faceCount X 8 +
    (highExcess X : ℝ) / 4

section Bookkeeping

variable {X : Finset Plane}

lemma contactFaces_finite (hX : IsSeparated X) : (contactFaces X).Finite :=
  (faces_finite (cUnitEdges_isPlaneGraph hX)).subset (fun _ hF => hF.1)

lemma exceptionalFaces_finite (hX : IsSeparated X) : (exceptionalFaces X).Finite :=
  (contactFaces_finite hX).subset (fun _ hF => hF.1)

lemma faceCount_eq_card_filter (hfin : (exceptionalFaces X).Finite) {k : ℕ} (hk : 5 ≤ k) :
    faceCount X k = (hfin.toFinset.filter (fun F => faceSize X F = k)).card := by
  unfold faceCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext F
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, exceptionalFaces]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hk⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩

lemma faceExcess_eq_sum (hfin : (exceptionalFaces X).Finite) :
    faceExcess X = ∑ F ∈ hfin.toFinset, (faceSize X F - 4) := by
  unfold faceExcess; exact finsum_mem_eq_finite_toFinset_sum _ hfin

lemma highExcess_eq_sum (hfin : (exceptionalFaces X).Finite) :
    highExcess X = ∑ F ∈ hfin.toFinset, (faceSize X F - 8) := by
  unfold highExcess; exact finsum_mem_eq_finite_toFinset_sum _ hfin

lemma highIncidence_eq_sum (hfin : (exceptionalFaces X).Finite) :
    highIncidence X = ∑ F ∈ hfin.toFinset.filter (fun F => 7 ≤ faceSize X F), faceSize X F := by
  have hfin' : {F ∈ contactFaces X | 7 ≤ faceSize X F}.Finite :=
    hfin.subset (fun F hF => ⟨hF.1, by have := hF.2; omega⟩)
  unfold highIncidence
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin']
  congr 1
  ext F
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, exceptionalFaces]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩

theorem sum_faceNetCap_eq (hfin : (exceptionalFaces X).Finite) :
    ∑ F ∈ hfin.toFinset, faceNetCap (faceSize X F) =
      (faceExcess X : ℝ) - faceCount X 7 - faceCount X 8 - (highExcess X : ℝ) / 4 := by
  rw [sum_faceNetCap hfin.toFinset (faceSize X)
    (fun F hF => ((Set.Finite.mem_toFinset hfin).1 hF).2), faceExcess_eq_sum hfin,
    highExcess_eq_sum hfin, faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 7),
    faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 8)]
  push_cast
  ring

theorem highIncidence_le (hX : IsSeparated X) :
    (highIncidence X : ℝ) ≤ 7 * faceCount X 7 + 8 * faceCount X 8 + 9 * highExcess X := by
  have hfin := exceptionalFaces_finite hX
  rw [highIncidence_eq_sum hfin, highExcess_eq_sum hfin,
    faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 7),
    faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 8)]
  push_cast
  exact sum_highIncidence_le hfin.toFinset (faceSize X)

theorem pentagons_add_heptagons_le_faceExcess (hX : IsSeparated X) :
    numPentagons X + faceCount X 7 ≤ faceExcess X := by
  have hfin := exceptionalFaces_finite hX
  unfold numPentagons
  rw [faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 5),
    faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 7), faceExcess_eq_sum hfin,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 (fun F _ h5 h7 => by omega))]
  calc (Finset.filter (fun F => faceSize X F = 5) hfin.toFinset ∪
        Finset.filter (fun F => faceSize X F = 7) hfin.toFinset).card
      ≤ hfin.toFinset.card := Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    _ = ∑ F ∈ hfin.toFinset, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun F hF => by
        have := ((Set.Finite.mem_toFinset hfin).1 hF).2; omega)

lemma numUnitHullSides_le (X : Finset Plane) :
    numUnitHullSides X ≤ (hullVertices X).card :=
  (Finset.card_filter_le _ _).trans (card_ccwHullSides_le X)

theorem pentagons_add_heptagons_le_pi_mul_diam (hX : IsSeparated X) (h2 : 2 ≤ X.card)
    (hΔ : 0 ≤ lockingDefect X) :
    ((numPentagons X + faceCount X 7 : ℕ) : ℝ) ≤ π * diam X := by
  have h1 := pentagons_add_heptagons_le_faceExcess hX
  have h3 := numUnitHullSides_le X
  have h4 := hullVertices_card_le_pi_mul_diam hX h2
  unfold lockingDefect at hΔ
  have : (faceExcess X : ℤ) ≤ numUnitHullSides X := by
    have : (0 : ℤ) ≤ returnExcess X := by positivity
    linarith
  have h5 : faceExcess X ≤ (hullVertices X).card := by omega
  calc ((numPentagons X + faceCount X 7 : ℕ) : ℝ) ≤ (hullVertices X).card := by
        exact_mod_cast h1.trans h5
    _ ≤ _ := h4

end Bookkeeping

theorem UnitPolygon.marked_card_le_markedCap {k : ℕ} [NeZero k] (Q : UnitPolygon k) (hk : 5 ≤ k)
    {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 19 / 20 ≤ c) {M : Finset (Fin k)}
    (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) : (M.card : ℝ) ≤ markedCap k := by
  unfold markedCap
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ 9 ≤ k by omega) with rfl | rfl | rfl | rfl | h9
  · have := Q.capacity_five he (by linarith) hM
    norm_num; exact_mod_cast this
  · have := Q.capacity_six he hc hM
    norm_num; exact_mod_cast this
  · have := Q.capacity_seven he (by linarith) hM
    norm_num; exact_mod_cast this
  · have := Q.capacity_eight he hc hM
    norm_num; exact_mod_cast this
  · rw [if_neg (by omega), if_neg (by omega)]
    exact Q.capacity_ge_nine h9 he (by linarith) hM

structure TokenLedger (X : Finset Plane) (K : ℕ) (B : ℝ) where

  fin : (exceptionalFaces X).Finite

  arr : ℕ → Set ℂ → ℕ
  arr_zero : ∀ F, arr 0 F = 0
  arr_mono : ∀ j F, arr j F ≤ arr (j + 1) F
  arr_cap : ∀ F ∈ exceptionalFaces X, (arr K F : ℝ) ≤ markedCap (faceSize X F)

  capAbs : ℕ → ℝ
  cap_le : ∀ j ≤ K, capAbs j ≤ 2 * (returnExcess X : ℝ) / 3 + B

  lost : ℕ → ℝ
  lost_le : ∀ j ≤ K, lost j ≤ B
  conservation : ∀ j ∈ Finset.Icc 1 K,
    (numUnitHullSides X : ℝ) - B ≤
      (∑ F ∈ fin.toFinset, netAbsorbed (faceSize X F) (arr j F)) + capAbs j + lost j +
        ∑ F ∈ fin.toFinset,
          ((emitted (faceSize X F) (arr j F) : ℝ) - emitted (faceSize X F) (arr (j - 1) F))

namespace TokenLedger

variable {X : Finset Plane} {K : ℕ} {B : ℝ} (T : TokenLedger X K B)

lemma arr_mono' {i j : ℕ} (h : i ≤ j) (F : Set ℂ) : T.arr i F ≤ T.arr j F := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (T.arr_mono _ F)

lemma emitted_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : emitted k a ≤ emitted k b := by
  unfold emitted; split_ifs <;> omega

def frontier (j : ℕ) : ℝ :=
  ∑ F ∈ T.fin.toFinset,
    ((emitted (faceSize X F) (T.arr j F) : ℝ) - emitted (faceSize X F) (T.arr (j - 1) F))

lemma faceAbs_le {j : ℕ} (hj : j ≤ K) :
    ∑ F ∈ T.fin.toFinset, netAbsorbed (faceSize X F) (T.arr j F) ≤
      (faceExcess X : ℝ) - faceCount X 7 - faceCount X 8 - (highExcess X : ℝ) / 4 := by
  rw [← sum_faceNetCap_eq T.fin]
  refine Finset.sum_le_sum (fun F hF => ?_)
  have hF' := (Set.Finite.mem_toFinset T.fin).1 hF
  refine netAbsorbed_le_faceNetCap hF'.2 ?_
  exact le_trans (by exact_mod_cast T.arr_mono' hj F) (T.arr_cap F hF')

lemma sum_Icc_sub_pred (g : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, (g j - g (j - 1)) = g K - g 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [add_tsub_cancel_right]; ring

lemma emitted_le_indicator (k a : ℕ) :
    (emitted k a : ℝ) ≤ (if k = 5 then 1 else 0) + (if k = 7 then 1 else 0) := by
  unfold emitted
  split_ifs <;> first | omega | norm_num

lemma sum_frontier_le :
    ∑ j ∈ Finset.Icc 1 K, T.frontier j ≤ ((numPentagons X + faceCount X 7 : ℕ) : ℝ) := by
  unfold frontier
  rw [Finset.sum_comm]
  simp_rw [sum_Icc_sub_pred (fun j => (emitted (faceSize X _) (T.arr j _) : ℝ)), T.arr_zero]
  have h0 : ∀ k, emitted k 0 = 0 := fun k => by unfold emitted; split_ifs <;> omega
  simp only [h0, Nat.cast_zero, sub_zero]
  unfold numPentagons
  rw [faceCount_eq_card_filter T.fin (by norm_num : 5 ≤ 5),
    faceCount_eq_card_filter T.fin (by norm_num : 5 ≤ 7), Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun F _ => emitted_le_indicator _ _)

include T in

theorem S1 : (K : ℝ) * stabilityDefect X ≤ ((numPentagons X + faceCount X 7 : ℕ) : ℝ) + K * (3 * B) := by
  refine conservation_S1 K T.frontier (fun j hj => ?_) T.sum_frontier_le
  have hjK : j ≤ K := (Finset.mem_Icc.1 hj).2
  have h := frontier_ge_of_ledger (u := numUnitHullSides X) (σ := faceExcess X)
    (ρ := returnExcess X) (Δ := lockingDefect X) (f₇ := faceCount X 7) (f₈ := faceCount X 8)
    (Q₉ := highExcess X) (Bsrc := B) (B₁ := 0) (B₂ := B) (B₃ := B)
    (by unfold lockingDefect; push_cast; ring) (T.conservation j hj)
    (by linarith [T.faceAbs_le hjK]) (T.cap_le j hjK) (T.lost_le j hjK)
  unfold stabilityDefect frontier
  linarith

end TokenLedger

end Erdos99

end

end FinitePropagation

section TokenProcess

open scoped BigOperators Real
open Filter Topology

noncomputable section

open Classical

namespace Erdos99

open Propagation

inductive TokenDest
  | face (F : Set ℂ)
  | cap
  | lost

structure TokenProcess (X : Finset Plane) where

  fin : (exceptionalFaces X).Finite

  start : Plane × Plane → TokenDest

  out : Set ℂ → TokenDest

namespace TokenProcess

variable {X : Finset Plane} (P : TokenProcess X)

def toFace (d : TokenDest) (F : Set ℂ) : ℕ := if d = .face F then 1 else 0

def toCap (d : TokenDest) : ℕ := if d = .cap then 1 else 0

def toLost (S : Finset (Set ℂ)) : TokenDest → ℕ
  | .face F => if F ∈ S then 0 else 1
  | .cap => 0
  | .lost => 1

lemma toFace_sum_add (S : Finset (Set ℂ)) (d : TokenDest) :
    ∑ F ∈ S, toFace d F + toCap d + toLost S d = 1 := by
  cases d with
  | face G =>
    by_cases hG : G ∈ S
    · rw [Finset.sum_eq_single_of_mem G hG (fun F _ hF => by
        simp [toFace, Ne.symm hF])]
      simp [toFace, toCap, toLost, hG]
    · rw [Finset.sum_eq_zero (fun F hF => by
        have : G ≠ F := fun h => hG (h ▸ hF)
        simp [toFace, this])]
      simp [toCap, toLost, hG]
  | cap => simp [toFace, toCap, toLost]
  | lost => simp [toFace, toCap, toLost]

def faceArr : ℕ → Set ℂ → ℕ
  | 0, _ => 0
  | j + 1, F => ∑ p ∈ unitHullSides X, toFace (P.start p) F +
      ∑ G ∈ P.fin.toFinset, toFace (P.out G) F * emitted (faceSize X G) (faceArr j G)

def capArr : ℕ → ℕ
  | 0 => 0
  | j + 1 => ∑ p ∈ unitHullSides X, toCap (P.start p) +
      ∑ G ∈ P.fin.toFinset, toCap (P.out G) * emitted (faceSize X G) (P.faceArr j G)

def lostArr : ℕ → ℕ
  | 0 => 0
  | j + 1 => ∑ p ∈ unitHullSides X, toLost P.fin.toFinset (P.start p) +
      ∑ G ∈ P.fin.toFinset, toLost P.fin.toFinset (P.out G) * emitted (faceSize X G) (P.faceArr j G)

lemma faceArr_zero (F : Set ℂ) : P.faceArr 0 F = 0 := rfl

lemma faceArr_mono (j : ℕ) (F : Set ℂ) : P.faceArr j F ≤ P.faceArr (j + 1) F := by
  induction j generalizing F with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    show _ + _ ≤ _ + _
    gcongr with G
    exact TokenLedger.emitted_mono _ (ih G)

lemma faceArr_mono' {i j : ℕ} (h : i ≤ j) (F : Set ℂ) : P.faceArr i F ≤ P.faceArr j F := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (P.faceArr_mono _ F)

lemma capArr_mono (j : ℕ) : P.capArr j ≤ P.capArr (j + 1) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    show _ + _ ≤ _ + _
    gcongr with G
    exact TokenLedger.emitted_mono _ (P.faceArr_mono j G)

lemma lostArr_mono (j : ℕ) : P.lostArr j ≤ P.lostArr (j + 1) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    show _ + _ ≤ _ + _
    gcongr with G
    exact TokenLedger.emitted_mono _ (P.faceArr_mono j G)

lemma capArr_mono' {i j : ℕ} (h : i ≤ j) : P.capArr i ≤ P.capArr j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (P.capArr_mono _)

lemma lostArr_mono' {i j : ℕ} (h : i ≤ j) : P.lostArr i ≤ P.lostArr j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (P.lostArr_mono _)

lemma total_arrivals (j : ℕ) :
    ∑ F ∈ P.fin.toFinset, P.faceArr (j + 1) F + P.capArr (j + 1) + P.lostArr (j + 1) =
      numUnitHullSides X + ∑ G ∈ P.fin.toFinset, emitted (faceSize X G) (P.faceArr j G) := by
  set S := P.fin.toFinset
  have hsrc : ∑ F ∈ S, ∑ p ∈ unitHullSides X, toFace (P.start p) F +
      ∑ p ∈ unitHullSides X, toCap (P.start p) + ∑ p ∈ unitHullSides X, toLost S (P.start p) =
        numUnitHullSides X := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [toFace_sum_add, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  have hem : ∑ F ∈ S, ∑ G ∈ S, toFace (P.out G) F * emitted (faceSize X G) (P.faceArr j G) +
      ∑ G ∈ S, toCap (P.out G) * emitted (faceSize X G) (P.faceArr j G) +
      ∑ G ∈ S, toLost S (P.out G) * emitted (faceSize X G) (P.faceArr j G) =
        ∑ G ∈ S, emitted (faceSize X G) (P.faceArr j G) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    rw [← Finset.sum_mul, ← add_mul, ← add_mul, toFace_sum_add, one_mul]
  simp only [faceArr, capArr, lostArr, Finset.sum_add_distrib]
  rw [← hsrc, ← hem]
  ring

theorem conservation (j : ℕ) :
    (∑ F ∈ P.fin.toFinset, netAbsorbed (faceSize X F) (P.faceArr (j + 1) F)) +
        (P.capArr (j + 1) : ℝ) + P.lostArr (j + 1) +
        ∑ F ∈ P.fin.toFinset, ((emitted (faceSize X F) (P.faceArr (j + 1) F) : ℝ) -
          emitted (faceSize X F) (P.faceArr j F)) = numUnitHullSides X := by
  have h := P.total_arrivals j
  have hn : ∀ F, netAbsorbed (faceSize X F) (P.faceArr (j + 1) F) =
      (P.faceArr (j + 1) F : ℝ) - emitted (faceSize X F) (P.faceArr (j + 1) F) := fun F => by
    rw [← netAbsorbed_add_emitted (faceSize X F) (P.faceArr (j + 1) F)]; ring
  simp only [hn, Finset.sum_sub_distrib]
  have h' : (∑ F ∈ P.fin.toFinset, (P.faceArr (j + 1) F : ℝ)) + P.capArr (j + 1) +
      P.lostArr (j + 1) = numUnitHullSides X +
        ∑ G ∈ P.fin.toFinset, (emitted (faceSize X G) (P.faceArr j G) : ℝ) := by
    exact_mod_cast h
  linarith

def toLedger (K : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hface : ∀ F ∈ exceptionalFaces X, (P.faceArr K F : ℝ) ≤ markedCap (faceSize X F))
    (hcap : (P.capArr K : ℝ) ≤ 2 * (returnExcess X : ℝ) / 3 + B)
    (hlost : (P.lostArr K : ℝ) ≤ B) : TokenLedger X K B where
  fin := P.fin
  arr := P.faceArr
  arr_zero := P.faceArr_zero
  arr_mono := P.faceArr_mono
  arr_cap := hface
  capAbs j := P.capArr j
  cap_le j hj := le_trans (by exact_mod_cast P.capArr_mono' hj) hcap
  lost j := P.lostArr j
  lost_le j hj := le_trans (by exact_mod_cast P.lostArr_mono' hj) hlost
  conservation j hj := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
    have := P.conservation i
    simp only [add_tsub_cancel_right]
    linarith

end TokenProcess

lemma markedCap_nonneg (k : ℕ) : 0 ≤ markedCap k := by
  unfold markedCap
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have : (9 : ℝ) ≤ k := by exact_mod_cast (show 9 ≤ k by omega)
    linarith

theorem exists_littleO_of_forall_eventually {α : Type*} (P : ℕ → α → Prop) (d : ℕ → ℝ)
    (Q : α → ℝ → Prop)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, P n x → Q x (η * d n)) :
    ∃ B : ℝ → ℝ, Tendsto (fun D => B D / D) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x, P n x → Q x (B (d n)) := by
  have h' : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ x, P n x → Q x (1 / ((m : ℝ) + 1) * d n) :=
    fun m => eventually_atTop.1 (h _ (by positivity))
  choose N hN using h'
  set good : ℝ → ℕ → Prop := fun D m => ∀ n < N m, d n < D
  set M : ℝ → ℕ := fun D => Nat.findGreatest (good D) ⌊D⌋₊
  refine ⟨fun D => 1 / ((M D : ℝ) + 1) * D, ?_, ?_⟩
  ·
    have hM : Tendsto M atTop atTop := by
      refine tendsto_atTop.2 (fun m => ?_)
      set C := ∑ n ∈ Finset.range (N m), |d n|
      filter_upwards [eventually_gt_atTop C, eventually_ge_atTop (m : ℝ)] with D hC hm
      refine Nat.le_findGreatest (Nat.le_floor hm) (fun n hn => ?_)
      have : |d n| ≤ C := Finset.single_le_sum (f := fun n => |d n|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hn)
      exact lt_of_le_of_lt ((le_abs_self _).trans this) hC
    have h1 : Tendsto (fun D => 1 / ((M D : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hM
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    field_simp
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn x hx
    by_cases h0 : M (d n) = 0
    · have := hN 0 n hn x hx
      simp only [h0]; simpa using this
    · have hg : good (d n) (M (d n)) := Nat.findGreatest_of_ne_zero rfl h0
      have hnN : N (M (d n)) ≤ n := by
        by_contra hlt
        exact lt_irrefl _ (hg n (by omega))
      exact hN _ n hnN x hx

end Erdos99

end

end TokenProcess

section FaceConvexity

open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology

noncomputable section

open Classical

namespace Erdos99

def FanCondition (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Prop :=
  ∀ y ∈ V, y ∉ extremePoints ℝ (convexHull ℝ (V : Set ℂ)) → ∀ ν : ℂ, ν ≠ 0 →
    ∃ y', s(y, y') ∈ E ∧ 0 < ((y' - y) / ν).im

lemma wc_affine (z w y p : ℂ) (l : ℝ) :
    wc z w (y + (l : ℂ) * (p - y)) = wc z w y + (l : ℂ) * (wc z w p - wc z w y) := by
  simp only [wc]; ring

lemma continuousAt_wc {z w : ℂ} (hzw : z ≠ w) (x : ℂ) :
    ContinuousAt (fun w' => wc z w' x) w := by
  unfold wc
  exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hzw.symm)

lemma mem_segment_of_wc {z w c : ℂ} (hzw : z ≠ w) (him : (wc z w c).im = 0)
    (h0 : 0 ≤ (wc z w c).re) (h1 : (wc z w c).re ≤ 1) : c ∈ segment ℝ z w := by
  rw [segment_eq_image']
  refine ⟨(wc z w c).re, ⟨h0, h1⟩, ?_⟩
  have e := eq_param hzw c
  have hr : wc z w c = ((wc z w c).re : ℂ) := Complex.ext (by simp) (by simp [him])
  show z + (wc z w c).re • (w - z) = c
  rw [Complex.real_smul]
  conv_rhs => rw [e, hr]
  ring

lemma cross_stable {z w y a b : ℂ} (hzw : z ≠ w) (hy : y ∈ openSegment ℝ z w)
    (ha : 0 < (wc z w a).im) (hb : (wc z w b).im < 0) :
    ∀ᶠ w' in 𝓝 w, (segment ℝ z w' ∩ (segment ℝ y a ∪ segment ℝ y b)).Nonempty := by

  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hy
  have hyw : wc z w (s • z + r • w) = (r : ℂ) := by
    have : s • z + r • w = z + (w - z) * (r : ℂ) := by
      rw [Complex.real_smul, Complex.real_smul, show (s : ℂ) = 1 - r by
        rw [← ofReal_one, ← hsr]; push_cast; ring]
      ring
    rw [this, wc_param hzw]
  set y := s • z + r • w with hydef
  set G : ℂ → ℂ → ℂ := fun w' x => wc z w' x
  have hG : ∀ x, ContinuousAt (fun w' => G w' x) w := fun x => continuousAt_wc hzw x

  set l1 : ℂ → ℝ := fun w' => (G w' y).im / ((G w' y).im - (G w' b).im)
  set l2 : ℂ → ℝ := fun w' => (G w' y).im / ((G w' y).im - (G w' a).im)
  set c1 : ℂ → ℂ := fun w' => y + (l1 w' : ℂ) * (b - y)
  set c2 : ℂ → ℂ := fun w' => y + (l2 w' : ℂ) * (a - y)
  have hGy : (G w y).im = 0 := by simp [G, hyw]
  have hGyre : (G w y).re = r := by simp [G, hyw]
  have hd1 : (G w y).im - (G w b).im ≠ 0 := by rw [hGy]; simp only [G]; linarith
  have hd2 : (G w y).im - (G w a).im ≠ 0 := by rw [hGy]; simp only [G]; linarith
  have hcl1 : ContinuousAt l1 w :=
    (continuous_im.continuousAt.comp (hG y)).div
      ((continuous_im.continuousAt.comp (hG y)).sub (continuous_im.continuousAt.comp (hG b))) hd1
  have hcl2 : ContinuousAt l2 w :=
    (continuous_im.continuousAt.comp (hG y)).div
      ((continuous_im.continuousAt.comp (hG y)).sub (continuous_im.continuousAt.comp (hG a))) hd2
  have hl1w : l1 w = 0 := by simp only [l1]; rw [hGy, zero_div]
  have hl2w : l2 w = 0 := by simp only [l2]; rw [hGy, zero_div]

  set m1 : ℂ → ℝ := fun w' => ((G w' y) + (l1 w' : ℂ) * (G w' b - G w' y)).re
  set m2 : ℂ → ℝ := fun w' => ((G w' y) + (l2 w' : ℂ) * (G w' a - G w' y)).re
  have hcm1 : ContinuousAt m1 w := by
    refine continuous_re.continuousAt.comp ?_
    exact (hG y).add ((continuous_ofReal.continuousAt.comp hcl1).mul ((hG b).sub (hG y)))
  have hcm2 : ContinuousAt m2 w := by
    refine continuous_re.continuousAt.comp ?_
    exact (hG y).add ((continuous_ofReal.continuousAt.comp hcl2).mul ((hG a).sub (hG y)))
  have hm1w : m1 w = r := by simp only [m1]; rw [hl1w]; simp [hGyre]
  have hm2w : m2 w = r := by simp only [m2]; rw [hl2w]; simp [hGyre]
  have hr1 : r < 1 := by linarith
  have e1 : ∀ᶠ w' in 𝓝 w, 0 < (G w' a).im :=
    (continuous_im.continuousAt.comp (hG a)).eventually (lt_mem_nhds ha)
  have e2 : ∀ᶠ w' in 𝓝 w, (G w' b).im < 0 :=
    (continuous_im.continuousAt.comp (hG b)).eventually (gt_mem_nhds hb)
  have e3 : ∀ᶠ w' in 𝓝 w, 0 < m1 w' ∧ m1 w' < 1 := by
    have := hcm1.eventually (Ioo_mem_nhds (show 0 < m1 w by rw [hm1w]; exact hr)
      (show m1 w < 1 by rw [hm1w]; exact hr1))
    exact this.mono fun _ h => h
  have e4 : ∀ᶠ w' in 𝓝 w, 0 < m2 w' ∧ m2 w' < 1 := by
    have := hcm2.eventually (Ioo_mem_nhds (show 0 < m2 w by rw [hm2w]; exact hr)
      (show m2 w < 1 by rw [hm2w]; exact hr1))
    exact this.mono fun _ h => h
  have e5 : ∀ᶠ w' in 𝓝 w, w' ≠ z := (continuousAt_id.eventually_ne hzw.symm)
  filter_upwards [e1, e2, e3, e4, e5] with w' h1 h2 h3 h4 h5
  have hzw' : z ≠ w' := h5.symm
  rcases le_or_gt 0 (G w' y).im with hN | hN
  ·
    refine ⟨c1 w', ?_, Or.inr ?_⟩
    · have hwc : wc z w' (c1 w') = G w' y + (l1 w' : ℂ) * (G w' b - G w' y) := wc_affine _ _ _ _ _
      have hden : 0 < (G w' y).im - (G w' b).im := by linarith
      refine mem_segment_of_wc hzw' ?_ ?_ ?_
      · rw [hwc]
        simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im, l1]
        have := hden.ne'
        field_simp
        ring
      · rw [hwc]; exact h3.1.le
      · rw [hwc]; exact h3.2.le
    · have hden : 0 < (G w' y).im - (G w' b).im := by linarith
      have hl0 : 0 ≤ l1 w' := div_nonneg hN hden.le
      have hl1 : l1 w' ≤ 1 := by
        rw [div_le_one hden]; linarith
      rw [segment_eq_image']
      exact ⟨l1 w', ⟨hl0, hl1⟩, by simp only [c1, Complex.real_smul]⟩
  ·
    refine ⟨c2 w', ?_, Or.inl ?_⟩
    · have hwc : wc z w' (c2 w') = G w' y + (l2 w' : ℂ) * (G w' a - G w' y) := wc_affine _ _ _ _ _
      have hden : (G w' y).im - (G w' a).im < 0 := by linarith
      refine mem_segment_of_wc hzw' ?_ ?_ ?_
      · rw [hwc]
        simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im, l2]
        have := hden.ne
        field_simp
        ring
      · rw [hwc]; exact h4.1.le
      · rw [hwc]; exact h4.2.le
    · have hden : (G w' y).im - (G w' a).im < 0 := by linarith
      have hl0 : 0 ≤ l2 w' := div_nonneg_of_nonpos hN.le hden.le
      have hl1 : l2 w' ≤ 1 := by
        rw [div_le_one_of_neg hden]; linarith
      rw [segment_eq_image']
      exact ⟨l2 w', ⟨hl0, hl1⟩, by simp only [c2, Complex.real_smul]⟩

lemma clm_C (f : ℂ →L[ℝ] ℝ) (z : ℂ) : f z = z.re * f 1 + z.im * f I := by
  have e : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

section Vis

variable {V : Finset ℂ} {E : Finset (Sym2 ℂ)}

lemma drawing_subset_hull (hP : IsPlaneGraph V E) :
    drawing V E ⊆ convexHull ℝ (V : Set ℂ) := by
  rintro z (hz | hz)
  · exact subset_convexHull ℝ _ hz
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    induction e using Sym2.ind with
    | _ p q =>
    rw [edgeSeg_mk] at hze
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (hP.mem_V _ he p (Sym2.mem_mk_left _ _)))
      (subset_convexHull ℝ _ (hP.mem_V _ he q (Sym2.mem_mk_right _ _))) hze

lemma face_eq_component {F : Set ℂ} (hF : F ∈ faces V E) {z : ℂ} (hz : z ∈ F) :
    F = connectedComponentIn (drawing V E)ᶜ z := by
  obtain ⟨x, -, rfl⟩ := mem_faces_iff.1 hF
  exact (connectedComponentIn_eq hz)

lemma face_subset_compl {F : Set ℂ} (hF : F ∈ faces V E) : F ⊆ (drawing V E)ᶜ := by
  obtain ⟨x, -, rfl⟩ := mem_faces_iff.1 hF
  exact connectedComponentIn_subset _ _

lemma subset_face {F : Set ℂ} (hF : F ∈ faces V E) {S : Set ℂ} (hS : IsPreconnected S)
    (hSD : S ⊆ (drawing V E)ᶜ) {z : ℂ} (hzS : z ∈ S) (hzF : z ∈ F) : S ⊆ F := by
  rw [face_eq_component hF hzF]
  exact hS.subset_connectedComponentIn hzS hSD

lemma closure_face_diff {F : Set ℂ} (hF : F ∈ faces V E) {z : ℂ} (hz : z ∈ closure F)
    (hzF : z ∉ F) : z ∈ drawing V E := by
  by_contra hD
  obtain ⟨x, -, rfl⟩ := mem_faces_iff.1 hF
  exact hzF (mem_face_of_mem_closure (isClosed_drawing V E).isOpen_compl hz hD)

lemma boundedFace_subset_hull (hP : IsPlaneGraph V E) {F : Set ℂ} (hF : F ∈ faces V E)
    (hb : Bornology.IsBounded F) : F ⊆ convexHull ℝ (V : Set ℂ) := by
  intro z hzF
  by_contra hzK
  obtain ⟨f, u, hfz, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (V.finite_toSet.isClosed_convexHull ℝ) hzK
  set d : ℂ := -((f 1 : ℂ) + (f I : ℂ) * I)
  have hfd : f d = -((f 1) ^ 2 + (f I) ^ 2) := by
    rw [clm_C f d]; simp [d]; ring

  have hray : ∀ t : ℝ, 0 ≤ t → z + t • d ∉ convexHull ℝ (V : Set ℂ) := by
    intro t ht hK
    have h1 := hfK _ hK
    rw [map_add, map_smul, hfd, smul_eq_mul] at h1
    nlinarith [sq_nonneg (f 1), sq_nonneg (f I)]
  have hS : IsPreconnected ((fun t : ℝ => z + t • d) '' Set.Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hsub := subset_face hF hS (by
      rintro _ ⟨t, ht, rfl⟩ hD
      exact hray t ht (drawing_subset_hull hP hD)) ⟨0, Set.self_mem_Ici, by simp⟩ hzF

  have hd : d ≠ 0 := by
    intro h0
    have : f d = 0 := by rw [h0, map_zero]
    rw [hfd] at this
    have h1 : f 1 = 0 := by nlinarith [sq_nonneg (f 1), sq_nonneg (f I)]
    have h2 : f I = 0 := by nlinarith [sq_nonneg (f 1), sq_nonneg (f I)]
    have hf0 : ∀ x, f x = 0 := fun x => by rw [clm_C f x, h1, h2]; ring
    rcases (convexHull ℝ (V : Set ℂ)).eq_empty_or_nonempty with hne | ⟨v, hv⟩
    · have hDe : drawing V E = ∅ := Set.subset_eq_empty (drawing_subset_hull hP) hne
      have hFu : F = Set.univ := by
        rw [face_eq_component hF hzF, hDe, Set.compl_empty, connectedComponentIn_univ,
          PreconnectedSpace.connectedComponent_eq_univ]
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      have := hR (hFu ▸ Set.mem_univ ((|R| + 1 : ℝ) : ℂ))
      rw [Metric.mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)] at this
      linarith [le_abs_self R]
    · have := hfK v hv
      rw [hf0 v] at this
      rw [hf0 z] at hfz
      linarith
  obtain ⟨R, hR⟩ := hb.subset_closedBall z
  have hmem := hsub ⟨(|R| + 1) / ‖d‖, Set.mem_Ici.2 (by positivity), rfl⟩
  have := hR hmem
  rw [Metric.mem_closedBall, dist_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hd)] at this
  linarith [le_abs_self R]

end Vis

section Vis2

variable {V : Finset ℂ} {E : Finset (Sym2 ℂ)}

lemma mem_openSegment_of_ne' {a b z : ℂ} (hz : z ∈ segment ℝ a b) (ha : z ≠ a) (hb : z ≠ b) :
    z ∈ openSegment ℝ a b := by
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with h1 | h1 | h1
  · exact absurd h1 ha
  · exact absurd h1 hb
  · exact h1

lemma mem_segment_line (z d : ℂ) {a b t : ℝ} (ht : t ∈ Set.uIcc a b) :
    z + t • d ∈ segment ℝ (z + a • d) (z + b • d) := by
  have h := image_segment ℝ (AffineMap.lineMap z (z + d) : ℝ →ᵃ[ℝ] ℂ) a b
  have e : ∀ τ : ℝ, (AffineMap.lineMap z (z + d) : ℝ →ᵃ[ℝ] ℂ) τ = z + τ • d := by
    intro τ; rw [AffineMap.lineMap_apply]; simp [vsub_eq_sub, vadd_eq_add]; ring
  rw [e, e] at h
  rw [← h, segment_eq_uIcc]
  exact ⟨t, ht, e t⟩

lemma im_wc_of_real {z w y a : ℂ} (hy : (wc z w y).im = 0) :
    (wc z w a).im = ((a - y) / (w - z)).im := by
  have := wc_sub (a := z) (b := w) a y
  rw [← this, sub_im, hy, sub_zero]

lemma isOpen_vis (z : ℂ) : IsOpen {w' : ℂ | Disjoint (segment ℝ z w') (drawing V E)} := by
  rw [isOpen_iff_eventually]
  intro w hw
  have hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ p : ℂ × ℝ in 𝓝 (w, t),
      (fun (w' : ℂ) (s : ℝ) => z + s • (w' - z) ∉ drawing V E) p.1 p.2 := by
    intro t ht
    have hc : Continuous fun p : ℂ × ℝ => z + p.2 • (p.1 - z) := by fun_prop
    have hmem : z + t • (w - z) ∈ (drawing V E)ᶜ := by
      intro hD
      refine Set.disjoint_left.1 hw ?_ hD
      rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    exact hc.continuousAt.eventually ((isClosed_drawing V E).isOpen_compl.mem_nhds hmem)
  filter_upwards [(isCompact_Icc (a := (0:ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun (w' : ℂ) (s : ℝ) => z + s • (w' - z) ∉ drawing V E) hP] with w' hw'
  rw [Set.disjoint_left]
  intro p hp hpD
  rw [segment_eq_image'] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  exact hw' t ht hpD

lemma vis_closed (hP : IsPlaneGraph V E) (hfan : FanCondition V E) {z w : ℂ}
    (hz : z ∉ drawing V E) (hw : w ∉ drawing V E) (hzK : z ∈ convexHull ℝ (V : Set ℂ))
    (hwK : w ∈ convexHull ℝ (V : Set ℂ))
    (hcl : w ∈ closure {w' : ℂ | Disjoint (segment ℝ z w') (drawing V E)}) :
    Disjoint (segment ℝ z w) (drawing V E) := by
  by_contra hmeet
  have hzw : z ≠ w := by
    rintro rfl; apply hmeet; rw [segment_same, Set.disjoint_singleton_left]; exact hz
  set D := drawing V E with hDdef
  set T := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ z + t • (w - z) ∈ D}
  have hTne : T.Nonempty := by
    rw [Set.not_disjoint_iff] at hmeet
    obtain ⟨p, hp, hpD⟩ := hmeet
    rw [segment_eq_image'] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨t, ht, hpD⟩
  have hTc : IsClosed T :=
    isClosed_Icc.inter ((isClosed_drawing V E).preimage (by fun_prop))
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set t0 := sInf T
  have ht0 : t0 ∈ T := hTc.csInf_mem hTne hTb
  have hmin : ∀ t : ℝ, 0 ≤ t → t < t0 → z + t • (w - z) ∉ D := fun t h0 hlt hD =>
    (not_le.2 hlt) (csInf_le hTb ⟨⟨h0, by linarith [ht0.1.2]⟩, hD⟩)
  set y := z + t0 • (w - z) with hydef
  have hyD : y ∈ D := ht0.2
  have ht00 : t0 ≠ 0 := by
    intro h; apply hz; have := hyD; rw [hydef, h, zero_smul, add_zero] at this; exact this
  have ht01 : t0 ≠ 1 := by
    intro h; apply hw; have := hyD; rw [hydef, h, one_smul, add_sub_cancel] at this; exact this
  have hy : y ∈ openSegment ℝ z w := by
    rw [openSegment_eq_image']
    exact ⟨t0, ⟨lt_of_le_of_ne ht0.1.1 (Ne.symm ht00), lt_of_le_of_ne ht0.1.2 ht01⟩, rfl⟩
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
  have hwcy : wc z w y = t0 := by
    rw [hydef, wc, Complex.real_smul, add_sub_cancel_left, mul_div_assoc, div_self hwz, mul_one]
  have hwcy0 : (wc z w y).im = 0 := by rw [hwcy]; simp
  have hseg : ∀ e ∈ E, edgeSeg e ⊆ D := fun e he x hx => Or.inr (Set.mem_iUnion₂.2 ⟨e, he, hx⟩)

  have key : ∃ a b : ℂ, 0 < (wc z w a).im ∧ (wc z w b).im < 0 ∧ segment ℝ y a ⊆ D ∧
      segment ℝ y b ⊆ D := by
    by_cases hyV : y ∈ V
    · by_cases hext : y ∈ extremePoints ℝ (convexHull ℝ (V : Set ℂ))
      · exfalso
        have := ((mem_extremePoints.1 hext).2 z hzK w hwK hy).1
        exact hz (this ▸ hyD)
      · obtain ⟨y1, he1, h1⟩ := hfan y hyV hext (w - z) hwz
        obtain ⟨y2, he2, h2⟩ := hfan y hyV hext (-(w - z)) (neg_ne_zero.2 hwz)
        refine ⟨y1, y2, ?_, ?_, hseg _ he1, hseg _ he2⟩
        · rw [im_wc_of_real hwcy0]; exact h1
        · rw [im_wc_of_real hwcy0]
          rw [div_neg, neg_im] at h2
          linarith
    · have hyE : y ∈ ⋃ e ∈ E, edgeSeg e := by
        rcases hyD with h | h
        · exact absurd h hyV
        · exact h
      obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.1 hyE
      induction e using Sym2.ind with
      | _ p q =>
      have hp := hP.mem_V _ he p (Sym2.mem_mk_left _ _)
      have hq := hP.mem_V _ he q (Sym2.mem_mk_right _ _)
      rw [edgeSeg_mk] at hye
      have hyo : y ∈ openSegment ℝ p q :=
        mem_openSegment_of_ne' hye (fun h => hyV (h ▸ hp)) (fun h => hyV (h ▸ hq))
      obtain ⟨s, r, hs, hr, hsr, hyeq⟩ := hyo
      have hcomb := wc_combo (a := z) (b := w) p q s r hsr
      replace hwcy0 : (wc z w (s • p + r • q)).im = 0 := by rw [hyeq]; exact hwcy0
      rw [hcomb] at hwcy0
      simp only [add_im, im_ofReal_mul] at hwcy0
      have hpq : segment ℝ y p ⊆ D := fun x hx => hseg _ he
        ((convex_segment p q).segment_subset hye (left_mem_segment ℝ p q) hx)
      have hqq : segment ℝ y q ⊆ D := fun x hx => hseg _ he
        ((convex_segment p q).segment_subset hye (right_mem_segment ℝ p q) hx)
      rcases lt_trichotomy (wc z w p).im 0 with hA | hA | hA
      · refine ⟨q, p, ?_, hA, hqq, hpq⟩
        nlinarith
      · exfalso
        have hB : (wc z w q).im = 0 := by
          rw [hA, mul_zero, zero_add] at hwcy0
          rcases mul_eq_zero.1 hwcy0 with h | h
          · linarith
          · exact h

        set tp := (wc z w p).re
        set tq := (wc z w q).re
        have hpe : p = z + tp • (w - z) := by
          have e1 := eq_param hzw p
          have hr' : wc z w p = (tp : ℂ) := Complex.ext (by simp [tp]) (by simp [hA])
          rw [Complex.real_smul]; conv_lhs => rw [e1, hr']
          ring
        have hqe : q = z + tq • (w - z) := by
          have e1 := eq_param hzw q
          have hr' : wc z w q = (tq : ℂ) := Complex.ext (by simp [tq]) (by simp [hB])
          rw [Complex.real_smul]; conv_lhs => rw [e1, hr']
          ring
        have ht0e : t0 = s * tp + r * tq := by
          have := congrArg Complex.re (hcomb.symm.trans (congrArg (wc z w) hyeq))
          rw [hwcy] at this
          simp only [add_re, re_ofReal_mul, ofReal_re] at this
          linarith
        have hne : tp ≠ tq := by
          intro h
          have : p = q := by rw [hpe, hqe, h]
          rw [this, segment_same] at hye
          exact hyV (hye ▸ hq)
        have hsp : s * tp + r * tp = tp := by rw [← add_mul, hsr, one_mul]
        have hsq : s * tq + r * tq = tq := by rw [← add_mul, hsr, one_mul]
        have hmn : min tp tq < t0 := by
          rcases lt_or_gt_of_ne hne with h | h
          · rw [min_eq_left h.le]; nlinarith [mul_pos hr (sub_pos.2 h)]
          · rw [min_eq_right h.le]; nlinarith [mul_pos hs (sub_pos.2 h)]
        have hmx : t0 < max tp tq := by
          rcases lt_or_gt_of_ne hne with h | h
          · rw [max_eq_right h.le]; nlinarith [mul_pos hs (sub_pos.2 h)]
          · rw [max_eq_left h.le]; nlinarith [mul_pos hr (sub_pos.2 h)]
        have ht0pos : 0 < t0 := lt_of_le_of_ne ht0.1.1 (Ne.symm ht00)
        set t := max (min tp tq) (t0 / 2)
        have ht1 : 0 ≤ t := le_trans (by linarith) (le_max_right _ _)
        have ht2 : t < t0 := max_lt hmn (by linarith)
        have ht3 : t ∈ Set.uIcc tp tq := by
          rw [Set.uIcc, Set.mem_Icc]
          exact ⟨le_max_left _ _, (ht2.trans hmx).le⟩
        refine hmin t ht1 ht2 (hseg _ he ?_)
        rw [edgeSeg_mk, hpe, hqe]
        exact mem_segment_line z (w - z) ht3
      · refine ⟨p, q, hA, ?_, hpq, hqq⟩
        nlinarith
  obtain ⟨a, b, ha, hb, hya, hyb⟩ := key
  have hev := cross_stable hzw hy ha hb
  obtain ⟨w', hw'1, hw'2⟩ := mem_closure_iff_nhds.1 hcl _ hev
  obtain ⟨c, hc1, hc2⟩ := hw'1
  exact Set.disjoint_left.1 hw'2 hc1 (hc2.elim (fun h => hya h) (fun h => hyb h))

theorem boundedFace_convex (hP : IsPlaneGraph V E) (hfan : FanCondition V E) {F : Set ℂ}
    (hF : F ∈ faces V E) (hb : Bornology.IsBounded F) : Convex ℝ F := by
  rw [convex_iff_segment_subset]
  intro z hzF w hwF
  have hFD := face_subset_compl hF
  have hFK := boundedFace_subset_hull hP hF hb
  set Vis := {w' : ℂ | Disjoint (segment ℝ z w') (drawing V E)}
  have hsub : F ⊆ Vis := by
    refine (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_vis z)
      ?_ ?_ : connectedComponentIn (drawing V E)ᶜ z ⊆ Vis) |>.trans' ?_
    · refine ⟨z, mem_connectedComponentIn (hFD hzF), ?_⟩
      show Disjoint (segment ℝ z z) _
      rw [segment_same, Set.disjoint_singleton_left]; exact hFD hzF
    · rintro x ⟨hx1, hx2⟩
      exact vis_closed hP hfan (hFD hzF) (connectedComponentIn_subset _ _ hx2) (hFK hzF)
        (hFK ((face_eq_component hF hzF).symm ▸ hx2)) hx1
    · rw [← face_eq_component hF hzF]
  have hvis : Disjoint (segment ℝ z w) (drawing V E) := hsub hwF
  exact subset_face hF (convex_segment z w).isPreconnected
    (fun x hx hxD => Set.disjoint_left.1 hvis hx hxD) (left_mem_segment ℝ z w) hzF

end Vis2

end Erdos99

end

end FaceConvexity

section FacePolygon

open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology

noncomputable section

open Classical

namespace Erdos99

def IsCSide (S : Finset ℂ) (a b : ℂ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∀ c ∈ S, 0 ≤ (wc a b c).im

def cSides (S : Finset ℂ) : Finset (Sym2 ℂ) :=
  ((S ×ˢ S).filter (fun p => IsCSide S p.1 p.2)).image (fun p => s(p.1, p.2))

lemma mem_openSegment_wc {a b m : ℂ} (hab : a ≠ b) (hm : m ∈ openSegment ℝ a b) :
    (wc a b m).im = 0 ∧ 0 < (wc a b m).re ∧ (wc a b m).re < 1 := by
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hm
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h1 : wc a b a = 0 := by simp [wc]
  have h2 : wc a b b = 1 := by simp [wc, div_self hne]
  rw [wc_combo a b s r hsr, h1, h2]
  refine ⟨by simp, by simp [hr], by simp; linarith⟩

lemma wc_ne_of_im_pos {a b c : ℂ} (h : 0 < (wc a b c).im) : a ≠ b := by
  rintro rfl
  simp [wc] at h

lemma continuous_wc (a b : ℂ) : Continuous (wc a b) := by
  unfold wc
  exact (continuous_id.sub continuous_const).div_const _

lemma convex_wc_im_nonneg (a b : ℂ) : Convex ℝ {z : ℂ | 0 ≤ (wc a b z).im} := by
  intro x hx y hy s t hs ht hst
  show 0 ≤ (wc a b (s • x + t • y)).im
  rw [wc_combo x y s t hst, add_im, im_ofReal_mul, im_ofReal_mul]
  have hx' : 0 ≤ (wc a b x).im := hx
  have hy' : 0 ≤ (wc a b y).im := hy
  positivity

lemma halfdisc {F : Set ℂ} (hFc : Convex ℝ F) (hFo : IsOpen F) {a b c m : ℂ}
    (ha : a ∈ closure F) (hb : b ∈ closure F) (hc : c ∈ F) (hm : m ∈ openSegment ℝ a b)
    (hcpos : 0 < (wc a b c).im) : ∀ᶠ z in 𝓝 m, 0 < (wc a b z).im → z ∈ F := by
  have hab := wc_ne_of_im_pos hcpos
  obtain ⟨hm0, hm1, hm2⟩ := mem_openSegment_wc hab hm
  set γ := wc a b c with hγdef
  have hcont := continuous_wc a b
  set t : ℂ → ℝ := fun z => (wc a b z).im / γ.im with htdef
  set ω : ℂ → ℝ := fun z => ((wc a b z).re - t z * γ.re) / (1 - t z) with hωdef
  have ht : Continuous t := (continuous_im.comp hcont).div_const _
  have htm : t m = 0 := by simp [t, hm0]
  have hωc : ContinuousAt ω m := by
    apply ContinuousAt.div
    · exact ((continuous_re.comp hcont).sub (ht.mul continuous_const)).continuousAt
    · exact (continuous_const.sub ht).continuousAt
    · rw [htm]; norm_num
  have hωm : ω m = (wc a b m).re := by simp [ω, htm]
  have h1 : ∀ᶠ z in 𝓝 m, t z < 1 :=
    ht.continuousAt.eventually (gt_mem_nhds (by rw [htm]; norm_num))
  have h2 : ∀ᶠ z in 𝓝 m, ω z ∈ Ioo (0 : ℝ) 1 :=
    hωc.eventually (Ioo_mem_nhds (by rw [hωm]; exact hm1) (by rw [hωm]; exact hm2))
  filter_upwards [h1, h2] with z hz1 hz2 hzpos
  have htpos : 0 < t z := div_pos hzpos hcpos
  set w := a + (ω z : ℂ) * (b - a) with hwdef
  have hw : w ∈ closure F := by
    have hseg : segment ℝ a b ⊆ closure F := hFc.closure.segment_subset ha hb
    apply hseg
    rw [segment_eq_image']
    exact ⟨ω z, Ioo_subset_Icc_self hz2, by beta_reduce; rw [hwdef, Complex.real_smul]⟩
  have h1t : (1 - t z) ≠ 0 := by linarith
  have hwz : wc a b z = (t z : ℂ) * γ + ((1 - t z : ℝ) : ℂ) * (ω z : ℂ) := by
    apply Complex.ext
    · simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hωdef]
      field_simp
      ring
    · simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_zero, htdef]
      field_simp
  have hz : z = (t z) • c + (1 - t z) • w := by
    have e1 := eq_param hab z
    have e2 := eq_param hab c
    rw [← hγdef] at e2
    calc z = a + (b - a) * wc a b z := e1
      _ = a + (b - a) * ((t z : ℂ) * γ + ((1 - t z : ℝ) : ℂ) * (ω z : ℂ)) := by rw [hwz]
      _ = t z • c + (1 - t z) • w := by
        rw [Complex.real_smul, Complex.real_smul, hwdef, e2]; push_cast; ring
  rw [hz]
  have hcI : c ∈ interior F := by rwa [hFo.interior_eq]
  have := hFc.combo_interior_closure_mem_interior hcI hw htpos (sub_nonneg.2 hz1.le)
    (add_sub_cancel _ _)
  rwa [hFo.interior_eq] at this

lemma exists_off_line {F : Set ℂ} (hFo : IsOpen F) (hFne : F.Nonempty) {a b : ℂ} (hab : a ≠ b) :
    ∃ c ∈ F, (wc a b c).im ≠ 0 := by
  obtain ⟨c0, hc0⟩ := hFne
  by_cases h : (wc a b c0).im = 0
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hFo c0 hc0
    have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hn : 0 < ‖b - a‖ := norm_pos_iff.2 hne
    set δ : ℝ := ε / (2 * ‖b - a‖)
    have hδ : 0 < δ := by positivity
    refine ⟨c0 + (δ : ℂ) * I * (b - a), hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, norm_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have : δ * ‖b - a‖ = ε / 2 := by simp only [δ]; field_simp
      rw [this]; linarith
    · have : wc a b (c0 + (δ : ℂ) * I * (b - a)) = wc a b c0 + (δ : ℂ) * I := by
        simp only [wc]; field_simp; ring
      rw [this, add_im, h]
      simp [hδ.ne']
  · exact ⟨c0, hc0, h⟩

lemma side_pos {S : Finset ℂ} {a b : ℂ} (hs : IsCSide S a b) {c : ℂ}
    (hc : c ∈ interior (convexHull ℝ (S : Set ℂ))) : 0 < (wc a b c).im := by
  have hab := hs.2.2.1
  have hsub : convexHull ℝ (S : Set ℂ) ⊆ {z : ℂ | 0 ≤ (wc a b z).im} :=
    convexHull_min (fun z hz => hs.2.2.2 z hz) (convex_wc_im_nonneg a b)
  have h0 : 0 ≤ (wc a b c).im := hsub (interior_subset hc)
  rcases h0.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 hne
  set δ : ℝ := ε / (2 * ‖b - a‖)
  have hδ : 0 < δ := by positivity
  have hmem : c - (δ : ℂ) * I * (b - a) ∈ interior (convexHull ℝ (S : Set ℂ)) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have : δ * ‖b - a‖ = ε / 2 := by simp only [δ]; field_simp
    rw [this]; linarith
  have := hsub (interior_subset hmem)
  have e : wc a b (c - (δ : ℂ) * I * (b - a)) = wc a b c - (δ : ℂ) * I := by
    simp only [wc]; field_simp; ring
  simp only [Set.mem_setOf_eq, e, sub_im, ← h] at this
  simp at this
  linarith

lemma exists_side_of_frontier {S : Finset ℂ} (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    {m : ℂ} (hm : m ∈ convexHull ℝ (S : Set ℂ)) (hmi : m ∉ interior (convexHull ℝ (S : Set ℂ)))
    (hmS : m ∉ S) : ∃ a b, IsCSide S a b ∧ m ∈ openSegment ℝ a b := by
  set K := convexHull ℝ (S : Set ℂ) with hKdef
  have hKcl : IsClosed K := S.finite_toSet.isCompact_convexHull ℝ |>.isClosed
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
    isOpen_interior hmi
  have hKsub : K ⊆ closure (interior K) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint,
      hKcl.closure_eq]
  have hle : ∀ z ∈ K, f z ≤ f m := by
    intro z hz
    have : z ∈ closure {y | f y ≤ f m} := closure_mono (fun y hy => (hf y hy).le) (hKsub hz)
    rwa [(isClosed_le f.continuous continuous_const).closure_eq] at this
  obtain ⟨g, hg⟩ := hint
  have hfg := hf g hg
  set u : ℂ := ⟨f 1, f I⟩ with hudef
  have hfu : ∀ z, f z = ((starRingEnd ℂ) u * z).re := by
    intro z; rw [clm_C]; simp [u]; ring
  have hu : u ≠ 0 := by
    intro h; rw [hfu, hfu, h] at hfg; simp at hfg
  set d := I * u with hddef
  have hd : d ≠ 0 := mul_ne_zero I_ne_zero hu
  have hnu : 0 < normSq u := normSq_pos.2 hu
  have hdiv : ∀ z, (z / d).im = -(f z) / normSq u := by
    intro z
    rw [hfu, div_im, hddef]
    simp only [normSq_mul, normSq_I, one_mul, mul_re, mul_im, I_re, I_im, conj_re, conj_im]
    ring
  obtain ⟨w, hw0, hw1, hwm⟩ := Finset.mem_convexHull'.1 hm
  have hfS : ∀ y ∈ S, f y ≤ f m := fun y hy => hle y (subset_convexHull ℝ _ hy)
  have hfm : f m = ∑ y ∈ S, w y * f y := by
    rw [← hwm, map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
  have hsum0 : ∑ y ∈ S, w y * (f m - f y) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← hfm, sub_self]
  have hwz : ∀ y ∈ S, f y ≠ f m → w y = 0 := by
    intro y hy hne
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => mul_nonneg (hw0 y hy)
      (sub_nonneg.2 (hfS y hy)))).1 hsum0 y hy
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (by linarith) hne
  set T := S.filter (fun y => f y = f m) with hTdef
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ y ∈ S, w y = 0 := Finset.sum_eq_zero (fun y hy => hwz y hy (fun he => by
      have : y ∈ T := Finset.mem_filter.2 ⟨hy, he⟩
      rw [h] at this; simp at this))
    linarith
  set σ : ℂ → ℝ := fun y => ((y - m) / d).re with hσdef
  obtain ⟨a, haT, hamin⟩ := T.exists_min_image σ hTne
  obtain ⟨b, hbT, hbmax⟩ := T.exists_max_image σ hTne
  have hsumσ : ∑ y ∈ S, w y * σ y = 0 := by
    have h1 : ∑ y ∈ S, w y • ((y - m) / d) = 0 := by
      have : ∑ y ∈ S, w y • ((y - m) / d) = (∑ y ∈ S, w y • y - (∑ y ∈ S, w y) • m) / d := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← smul_sub, smul_div_assoc]
      rw [this, hwm, hw1, one_smul, sub_self, zero_div]
    have h2 := congrArg Complex.re h1
    simpa [σ, Complex.real_smul, Complex.re_sum] using h2
  have hσa : σ a ≤ 0 := by
    have h := Finset.sum_nonneg (s := S) (f := fun y => w y * (σ y - σ a)) (fun y hy => by
      by_cases hyT : f y = f m
      · exact mul_nonneg (hw0 y hy) (sub_nonneg.2 (hamin y (Finset.mem_filter.2 ⟨hy, hyT⟩)))
      · rw [hwz y hy hyT, zero_mul])
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hsumσ] at h
    linarith
  have hσb : 0 ≤ σ b := by
    have h := Finset.sum_nonneg (s := S) (f := fun y => w y * (σ b - σ y)) (fun y hy => by
      by_cases hyT : f y = f m
      · exact mul_nonneg (hw0 y hy) (sub_nonneg.2 (hbmax y (Finset.mem_filter.2 ⟨hy, hyT⟩)))
      · rw [hwz y hy hyT, zero_mul])
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hsumσ] at h
    linarith
  have hline : ∀ y ∈ T, y = m + (σ y : ℂ) * d := by
    intro y hy
    have hfy : f y = f m := (Finset.mem_filter.1 hy).2
    have him : ((y - m) / d).im = 0 := by
      rw [hdiv, map_sub, hfy, sub_self, neg_zero, zero_div]
    have : (y - m) / d = (σ y : ℂ) := Complex.ext (by simp [σ]) (by simp [him])
    rw [← this]; field_simp; ring
  have haS := (Finset.mem_filter.1 haT).1
  have hbS := (Finset.mem_filter.1 hbT).1
  have hfa : f a = f m := (Finset.mem_filter.1 haT).2
  have ea := hline a haT
  have eb := hline b hbT
  generalize σ a = α at ea hσa
  generalize σ b = β at eb hσb
  have hα : α < 0 := by
    rcases hσa.lt_or_eq with h | h
    · exact h
    · exfalso; apply hmS; rw [h] at ea; simp at ea; rw [← ea]; exact haS
  have hβ : 0 < β := by
    rcases hσb.lt_or_eq with h | h
    · exact h
    · exfalso; apply hmS; rw [← h] at eb; simp at eb; rw [← eb]; exact hbS
  have hfd : f d = 0 := by
    rw [hfu, hddef]; simp [mul_re, mul_im, conj_re, conj_im]; ring
  have hβα' : β - α ≠ 0 := by linarith
  have hβα : ((β - α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβα'
  refine ⟨a, b, ⟨haS, hbS, ?_, ?_⟩, ?_⟩
  · intro h
    rw [ea, eb] at h
    have : (α : ℂ) = β := mul_right_cancel₀ hd (add_left_cancel h)
    have : α = β := by exact_mod_cast this
    linarith
  · intro c hc
    have hba : b - a = ((β - α : ℝ) : ℂ) * d := by rw [ea, eb]; push_cast; ring
    rw [wc, hba, div_mul_eq_div_div_swap, Complex.div_ofReal_im, hdiv, map_sub, hfa]
    apply div_nonneg (div_nonneg _ hnu.le) (by linarith)
    linarith [hfS c hc]
  · refine ⟨β / (β - α), -α / (β - α), div_pos hβ (by linarith),
      div_pos (by linarith) (by linarith), by field_simp; ring, ?_⟩
    rw [Complex.real_smul, Complex.real_smul, ea, eb]
    have : ((β - α : ℝ) : ℂ) = (β : ℂ) - α := by push_cast; ring
    rw [this] at hβα
    push_cast
    field_simp
    ring

lemma wc_im_of_mem_segment {a b z : ℂ} (hz : z ∈ segment ℝ a b) : (wc a b z).im = 0 := by
  by_cases hab : a = b
  · subst hab; simp [wc]
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hz
  have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  rw [wc_combo a b s r hsr]
  simp [wc, div_self hne]

lemma convex_wc_im_mul_pos (a b : ℂ) (k : ℝ) : Convex ℝ {z : ℂ | 0 < (wc a b z).im * k} := by
  intro x hx y hy s t hs ht hst
  show 0 < (wc a b (s • x + t • y)).im * k
  rw [wc_combo x y s t hst, add_im, im_ofReal_mul, im_ofReal_mul]
  have hx' : 0 < (wc a b x).im * k := hx
  have hy' : 0 < (wc a b y).im * k := hy
  rcases hs.eq_or_lt with h | h
  · subst h
    rw [zero_add] at hst
    subst hst
    simpa using hy'
  · nlinarith [mul_pos h hx', mul_nonneg ht hy'.le]

section Poly

variable {V : Finset ℂ} {E : Finset (Sym2 ℂ)}

lemma no_segment_into {F : Set ℂ} (hF : F ∈ faces V E) (hFc : Convex ℝ F) {a b c x y : ℂ}
    (ha : a ∈ closure F) (hb : b ∈ closure F) (hc : c ∈ F) (hcpos : 0 < (wc a b c).im)
    (hx : x ∈ openSegment ℝ a b) (hy : 0 < (wc a b y).im) (hxy : segment ℝ x y ⊆ drawing V E) :
    False := by
  have hab := wc_ne_of_im_pos hcpos
  have hx0 := (mem_openSegment_wc hab hx).1
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1
    (halfdisc hFc (isOpen_face hF) ha hb hc hx hcpos)
  set s : ℝ := min (1 / 2) (ε / (2 * (‖y - x‖ + 1)))
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set z := x + (s : ℂ) * (y - x)
  have hzseg : z ∈ segment ℝ x y := by
    rw [segment_eq_image']; exact ⟨s, ⟨hs0.le, hs1⟩, by simp [z, Complex.real_smul]⟩
  have hzd : dist z x < ε := by
    rw [dist_eq_norm, show z - x = (s : ℂ) * (y - x) by simp [z], norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0.le]
    have h1 : s ≤ ε / (2 * (‖y - x‖ + 1)) := min_le_right _ _
    have h2 : 0 ≤ ‖y - x‖ := norm_nonneg _
    calc s * ‖y - x‖ ≤ ε / (2 * (‖y - x‖ + 1)) * ‖y - x‖ := by gcongr
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hzpos : 0 < (wc a b z).im := by
    rw [wc_affine, add_im, hx0, zero_add, im_ofReal_mul, sub_im, hx0, sub_zero]
    exact mul_pos hs0 hy
  exact face_subset_compl hF (hP hzd hzpos) (hxy hzseg)

lemma extremePoints_closure_face_subset (hP : IsPlaneGraph V E) {F : Set ℂ} (hF : F ∈ faces V E)
    (hFc : Convex ℝ F) {p : ℂ} (hp : p ∈ extremePoints ℝ (closure F)) : p ∈ V := by
  have hFo := isOpen_face hF
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hpK := hp.1
  have hext := (mem_extremePoints.1 hp).2

  have hmid : ∀ d : ℂ, d ≠ 0 → p + d ∈ closure F → p - d ∈ closure F → False := by
    intro d hd h1 h2
    have hseg : p ∈ openSegment ℝ (p + d) (p - d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [Complex.real_smul, Complex.real_smul]; push_cast; ring⟩
    have := (hext _ h1 _ h2 hseg).1
    exact hd (by linear_combination this)
  have hpF : p ∉ F := by
    intro hpF
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hFo p hpF
    have hd : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ε / 2 ≠ 0)
    have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    refine hmid _ hd (subset_closure (hball ?_)) (subset_closure (hball ?_))
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hn
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hn
  have hpD := closure_face_diff hF hpK hpF
  by_contra hpV
  have hpE : p ∈ ⋃ e ∈ E, edgeSeg e := hpD.resolve_left hpV
  obtain ⟨e, he, hpe⟩ := Set.mem_iUnion₂.1 hpE
  set U := ((V : Set ℂ) ∪ ⋃ e' ∈ E.erase e, edgeSeg e')ᶜ with hUdef
  have hUo : IsOpen U := (V.finite_toSet.isClosed.union
    (((E.erase e).finite_toSet).isClosed_biUnion fun e' _ => isClosed_edgeSeg e')).isOpen_compl
  have hpU : p ∈ U := by
    rintro (h | h)
    · exact hpV h
    · obtain ⟨e', he', hpe'⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨hne, he'E⟩ := Finset.mem_erase.1 he'
      exact hpV (hP.mem_V _ he p (hP.inter e he e' he'E (Ne.symm hne) p hpe hpe'))
  have hUD : ∀ z ∈ U, z ∈ drawing V E → z ∈ edgeSeg e := by
    intro z hzU hzD
    rcases hzD with h | h
    · exact absurd (Or.inl h) hzU
    · obtain ⟨e', he', hze'⟩ := Set.mem_iUnion₂.1 h
      by_cases hee : e' = e
      · rw [← hee]; exact hze'
      · exact absurd (Or.inr (Set.mem_iUnion₂.2 ⟨e', Finset.mem_erase.2 ⟨hee, he'⟩, hze'⟩)) hzU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo p hpU
  induction e using Sym2.ind with
  | _ a b =>
  rw [edgeSeg_mk] at hpe
  have hab : a ≠ b := fun h => hP.not_diag _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
  have hpo : p ∈ openSegment ℝ a b := mem_openSegment_of_ne' hpe
    (fun h => hpV (h ▸ hP.mem_V _ he a (Sym2.mem_mk_left _ _)))
    (fun h => hpV (h ▸ hP.mem_V _ he b (Sym2.mem_mk_right _ _)))
  have hp0 := (mem_openSegment_wc hab hpo).1
  obtain ⟨c, hcF, hc0⟩ := exists_off_line hFo hFne hab
  set k := (wc a b c).im with hkdef
  have hk2 : 0 < k ^ 2 := by positivity
  set B := Metric.ball p r ∩ {z : ℂ | 0 < (wc a b z).im * k} with hBdef
  have hBD : B ⊆ (drawing V E)ᶜ := by
    rintro z ⟨hz1, hz2⟩ hzD
    have h0 := wc_im_of_mem_segment (hUD z (hball hz1) hzD)
    simp only [Set.mem_setOf_eq, h0, zero_mul, lt_irrefl] at hz2
  have him : ∀ q : ℂ, ∀ η : ℝ, (wc a b q).im = 0 →
      (wc a b (q + (η : ℂ) * (c - p))).im * k = η * k ^ 2 := by
    intro q η hq
    have e_aff : wc a b (q + (η : ℂ) * (c - p)) = wc a b q + η * (wc a b c - wc a b p) := by
      simp only [wc]; ring
    rw [e_aff, add_im, hq, im_ofReal_mul, sub_im, hp0, ← hkdef]; ring
  have hsmall : ∀ q : ℂ, dist q p < r → (wc a b q).im = 0 → ∀ ε > 0, ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      q + (η : ℂ) * (c - p) ∈ B ∧ dist (q + (η : ℂ) * (c - p)) q < ε := by
    intro q hq hq0 ε hε
    have hm : 0 < min ε (r - dist q p) := lt_min hε (sub_pos.2 hq)
    set η := min (1 / 2) (min ε (r - dist q p) / (2 * (‖c - p‖ + 1))) with hηdef
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hd : dist (q + (η : ℂ) * (c - p)) q = η * ‖c - p‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hη.le]
    have hlt : η * ‖c - p‖ < min ε (r - dist q p) := by
      have h0 : 0 ≤ ‖c - p‖ := norm_nonneg _
      have h1 : η ≤ min ε (r - dist q p) / (2 * (‖c - p‖ + 1)) := min_le_right _ _
      calc η * ‖c - p‖ ≤ min ε (r - dist q p) / (2 * (‖c - p‖ + 1)) * ‖c - p‖ := by gcongr
        _ < min ε (r - dist q p) := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    refine ⟨η, hη, hη1, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball]
      calc _ ≤ dist (q + (η : ℂ) * (c - p)) q + dist q p := dist_triangle _ _ _
        _ < r := by rw [hd]; linarith [min_le_right ε (r - dist q p)]
    · show 0 < (wc a b (q + (η : ℂ) * (c - p))).im * k
      rw [him q η hq0]; positivity
    · rw [hd]; linarith [min_le_left ε (r - dist q p)]
  have hBF : B ⊆ F := by
    obtain ⟨η, hη, hη1, hB, -⟩ := hsmall p (by simp [hr]) hp0 1 one_pos
    have hcI : c ∈ interior F := by rwa [hFo.interior_eq]
    have hzF : p + (η : ℂ) * (c - p) ∈ F := by
      have hmem : p + (η : ℂ) * (c - p) ∈ openSegment ℝ c p :=
        ⟨η, 1 - η, hη, by linarith, by ring, by
          rw [Complex.real_smul, Complex.real_smul]; push_cast; ring⟩
      have := hFc.openSegment_interior_closure_subset_interior hcI hpK hmem
      rw [hFo.interior_eq] at this
      exact this
    exact subset_face hF ((convex_ball p r).inter (convex_wc_im_mul_pos a b k)).isPreconnected
      hBD hB hzF
  have hcl : ∀ q : ℂ, dist q p < r → (wc a b q).im = 0 → q ∈ closure F := by
    intro q hq hq0
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨η, -, -, hB, hd⟩ := hsmall q hq hq0 ε hε
    exact ⟨_, hBF hB, by rw [dist_comm]; exact hd⟩
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 hne
  set δ : ℝ := r / (2 * ‖b - a‖) with hδdef
  have hδ : 0 < δ := by positivity
  have hdn : ‖(δ : ℂ) * (b - a)‖ < r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have : δ * ‖b - a‖ = r / 2 := by rw [hδdef]; field_simp
    rw [this]; linarith
  refine hmid ((δ : ℂ) * (b - a)) (mul_ne_zero (by exact_mod_cast hδ.ne') hne) ?_ ?_
  · refine hcl _ (by rw [dist_eq_norm, add_sub_cancel_left]; exact hdn) ?_
    have : wc a b (p + (δ : ℂ) * (b - a)) = wc a b p + δ := by
      simp only [wc]; field_simp; ring
    rw [this, add_im, hp0]; simp
  · refine hcl _ (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hdn) ?_
    have : wc a b (p - (δ : ℂ) * (b - a)) = wc a b p - δ := by
      simp only [wc]; field_simp; ring
    rw [this, sub_im, hp0]; simp

lemma side_edge (hP : IsPlaneGraph V E) (hfan : FanCondition V E) {F : Set ℂ}
    (hF : F ∈ faces V E) (hFc : Convex ℝ F) {S : Finset ℂ} (hSV : S ⊆ V)
    (hS : closure F = convexHull ℝ (S : Set ℂ)) {a b : ℂ} (hs : IsCSide S a b) :
    (∀ x ∈ openSegment ℝ a b, x ∉ V) ∧
    (∀ x ∈ openSegment ℝ a b, ∀ e ∈ E, x ∈ edgeOpenSeg e → e = s(a, b)) ∧ s(a, b) ∈ E := by
  have hFo := isOpen_face hF
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hab := hs.2.2.1
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hFint : F = interior (convexHull ℝ (S : Set ℂ)) := by
    rw [← hS, hFc.interior_closure_eq_interior_of_nonempty_interior
      (by rw [hFo.interior_eq]; exact hFne), hFo.interior_eq]
  obtain ⟨c, hcF⟩ := hFne
  have hcpos : 0 < (wc a b c).im := side_pos hs (hFint ▸ hcF)
  have haK : a ∈ closure F := hS ▸ subset_convexHull ℝ _ hs.1
  have hbK : b ∈ closure F := hS ▸ subset_convexHull ℝ _ hs.2.1
  have haV : a ∈ V := hSV hs.1
  have hbV : b ∈ V := hSV hs.2.1
  have hseg : ∀ e ∈ E, edgeSeg e ⊆ drawing V E := fun e he x hx =>
    Or.inr (Set.mem_iUnion₂.2 ⟨e, he, hx⟩)
  have hpar : ∀ y, (wc a b y).im = 0 → y = a + (wc a b y).re • (b - a) := by
    intro y hy
    have e1 := eq_param hab y
    have e2 : wc a b y = ((wc a b y).re : ℂ) := Complex.ext (by simp) (by simp [hy])
    rw [Complex.real_smul]
    conv_lhs => rw [e1, e2]
    ring
  have hwa : wc a b a = 0 := by simp [wc]
  have hwb : wc a b b = 1 := by simp [wc, div_self hne]

  have hV : ∀ x ∈ openSegment ℝ a b, x ∉ V := by
    intro x hx hxV
    have hxa : x ≠ a := fun h => hab (left_mem_openSegment_iff.1 (h ▸ hx))
    have hext : x ∉ extremePoints ℝ (convexHull ℝ (V : Set ℂ)) := fun h =>
      hxa ((mem_extremePoints.1 h).2 a (subset_convexHull ℝ _ haV) b
        (subset_convexHull ℝ _ hbV) hx).1.symm
    obtain ⟨y', hE, hpos⟩ := hfan x hxV hext (b - a) hne
    have hx0 := (mem_openSegment_wc hab hx).1
    have hy' : 0 < (wc a b y').im := by
      have := wc_sub (a := a) (b := b) y' x
      rw [← this, sub_im, hx0, sub_zero] at hpos
      exact hpos
    exact no_segment_into hF hFc haK hbK hcF hcpos hx hy' (hseg _ hE)

  have hE : ∀ x ∈ openSegment ℝ a b, ∀ e ∈ E, x ∈ edgeOpenSeg e → e = s(a, b) := by
    intro x hx e he hxe
    induction e using Sym2.ind with
    | _ p q =>
    rw [edgeOpenSeg_mk] at hxe
    have hpV := hP.mem_V _ he p (Sym2.mem_mk_left _ _)
    have hqV := hP.mem_V _ he q (Sym2.mem_mk_right _ _)
    have hxs := openSegment_subset_segment ℝ p q hxe
    have hp0 : (wc a b p).im ≤ 0 := by
      by_contra h
      push_neg at h
      exact no_segment_into hF hFc haK hbK hcF hcpos hx h (fun z hz => hseg _ he
        ((convex_segment p q).segment_subset hxs (left_mem_segment ℝ p q) hz))
    have hq0 : (wc a b q).im ≤ 0 := by
      by_contra h
      push_neg at h
      exact no_segment_into hF hFc haK hbK hcF hcpos hx h (fun z hz => hseg _ he
        ((convex_segment p q).segment_subset hxs (right_mem_segment ℝ p q) hz))
    obtain ⟨hx0, hx1, hx2⟩ := mem_openSegment_wc hab hx
    obtain ⟨s, r, hs0, hr0, hsr, hxeq⟩ := hxe
    have hcomb := wc_combo (a := a) (b := b) p q s r hsr
    rw [hxeq] at hcomb
    have him := congrArg Complex.im hcomb
    have hre := congrArg Complex.re hcomb
    simp only [add_im, im_ofReal_mul, add_re, re_ofReal_mul] at him hre
    have hpi : (wc a b p).im = 0 := by nlinarith
    have hqi : (wc a b q).im = 0 := by nlinarith
    set tp := (wc a b p).re
    set tq := (wc a b q).re
    have hpe := hpar p hpi
    have hqe := hpar q hqi
    have hnot : ∀ y ∈ V, (wc a b y).im = 0 → (wc a b y).re ≤ 0 ∨ 1 ≤ (wc a b y).re := by
      intro y hyV hy0
      by_contra h
      push_neg at h
      apply hV y _ hyV
      refine ⟨1 - (wc a b y).re, (wc a b y).re, by linarith, h.1, by ring, ?_⟩
      conv_rhs => rw [hpar y hy0]
      rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
    have hmemV : ∀ y ∈ V, y ∈ segment ℝ p q → y = p ∨ y = q := fun y hyV hy =>
      Sym2.mem_iff.1 (hP.vertex_mem _ he y hyV hy)
    rcases hnot p hpV hpi with hp | hp <;> rcases hnot q hqV hqi with hq | hq
    · nlinarith
    · have haS : a ∈ segment ℝ p q := by
        have h := mem_segment_line a (b - a) (a := tp) (b := tq) (t := 0) (Set.mem_uIcc.2 (Or.inl ⟨hp, by linarith⟩))
        rw [← hpe, ← hqe, zero_smul, add_zero] at h
        exact h
      have hbS : b ∈ segment ℝ p q := by
        have h := mem_segment_line a (b - a) (a := tp) (b := tq) (t := 1) (Set.mem_uIcc.2 (Or.inl ⟨by linarith, hq⟩))
        rw [← hpe, ← hqe, one_smul, add_sub_cancel] at h
        exact h
      have h1 : a = p := by
        rcases hmemV a haV haS with h | h
        · exact h
        · exfalso; have : tq = 0 := by simp only [tq, ← h, hwa, zero_re]
          linarith
      have h2 : b = q := by
        rcases hmemV b hbV hbS with h | h
        · exfalso; have : tp = 1 := by simp only [tp, ← h, hwb, one_re]
          linarith
        · exact h
      rw [h1, h2]
    · have haS : a ∈ segment ℝ p q := by
        have h := mem_segment_line a (b - a) (a := tp) (b := tq) (t := 0) (Set.mem_uIcc.2 (Or.inr ⟨hq, by linarith⟩))
        rw [← hpe, ← hqe, zero_smul, add_zero] at h
        exact h
      have hbS : b ∈ segment ℝ p q := by
        have h := mem_segment_line a (b - a) (a := tp) (b := tq) (t := 1) (Set.mem_uIcc.2 (Or.inr ⟨by linarith, hp⟩))
        rw [← hpe, ← hqe, one_smul, add_sub_cancel] at h
        exact h
      have h1 : a = q := by
        rcases hmemV a haV haS with h | h
        · exfalso; have : tp = 0 := by simp only [tp, ← h, hwa, zero_re]
          linarith
        · exact h
      have h2 : b = p := by
        rcases hmemV b hbV hbS with h | h
        · exact h
        · exfalso; have : tq = 1 := by simp only [tq, ← h, hwb, one_re]
          linarith
      rw [h1, h2, Sym2.eq_swap]
    · nlinarith
  refine ⟨hV, hE, ?_⟩

  set m := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b with hmdef
  have hm : m ∈ openSegment ℝ a b := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmK : m ∈ closure F := hFc.closure.segment_subset haK hbK (openSegment_subset_segment ℝ a b hm)
  have hmF : m ∉ F := by
    intro h
    have := side_pos hs (hFint ▸ h)
    rw [(mem_openSegment_wc hab hm).1] at this
    exact lt_irrefl _ this
  have hmD := closure_face_diff hF hmK hmF
  have hmV := hV m hm
  obtain ⟨e, he, hme⟩ := Set.mem_iUnion₂.1 (hmD.resolve_left hmV)
  have := hE m hm e he (by
    induction e using Sym2.ind with
    | _ p q =>
    rw [edgeSeg_mk] at hme
    rw [edgeOpenSeg_mk]
    exact mem_openSegment_of_ne' hme
      (fun h => hmV (h ▸ hP.mem_V _ he p (Sym2.mem_mk_left _ _)))
      (fun h => hmV (h ▸ hP.mem_V _ he q (Sym2.mem_mk_right _ _))))
  rw [← this]; exact he

theorem boundedFace_polygon (hP : IsPlaneGraph V E) (hfan : FanCondition V E) {F : Set ℂ}
    (hF : F ∈ faces V E) (hb : Bornology.IsBounded F) :
    ∃ S : Finset ℂ, S ⊆ V ∧ (∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      F = interior (convexHull ℝ (S : Set ℂ)) ∧ bdryEdges E F = cSides S := by
  have hFo := isOpen_face hF
  have hFc := boundedFace_convex hP hfan hF hb
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF
    exact ⟨x, mem_connectedComponentIn hx⟩
  set K := closure F with hKdef
  have hKc : IsCompact K := hb.isCompact_closure
  have hKconv : Convex ℝ K := hFc.closure
  set S := V.filter (fun x => x ∈ extremePoints ℝ K) with hSdef
  have hSe : (S : Set ℂ) = extremePoints ℝ K := by
    ext x
    simp only [hSdef, Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨extremePoints_closure_face_subset hP hF hFc h, h⟩⟩
  have hKS : K = convexHull ℝ (S : Set ℂ) := by
    have h1 := closure_convexHull_extremePoints hKc hKconv
    rw [← hSe, (S.finite_toSet.isCompact_convexHull ℝ |>.isClosed).closure_eq] at h1
    exact h1.symm
  have hFint : F = interior (convexHull ℝ (S : Set ℂ)) := by
    rw [← hKS, hKdef, hFc.interior_closure_eq_interior_of_nonempty_interior
      (by rw [hFo.interior_eq]; exact hFne), hFo.interior_eq]
  refine ⟨S, Finset.filter_subset _ _, ?_, hFint, ?_⟩
  · intro x hx
    rw [← hKS, ← hSe]; exact hx
  ext e
  simp only [bdryEdges, Finset.mem_filter]
  constructor
  · rintro ⟨heE, m, hm1, hm2⟩
    induction e using Sym2.ind with
    | _ p q =>
    have hpq : p ≠ q := fun h => hP.not_diag _ heE (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    rw [edgeOpenSeg_mk] at hm1
    have hmD : m ∈ drawing V E :=
      Or.inr (Set.mem_iUnion₂.2 ⟨s(p, q), heE, openSegment_subset_segment ℝ p q hm1⟩)
    have hmF : m ∉ F := fun h => face_subset_compl hF h hmD
    have hmS : m ∉ S := by
      intro h
      have hmV : m ∈ V := Finset.mem_of_mem_filter _ h
      have := hP.vertex_mem _ heE m hmV (openSegment_subset_segment ℝ p q hm1)
      rcases Sym2.mem_iff.1 this with rfl | rfl
      · exact hpq (left_mem_openSegment_iff.1 hm1)
      · exact hpq (right_mem_openSegment_iff.1 hm1)
    obtain ⟨a, b, hs, hmab⟩ := exists_side_of_frontier (hFint ▸ hFne) (hKS ▸ hm2)
      (hFint ▸ hmF) hmS
    have := (side_edge hP hfan hF hFc (Finset.filter_subset _ _) hKS hs).2.1 m hmab _ heE hm1
    rw [this]
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs.1, hs.2.1⟩, hs⟩,
      rfl⟩
  · intro he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he
    have hs : IsCSide S a b := (Finset.mem_filter.1 hab).2
    refine ⟨(side_edge hP hfan hF hFc (Finset.filter_subset _ _) hKS hs).2.2, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b, ?_, ?_⟩
    · rw [edgeOpenSeg_mk]; exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    · show _ ∈ K
      rw [hKS]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hs.1) (subset_convexHull ℝ _ hs.2.1)
        (by norm_num) (by norm_num) (by norm_num)

end Poly

end Erdos99

end

end FacePolygon

section ContactFan

open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology

noncomputable section

open Classical

namespace Erdos99

lemma inner_I_mul_eq (d ν : ℂ) : inner ℝ d (I * ν) = (d * (starRingEnd ℂ) ν).im := by
  rw [Complex.inner]
  simp only [mul_re, mul_im, conj_re, conj_im, I_re, I_im]
  ring

lemma div_im_pos_iff {d ν : ℂ} (hν : ν ≠ 0) :
    0 < (d / ν).im ↔ 0 < (d * (starRingEnd ℂ) ν).im := by
  have hn : 0 < normSq ν := normSq_pos.2 hν
  rw [div_im]
  simp only [mul_im, conj_re, conj_im]
  constructor
  · intro h
    have : 0 < (d.im * ν.re - d.re * ν.im) / normSq ν := by
      rw [sub_div]; linarith
    have := (div_pos_iff_of_pos_right hn).1 this
    linarith
  · intro h
    have : 0 < (d.im * ν.re - d.re * ν.im) / normSq ν := div_pos (by linarith) hn
    rw [sub_div] at this; linarith

lemma mem_hullVertices_of_isHV {X : Finset Plane} {x : Plane} (hx : x ∈ X)
    (h : toC x ∈ extremePoints ℝ (convexHull ℝ ((cVerts X : Finset ℂ) : Set ℂ))) :
    x ∈ hullVertices X := by
  refine Finset.mem_filter.2 ⟨hx, ?_⟩
  have e : toC.symm '' convexHull ℝ (toC '' (X : Set Plane)) =
      convexHull ℝ (toC.symm '' (toC '' (X : Set Plane))) :=
    LinearMap.image_convexHull toC.symm.toLinearEquiv.toLinearMap _
  have h1 : toC.symm (toC x) ∈ toC.symm '' extremePoints ℝ
      (convexHull ℝ (toC '' (X : Set Plane))) := ⟨toC x, by
        rw [cVerts, Finset.coe_image] at h; exact h, rfl⟩
  rw [image_extremePoints, e, Set.image_image] at h1
  simpa using h1

theorem cUnitEdges_fan {n : ℕ} (hn : 2 ≤ n) (hfm : numOptimalClasses n < ⊤) {X : Finset Plane}
    (hX : IsOptimal n X) : FanCondition (cVerts X) (cUnitEdges X) := by
  intro y hy hext ν hν
  by_contra hno
  push_neg at hno
  have hyX : toC.symm y ∈ X := mem_cVerts.1 hy
  set x := toC.symm y with hxdef
  have hyx : toC x = y := by simp [hxdef]
  have hxH : x ∉ hullVertices X := fun h => hext (hyx ▸ isHV_toC h)
  set w : Plane := toC.symm (I * ν)
  have hw : w ≠ 0 := by
    simp only [w, ne_eq, LinearIsometryEquiv.map_eq_zero_iff, mul_eq_zero, I_ne_zero, false_or]
    exact hν
  have key : ∀ q ∈ X, dist x q = 1 → 0 ≤ inner ℝ (x - q) w := by
    intro q hq hd
    have hE : s(y, toC q) ∈ cUnitEdges X := by
      rw [cUnitEdges, mem_unitPairs]
      refine ⟨hy, Finset.mem_image_of_mem _ hq, ?_⟩
      rw [← hyx, dist_toC]; exact hd
    have h1 := hno (toC q) hE
    have h2 : ¬ 0 < ((toC q - y) * (starRingEnd ℂ) ν).im := fun h =>
      (not_lt.2 h1) ((div_im_pos_iff hν).2 h)
    have h3 : inner ℝ (q - x) w = inner ℝ (toC q - y) (I * ν) := by
      rw [← toC.inner_map_map, map_sub, hyx]; simp [w]
    rw [inner_I_mul_eq] at h3
    rw [← neg_sub, inner_neg_left]
    linarith [not_lt.1 h2]
  obtain ⟨q, hq, hd, hpos⟩ := hX.2.1.fan x hyX hxH w hw
  have hneg := key q hq hd
  rw [← neg_sub, inner_neg_left] at hneg
  linarith

lemma FanCondition.mono {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : FanCondition V E)
    (hEE : E ⊆ E') : FanCondition V E' := by
  intro y hy hext ν hν
  obtain ⟨y', h1, h2⟩ := h y hy hext ν hν
  exact ⟨y', hEE h1, h2⟩

theorem augEdges_fan {n : ℕ} (hn : 2 ≤ n) (hfm : numOptimalClasses n < ⊤) {X : Finset Plane}
    (hX : IsOptimal n X) : FanCondition (cVerts X) (augEdges X) :=
  (cUnitEdges_fan hn hfm hX).mono Finset.subset_union_left

theorem contactFace_convex :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ contactFaces X, Convex ℝ F := by
  filter_upwards [eventually_ge_atTop 2] with n hn hfm X hX F hF
  exact boundedFace_convex (cUnitEdges_isPlaneGraph hX.1.2) (cUnitEdges_fan hn hfm hX) hF.1 hF.2

theorem augFace_convex :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ augFaces X, Convex ℝ F := by
  filter_upwards [augEdges_isPlaneGraph, eventually_ge_atTop 2] with n hP hn hfm X hX F hF
  exact boundedFace_convex (hP hfm X hX) (augEdges_fan hn hfm hX) hF.1 hF.2

lemma toC_eq (x : Plane) : toC x = (x 0 : ℂ) + (x 1 : ℂ) * I := by
  simp [toC, Complex.orthonormalBasisOneI]

lemma im_wc_toC (v w y : Plane) :
    (wc (toC v) (toC w) (toC y)).im = det2 (w - v) (y - v) / normSq (toC w - toC v) := by
  rw [wc, div_im, toC_eq, toC_eq, toC_eq]
  simp [det2, normSq_apply]
  ring

lemma wc_im_swap (a b c : ℂ) : (wc b a c).im = -(wc a b c).im := by
  by_cases h : a = b
  · subst h; simp [wc]
  have h1 : a - b ≠ 0 := sub_ne_zero.2 h
  have h2 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have : wc b a c = 1 - wc a b c := by
    simp only [wc]; field_simp; ring
  rw [this, sub_im, one_im, zero_sub]

lemma not_interior_of_line {S : Finset ℂ} {a b : ℂ} (hab : a ≠ b)
    (h : ∀ c ∈ S, (wc a b c).im = 0) : ¬ (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
  intro hne
  obtain ⟨c, hc, hc0⟩ := exists_off_line isOpen_interior hne hab
  have hsub : convexHull ℝ (S : Set ℂ) ⊆ {z | (wc a b z).im = 0} := by
    refine convexHull_min (fun z hz => h z hz) ?_
    intro x hx y hy s t hs ht hst
    have hx' : (wc a b x).im = 0 := hx
    have hy' : (wc a b y).im = 0 := hy
    show (wc a b (s • x + t • y)).im = 0
    rw [wc_combo x y s t hst, add_im, im_ofReal_mul, im_ofReal_mul, hx', hy']
    ring
  exact hc0 (hsub (interior_subset hc))

lemma three_le_card_of_interior {S : Finset ℂ}
    (hne : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) : 3 ≤ S.card := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨a, b, hab, hS⟩ : ∃ a b : ℂ, a ≠ b ∧ ∀ c ∈ S, c = a ∨ c = b := by
    interval_cases h : S.card
    · rw [Finset.card_eq_zero] at h; exact ⟨0, 1, zero_ne_one, by simp [h]⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h; exact ⟨a, a + 1, by simp, by simp⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h; exact ⟨a, b, hab, by simp⟩
  refine not_interior_of_line hab (fun c hc => ?_) hne
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  rcases hS c hc with h | h <;> rw [h]
  · simp [wc]
  · simp [wc, div_self hne]

lemma cVerts_image_symm (S : Finset ℂ) : cVerts (S.image toC.symm) = S := by
  rw [cVerts, Finset.image_image]
  simp [Function.comp_def]

theorem card_cSides {S : Finset ℂ}
    (hext : ∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) : (cSides S).card = S.card := by
  set P := S.image toC.symm with hPdef
  have hcP : cVerts P = S := cVerts_image_symm S
  have hPcard : P.card = S.card := Finset.card_image_of_injective _ toC.symm.injective
  have hmemP : ∀ v, v ∈ P ↔ toC v ∈ S := by
    intro v
    rw [hPdef, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro h; exact ⟨toC v, h, by simp⟩
  have hhv : hullVertices P = P := by
    apply Finset.filter_true_of_mem
    intro x hx
    have := mem_hullVertices_of_isHV hx (by rw [hcP]; exact hext _ ((hmemP x).1 hx))
    exact (Finset.mem_filter.1 this).2
  have h3 : 3 ≤ (hullVertices P).card := by
    rw [hhv, hPcard]; exact three_le_card_of_interior hint
  have hside : ∀ v w : Plane, IsCcwHullSide P v w ↔ IsCSide S (toC v) (toC w) := by
    intro v w
    unfold IsCcwHullSide IsCSide
    rw [hhv, hmemP, hmemP]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hn : 0 < normSq (toC w - toC v) :=
        normSq_pos.2 (sub_ne_zero.2 (fun h => h3 (toC.injective h).symm))
      refine ⟨h1, h2, fun h => h3 (toC.injective h), fun c hc => ?_⟩
      have hc' : toC.symm c ∈ P := (hmemP _).2 (by simpa using hc)
      have := im_wc_toC v w (toC.symm c)
      rw [LinearIsometryEquiv.apply_symm_apply] at this
      rw [this]
      exact div_nonneg (h4 _ hc') hn.le
    · rintro ⟨h1, h2, h3, h4⟩
      have hn : 0 < normSq (toC w - toC v) := normSq_pos.2 (sub_ne_zero.2 (Ne.symm h3))
      refine ⟨h1, h2, fun h => h3 (by rw [h]), fun y hy => ?_⟩
      have := h4 _ ((hmemP y).1 hy)
      rw [im_wc_toC] at this
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))
  set OS := (S ×ˢ S).filter (fun p => IsCSide S p.1 p.2) with hOS
  have h1 : OS.card = (ccwHullSides P).card := by
    symm
    refine Finset.card_bij (fun p _ => (toC p.1, toC p.2)) ?_ ?_ ?_
    · intro p hp
      have := (hside _ _).1 (mem_ccwHullSides.1 hp)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨this.1, this.2.1⟩, this⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (toC.injective h.1) (toC.injective h.2)
    · intro q hq
      have hq' := (Finset.mem_filter.1 hq).2
      refine ⟨(toC.symm q.1, toC.symm q.2), mem_ccwHullSides.2 ((hside _ _).2 (by simpa using hq')),
        by simp⟩
  have h2 : (cSides S).card = OS.card := by
    apply Finset.card_image_of_injOn
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    have hs : IsCSide S a b := (Finset.mem_filter.1 hab).2
    have hs' : IsCSide S a' b' := (Finset.mem_filter.1 hab').2
    rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext e1 e2
    · exfalso
      change a = b' at e1
      change b = a' at e2
      subst e1 e2
      refine not_interior_of_line hs.2.2.1 (fun c hc => ?_) hint
      have f1 := hs.2.2.2 c hc
      have f2 := hs'.2.2.2 c hc
      rw [wc_im_swap] at f2
      linarith
  rw [h2, h1, card_ccwHullSides h3, hhv, hPcard]

theorem contactFace_polygon :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ contactFaces X, ∃ S : Finset ℂ, S ⊆ cVerts X ∧ 3 ≤ S.card ∧
        (∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
        F = interior (convexHull ℝ (S : Set ℂ)) ∧ bdryEdges (cUnitEdges X) F = cSides S ∧
        faceSize X F = S.card := by
  filter_upwards [eventually_ge_atTop 2] with n hn hfm X hX F hF
  obtain ⟨S, hSV, hext, hFint, hbd⟩ :=
    boundedFace_polygon (cUnitEdges_isPlaneGraph hX.1.2) (cUnitEdges_fan hn hfm hX) hF.1 hF.2
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF.1
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := hFint ▸ hFne
  refine ⟨S, hSV, three_le_card_of_interior hint, hext, hFint, hbd, ?_⟩
  rw [faceSize, hbd, card_cSides hext hint]

theorem augFace_polygon :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ augFaces X, ∃ S : Finset ℂ, S ⊆ cVerts X ∧ 3 ≤ S.card ∧
        (∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
        F = interior (convexHull ℝ (S : Set ℂ)) ∧ bdryEdges (augEdges X) F = cSides S ∧
        (bdryEdges (augEdges X) F).card = S.card := by
  filter_upwards [augEdges_isPlaneGraph, eventually_ge_atTop 2] with n hP hn hfm X hX F hF
  obtain ⟨S, hSV, hext, hFint, hbd⟩ :=
    boundedFace_polygon (hP hfm X hX) (augEdges_fan hn hfm hX) hF.1 hF.2
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF.1
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := hFint ▸ hFne
  refine ⟨S, hSV, three_le_card_of_interior hint, hext, hFint, hbd, ?_⟩
  rw [hbd, card_cSides hext hint]

lemma isCSide_of_ccw {X : Finset Plane} {v w : Plane} (hs : IsCcwHullSide X v w) :
    IsCSide (cVerts X) (toC v) (toC w) := by
  have hvX := mem_of_mem_hullVertices hs.1
  have hwX := mem_of_mem_hullVertices hs.2.1
  have hn : 0 < normSq (toC w - toC v) :=
    normSq_pos.2 (sub_ne_zero.2 (fun h => hs.2.2.1 (toC.injective h).symm))
  refine ⟨Finset.mem_image_of_mem _ hvX, Finset.mem_image_of_mem _ hwX,
    fun h => hs.2.2.1 (toC.injective h), fun c hc => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
  rw [im_wc_toC]
  exact div_nonneg (hs.2.2.2 y hy) hn.le

lemma drawing_mono {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : E ⊆ E') :
    drawing V E ⊆ drawing V E' := by
  rintro z (hz | hz)
  · exact Or.inl hz
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    exact Or.inr (Set.mem_iUnion₂.2 ⟨e, h he, hze⟩)

lemma not_mem_hullSide_of_interior {X : Finset Plane} {e : Sym2 ℂ} (he : e ∈ hullSideEdges X)
    {z : ℂ} (hz : z ∈ interior (convexHull ℝ ((cVerts X : Finset ℂ) : Set ℂ))) :
    z ∉ edgeSeg e := by
  obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases he
  intro hze
  rw [edgeSeg_mk] at hze
  have h1 := side_pos (isCSide_of_ccw hs) hz
  rw [wc_im_of_mem_segment hze] at h1
  exact lt_irrefl _ h1

theorem contactFaces_subset_augFaces :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      contactFaces X ⊆ augFaces X := by
  filter_upwards with n _ X hX F hF
  have hP := cUnitEdges_isPlaneGraph hX.1.2
  have hFint : F ⊆ interior (convexHull ℝ ((cVerts X : Finset ℂ) : Set ℂ)) :=
    interior_maximal (boundedFace_subset_hull hP hF.1 hF.2) (isOpen_face hF.1)
  have hFaug : F ⊆ (drawing (cVerts X) (augEdges X))ᶜ := by
    intro z hz hzD
    rcases hzD with h | h
    · exact face_subset_compl hF.1 hz (Or.inl h)
    · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 h
      rcases Finset.mem_union.1 he with he | he
      · exact face_subset_compl hF.1 hz (Or.inr (Set.mem_iUnion₂.2 ⟨e, he, hze⟩))
      · exact not_mem_hullSide_of_interior he (hFint hz) hze
  obtain ⟨z0, hz0, hFeq⟩ := mem_faces_iff.1 hF.1
  have hz0F : z0 ∈ F := hFeq ▸ mem_connectedComponentIn hz0
  set G := connectedComponentIn (drawing (cVerts X) (augEdges X))ᶜ z0 with hGdef
  have hG : G ∈ faces (cVerts X) (augEdges X) := mem_faces_iff.2 ⟨z0, hFaug hz0F, rfl⟩
  have hpc : IsPreconnected F := hFeq ▸ isPreconnected_connectedComponentIn
  have hFG : F ⊆ G := hpc.subset_connectedComponentIn hz0F hFaug
  have hGF : G ⊆ F := subset_face hF.1 isPreconnected_connectedComponentIn
    (fun z hz hzD => connectedComponentIn_subset _ _ hz (drawing_mono Finset.subset_union_left hzD))
    (mem_connectedComponentIn (hFaug hz0F)) hz0F
  have hFG' : F = G := hFG.antisymm hGF
  exact ⟨hFG' ▸ hG, hF.2⟩

theorem augFace_cases :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ augFaces X, F ∈ contactFaces X ∨
        ∃ p ∈ ccwHullSides X, 1 < dist p.1 p.2 ∧ IsCap X p.1 p.2 F := by
  filter_upwards with n _ X hX F hF
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnot, hnocap⟩ := hcon
  apply hnot
  obtain ⟨z0, hz0, hFeq⟩ := mem_faces_iff.1 hF.1
  have hz0F : z0 ∈ F := hFeq ▸ mem_connectedComponentIn hz0
  have hFc : F ⊆ (drawing (cVerts X) (cUnitEdges X))ᶜ := fun z hz hzD =>
    face_subset_compl hF.1 hz (drawing_mono Finset.subset_union_left hzD)
  set G := connectedComponentIn (drawing (cVerts X) (cUnitEdges X))ᶜ z0 with hGdef
  have hG : G ∈ faces (cVerts X) (cUnitEdges X) := mem_faces_iff.2 ⟨z0, hFc hz0F, rfl⟩
  have hpc : IsPreconnected F := hFeq ▸ isPreconnected_connectedComponentIn
  have hFG : F ⊆ G := hpc.subset_connectedComponentIn hz0F hFc
  have hfr : ∀ z ∈ G, z ∈ closure F → z ∈ F := by
    intro z hzG hzcl
    by_contra hzF
    have hzD := closure_face_diff hF.1 hzcl hzF
    have hzC : z ∉ drawing (cVerts X) (cUnitEdges X) := connectedComponentIn_subset _ _ hzG
    rcases hzD with h | h
    · exact hzC (Or.inl h)
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 h
    rcases Finset.mem_union.1 he with he' | he'
    · exact hzC (Or.inr (Set.mem_iUnion₂.2 ⟨e, he', hze⟩))
    obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases he'
    have hvX := mem_of_mem_hullVertices hs.1
    have hwX := mem_of_mem_hullVertices hs.2.1
    have hd1 : 1 ≤ dist v w := hX.1.2 v hvX w hwX hs.2.2.1
    have hdne : dist v w ≠ 1 := by
      intro h1
      refine hzC (Or.inr (Set.mem_iUnion₂.2 ⟨s(toC v, toC w), ?_, hze⟩))
      rw [cUnitEdges, mem_unitPairs]
      exact ⟨Finset.mem_image_of_mem _ hvX, Finset.mem_image_of_mem _ hwX,
        by rw [dist_toC]; exact h1⟩
    refine hnocap (v, w) (mem_ccwHullSides.2 hs) (lt_of_le_of_ne hd1 (Ne.symm hdne)) ⟨hF, ?_⟩
    refine Finset.mem_filter.2 ⟨he, z, ?_, hzcl⟩
    rw [edgeOpenSeg_mk]
    rw [edgeSeg_mk] at hze
    exact mem_openSegment_of_ne' hze
      (fun h => hzC (Or.inl (h ▸ Finset.mem_image_of_mem _ hvX)))
      (fun h => hzC (Or.inl (h ▸ Finset.mem_image_of_mem _ hwX)))
  have hGF : G ⊆ F := by
    refine IsPreconnected.subset_left_of_subset_union (isOpen_face hF.1) isClosed_closure.isOpen_compl
      (Disjoint.mono_left subset_closure disjoint_compl_right) ?_
      ⟨z0, mem_connectedComponentIn (hFc hz0F), hz0F⟩ isPreconnected_connectedComponentIn
    intro z hz
    by_cases h : z ∈ closure F
    · exact Or.inl (hfr z hz h)
    · exact Or.inr h
  have hFG' : F = G := hFG.antisymm hGF
  exact ⟨hFG' ▸ hG, hF.2⟩

end Erdos99

end

end ContactFan

section PolygonCycle

open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology

noncomputable section

open Classical

namespace Erdos99

namespace PolyCycle

def tcr (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

def tdot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

lemma wc_im_eq (a b z : ℂ) : (wc a b z).im = tcr (b - a) (z - a) / normSq (b - a) := by
  simp only [wc, div_im, tcr, sub_re, sub_im]; ring

lemma tdot_sq_add_tcr_sq (Y V : ℂ) : tdot Y V ^ 2 + tcr Y V ^ 2 = normSq Y * normSq V := by
  simp only [tdot, tcr, normSq_apply]; ring

def pang (y1 y2 : ℝ) : ℝ := -y1 / (|y1| + y2)

lemma pang_lt {y1 y2 z1 z2 : ℝ} (hy2 : 0 ≤ y2) (hz2 : 0 ≤ z2) (hy : y1 ≠ 0 ∨ y2 ≠ 0)
    (hz : z1 ≠ 0 ∨ z2 ≠ 0) (h : y2 * z1 < y1 * z2) : pang y1 y2 < pang z1 z2 := by
  have hpy : 0 < |y1| + y2 := by
    rcases hy with h | h
    · have := abs_pos.2 h; linarith
    · have : 0 < y2 := lt_of_le_of_ne hy2 (Ne.symm h); positivity
  have hpz : 0 < |z1| + z2 := by
    rcases hz with h | h
    · have := abs_pos.2 h; linarith
    · have : 0 < z2 := lt_of_le_of_ne hz2 (Ne.symm h); positivity
  unfold pang
  rw [div_lt_div_iff₀ hpy hpz]
  rcases le_or_gt 0 y1 with h1 | h1 <;> rcases le_or_gt 0 z1 with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]; nlinarith
  · rw [abs_of_nonneg h1] at hpy ⊢
    rw [abs_of_neg h2]
    nlinarith [mul_pos (neg_pos.2 h2) hpy, mul_nonneg h1 hz2]
  · nlinarith [mul_nonneg (neg_nonneg.2 h1.le) hz2, mul_nonneg hy2 h2]
  · rw [abs_of_neg h1, abs_of_neg h2]; nlinarith

lemma no_cycle_halfplane {V : ℂ} (hV : V ≠ 0) {A : ℕ → ℂ} {m : ℕ} (hm : 0 < m)
    (hper : A m = A 0) (hturn : ∀ i < m, 0 < tcr (A i) (A (i + 1)))
    (hT : ∀ i ≤ m, A i ≠ 0 ∧ tcr (A i) V ≤ 0) : False := by
  set f : ℕ → ℝ := fun i => pang (tdot (A i) V) (-tcr (A i) V) with hf
  have hnz : ∀ i ≤ m, tdot (A i) V ≠ 0 ∨ -tcr (A i) V ≠ 0 := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    have h := tdot_sq_add_tcr_sq (A i) V
    rw [hcon.1, neg_eq_zero.1 hcon.2] at h
    have hV' : normSq V ≠ 0 := by rwa [Ne, normSq_eq_zero]
    have : normSq (A i) = 0 := by
      have : normSq (A i) * normSq V = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hV'
    exact (hT i hi).1 (normSq_eq_zero.1 this)
  have hstep : ∀ i < m, f i < f (i + 1) := by
    intro i hi
    refine pang_lt (neg_nonneg.2 (hT i hi.le).2) (neg_nonneg.2 (hT (i + 1) hi).2) (hnz i hi.le)
      (hnz (i + 1) hi) ?_
    have hV' : 0 < normSq V := normSq_pos.2 hV
    have e : tdot (A i) V * -tcr (A (i + 1)) V - -tcr (A i) V * tdot (A (i + 1)) V =
        tcr (A i) (A (i + 1)) * normSq V := by
      simp only [tdot, tcr, normSq_apply]; ring
    nlinarith [hturn i hi]
  have hmono : ∀ j, 0 < j → j ≤ m → f 0 < f j := by
    intro j hj hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hstep 0 hm
      · exact (ih hj0 (by omega)).trans (hstep j (by omega))
  have := hmono m hm le_rfl
  rw [hf] at this
  simp only [hper] at this
  exact lt_irrefl _ this

lemma tdot_pos_of_collinear {W U U' : ℂ} (h1 : 0 < tcr W U) (h2 : 0 < tcr W U')
    (h0 : tcr U U' = 0) : 0 < tdot U U' := by
  have e : tcr W U' * normSq U = tdot U U' * tcr W U + tcr U U' * tdot W U := by
    simp only [tdot, tcr, normSq_apply]; ring
  rw [h0, zero_mul, add_zero] at e
  have hU : U ≠ 0 := by rintro rfl; simp [tcr] at h1
  have := normSq_pos.2 hU
  by_contra hneg
  push_neg at hneg
  nlinarith [mul_pos h2 this]

section Polygon

variable {S : Finset ℂ} (hext : ∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
  {c : ℂ} (hc : c ∈ interior (convexHull ℝ (S : Set ℂ)))

include hext

lemma extreme_eq {x p q : ℂ} (hx : x ∈ S) (hp : p ∈ convexHull ℝ (S : Set ℂ))
    (hq : q ∈ convexHull ℝ (S : Set ℂ)) (h : x ∈ openSegment ℝ p q) : p = x ∧ q = x :=
  (mem_extremePoints.1 (hext x hx)).2 p hp q hq h

include hc

lemma center_ne {x : ℂ} (hx : x ∈ S) : x ≠ c := by
  rintro rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hc
  have h1 : x + ((ε / 2 : ℝ) : ℂ) ∈ convexHull ℝ (S : Set ℂ) := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; linarith))
  have h2 : x - ((ε / 2 : ℝ) : ℂ) ∈ convexHull ℝ (S : Set ℂ) := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith))
  have hseg : x ∈ openSegment ℝ (x - ((ε / 2 : ℝ) : ℂ)) (x + ((ε / 2 : ℝ) : ℂ)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      simp only [Complex.real_smul]; push_cast; ring⟩
  have := (extreme_eq hext hx h2 h1 hseg).1
  have h3 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination -this
  have : (ε / 2 : ℝ) = 0 := by exact_mod_cast h3
  linarith

omit hext in

lemma tcr_pos_of_side {a b : ℂ} (hs : IsCSide S a b) : 0 < tcr (a - c) (b - c) := by
  have h := side_pos hs hc
  rw [wc_im_eq] at h
  have hn : 0 < normSq (b - a) := normSq_pos.2 (sub_ne_zero.2 hs.2.2.1.symm)
  have h' : 0 < tcr (b - a) (c - a) := by
    by_contra hneg; push_neg at hneg
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hneg hn.le))
  have e : tcr (b - a) (c - a) = tcr (a - c) (b - c) := by
    simp only [tcr, sub_re, sub_im]; ring
  linarith

lemma not_mem_cone {a b x : ℂ} (hs : IsCSide S a b) (hx : x ∈ S)
    (h1 : 0 < tcr (a - c) (x - c)) (h2 : 0 < tcr (x - c) (b - c)) : False := by
  set A := a - c
  set B := b - c
  set X := x - c
  have hAB := tcr_pos_of_side hc hs
  set l := tcr X B / tcr A B with hl
  set μ := tcr A X / tcr A B with hμ
  have hl0 : 0 < l := div_pos h2 hAB
  have hμ0 : 0 < μ := div_pos h1 hAB
  have key : X * (tcr A B : ℂ) = (tcr X B : ℂ) * A + (tcr A X : ℂ) * B := by
    apply Complex.ext <;>
    simp only [tcr, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im] <;> ring
  have hABne : (tcr A B : ℂ) ≠ 0 := by exact_mod_cast hAB.ne'
  have hX : X = (l : ℂ) * A + (μ : ℂ) * B := by
    rw [hl, hμ]; push_cast
    field_simp
    linear_combination key

  have hleft := hs.2.2.2 x hx
  rw [wc_im_eq] at hleft
  have hn : 0 < normSq (b - a) := normSq_pos.2 (sub_ne_zero.2 hs.2.2.1.symm)
  have hcr : 0 ≤ tcr (b - a) (x - a) := by
    by_contra hneg; push_neg at hneg
    exact absurd hleft (not_le.2 (div_neg_of_neg_of_pos hneg hn))
  have e1 : b - a = B - A := by simp [A, B]
  have e2 : x - a = X - A := by simp [A, X]
  have hsum : l + μ ≤ 1 := by
    rw [e1, e2, hX] at hcr
    have : tcr (B - A) ((l : ℂ) * A + (μ : ℂ) * B - A) = (1 - l - μ) * tcr A B := by
      simp only [tcr, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      ring
    rw [this] at hcr
    by_contra hlt; push_neg at hlt
    nlinarith
  have hl1 : l < 1 := by linarith

  set y := c + ((μ / (1 - l) : ℝ) : ℂ) * B with hy
  have hyK : y ∈ convexHull ℝ (S : Set ℂ) := by
    have hcK : c ∈ convexHull ℝ (S : Set ℂ) := interior_subset hc
    have hbK : b ∈ convexHull ℝ (S : Set ℂ) := subset_convexHull ℝ _ hs.2.1
    have ht0 : 0 ≤ μ / (1 - l) := div_nonneg hμ0.le (by linarith)
    have ht1 : μ / (1 - l) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have := (convex_convexHull ℝ (S : Set ℂ)) hcK hbK (sub_nonneg.2 ht1) ht0 (by ring)
    convert this using 1
    simp only [hy, B, Complex.real_smul]; push_cast; ring
  have haK : a ∈ convexHull ℝ (S : Set ℂ) := subset_convexHull ℝ _ hs.1
  have hseg : x ∈ openSegment ℝ a y := by
    refine ⟨l, 1 - l, hl0, by linarith, by ring, ?_⟩
    have hx' : x = c + X := by simp [X]
    rw [hx', hX]
    simp only [hy, A, Complex.real_smul]
    have : ((1 - l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (1 - l) ≠ 0 by linarith)
    push_cast at this ⊢
    field_simp
    ring
  have hax := (extreme_eq hext hx haK hyK hseg).1
  have : tcr A X = 0 := by simp only [A, X, hax, tcr]; ring
  linarith

lemma eq_of_same_ray {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (h0 : tcr (x - c) (y - c) = 0)
    (hd : 0 < tdot (x - c) (y - c)) : x = y := by
  set X := x - c
  set Y := y - c
  have hYne : Y ≠ 0 := sub_ne_zero.2 (center_ne hext hc hy)
  have hY : 0 < normSq Y := normSq_pos.2 hYne
  set t := tdot X Y / normSq Y with ht
  have ht0 : 0 < t := div_pos hd hY
  have h0' : X.re * Y.im - X.im * Y.re = 0 := h0
  have key : X * (normSq Y : ℂ) = (tdot X Y : ℂ) * Y := by
    apply Complex.ext
    · simp only [tdot, normSq_apply, mul_re, ofReal_re, ofReal_im]
      linear_combination Y.im * h0'
    · simp only [tdot, normSq_apply, mul_im, ofReal_re, ofReal_im]
      linear_combination (-Y.re) * h0'
  have hYc : (normSq Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hXt : X = (t : ℂ) * Y := by
    rw [ht]; push_cast
    field_simp
    linear_combination key
  have hcK : c ∈ convexHull ℝ (S : Set ℂ) := interior_subset hc
  have hxK : x ∈ convexHull ℝ (S : Set ℂ) := subset_convexHull ℝ _ hx
  have hyK : y ∈ convexHull ℝ (S : Set ℂ) := subset_convexHull ℝ _ hy
  have hxe : x = c + (t : ℂ) * (y - c) := by rw [← hXt]; simp [X]
  rcases lt_trichotomy t 1 with hlt | heq | hgt
  ·
    have hseg : x ∈ openSegment ℝ c y := by
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      rw [hxe]; simp only [Complex.real_smul]; push_cast; ring
    exact absurd (extreme_eq hext hx hcK hyK hseg).1 (center_ne hext hc hx).symm
  · rw [hxe, heq]; simp
  ·
    have hseg : y ∈ openSegment ℝ c x := by
      refine ⟨1 - 1 / t, 1 / t, by rw [sub_pos, div_lt_one ht0]; exact hgt, by positivity,
        by ring, ?_⟩
      rw [hxe]; simp only [Complex.real_smul]
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      push_cast
      field_simp
      ring
    exact absurd (extreme_eq hext hy hcK hxK hseg).1 (center_ne hext hc hy).symm

lemma side_succ_unique {a b b' : ℂ} (hs : IsCSide S a b) (hs' : IsCSide S a b') : b = b' := by
  have h1 := tcr_pos_of_side hc hs
  have h2 := tcr_pos_of_side hc hs'
  rcases lt_trichotomy (tcr (b - c) (b' - c)) 0 with hlt | heq | hgt
  · exact (not_mem_cone hext hc hs hs'.2.1 h2 (by
      have : tcr (b' - c) (b - c) = -tcr (b - c) (b' - c) := by simp only [tcr]; ring
      linarith)).elim
  · exact eq_of_same_ray hext hc hs.2.1 hs'.2.1 heq (tdot_pos_of_collinear h1 h2 heq)
  · exact (not_mem_cone hext hc hs' hs.2.1 h1 hgt).elim

lemma side_pred_unique {a a' b : ℂ} (hs : IsCSide S a b) (hs' : IsCSide S a' b) : a = a' := by
  have h1 := tcr_pos_of_side hc hs
  have h2 := tcr_pos_of_side hc hs'
  rcases lt_trichotomy (tcr (a - c) (a' - c)) 0 with hlt | heq | hgt
  · exact (not_mem_cone hext hc hs' hs.1 (by
      have : tcr (a' - c) (a - c) = -tcr (a - c) (a' - c) := by simp only [tcr]; ring
      linarith) h1).elim
  · have k1 : 0 < tcr (-(b - c)) (a - c) := by
      have : tcr (-(b - c)) (a - c) = tcr (a - c) (b - c) := by simp only [tcr, neg_re, neg_im]; ring
      linarith
    have k2 : 0 < tcr (-(b - c)) (a' - c) := by
      have : tcr (-(b - c)) (a' - c) = tcr (a' - c) (b - c) := by
        simp only [tcr, neg_re, neg_im]; ring
      linarith
    exact eq_of_same_ray hext hc hs.1 hs'.1 heq (tdot_pos_of_collinear k1 k2 heq)
  · exact (not_mem_cone hext hc hs hs'.1 hgt h2).elim

end Polygon

section Cycle

variable {S : Finset ℂ} (hext : ∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
  (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)

include hext hint

lemma exists_side {a : ℂ} (ha : a ∈ S) : ∃ b, IsCSide S a b := by
  obtain ⟨c, hc⟩ := hint
  set OS := (S ×ˢ S).filter (fun p => IsCSide S p.1 p.2) with hOS
  have h1 : (cSides S).card = S.card := card_cSides hext ⟨c, hc⟩
  have h2 : S.card ≤ OS.card := by
    rw [← h1]; exact Finset.card_image_le
  have h3 : (OS.image Prod.fst).card = OS.card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq (h : p1 = q1)
    have hp' : IsCSide S p1 p2 := (Finset.mem_filter.1 hp).2
    have hq' : IsCSide S q1 q2 := (Finset.mem_filter.1 hq).2
    subst h
    rw [side_succ_unique hext hc hp' hq']
  have hsub : OS.image Prod.fst ⊆ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hp).2.1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact h2)
  rw [← heq] at ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
  exact ⟨p.2, (Finset.mem_filter.1 hp).2⟩

omit hext hint in

def nxt (S : Finset ℂ) (a : ℂ) : ℂ := if h : ∃ b, IsCSide S a b then h.choose else a

lemma nxt_side {a : ℂ} (ha : a ∈ S) : IsCSide S a (nxt S a) := by
  have h := exists_side hext hint ha
  rw [nxt, dif_pos h]; exact h.choose_spec

lemma nxt_mem {a : ℂ} (ha : a ∈ S) : nxt S a ∈ S := (nxt_side hext hint ha).2.1

lemma iterate_nxt_mem {a : ℂ} (ha : a ∈ S) (i : ℕ) : (nxt S)^[i] a ∈ S := by
  induction i with
  | zero => exact ha
  | succ i ih => rw [Function.iterate_succ_apply']; exact nxt_mem hext hint ih

lemma nxt_injOn {a a' : ℂ} (ha : a ∈ S) (ha' : a' ∈ S) (h : nxt S a = nxt S a') : a = a' := by
  obtain ⟨c, hc⟩ := hint
  have h1 := nxt_side hext ⟨c, hc⟩ ha
  have h2 := nxt_side hext ⟨c, hc⟩ ha'
  rw [← h] at h2
  exact side_pred_unique hext hc h1 h2

lemma iterate_nxt_cancel {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) (i : ℕ)
    (h : (nxt S)^[i] p = (nxt S)^[i] q) : p = q := by
  induction i generalizing p q with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact nxt_injOn hext hint hp hq (ih (nxt_mem hext hint hp) (nxt_mem hext hint hq) h)

lemma exists_return {a : ℂ} (ha : a ∈ S) : ∃ m, 0 < m ∧ (nxt S)^[m] a = a := by
  obtain ⟨i, hi, j, hj, hij, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (f := fun i => (nxt S)^[i] a)
    (by simp) (fun i _ => iterate_nxt_mem hext hint ha i)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    have e : j = i + (j - i) := by omega
    rw [e, Function.iterate_add_apply] at h
    exact (iterate_nxt_cancel hext hint ha (iterate_nxt_mem hext hint ha _) i h).symm
  · refine ⟨i - j, by omega, ?_⟩
    have e : i = j + (i - j) := by omega
    rw [e, Function.iterate_add_apply] at h
    exact iterate_nxt_cancel hext hint (iterate_nxt_mem hext hint ha _) ha j h

lemma orbit_covers {a0 : ℂ} (ha0 : a0 ∈ S) {m : ℕ} (hm : 0 < m) (hret : (nxt S)^[m] a0 = a0)
    {x : ℂ} (hx : x ∈ S) : ∃ i < m, (nxt S)^[i] a0 = x := by
  obtain ⟨c, hc⟩ := hint
  by_contra hcon
  push_neg at hcon
  have hper : ∀ i, (nxt S)^[i + m] a0 = (nxt S)^[i] a0 := by
    intro i; rw [Function.iterate_add_apply, hret]
  have hne : ∀ i, (nxt S)^[i] a0 ≠ x := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_ge i m with hi | hi
      · exact hcon i hi
      · have e : i = (i - m) + m := by omega
        rw [e, hper]; exact ih _ (by omega)
  set A : ℕ → ℂ := fun i => (nxt S)^[i] a0 - c with hA
  have hmem : ∀ i, (nxt S)^[i] a0 ∈ S := iterate_nxt_mem hext ⟨c, hc⟩ ha0
  have hturn : ∀ i, 0 < tcr (A i) (A (i + 1)) := by
    intro i
    simp only [hA, Function.iterate_succ_apply']
    exact tcr_pos_of_side hc (nxt_side hext ⟨c, hc⟩ (hmem i))
  have hA0 : ∀ i, A i ≠ 0 := fun i => sub_ne_zero.2 (center_ne hext hc (hmem i))
  have hX0 : x - c ≠ 0 := sub_ne_zero.2 (center_ne hext hc hx)
  have hAper : A m = A 0 := by simp only [hA, hret, Function.iterate_zero, id]

  have hstep : ∀ i, 0 < tcr (A i) (x - c) → 0 < tcr (A (i + 1)) (x - c) := by
    intro i h1
    have hs := nxt_side hext ⟨c, hc⟩ (hmem i)
    have hAB := tcr_pos_of_side hc hs
    have e1 : A (i + 1) = nxt S ((nxt S)^[i] a0) - c := by
      simp only [hA, Function.iterate_succ_apply']
    rw [e1]
    rcases lt_trichotomy (tcr (nxt S ((nxt S)^[i] a0) - c) (x - c)) 0 with hlt | heq | hgt
    · exact (not_mem_cone hext hc hs hx h1 (by
        have : tcr (x - c) (nxt S ((nxt S)^[i] a0) - c) =
            -tcr (nxt S ((nxt S)^[i] a0) - c) (x - c) := by simp only [tcr]; ring
        linarith)).elim
    · have hd := tdot_pos_of_collinear hAB h1 heq
      have := eq_of_same_ray hext hc (nxt_mem hext ⟨c, hc⟩ (hmem i)) hx heq hd
      exact absurd (by rw [Function.iterate_succ_apply']; exact this) (hne (i + 1))
    · exact hgt
  by_cases hcase : ∃ i ≤ m, 0 < tcr (A i) (x - c)
  · obtain ⟨i, him, hi⟩ := hcase
    have hall : ∀ j, i ≤ j → 0 < tcr (A j) (x - c) := by
      intro j hij
      induction j, hij using Nat.le_induction with
      | base => exact hi
      | succ j _ ih => exact hstep j ih
    refine no_cycle_halfplane (V := -(x - c)) (neg_ne_zero.2 hX0) hm hAper
      (fun i _ => hturn i) (fun j _ => ⟨hA0 j, ?_⟩)
    have hj := hall (j + m) (by omega)
    have e : A (j + m) = A j := by simp only [hA, hper]
    rw [e] at hj
    have : tcr (A j) (-(x - c)) = -tcr (A j) (x - c) := by simp only [tcr, neg_re, neg_im]; ring
    linarith
  · push_neg at hcase
    exact no_cycle_halfplane hX0 hm hAper (fun i _ => hturn i) (fun j hj => ⟨hA0 j, hcase j hj⟩)

theorem exists_cyclic_enum : ∃ v : ℕ → ℂ, (∀ i, v (i + S.card) = v i) ∧ (∀ i, v i ∈ S) ∧
    Set.InjOn v (Set.Iio S.card) ∧ ∀ a b, IsCSide S a b ↔ ∃ i, v i = a ∧ v (i + 1) = b := by
  have h3 := three_le_card_of_interior hint
  obtain ⟨a0, ha0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hex : ∃ m, 0 < m ∧ (nxt S)^[m] a0 = a0 := exists_return hext hint ha0
  set m := Nat.find hex with hmdef
  have hm : 0 < m ∧ (nxt S)^[m] a0 = a0 := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < m → (nxt S)^[k] a0 ≠ a0 := fun k hk hkm h =>
    Nat.find_min hex hkm ⟨hk, h⟩
  set v : ℕ → ℂ := fun i => (nxt S)^[i] a0 with hv
  have hmem : ∀ i, v i ∈ S := iterate_nxt_mem hext hint ha0
  have hinj : Set.InjOn v (Set.Iio m) := by
    intro i hi j hj h
    simp only [Set.mem_Iio] at hi hj
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have e : j = i + (j - i) := by omega
      simp only [hv] at h
      rw [e, Function.iterate_add_apply] at h
      exact hmin (j - i) (by omega) (by omega)
        (iterate_nxt_cancel hext hint (iterate_nxt_mem hext hint ha0 _) ha0 i h.symm)
    · have e : i = j + (i - j) := by omega
      simp only [hv] at h
      rw [e, Function.iterate_add_apply] at h
      exact hmin (i - j) (by omega) (by omega)
        (iterate_nxt_cancel hext hint (iterate_nxt_mem hext hint ha0 _) ha0 j h)
  have hcard : S.card = m := by
    have himg : (Finset.range m).image v = S := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hmem i
      · refine Finset.card_le_card (fun x hx => ?_)
        obtain ⟨i, hi, rfl⟩ := orbit_covers hext hint ha0 hm.1 hm.2 hx
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    rw [← himg, Finset.card_image_of_injOn (fun i hi j hj h => hinj (by simpa using hi)
      (by simpa using hj) h), Finset.card_range]
  refine ⟨v, fun i => ?_, hmem, hcard ▸ hinj, fun a b => ⟨fun hs => ?_, ?_⟩⟩
  · simp only [hv, hcard, Function.iterate_add_apply, hm.2]
  · obtain ⟨i, -, hi⟩ := orbit_covers hext hint ha0 hm.1 hm.2 hs.1
    refine ⟨i, hi, ?_⟩
    obtain ⟨c, hc⟩ := hint
    simp only [hv, Function.iterate_succ_apply']
    rw [hi]
    exact side_succ_unique hext hc (nxt_side hext ⟨c, hc⟩ hs.1) hs
  · rintro ⟨i, rfl, rfl⟩
    simp only [hv, Function.iterate_succ_apply']
    exact nxt_side hext hint (hmem i)

end Cycle

end PolyCycle

end Erdos99

end

end PolygonCycle

section FaceCapacity

open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology

noncomputable section

open Classical

namespace Erdos99

open Propagation

def orientedSides (X : Finset Plane) (F : Set ℂ) : Finset (ℂ × ℂ) :=
  ((cVerts X) ×ˢ (cVerts X)).filter (fun ab => s(ab.1, ab.2) ∈ bdryEdges (cUnitEdges X) F ∧
    ∀ z ∈ F, 0 < (wc ab.1 ab.2 z).im)

lemma isCSide_of_mem_orientedSides {X : Finset Plane} {F : Set ℂ} {S : Finset ℂ}
    (hFint : F = interior (convexHull ℝ (S : Set ℂ))) (hbd : bdryEdges (cUnitEdges X) F = cSides S)
    (hne : F.Nonempty) {ab : ℂ × ℂ} (h : ab ∈ orientedSides X F) : IsCSide S ab.1 ab.2 := by
  obtain ⟨-, hmem, hleft⟩ := Finset.mem_filter.1 h
  rw [hbd] at hmem
  obtain ⟨⟨p, q⟩, hpq, he⟩ := Finset.mem_image.1 hmem
  have hs : IsCSide S p q := (Finset.mem_filter.1 hpq).2
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hs
  · exfalso
    obtain ⟨z, hz⟩ := hne
    have h1 := side_pos hs (hFint ▸ hz)
    have h2 := hleft z hz
    rw [wc_im_swap] at h1
    linarith

lemma periodic_mod {v : ℕ → ℂ} {k : ℕ} (hper : ∀ i, v (i + k) = v i) (n : ℕ) :
    v (n % k) = v n := by
  conv_rhs => rw [← Nat.mod_add_div n k]
  generalize n / k = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]

theorem exceptionalFace_unitPolygon :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ∀ F ∈ exceptionalFaces X,
      ∃ (h : NeZero (faceSize X F)) (Q : @UnitPolygon (faceSize X F) h),
        ∀ ab ∈ orientedSides X F, ∃ i : Fin (faceSize X F),
          toC (Q.P i) = ab.1 ∧ toC (Q.P (i + 1)) = ab.2 := by
  filter_upwards [contactFace_polygon] with n hpoly hfm X hX F hF
  obtain ⟨S, hSV, h3, hext, hFint, hbd, hsize⟩ := hpoly hfm X hX F hF.1
  have hne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF.1.1
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := hFint ▸ hne
  obtain ⟨v, hper, hvS, hinj, hside⟩ := PolyCycle.exists_cyclic_enum hext hint
  rw [hsize]
  have hk : NeZero S.card := ⟨by omega⟩
  have hmod := periodic_mod hper
  have hsucc : ∀ i : Fin S.card, v ((i + 1 : Fin S.card) : ℕ) = v ((i : ℕ) + 1) := by
    intro i
    rw [Fin.val_add, hmod, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hvX : ∀ i, toC.symm (v i) ∈ X := by
    intro i
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (hSV (hvS i))
    rw [← hxe, LinearIsometryEquiv.symm_apply_apply]; exact hx
  let Q : UnitPolygon S.card :=
    { P := fun i => toC.symm (v i)
      unit_edge := by
        intro i
        rw [hsucc]
        have hs : IsCSide S (v i) (v (i + 1)) := (hside _ _).2 ⟨i, rfl, rfl⟩
        have hmem : s(v i, v (i + 1)) ∈ cUnitEdges X := by
          have : s(v i, v (i + 1)) ∈ cSides S :=
            Finset.mem_image.2 ⟨(v i, v (i + 1)),
              Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs.1, hs.2.1⟩, hs⟩, rfl⟩
          rw [← hbd] at this
          exact (Finset.mem_filter.1 this).1
        have hd := (mem_unitPairs.1 hmem).2.2
        rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
        exact hd
      sep := by
        intro i j hij
        have hne' : v i ≠ v j := fun h => hij (Fin.ext (hinj (Set.mem_Iio.2 i.2)
          (Set.mem_Iio.2 j.2) h))
        exact hX.1.2 _ (hvX i) _ (hvX j) (fun h => hne' (toC.symm.injective h)) }
  refine ⟨hk, Q, fun ab hab => ?_⟩
  obtain ⟨i, hi1, hi2⟩ := (hside _ _).1 (isCSide_of_mem_orientedSides hFint hbd hne hab)
  refine ⟨⟨i % S.card, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
  · show toC (toC.symm (v (i % S.card))) = ab.1
    rw [LinearIsometryEquiv.apply_symm_apply, hmod, hi1]
  · show toC (toC.symm (v ((⟨i % S.card, _⟩ + 1 : Fin S.card) : ℕ))) = ab.2
    rw [LinearIsometryEquiv.apply_symm_apply, hsucc, ← hmod, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod, hmod, hi2]

theorem exceptionalFace_marked_card_le :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ∀ F ∈ exceptionalFaces X,
      ∀ e : ℂ, ‖e‖ = 1 → ∀ M ⊆ orientedSides X F,
        (∀ ab ∈ M, 19 / 20 ≤ inner ℝ (ab.2 - ab.1) e) →
          (M.card : ℝ) ≤ markedCap (faceSize X F) := by
  filter_upwards [exceptionalFace_unitPolygon] with n hpoly hfm X hX F hF e he M hM hmark
  obtain ⟨hk, Q, hQ⟩ := hpoly hfm X hX F hF
  set k := faceSize X F
  set M' : Finset (Fin k) := Finset.univ.filter
    (fun i => (toC (Q.P i), toC (Q.P (i + 1))) ∈ M) with hM'
  have hsub : M ⊆ M'.image (fun i => (toC (Q.P i), toC (Q.P (i + 1)))) := by
    intro ab hab
    obtain ⟨i, h1, h2⟩ := hQ ab (hM hab)
    refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [h1, h2]; exact hab
    · rw [h1, h2]
  have hcard : M.card ≤ M'.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have he' : ‖toC.symm e‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact he
  have hmark' : ∀ i ∈ M', 19 / 20 ≤ inner ℝ (Q.edge i) (toC.symm e) := by
    intro i hi
    have := hmark _ (Finset.mem_filter.1 hi).2
    dsimp only at this
    rw [← map_sub, ← LinearIsometryEquiv.apply_symm_apply toC e,
      LinearIsometryEquiv.inner_map_map] at this
    simpa [UnitPolygon.edge] using this
  have := Q.marked_card_le_markedCap hF.2 he' le_rfl hmark'
  calc (M.card : ℝ) ≤ M'.card := by exact_mod_cast hcard
    _ ≤ markedCap k := this

end Erdos99

end

end FaceCapacity

section TokenRouting

open scoped BigOperators Real
open Filter Topology

noncomputable section

open Classical

namespace Erdos99

open Propagation

namespace TokenProcess

variable {X : Finset Plane} (P : TokenProcess X)

def arrivals (j : ℕ) (F : Set ℂ) : Finset ((Plane × Plane) ⊕ Set ℂ) :=
  ((unitHullSides X).filter (fun p => P.start p = .face F)).disjSum
    (P.fin.toFinset.filter (fun G => P.out G = .face F ∧ emitted (faceSize X G) (P.faceArr j G) = 1))

lemma emitted_eq_zero_or_one (k a : ℕ) : emitted k a = 0 ∨ emitted k a = 1 := by
  unfold emitted; split_ifs <;> simp

theorem faceArr_succ_eq_card (j : ℕ) (F : Set ℂ) :
    P.faceArr (j + 1) F = (P.arrivals j F).card := by
  rw [arrivals, Finset.card_disjSum, Finset.card_filter, Finset.card_filter]
  show ∑ p ∈ unitHullSides X, toFace (P.start p) F +
      ∑ G ∈ P.fin.toFinset, toFace (P.out G) F * emitted (faceSize X G) (P.faceArr j G) = _
  congr 1
  refine Finset.sum_congr rfl (fun G _ => ?_)
  unfold toFace
  rcases emitted_eq_zero_or_one (faceSize X G) (P.faceArr j G) with h | h <;>
    · rw [h]; split_ifs <;> simp_all

structure Entry (X : Finset Plane) where

  src : Plane × Plane → ℂ × ℂ

  emit : Set ℂ → ℂ × ℂ

def Entry.edge {X : Finset Plane} (E : Entry X) : (Plane × Plane) ⊕ Set ℂ → ℂ × ℂ :=
  Sum.elim E.src E.emit

def MarkedArrivals (E : Entry X) (j : ℕ) (F : Set ℂ) : Prop :=
  Set.InjOn E.edge (P.arrivals j F) ∧ ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ t ∈ P.arrivals j F,
    E.edge t ∈ orientedSides X F ∧ 19 / 20 ≤ inner ℝ ((E.edge t).2 - (E.edge t).1) e

end TokenProcess

theorem TokenProcess.faceArr_le_markedCap :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ∀ (P : TokenProcess X)
      (E : TokenProcess.Entry X) (j : ℕ), ∀ F ∈ exceptionalFaces X, P.MarkedArrivals E j F →
        (P.faceArr (j + 1) F : ℝ) ≤ markedCap (faceSize X F) := by
  filter_upwards [exceptionalFace_marked_card_le] with n hcap hfm X hX P E j F hF hmk
  obtain ⟨hinj, e, he, hmark⟩ := hmk
  rw [P.faceArr_succ_eq_card, ← Finset.card_image_of_injOn hinj]
  refine hcap hfm X hX F hF e he _ (fun ab hab => ?_) (fun ab hab => ?_)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hab
    exact (hmark t ht).1
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hab
    exact (hmark t ht).2

theorem exists_tokenProcess_of_marked (K : ℕ) (η : ℝ)
    (h : ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      ∃ (P : TokenProcess X) (E : TokenProcess.Entry X),
        (∀ F ∈ exceptionalFaces X, P.MarkedArrivals E K F) ∧
        (P.capArr (K + 1) : ℝ) ≤ 2 * (returnExcess X : ℝ) / 3 + η * diam X ∧
        (P.lostArr (K + 1) : ℝ) ≤ (((unitHullSides X).filter
          (fun p => diam X ^ (19 / 20 : ℝ) ≤ srcLen X s(p.1, p.2))).card : ℝ) + η * diam X) :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      ∃ P : TokenProcess X,
        (∀ F ∈ exceptionalFaces X, (P.faceArr (K + 1) F : ℝ) ≤ markedCap (faceSize X F)) ∧
        (P.capArr (K + 1) : ℝ) ≤ 2 * (returnExcess X : ℝ) / 3 + η * diam X ∧
        (P.lostArr (K + 1) : ℝ) ≤ (((unitHullSides X).filter
          (fun p => diam X ^ (19 / 20 : ℝ) ≤ srcLen X s(p.1, p.2))).card : ℝ) + η * diam X := by
  filter_upwards [h, TokenProcess.faceArr_le_markedCap] with n hn hcap hfm X hX htri
  obtain ⟨P, E, hmk, hc, hl⟩ := hn hfm X hX htri
  exact ⟨P, fun F hF => hcap hfm X hX P E K F hF (hmk F hF), hc, hl⟩

def TokenProcess.trivial {X : Finset Plane} (hX : IsSeparated X) : TokenProcess X where
  fin := exceptionalFaces_finite hX
  start _ := .lost
  out _ := .lost

end Erdos99

end

end TokenRouting
