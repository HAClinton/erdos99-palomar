/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
/-
Every declaration of this file is copied, with the changes named below, from
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean and Erdos99Proof/Core02.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: cut down (with part A: 395 declarations); converted from Lean 4.35.0-rc2 with the module
system to Lean 4.33.1 without it; namespace, module name and import lines changed. The comment
below the first lines of the file gives the details.
-/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib
public import SkeletonChain.SkeletonSecondOrderA

@[expose] public section

/-
# Erdős Problem 99: Stewart's stress sign theorem and second-order extension lemma, part B

Assembled by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

Every declaration of this file is the work of Naveen Stewart. The declarations of this file and
of SkeletonSecondOrderA.lean, 395 together, are copied from his Lean development
Erdos-99-Partial (repository Naveen18888/Erdos-99-Partial, commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0), files Erdos99Proof/Core01.lean
and Erdos99Proof/Core02.lean. They are the 391 declarations of these files that the proof term
of the theorem `secondOrder_extension` (Core02.lean, line 6001) depends on and four lemmas
proved by `rfl` that the proofs use through `simp`. The changes made to the text are
listed at the head of part A. No statement and no proof was changed.

This file, part B, has the sections `FanIntegration` to `FirstOrderLocking` of the cut. It uses
part A and does not compile alone.

Main statements. `Plane` is the Euclidean plane, `IsSeparated X` says that distinct points of
the finite set `X` have distance at least 1, and `diam X` is the diameter of `X`.

`stress_sign`: let `X` be separated and not collinear, and let `lam` and `mu` be symmetric
functions of two points with values `≥ 0`, `lam x y = 0` unless `dist x y = 1`, `mu x y = 0`
unless `dist x y = diam X`, and `∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y)` for
every `x ∈ X`. Then for every `z : Plane → Plane`
`∑ x ∈ X, ∑ y ∈ X, mu x y * ‖z x - z y‖ ^ 2 ≤ ∑ x ∈ X, ∑ y ∈ X, lam x y * ‖z x - z y‖ ^ 2`.

`secondOrder_extension`: let `X` be separated and not collinear, and let `v : Plane → Plane`
satisfy `0 ≤ inner ℝ (x - y) (v x - v y)` for all `x, y ∈ X` with `dist x y = 1` and
`inner ℝ (x - y) (v x - v y) ≤ 0` for all `x, y ∈ X` with `dist x y = diam X`. Then
`HasSecondOrderExtension X v`: there are `M` and `δ > 0` such that for every `t` with
`0 < t < δ` there is `z : Plane → Plane` with `‖z x - t • v x‖ ≤ M * t ^ 2` on `X`,
`1 ≤ dist (x + z x) (y + z y)` for all `x, y ∈ X` with `dist x y = 1`, and
`dist (x + z x) (y + z y) ≤ diam X` for all `x, y ∈ X` with `dist x y = diam X`.

Check of the two parts together:
  oma_local_check.py assemble Joined.lean SkeletonSecondOrderA.lean SkeletonSecondOrderB.lean
  oma_local_check.py lemmas Joined.lean
The result of this check is recorded in the project note README-skeleton and the project log E-27.
-/

namespace E99.SecondOrder

section FanIntegration

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*}

lemma cross3_add_right (a b c : Space3) : cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext k; fin_cases k <;> simp [cross3] <;> ring

lemma cross3_smul_right (a b : Space3) (r : ℝ) : cross3 a (r • b) = r • cross3 a b := by
  ext k; fin_cases k <;> simp [cross3] <;> ring

lemma cross3_zero_right (a : Space3) : cross3 a 0 = 0 := by
  ext k; fin_cases k <;> simp [cross3]

lemma cross3_self (a : Space3) : cross3 a a = 0 := by
  ext k; fin_cases k <;> simp [cross3] <;> ring

lemma cross3_sum_right (a : Space3) (s : Finset ι) (c : ι → ℝ) (v : ι → Space3) :
    cross3 a (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j • cross3 a (v j) := by
  induction s using Finset.induction_on with
  | empty => simp [cross3_zero_right]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, cross3_add_right, cross3_smul_right, ih]

lemma cross3_sum_left (a : Space3) (s : Finset ι) (c : ι → ℝ) (v : ι → Space3) :
    cross3 (∑ j ∈ s, c j • v j) a = ∑ j ∈ s, c j • cross3 (v j) a := by
  rw [cross3_swap, cross3_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cross3_swap a (v j), smul_neg]

variable (S : Finset ι) (u : ι → Space3) (W : ι → ι → ℝ) (d : Space3)

def fanPot (x : Space3) : Space3 :=
  ∑ i ∈ S, ∑ j ∈ S, if inCone3 (u i) (u j) d x then
    (-(1 / 2) * W i j * sgnR (vol3 (u i) (u j) d)) • cross3 (u i) (u j) else 0

def GenPt (x : Space3) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, cross3 (u i) (u j) ≠ 0 → vol3 (u i) (u j) x ≠ 0) ∧
    ∀ i ∈ S, vol3 (u i) x d ≠ 0

def GenPair (x y : Space3) : Prop :=
  GenPt S u d x ∧ GenPt S u d y ∧ (∀ i ∈ S, vol3 x y (u i) ≠ 0) ∧ vol3 x y d ≠ 0

variable {S u W d}

lemma ite_sub_ite_smul (P Q : Prop) [Decidable P] [Decidable Q] (v : Space3) :
    ((if P then v else 0) - if Q then v else 0) =
      ((if P then (1 : ℝ) else 0) - if Q then 1 else 0) • v := by
  split_ifs <;> simp

theorem fanPot_sub (hd : ∀ i ∈ S, ∀ j ∈ S, cross3 (u i) (u j) ≠ 0 → vol3 (u i) (u j) d ≠ 0)
    (hWs : ∀ i j, W i j = W j i) (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) {x y : Space3}
    (hxy : GenPair S u d x y) :
    fanPot S u W d y - fanPot S u W d x =
      ∑ i ∈ S, ∑ j ∈ S, (-(1 / 2) * W i j * wedgeCross (u i) (u j) x y) • cross3 (u i) (u j) := by
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hxyu, hxyd⟩ := hxy
  have hterm : ∀ i ∈ S, ∀ j ∈ S,
      ((if inCone3 (u i) (u j) d y then
        (-(1 / 2) * W i j * sgnR (vol3 (u i) (u j) d)) • cross3 (u i) (u j) else 0) -
      if inCone3 (u i) (u j) d x then
        (-(1 / 2) * W i j * sgnR (vol3 (u i) (u j) d)) • cross3 (u i) (u j) else 0) =
      (-(1 / 2) * W i j * wedgeCross (u i) (u j) x y) • cross3 (u i) (u j) +
      (-(1 / 2) * wedgeCross (u j) d x y) • (W i j • cross3 (u i) (u j)) +
      (-(1 / 2) * wedgeCross d (u i) x y) • (W i j • cross3 (u i) (u j)) := by
    intro i hi j hj
    rw [ite_sub_ite_smul]
    by_cases hN : cross3 (u i) (u j) = 0
    · simp [hN]
    have hD := hd i hi j hj hN
    have swap : ∀ z, vol3 z (u j) d = -vol3 (u j) z d := fun z => by unfold vol3; ring
    have step := inCone3_step (x := x) (y := y) hD
      (by rw [swap]; exact neg_ne_zero.2 (hx2 j hj)) (hx2 i hi) (hx1 i hi j hj hN)
      (by rw [swap]; exact neg_ne_zero.2 (hy2 j hj)) (hy2 i hi) (hy1 i hi j hj hN)
      (hxyu i hi) (hxyu j hj) hxyd
    rw [step, smul_smul]
    have hs := sgnR_mul_self (vol3 (u i) (u j) d)
    simp only [smul_smul, ← add_smul]
    congr 1
    linear_combination (-(1 / 2) * W i j * (wedgeCross (u i) (u j) x y +
      wedgeCross (u j) d x y + wedgeCross d (u i) x y)) * hs
  unfold fanPot
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj]
  simp only [Finset.sum_add_distrib]
  have h3 : ∑ i ∈ S, ∑ j ∈ S,
      (-(1 / 2) * wedgeCross d (u i) x y) • (W i j • cross3 (u i) (u j)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.smul_sum, ← cross3_sum_right, hker i hi, cross3_zero_right, smul_zero]
  have h2 : ∑ i ∈ S, ∑ j ∈ S,
      (-(1 / 2) * wedgeCross (u j) d x y) • (W i j • cross3 (u i) (u j)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.smul_sum]
    have : ∑ i ∈ S, W i j • cross3 (u i) (u j) = cross3 (∑ i ∈ S, W j i • u i) (u j) := by
      rw [cross3_sum_left]
      exact Finset.sum_congr rfl fun i _ => by rw [hWs]
    rw [this, hker j hj, cross3_swap, cross3_zero_right, neg_zero, smul_zero]
  rw [h2, h3, add_zero, add_zero]

end

end FanIntegration
section FanCones

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*} {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}

lemma cross3_zero_left (a : Space3) : cross3 0 a = 0 := by
  ext k; fin_cases k <;> simp [cross3]

lemma cross3_cross3_self (a b : Space3) :
    cross3 (cross3 a b) a = (inner ℝ a a) • b - (inner ℝ a b) • a := by
  rw [inner_eq_coords a a, inner_eq_coords a b]
  ext k; fin_cases k <;> simp [cross3] <;> ring

lemma vol3_ne_zero_of_indep {a b c : Space3} (h : LinearIndependent ℝ ![a, b, c]) :
    vol3 a b c ≠ 0 := by
  intro h0
  have hab : cross3 a b = 0 := eq_zero_of_inner_three h
    (by rw [real_inner_comm, inner_cross3_left]) (by rw [real_inner_comm, inner_cross3_right])
    (by rw [real_inner_comm, inner_cross3, h0])
  have ha : a ≠ 0 := by simpa using h.ne_zero 0
  have key := cross3_cross3_self a b
  rw [hab, cross3_zero_left] at key
  rw [Fintype.linearIndependent_iff] at h
  have h1 := h ![-(inner ℝ a b), inner ℝ a a, 0] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_smul, add_zero, neg_smul]
    rw [key]; abel) 1
  simp only [Matrix.cons_val_one] at h1
  exact ha (inner_self_eq_zero.1 h1)

lemma continuous_vol3_left (b c : Space3) : Continuous fun z => vol3 z b c := by
  have : (fun z => vol3 z b c) = fun z => inner ℝ (cross3 b c) z := by
    funext z; rw [inner_cross3]; unfold vol3; ring
  rw [this]; exact continuous_const.inner continuous_id

lemma continuous_vol3_mid (a c : Space3) : Continuous fun z => vol3 a z c := by
  have : (fun z => vol3 a z c) = fun z => inner ℝ (cross3 c a) z := by
    funext z; rw [inner_cross3]; unfold vol3; ring
  rw [this]; exact continuous_const.inner continuous_id

lemma continuous_vol3_right (a b : Space3) : Continuous fun z => vol3 a b z := by
  have : (fun z => vol3 a b z) = fun z => inner ℝ (cross3 a b) z := by
    funext z; rw [inner_cross3]
  rw [this]; exact continuous_const.inner continuous_id

lemma sum_three {M : Type*} [AddCommMonoid M] (f : ι → M) {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ∑ k ∈ ({a, b, c} : Finset ι), f k = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

lemma IsSimplicialFan.exists_third (hfan : IsSimplicialFan S u T) {τ : Finset ι} (hτ : τ ∈ T)
    {i j : ι} (hi : i ∈ τ) (hj : j ∈ τ) (hij : i ≠ j) :
    ∃ a, a ≠ i ∧ a ≠ j ∧ τ = {i, j, a} := by
  have hj' : j ∈ τ.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  have h1 : ((τ.erase i).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hfan.card τ hτ]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have haτ : a ∈ (τ.erase i).erase j := by rw [ha]; simp
  simp only [Finset.mem_erase] at haτ
  refine ⟨a, haτ.2.1, haτ.1, ?_⟩
  rw [← Finset.insert_erase hi, ← Finset.insert_erase hj', ha]

lemma IsSimplicialFan.exists_two_others (hfan : IsSimplicialFan S u T) {τ : Finset ι}
    (hτ : τ ∈ T) {k : ι} (hk : k ∈ τ) :
    ∃ p q, p ≠ k ∧ q ≠ k ∧ p ≠ q ∧ τ = {k, p, q} := by
  have h1 : (τ.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, hfan.card τ hτ]
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.1 h1
  have hp : p ∈ τ.erase k := by rw [he]; simp
  have hq : q ∈ τ.erase k := by rw [he]; simp
  refine ⟨p, q, (Finset.mem_erase.1 hp).1, (Finset.mem_erase.1 hq).1, hpq, ?_⟩
  rw [← Finset.insert_erase hk, he]

lemma IsSimplicialFan.vol3_ne_zero (hfan : IsSimplicialFan S u T) {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hτ : ({a, b, c} : Finset ι) ∈ T) :
    vol3 (u a) (u b) (u c) ≠ 0 :=
  vol3_ne_zero_of_indep (hfan.indep_three hab hac hbc hτ)

def intCone (u : ι → Space3) (τ : Finset ι) : Set Space3 :=
  {z | ∃ c : ι → ℝ, (∀ k ∈ τ, 0 < c k) ∧ z = ∑ k ∈ τ, c k • u k}

lemma intCone_subset_finCone (τ : Finset ι) : intCone u τ ⊆ finCone u τ := by
  rintro z ⟨c, hc, rfl⟩; exact ⟨c, fun k hk => (hc k hk).le, rfl⟩

lemma finCone_mono {B C : Finset ι} (hBC : B ⊆ C) : finCone u B ⊆ finCone u C := by
  rintro z ⟨c, hc, rfl⟩
  refine ⟨fun m => if m ∈ B then c m else 0, fun m _ => ?_, (sum_extend_smul u hBC c).symm⟩
  dsimp only; split_ifs with h
  · exact hc m h
  · exact le_refl 0

lemma mem_finCone_pair {i j : ι} (hij : i ≠ j) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α • u i + β • u j ∈ finCone u {i, j} := by
  refine ⟨fun m => if m = i then α else β, fun m _ => by dsimp only; split_ifs <;> assumption, ?_⟩
  rw [Finset.sum_pair hij]; simp [hij.symm]

lemma mem_intCone_three {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    α • u a + β • u b + γ • u c ∈ intCone u {a, b, c} := by
  refine ⟨fun m => if m = a then α else if m = b then β else γ, fun m hm => ?_, ?_⟩
  · dsimp only; split_ifs <;> assumption
  · rw [sum_three _ hab hac hbc]; simp [hab.symm, hac.symm, hbc.symm]

lemma mem_intCone_three_iff {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hD : vol3 (u a) (u b) (u c) ≠ 0) (z : Space3) :
    z ∈ intCone u {a, b, c} ↔ 0 < vol3 z (u b) (u c) / vol3 (u a) (u b) (u c) ∧
      0 < vol3 (u a) z (u c) / vol3 (u a) (u b) (u c) ∧
      0 < vol3 (u a) (u b) z / vol3 (u a) (u b) (u c) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [sum_three _ hab hac hbc]
    have e1 : vol3 (w a • u a + w b • u b + w c • u c) (u b) (u c) =
        w a * vol3 (u a) (u b) (u c) := by
      simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : vol3 (u a) (w a • u a + w b • u b + w c • u c) (u c) =
        w b * vol3 (u a) (u b) (u c) := by
      simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e3 : vol3 (u a) (u b) (w a • u a + w b • u b + w c • u c) =
        w c * vol3 (u a) (u b) (u c) := by
      simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1, e2, e3, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD,
      mul_div_cancel_right₀ _ hD]
    exact ⟨hw a (by simp), hw b (by simp), hw c (by simp)⟩
  · rintro ⟨h1, h2, h3⟩
    have hz : z = (vol3 z (u b) (u c) / vol3 (u a) (u b) (u c)) • u a +
        (vol3 (u a) z (u c) / vol3 (u a) (u b) (u c)) • u b +
        (vol3 (u a) (u b) z / vol3 (u a) (u b) (u c)) • u c := by
      have hc := cramer3 (u a) (u b) (u c) z
      calc z = (vol3 (u a) (u b) (u c))⁻¹ • (vol3 (u a) (u b) (u c) • z) := by
            rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
        _ = _ := by
            rw [hc, smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul,
              div_eq_inv_mul, div_eq_inv_mul]
    rw [hz]; exact mem_intCone_three hab hac hbc h1 h2 h3

lemma IsSimplicialFan.isOpen_intCone (hfan : IsSimplicialFan S u T) {τ : Finset ι}
    (hτ : τ ∈ T) : IsOpen (intCone u τ) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hfan.card _ hτ)
  have hD := hfan.vol3_ne_zero hab hac hbc hτ
  have : intCone u {a, b, c} = {z | 0 < vol3 z (u b) (u c) / vol3 (u a) (u b) (u c)} ∩
      {z | 0 < vol3 (u a) z (u c) / vol3 (u a) (u b) (u c)} ∩
      {z | 0 < vol3 (u a) (u b) z / vol3 (u a) (u b) (u c)} := by
    ext z; rw [mem_intCone_three_iff hab hac hbc hD]; simp [and_assoc]
  rw [this]
  refine ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)).inter
    (isOpen_lt continuous_const ?_)
  · exact (continuous_vol3_left _ _).div_const _
  · exact (continuous_vol3_mid _ _).div_const _
  · exact (continuous_vol3_right _ _).div_const _

lemma intCone_segment {τ : Finset ι} {x y : Space3} (hx : x ∈ intCone u τ)
    (hy : y ∈ intCone u τ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x + t • (y - x) ∈ intCone u τ := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  refine ⟨fun k => (1 - t) * c k + t * c' k, fun k hk => ?_, ?_⟩
  · rcases ht1.lt_or_eq with h | h
    · have := mul_pos (sub_pos.2 h) (hc k hk)
      have := mul_nonneg ht0 (hc' k hk).le
      dsimp only; linarith
    · subst h; simp [hc' k hk]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    module

lemma IsSimplicialFan.coeff_zero_of_mem (hfan : IsSimplicialFan S u T) {σ B : Finset ι}
    (hσ : σ ∈ T) (hB : B ⊆ σ) {z : Space3} (hz : z ∈ finCone u B) (c : ι → ℝ)
    (hzc : z = ∑ e ∈ σ, c e • u e) : ∀ e ∈ σ, e ∉ B → c e = 0 := by
  obtain ⟨w, -, hw⟩ := hz
  intro e he heB
  have := hfan.coeff_eq_zero hσ (fun m => (if m ∈ B then w m else 0) - c m) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sum_extend_smul u hB, ← hw, ← hzc, sub_self]) e he
  simpa [heB] using this

lemma IsSimplicialFan.subset_of_int (hfan : IsSimplicialFan S u T) {τ B : Finset ι}
    (hτ : τ ∈ T) {z : Space3} (hz : z ∈ intCone u τ) (hB : B ⊆ τ) (hzB : z ∈ finCone u B) :
    τ ⊆ B := by
  obtain ⟨c, hc, hzc⟩ := hz
  intro k hk
  by_contra hkB
  have := hfan.coeff_zero_of_mem hτ hB hzB c hzc k hk hkB
  linarith [hc k hk]

lemma IsSimplicialFan.not_mem_edge_of_int (hfan : IsSimplicialFan S u T) {τ : Finset ι}
    (hτ : τ ∈ T) {z : Space3} (hz : z ∈ intCone u τ) {k l : ι} (hkl : FanEdge T k l)
    (hzkl : z ∈ finCone u {k, l}) : False := by
  obtain ⟨hne, σ, hσ, hk, hl⟩ := hkl
  have hsub : ({k, l} : Finset ι) ⊆ σ := by
    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hI : z ∈ finCone u (τ ∩ σ) := by
    rw [← hfan.inter τ hτ σ hσ]
    exact ⟨intCone_subset_finCone τ hz, finCone_mono hsub hzkl⟩
  have h1 := hfan.subset_of_int hτ hz Finset.inter_subset_left hI
  have hτσ : τ = σ := Finset.eq_of_subset_of_card_le (h1.trans Finset.inter_subset_right)
    (by rw [hfan.card σ hσ, hfan.card τ hτ])
  subst hτσ
  have h2 := Finset.card_le_card (hfan.subset_of_int hτ hz hsub hzkl)
  rw [hfan.card τ hτ] at h2
  have := Finset.card_le_two (a := k) (b := l)
  omega

lemma IsSimplicialFan.edge_mid_not_mem (hfan : IsSimplicialFan S u T) {i j k l : ι}
    (hij : FanEdge T i j) (hkl : FanEdge T k l) (hne : ({k, l} : Finset ι) ≠ {i, j}) :
    u i + u j ∉ finCone u {k, l} := by
  intro hm
  obtain ⟨hij', ρ, hρ, hiρ, hjρ⟩ := hij
  obtain ⟨hkl', σ, hσ, hkσ, hlσ⟩ := hkl
  have hsub : ({k, l} : Finset ι) ⊆ σ := by
    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hrep : ∀ τ : Finset ι, i ∈ τ → j ∈ τ →
      u i + u j = ∑ e ∈ τ, ((if e = i then (1 : ℝ) else 0) + if e = j then 1 else 0) • u e := by
    intro τ hi hj
    simp only [add_smul, Finset.sum_add_distrib]
    rw [sum_indicator_smul u hi, sum_indicator_smul u hj]
  have hmρ : u i + u j ∈ finCone u ρ :=
    ⟨_, fun e _ => by split_ifs <;> norm_num, hrep ρ hiρ hjρ⟩
  have hI : u i + u j ∈ finCone u (ρ ∩ σ) := by
    rw [← hfan.inter ρ hρ σ hσ]; exact ⟨hmρ, finCone_mono hsub hm⟩
  have hiσ : i ∈ σ := by
    by_contra h
    have := hfan.coeff_zero_of_mem hρ Finset.inter_subset_left hI _ (hrep ρ hiρ hjρ) i hiρ
      (fun h' => h (Finset.mem_inter.1 h').2)
    simp [hij'] at this
  have hjσ : j ∈ σ := by
    by_contra h
    have := hfan.coeff_zero_of_mem hρ Finset.inter_subset_left hI _ (hrep ρ hiρ hjρ) j hjρ
      (fun h' => h (Finset.mem_inter.1 h').2)
    simp [hij'.symm] at this
  have hi : i ∈ ({k, l} : Finset ι) := by
    by_contra h
    have := hfan.coeff_zero_of_mem hσ hsub hm _ (hrep σ hiσ hjσ) i hiσ h
    simp [hij'] at this
  have hj : j ∈ ({k, l} : Finset ι) := by
    by_contra h
    have := hfan.coeff_zero_of_mem hσ hsub hm _ (hrep σ hiσ hjσ) j hjσ h
    simp [hij'.symm] at this
  apply hne
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  · rw [Finset.card_pair hij']; exact Finset.card_le_two

lemma IsSimplicialFan.opposite_sides (hfan : IsSimplicialFan S u T) {i j a b : ι}
    (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) (hab : a ≠ b)
    (hτ : ({i, j, a} : Finset ι) ∈ T) (hτ' : ({i, j, b} : Finset ι) ∈ T) :
    vol3 (u i) (u j) (u a) * vol3 (u i) (u j) (u b) < 0 := by
  have hPa := hfan.vol3_ne_zero hij hai.symm haj.symm hτ
  have hPb := hfan.vol3_ne_zero hij hbi.symm hbj.symm hτ'
  by_contra hcon
  push_neg at hcon
  have hprod : 0 < vol3 (u i) (u j) (u a) * vol3 (u i) (u j) (u b) :=
    lt_of_le_of_ne hcon (mul_ne_zero hPa hPb).symm
  set Pb := vol3 (u i) (u j) (u b)
  set α := vol3 (u a) (u j) (u b) / Pb
  set β := vol3 (u i) (u a) (u b) / Pb
  set γ := vol3 (u i) (u j) (u a) / Pb
  have hγ : 0 < γ := by
    have : γ = vol3 (u i) (u j) (u a) * Pb / Pb ^ 2 := by
      simp only [γ]; field_simp
    rw [this]; exact div_pos hprod (by positivity)
  have hua : u a = α • u i + β • u j + γ • u b := by
    have hc := cramer3 (u i) (u j) (u b) (u a)
    calc u a = Pb⁻¹ • (Pb • u a) := by rw [smul_smul, inv_mul_cancel₀ hPb, one_smul]
      _ = _ := by
          rw [hc, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
          simp only [α, β, γ, div_eq_inv_mul]
  set ε := 1 / (1 + |α| + |β|)
  have hden : 0 < 1 + |α| + |β| := by positivity
  have hε : 0 < ε := by positivity
  have hεα : 0 < 1 + ε * α := by
    have : ε * |α| < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one hden]; linarith [abs_nonneg β]
    nlinarith [neg_abs_le α, abs_nonneg α]
  have hεβ : 0 < 1 + ε * β := by
    have : ε * |β| < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one hden]; linarith [abs_nonneg α]
    nlinarith [neg_abs_le β, abs_nonneg β]
  set w := (1 : ℝ) • u i + (1 : ℝ) • u j + ε • u a
  have hw : w ∈ intCone u {i, j, a} :=
    mem_intCone_three hij hai.symm haj.symm one_pos one_pos hε
  have hw' : w ∈ intCone u {i, j, b} := by
    have : w = (1 + ε * α) • u i + (1 + ε * β) • u j + (ε * γ) • u b := by
      simp only [w, hua]; module
    rw [this]; exact mem_intCone_three hij hbi.symm hbj.symm hεα hεβ (mul_pos hε hγ)
  have hI : w ∈ finCone u ({i, j, a} ∩ {i, j, b}) := by
    rw [← hfan.inter _ hτ _ hτ']
    exact ⟨intCone_subset_finCone _ hw, intCone_subset_finCone _ hw'⟩
  have hsub := hfan.subset_of_int hτ hw Finset.inter_subset_left hI
  have : a ∈ ({i, j, b} : Finset ι) := (Finset.mem_inter.1 (hsub (by simp))).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h
  · exact hai h
  · exact haj h
  · exact hab h

end

end FanCones
section FanGradientExists

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*} {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)} {W : ι → ι → ℝ}
  {d : Space3}

lemma vol3_eq_inner_mid (a z c : Space3) : vol3 a z c = inner ℝ (cross3 c a) z := by
  rw [inner_cross3]; unfold vol3; ring

lemma exists_genPt_pair (hdS : ∀ i ∈ S, cross3 d (u i) ≠ 0) (hSne : S.Nonempty) {U : Set Space3}
    (hU : IsOpen U) (hne : U.Nonempty) (xs : Finset Space3) (hxs : ∀ x ∈ xs, GenPt S u d x) :
    ∃ y ∈ U, GenPt S u d y ∧ ∀ x ∈ xs, GenPair S u d x y := by
  obtain ⟨y, hyU, hy⟩ := exists_avoid_planes hU hne
    ((S ×ˢ S).image (fun p => cross3 (u p.1) (u p.2)) ∪ S.image (fun i => cross3 d (u i)) ∪
      (xs ×ˢ S).image (fun p => cross3 (u p.2) p.1) ∪ xs.image (fun x => cross3 d x))
  have hgy : GenPt S u d y := by
    refine ⟨fun i hi j hj hN => ?_, fun i hi => ?_⟩
    · rw [vol3_eq_inner_cross]
      exact hy _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun p : ι × ι => cross3 (u p.1) (u p.2))
          (show (i, j) ∈ S ×ˢ S from Finset.mem_product.2 ⟨hi, hj⟩))))) hN
    · rw [vol3_eq_inner_mid]
      exact hy _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun i => cross3 d (u i)) hi)))) (hdS i hi)
  refine ⟨y, hyU, hgy, fun x hx => ⟨hxs x hx, hgy, fun i hi => ?_, ?_⟩⟩
  · have e : vol3 x y (u i) = inner ℝ (cross3 (u i) x) y := by
      rw [inner_cross3]; unfold vol3; ring
    rw [e]
    refine hy _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Space3 × ι => cross3 (u p.2) p.1)
        (show (x, i) ∈ xs ×ˢ S from Finset.mem_product.2 ⟨hx, hi⟩)))) ?_
    intro h0
    apply (hxs x hx).2 i hi
    rw [vol3_eq_inner_cross, h0, inner_zero_left]
  · have e : vol3 x y d = inner ℝ (cross3 d x) y := by rw [inner_cross3]; unfold vol3; ring
    rw [e]
    refine hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => cross3 d x) hx)) ?_
    intro h0
    obtain ⟨i0, hi0⟩ := hSne
    apply (hxs x hx).2 i0 hi0
    have : vol3 (u i0) x d = -inner ℝ (cross3 d x) (u i0) := by
      rw [inner_cross3]; unfold vol3; ring
    rw [this, h0, inner_zero_left, neg_zero]

lemma fanPot_eq_of_no_cross
    (hd : ∀ i ∈ S, ∀ j ∈ S, cross3 (u i) (u j) ≠ 0 → vol3 (u i) (u j) d ≠ 0)
    (hWs : ∀ i j, W i j = W j i) (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) {x y : Space3}
    (hxy : GenPair S u d x y)
    (hno : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      x + t • (y - x) ∉ finCone u {i, j}) :
    fanPot S u W d y = fanPot S u W d x := by
  rw [← sub_eq_zero, fanPot_sub hd hWs hker hxy]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  by_cases hij : i = j
  · subst hij; rw [cross3_self, smul_zero]
  by_cases hW : W i j = 0
  · simp [hW]
  have : wedgeCross (u i) (u j) x y = 0 := by
    by_contra h
    obtain ⟨t, ht0, ht1, α, β, hα, hβ, he⟩ := wedgeCross_ne_zero h
    exact hno i hi j hj hij hW t ht0 ht1 (by rw [he]; exact mem_finCone_pair hij hα hβ)
  simp [this]

lemma double_sum_single {M : Type*} [AddCommMonoid M] (S : Finset ι) {i j : ι} (hi : i ∈ S)
    (hj : j ∈ S) (A : M) : ∑ i' ∈ S, ∑ j' ∈ S, (if i' = i ∧ j' = j then A else 0) = A := by
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hj h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hi h

lemma pair_ne_of {i j i' j' : ι} (hij : i' ≠ j') (h1 : ¬ (i' = i ∧ j' = j))
    (h2 : ¬ (i' = j ∧ j' = i)) : ({i', j'} : Finset ι) ≠ {i, j} := by
  intro heq
  have hi' : i' ∈ ({i, j} : Finset ι) := heq ▸ (by simp)
  have hj' : j' ∈ ({i, j} : Finset ι) := heq ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> tauto

lemma dist_add_smul_lt (c v : Space3) {r : ℝ} (hr : 0 < r) :
    dist (c + (r / (2 * (‖v‖ + 1))) • v) c < r := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg v]

theorem fan_gradient_exists (hfan : IsSimplicialFan S u T) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    (hWs : ∀ i j, W i j = W j i)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    ∃ g : Finset ι → Space3, FanGradient T u W g := by

  obtain ⟨τ0, hτ0, -⟩ := hfan.complete 0
  have hSne : S.Nonempty := by
    obtain ⟨a, b, c, -, -, -, he⟩ := Finset.card_eq_three.1 (hfan.card _ hτ0)
    exact ⟨a, hfan.subset _ hτ0 (by rw [he]; simp)⟩

  obtain ⟨d, -, hd0⟩ := exists_avoid_planes isOpen_univ Set.univ_nonempty
    ((S ×ˢ S).image fun p => cross3 (u p.1) (u p.2))
  have hd : ∀ i ∈ S, ∀ j ∈ S, cross3 (u i) (u j) ≠ 0 → vol3 (u i) (u j) d ≠ 0 :=
    fun i hi j hj hN => by
      rw [vol3_eq_inner_cross]
      exact hd0 _ (Finset.mem_image_of_mem (fun p : ι × ι => cross3 (u p.1) (u p.2))
        (show (i, j) ∈ S ×ˢ S from Finset.mem_product.2 ⟨hi, hj⟩)) hN
  have hdS : ∀ i ∈ S, cross3 d (u i) ≠ 0 := by
    intro i hi h0
    obtain ⟨τ, hτ, hiτ⟩ := hused i hi
    obtain ⟨p, q, hpi, hqi, hpq, rfl⟩ := hfan.exists_two_others hτ hiτ
    have hD := hfan.vol3_ne_zero hpi.symm hqi.symm hpq hτ
    have hp : p ∈ S := hfan.subset _ hτ (by simp)
    apply hd i hi p hp (cross3_ne_zero_of_vol3 hD)
    have : vol3 (u i) (u p) d = inner ℝ (cross3 d (u i)) (u p) := by
      rw [inner_cross3]; unfold vol3; ring
    rw [this, h0, inner_zero_left]

  have hex : ∀ τ ∈ T, ∃ x ∈ intCone u τ, GenPt S u d x := by
    intro τ hτ
    have hne : (intCone u τ).Nonempty := by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hfan.card _ hτ)
      exact ⟨_, mem_intCone_three (u := u) hab hac hbc one_pos one_pos one_pos⟩
    obtain ⟨x, hx, hgx, -⟩ := exists_genPt_pair hdS hSne (hfan.isOpen_intCone hτ) hne ∅
      (by simp)
    exact ⟨x, hx, hgx⟩
  choose! xτ hxτ hgxτ using hex

  have hconst : ∀ τ ∈ T, ∀ x ∈ intCone u τ, GenPt S u d x →
      fanPot S u W d x = fanPot S u W d (xτ τ) := by
    intro τ hτ x hx hgx
    obtain ⟨y, hy, -, hpair⟩ := exists_genPt_pair hdS hSne (hfan.isOpen_intCone hτ) ⟨x, hx⟩
      {x, xτ τ} (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [hgx, hgxτ τ hτ])
    have key : ∀ z ∈ intCone u τ, GenPair S u d z y → fanPot S u W d y = fanPot S u W d z := by
      intro z hz hzy
      refine fanPot_eq_of_no_cross hd hWs hker hzy fun i hi j hj hij hW t ht0 ht1 hmem => ?_
      exact hfan.not_mem_edge_of_int hτ (intCone_segment hz hy ht0 ht1)
        (hsupp i hi j hj hij hW) hmem
    rw [← key x hx (hpair x (by simp)), key (xτ τ) (hxτ τ hτ) (hpair _ (by simp))]
  refine ⟨fun τ => fanPot S u W d (xτ τ), ⟨?_, ?_⟩⟩
  ·
    intro τ hτ τ' hτ' k hk hk'
    set P := (S ×ˢ S).filter fun p : ι × ι => p.1 ≠ p.2 ∧ W p.1 p.2 ≠ 0 ∧ p.1 ≠ k ∧ p.2 ≠ k
    have hQ : IsClosed (⋃ p ∈ P, finCone u {p.1, p.2}) :=
      isClosed_biUnion_finset fun p _ => isClosed_finCone u _
    have hkQ : u k ∉ ⋃ p ∈ P, finCone u {p.1, p.2} := by
      simp only [Set.mem_iUnion, not_exists]
      intro p hp hmem
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨h1, h2⟩, hne, hW, hk1, hk2⟩ := hp
      obtain ⟨-, σ, hσ, hp1, hp2⟩ := hsupp _ h1 _ h2 hne hW
      refine hfan.ray_not_mem_finCone ⟨τ, hτ, hk⟩ hσ (B := {p.1, p.2}) ?_ ?_ hmem
      · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      · simp [Ne.symm hk1, Ne.symm hk2]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hQ.isOpen_compl (u k) hkQ
    have hne_int : ∀ σ ∈ T, k ∈ σ → (intCone u σ ∩ Metric.ball (u k) r).Nonempty := by
      intro σ hσ hkσ
      obtain ⟨p, q, hpk, hqk, hpq, rfl⟩ := hfan.exists_two_others hσ hkσ
      set ε := r / (2 * (‖u p + u q‖ + 1))
      have hε : 0 < ε := by positivity
      refine ⟨(1 : ℝ) • u k + ε • u p + ε • u q,
        mem_intCone_three hpk.symm hqk.symm hpq one_pos hε hε, ?_⟩
      have : (1 : ℝ) • u k + ε • u p + ε • u q = u k + ε • (u p + u q) := by module
      rw [Metric.mem_ball, this]
      exact dist_add_smul_lt _ _ hr
    obtain ⟨x, ⟨hx, hxb⟩, hgx, -⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ).inter Metric.isOpen_ball) (hne_int τ hτ hk) ∅ (by simp)
    obtain ⟨y, ⟨hy, hyb⟩, -, hpair⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ').inter Metric.isOpen_ball) (hne_int τ' hτ' hk') {x}
      (by simpa using hgx)
    have hxy := hpair x (Finset.mem_singleton_self x)
    show inner ℝ (u k) (fanPot S u W d (xτ τ)) = inner ℝ (u k) (fanPot S u W d (xτ τ'))
    rw [← hconst τ hτ x hx hgx, ← hconst τ' hτ' y hy hxy.2.1, eq_comm, ← sub_eq_zero,
      ← inner_sub_right,
      fanPot_sub hd hWs hker hxy, inner_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_right]
    by_cases hik : i = k
    · subst hik; rw [real_inner_comm, inner_cross3_left, mul_zero]
    by_cases hjk : j = k
    · subst hjk; rw [real_inner_comm, inner_cross3_right, mul_zero]
    by_cases hij : i = j
    · subst hij; rw [cross3_self, inner_zero_right, mul_zero]
    by_cases hW : W i j = 0
    · simp [hW]
    have : wedgeCross (u i) (u j) x y = 0 := by
      by_contra h
      obtain ⟨t, ht0, ht1, α, β, hα, hβ, he⟩ := wedgeCross_ne_zero h
      have hmem : x + t • (y - x) ∈ Metric.ball (u k) r :=
        (convex_ball (u k) r).add_smul_sub_mem hxb hyb ⟨ht0, ht1⟩
      apply hball hmem
      simp only [Set.mem_iUnion]
      exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hij, hW, hik, hjk⟩,
        by rw [he]; exact mem_finCone_pair hij hα hβ⟩
    simp [this]
  ·
    intro τ hτ τ' hτ' hne i hi j hj hij hi' hj' b hb hbi hbj
    obtain ⟨a, hai, haj, rfl⟩ := hfan.exists_third hτ hi hj hij
    obtain ⟨b', hb'i, hb'j, rfl⟩ := hfan.exists_third hτ' hi' hj' hij
    have hbb : b = b' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h
      · exact absurd h hbi
      · exact absurd h hbj
      · exact h
    subst hbb
    have hab : a ≠ b := fun h => hne (by rw [h])
    have hiS : i ∈ S := hfan.subset _ hτ (by simp)
    have hjS : j ∈ S := hfan.subset _ hτ (by simp)
    have hPa := hfan.vol3_ne_zero hij hai.symm haj.symm hτ
    have hPb := hfan.vol3_ne_zero hij hbi.symm hbj.symm hτ'
    have hopp := hfan.opposite_sides hij hai haj hbi hbj hab hτ hτ'
    have hN : cross3 (u i) (u j) ≠ 0 := cross3_ne_zero_of_vol3 hPa
    have hNpos : 0 < vol3 (u i) (u j) (cross3 (u i) (u j)) := vol3_cross_pos hN
    have hN'pos : 0 < vol3 (u j) (u i) (cross3 (u j) (u i)) :=
      vol3_cross_pos (by rw [cross3_swap]; exact neg_ne_zero.2 hN)

    set P := (S ×ˢ S).filter fun p : ι × ι =>
      p.1 ≠ p.2 ∧ W p.1 p.2 ≠ 0 ∧ ({p.1, p.2} : Finset ι) ≠ {i, j}
    have hQ : IsClosed (⋃ p ∈ P, finCone u {p.1, p.2}) :=
      isClosed_biUnion_finset fun p _ => isClosed_finCone u _
    have hmQ : u i + u j ∉ ⋃ p ∈ P, finCone u {p.1, p.2} := by
      simp only [Set.mem_iUnion, not_exists]
      intro p hp hmem
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨h1, h2⟩, hne', hW, hpair⟩ := hp
      exact hfan.edge_mid_not_mem ⟨hij, _, hτ, by simp, by simp⟩ (hsupp _ h1 _ h2 hne' hW)
        hpair hmem
    set O := (⋃ p ∈ P, finCone u {p.1, p.2})ᶜ ∩
      {w | 0 < vol3 w (u j) (cross3 (u i) (u j))} ∩ {w | 0 < vol3 (u i) w (cross3 (u i) (u j))} ∩
      {w | 0 < vol3 w (u i) (cross3 (u j) (u i))} ∩ {w | 0 < vol3 (u j) w (cross3 (u j) (u i))}
    have hO : IsOpen O :=
      (((hQ.isOpen_compl.inter (isOpen_lt continuous_const (continuous_vol3_left _ _))).inter
        (isOpen_lt continuous_const (continuous_vol3_mid _ _))).inter
        (isOpen_lt continuous_const (continuous_vol3_left _ _))).inter
        (isOpen_lt continuous_const (continuous_vol3_mid _ _))
    have hmO : u i + u j ∈ O := by
      refine ⟨⟨⟨⟨hmQ, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · show 0 < vol3 (u i + u j) (u j) (cross3 (u i) (u j))
        have : vol3 (u i + u j) (u j) (cross3 (u i) (u j)) =
            vol3 (u i) (u j) (cross3 (u i) (u j)) := by
          simp only [vol3, PiLp.add_apply]; ring
        rw [this]; exact hNpos
      · show 0 < vol3 (u i) (u i + u j) (cross3 (u i) (u j))
        have : vol3 (u i) (u i + u j) (cross3 (u i) (u j)) =
            vol3 (u i) (u j) (cross3 (u i) (u j)) := by
          simp only [vol3, PiLp.add_apply]; ring
        rw [this]; exact hNpos
      · show 0 < vol3 (u i + u j) (u i) (cross3 (u j) (u i))
        have : vol3 (u i + u j) (u i) (cross3 (u j) (u i)) =
            vol3 (u j) (u i) (cross3 (u j) (u i)) := by
          simp only [vol3, PiLp.add_apply]; ring
        rw [this]; exact hN'pos
      · show 0 < vol3 (u j) (u i + u j) (cross3 (u j) (u i))
        have : vol3 (u j) (u i + u j) (cross3 (u j) (u i)) =
            vol3 (u j) (u i) (cross3 (u j) (u i)) := by
          simp only [vol3, PiLp.add_apply]; ring
        rw [this]; exact hN'pos
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hmO
    have hne_int : ∀ c, c ≠ i → c ≠ j → ({i, j, c} : Finset ι) ∈ T →
        (intCone u {i, j, c} ∩ Metric.ball (u i + u j) r).Nonempty := by
      intro c hci hcj _
      set ε := r / (2 * (‖u c‖ + 1))
      have hε : 0 < ε := by positivity
      refine ⟨(1 : ℝ) • u i + (1 : ℝ) • u j + ε • u c,
        mem_intCone_three hij hci.symm hcj.symm one_pos one_pos hε, ?_⟩
      have : (1 : ℝ) • u i + (1 : ℝ) • u j + ε • u c = (u i + u j) + ε • u c := by module
      rw [Metric.mem_ball, this]
      exact dist_add_smul_lt _ _ hr
    obtain ⟨x, ⟨hx, hxb⟩, hgx, -⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ).inter Metric.isOpen_ball) (hne_int a hai haj hτ) ∅ (by simp)
    obtain ⟨y, ⟨hy, hyb⟩, -, hpair⟩ := exists_genPt_pair hdS hSne
      ((hfan.isOpen_intCone hτ').inter Metric.isOpen_ball) (hne_int b hbi hbj hτ') {x}
      (by simpa using hgx)
    have hxy := hpair x (Finset.mem_singleton_self x)
    have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • (y - x) ∈ O := fun t ht0 ht1 =>
      hball ((convex_ball _ r).add_smul_sub_mem hxb hyb ⟨ht0, ht1⟩)

    have hsum : fanPot S u W d y - fanPot S u W d x =
        (-(1 / 2) * W i j * wedgeCross (u i) (u j) x y) • cross3 (u i) (u j) +
        (-(1 / 2) * W j i * wedgeCross (u j) (u i) x y) • cross3 (u j) (u i) := by
      rw [fanPot_sub hd hWs hker hxy]
      rw [← double_sum_single S hiS hjS ((-(1 / 2) * W i j * wedgeCross (u i) (u j) x y) •
          cross3 (u i) (u j)),
        ← double_sum_single S hjS hiS ((-(1 / 2) * W j i * wedgeCross (u j) (u i) x y) •
          cross3 (u j) (u i)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i' hi' => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      by_cases h1 : i' = i ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := h1
        rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => hij h.1), add_zero]
      by_cases h2 : i' = j ∧ j' = i
      · obtain ⟨rfl, rfl⟩ := h2
        rw [if_neg h1, if_pos ⟨rfl, rfl⟩, zero_add]
      rw [if_neg h1, if_neg h2, add_zero]
      by_cases hij' : i' = j'
      · subst hij'; rw [cross3_self, smul_zero]
      by_cases hW : W i' j' = 0
      · simp [hW]
      have : wedgeCross (u i') (u j') x y = 0 := by
        by_contra h
        obtain ⟨t, ht0, ht1, α, β, hα, hβ, he⟩ := wedgeCross_ne_zero h
        apply (hseg t ht0 ht1).1.1.1.1
        simp only [Set.mem_iUnion]
        exact ⟨(i', j'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi', hj'⟩, hij', hW,
          pair_ne_of hij' h1 h2⟩, by rw [he]; exact mem_finCone_pair hij' hα hβ⟩
      simp [this]
    have hsegij : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 < vol3 (x + t • (y - x)) (u j) (cross3 (u i) (u j)) ∧
        0 < vol3 (u i) (x + t • (y - x)) (cross3 (u i) (u j)) :=
      fun t ht0 ht1 => ⟨(hseg t ht0 ht1).1.1.1.2, (hseg t ht0 ht1).1.1.2⟩
    have hsegji : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 < vol3 (x + t • (y - x)) (u i) (cross3 (u j) (u i)) ∧
        0 < vol3 (u j) (x + t • (y - x)) (cross3 (u j) (u i)) :=
      fun t ht0 ht1 => ⟨(hseg t ht0 ht1).1.2, (hseg t ht0 ht1).2⟩
    have hxs := ((mem_intCone_three_iff hij hai.symm haj.symm hPa x).1 hx).2.2
    have hys := ((mem_intCone_three_iff hij hbi.symm hbj.symm hPb y).1 hy).2.2
    have hswap : ∀ z, vol3 (u j) (u i) z = -vol3 (u i) (u j) z := fun z => by unfold vol3; ring
    show fanPot S u W d (xτ {i, j, b}) - fanPot S u W d (xτ {i, j, a}) =
      (-W i j) • orientedCross (u i) (u j) (u b)
    rw [← hconst _ hτ x hx hgx, ← hconst _ hτ' y hy hxy.2.1, hsum, hWs j i, cross3_swap (u i) (u j)]
    rcases hPb.lt_or_gt with hPbneg | hPbpos
    ·
      have hPapos : 0 < vol3 (u i) (u j) (u a) := by
        by_contra h; push_neg at h; nlinarith [mul_nonneg_of_nonpos_of_nonpos h hPbneg.le]
      have hx0 : 0 < vol3 (u i) (u j) x := by
        rcases div_pos_iff.1 hxs with h | h
        · exact h.1
        · exact absurd h.2 (not_lt.2 hPapos.le)
      have hy0 : vol3 (u i) (u j) y < 0 := by
        rcases div_pos_iff.1 hys with h | h
        · exact absurd h.2 (not_lt.2 hPbneg.le)
        · exact h.1
      rw [wedgeCross_eq_neg_one hx0 hy0 hsegij,
        wedgeCross_eq_one (by rw [hswap]; linarith) (by rw [hswap]; linarith) hsegji]
      unfold orientedCross
      rw [if_neg (not_lt.2 hPbneg.le), cross3_swap (u i) (u j)]
      module
    ·
      have hPaneg : vol3 (u i) (u j) (u a) < 0 := by
        by_contra h; push_neg at h; nlinarith [mul_nonneg h hPbpos.le]
      have hx0 : vol3 (u i) (u j) x < 0 := by
        rcases div_pos_iff.1 hxs with h | h
        · exact absurd h.2 (not_lt.2 hPaneg.le)
        · exact h.1
      have hy0 : 0 < vol3 (u i) (u j) y := by
        rcases div_pos_iff.1 hys with h | h
        · exact h.1
        · exact absurd h.2 (not_lt.2 hPbpos.le)
      rw [wedgeCross_eq_one hx0 hy0 hsegij,
        wedgeCross_eq_neg_one (by rw [hswap]; linarith) (by rw [hswap]; linarith) hsegji]
      unfold orientedCross
      rw [if_pos hPbpos]
      module

end

end FanGradientExists
section FacetFrame

open scoped BigOperators Real

noncomputable section

open Classical Real

lemma exists_frame {a : Space3} (ha : ‖a‖ = 1) : ∃ e1 e2 : Space3,
    inner ℝ e1 a = 0 ∧ inner ℝ e2 a = 0 ∧
    (∀ x : Space3, x = inner ℝ a x • a + inner ℝ e1 x • e1 + inner ℝ e2 x • e2) ∧
    (∀ x y : Space3, vol3 a x y = inner ℝ e1 x * inner ℝ e2 y - inner ℝ e2 x * inner ℝ e1 y) := by
  obtain ⟨n, hn0, hna, -⟩ := exists_orth_pair a a
  set e := ‖n‖⁻¹ • n with he_def
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn0
  have hE : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he_def, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnpos.ne']; norm_num
  have hP : inner ℝ a e = 0 := by
    rw [he_def, inner_smul_right, real_inner_comm, hna, mul_zero]
  have hA : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hP' : inner ℝ e a = 0 := by rw [real_inner_comm]; exact hP
  rw [inner_eq_coords] at hE hP hA
  refine ⟨e, cross3 a e, hP', inner_cross3_left a e, fun x => ?_, fun x y => ?_⟩
  · ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coords]
    fin_cases k
    · simp only [Fin.zero_eta, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]
      linear_combination (-(x 0) * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) + (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e 0) * hA +
        (-(x 0) + (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * a 0) * hE +
        (x 0 * (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) - (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * a 0 - (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * e 0) * hP
    · simp only [Fin.mk_one, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]
      linear_combination (-(x 1) * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) + (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e 1) * hA +
        (-(x 1) + (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * a 1) * hE +
        (x 1 * (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) - (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * a 1 - (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * e 1) * hP
    · simp only [Fin.reduceFinMk, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]
      linear_combination (-(x 2) * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) + (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e 2) * hA +
        (-(x 2) + (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * a 2) * hE +
        (x 2 * (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) - (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * a 2 - (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * e 2) * hP
  · simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two, vol3]
    linear_combination (norm := skip) (-(vol3 a x y)) * hE + (vol3 e x y) * hP
    simp only [vol3]; ring

def planeC (e1 e2 x : Space3) : ℂ := ⟨inner ℝ e1 x, inner ℝ e2 x⟩

section Frame

variable {a e1 e2 : Space3}
  (hC : ∀ x : Space3, x = inner ℝ a x • a + inner ℝ e1 x • e1 + inner ℝ e2 x • e2)
  (hV : ∀ x y : Space3, vol3 a x y = inner ℝ e1 x * inner ℝ e2 y - inner ℝ e2 x * inner ℝ e1 y)

include hC in
lemma frame_inner (x y : Space3) : inner ℝ x y =
    inner ℝ a x * inner ℝ a y + inner ℝ e1 x * inner ℝ e1 y + inner ℝ e2 x * inner ℝ e2 y := by
  conv_lhs => rw [hC x]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]

include hC in
lemma planeC_norm_sq (x : Space3) : ‖planeC e1 e2 x‖ ^ 2 = ‖x‖ ^ 2 - inner ℝ a x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq, frame_inner hC x x]
  simp only [planeC]
  ring

include hC in
lemma planeC_norm_of_unit {x : Space3} (hx : ‖x‖ = 1) :
    ‖planeC e1 e2 x‖ = √(1 - inner ℝ a x ^ 2) := by
  have := planeC_norm_sq hC x
  rw [hx, one_pow] at this
  rw [← this, Real.sqrt_sq (norm_nonneg _)]

lemma planeC_re_im (x : Space3) :
    ‖planeC e1 e2 x‖ * Real.cos (Complex.arg (planeC e1 e2 x)) = inner ℝ e1 x ∧
      ‖planeC e1 e2 x‖ * Real.sin (Complex.arg (planeC e1 e2 x)) = inner ℝ e2 x :=
  ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

include hV in

lemma sin_arg_sub (x y : Space3) :
    Real.sin (Complex.arg (planeC e1 e2 y) - Complex.arg (planeC e1 e2 x)) *
      (‖planeC e1 e2 x‖ * ‖planeC e1 e2 y‖) = vol3 a x y := by
  obtain ⟨h1, h2⟩ := planeC_re_im (e1 := e1) (e2 := e2) x
  obtain ⟨h3, h4⟩ := planeC_re_im (e1 := e1) (e2 := e2) y
  rw [hV, ← h1, ← h2, ← h3, ← h4, Real.sin_sub]
  ring

include hC in

lemma cos_arg_sub (x y : Space3) :
    Real.cos (Complex.arg (planeC e1 e2 y) - Complex.arg (planeC e1 e2 x)) *
      (‖planeC e1 e2 x‖ * ‖planeC e1 e2 y‖) = inner ℝ x y - inner ℝ a x * inner ℝ a y := by
  obtain ⟨h1, h2⟩ := planeC_re_im (e1 := e1) (e2 := e2) x
  obtain ⟨h3, h4⟩ := planeC_re_im (e1 := e1) (e2 := e2) y
  rw [frame_inner hC x y, ← h1, ← h2, ← h3, ← h4, Real.cos_sub]
  ring

include hC in

lemma frame_ext {v w : Space3} (h0 : inner ℝ a v = inner ℝ a w) (h1 : inner ℝ e1 v = inner ℝ e1 w)
    (h2 : inner ℝ e2 v = inner ℝ e2 w) : v = w := by
  rw [hC v, hC w, h0, h1, h2]

end Frame

end

end FacetFrame
section CircleOrder

open scoped BigOperators Real

noncomputable section

open Classical Real Finset

lemma exists_sorted_enum {ι : Type*} {N : Finset ι} (hN : N.Nonempty) (φ : ι → ℝ)
    (hinj : Set.InjOn φ N) :
    ∃ e : ℕ → ι, (∀ m < N.card, e m ∈ N) ∧
      (∀ m < N.card, ∀ m' < N.card, m < m' → φ (e m) < φ (e m')) ∧
      (∀ j ∈ N, ∃ m < N.card, e m = j) := by
  set s := N.image φ with hs_def
  have hs : s.card = N.card := Finset.card_image_of_injOn hinj
  set f := s.orderEmbOfFin hs
  have hmem : ∀ m : Fin N.card, ∃ j ∈ N, φ j = f m := fun m =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem s hs m)
  choose g hgN hgφ using hmem
  have hpos : 0 < N.card := Finset.card_pos.2 hN
  refine ⟨fun m => if h : m < N.card then g ⟨m, h⟩ else g ⟨0, hpos⟩, ?_, ?_, ?_⟩
  · intro m hm
    simp only [hm, dif_pos]
    exact hgN _
  · intro m hm m' hm' hlt
    simp only [hm, hm', dif_pos, hgφ]
    exact f.strictMono (Fin.mk_lt_mk.2 hlt)
  · intro j hj
    have : φ j ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem φ hj
    obtain ⟨m, hm⟩ := this
    refine ⟨m, m.2, ?_⟩
    simp only [m.2, dif_pos, Fin.eta]
    exact hinj (hgN m) hj (by rw [hgφ, hm])

lemma sin_pos_lt_pi_of_lt_two_pi {x : ℝ} (h2 : x ≤ 2 * π) (hs : 0 < Real.sin x) :
    x < π := by
  by_contra hc
  push_neg at hc
  have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := x - 2 * π) (by linarith) (by linarith)
  rw [Real.sin_sub_two_pi] at this
  linarith

lemma sin_pos_lt_neg_pi {x : ℝ} (h0 : x < 0) (hs : 0 < Real.sin x) :
    x < -π := by
  have := sin_pos_lt_pi_of_lt_two_pi (x := x + 2 * π) (by linarith)
    (by rwa [Real.sin_add_two_pi])
  linarith

lemma sin_pos_of_lt_neg_pi {x : ℝ} (h1 : x < -π) (h2 : -(2 * π) < x) : 0 < Real.sin x := by
  rw [← Real.sin_add_two_pi]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma circle_cycle {ι : Type*} {N : Finset ι} (hN : N.Nonempty) (φ : ι → ℝ)
    (hφ : ∀ j ∈ N, -π < φ j ∧ φ j ≤ π) (hinj : Set.InjOn φ N)
    (hnext : ∀ j ∈ N, ∃ b ∈ N, 0 < Real.sin (φ b - φ j) ∧
      ∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ j) ∧ 0 < Real.sin (φ b - φ l))) :
    ∃ (k : ℕ) (e : ℕ → ι) (θ : ℕ → ℝ), ValidGaps k θ ∧ (∀ m < k, e m ∈ N) ∧
      (∀ m < k, ∀ m' < k, e m = e m' → m = m') ∧ (∀ j ∈ N, ∃ m < k, e m = j) ∧
      (∀ m < k, ∃ n : ℤ, θ m = φ (e ((m + 1) % k)) - φ (e m) + n * (2 * π)) ∧
      (∀ m < k, ∀ b ∈ N, 0 < Real.sin (φ b - φ (e m)) →
        (∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ (e m)) ∧ 0 < Real.sin (φ b - φ l))) →
          b = e ((m + 1) % k)) ∧
      (∀ ψ : ℝ, -π < ψ → ψ ≤ π → ∃ m < k, ∃ t : ℝ, 0 ≤ t ∧ t ≤ θ m ∧
        ∃ n : ℤ, ψ = φ (e m) + t + n * (2 * π)) := by
  obtain ⟨e, heN, hmono, hsurj⟩ := exists_sorted_enum hN φ hinj
  set k := N.card with hk_def
  have hkpos : 0 < k := Finset.card_pos.2 hN
  set F : ℕ → ℝ := fun m => φ (e m) with hF
  have hFr : ∀ m < k, -π < F m ∧ F m ≤ π := fun m hm => hφ _ (heN m hm)
  have hFle : ∀ m < k, ∀ m' < k, m ≤ m' → F m ≤ F m' := by
    intro m hm m' hm' hle
    rcases hle.lt_or_eq with h | h
    · exact (hmono m hm m' hm' h).le
    · rw [h]
  have heinj : ∀ m < k, ∀ m' < k, e m = e m' → m = m' := by
    intro m hm m' hm' he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hmono m hm m' hm' h; rw [he] at this; exact lt_irrefl _ this
    · have := hmono m' hm' m hm h; rw [he] at this; exact lt_irrefl _ this

  have hsucc_lt : ∀ m < k, (m + 1) % k < k := fun m _ => Nat.mod_lt _ hkpos

  have key : ∀ m < k, ∀ b ∈ N, 0 < Real.sin (φ b - φ (e m)) →
      (∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ (e m)) ∧ 0 < Real.sin (φ b - φ l))) →
        b = e ((m + 1) % k) := by
    intro m hm b hb hsb hnone
    obtain ⟨m', hm', rfl⟩ := hsurj b hb
    have hmm' : m' ≠ m := by
      rintro rfl; simp at hsb
    by_contra hne
    have hm'n : m' ≠ (m + 1) % k := fun h => hne (by rw [h])
    apply hnone (e ((m + 1) % k)) (heN _ (hsucc_lt m hm))
    have hb1 := hFr m' hm'
    have hj1 := hFr m hm
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hm'n ⊢
      have hn1 := hFr (m + 1) hlt
      have hjn : F m < F (m + 1) := hmono m hm (m + 1) hlt (by omega)
      rcases Nat.lt_or_gt_of_ne hm'n with h1 | h1
      ·
        have h2 : m' < m := by omega
        have hbj : F m' < F m := hmono m' hm' m hm h2
        have hd := sin_pos_lt_neg_pi (x := F m' - F m) (by linarith) hsb
        refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
          sin_pos_of_lt_neg_pi (by linarith) (by linarith)⟩
      · have hnb : F (m + 1) < F m' := hmono (m + 1) hlt m' hm' h1
        have hd := sin_pos_lt_pi_of_lt_two_pi (x := F m' - F m) (by linarith) hsb
        exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
    · have hmk : m + 1 = k := by omega
      rw [hmk, Nat.mod_self] at hm'n ⊢
      have h0 := hFr 0 hkpos
      have h2 : 0 < m' := Nat.pos_of_ne_zero hm'n
      have h3 : m' < m := by omega
      have hnb : F 0 < F m' := hmono 0 hkpos m' hm' h2
      have hbj : F m' < F m := hmono m' hm' m hm h3
      have hd := sin_pos_lt_neg_pi (x := F m' - F m) (by linarith) hsb
      exact ⟨sin_pos_of_lt_neg_pi (by linarith) (by linarith),
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

  set θ : ℕ → ℝ := fun m => if m + 1 < k then F (m + 1) - F m else F 0 - F m + 2 * π with hθ
  have hθcong : ∀ m < k, ∃ n : ℤ, θ m = φ (e ((m + 1) % k)) - φ (e m) + n * (2 * π) := by
    intro m hm
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · refine ⟨0, ?_⟩
      simp only [hθ, hlt, if_true, Nat.mod_eq_of_lt hlt, hF]; simp
    · refine ⟨1, ?_⟩
      have hmk : m + 1 = k := by omega
      simp only [hθ, hmk, Nat.mod_self, hF]; simp
  have hθsin : ∀ m < k, 0 < Real.sin (θ m) := by
    intro m hm
    obtain ⟨b, hb, hsb, hnone⟩ := hnext (e m) (heN m hm)
    have hbe := key m hm b hb hsb hnone
    obtain ⟨n, hn⟩ := hθcong m hm
    rw [hn, ← hbe, Real.sin_add_int_mul_two_pi]
    exact hsb
  have hθpos : ∀ m < k, 0 < θ m ∧ θ m ≤ 2 * π := by
    intro m hm
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · have := hmono m hm (m + 1) hlt (by omega)
      have h1 := hFr m hm
      have h2 := hFr (m + 1) hlt
      simp only [hθ, hlt, if_true]
      constructor <;> linarith
    · have := hFle 0 hkpos m hm (Nat.zero_le _)
      have h1 := hFr m hm
      have h2 := hFr 0 hkpos
      simp only [hθ, show ¬ (m + 1 < k) by omega, if_false]
      constructor <;> linarith
  have hθlt : ∀ m < k, θ m < π := fun m hm =>
    sin_pos_lt_pi_of_lt_two_pi (hθpos m hm).2 (hθsin m hm)
  have hsum : ∑ m ∈ range k, θ m = 2 * π := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', Finset.sum_range_succ]
    have h1 : ∑ m ∈ range k', θ m = ∑ m ∈ range k', (F (m + 1) - F m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have : m + 1 < k := by rw [hk']; simp at hm; omega
      simp only [hθ, this, if_true]
    rw [h1, Finset.sum_range_sub]
    simp only [hθ, show ¬ (k' + 1 < k) by omega, if_false]
    ring
  have hk3 : 3 ≤ k := by
    by_contra hc
    push_neg at hc
    have : ∑ m ∈ range k, θ m < ∑ m ∈ range k, π :=
      Finset.sum_lt_sum_of_nonempty (by simp; omega) fun m hm => hθlt m (Finset.mem_range.1 hm)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
    nlinarith [Real.pi_pos]
  refine ⟨k, e, θ, ⟨hk3, fun m hm => (hθpos m hm).1, hθlt, hsum⟩, heN, heinj, hsurj, hθcong, key,
    ?_⟩

  intro ψ hψ1 hψ2
  have h0 := hFr 0 hkpos
  by_cases hψ0 : ψ < F 0
  · refine ⟨k - 1, by omega, ψ + 2 * π - F (k - 1), ?_, ?_, -1, by push_cast; ring⟩
    · have := hFr (k - 1) (by omega); linarith
    · simp only [hθ, show ¬ (k - 1 + 1 < k) by omega, if_false]
      linarith
  · push_neg at hψ0
    set A := (range k).filter (fun m => F m ≤ ψ) with hA
    have hAne : A.Nonempty := ⟨0, by simp [hA, hkpos, hψ0]⟩
    set m := A.max' hAne with hm_def
    have hmA : m ∈ A := A.max'_mem hAne
    simp only [hA, Finset.mem_filter, Finset.mem_range] at hmA
    refine ⟨m, hmA.1, ψ - F m, by linarith [hmA.2], ?_, 0, by push_cast; ring⟩
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · simp only [hθ, hlt, if_true]
      have : ¬ (F (m + 1) ≤ ψ) := by
        intro h
        have : m + 1 ∈ A := by simp [hA, hlt, h]
        have := A.le_max' _ this
        omega
      push_neg at this
      linarith
    · simp only [hθ, show ¬ (m + 1 < k) by omega, if_false]
      linarith

end

end CircleOrder
section FanLink

open scoped BigOperators Real

noncomputable section

open Classical Real Finset

variable {ι : Type*} {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}

lemma vol3_self_mid' (a c : Space3) : vol3 a a c = 0 := by unfold vol3; ring

lemma vol3_self_right' (a b : Space3) : vol3 a b b = 0 := by unfold vol3; ring

lemma vol3_self_out' (a b : Space3) : vol3 a b a = 0 := by unfold vol3; ring

lemma IsSimplicialFan.inner_sq_lt_one_of_edge (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) {i j : ι} (hij : FanEdge T i j) : inner ℝ (u i) (u j) ^ 2 < 1 := by
  obtain ⟨hne, τ, hτ, hiτ, hjτ⟩ := hij
  exact hfan.inner_sq_lt_one hu hτ hiτ hjτ hne

lemma ne_of_vol3_pos {a b c : Space3} (h : 0 < vol3 a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [vol3_self_mid'] at h; exact lt_irrefl _ h
  · rw [vol3_self_out'] at h; exact lt_irrefl _ h
  · rw [vol3_self_right'] at h; exact lt_irrefl _ h

lemma ne_idx_of_vol3_pos {i j b : ι} (h : 0 < vol3 (u i) (u j) (u b)) : i ≠ j ∧ i ≠ b ∧ j ≠ b := by
  obtain ⟨h1, h2, h3⟩ := ne_of_vol3_pos h
  exact ⟨fun e => h1 (by rw [e]), fun e => h2 (by rw [e]), fun e => h3 (by rw [e])⟩

lemma IsSimplicialFan.exists_next (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    {i j : ι} (hij : FanEdge T i j) :
    ∃ b, ({i, j, b} : Finset ι) ∈ T ∧ 0 < vol3 (u i) (u j) (u b) := by
  have hc := hfan.inner_sq_lt_one_of_edge hu hij
  obtain ⟨hne, τ, hτ, hiτ, hjτ⟩ := hij
  have hi := hfan.subset τ hτ hiτ
  have hj := hfan.subset τ hτ hjτ
  set n := -cross3 (u i) (u j) with hn_def
  have hn : n ≠ 0 := by
    intro h0
    have h1 : cross3 (u i) (u j) = 0 := neg_eq_zero.1 h0
    have h2 := norm_cross3_sq (u i) (u j)
    rw [h1, hu i hi, hu j hj, norm_zero] at h2
    nlinarith
  have hni : inner ℝ (u i) n = 0 := by
    rw [hn_def, inner_neg_right, real_inner_comm, inner_cross3_left, neg_zero]
  have hnj : inner ℝ (u j) n = 0 := by
    rw [hn_def, inner_neg_right, real_inner_comm, inner_cross3_right, neg_zero]
  obtain ⟨τ', hτ', hiτ', hjτ', b, hbτ', hb⟩ :=
    hfan.exists_cone_other_side hτ hiτ hjτ hne hn hni hnj
  have hv : 0 < vol3 (u i) (u j) (u b) := by
    rw [hn_def, inner_neg_right, real_inner_comm, inner_cross3] at hb
    linarith
  obtain ⟨-, hbi, hbj⟩ := ne_idx_of_vol3_pos hv
  obtain ⟨a, hai, haj, rfl⟩ := hfan.exists_third hτ' hiτ' hjτ' hne
  have hba : b = a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbτ'
    rcases hbτ' with h | h | h
    · exact absurd h.symm hbi
    · exact absurd h.symm hbj
    · exact h
  subst hba
  exact ⟨b, hτ', hv⟩

lemma IsSimplicialFan.no_between (hfan : IsSimplicialFan S u T) {i j b l : ι}
    (hτ : ({i, j, b} : Finset ι) ∈ T) (hv : 0 < vol3 (u i) (u j) (u b)) (hl : FanEdge T i l)
    (h1 : 0 < vol3 (u i) (u j) (u l)) (h2 : 0 < vol3 (u i) (u l) (u b)) : False := by
  obtain ⟨hij, hib, hjb⟩ := ne_idx_of_vol3_pos hv
  set D := vol3 (u i) (u j) (u b)
  set V' := vol3 (u l) (u j) (u b)
  set ε := D / (2 * (|V'| + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hεV : ε * |V'| ≤ D / 2 := by
    rw [hε_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg V']
  set z := (1 : ℝ) • u i + ε • u l with hz_def
  have hz : z ∈ intCone u {i, j, b} := by
    rw [mem_intCone_three_iff hij hib hjb hv.ne']
    refine ⟨div_pos ?_ hv, div_pos ?_ hv, div_pos ?_ hv⟩
    · rw [hz_def, vol3_comb_left]
      have := neg_abs_le V'
      nlinarith
    · rw [hz_def, vol3_comb_mid, vol3_self_mid']
      nlinarith
    · rw [hz_def, vol3_comb_right, vol3_self_out']
      nlinarith
  exact hfan.not_mem_edge_of_int hτ hz hl (mem_finCone_pair hl.1 zero_le_one hε.le)

theorem IsSimplicialFan.exists_link_at (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) {i : ι} (hi : i ∈ S) :
    ∃ (k : ℕ) (e : ℕ → ι) (θ : ℕ → ℝ), ValidGaps k θ ∧
      (∀ m < k, e m ∈ S.erase i) ∧
      (∀ m < k, ∀ m' < k, e m = e m' → m = m') ∧
      (∀ m < k, inner ℝ (u i) (u (e m)) ^ 2 < 1) ∧
      (∀ m < k, Real.sin (θ m) * (√(1 - inner ℝ (u i) (u (e m)) ^ 2) *
        √(1 - inner ℝ (u i) (u (e ((m + 1) % k))) ^ 2)) =
          vol3 (u i) (u (e m)) (u (e ((m + 1) % k)))) ∧
      (∀ m < k, Real.cos (θ m) * (√(1 - inner ℝ (u i) (u (e m)) ^ 2) *
        √(1 - inner ℝ (u i) (u (e ((m + 1) % k))) ^ 2)) =
          inner ℝ (u (e m)) (u (e ((m + 1) % k))) -
            inner ℝ (u i) (u (e m)) * inner ℝ (u i) (u (e ((m + 1) % k)))) ∧
      (∀ m < k, ({i, e m, e ((m + 1) % k)} : Finset ι) ∈ T) ∧
      (∀ m < k, 0 < vol3 (u i) (u (e m)) (u (e ((m + 1) % k)))) ∧
      (∀ j b, ({i, j, b} : Finset ι) ∈ T → 0 < vol3 (u i) (u j) (u b) →
        ∃ m < k, e m = j ∧ e ((m + 1) % k) = b) ∧
      (∀ x : Space3, ∃ m < k, ∃ γ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        x = γ • u i + α • u (e m) + β • u (e ((m + 1) % k))) := by
  obtain ⟨e1, e2, he1a, he2a, hC, hV⟩ := exists_frame (hu i hi)
  have haa : inner ℝ (u i) (u i) = 1 := by
    rw [real_inner_self_eq_norm_sq, hu i hi]; norm_num
  set N := S.filter (fun j => FanEdge T i j) with hN_def
  have hmemN : ∀ {j}, j ∈ N ↔ j ∈ S ∧ FanEdge T i j := by intro j; simp [hN_def]
  set z : ι → ℂ := fun j => planeC e1 e2 (u j) with hz_def
  set φ : ι → ℝ := fun j => Complex.arg (z j) with hφ_def
  have hnd : ∀ j ∈ N, inner ℝ (u i) (u j) ^ 2 < 1 := fun j hj =>
    hfan.inner_sq_lt_one_of_edge hu (hmemN.1 hj).2
  have hznorm : ∀ j ∈ N, ‖z j‖ = √(1 - inner ℝ (u i) (u j) ^ 2) := fun j hj =>
    planeC_norm_of_unit hC (hu j (hmemN.1 hj).1)
  have hzpos : ∀ j ∈ N, 0 < ‖z j‖ := fun j hj => by
    rw [hznorm j hj]; exact Real.sqrt_pos.2 (by linarith [hnd j hj])
  have hsinv : ∀ j l, Real.sin (φ l - φ j) * (‖z j‖ * ‖z l‖) = vol3 (u i) (u j) (u l) :=
    fun j l => sin_arg_sub hV (u j) (u l)
  have hcosv : ∀ j l, Real.cos (φ l - φ j) * (‖z j‖ * ‖z l‖) =
      inner ℝ (u j) (u l) - inner ℝ (u i) (u j) * inner ℝ (u i) (u l) :=
    fun j l => cos_arg_sub hC (u j) (u l)
  have hsign : ∀ j ∈ N, ∀ l ∈ N, (0 < Real.sin (φ l - φ j) ↔ 0 < vol3 (u i) (u j) (u l)) := by
    intro j hj l hl
    rw [← hsinv j l]
    have := mul_pos (hzpos j hj) (hzpos l hl)
    exact (mul_pos_iff_of_pos_right this).symm
  have hNne : N.Nonempty := by
    obtain ⟨τ, hτ, hiτ⟩ := hused i hi
    obtain ⟨p, q, hpi, -, -, rfl⟩ := hfan.exists_two_others hτ hiτ
    exact ⟨p, hmemN.2 ⟨hfan.subset _ hτ (by simp), hpi.symm, _, hτ, by simp, by simp⟩⟩
  have hφr : ∀ j ∈ N, -π < φ j ∧ φ j ≤ π := fun j _ =>
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hinj : Set.InjOn φ N := by
    intro j hj l hl hφeq
    by_contra hjl
    have hjN := hmemN.1 hj
    have hlN := hmemN.1 hl
    set r := ‖z l‖ / ‖z j‖ with hr_def
    have hr : 0 < r := div_pos (hzpos l hl) (hzpos j hj)
    obtain ⟨hj1, hj2⟩ := planeC_re_im (e1 := e1) (e2 := e2) (u j)
    obtain ⟨hl1, hl2⟩ := planeC_re_im (e1 := e1) (e2 := e2) (u l)
    have hφeq' : Complex.arg (planeC e1 e2 (u l)) = Complex.arg (planeC e1 e2 (u j)) :=
      hφeq.symm
    have hzj : ‖planeC e1 e2 (u j)‖ ≠ 0 := (hzpos j hj).ne'
    have hre : inner ℝ e1 (u l) = r * inner ℝ e1 (u j) := by
      rw [← hj1, ← hl1, hφeq']; simp only [hr_def, hz_def]; field_simp
    have him : inner ℝ e2 (u l) = r * inner ℝ e2 (u j) := by
      rw [← hj2, ← hl2, hφeq']; simp only [hr_def, hz_def]; field_simp
    set γ := inner ℝ (u i) (u l) - r * inner ℝ (u i) (u j) with hγ
    have hlin : u l = γ • u i + r • u j := by
      apply frame_ext hC
      · simp only [inner_add_right, inner_smul_right, haa, hγ]; ring
      · simp only [inner_add_right, inner_smul_right, he1a, hre]; ring
      · simp only [inner_add_right, inner_smul_right, he2a, him]; ring
    obtain ⟨hij, τ, hτ, hiτ, hjτ⟩ := hjN.2
    obtain ⟨hil, σ, hσ, hiσ, hlσ⟩ := hlN.2
    by_cases hγ0 : 0 ≤ γ
    · apply hfan.ray_not_mem_finCone ⟨σ, hσ, hlσ⟩ hτ (B := {i, j})
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        (by simp; exact ⟨hil.symm, Ne.symm hjl⟩)
      rw [hlin]
      exact mem_finCone_pair hij hγ0 hr.le
    · push_neg at hγ0
      apply hfan.ray_not_mem_finCone ⟨τ, hτ, hjτ⟩ hσ (B := {i, l})
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        (by simp; exact ⟨hij.symm, hjl⟩)
      have : u j = (-γ / r) • u i + (1 / r) • u l := by
        rw [hlin, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        field_simp
        simp
      rw [this]
      exact mem_finCone_pair hil (div_nonneg (by linarith) hr.le) (by positivity)
  have hbN : ∀ {j b}, ({i, j, b} : Finset ι) ∈ T → 0 < vol3 (u i) (u j) (u b) → j ∈ N ∧ b ∈ N := by
    intro j b hT hv
    obtain ⟨hij, hib, -⟩ := ne_idx_of_vol3_pos hv
    exact ⟨hmemN.2 ⟨hfan.subset _ hT (by simp), hij, _, hT, by simp, by simp⟩,
      hmemN.2 ⟨hfan.subset _ hT (by simp), hib, _, hT, by simp, by simp⟩⟩
  have hnone : ∀ {j b}, ({i, j, b} : Finset ι) ∈ T → 0 < vol3 (u i) (u j) (u b) →
      ∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ j) ∧ 0 < Real.sin (φ b - φ l)) := by
    intro j b hT hv l hl ⟨h1, h2⟩
    obtain ⟨hjN, hbN'⟩ := hbN hT hv
    exact hfan.no_between hT hv (hmemN.1 hl).2 ((hsign j hjN l hl).1 h1)
      ((hsign l hl b hbN').1 h2)
  have hnext' : ∀ j ∈ N, ∃ b ∈ N, 0 < Real.sin (φ b - φ j) ∧
      ∀ l ∈ N, ¬ (0 < Real.sin (φ l - φ j) ∧ 0 < Real.sin (φ b - φ l)) := by
    intro j hj
    obtain ⟨b, hbT, hbv⟩ := hfan.exists_next hu (hmemN.1 hj).2
    have hb := (hbN hbT hbv).2
    exact ⟨b, hb, (hsign j hj b hb).2 hbv, hnone hbT hbv⟩
  obtain ⟨k, e, θ, hval, heN, heinj, hsurj, hcong, hkey, hsector⟩ :=
    circle_cycle hNne φ hφr hinj hnext'
  have hkpos : 0 < k := by have := hval.three_le; omega
  have hmodN : ∀ m < k, e ((m + 1) % k) ∈ N := fun m _ => heN _ (Nat.mod_lt _ hkpos)
  have hsucc : ∀ m < k, ({i, e m, e ((m + 1) % k)} : Finset ι) ∈ T ∧
      0 < vol3 (u i) (u (e m)) (u (e ((m + 1) % k))) := by
    intro m hm
    have hj := heN m hm
    obtain ⟨b, hbT, hbv⟩ := hfan.exists_next hu (hmemN.1 hj).2
    have hb := (hbN hbT hbv).2
    have := hkey m hm b hb ((hsign _ hj b hb).2 hbv) (hnone hbT hbv)
    rw [← this]
    exact ⟨hbT, hbv⟩
  refine ⟨k, e, θ, hval, ?_, heinj, fun m hm => hnd _ (heN m hm), ?_, ?_,
    fun m hm => (hsucc m hm).1, fun m hm => (hsucc m hm).2, ?_, ?_⟩
  · intro m hm
    obtain ⟨h1, h2⟩ := hmemN.1 (heN m hm)
    exact Finset.mem_erase.2 ⟨h2.1.symm, h1⟩
  · intro m hm
    obtain ⟨n, hn⟩ := hcong m hm
    rw [hn, Real.sin_add_int_mul_two_pi, ← hznorm _ (heN m hm), ← hznorm _ (hmodN m hm)]
    exact hsinv _ _
  · intro m hm
    obtain ⟨n, hn⟩ := hcong m hm
    rw [hn, Real.cos_add_int_mul_two_pi, ← hznorm _ (heN m hm), ← hznorm _ (hmodN m hm)]
    exact hcosv _ _
  · intro j b hT hv
    obtain ⟨hjN, hbN'⟩ := hbN hT hv
    obtain ⟨m, hm, rfl⟩ := hsurj j hjN
    exact ⟨m, hm, rfl, (hkey m hm b hbN' ((hsign _ hjN _ hbN').2 hv) (hnone hT hv)).symm⟩
  · intro x
    by_cases hx0 : planeC e1 e2 x = 0
    · refine ⟨0, hkpos, inner ℝ (u i) x, 0, 0, le_refl _, le_refl _, ?_⟩
      have h1 : inner ℝ e1 x = 0 := by
        have := congrArg Complex.re hx0; simpa [planeC] using this
      have h2 : inner ℝ e2 x = 0 := by
        have := congrArg Complex.im hx0; simpa [planeC] using this
      apply frame_ext hC
      · simp only [inner_add_right, inner_smul_right, haa]; ring
      · simp only [inner_add_right, inner_smul_right, he1a, h1]; ring
      · simp only [inner_add_right, inner_smul_right, he2a, h2]; ring
    · set ψ := Complex.arg (planeC e1 e2 x) with hψ_def
      obtain ⟨m, hm, t, ht0, htθ, n, hψ⟩ :=
        hsector ψ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
      have hja := heN m hm
      have hjb := hmodN m hm
      obtain ⟨n', hn'⟩ := hcong m hm
      have hθ0 := hval.pos m hm
      have hθπ := hval.lt_pi m hm
      have hθs : 0 < Real.sin (θ m) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
      have hst : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
      have hsθt : 0 ≤ Real.sin (θ m - t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hza := hzpos _ hja
      have hzb := hzpos _ hjb
      set W := ‖planeC e1 e2 x‖ with hW
      have hW0 : 0 ≤ W := norm_nonneg _
      set α := W * Real.sin (θ m - t) / (Real.sin (θ m) * ‖z (e m)‖) with hα
      set β := W * Real.sin t / (Real.sin (θ m) * ‖z (e ((m + 1) % k))‖) with hβ
      refine ⟨m, hm, inner ℝ (u i) x - α * inner ℝ (u i) (u (e m)) -
        β * inner ℝ (u i) (u (e ((m + 1) % k))), α, β, by positivity, by positivity, ?_⟩
      obtain ⟨hx1, hx2⟩ := planeC_re_im (e1 := e1) (e2 := e2) x
      obtain ⟨ha1, ha2⟩ := planeC_re_im (e1 := e1) (e2 := e2) (u (e m))
      obtain ⟨hb1, hb2⟩ := planeC_re_im (e1 := e1) (e2 := e2) (u (e ((m + 1) % k)))
      have hψ' : ψ = (φ (e m) + t) + n * (2 * π) := by rw [hψ]
      have hφb : φ (e ((m + 1) % k)) = (φ (e m) + θ m) + ((-n' : ℤ) : ℝ) * (2 * π) := by
        rw [hn']; push_cast; ring
      have hcψ : Real.cos ψ = Real.cos (φ (e m) + t) := by
        rw [hψ', Real.cos_add_int_mul_two_pi]
      have hsψ : Real.sin ψ = Real.sin (φ (e m) + t) := by
        rw [hψ', Real.sin_add_int_mul_two_pi]
      have hcb : Real.cos (φ (e ((m + 1) % k))) = Real.cos (φ (e m) + θ m) := by
        rw [hφb, Real.cos_add_int_mul_two_pi]
      have hsb : Real.sin (φ (e ((m + 1) % k))) = Real.sin (φ (e m) + θ m) := by
        rw [hφb, Real.sin_add_int_mul_two_pi]
      apply frame_ext hC
      · simp only [inner_add_right, inner_smul_right, haa]; ring
      · simp only [inner_add_right, inner_smul_right, he1a]
        rw [← hx1, ← ha1, ← hb1]
        simp only [hφ_def, hz_def] at hcb
        rw [hcψ, hcb, hα, hβ]
        field_simp
        rw [Real.cos_add, Real.cos_add, Real.sin_sub]
        ring
      · simp only [inner_add_right, inner_smul_right, he2a]
        rw [← hx2, ← ha2, ← hb2]
        simp only [hφ_def, hz_def] at hsb
        rw [hsψ, hsb, hα, hβ]
        field_simp
        rw [Real.sin_add, Real.sin_add, Real.sin_sub]
        ring

lemma sum_rot3 {P : Finset (ι × ι × ι)} (key : ι → ℕ)
    (hrot : ∀ t ∈ P, (t.2.1, t.2.2, t.1) ∈ P)
    (hdist : ∀ t ∈ P, key t.1 ≠ key t.2.1 ∧ key t.1 ≠ key t.2.2 ∧ key t.2.1 ≠ key t.2.2)
    (F : ι → ι → ι → ℝ) :
    ∑ t ∈ P, F t.1 t.2.1 t.2.2 =
      ∑ t ∈ P.filter (fun t => key t.1 < key t.2.1 ∧ key t.1 < key t.2.2),
        (F t.1 t.2.1 t.2.2 + F t.2.1 t.2.2 t.1 + F t.2.2 t.1 t.2.1) := by
  set Q := P.filter (fun t => key t.1 < key t.2.1 ∧ key t.1 < key t.2.2) with hQ
  set B := P.filter (fun t => key t.2.2 < key t.1 ∧ key t.2.2 < key t.2.1) with hB
  set C := P.filter (fun t => key t.2.1 < key t.1 ∧ key t.2.1 < key t.2.2) with hC
  have hrot2 : ∀ t ∈ P, (t.2.2, t.1, t.2.1) ∈ P := fun t ht => hrot _ (hrot t ht)
  have hB' : (P.filter (fun t => ¬ (key t.1 < key t.2.1 ∧ key t.1 < key t.2.2))).filter
      (fun t => key t.2.2 < key t.1 ∧ key t.2.2 < key t.2.1) = B := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun t ht => ?_
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨fun h' => by omega, h⟩
  have hC' : (P.filter (fun t => ¬ (key t.1 < key t.2.1 ∧ key t.1 < key t.2.2))).filter
      (fun t => ¬ (key t.2.2 < key t.1 ∧ key t.2.2 < key t.2.1)) = C := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := hdist t ht
    constructor
    · intro ⟨ha, hb⟩; omega
    · intro h; omega
  have hsplit : ∑ t ∈ P, F t.1 t.2.1 t.2.2 =
      ∑ t ∈ Q, F t.1 t.2.1 t.2.2 + ∑ t ∈ B, F t.1 t.2.1 t.2.2 + ∑ t ∈ C, F t.1 t.2.1 t.2.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not P
      (fun t => key t.1 < key t.2.1 ∧ key t.1 < key t.2.2),
      ← Finset.sum_filter_add_sum_filter_not
      (P.filter (fun t => ¬ (key t.1 < key t.2.1 ∧ key t.1 < key t.2.2)))
      (fun t => key t.2.2 < key t.1 ∧ key t.2.2 < key t.2.1), hB', hC', add_assoc]
  have hBQ : ∑ t ∈ B, F t.1 t.2.1 t.2.2 = ∑ t ∈ Q, F t.2.1 t.2.2 t.1 := by
    symm
    refine Finset.sum_nbij' (fun t => (t.2.1, t.2.2, t.1)) (fun t => (t.2.2, t.1, t.2.1))
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [hQ, hB, Finset.mem_filter] at ht ⊢
      exact ⟨hrot t ht.1, ht.2⟩
    · intro t ht
      simp only [hQ, hB, Finset.mem_filter] at ht ⊢
      exact ⟨hrot2 t ht.1, ht.2⟩
    · intro t _; rfl
    · intro t _; rfl
    · intro t _; rfl
  have hCQ : ∑ t ∈ C, F t.1 t.2.1 t.2.2 = ∑ t ∈ Q, F t.2.2 t.1 t.2.1 := by
    symm
    refine Finset.sum_nbij' (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1))
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [hQ, hC, Finset.mem_filter] at ht ⊢
      exact ⟨hrot2 t ht.1, ht.2.2, ht.2.1⟩
    · intro t ht
      simp only [hQ, hC, Finset.mem_filter] at ht ⊢
      exact ⟨hrot t ht.1, ht.2.2, ht.2.1⟩
    · intro t _; rfl
    · intro t _; rfl
    · intro t _; rfl
  rw [hsplit, hBQ, hCQ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem IsSimplicialFan.exists_links (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) :
    ∃ (k : ι → ℕ) (nbr : ι → ℕ → ι) (θ : ι → ℕ → ℝ) (T' : Finset (ι × ι × ι)),
      (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧ LinkData S u k nbr θ T' ∧
      (∀ i ∈ S, ∀ m < k i, nbr i m ∈ S.erase i) ∧
      (∀ i ∈ S, ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m') ∧
      (∀ i ∈ S, ∀ m < k i, ({i, nbr i m, nbr i ((m + 1) % k i)} : Finset ι) ∈ T) ∧
      (∀ i ∈ S, ∀ m < k i, 0 < vol3 (u i) (u (nbr i m)) (u (nbr i ((m + 1) % k i)))) ∧
      (∀ i ∈ S, ∀ x : Space3, ∃ m < k i, ∃ γ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        x = γ • u i + α • u (nbr i m) + β • u (nbr i ((m + 1) % k i))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ => 0, fun i => (IsEmpty.false i).elim, fun _ _ => 0, ∅, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;> try (intro i; exact (IsEmpty.false i).elim)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intro i; exact (IsEmpty.false i).elim)
    · intro F
      have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun i => (IsEmpty.false i).elim
      simp [hS]
  have hloc := fun i (hi : i ∈ S) => hfan.exists_link_at hu hused hi
  choose! k nbr θ hval hmem hinj hnd hsin hcos hcone hpos hconv hsec using hloc
  set key : ι → ℕ := fun j => if h : j ∈ S then (S.equivFin ⟨j, h⟩ : ℕ) else 0 with hkey
  have hkeyinj : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b := by
    intro a ha b hb hab
    simp only [hkey, ha, hb, dif_pos] at hab
    have := S.equivFin.injective (Fin.ext hab)
    simpa using this
  set P := (S ×ˢ S ×ˢ S).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset ι) ∈ T ∧
    0 < vol3 (u t.1) (u t.2.1) (u t.2.2)) with hP
  have hmemP : ∀ {t : ι × ι × ι}, t ∈ P ↔ ({t.1, t.2.1, t.2.2} : Finset ι) ∈ T ∧
      0 < vol3 (u t.1) (u t.2.1) (u t.2.2) := by
    intro t
    simp only [hP, Finset.mem_filter, Finset.mem_product]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨hfan.subset _ h.1 (by simp), hfan.subset _ h.1 (by simp),
        hfan.subset _ h.1 (by simp)⟩, h⟩
  set T' := P.filter (fun t => key t.1 < key t.2.1 ∧ key t.1 < key t.2.2) with hT'
  have hflagP : ∀ F : ι → ι → ι → ℝ,
      ∑ i ∈ S, ∑ m ∈ range (k i), F i (nbr i m) (nbr i ((m + 1) % k i)) =
        ∑ t ∈ P, F t.1 t.2.1 t.2.2 := by
    intro F
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => (a.1, nbr a.1 a.2, nbr a.1 ((a.2 + 1) % k a.1)))
      ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_sigma, Finset.mem_range] at ha
      exact hmemP.2 ⟨hcone a.1 ha.1 a.2 ha.2, hpos a.1 ha.1 a.2 ha.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_sigma, Finset.mem_range] at ha hb
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2, -⟩ := hab
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at h1 h2 ha hb
      subst h1
      have := hinj a1 ha.1 a2 ha.2 b2 hb.2 h2
      subst this
      rfl
    · intro t ht
      obtain ⟨hT, hv⟩ := hmemP.1 ht
      have ha : t.1 ∈ S := hfan.subset _ hT (by simp)
      obtain ⟨m, hm, h1, h2⟩ := hconv t.1 ha t.2.1 t.2.2 hT hv
      refine ⟨⟨t.1, m⟩, Finset.mem_sigma.2 ⟨ha, Finset.mem_range.2 hm⟩, ?_⟩
      simp only [h1, h2]
    · intro a _; rfl
  refine ⟨k, nbr, θ, T', hval, ⟨hnd, ?_, hsin, hcos, ?_, ?_⟩, hmem, hinj, hcone, hpos, hsec⟩
  · intro i hi m hm
    exact (Real.sin_pos_of_pos_of_lt_pi ((hval i hi).pos m hm) ((hval i hi).lt_pi m hm)).ne'
  · intro t ht
    obtain ⟨hT, hv⟩ := hmemP.1 (Finset.mem_filter.1 ht).1
    obtain ⟨h12, h13, h23⟩ := ne_idx_of_vol3_pos hv
    exact ⟨hfan.inner_sq_lt_one hu hT (by simp) (by simp) h12,
      hfan.inner_sq_lt_one hu hT (by simp) (by simp) h13,
      hfan.inner_sq_lt_one hu hT (by simp) (by simp) h23⟩
  · intro F
    rw [hflagP F]
    refine sum_rot3 key ?_ ?_ F
    · intro t ht
      obtain ⟨hT, hv⟩ := hmemP.1 ht
      refine hmemP.2 ⟨?_, ?_⟩
      · have : ({t.2.1, t.2.2, t.1} : Finset ι) = {t.1, t.2.1, t.2.2} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        simpa only [this] using hT
      · simpa only [vol3_cyc] using hv
    · intro t ht
      obtain ⟨hT, hv⟩ := hmemP.1 ht
      obtain ⟨h12, h13, h23⟩ := ne_idx_of_vol3_pos hv
      have h1 : t.1 ∈ S := hfan.subset _ hT (by simp)
      have h2 : t.2.1 ∈ S := hfan.subset _ hT (by simp)
      have h3 : t.2.2 ∈ S := hfan.subset _ hT (by simp)
      exact ⟨fun h => h12 (hkeyinj _ h1 _ h2 h), fun h => h13 (hkeyinj _ h1 _ h3 h),
        fun h => h23 (hkeyinj _ h2 _ h3 h)⟩

end

end FanLink
section RegularFan

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

namespace RegularFan

variable {ι : Type*} (S : Finset ι) (v : ι → Space3) (u : ι → ℝ)

def Feas (a : Space3) : Prop := ∀ m ∈ S, inner ℝ a (v m) ≤ u m

def act (a : Space3) : Finset ι := S.filter (fun m => inner ℝ a (v m) = u m)

def Generic : Prop := ∀ a : Space3, LinearIndependent ℝ (fun m : act S v u a => v m)

def PosSpan : Prop := ∀ d : Space3, d ≠ 0 → ∃ m ∈ S, 0 < inner ℝ d (v m)

def cones : Finset (Finset ι) :=
  S.powerset.filter (fun τ => τ.card = 3 ∧ ∃ a, Feas S v u a ∧ act S v u a = τ)

variable {S v u}

lemma act_subset (a : Space3) : act S v u a ⊆ S := Finset.filter_subset _ _

lemma mem_act {a : Space3} {m : ι} : m ∈ act S v u a ↔ m ∈ S ∧ inner ℝ a (v m) = u m := by
  simp [act]

lemma mem_cones_of {a : Space3} (ha : Feas S v u a) (h3 : (act S v u a).card = 3) :
    act S v u a ∈ cones S v u := by
  simp only [cones, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨act_subset a, h3, a, ha, rfl⟩

lemma card_act_le (hgen : Generic S v u) (a : Space3) : (act S v u a).card ≤ 3 := by
  have := (hgen a).fintype_card_le_finrank
  simpa [finrank_euclideanSpace_fin] using this

lemma exists_perp (A : Finset ι) (hA : A.card < 3) :
    ∃ d : Space3, d ≠ 0 ∧ ∀ m ∈ A, inner ℝ d (v m) = 0 := by
  set K : Submodule ℝ Space3 := Submodule.span ℝ ((A.image v : Finset Space3) : Set Space3)
  have hK : K ≠ ⊤ := by
    intro hK
    have h1 := finrank_span_finset_le_card (R := ℝ) (A.image v)
    have h2 : Set.finrank ℝ ((A.image v : Finset Space3) : Set Space3) = 3 := by
      unfold Set.finrank
      change Module.finrank ℝ K = 3
      rw [hK, finrank_top, finrank_euclideanSpace_fin]
    have h3 := Finset.card_image_le (s := A) (f := v)
    omega
  have hKo : Kᗮ ≠ ⊥ := fun h => hK (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
  refine ⟨d, hd0, fun m hm => ?_⟩
  have hvm : v m ∈ K := Submodule.subset_span (by simp; exact ⟨m, hm, rfl⟩)
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal hvm hd

lemma exists_dual {A : Finset ι} (hli : LinearIndependent ℝ (fun m : A => v m)) {k : ι}
    (hk : k ∈ A) : ∃ d : Space3, inner ℝ d (v k) = 1 ∧ ∀ m ∈ A, m ≠ k → inner ℝ d (v m) = 0 := by
  set w : A → Space3 := fun m => v m
  set K : Submodule ℝ Space3 := Submodule.span ℝ (w '' {x | x ≠ ⟨k, hk⟩})
  have hnot : w ⟨k, hk⟩ ∉ K := hli.notMem_span_image (by simp)
  obtain ⟨y, hy, z, hz, hyz⟩ := K.exists_add_mem_mem_orthogonal (v k)
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hnot
    simp only [add_zero] at hyz
    change v k ∈ K
    rw [hyz]; exact hy
  have hzk : inner ℝ z (v k) = ‖z‖ ^ 2 := by
    rw [hyz, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm,
      Submodule.inner_right_of_mem_orthogonal hy hz, zero_add]
  have hn : ‖z‖ ^ 2 ≠ 0 := by positivity
  refine ⟨(‖z‖ ^ 2)⁻¹ • z, ?_, fun m hm hmk => ?_⟩
  · rw [real_inner_smul_left, hzk, inv_mul_cancel₀ hn]
  · have hvm : v m ∈ K := Submodule.subset_span ⟨⟨m, hm⟩, by simpa using hmk, rfl⟩
    rw [real_inner_smul_left, real_inner_comm, Submodule.inner_right_of_mem_orthogonal hvm hz,
      mul_zero]

lemma eventually_feas {a d : Space3} (ha : Feas S v u a)
    (hd : ∀ m ∈ act S v u a, inner ℝ d (v m) ≤ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Feas S v u (a + s • d) := by
  unfold Feas
  rw [Filter.eventually_all_finset]
  intro m hm
  have hval : ∀ s : ℝ, inner ℝ (a + s • d) (v m) = inner ℝ a (v m) + s * inner ℝ d (v m) := by
    intro s; rw [inner_add_left, real_inner_smul_left]
  by_cases hma : m ∈ act S v u a
  · have hm' := (mem_act.1 hma).2
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hval, hm']
    have := hd m hma
    have hs' : (0 : ℝ) < s := hs
    nlinarith
  · have hlt : inner ℝ a (v m) < u m :=
      lt_of_le_of_ne (ha m hm) fun h => hma (mem_act.2 ⟨hm, h⟩)
    have ht : Tendsto (fun s : ℝ => inner ℝ a (v m) + s * inner ℝ d (v m)) (𝓝[>] 0)
        (𝓝 (inner ℝ a (v m))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun s : ℝ => inner ℝ a (v m) + s * inner ℝ d (v m)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [ht.eventually_lt_const hlt] with s hs
    rw [hval]; exact hs.le

lemma tilt {a d : Space3} (ha : Feas S v u a) (hd : ∀ m ∈ act S v u a, inner ℝ d (v m) = 0)
    (hpos : ∃ m ∈ S, 0 < inner ℝ d (v m)) :
    ∃ t : ℝ, Feas S v u (a + t • d) ∧ act S v u a ⊆ act S v u (a + t • d) ∧
      (act S v u a).card < (act S v u (a + t • d)).card := by
  set Q := S.filter (fun m => 0 < inner ℝ d (v m))
  have hQ : Q.Nonempty := by
    obtain ⟨m, hm, hmd⟩ := hpos; exact ⟨m, Finset.mem_filter.2 ⟨hm, hmd⟩⟩
  obtain ⟨m0, hm0, hmin⟩ := Q.exists_min_image
    (fun m => (u m - inner ℝ a (v m)) / inner ℝ d (v m)) hQ
  obtain ⟨hm0S, hm0d⟩ := Finset.mem_filter.1 hm0
  set t := (u m0 - inner ℝ a (v m0)) / inner ℝ d (v m0)
  have hval : ∀ m, inner ℝ (a + t • d) (v m) = inner ℝ a (v m) + t * inner ℝ d (v m) := by
    intro m; rw [inner_add_left, real_inner_smul_left]
  have ht0 : 0 ≤ t := div_nonneg (by linarith [ha m0 hm0S]) hm0d.le
  have hfeas : Feas S v u (a + t • d) := by
    intro m hm
    rw [hval]
    by_cases hmd : 0 < inner ℝ d (v m)
    · have := hmin m (Finset.mem_filter.2 ⟨hm, hmd⟩)
      rw [le_div_iff₀ hmd] at this
      linarith
    · push_neg at hmd
      nlinarith [ha m hm]
  have hsub : act S v u a ⊆ act S v u (a + t • d) := by
    intro m hm
    obtain ⟨hmS, hmu⟩ := mem_act.1 hm
    refine mem_act.2 ⟨hmS, ?_⟩
    rw [hval, hd m hm, hmu, mul_zero, add_zero]
  have hm0new : m0 ∈ act S v u (a + t • d) := by
    refine mem_act.2 ⟨hm0S, ?_⟩
    rw [hval]
    simp only [t]
    field_simp
    ring
  have hm0old : m0 ∉ act S v u a := fun h => by
    have := hd m0 h; linarith
  refine ⟨t, hfeas, hsub, Finset.card_lt_card ?_⟩
  exact (Finset.ssubset_iff_of_subset hsub).2 ⟨m0, hm0new, hm0old⟩

theorem exists_cone_superset (hgen : Generic S v u) (hspan : PosSpan S v) {a : Space3}
    (ha : Feas S v u a) {B : Finset ι} (hB : B ⊆ act S v u a) :
    ∃ τ ∈ cones S v u, B ⊆ τ := by
  suffices h : ∀ n, ∀ a, Feas S v u a → B ⊆ act S v u a → S.card - (act S v u a).card = n →
      ∃ τ ∈ cones S v u, B ⊆ τ from h _ a ha hB rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hB hn
    rcases (card_act_le hgen a).lt_or_eq with hlt | heq
    · obtain ⟨d, hd0, hd⟩ := exists_perp (v := v) (act S v u a) hlt
      obtain ⟨t, hfeas, hsub, hcard⟩ := tilt ha hd (hspan d hd0)
      have hle := Finset.card_le_card (act_subset (S := S) (v := v) (u := u) (a + t • d))
      exact ih _ (by omega) _ hfeas (hB.trans hsub) rfl
    · exact ⟨_, mem_cones_of ha heq, hB⟩

lemma isCompact_feas (hspan : PosSpan S v) : IsCompact {a | Feas S v u a} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : {a | Feas S v u a} = ⋂ m ∈ S, {a : Space3 | inner ℝ a (v m) ≤ u m} := by
      ext a; simp [Feas]
    rw [this]
    exact isClosed_biInter fun m _ => isClosed_le (by fun_prop) continuous_const
  · set g : Space3 → ℝ := fun d => ∑ m ∈ S, max 0 (inner ℝ d (v m))
    have hgc : Continuous g := by fun_prop
    obtain ⟨d0, hd0, hmin⟩ := (isCompact_sphere (0 : Space3) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) hgc.continuousOn
    have hpos : ∀ d : Space3, d ≠ 0 → 0 < g d := by
      intro d hd
      obtain ⟨m, hm, hmd⟩ := hspan d hd
      exact lt_of_lt_of_le (lt_max_of_lt_right hmd)
        (Finset.single_le_sum (f := fun m => max 0 (inner ℝ d (v m)))
          (fun _ _ => le_max_left _ _) hm)
    have hd0' : d0 ≠ 0 := by
      intro h; rw [h] at hd0; simp at hd0
    set c := g d0
    have hc : 0 < c := hpos d0 hd0'
    set U := ∑ m ∈ S, max 0 (u m)
    have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => le_max_left _ _
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨U / c, fun a ha => ?_⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
    by_cases ha0 : a = 0
    · rw [ha0, norm_zero, zero_mul]; exact hU
    have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
    have hsph : ‖a‖⁻¹ • a ∈ Metric.sphere (0 : Space3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
    have h1 : c ≤ g (‖a‖⁻¹ • a) := hmin hsph
    have h2 : g a = ‖a‖ * g (‖a‖⁻¹ • a) := by
      simp only [g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_max_of_nonneg _ _ hna.le, real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ hna.ne', one_mul, mul_zero]
    have h3 : g a ≤ U :=
      Finset.sum_le_sum fun m hm => max_le_max le_rfl (ha m hm)
    nlinarith

lemma finCone_mono {σ τ : Finset ι} (h : σ ⊆ τ) : finCone v σ ⊆ finCone v τ := by
  rintro z ⟨c, hc, rfl⟩
  refine ⟨fun m => if m ∈ σ then c m else 0, fun m _ => ?_, ?_⟩
  · by_cases hm : m ∈ σ
    · simp only [hm, if_true]; exact hc m hm
    · simp [hm]
  · symm
    rw [← Finset.sum_subset h]
    · exact Finset.sum_congr rfl fun m hm => by simp [hm]
    · intro m _ hm; simp [hm]

theorem complete (hgen : Generic S v u) (hspan : PosSpan S v) (hu : ∀ m ∈ S, 0 ≤ u m)
    (z : Space3) : ∃ τ ∈ cones S v u, z ∈ finCone v τ := by
  have hne : ({a | Feas S v u a} : Set Space3).Nonempty :=
    ⟨0, fun m hm => by simpa using hu m hm⟩
  obtain ⟨a0, ha0, hmax⟩ := (isCompact_feas (u := u) hspan).exists_isMaxOn hne
    (f := fun a => inner ℝ a z) (by fun_prop)
  set M := inner ℝ a0 z
  have hmax' : ∀ a, Feas S v u a → inner ℝ a z ≤ M := fun a ha => hmax ha
  suffices h : ∀ n, ∀ a, Feas S v u a → inner ℝ a z = M → S.card - (act S v u a).card = n →
      ∃ τ ∈ cones S v u, z ∈ finCone v τ from h _ a0 ha0 rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha haM hn
    have hval : ∀ (s : ℝ) (d w : Space3), inner ℝ (a + s • d) w = inner ℝ a w + s * inner ℝ d w :=
      fun s d w => by rw [inner_add_left, real_inner_smul_left]
    rcases (card_act_le hgen a).lt_or_eq with hlt | heq
    · obtain ⟨d, hd0, hd⟩ := exists_perp (v := v) (act S v u a) hlt

      have hdz : inner ℝ d z = 0 := by
        by_contra hne0
        obtain ⟨e, he, hez⟩ : ∃ e : Space3, (∀ m ∈ act S v u a, inner ℝ e (v m) = 0) ∧
            0 < inner ℝ e z := by
          rcases lt_or_gt_of_ne hne0 with h | h
          · refine ⟨-d, fun m hm => by rw [inner_neg_left, hd m hm, neg_zero], ?_⟩
            rw [inner_neg_left]; linarith
          · exact ⟨d, hd, h⟩
        obtain ⟨s, hs, hspos⟩ := ((eventually_feas ha fun m hm => (he m hm).le).and
          self_mem_nhdsWithin).exists
        have := hmax' _ hs
        rw [hval] at this
        have hspos' : (0 : ℝ) < s := hspos
        nlinarith
      obtain ⟨t, hfeas, hsub, hcard⟩ := tilt ha hd (hspan d hd0)
      have hle := Finset.card_le_card (act_subset (S := S) (v := v) (u := u) (a + t • d))
      exact ih _ (by omega) _ hfeas (by rw [hval, hdz, mul_zero, add_zero, haM]) rfl
    · refine ⟨_, mem_cones_of ha heq, ?_⟩
      set A := act S v u a
      have hli := hgen a
      haveI : Nonempty A := by
        have : 0 < A.card := by omega
        obtain ⟨m, hm⟩ := Finset.card_pos.1 this
        exact ⟨⟨m, hm⟩⟩
      have hspanA := hli.span_eq_top_of_card_eq_finrank
        (by rw [Fintype.card_coe, finrank_euclideanSpace_fin]; exact heq)
      have hz : z ∈ Submodule.span ℝ (Set.range fun m : A => v m) := by
        rw [hspanA]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
      have hcnn : ∀ k : A, 0 ≤ c k := by
        intro k
        by_contra hk
        push_neg at hk
        obtain ⟨d, hdk, hd⟩ := exists_dual hli k.2
        have hdz : inner ℝ d z = c k := by
          rw [← hc, inner_sum]
          rw [Finset.sum_eq_single k]
          · rw [real_inner_smul_right, hdk, mul_one]
          · intro m _ hmk
            rw [real_inner_smul_right, hd m m.2 (fun h => hmk (Subtype.ext h)), mul_zero]
          · simp
        have hstep : ∀ m ∈ A, inner ℝ (-d) (v m) ≤ 0 := by
          intro m hm
          rw [inner_neg_left]
          by_cases hmk : m = k
          · rw [hmk, hdk]; norm_num
          · rw [hd m hm hmk, neg_zero]
        obtain ⟨s, hs, hspos⟩ := ((eventually_feas ha hstep).and self_mem_nhdsWithin).exists
        have := hmax' _ hs
        rw [hval, inner_neg_left, hdz] at this
        have hspos' : (0 : ℝ) < s := hspos
        nlinarith
      refine ⟨fun m => if h : m ∈ A then c ⟨m, h⟩ else 0, fun m hm => by
        simp only [hm, dif_pos]; exact hcnn _, ?_⟩
      rw [← hc, ← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun m _ => by simp

theorem inter {τ τ' : Finset ι} (hτ : τ ∈ cones S v u) (hτ' : τ' ∈ cones S v u) :
    finCone v τ ∩ finCone v τ' = finCone v (τ ∩ τ') := by
  apply Set.Subset.antisymm
  · rintro z ⟨⟨c, hc, hzc⟩, ⟨d, hd, hzd⟩⟩
    obtain ⟨-, -, a, ha, rfl⟩ := Finset.mem_filter.1 hτ
    obtain ⟨-, -, a', ha', rfl⟩ := Finset.mem_filter.1 hτ'
    set A := act S v u a
    set A' := act S v u a'
    have e1 : inner ℝ a z = ∑ m ∈ A, c m * u m := by
      rw [hzc, inner_sum]
      exact Finset.sum_congr rfl fun m hm => by rw [real_inner_smul_right, (mem_act.1 hm).2]
    have e2 : inner ℝ a z = ∑ m ∈ A', d m * inner ℝ a (v m) := by
      rw [hzd, inner_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [real_inner_smul_right]
    have e3 : inner ℝ a' z = ∑ m ∈ A', d m * u m := by
      rw [hzd, inner_sum]
      exact Finset.sum_congr rfl fun m hm => by rw [real_inner_smul_right, (mem_act.1 hm).2]
    have e4 : inner ℝ a' z ≤ ∑ m ∈ A, c m * u m := by
      rw [hzc, inner_sum]
      exact Finset.sum_le_sum fun m hm => by
        rw [real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (ha' m (act_subset a hm)) (hc m hm)
    have hsum : ∑ m ∈ A', d m * (u m - inner ℝ a (v m)) = 0 := by
      apply le_antisymm
      · have : ∑ m ∈ A', d m * (u m - inner ℝ a (v m)) =
            ∑ m ∈ A', d m * u m - ∑ m ∈ A', d m * inner ℝ a (v m) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        linarith
      · exact Finset.sum_nonneg fun m hm =>
          mul_nonneg (hd m hm) (by linarith [ha m (act_subset a' hm)])
    rw [Finset.sum_eq_zero_iff_of_nonneg fun m hm =>
      mul_nonneg (hd m hm) (by linarith [ha m (act_subset a' hm)])] at hsum
    have hzero : ∀ m ∈ A', m ∉ A → d m = 0 := by
      intro m hm hmA
      have hlt : inner ℝ a (v m) < u m :=
        lt_of_le_of_ne (ha m (act_subset a' hm)) fun h => hmA (mem_act.2 ⟨act_subset a' hm, h⟩)
      rcases mul_eq_zero.1 (hsum m hm) with h | h
      · exact h
      · linarith
    refine ⟨d, fun m hm => hd m (Finset.mem_inter.1 hm).2, ?_⟩
    rw [hzd]
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro m hm hmn
    have : m ∉ A := fun h => hmn (Finset.mem_inter.2 ⟨h, hm⟩)
    rw [hzero m hm this, zero_smul]
  · exact Set.subset_inter (finCone_mono Finset.inter_subset_left)
      (finCone_mono Finset.inter_subset_right)

theorem isSimplicialFan (hgen : Generic S v u) (hspan : PosSpan S v) (hu : ∀ m ∈ S, 0 ≤ u m) :
    IsSimplicialFan S v (cones S v u) where
  subset τ hτ := Finset.mem_powerset.1 (Finset.mem_filter.1 hτ).1
  card τ hτ := (Finset.mem_filter.1 hτ).2.1
  indep τ hτ := by
    obtain ⟨-, -, a, -, rfl⟩ := Finset.mem_filter.1 hτ
    exact hgen a
  complete z := complete hgen hspan hu z
  inter τ hτ τ' hτ' := inter hτ hτ'

variable (S v u) in

def StrictWit (B : Finset ι) (a : Space3) : Prop :=
  ∀ m ∈ S, (m ∈ B → inner ℝ a (v m) = u m) ∧ (m ∉ B → inner ℝ a (v m) < u m)

variable (v) in

def HasDual (B : Finset ι) : Prop :=
  ∀ j ∈ B, ∃ d : Space3, inner ℝ d (v j) = 1 ∧ ∀ m ∈ B, m ≠ j → inner ℝ d (v m) = 0

lemma hasDual_single {i : ι} (h : ∃ d : Space3, inner ℝ d (v i) = 1) : HasDual v {i} := by
  intro j hj
  rw [Finset.mem_singleton] at hj
  subst hj
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hd, fun m hm hmj => absurd (Finset.mem_singleton.1 hm) hmj⟩

lemma hasDual_pair {i j : ι} (h1 : ∃ d : Space3, inner ℝ d (v i) = 1 ∧ inner ℝ d (v j) = 0)
    (h2 : ∃ d : Space3, inner ℝ d (v j) = 1 ∧ inner ℝ d (v i) = 0) : HasDual v {i, j} := by
  intro l hl
  rcases Finset.mem_insert.1 hl with rfl | hl
  · obtain ⟨d, hd1, hd2⟩ := h1
    refine ⟨d, hd1, fun m hm hml => ?_⟩
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact absurd rfl hml
    · rw [Finset.mem_singleton.1 hm]; exact hd2
  · rw [Finset.mem_singleton.1 hl]
    obtain ⟨d, hd1, hd2⟩ := h2
    refine ⟨d, hd1, fun m hm hml => ?_⟩
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hd2
    · exact absurd (Finset.mem_singleton.1 hm) hml

lemma exists_cone_of_active (hgen : Generic S v u) (hspan : PosSpan S v) {B : Finset ι}
    (hBS : B ⊆ S) (h : ∃ a, Feas S v u a ∧ ∀ m ∈ B, m ∈ S → inner ℝ a (v m) = u m) :
    ∃ τ ∈ cones S v u, B ⊆ τ := by
  obtain ⟨a, ha, hB⟩ := h
  exact exists_cone_superset hgen hspan ha fun m hm =>
    mem_act.2 ⟨hBS hm, hB m hm (hBS hm)⟩

theorem eventually_wit_perturb {k : ι → ℕ} (hk : ∀ m, 1 ≤ k m) {B : Finset ι} {a0 : Space3}
    (hwit : StrictWit S v u B a0) (hdual : HasDual v B) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a, Feas S v (fun m => u m + t ^ k m) a ∧
      ∀ m ∈ B, m ∈ S → inner ℝ a (v m) = u m + t ^ k m := by
  choose D hD1 hD2 using hdual
  set a : ℝ → Space3 := fun t => a0 + ∑ j ∈ B.attach, (t ^ k j.1) • D j.1 j.2 with ha_def
  have hval : ∀ t m, inner ℝ (a t) (v m) =
      inner ℝ a0 (v m) + ∑ j ∈ B.attach, t ^ k j.1 * inner ℝ (D j.1 j.2) (v m) := by
    intro t m
    simp only [ha_def, inner_add_left, sum_inner, real_inner_smul_left]
  have hB : ∀ t, ∀ m ∈ B, inner ℝ (a t) (v m) = inner ℝ a0 (v m) + t ^ k m := by
    intro t m hm
    rw [hval, Finset.sum_eq_single ⟨m, hm⟩]
    · rw [hD1, mul_one]
    · intro j _ hj
      rw [hD2 j.1 j.2 m hm (fun h => hj (Subtype.ext h.symm)), mul_zero]
    · simp
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ m ∈ S, m ∉ B →
      inner ℝ (a t) (v m) - (u m + t ^ k m) < 0 := by
    rw [Filter.eventually_all_finset]
    intro m hm
    by_cases hmB : m ∈ B
    · exact Filter.Eventually.of_forall fun _ h => absurd hmB h
    have hlt := (hwit m hm).2 hmB
    have hcont : Continuous fun t : ℝ => inner ℝ a0 (v m) +
        ∑ j ∈ B.attach, t ^ k j.1 * inner ℝ (D j.1 j.2) (v m) - (u m + t ^ k m) := by fun_prop
    have h0 : (fun t : ℝ => inner ℝ a0 (v m) +
        ∑ j ∈ B.attach, t ^ k j.1 * inner ℝ (D j.1 j.2) (v m) - (u m + t ^ k m)) 0 =
        inner ℝ a0 (v m) - u m := by
      simp only
      rw [zero_pow (by have := hk m; omega)]
      rw [Finset.sum_eq_zero fun j _ => by rw [zero_pow (by have := hk j.1; omega), zero_mul]]
      ring
    have ht : Tendsto (fun t : ℝ => inner ℝ a0 (v m) +
        ∑ j ∈ B.attach, t ^ k j.1 * inner ℝ (D j.1 j.2) (v m) - (u m + t ^ k m)) (𝓝[>] 0)
        (𝓝 (inner ℝ a0 (v m) - u m)) := by
      rw [← h0]; exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    filter_upwards [ht.eventually_lt_const (by linarith : inner ℝ a0 (v m) - u m < 0)] with t ht
      hmB'
    rw [hval]; exact ht
  filter_upwards [hev] with t ht
  refine ⟨a t, fun m hm => ?_, fun m hm hmS => ?_⟩
  · by_cases hmB : m ∈ B
    · rw [hB t m hmB, (hwit m hm).1 hmB]
    · linarith [ht m hm hmB]
  · rw [hB t m hm, (hwit m hmS).1 hm]

lemma eventually_notMem_finset (F : Finset ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ F := by
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b ∈ F, t ≠ b := by
    rw [Filter.eventually_all_finset]
    intro b _
    by_cases hb : b = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hb]; exact ne_of_gt ht
    · exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm hb))
  filter_upwards [this] with t ht htF
  exact ht t htF rfl

lemma finite_bad_params {k : ι → ℕ} (hk : ∀ m, 1 ≤ k m) (hinj : Set.InjOn k (S : Set ι))
    {R : Finset ι} (hR : R ⊆ S) (hdep : ¬ LinearIndependent ℝ (fun m : R => v m)) :
    ∃ F : Finset ℝ, ∀ t, t ∉ F → ¬ ∃ a : Space3, ∀ m ∈ R, inner ℝ a (v m) = u m + t ^ k m := by
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  set p : Polynomial ℝ := ∑ i : R, Polynomial.C (g i) *
    (Polynomial.C (u i) + Polynomial.X ^ k i) with hp
  have hcoeff : p.coeff (k i0) = g i0 := by
    rw [hp, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i0]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_X_pow]
      have := hk i0.1
      rw [if_neg (by omega)]; simp
    · intro i _ hi
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_X_pow]
      have h1 := hk i0.1
      have h2 : k i0.1 ≠ k i.1 := fun h =>
        hi (Subtype.ext (hinj (hR i.2) (hR i0.2) h.symm))
      rw [if_neg (by omega), if_neg h2]; ring
    · simp
  have hp0 : p ≠ 0 := fun h => hi0 (by rw [← hcoeff, h, Polynomial.coeff_zero])
  refine ⟨p.roots.toFinset, fun t ht ⟨a, ha⟩ => ht ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
  have : p.eval t = inner ℝ a (∑ i : R, g i • v i) := by
    rw [hp, Polynomial.eval_finsetSum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, ha i i.2]
    simp
  rw [this, hg, inner_zero_right]

theorem eventually_generic {k : ι → ℕ} (hk : ∀ m, 1 ≤ k m) (hinj : Set.InjOn k (S : Set ι)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Generic S v (fun m => u m + t ^ k m) := by
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ R ∈ S.powerset,
      ¬ LinearIndependent ℝ (fun m : R => v m) →
        ¬ ∃ a : Space3, ∀ m ∈ R, inner ℝ a (v m) = u m + t ^ k m := by
    rw [Filter.eventually_all_finset]
    intro R hR
    by_cases hdep : LinearIndependent ℝ (fun m : R => v m)
    · exact Filter.Eventually.of_forall fun _ h => absurd hdep h
    obtain ⟨F, hF⟩ := finite_bad_params (u := u) hk hinj (Finset.mem_powerset.1 hR) hdep
    filter_upwards [eventually_notMem_finset F] with t ht _
    exact hF t ht
  filter_upwards [hall] with t ht a
  by_contra hdep
  exact ht _ (Finset.mem_powerset.2 (act_subset a)) hdep ⟨a, fun m hm => (mem_act.1 hm).2⟩

end RegularFan

end

end RegularFan
section PolytopeFan

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

variable {ι : Type*}

lemma posSpan_of_bounded {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hbdd : Bornology.IsBounded (polyK S u h)) {x0 : Space3} (hx0 : x0 ∈ polyK S u h) :
    RegularFan.PosSpan S u := by
  intro d hd
  by_contra hcon
  push_neg at hcon
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  set t := (R + ‖x0‖ + 1) / ‖d‖ with ht
  have hR0 : 0 ≤ R := by
    have := hR hx0
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith [norm_nonneg x0]
  have htpos : 0 ≤ t := by positivity
  have hmem : x0 + t • d ∈ polyK S u h := by
    intro m hm
    rw [inner_add_right, inner_smul_right]
    have h1 : inner ℝ (u m) d ≤ 0 := by rw [real_inner_comm]; exact hcon m hm
    have := hx0 m hm
    have := mul_nonpos_of_nonneg_of_nonpos htpos h1
    linarith
  have h1 := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  have h2 : ‖t • d‖ = R + ‖x0‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg htpos, ht, div_mul_cancel₀ _ hdpos.ne']
  have h3 : ‖t • d‖ ≤ ‖x0 + t • d‖ + ‖x0‖ := by
    have := norm_sub_le (x0 + t • d) x0
    simp only [add_sub_cancel_left] at this
    linarith
  linarith

lemma eventually_not_active {S : Finset ι} {u : ι → Space3} {g : ι → ℝ}
    (hspan : RegularFan.PosSpan S u) {kk : ι → ℕ} (hk : ∀ m, 1 ≤ kk m) {B : Finset ι}
    (hbad : ¬ ∃ a, RegularFan.Feas S u g a ∧ ∀ m ∈ B, inner ℝ a (u m) = g m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ ∃ a, RegularFan.Feas S u (fun m => g m + t ^ kk m) a ∧
      ∀ m ∈ B, inner ℝ a (u m) = g m + t ^ kk m := by
  set G : Space3 → ℝ := fun a => ∑ m ∈ S, max (inner ℝ a (u m) - g m) 0 +
    ∑ m ∈ B, |inner ℝ a (u m) - g m| with hG
  have hGc : Continuous G := by
    simp only [hG]
    fun_prop
  have hG0 : ∀ a, 0 ≤ G a := fun a =>
    add_nonneg (Finset.sum_nonneg fun m _ => le_max_right _ _)
      (Finset.sum_nonneg fun m _ => abs_nonneg _)
  have hGpos : ∀ a, 0 < G a := by
    intro a
    rcases (hG0 a).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hbad
      have h' := h.symm
      rw [hG, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun m _ => le_max_right _ _)
        (Finset.sum_nonneg fun m _ => abs_nonneg _)] at h'
      obtain ⟨h1, h2⟩ := h'
      rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ => le_max_right _ _] at h1
      rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ => abs_nonneg _] at h2
      refine ⟨a, fun m hm => ?_, fun m hm => ?_⟩
      · have := h1 m hm
        have := le_max_left (inner ℝ a (u m) - g m) 0
        linarith
      · have := h2 m hm
        rw [abs_eq_zero, sub_eq_zero] at this
        exact this
  set Kc := {a | RegularFan.Feas S u (fun m => g m + 1) a} with hKc
  have hKcc : IsCompact Kc := RegularFan.isCompact_feas hspan

  obtain ⟨δ, hδ, hδG⟩ : ∃ δ > 0, ∀ a ∈ Kc, δ ≤ G a := by
    rcases Kc.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun a ha => by rw [he] at ha; exact absurd ha (Set.notMem_empty a)⟩
    · obtain ⟨a0, ha0, hmin⟩ := hKcc.exists_isMinOn hne hGc.continuousOn
      exact ⟨G a0, hGpos a0, fun a ha => hmin ha⟩
  set c := min 1 (δ / (2 * ((S.card : ℝ) + B.card + 1))) with hc
  have hcpos : 0 < c := lt_min one_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hcpos] with t ht
  obtain ⟨ht0, htc⟩ := ht
  have ht1 : t ≤ 1 := le_trans htc.le (min_le_left _ _)
  have htδ : t < δ / (2 * ((S.card : ℝ) + B.card + 1)) := lt_of_lt_of_le htc (min_le_right _ _)
  have hpow : ∀ m, t ^ kk m ≤ t := fun m => by
    calc t ^ kk m ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 (hk m)
      _ = t := pow_one t
  have hpow0 : ∀ m, 0 ≤ t ^ kk m := fun m => by positivity
  rintro ⟨a, ha, hB⟩
  have haK : a ∈ Kc := fun m hm => by
    have := ha m hm
    have := hpow m
    simp only at this ⊢
    linarith
  have h1 : G a ≤ ∑ m ∈ S, t + ∑ m ∈ B, t := by
    simp only [hG]
    gcongr with m hm m hm
    · refine max_le ?_ ht0.le
      have := ha m hm
      have := hpow m
      linarith
    · rw [hB m hm, add_sub_cancel_left, abs_of_nonneg (hpow0 m)]
      exact hpow m
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
  have h2 := hδG a haK
  have h3 : ((S.card : ℝ) + B.card) * t < δ := by
    have hpos : (0 : ℝ) < 2 * ((S.card : ℝ) + B.card + 1) := by positivity
    rw [lt_div_iff₀ hpos] at htδ
    nlinarith
  linarith

theorem polytope_refined_fan {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ (c0 : Space3) (T : Finset (Finset ι)), (∀ m ∈ S, inner ℝ (u m) c0 < h m) ∧
      IsSimplicialFan S u T ∧ (∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) ∧
      ∀ τ ∈ T, ∃ x ∈ polyK S u h, ∀ m ∈ τ, inner ℝ (u m) x = h m := by
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have : polyK S u h = Set.univ := by ext x; simp [polyK, hS]
    rw [this] at hbdd
    exact NormedSpace.unbounded_univ ℝ Space3 hbdd
  obtain ⟨i0, hi0⟩ := hSne
  have hwit : ∀ i ∈ S, ∃ x ∈ polyK S u h, inner ℝ (u i) x = h i ∧
      ∀ m ∈ S, m ≠ i → inner ℝ (u m) x < h m := by
    intro i hi
    obtain ⟨x, hxi, hxo⟩ := hfac i hi
    refine ⟨x, fun m hm => ?_, hxi, hxo⟩
    by_cases hmi : m = i
    · subst hmi; exact hxi.le
    · exact (hxo m hm hmi).le
  obtain ⟨x0, hx0, -, -⟩ := hwit i0 hi0
  have hspan := posSpan_of_bounded hbdd hx0
  have hui0 : u i0 ≠ 0 := by
    intro h0; have := hu i0 hi0; rw [h0, norm_zero] at this; exact zero_ne_one this
  obtain ⟨j0, hj0, hj0pos⟩ := hspan (-u i0) (neg_ne_zero.2 hui0)
  have hij : i0 ≠ j0 := by
    rintro rfl
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hu i0 hi0] at hj0pos
    norm_num at hj0pos
  obtain ⟨c0, hc0⟩ := exists_interior_point hfac hi0 hj0 hij
  set h' : ι → ℝ := fun m => h m - inner ℝ (u m) c0 with hh'
  have hh'pos : ∀ m ∈ S, 0 < h' m := fun m hm => by simp only [hh']; linarith [hc0 m hm]
  have hshift : ∀ a m, inner ℝ (u m) (a + c0) = inner ℝ a (u m) + inner ℝ (u m) c0 := by
    intro a m; rw [inner_add_right, real_inner_comm]

  obtain ⟨kk, hk, hkinj⟩ : ∃ kk : ι → ℕ, (∀ m, 1 ≤ kk m) ∧ Set.InjOn kk (S : Set ι) := by
    refine ⟨fun m => if h : m ∈ S then (S.equivFin ⟨m, h⟩ : ℕ) + 1 else 1,
      fun m => by dsimp only; split_ifs <;> omega, ?_⟩
    intro m hm m' hm' h
    simp only [Finset.mem_coe] at hm hm'
    simp only [hm, hm', dif_pos, add_left_inj] at h
    have := S.equivFin.injective (Fin.ext h)
    simpa using this
  set Good : ℝ → Finset ι → Prop := fun t B =>
    ∃ a, RegularFan.Feas S u (fun m => h' m + t ^ kk m) a ∧
      ∀ m ∈ B, m ∈ S → inner ℝ a (u m) = h' m + t ^ kk m with hGood
  have hev_ray : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ S, Good t {i} := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨x, -, hxi, hxo⟩ := hwit i hi
    refine RegularFan.eventually_wit_perturb hk (a0 := x - c0) ?_
      (RegularFan.hasDual_single ⟨u i, ?_⟩)
    · intro m hm
      have e : inner ℝ (x - c0) (u m) = inner ℝ (u m) x - inner ℝ (u m) c0 := by
        rw [inner_sub_left, real_inner_comm x, real_inner_comm c0]
      refine ⟨fun hmB => ?_, fun hmB => ?_⟩
      · rw [Finset.mem_singleton] at hmB; subst hmB
        rw [e, hxi]
      · rw [Finset.mem_singleton] at hmB
        rw [e]; simp only [hh']; linarith [hxo m hm hmB]
    · rw [real_inner_self_eq_norm_sq, hu i hi]; norm_num
  have hev_bad : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ B ∈ S.powerset,
      (¬ ∃ a, RegularFan.Feas S u h' a ∧ ∀ m ∈ B, inner ℝ a (u m) = h' m) →
      ¬ ∃ a, RegularFan.Feas S u (fun m => h' m + t ^ kk m) a ∧
        ∀ m ∈ B, inner ℝ a (u m) = h' m + t ^ kk m := by
    rw [Filter.eventually_all_finset]
    intro B _
    by_cases hbad : ∃ a, RegularFan.Feas S u h' a ∧ ∀ m ∈ B, inner ℝ a (u m) = h' m
    · exact Filter.Eventually.of_forall fun _ h => absurd hbad h
    · filter_upwards [eventually_not_active hspan hk hbad] with t ht _
      exact ht
  obtain ⟨t, ht, hgen, hr, hb⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    ((RegularFan.eventually_generic (S := S) (v := u) (u := h') hk hkinj).and
      (hev_ray.and hev_bad))).exists
  have ht0 : (0 : ℝ) < t := ht
  set g : ι → ℝ := fun m => h' m + t ^ kk m with hg
  have hg0 : ∀ m ∈ S, 0 ≤ g m := fun m hm => by
    have := hh'pos m hm; have : 0 ≤ t ^ kk m := by positivity
    simp only [hg]; linarith
  refine ⟨c0, RegularFan.cones S u g, hc0, RegularFan.isSimplicialFan hgen hspan hg0, ?_, ?_⟩
  · intro i hi
    obtain ⟨τ, hτ, hiτ⟩ := RegularFan.exists_cone_of_active hgen hspan
      (Finset.singleton_subset_iff.2 hi) (hr i hi)
    exact ⟨τ, hτ, hiτ (Finset.mem_singleton_self i)⟩
  · intro τ hτ
    have hτ' := hτ
    simp only [RegularFan.cones, Finset.mem_filter] at hτ'
    obtain ⟨hτS, -, a, ha, hact⟩ := hτ'
    by_cases hgood : ∃ a, RegularFan.Feas S u h' a ∧ ∀ m ∈ τ, inner ℝ a (u m) = h' m
    · obtain ⟨b, hb1, hb2⟩ := hgood
      refine ⟨b + c0, fun m hm => ?_, fun m hm => ?_⟩
      · rw [hshift]; have := hb1 m hm; simp only [hh'] at this; linarith
      · rw [hshift, hb2 m hm]; simp only [hh']; ring
    · exfalso
      apply hb τ hτS hgood
      refine ⟨a, ha, fun m hm => ?_⟩
      rw [← hact] at hm
      exact (RegularFan.mem_act.1 hm).2

end

end PolytopeFan
section FacetLinksProof

open scoped BigOperators Real

noncomputable section

open Classical Real Finset

variable {ι : Type*}

lemma perp_two_smul (a e d : Space3) (ha : inner ℝ a d = 0) (he : inner ℝ e d = 0) :
    ‖cross3 a e‖ ^ 2 • d = inner ℝ (cross3 a e) d • cross3 a e := by
  rw [norm_cross3_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [inner_eq_coords] at ha he
  ext k
  simp only [PiLp.smul_apply, smul_eq_mul, inner_eq_coords]
  fin_cases k
  · simp only [Fin.zero_eta, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination ((e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * a 0 -
      (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * e 0) * ha +
      ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * e 0 - (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * a 0) * he
  · simp only [Fin.mk_one, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination ((e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * a 1 -
      (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * e 1) * ha +
      ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * e 1 - (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * a 1) * he
  · simp only [Fin.reduceFinMk, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination ((e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * a 2 -
      (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * e 2) * ha +
      ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * e 2 - (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * a 2) * he

lemma gram_edge_identity {ui uj ub y : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) :
    (1 - inner ℝ ui uj ^ 2) * (inner ℝ ub y - inner ℝ ui ub * inner ℝ ui y) -
      (inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) * (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) =
      vol3 ui uj ub * vol3 y ui uj := by
  have hA : inner ℝ ui ui = 1 := by rw [real_inner_self_eq_norm_sq, hui]; norm_num
  have hB : inner ℝ uj uj = 1 := by rw [real_inner_self_eq_norm_sq, huj]; norm_num
  rw [inner_eq_coords] at hA hB
  simp only [inner_eq_coords, vol3]
  linear_combination (-((uj 0 * uj 0 + uj 1 * uj 1 + uj 2 * uj 2) *
      (ub 0 * y 0 + ub 1 * y 1 + ub 2 * y 2) -
      (uj 0 * y 0 + uj 1 * y 1 + uj 2 * y 2) * (ub 0 * uj 0 + ub 1 * uj 1 + ub 2 * uj 2))) * hA +
    (-((ub 0 * y 0 + ub 1 * y 1 + ub 2 * y 2) -
      (ui 0 * y 0 + ui 1 * y 1 + ui 2 * y 2) * (ub 0 * ui 0 + ub 1 * ui 1 + ub 2 * ui 2))) * hB

lemma edge_half_right {ui uj ub y : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) {θ : ℝ}
    (hs : Real.sin θ ≠ 0) (hnd : inner ℝ ui uj ^ 2 < 1) (hnd' : inner ℝ ui ub ^ 2 < 1)
    (hsin : Real.sin θ * (√(1 - inner ℝ ui uj ^ 2) * √(1 - inner ℝ ui ub ^ 2)) = vol3 ui uj ub)
    (hcos : Real.cos θ * (√(1 - inner ℝ ui uj ^ 2) * √(1 - inner ℝ ui ub ^ 2)) =
      inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) :
    ((inner ℝ ub y - inner ℝ ui ub * inner ℝ ui y) / √(1 - inner ℝ ui ub ^ 2) -
      (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) / √(1 - inner ℝ ui uj ^ 2) * Real.cos θ) /
        Real.sin θ = vol3 y ui uj / √(1 - inner ℝ ui uj ^ 2) := by
  set sj := √(1 - inner ℝ ui uj ^ 2) with hsj_def
  set sb := √(1 - inner ℝ ui ub ^ 2) with hsb_def
  have hsj : 0 < sj := Real.sqrt_pos.2 (by linarith)
  have hsb : 0 < sb := Real.sqrt_pos.2 (by linarith)
  have hsj2 : sj ^ 2 = 1 - inner ℝ ui uj ^ 2 := Real.sq_sqrt (by linarith)
  have hV : vol3 ui uj ub ≠ 0 := by
    rw [← hsin]; exact mul_ne_zero hs (mul_ne_zero hsj.ne' hsb.ne')
  have hsθ : Real.sin θ = vol3 ui uj ub / (sj * sb) := by
    rw [eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')]; exact hsin
  have hcθ : Real.cos θ = (inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) / (sj * sb) := by
    rw [eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')]; exact hcos
  have key := gram_edge_identity (ub := ub) (y := y) hui huj
  rw [← hsj2] at key
  rw [hsθ, hcθ]
  field_simp
  linear_combination key

lemma edge_half_left {ui uj ua y : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) {θ : ℝ}
    (hs : Real.sin θ ≠ 0) (hnd : inner ℝ ui uj ^ 2 < 1) (hnd' : inner ℝ ui ua ^ 2 < 1)
    (hsin : Real.sin θ * (√(1 - inner ℝ ui ua ^ 2) * √(1 - inner ℝ ui uj ^ 2)) = vol3 ui ua uj)
    (hcos : Real.cos θ * (√(1 - inner ℝ ui ua ^ 2) * √(1 - inner ℝ ui uj ^ 2)) =
      inner ℝ ua uj - inner ℝ ui ua * inner ℝ ui uj) :
    ((inner ℝ ua y - inner ℝ ui ua * inner ℝ ui y) / √(1 - inner ℝ ui ua ^ 2) -
      (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) / √(1 - inner ℝ ui uj ^ 2) * Real.cos θ) /
        Real.sin θ = -vol3 y ui uj / √(1 - inner ℝ ui uj ^ 2) := by
  set sj := √(1 - inner ℝ ui uj ^ 2) with hsj_def
  set sa := √(1 - inner ℝ ui ua ^ 2) with hsa_def
  have hsj : 0 < sj := Real.sqrt_pos.2 (by linarith)
  have hsa : 0 < sa := Real.sqrt_pos.2 (by linarith)
  have hsj2 : sj ^ 2 = 1 - inner ℝ ui uj ^ 2 := Real.sq_sqrt (by linarith)
  have hV : vol3 ui ua uj ≠ 0 := by
    rw [← hsin]; exact mul_ne_zero hs (mul_ne_zero hsa.ne' hsj.ne')
  have hsθ : Real.sin θ = vol3 ui ua uj / (sa * sj) := by
    rw [eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')]; exact hsin
  have hcθ : Real.cos θ = (inner ℝ ua uj - inner ℝ ui ua * inner ℝ ui uj) / (sa * sj) := by
    rw [eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')]; exact hcos
  have key := gram_edge_identity (ub := ua) (y := y) hui huj
  rw [← hsj2, real_inner_comm ua uj] at key
  have hswap : vol3 ui uj ua = -vol3 ui ua uj := by unfold vol3; ring
  rw [hswap] at key
  rw [hsθ, hcθ]
  field_simp
  linear_combination key

lemma facet_inter_diam {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} (hu : ∀ i ∈ S, ‖u i‖ = 1)
    {i j a b : ι} (hi : i ∈ S) (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hnd : inner ℝ (u i) (u j) ^ 2 < 1) {xm xp : Space3}
    (hxm : xm ∈ polyK S u h) (hxmi : inner ℝ (u i) xm = h i) (hxmj : inner ℝ (u j) xm = h j)
    (hxma : inner ℝ (u a) xm = h a)
    (hxp : xp ∈ polyK S u h) (hxpi : inner ℝ (u i) xp = h i) (hxpj : inner ℝ (u j) xp = h j)
    (hxpb : inner ℝ (u b) xp = h b)
    (hva : 0 < vol3 (u i) (u a) (u j)) (hvb : 0 < vol3 (u i) (u j) (u b)) :
    Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) =
        vol3 (xp - xm) (u i) (u j) / √(1 - inner ℝ (u i) (u j) ^ 2) ∧
      0 ≤ vol3 (xp - xm) (u i) (u j) ∧
      xp - xm = (vol3 (xp - xm) (u i) (u j) / (1 - inner ℝ (u i) (u j) ^ 2)) •
        cross3 (u i) (u j) := by
  set A := cross3 (u i) (u j) with hA_def
  set s2 := 1 - inner ℝ (u i) (u j) ^ 2 with hs2_def
  have hs2pos : 0 < s2 := by linarith
  have hA2 : ‖A‖ ^ 2 = s2 := by rw [hA_def, norm_cross3_sq, hu i hi, hu j hj]; ring
  have hperp : ∀ d, inner ℝ (u i) d = 0 → inner ℝ (u j) d = 0 → d = (inner ℝ A d / s2) • A := by
    intro d h1 h2
    have := perp_two_smul (u i) (u j) d h1 h2
    rw [← hA_def, hA2] at this
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hs2pos.ne', one_smul]
  have hvolA : ∀ x, vol3 x (u i) (u j) = inner ℝ A x := by
    intro x; rw [hA_def, inner_cross3]; exact (vol3_cyc x (u i) (u j)).symm
  have hAb : inner ℝ (u b) A = vol3 (u i) (u j) (u b) := by
    rw [real_inner_comm, hA_def, inner_cross3]
  have hAa : inner ℝ (u a) A = -vol3 (u i) (u a) (u j) := by
    rw [real_inner_comm, hA_def, inner_cross3]; unfold vol3; ring
  set W := vol3 (xp - xm) (u i) (u j) with hW_def
  have hd0 : xp - xm = (W / s2) • A := by
    rw [hW_def, hvolA]
    exact hperp _ (by rw [inner_sub_right, hxpi, hxmi, sub_self])
      (by rw [inner_sub_right, hxpj, hxmj, sub_self])
  have hWnn : 0 ≤ W := by
    have h1 : 0 ≤ inner ℝ (u b) (xp - xm) := by
      rw [inner_sub_right, hxpb]; linarith [hxm b hb]
    rw [hd0, inner_smul_right, hAb] at h1
    have := nonneg_of_mul_nonneg_left h1 hvb
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => by linarith [h.2])
  have hseg : polyFacet S u h i ∩ polyFacet S u h j = segment ℝ xm xp := by
    rw [segment_eq_image']
    ext y
    constructor
    · rintro ⟨⟨hyK, hyi⟩, ⟨-, hyj⟩⟩
      set μ := inner ℝ A (y - xm) / s2 with hμ
      have hy : y - xm = μ • A := hperp _ (by rw [inner_sub_right, hyi, hxmi, sub_self])
        (by rw [inner_sub_right, hyj, hxmj, sub_self])
      have hμ0 : 0 ≤ μ := by
        have h1 : inner ℝ (u a) (y - xm) ≤ 0 := by
          rw [inner_sub_right, hxma]; linarith [hyK a ha]
        rw [hy, inner_smul_right, hAa] at h1
        nlinarith
      have hμ1 : μ ≤ W / s2 := by
        have h1 : inner ℝ (u b) (y - xp) ≤ 0 := by
          rw [inner_sub_right, hxpb]; linarith [hyK b hb]
        have : y - xp = (μ - W / s2) • A := by
          rw [sub_smul, ← hy, ← hd0]; abel
        rw [this, inner_smul_right, hAb] at h1
        nlinarith
      by_cases hW0 : W = 0
      · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
        have : μ = 0 := by rw [hW0, zero_div] at hμ1; linarith
        rw [this, zero_smul, sub_eq_zero] at hy
        simp [hy]
      · have hWpos : 0 < W / s2 := div_pos (lt_of_le_of_ne hWnn (Ne.symm hW0)) hs2pos
        refine ⟨μ / (W / s2), ⟨div_nonneg hμ0 hWpos.le, (div_le_one hWpos).2 hμ1⟩, ?_⟩
        simp only
        rw [hd0, smul_smul, div_mul_cancel₀ _ hWpos.ne', ← hy]
        abel
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hlin : ∀ k, inner ℝ (u k) (xm + t • (xp - xm)) =
          (1 - t) * inner ℝ (u k) xm + t * inner ℝ (u k) xp := by
        intro k; rw [inner_add_right, inner_smul_right, inner_sub_right]; ring
      have hK : xm + t • (xp - xm) ∈ polyK S u h := by
        intro k hk
        rw [hlin]
        have := hxm k hk; have := hxp k hk
        nlinarith
      refine ⟨⟨hK, ?_⟩, ⟨hK, ?_⟩⟩
      · rw [hlin, hxmi, hxpi]; ring
      · rw [hlin, hxmj, hxpj]; ring
  refine ⟨?_, hWnn, hd0⟩
  rw [hseg, ← convexHull_pair, convexHull_diam, Metric.diam_pair, dist_comm, dist_eq_norm, hd0,
    norm_smul, Real.norm_of_nonneg (div_nonneg hWnn hs2pos.le)]
  have hAn : ‖A‖ = √s2 := by rw [← hA2, Real.sqrt_sq (norm_nonneg _)]
  rw [hAn]
  have hsq : √s2 ^ 2 = s2 := Real.sq_sqrt hs2pos.le
  have hsqpos : 0 < √s2 := Real.sqrt_pos.2 hs2pos
  rw [eq_div_iff hsqpos.ne', mul_assoc, ← sq, hsq, div_mul_cancel₀ _ hs2pos.ne']

lemma not_present_comb {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hfac : FacetsPresent S u h) (hu : ∀ i ∈ S, ‖u i‖ = 1) {k a b : ι} (hk : k ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hka : k ≠ a) (hkb : k ≠ b) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcomb : u k = α • u a + β • u b) {y : Space3} (hyk : inner ℝ (u k) y = h k)
    (hya : inner ℝ (u a) y = h a) (hyb : inner ℝ (u b) y = h b) : False := by
  obtain ⟨x, hxk, hxo⟩ := hfac k hk
  have hxa := hxo a ha (Ne.symm hka)
  have hxb := hxo b hb (Ne.symm hkb)
  have e1 : inner ℝ (u k) x = α * inner ℝ (u a) x + β * inner ℝ (u b) x := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : h k = α * h a + β * h b := by
    rw [← hyk, ← hya, ← hyb, hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hc
    push_neg at hc
    have := hu k hk
    rw [hcomb, hc.1, hc.2, zero_smul, zero_smul, add_zero, norm_zero] at this
    exact zero_ne_one this
  rcases hne with h1 | h1
  · have : 0 < α := lt_of_le_of_ne hα (Ne.symm h1)
    nlinarith
  · have : 0 < β := lt_of_le_of_ne hβ (Ne.symm h1)
    nlinarith

lemma facet_inter_subsingleton {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hfac : FacetsPresent S u h) {i j a b : ι} (hi : i ∈ S)
    (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hji : j ≠ i) (hja : j ≠ a) (hjb : j ≠ b)
    (hai : a ≠ i) (hbi : b ≠ i) (hV : vol3 (u i) (u a) (u b) ≠ 0) {x : Space3}
    (hx : x ∈ polyK S u h) (hxi : inner ℝ (u i) x = h i) (hxa : inner ℝ (u a) x = h a)
    (hxb : inner ℝ (u b) x = h b) {γ α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcomb : u j = γ • u i + α • u a + β • u b) :
    (polyFacet S u h i ∩ polyFacet S u h j).Subsingleton := by
  have hlin : ∀ y, inner ℝ (u j) y =
      γ * inner ℝ (u i) y + α * inner ℝ (u a) y + β * inner ℝ (u b) y := by
    intro y
    rw [hcomb, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have key : ∀ y ∈ polyFacet S u h i ∩ polyFacet S u h j,
      α * (h a - inner ℝ (u a) y) = 0 ∧ β * (h b - inner ℝ (u b) y) = 0 := by
    rintro y ⟨⟨hyK, hyi⟩, ⟨-, hyj⟩⟩
    have h1 := hlin y
    have h2 := hlin x
    have h3 := hx j hj
    have h4 : 0 ≤ α * (h a - inner ℝ (u a) y) := mul_nonneg hα (by linarith [hyK a ha])
    have h5 : 0 ≤ β * (h b - inner ℝ (u b) y) := mul_nonneg hβ (by linarith [hyK b hb])
    rw [hyj, hyi] at h1
    rw [hxi, hxa, hxb] at h2
    constructor <;> nlinarith
  rintro y1 hy1 y2 hy2
  obtain ⟨⟨hy1K, hy1i⟩, ⟨-, hy1j⟩⟩ := hy1
  obtain ⟨⟨hy2K, hy2i⟩, ⟨-, hy2j⟩⟩ := hy2
  have k1 := key y1 ⟨⟨hy1K, hy1i⟩, ⟨hy1K, hy1j⟩⟩
  have k2 := key y2 ⟨⟨hy2K, hy2i⟩, ⟨hy2K, hy2j⟩⟩
  by_cases hα0 : α = 0 <;> by_cases hβ0 : β = 0
  ·
    exfalso
    rw [hα0, hβ0, zero_smul, zero_smul, add_zero, add_zero] at hcomb
    by_cases hγ : 0 ≤ γ
    · exact not_present_comb hfac hu hj hi hi hji hji hγ (le_refl 0)
        (by rw [hcomb, zero_smul, add_zero]) hy1j hy1i hy1i
    · push_neg at hγ
      obtain ⟨w, hwi, hwo⟩ := hfac i hi
      have hw := hwo j hj hji
      rw [hcomb, real_inner_smul_left, hwi] at hw
      rw [hcomb, real_inner_smul_left, hy1i] at hy1j
      linarith
  ·
    exfalso
    have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hy1b : inner ℝ (u b) y1 = h b := by
      have := k1.2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hβ0
      · linarith
    rw [hα0, zero_smul, add_zero] at hcomb
    by_cases hγ : 0 ≤ γ
    · exact not_present_comb hfac hu hj hi hb hji hjb hγ hβ hcomb hy1j hy1i hy1b
    · push_neg at hγ
      refine not_present_comb hfac hu hb hj hi (Ne.symm hjb) hbi (α := 1 / β) (β := -γ / β)
        (by positivity) (div_nonneg (by linarith) hβ) ?_ hy1b hy1j hy1i
      rw [hcomb, smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hβ0, one_smul,
        add_comm, ← add_assoc, ← add_smul]
      have : -γ / β + β⁻¹ * γ = 0 := by field_simp; ring
      rw [this, zero_smul, zero_add]
  ·
    exfalso
    have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hy1a : inner ℝ (u a) y1 = h a := by
      have := k1.1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hα0
      · linarith
    rw [hβ0, zero_smul, add_zero] at hcomb
    by_cases hγ : 0 ≤ γ
    · exact not_present_comb hfac hu hj hi ha hji hja hγ hα hcomb hy1j hy1i hy1a
    · push_neg at hγ
      refine not_present_comb hfac hu ha hj hi (Ne.symm hja) hai (α := 1 / α) (β := -γ / α)
        (by positivity) (div_nonneg (by linarith) hα) ?_ hy1a hy1j hy1i
      rw [hcomb, smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hα0, one_smul,
        add_comm, ← add_assoc, ← add_smul]
      have : -γ / α + α⁻¹ * γ = 0 := by field_simp; ring
      rw [this, zero_smul, zero_add]
  ·
    have ha1 : inner ℝ (u a) y1 = h a := by
      rcases mul_eq_zero.1 k1.1 with h | h
      · exact absurd h hα0
      · linarith
    have ha2 : inner ℝ (u a) y2 = h a := by
      rcases mul_eq_zero.1 k2.1 with h | h
      · exact absurd h hα0
      · linarith
    have hb1 : inner ℝ (u b) y1 = h b := by
      rcases mul_eq_zero.1 k1.2 with h | h
      · exact absurd h hβ0
      · linarith
    have hb2 : inner ℝ (u b) y2 = h b := by
      rcases mul_eq_zero.1 k2.2 with h | h
      · exact absurd h hβ0
      · linarith
    set d := y2 - y1 with hd
    have hdi : inner ℝ (u i) d = 0 := by rw [hd, inner_sub_right, hy1i, hy2i, sub_self]
    have hda : inner ℝ (u a) d = 0 := by rw [hd, inner_sub_right, ha1, ha2, sub_self]
    have hdb : inner ℝ (u b) d = 0 := by rw [hd, inner_sub_right, hb1, hb2, sub_self]
    have hp := perp_two_smul (u i) (u a) d hdi hda
    have hAb : inner ℝ (u b) (cross3 (u i) (u a)) = vol3 (u i) (u a) (u b) := by
      rw [real_inner_comm, inner_cross3]
    have h1 := congrArg (fun v => inner ℝ (u b) v) hp
    simp only [inner_smul_right, hdb, mul_zero, hAb] at h1
    have h2 : inner ℝ (cross3 (u i) (u a)) d = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hV
    rw [h2, zero_smul] at hp
    have hA : cross3 (u i) (u a) ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hAb; exact hV hAb.symm
    have hA2 : ‖cross3 (u i) (u a)‖ ^ 2 ≠ 0 := by positivity
    have := (smul_eq_zero.1 hp).resolve_left hA2
    rw [hd, sub_eq_zero] at this
    exact this.symm

lemma inner_cross3_cross3 (a b v : Space3) :
    inner ℝ (cross3 a b) (cross3 a v) =
      inner ℝ a a * inner ℝ b v - inner ℝ a v * inner ℝ a b := by
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

lemma mod_pred_succ {k m : ℕ} (hm : m < k) : ((m + 1) % k + k - 1) % k = m := by
  rcases Nat.lt_or_ge (m + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h, show m + 1 + k - 1 = m + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hm]
  · have : m + 1 = k := by omega
    rw [this, Nat.mod_self, show 0 + k - 1 = m by omega, Nat.mod_eq_of_lt hm]

lemma succ_mod_pred {k m : ℕ} (hm : m < k) : ((m + k - 1) % k + 1) % k = m := by
  have hk : 0 < k := by omega
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    rw [show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (show k - 1 < k by omega),
      Nat.sub_add_cancel hk, Nat.mod_self]
  · rw [show m + k - 1 = (m - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : m - 1 < k), Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hm]

lemma sum_range_pred_mod (k : ℕ) (G : ℕ → ℝ) :
    ∑ m ∈ range k, G ((m + k - 1) % k) = ∑ m ∈ range k, G m := by
  rw [← sum_range_succ_mod k (fun m => G ((m + k - 1) % k))]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mod_pred_succ (Finset.mem_range.1 hm)]

lemma polyForm_eq_polyBilin (k : ℕ) (θ p : ℕ → ℝ) : polyForm k θ p = polyBilin k θ p p := by
  unfold polyForm polyBilin
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold edgeForm edgeBilin
  ring

lemma facet_area_pos {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hfac : FacetsPresent S u h) {i : ι} (hi : i ∈ S) (c0 : Space3) {k : ℕ}
    {nbr : ι → ℕ → ι} {θ : ℕ → ℝ} (hk : 0 < k) (x : ℕ → Space3)
    (hxi : ∀ m < k, inner ℝ (u i) (x m) = h i)
    (hxj : ∀ m < k, inner ℝ (u (nbr i m)) (x m) = h (nbr i m))
    (hxb : ∀ m < k, inner ℝ (u (nbr i ((m + 1) % k))) (x m) = h (nbr i ((m + 1) % k)))
    (hmem : ∀ m < k, nbr i m ∈ S.erase i)
    (hnd : ∀ m < k, inner ℝ (u i) (u (nbr i m)) ^ 2 < 1)
    (hlen : ∀ m < k, edgeLen k θ (linkSupport u nbr i (fun l => h l - inner ℝ (u l) c0)) m =
      vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)) /
        √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2))
    (hW : ∀ m < k, 0 ≤ vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)))
    (hdir : ∀ m < k, x m - x ((m + k - 1) % k) =
      (vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)) /
        (1 - inner ℝ (u i) (u (nbr i m)) ^ 2)) • cross3 (u i) (u (nbr i m)))
    (hsec : ∀ d : Space3, ∃ m < k, ∃ γ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      d = γ • u i + α • u (nbr i m) + β • u (nbr i ((m + 1) % k))) :
    0 < polyForm k θ (linkSupport u nbr i (fun l => h l - inner ℝ (u l) c0)) := by
  set h' : ι → ℝ := fun l => h l - inner ℝ (u l) c0 with hh'
  set p := linkSupport u nbr i h' with hp
  have haa : inner ℝ (u i) (u i) = 1 := by rw [real_inner_self_eq_norm_sq, hu i hi]; norm_num
  obtain ⟨w, hwi, hwo⟩ := hfac i hi
  set v := w - c0 with hv
  set z := cross3 (u i) v with hz
  set c : ℕ → ℝ := fun m => inner ℝ (u i) (u (nbr i m)) with hc
  set W : ℕ → ℝ := fun m => vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)) with hWdef
  set lam : ℕ → ℝ := fun m => W m / (1 - c m ^ 2) with hlam
  have hs2 : ∀ m < k, 0 < 1 - c m ^ 2 := fun m hm => by simp only [hc]; linarith [hnd m hm]
  have hjS : ∀ m < k, nbr i m ∈ S := fun m hm => (Finset.mem_erase.1 (hmem m hm)).2
  have hji : ∀ m < k, nbr i m ≠ i := fun m hm => (Finset.mem_erase.1 (hmem m hm)).1
  have hgap : ∀ m < k, 0 < h (nbr i m) - inner ℝ (u (nbr i m)) w := fun m hm => by
    have := hwo (nbr i m) (hjS m hm) (hji m hm); linarith

  have hterm : ∀ m < k, edgeLen k θ p m * p m =
      lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) +
        inner ℝ (x m - x ((m + k - 1) % k)) z := by
    intro m hm
    have hsq : √(1 - c m ^ 2) ^ 2 = 1 - c m ^ 2 := Real.sq_sqrt (hs2 m hm).le
    have hspos : 0 < √(1 - c m ^ 2) := Real.sqrt_pos.2 (hs2 m hm)
    have hz' : inner ℝ (x m - x ((m + k - 1) % k)) z =
        lam m * (inner ℝ (u (nbr i m)) v - c m * inner ℝ (u i) v) := by
      rw [hdir m hm, real_inner_smul_left, hz, inner_cross3_cross3, haa]
      simp only [hlam, hWdef, hc]
      ring
    rw [hlen m hm, hz']
    have e2 : lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) +
        lam m * (inner ℝ (u (nbr i m)) v - c m * inner ℝ (u i) v) =
        lam m * (h' (nbr i m) - c m * h' i) := by
      simp only [hh', hv, inner_sub_right, hwi]; ring
    rw [e2]
    show W m / √(1 - c m ^ 2) * ((h' (nbr i m) - c m * h' i) / √(1 - c m ^ 2)) =
      lam m * (h' (nbr i m) - c m * h' i)
    rw [div_mul_div_comm, ← sq, hsq]
    simp only [hlam]
    ring
  have hsumz : ∑ m ∈ range k, inner ℝ (x m - x ((m + k - 1) % k)) z = 0 := by
    simp only [inner_sub_left, Finset.sum_sub_distrib]
    rw [sum_range_pred_mod k (fun m => inner ℝ (x m) z), sub_self]
  have hpf : polyForm k θ p =
      ∑ m ∈ range k, lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) := by
    rw [polyForm_eq_polyBilin, polyBilin_eq_sum_edgeLen,
      Finset.sum_congr rfl fun m hm => hterm m (Finset.mem_range.1 hm), Finset.sum_add_distrib,
      hsumz, add_zero]
  have hlam0 : ∀ m < k, 0 ≤ lam m := fun m hm => div_nonneg (hW m hm) (hs2 m hm).le
  rw [hpf]
  by_contra hcon
  push_neg at hcon
  have hzero : ∀ m < k, lam m = 0 := by
    intro m hm
    have hle := Finset.sum_eq_zero_iff_of_nonneg
      (s := range k) (f := fun m => lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w))
      (fun m hm => mul_nonneg (hlam0 m (Finset.mem_range.1 hm)) (hgap m (Finset.mem_range.1 hm)).le)
    have hsum0 : ∑ m ∈ range k, lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) = 0 :=
      le_antisymm hcon (Finset.sum_nonneg fun m hm =>
        mul_nonneg (hlam0 m (Finset.mem_range.1 hm)) (hgap m (Finset.mem_range.1 hm)).le)
    have := hle.1 hsum0 m (Finset.mem_range.2 hm)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (hgap m hm).ne'
  have hstep : ∀ m < k, x m = x ((m + k - 1) % k) := by
    intro m hm
    have := hdir m hm
    have h0 : W m / (1 - c m ^ 2) = 0 := hzero m hm
    simp only [hWdef, hc] at h0
    rw [h0, zero_smul, sub_eq_zero] at this
    exact this
  have hall : ∀ m < k, x m = x 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [hstep (n + 1) hn, show n + 1 + k - 1 = n + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : n < k)]
      exact ih (by omega)
  obtain ⟨m, hm, γ, α, β, hα, hβ, hd⟩ := hsec (w - x 0)
  have hm1 : (m + 1) % k < k := Nat.mod_lt _ hk
  have hda : inner ℝ (u (nbr i m)) (w - x 0) < 0 := by
    rw [inner_sub_right, ← hall m hm, hxj m hm]; linarith [hgap m hm]
  have hdb : inner ℝ (u (nbr i ((m + 1) % k))) (w - x 0) < 0 := by
    rw [inner_sub_right, ← hall m hm, hxb m hm]; linarith [hgap _ hm1]
  have hdi : inner ℝ (u i) (w - x 0) = 0 := by
    rw [inner_sub_right, hwi, hxi 0 hk, sub_self]
  have hnorm : ‖w - x 0‖ ^ 2 = α * inner ℝ (u (nbr i m)) (w - x 0) +
      β * inner ℝ (u (nbr i ((m + 1) % k))) (w - x 0) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hd]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hdi]
    ring
  have h1 : ‖w - x 0‖ ^ 2 ≤ 0 := by
    rw [hnorm]
    have := mul_nonpos_of_nonneg_of_nonpos hα hda.le
    have := mul_nonpos_of_nonneg_of_nonpos hβ hdb.le
    linarith
  have h2 : w - x 0 = 0 := by
    have := sq_nonneg ‖w - x 0‖
    exact norm_eq_zero.1 (by nlinarith)
  rw [h2, inner_zero_right] at hda
  exact lt_irrefl _ hda

lemma vol3_sub_left (a b c d : Space3) : vol3 (a - b) c d = vol3 a c d - vol3 b c d := by
  simp only [vol3, PiLp.sub_apply]; ring

theorem polytope_facetLinks_proof {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ h' : ι → ℝ, (∀ i ∈ S, 0 < h' i) ∧
      ∃ (k : ι → ℕ) (nbr : ι → ℕ → ι) (θ : ι → ℕ → ℝ) (T : Finset (ι × ι × ι)),
        (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧ LinkData S u k nbr θ T ∧
        (∀ i ∈ S, ∀ m < k i, nbr i m ∈ S.erase i) ∧
        (∀ i ∈ S, ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m') ∧
        (∀ i ∈ S, ∀ m < k i, edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m))) ∧
        (∀ i ∈ S, ∀ j ∈ S.erase i, (∀ m < k i, nbr i m ≠ j) →
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) = 0) ∧
        (∀ i ∈ S, 0 < polyForm (k i) (θ i) (linkSupport u nbr i h')) := by
  obtain ⟨c0, T, hc0, hfan, hused, hvert⟩ := polytope_refined_fan hu hbdd hfac
  choose! vx hvxK hvx using hvert
  obtain ⟨k, nbr, θ, T', hval, hL, hmem, hinj, hcone, hpos, hsec⟩ := hfan.exists_links hu hused
  set h' : ι → ℝ := fun l => h l - inner ℝ (u l) c0 with hh'
  set X : ι → ℕ → Space3 := fun i m => vx {i, nbr i m, nbr i ((m + 1) % k i)} with hX
  have hkpos : ∀ i ∈ S, 0 < k i := fun i hi => by have := (hval i hi).three_le; omega
  have hm1 : ∀ i ∈ S, ∀ m < k i, (m + 1) % k i < k i := fun i hi m _ =>
    Nat.mod_lt _ (hkpos i hi)
  have hXK : ∀ i ∈ S, ∀ m < k i, X i m ∈ polyK S u h := fun i hi m hm =>
    hvxK _ (hcone i hi m hm)
  have hXi : ∀ i ∈ S, ∀ m < k i, inner ℝ (u i) (X i m) = h i := fun i hi m hm =>
    hvx _ (hcone i hi m hm) i (by simp)
  have hXj : ∀ i ∈ S, ∀ m < k i, inner ℝ (u (nbr i m)) (X i m) = h (nbr i m) := fun i hi m hm =>
    hvx _ (hcone i hi m hm) _ (by simp)
  have hXb : ∀ i ∈ S, ∀ m < k i, inner ℝ (u (nbr i ((m + 1) % k i))) (X i m) =
      h (nbr i ((m + 1) % k i)) := fun i hi m hm => hvx _ (hcone i hi m hm) _ (by simp)
  have hnS : ∀ i ∈ S, ∀ m < k i, nbr i m ∈ S := fun i hi m hm =>
    (Finset.mem_erase.1 (hmem i hi m hm)).2

  have hlink : ∀ i ∈ S, ∀ l (y : Space3), inner ℝ (u i) y = h i → inner ℝ (u (nbr i l)) y =
      h (nbr i l) → linkSupport u nbr i h' l =
        (inner ℝ (u (nbr i l)) (y - c0) - inner ℝ (u i) (u (nbr i l)) * inner ℝ (u i) (y - c0)) /
          √(1 - inner ℝ (u i) (u (nbr i l)) ^ 2) := by
    intro i hi l y hyi hyl
    simp only [linkSupport, hh', inner_sub_right, hyi, hyl]

  have hE : ∀ i ∈ S, ∀ m < k i,
      edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
        vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) /
          √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) ∧
      Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m)) =
        vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) /
          √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) ∧
      0 ≤ vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) ∧
      X i m - X i ((m + k i - 1) % k i) =
        (vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) /
          (1 - inner ℝ (u i) (u (nbr i m)) ^ 2)) • cross3 (u i) (u (nbr i m)) := by
    intro i hi m hm
    set mp := (m + k i - 1) % k i with hmp_def
    have hmp : mp < k i := Nat.mod_lt _ (hkpos i hi)
    have hmpm : (mp + 1) % k i = m := succ_mod_pred hm
    have hva : 0 < vol3 (u i) (u (nbr i mp)) (u (nbr i m)) := by
      have := hpos i hi mp hmp; rwa [hmpm] at this
    have hvb := hpos i hi m hm
    have hXmpj : inner ℝ (u (nbr i m)) (X i mp) = h (nbr i m) := by
      have := hXb i hi mp hmp; rwa [hmpm] at this
    obtain ⟨hdiam, hW, hdir⟩ := facet_inter_diam hu hi (hnS i hi m hm) (hnS i hi mp hmp)
      (hnS i hi _ (hm1 i hi m hm)) (hL.nondeg i hi m hm) (hXK i hi mp hmp) (hXi i hi mp hmp)
      hXmpj (hXj i hi mp hmp) (hXK i hi m hm) (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm)
      hva hvb
    refine ⟨?_, hdiam, hW, hdir⟩
    have t2 : (linkSupport u nbr i h' ((m + 1) % k i) -
        linkSupport u nbr i h' m * Real.cos (θ i m)) / Real.sin (θ i m) =
        vol3 (X i m - c0) (u i) (u (nbr i m)) / √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) := by
      rw [hlink i hi _ (X i m) (hXi i hi m hm) (hXb i hi m hm),
        hlink i hi m (X i m) (hXi i hi m hm) (hXj i hi m hm)]
      exact edge_half_right (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi m hm)
        (hL.nondeg i hi m hm) (hL.nondeg i hi _ (hm1 i hi m hm)) (hL.sin_eq i hi m hm)
        (hL.cos_eq i hi m hm)
    have t1 : (linkSupport u nbr i h' mp - linkSupport u nbr i h' m * Real.cos (θ i mp)) /
        Real.sin (θ i mp) =
        -vol3 (X i mp - c0) (u i) (u (nbr i m)) / √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) := by
      rw [hlink i hi mp (X i mp) (hXi i hi mp hmp) (hXj i hi mp hmp),
        hlink i hi m (X i mp) (hXi i hi mp hmp) hXmpj]
      have hs := hL.sin_eq i hi mp hmp
      have hc := hL.cos_eq i hi mp hmp
      rw [hmpm] at hs hc
      exact edge_half_left (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi mp hmp)
        (hL.nondeg i hi m hm) (hL.nondeg i hi mp hmp) hs hc
    unfold edgeLen
    rw [← hmp_def, t1, t2, vol3_sub_left (X i m) (X i mp)]
    rw [vol3_sub_left (X i m) c0, vol3_sub_left (X i mp) c0]
    ring
  refine ⟨h', fun i hi => by simp only [hh']; linarith [hc0 i hi], k, nbr, θ, T', hval, hL, hmem,
    hinj, fun i hi m hm => (hE i hi m hm).1.trans (hE i hi m hm).2.1.symm, ?_, ?_⟩
  · intro i hi j hj hnot
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.1 hj
    obtain ⟨m, hm, γ, α, β, hα, hβ, hcomb⟩ := hsec i hi (u j)
    have hb := hm1 i hi m hm
    apply Metric.diam_subsingleton
    exact facet_inter_subsingleton hu hfac hi hjS (hnS i hi m hm) (hnS i hi _ hb) hji
      (Ne.symm (hnot m hm)) (Ne.symm (hnot _ hb)) (Finset.mem_erase.1 (hmem i hi m hm)).1
      (Finset.mem_erase.1 (hmem i hi _ hb)).1 (hpos i hi m hm).ne' (hXK i hi m hm)
      (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm) hα hβ hcomb
  · intro i hi
    exact facet_area_pos hu hfac hi c0 (hkpos i hi) (X i) (hXi i hi) (hXj i hi) (hXb i hi)
      (hmem i hi) (hL.nondeg i hi) (fun m hm => (hE i hi m hm).1)
      (fun m hm => (hE i hi m hm).2.2.1) (fun m hm => (hE i hi m hm).2.2.2) (hsec i hi)

end

end FacetLinksProof
section FanTheorem

open scoped BigOperators

noncomputable section

open Classical

variable {ι : Type*}

theorem noNegativePlane_of_approx {S : Finset ι} {W : ι → ι → ℝ}
    (happrox : ∀ ε > 0, ∃ M : ι → ι → ℝ, NoNegativePlane S M ∧
      ∀ i ∈ S, ∀ j ∈ S, |M i j - W i j| < ε) :
    NoNegativePlane S W := by
  intro f g hneg
  obtain ⟨hA, hD⟩ := gram_of_negPlane hneg

  choose M hM hMW using fun n : ℕ => happrox (1 / ((n : ℝ) + 1)) (by positivity)
  have hconv : ∀ i ∈ S, ∀ j ∈ S,
      Filter.Tendsto (fun n => M n i j) Filter.atTop (nhds (W i j)) := by
    intro i hi j hj
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |M n i j - W i j| < 1 / ((n : ℝ) + 1) := hMW n i hi j hj
      _ ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
      _ < ε := hN
  have hbil : ∀ p q : ι → ℝ, Filter.Tendsto (fun n => bilinForm S (M n) p q) Filter.atTop
      (nhds (bilinForm S W p q)) := by
    intro p q
    unfold bilinForm
    refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
    exact ((hconv i hi j hj).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hAt := hbil f f
  have hCt := hbil g g
  have hBt := (hbil f g).add (hbil g f)
  have hDt := ((tendsto_const_nhds (x := (4 : ℝ))).mul hAt |>.mul hCt).sub (hBt.pow 2)
  have e1 := hAt.eventually (gt_mem_nhds hA)
  have e2 := hDt.eventually (lt_mem_nhds hD)
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  apply hM n f g
  intro a b hab
  rw [quadForm_comb]
  have := binary_neg_of_disc hn1 hn2 a b hab
  linarith

theorem noNegativePlane_of_diag_congr {S : Finset ι} {W : ι → ι → ℝ} (r : ι → ℝ)
    (hr : ∀ i ∈ S, r i ≠ 0) (h : NoNegativePlane S (fun i j => r i * W i j * r j)) :
    NoNegativePlane S W := by
  intro f g hneg
  apply h (fun i => f i / r i) (fun i => g i / r i)
  intro a b hab
  have := hneg a b hab
  convert this using 1
  unfold quadForm
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hri := hr i hi
  have hrj := hr j hj
  field_simp

theorem polytopeHessian_connected {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ polytopeHessian S u h i j < 0 :=
  polytopeHessian_connected_aux hu hbdd hfac

theorem polytope_facetLinks {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ h' : ι → ℝ, (∀ i ∈ S, 0 < h' i) ∧
      ∃ (k : ι → ℕ) (nbr : ι → ℕ → ι) (θ : ι → ℕ → ℝ) (T : Finset (ι × ι × ι)),
        (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧ LinkData S u k nbr θ T ∧
        (∀ i ∈ S, ∀ m < k i, nbr i m ∈ S.erase i) ∧
        (∀ i ∈ S, ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m') ∧
        (∀ i ∈ S, ∀ m < k i, edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m))) ∧
        (∀ i ∈ S, ∀ j ∈ S.erase i, (∀ m < k i, nbr i m ≠ j) →
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) = 0) ∧
        (∀ i ∈ S, 0 < polyForm (k i) (θ i) (linkSupport u nbr i h')) :=
  polytope_facetLinks_proof hu hbdd hfac

theorem polytope_facetForms {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ h' : ι → ℝ, (∀ i ∈ S, 0 < h' i) ∧
      ∃ (k : ι → ℕ) (θ : ι → ℕ → ℝ) (G : ι → (ι → ℝ) → ℕ → ℝ),
        (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧
        (∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, polytopeHessian S u h i j * f j =
          polyBilin (k i) (θ i) (G i h') (G i f)) ∧
        (∀ f : ι → ℝ, -quadForm S (polytopeHessian S u h) f =
          ∑ i ∈ S, h' i * polyForm (k i) (θ i) (G i f)) ∧
        (∀ i ∈ S, 0 < polyForm (k i) (θ i) (G i h')) := by
  obtain ⟨h', hh', k, nbr, θ, T, hθ, hL, hmem, hinj, hlen, hzero, harea⟩ :=
    polytope_facetLinks hu hbdd hfac
  have hrow : ∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, polytopeHessian S u h i j * f j =
      polyBilin (k i) (θ i) (linkSupport u nbr i h') (linkSupport u nbr i f) :=
    fun f i hi => facetRow_of_edges h' hi (hmem i hi) (hinj i hi) (hlen i hi) (hzero i hi) f
  exact ⟨h', hh', k, θ, fun i f => linkSupport u nbr i f, hθ, hrow,
    facetForms_sym_of_row hL _ h' hrow, harea⟩

theorem polytopeHessian_noNegativePlane {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    NoNegativePlane S (polytopeHessian S u h) := by
  obtain ⟨h', hh', k, θ, G, hθ, hrow, hsym, harea⟩ := polytope_facetForms hu hbdd hfac
  exact noNegativePlane_of_facetForms (polytopeHessian_symm S u h)
    (fun i _ j _ hij => polytopeHessian_offdiag_nonpos S u h hij)
    (polytopeHessian_connected hu hbdd hfac) h' hh' k θ hθ G hrow hsym harea

theorem fan_support_exists {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    ∃ (g : Finset ι → Space3) (h : ι → ℝ), FanSupport S u T W g h := by
  obtain ⟨g, hg⟩ := fan_gradient_exists hfan hused hWs hsupp hker
  obtain ⟨h, hs⟩ := hg.fanSupport hfan hu hused hneg
  exact ⟨g, h, hs⟩

theorem fan_matrix_approx {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    ∀ ε > 0, ∃ h : ι → ℝ, Bornology.IsBounded (polyK S u h) ∧ FacetsPresent S u h ∧
      ∀ i ∈ S, ∀ j ∈ S, |polytopeHessian S u h i j - W i j| < ε := by
  obtain ⟨g, h, hs⟩ := fan_support_exists hfan hu hused hWs hneg hsupp hker
  exact hfan.matrix_approx_of_support hu hinj hused hsupp hker hs

theorem fan_theorem_unit {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    NoNegativePlane S W := by
  apply noNegativePlane_of_approx
  intro ε hε
  obtain ⟨h, hbdd, hfac, hclose⟩ := fan_matrix_approx hfan hu hinj hused hWs hneg hsupp hker ε hε
  exact ⟨_, polytopeHessian_noNegativePlane hu hbdd hfac, hclose⟩

theorem fan_theorem {S : Finset ι} {v : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S v T) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) (hv : ∀ i ∈ S, v i ≠ 0)
    (hray : ∀ i ∈ S, ∀ j ∈ S, ∀ c : ℝ, 0 < c → v i = c • v j → i = j)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • v j = 0) :
    NoNegativePlane S W := by
  set r : ι → ℝ := fun i => ‖v i‖
  have hr : ∀ i ∈ S, 0 < r i := fun i hi => norm_pos_iff.2 (hv i hi)
  apply noNegativePlane_of_diag_congr r fun i hi => (hr i hi).ne'
  set u : ι → Space3 := fun i => (r i)⁻¹ • v i
  have hfan' : IsSimplicialFan S u T := hfan.smul _ fun i hi => inv_pos.2 (hr i hi)
  have hu : ∀ i ∈ S, ‖u i‖ = 1 := by
    intro i hi
    simp only [u, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hr i hi)]
    exact inv_mul_cancel₀ (hr i hi).ne'
  refine fan_theorem_unit hfan' hu ?_ hused ?_ ?_ ?_ ?_
  · intro i hi j hj hij
    apply hray i hi j hj (r i / r j) (div_pos (hr i hi) (hr j hj))
    have := congrArg (fun w => r i • w) hij
    simp only [u, smul_smul, mul_inv_cancel₀ (hr i hi).ne', one_smul] at this
    rw [this, div_eq_mul_inv]
  · intro i j
    simp only [hWs i j]
    ring
  · intro i hi j hj hij
    have := hneg i hi j hj hij
    have := (hr i hi).le
    have := (hr j hj).le
    have : 0 ≤ r i * r j := by positivity
    nlinarith
  · intro i hi j hj hij hW
    apply hsupp i hi j hj hij
    intro h0
    apply hW
    simp [h0]
  · intro i hi
    have := hker i hi
    calc ∑ j ∈ S, (r i * W i j * r j) • u j = r i • ∑ j ∈ S, W i j • v j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [u, smul_smul]
          congr 1
          field_simp [(hr j hj).ne']
      _ = 0 := by rw [this, smul_zero]

end

end FanTheorem
section LiftedFan

open scoped BigOperators
open Filter Topology

noncomputable section

open Classical

def liftedForm (X : Finset Plane) (lam mu : Plane → Plane → ℝ) (s t : Plane → ℝ) : ℝ :=
  (1 / 2) * ∑ x ∈ X, ∑ y ∈ X, lam x y * ((s x - s y) ^ 2 + (t x - t y) ^ 2) -
    ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x + t y) ^ 2

def liftPt (x : Plane) : Space3 := !₂[x 0, x 1, 1]

def liftVec : Plane ⊕ Plane → Space3
  | Sum.inl x => liftPt x
  | Sum.inr x => -liftPt x

def liftedMatrix (X : Finset Plane) (lam mu : Plane → Plane → ℝ) :
    Plane ⊕ Plane → Plane ⊕ Plane → ℝ
  | Sum.inl x, Sum.inl y => (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y
  | Sum.inr x, Sum.inr y => (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y
  | Sum.inl x, Sum.inr y => -mu x y
  | Sum.inr x, Sum.inl y => -mu x y

lemma sum_sum_antisymm (X : Finset Plane) (g : Plane → Plane → ℝ)
    (hg : ∀ x y, g x y = -g y x) : ∑ x ∈ X, ∑ y ∈ X, g x y = 0 := by
  have h : ∑ x ∈ X, ∑ y ∈ X, g x y = -∑ x ∈ X, ∑ y ∈ X, g x y := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hg x y
  linarith

lemma sum_ite_mul_eq (X : Finset Plane) {x : Plane} (hx : x ∈ X) (c a : ℝ) (b : Plane → ℝ) :
    ∑ y ∈ X, (if x = y then c else 0) * a * b y = c * a * b x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [Ne.symm hyx]
  · intro h; exact absurd hx h

theorem liftedForm_eq_quadForm (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x) (s t : Plane → ℝ) :
    liftedForm X lam mu s t = quadForm (X.disjSum X) (liftedMatrix X lam mu) (Sum.elim s t) := by
  unfold quadForm
  rw [Finset.sum_disjSum]
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, liftedMatrix]
  have hrow : ∀ x ∈ X, ∀ f : Plane → ℝ,
      ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * f x * f y =
        ∑ y ∈ X, ((lam x y - mu x y) * f x * f x - lam x y * f x * f y) := by
    intro x hx f
    simp only [sub_mul, Finset.sum_sub_distrib, sum_ite_mul_eq X hx, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← sub_eq_zero]
  unfold liftedForm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have : ∀ x ∈ X,
      ((1 / 2) * ∑ y ∈ X, lam x y * ((s x - s y) ^ 2 + (t x - t y) ^ 2) -
        ∑ y ∈ X, mu x y * (s x + t y) ^ 2) -
      ((∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * s x * s y +
          ∑ y ∈ X, -mu x y * s x * t y) +
        (∑ y ∈ X, -mu x y * t x * s y +
          ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * t x * t y)) =
      ∑ y ∈ X, ((1 / 2) * lam x y * (s y ^ 2 - s x ^ 2 + t y ^ 2 - t x ^ 2) +
        (mu x y * t x ^ 2 - mu x y * t y ^ 2) + (mu x y * t x * s y - mu x y * s x * t y)) := by
    intro x hx
    rw [hrow x hx s, hrow x hx t, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [Finset.sum_congr rfl this]
  apply sum_sum_antisymm
  intro x y
  rw [hlams y x, hmus y x]
  ring

@[simp] lemma liftPt_apply_zero (x : Plane) : liftPt x 0 = x 0 := rfl
@[simp] lemma liftPt_apply_one (x : Plane) : liftPt x 1 = x 1 := rfl
@[simp] lemma liftPt_apply_two (x : Plane) : liftPt x 2 = 1 := rfl

lemma liftPt_ne_zero (x : Plane) : liftPt x ≠ 0 := by
  intro h
  have := congrArg (fun w : Space3 => w 2) h
  simp at this

lemma liftVec_ne_zero (i : Plane ⊕ Plane) : liftVec i ≠ 0 := by
  cases i with
  | inl x => exact liftPt_ne_zero x
  | inr x => simpa [liftVec] using liftPt_ne_zero x

lemma liftPt_eq_iff (x y : Plane) : liftPt x = liftPt y ↔ x = y := by
  constructor
  · intro h
    have h0 := congrArg (fun w : Space3 => w 0) h
    have h1 := congrArg (fun w : Space3 => w 1) h
    simp only [liftPt_apply_zero, liftPt_apply_one] at h0 h1
    ext k; fin_cases k <;> simp [h0, h1]
  · rintro rfl; rfl

lemma liftVec_ray (i j : Plane ⊕ Plane) (c : ℝ) (hc : 0 < c) (h : liftVec i = c • liftVec j) :
    i = j := by
  have h2 := congrArg (fun w : Space3 => w 2) h
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      simp [liftVec] at h2
      subst h2
      simp only [liftVec, one_smul, liftPt_eq_iff] at h
      rw [h]
    | inr y =>
      simp [liftVec] at h2
      linarith
  | inr x =>
    cases j with
    | inl y =>
      simp [liftVec] at h2
      linarith
    | inr y =>
      simp [liftVec] at h2
      subst h2
      simp only [liftVec, one_smul, neg_inj, liftPt_eq_iff] at h
      rw [h]

lemma liftedMatrix_symm (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x) (i j : Plane ⊕ Plane) :
    liftedMatrix X lam mu i j = liftedMatrix X lam mu j i := by
  cases i <;> cases j <;> simp only [liftedMatrix] <;>
    first
    | (rw [hmus])
    | (split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all)

lemma liftedMatrix_offdiag_nonpos (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y) (i j : Plane ⊕ Plane) (hij : i ≠ j) :
    liftedMatrix X lam mu i j ≤ 0 := by
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      simp [liftedMatrix, hxy, hlam0 x y]
    | inr y => simp [liftedMatrix, hmu0 x y]
  | inr x =>
    cases j with
    | inl y => simp [liftedMatrix, hmu0 x y]
    | inr y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      simp [liftedMatrix, hxy, hlam0 x y]

lemma liftedMatrix_support (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (i j : Plane ⊕ Plane) (hij : i ≠ j) (hW : liftedMatrix X lam mu i j ≠ 0) :
    (∃ x y, dist x y = 1 ∧
      ((i = Sum.inl x ∧ j = Sum.inl y) ∨ (i = Sum.inr x ∧ j = Sum.inr y))) ∨
    (∃ x y, dist x y = diam X ∧
      ((i = Sum.inl x ∧ j = Sum.inr y) ∨ (i = Sum.inr x ∧ j = Sum.inl y))) := by
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      refine Or.inl ⟨x, y, ?_, Or.inl ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hxy, hlam1 x y h])
    | inr y =>
      refine Or.inr ⟨x, y, ?_, Or.inl ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hmuD x y h])
  | inr x =>
    cases j with
    | inl y =>
      refine Or.inr ⟨x, y, ?_, Or.inr ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hmuD x y h])
    | inr y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      refine Or.inl ⟨x, y, ?_, Or.inr ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hxy, hlam1 x y h])

theorem liftedMatrix_ker (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (i : Plane ⊕ Plane) (hi : i ∈ X.disjSum X) :
    ∑ j ∈ X.disjSum X, liftedMatrix X lam mu i j • liftVec j = 0 := by
  have key : ∀ x ∈ X, ∀ F : Plane → ℝ,
      ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * F y +
        ∑ y ∈ X, -mu x y * -F y =
      ∑ y ∈ X, lam x y * (F x - F y) - ∑ y ∈ X, mu x y * (F x - F y) := by
    intro x hx F
    have h1 : ∑ y ∈ X, (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) * F y =
        (∑ z ∈ X, (lam x z - mu x z)) * F x := by
      have := sum_ite_mul_eq X hx (∑ z ∈ X, (lam x z - mu x z)) 1 F
      simpa using this
    have e : ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * F y =
        ∑ y ∈ X, (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) * F y -
          ∑ y ∈ X, lam x y * F y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, h1]
    simp only [neg_mul_neg, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  have hcoord : ∀ x ∈ X, ∀ k : Fin 2,
      ∑ y ∈ X, lam x y * (x k - y k) = ∑ y ∈ X, mu x y * (x k - y k) := by
    intro x hx k
    have := congrArg (fun w : Plane => w k) (heq x hx)
    simpa using this
  have hF : ∀ x ∈ X, ∀ k : Fin 3,
      ∑ y ∈ X, lam x y * (liftPt x k - liftPt y k) =
        ∑ y ∈ X, mu x y * (liftPt x k - liftPt y k) := by
    intro x hx k
    fin_cases k
    · simpa using hcoord x hx 0
    · simpa using hcoord x hx 1
    · simp
  rcases i with x | x
  · have hx : x ∈ X := by simpa using hi
    ext k
    rw [Finset.sum_disjSum]
    have := key x hx (fun y => liftPt y k)
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg,
      WithLp.ofLp_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul, liftedMatrix, liftVec]
    linarith [hF x hx k]
  · have hx : x ∈ X := by simpa using hi
    ext k
    rw [Finset.sum_disjSum]
    have := key x hx (fun y => liftPt y k)
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg,
      WithLp.ofLp_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul, liftedMatrix, liftVec]
    have h2 : ∑ y ∈ X, -mu x y * liftPt y k +
        ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) *
          -liftPt y k =
        -(∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) *
            liftPt y k + ∑ y ∈ X, -mu x y * -liftPt y k) := by
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
      ring
    linarith [hF x hx k]

lemma dist_sq_coords (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma diam_pair_inner_le {X : Finset Plane} {x y z : Plane} (hy : y ∈ X) (hz : z ∈ X)
    (hxy : dist x y = diam X) :
    (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) ≤ diam X ^ 2 ∧
      ((x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) = diam X ^ 2 → z = x) := by
  have ha : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = diam X ^ 2 := by
    rw [← dist_sq_coords, hxy]
  have hb : (z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2 ≤ diam X ^ 2 := by
    rw [← dist_sq_coords]
    have h1 := dist_le_diam hz hy
    have h0 := dist_nonneg (x := z) (y := y)
    nlinarith
  refine ⟨by nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)], fun heq => ?_⟩
  have h0 : (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]
  have e0 : z 0 = x 0 := by nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]
  have e1 : z 1 = x 1 := by nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]
  ext k; fin_cases k
  · exact e0
  · exact e1

lemma inner_liftPt (a : Space3) (z : Plane) :
    inner ℝ a (liftPt z) = a 0 * z 0 + a 1 * z 1 + a 2 := by
  rw [inner_eq_coords]; simp

lemma inner_liftVec_inl (a : Space3) (z : Plane) :
    inner ℝ a (liftVec (Sum.inl z)) = a 0 * z 0 + a 1 * z 1 + a 2 := inner_liftPt a z

lemma inner_liftVec_inr (a : Space3) (z : Plane) :
    inner ℝ a (liftVec (Sum.inr z)) = -(a 0 * z 0 + a 1 * z 1 + a 2) := by
  simp only [liftVec, inner_neg_right, inner_liftPt]

lemma liftVec_posSpan {X : Finset Plane} (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    RegularFan.PosSpan (X.disjSum X) liftVec := by
  intro d hd
  by_contra h
  push_neg at h
  have hz : ∀ x ∈ X, d 0 * x 0 + d 1 * x 1 + d 2 = 0 := by
    intro x hx
    have h1 := h (Sum.inl x) (by simpa using hx)
    have h2 := h (Sum.inr x) (by simpa using hx)
    rw [inner_liftVec_inl] at h1
    rw [inner_liftVec_inr] at h2
    linarith
  apply hcol
  rcases X.eq_empty_or_nonempty with hX | ⟨p0, hp0⟩
  · rw [hX, Finset.coe_empty]; exact collinear_empty ℝ _
  by_cases h01 : d 0 = 0 ∧ d 1 = 0
  · exfalso
    have h2 : d 2 = 0 := by have := hz p0 hp0; rw [h01.1, h01.2] at this; linarith
    apply hd
    ext i; fin_cases i
    · exact h01.1
    · exact h01.2
    · exact h2
  have hn : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    rcases not_and_or.1 h01 with h0 | h0
    · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (d 1)]
    · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (d 0)]
  rw [collinear_iff_of_mem (Finset.mem_coe.2 hp0)]
  refine ⟨!₂[-d 1, d 0], fun p hp => ?_⟩
  have hp' := hz p (Finset.mem_coe.1 hp)
  have hp0' := hz p0 hp0
  refine ⟨(d 0 * (p 1 - p0 1) - d 1 * (p 0 - p0 0)) / (d 0 ^ 2 + d 1 ^ 2), ?_⟩
  ext i; fin_cases i
  · simp only [vadd_eq_add]
    simp
    field_simp
    linear_combination (d 0) * (hp' - hp0')
  · simp only [vadd_eq_add]
    simp
    field_simp
    linear_combination (d 1) * (hp' - hp0')

def liftHt (ε : ℝ) : Plane ⊕ Plane → ℝ :=
  Sum.elim (fun x => 1 + ε * (x 0 ^ 2 + x 1 ^ 2)) (fun x => 1 + ε * (x 0 ^ 2 + x 1 ^ 2))

lemma strictWit_swap {X : Finset Plane} {ε : ℝ} {B : Finset (Plane ⊕ Plane)} {a : Space3}
    (h : RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) B a) :
    RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) (B.image Sum.swap) (-a) := by
  intro m hm
  have hm' : m.swap ∈ X.disjSum X := by cases m <;> simpa using hm
  obtain ⟨h1, h2⟩ := h m.swap hm'
  have hinner : inner ℝ (-a) (liftVec m) = inner ℝ a (liftVec m.swap) := by
    cases m <;> simp [liftVec, inner_neg_left, inner_neg_right]
  have hht : liftHt ε m = liftHt ε m.swap := by cases m <;> rfl
  have hmem : m ∈ B.image Sum.swap ↔ m.swap ∈ B := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro hb; exact ⟨_, hb, Sum.swap_swap _⟩
  rw [hinner, hht, hmem]
  exact ⟨h1, h2⟩

lemma circle_wit {X : Finset Plane} {ε : ℝ} (hε : 0 < ε) (c : Plane) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hc : ε * (c 0 ^ 2 + c 1 ^ 2) < 1) (B : Finset (Plane ⊕ Plane))
    (hB : ∀ z ∈ X, (Sum.inl z ∈ B → (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 = ρ) ∧
      (Sum.inl z ∉ B → ρ < (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2))
    (hBr : ∀ z, Sum.inr z ∉ B) :
    RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) B
      !₂[2 * ε * c 0, 2 * ε * c 1, 1 - ε * (c 0 ^ 2 + c 1 ^ 2) + ε * ρ] := by
  rintro (z | z) hz
  · have hz' : z ∈ X := by simpa using hz
    rw [inner_liftVec_inl]
    simp only [liftHt, Sum.elim_inl]
    obtain ⟨h1, h2⟩ := hB z hz'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h1 h
      simp
      linear_combination (-ε) * this
    · have := h2 h
      simp
      nlinarith
  · refine ⟨fun h => absurd h (hBr z), fun _ => ?_⟩
    rw [inner_liftVec_inr]
    simp only [liftHt, Sum.elim_inr]
    simp
    nlinarith [mul_nonneg hε.le (sq_nonneg (z 0 + c 0)), mul_nonneg hε.le (sq_nonneg (z 1 + c 1)),
      mul_nonneg hε.le hρ]

lemma coords_eq_of_sq_eq_zero {x y : Plane} (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 0) :
    x = y := by
  have h0 : x 0 = y 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have h1 : x 1 = y 1 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma liftPt_dual {x y : Plane} (hxy : x ≠ y) :
    ∃ d : Space3, inner ℝ d (liftPt x) = 1 ∧ inner ℝ d (liftPt y) = 0 := by
  set n := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
  have hn : n ≠ 0 := fun h => hxy (coords_eq_of_sq_eq_zero h)
  refine ⟨!₂[(x 0 - y 0) / n, (x 1 - y 1) / n, -((x 0 - y 0) * y 0 + (x 1 - y 1) * y 1) / n],
    ?_, ?_⟩
  · rw [inner_liftPt]; simp; field_simp; ring
  · rw [inner_liftPt]; simp; field_simp; ring

lemma liftVec_dual_single (i : Plane ⊕ Plane) : ∃ d : Space3, inner ℝ d (liftVec i) = 1 := by
  rcases i with z | z
  · exact ⟨!₂[0, 0, 1], by rw [inner_liftVec_inl]; simp⟩
  · exact ⟨!₂[0, 0, -1], by rw [inner_liftVec_inr]; simp⟩

lemma liftVec_dual (i j : Plane ⊕ Plane) (h : Sum.elim id id i ≠ Sum.elim id id j) :
    ∃ d : Space3, inner ℝ d (liftVec i) = 1 ∧ inner ℝ d (liftVec j) = 0 := by
  rcases i with x | x <;> rcases j with y | y <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h
  · exact liftPt_dual h
  · obtain ⟨d, h1, h2⟩ := liftPt_dual h
    exact ⟨d, h1, by simp [liftVec, inner_neg_right, h2]⟩
  · obtain ⟨d, h1, h2⟩ := liftPt_dual h
    exact ⟨-d, by simp [liftVec, inner_neg_right, h1], by simp [liftVec, h2]⟩
  · obtain ⟨d, h1, h2⟩ := liftPt_dual h
    exact ⟨-d, by simp [liftVec, inner_neg_right, h1], by simp [liftVec, inner_neg_right, h2]⟩

lemma lifted_hasDual_pair {i j : Plane ⊕ Plane} (h : Sum.elim id id i ≠ Sum.elim id id j) :
    RegularFan.HasDual liftVec {i, j} := by
  convert RegularFan.hasDual_pair (liftVec_dual i j h) (liftVec_dual j i (Ne.symm h))

lemma diam_wit_eventually {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : dist x y = diam X) (hD : 0 < diam X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε)
      {Sum.inl x, Sum.inr y} a := by
  set D := diam X
  have hD2 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = D ^ 2 := by rw [← dist_sq_coords, hxy]
  have hDne : D ^ 2 ≠ 0 := by positivity
  set sx := x 0 ^ 2 + x 1 ^ 2
  set sy := y 0 ^ 2 + y 1 ^ 2
  set q : Plane → ℝ := fun z =>
    (x 0 - y 0) * (z 0 - (x 0 + y 0) / 2) + (x 1 - y 1) * (z 1 - (x 1 + y 1) / 2)
  set A : Plane → ℝ := fun z => 2 / D ^ 2 * q z
  set Bc : Plane → ℝ := fun z => (sx + sy) / D ^ 2 * q z + (sx - sy) / 2
  set a : ℝ → Space3 := fun ε =>
    !₂[(2 / D ^ 2 + ε * (sx + sy) / D ^ 2) * (x 0 - y 0),
      (2 / D ^ 2 + ε * (sx + sy) / D ^ 2) * (x 1 - y 1),
      ε * (sx - sy) / 2 - (2 / D ^ 2 + ε * (sx + sy) / D ^ 2) *
        ((x 0 - y 0) * (x 0 + y 0) / 2 + (x 1 - y 1) * (x 1 + y 1) / 2)]
  have hval : ∀ ε z, inner ℝ (a ε) (liftPt z) = A z + ε * Bc z := by
    intro ε z
    rw [inner_liftPt]
    simp [a, A, Bc, q]
    field_simp
    ring
  have hqx : q x = D ^ 2 / 2 := by simp only [q]; linear_combination hD2 / 2
  have hqy : q y = -(D ^ 2 / 2) := by simp only [q]; linear_combination -hD2 / 2
  have hlim : ∀ {p r s w : ℝ}, p < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε * s < r + ε * w := by
    intro p r s w hpr
    have h1 : Tendsto (fun ε : ℝ => p + ε * s) (𝓝[>] 0) (𝓝 p) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun ε : ℝ => p + ε * s) := by fun_prop
      simpa using this.tendsto 0
    have h2 : Tendsto (fun ε : ℝ => r + ε * w) (𝓝[>] 0) (𝓝 r) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun ε : ℝ => r + ε * w) := by fun_prop
      simpa using this.tendsto 0
    exact h1.eventually_lt h2 hpr
  have key : ∀ z ∈ X, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (z ≠ x → A z + ε * Bc z < 1 + ε * (z 0 ^ 2 + z 1 ^ 2)) ∧
      (z ≠ y → -1 + ε * (-(z 0 ^ 2 + z 1 ^ 2)) < A z + ε * Bc z) := by
    intro z hz
    refine Filter.Eventually.and ?_ ?_
    · by_cases hzx : z = x
      · exact Filter.Eventually.of_forall fun _ h => absurd hzx h
      · obtain ⟨hle, heq⟩ := diam_pair_inner_le hy hz hxy
        have hlt : (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) < D ^ 2 :=
          lt_of_le_of_ne hle fun h => hzx (heq h)
        have : A z < 1 := by
          simp only [A, q]
          rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
          nlinarith
        filter_upwards [hlim (s := Bc z) (w := z 0 ^ 2 + z 1 ^ 2) this] with ε hε _
        exact hε
    · by_cases hzy : z = y
      · exact Filter.Eventually.of_forall fun _ h => absurd hzy h
      · obtain ⟨hle, heq⟩ := diam_pair_inner_le hx hz (by rw [dist_comm]; exact hxy)
        have hlt : (y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1) < D ^ 2 :=
          lt_of_le_of_ne hle fun h => hzy (heq h)
        have : -1 < A z := by
          simp only [A, q]
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
          nlinarith
        filter_upwards [hlim (s := -(z 0 ^ 2 + z 1 ^ 2)) (w := Bc z) this] with ε hε _
        exact hε
  rw [← Filter.eventually_all_finset] at key
  filter_upwards [key] with ε hε
  refine ⟨a ε, ?_⟩
  rintro (z | z) hz
  · have hz' : z ∈ X := by simpa using hz
    rw [inner_liftVec_inl, ← inner_liftPt, hval]
    simp only [liftHt, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false]
    refine ⟨fun h => ?_, fun h => (hε z hz').1 h⟩
    subst h
    simp only [A, Bc, hqx]
    field_simp
    ring
  · have hz' : z ∈ X := by simpa using hz
    rw [inner_liftVec_inr, ← inner_liftPt, hval]
    simp only [liftHt, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
      reduceCtorEq, false_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      simp only [A, Bc, hqy]
      field_simp
      ring
    · have := (hε z hz').2 h
      linarith

lemma diam_pos_of_not_collinear {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) : 0 < diam X := by
  obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ X, ∃ q ∈ X, p ≠ q := by
    by_contra h
    push_neg at h
    apply hcol
    rcases X.eq_empty_or_nonempty with hX | ⟨p, hp⟩
    · rw [hX, Finset.coe_empty]; exact collinear_empty ℝ _
    · refine (collinear_singleton (k := ℝ) p).subset fun q hq => ?_
      exact (h q hq p hp).symm ▸ rfl
  have h1 := hsep p hp q hq hpq
  have h2 := dist_le_diam hp hq
  linarith

lemma lifted_base_witnesses {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    ∃ ε > 0,
      (∀ x ∈ X, ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x} a) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
        ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x, Sum.inl y} a) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
        ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x, Sum.inr y} a) := by
  set Mx := ∑ x ∈ X, (x 0 ^ 2 + x 1 ^ 2)
  have hMx : ∀ x ∈ X, x 0 ^ 2 + x 1 ^ 2 ≤ Mx := fun x hx =>
    Finset.single_le_sum (f := fun x : Plane => x 0 ^ 2 + x 1 ^ 2)
      (fun _ _ => by positivity) hx
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε * (1 + Mx) < 1 := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    have h : Tendsto (fun ε : ℝ => ε * (1 + Mx)) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun ε : ℝ => ε * (1 + Mx)) := by fun_prop
      simpa using this.tendsto 0
    exact h.eventually_lt_const one_pos
  have hD := diam_pos_of_not_collinear hsep hcol
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
      ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x, Sum.inr y} a := by
    rw [Filter.eventually_all_finset]
    intro x hx
    rw [Filter.eventually_all_finset]
    intro y hy
    by_cases h : dist x y = diam X
    · filter_upwards [diam_wit_eventually hx hy h hD] with ε hε _
      exact hε
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨ε, ⟨hε, hεM⟩, hdiam⟩ := (hev1.and hev2).exists
  have hMx0 : 0 ≤ Mx := Finset.sum_nonneg fun _ _ => by positivity
  have hsmall : ∀ c : Plane, c 0 ^ 2 + c 1 ^ 2 ≤ Mx → ε * (c 0 ^ 2 + c 1 ^ 2) < 1 := by
    intro c hc
    nlinarith
  refine ⟨ε, hε, fun x hx => ?_, fun x hx y hy hxy => ?_, hdiam⟩
  · refine ⟨_, circle_wit hε x 0 le_rfl (hsmall x (hMx x hx)) {Sum.inl x} (fun z hz => ?_)
      (by simp)⟩
    simp only [Finset.mem_singleton, Sum.inl.injEq]
    refine ⟨fun h => by subst h; ring, fun h => ?_⟩
    by_contra hle
    push_neg at hle
    exact h (coords_eq_of_sq_eq_zero (le_antisymm hle (by positivity)))
  · have hxy' : x ≠ y := by
      intro h; rw [h, dist_self] at hxy; exact zero_ne_one hxy
    have hd2 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by rw [← dist_sq_coords, hxy]; norm_num
    set c : Plane := !₂[(x 0 + y 0) / 2, (x 1 + y 1) / 2]
    have hc0 : c 0 = (x 0 + y 0) / 2 := by simp [c]
    have hc1 : c 1 = (x 1 + y 1) / 2 := by simp [c]
    have hcM : c 0 ^ 2 + c 1 ^ 2 ≤ Mx := by
      rw [hc0, hc1]
      nlinarith [hMx x hx, hMx y hy, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    refine ⟨_, circle_wit hε c (1 / 4) (by norm_num) (hsmall c hcM) {Sum.inl x, Sum.inl y}
      (fun z hz => ?_) (by simp)⟩
    rw [hc0, hc1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with rfl | rfl
      · linear_combination hd2 / 4
      · linear_combination hd2 / 4
    · push_neg at h
      have h1 := hsep z hz x hx h.1
      have h2 := hsep z hz y hy h.2
      have e1 := dist_sq_coords z x
      have e2 := dist_sq_coords z y
      have : 1 ≤ dist z x ^ 2 := by nlinarith
      have : 1 ≤ dist z y ^ 2 := by nlinarith
      nlinarith

theorem lifted_fan_exists {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    ∃ T : Finset (Finset (Plane ⊕ Plane)), IsSimplicialFan (X.disjSum X) liftVec T ∧
      (∀ i ∈ X.disjSum X, ∃ τ ∈ T, i ∈ τ) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
        FanEdge T (Sum.inl x) (Sum.inl y) ∧ FanEdge T (Sum.inr x) (Sum.inr y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
        FanEdge T (Sum.inl x) (Sum.inr y) ∧ FanEdge T (Sum.inr x) (Sum.inl y)) := by
  set S := X.disjSum X with hS
  obtain ⟨ε, hε, hray, hunit, hdiam⟩ := lifted_base_witnesses hsep hcol

  obtain ⟨k, hk, hkinj⟩ : ∃ k : Plane ⊕ Plane → ℕ, (∀ m, 1 ≤ k m) ∧ Set.InjOn k (S : Set _) := by
    refine ⟨fun m => if h : m ∈ S then (S.equivFin ⟨m, h⟩ : ℕ) + 1 else 1,
      fun m => by dsimp only; split_ifs <;> omega, ?_⟩
    intro m hm m' hm' h
    simp only [Finset.mem_coe] at hm hm'
    simp only [hm, hm', dif_pos, add_left_inj] at h
    have := S.equivFin.injective (Fin.ext h)
    simpa using this

  set Good : ℝ → Finset (Plane ⊕ Plane) → Prop := fun t B =>
    ∃ a, RegularFan.Feas S liftVec (fun m => liftHt ε m + t ^ k m) a ∧
      ∀ m ∈ B, m ∈ S → inner ℝ a (liftVec m) = liftHt ε m + t ^ k m with hGood
  have hperturb : ∀ {B : Finset (Plane ⊕ Plane)} {a0 : Space3},
      RegularFan.StrictWit S liftVec (liftHt ε) B a0 → RegularFan.HasDual liftVec B →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Good t B := fun hw hd => RegularFan.eventually_wit_perturb hk hw hd
  have hne : ∀ {x y : Plane}, x ≠ y → ∀ (i j : Plane ⊕ Plane),
      (i = Sum.inl x ∨ i = Sum.inr x) → (j = Sum.inl y ∨ j = Sum.inr y) →
      Sum.elim id id i ≠ Sum.elim id id j := by
    intro x y hxy i j hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simpa using hxy
  have hev_ray : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, Good t {Sum.inl x} ∧ Good t {Sum.inr x} := by
    rw [Filter.eventually_all_finset]
    intro x hx
    obtain ⟨a, ha⟩ := hray x hx
    refine (hperturb ha (RegularFan.hasDual_single (liftVec_dual_single _))).and ?_
    have hsw := strictWit_swap ha
    simp only [Finset.image_singleton, Sum.swap_inl] at hsw
    exact hperturb hsw (RegularFan.hasDual_single (liftVec_dual_single _))
  have hev_unit : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
      Good t {Sum.inl x, Sum.inl y} ∧ Good t {Sum.inr x, Sum.inr y} := by
    rw [Filter.eventually_all_finset]; intro x hx
    rw [Filter.eventually_all_finset]; intro y hy
    by_cases hxy : dist x y = 1
    · have hxy' : x ≠ y := by intro h; rw [h, dist_self] at hxy; exact zero_ne_one hxy
      obtain ⟨a, ha⟩ := hunit x hx y hy hxy
      have h1 := hperturb ha (lifted_hasDual_pair (hne hxy' _ _ (Or.inl rfl) (Or.inl rfl)))
      have hsw := strictWit_swap ha
      simp only [Finset.image_insert, Finset.image_singleton, Sum.swap_inl] at hsw
      have h2 := hperturb hsw (lifted_hasDual_pair (hne hxy' _ _ (Or.inr rfl) (Or.inr rfl)))
      filter_upwards [h1, h2] with t ht1 ht2 _
      exact ⟨ht1, ht2⟩
    · exact Filter.Eventually.of_forall fun _ h => absurd h hxy
  have hD := diam_pos_of_not_collinear hsep hcol
  have hev_diam : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
      Good t {Sum.inl x, Sum.inr y} := by
    rw [Filter.eventually_all_finset]; intro x hx
    rw [Filter.eventually_all_finset]; intro y hy
    by_cases hxy : dist x y = diam X
    · have hxy' : x ≠ y := by intro h; rw [h, dist_self] at hxy; linarith
      obtain ⟨a, ha⟩ := hdiam x hx y hy hxy
      filter_upwards [hperturb ha (lifted_hasDual_pair (hne hxy' _ _ (Or.inl rfl) (Or.inr rfl)))]
        with t ht _
      exact ht
    · exact Filter.Eventually.of_forall fun _ h => absurd h hxy
  obtain ⟨t, ht, hgen, hr, hu, hd⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and ((RegularFan.eventually_generic (S := S) (v := liftVec) (u := liftHt ε)
      hk hkinj).and (hev_ray.and (hev_unit.and hev_diam)))).exists
  have ht0 : (0 : ℝ) < t := ht
  set u : Plane ⊕ Plane → ℝ := fun m => liftHt ε m + t ^ k m
  have hspan := liftVec_posSpan hcol
  have hu0 : ∀ m ∈ S, 0 ≤ u m := by
    intro m _
    have : 0 ≤ liftHt ε m := by
      rcases m with z | z <;> simp only [liftHt, Sum.elim_inl, Sum.elim_inr] <;> positivity
    have : 0 ≤ t ^ k m := by positivity
    simp only [u]; linarith
  have hcone : ∀ {B : Finset (Plane ⊕ Plane)}, B ⊆ S → Good t B →
      ∃ τ ∈ RegularFan.cones S liftVec u, B ⊆ τ :=
    fun hBS hB => RegularFan.exists_cone_of_active hgen hspan hBS hB
  have hedge : ∀ {i j : Plane ⊕ Plane}, i ∈ S → j ∈ S → i ≠ j → Good t {i, j} →
      FanEdge (RegularFan.cones S liftVec u) i j := by
    intro i j hi hj hij hB
    obtain ⟨τ, hτ, hBτ⟩ := hcone (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)) hB
    exact ⟨hij, τ, hτ, hBτ (by simp), hBτ (by simp)⟩
  refine ⟨RegularFan.cones S liftVec u, RegularFan.isSimplicialFan hgen hspan hu0, ?_, ?_, ?_⟩
  · intro i hi
    have hB : Good t {i} := by
      rcases i with x | x
      · exact (hr x (by simpa [hS] using hi)).1
      · exact (hr x (by simpa [hS] using hi)).2
    obtain ⟨τ, hτ, hiτ⟩ := hcone (Finset.singleton_subset_iff.2 hi) hB
    exact ⟨τ, hτ, hiτ (Finset.mem_singleton_self i)⟩
  · intro x hx y hy hxy
    have hxy' : x ≠ y := by intro h; rw [h, dist_self] at hxy; exact zero_ne_one hxy
    obtain ⟨h1, h2⟩ := hu x hx y hy hxy
    exact ⟨hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h1,
      hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h2⟩
  · intro x hx y hy hxy
    refine ⟨hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (hd x hx y hy hxy),
      ?_⟩
    have h2 := hd y hy x hx (by rw [dist_comm]; exact hxy)
    have : ({Sum.inr x, Sum.inl y} : Finset (Plane ⊕ Plane)) = {Sum.inl y, Sum.inr x} :=
      Finset.pair_comm _ _
    exact hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (this ▸ h2)

theorem lifted_form_no_negative_plane_of_fan {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane))
    (lam mu : Plane → Plane → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (s₁ t₁ s₂ t₂ : Plane → ℝ) :
    ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      liftedForm X lam mu (fun x => a * s₁ x + b * s₂ x) (fun x => a * t₁ x + b * t₂ x) < 0 := by
  obtain ⟨T, hfan, hused, hunit, hdiam⟩ := lifted_fan_exists hsep hcol
  have hnp : NoNegativePlane (X.disjSum X) (liftedMatrix X lam mu) := by
    refine fan_theorem hfan hused (fun i _ => liftVec_ne_zero i)
      (fun i _ j _ c hc h => liftVec_ray i j c hc h) (liftedMatrix_symm X lam mu hlams hmus)
      (fun i _ j _ hij => liftedMatrix_offdiag_nonpos X lam mu hlam0 hmu0 i j hij) ?_
      (fun i hi => liftedMatrix_ker X lam mu heq i hi)
    intro i hi j hj hij hW
    rcases liftedMatrix_support X lam mu hlam1 hmuD i j hij hW with
      ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hunit x (by simpa using hi) y (by simpa using hj) hxy).1
    · exact (hunit x (by simpa using hi) y (by simpa using hj) hxy).2
    · exact (hdiam x (by simpa using hi) y (by simpa using hj) hxy).1
    · exact (hdiam x (by simpa using hi) y (by simpa using hj) hxy).2
  intro hneg
  apply hnp (Sum.elim s₁ t₁) (Sum.elim s₂ t₂)
  intro a b hab
  have := hneg a b hab
  rw [liftedForm_eq_quadForm X lam mu hlams hmus] at this
  convert this using 2
  ext i
  cases i <;> rfl

end

end LiftedFan
section StressSign

open scoped BigOperators Real

noncomputable section

open Classical

theorem lifted_form_no_negative_plane {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane))
    (lam mu : Plane → Plane → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (s₁ t₁ s₂ t₂ : Plane → ℝ) :
    ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      liftedForm X lam mu (fun x => a * s₁ x + b * s₂ x) (fun x => a * t₁ x + b * t₂ x) < 0 :=
  lifted_form_no_negative_plane_of_fan hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq
    s₁ t₁ s₂ t₂

lemma liftedForm_one_anti (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hmus : ∀ x y, mu x y = mu y x) (s : Plane → ℝ) (a b : ℝ) :
    liftedForm X lam mu (fun x => a * 1 + b * s x) (fun x => a * 1 + b * (-s x)) =
      b ^ 2 * (∑ x ∈ X, ∑ y ∈ X, lam x y * (s x - s y) ^ 2 -
        ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) ^ 2) -
      4 * a ^ 2 * ∑ x ∈ X, ∑ y ∈ X, mu x y := by
  have hanti : ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) = 0 := by
    have h : ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) =
        -∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) := by
      conv_rhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hmus]; ring
    linarith
  have e1 : ∀ x y, (a * 1 + b * s x - (a * 1 + b * s y)) ^ 2 +
      (a * 1 + b * -s x - (a * 1 + b * -s y)) ^ 2 = 2 * (b ^ 2 * (s x - s y) ^ 2) := by
    intro x y; ring
  have e2 : ∀ x y, (a * 1 + b * s x + (a * 1 + b * -s y)) ^ 2 =
      4 * a ^ 2 + 4 * a * b * (s x - s y) + b ^ 2 * (s x - s y) ^ 2 := by
    intro x y; ring
  have key : liftedForm X lam mu (fun x => a * 1 + b * s x) (fun x => a * 1 + b * (-s x)) =
      ∑ x ∈ X, ∑ y ∈ X, (b ^ 2 * (lam x y * (s x - s y) ^ 2 - mu x y * (s x - s y) ^ 2) -
        4 * a ^ 2 * mu x y - 4 * a * b * (mu x y * (s x - s y))) := by
    unfold liftedForm
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [e1, e2]; ring
  rw [key]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hanti, mul_zero, sub_zero]

theorem stress_sign {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane))
    (lam mu : Plane → Plane → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (z : Plane → Plane) :
    ∑ x ∈ X, ∑ y ∈ X, mu x y * ‖z x - z y‖ ^ 2 ≤ ∑ x ∈ X, ∑ y ∈ X, lam x y * ‖z x - z y‖ ^ 2 := by

  have hnorm : ∀ x y : Plane, ‖z x - z y‖ ^ 2 = (z x 0 - z y 0) ^ 2 + (z x 1 - z y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp [sq_abs]
  have hcoord : ∀ k : Fin 2,
      ∑ x ∈ X, ∑ y ∈ X, mu x y * (z x k - z y k) ^ 2 ≤
        ∑ x ∈ X, ∑ y ∈ X, lam x y * (z x k - z y k) ^ 2 := by
    intro k
    set s : Plane → ℝ := fun x => z x k
    by_contra hlt
    push_neg at hlt
    set M := ∑ x ∈ X, ∑ y ∈ X, mu x y
    have hM : 0 < M := by
      rcases (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hmu0 x y :
          0 ≤ M).eq_or_lt with h0 | h0
      · exfalso
        have hz : ∀ x ∈ X, ∀ y ∈ X, mu x y = 0 := by
          intro x hx y hy
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
            Finset.sum_nonneg fun y _ => hmu0 x y).1 h0.symm x hx
          exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hmu0 x y).1 h1 y hy
        have : ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) ^ 2 = 0 :=
          Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by rw [hz x hx y hy]; ring
        have hl : 0 ≤ ∑ x ∈ X, ∑ y ∈ X, lam x y * (s x - s y) ^ 2 :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
            mul_nonneg (hlam0 x y) (sq_nonneg _)
        simp only [s] at this hl
        linarith
      · exact h0
    apply lifted_form_no_negative_plane hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq
      (fun _ => 1) (fun _ => 1) s (fun x => -s x)
    intro a b hab
    rw [liftedForm_one_anti X lam mu hmus s a b]
    rcases hab with ha | hb
    · by_cases hb : b = 0
      · subst hb
        have : 0 < a ^ 2 := by positivity
        nlinarith
      · have : 0 < b ^ 2 := by positivity
        have : 0 ≤ a ^ 2 := sq_nonneg a
        nlinarith
    · have : 0 < b ^ 2 := by positivity
      have : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
  have h0 := hcoord 0
  have h1 := hcoord 1
  simp only [hnorm, mul_add, Finset.sum_add_distrib]
  linarith

end

end StressSign
section FirstOrderLocking

open scoped BigOperators Real

noncomputable section

open Classical

open Locking

def HasSecondOrderExtension (X : Finset Plane) (v : Plane → Plane) : Prop :=
  ∃ M δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ∃ z : Plane → Plane,
    (∀ x ∈ X, ‖z x - t • v x‖ ≤ M * t ^ 2) ∧
    (∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → 1 ≤ dist (x + z x) (y + z y)) ∧
    (∀ x ∈ X, ∀ y ∈ X, dist x y = diam X → dist (x + z x) (y + z y) ≤ diam X)

namespace Locking

section ActiveRows

variable {X : Finset Plane}

def rowLin (c : ℝ) (x y : X) : (X → Plane) →ₗ[ℝ] ℝ where
  toFun u := c * inner ℝ ((x : Plane) - y) (u x - u y)
  map_add' u u' := by simp only [Pi.add_apply]; rw [add_sub_add_comm, inner_add_right]; ring
  map_smul' r u := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← smul_sub, inner_smul_right]; ring

lemma rowLin_apply (c : ℝ) (x y : X) (u : X → Plane) :
    rowLin c x y u = c * inner ℝ ((x : Plane) - y) (u x - u y) := rfl

def rowBil (c : ℝ) (x y : X) : (X → Plane) →L[ℝ] (X → Plane) →L[ℝ] ℝ :=
  c • (innerSL ℝ (E := Plane)).bilinearComp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Plane) x -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Plane) y)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Plane) x -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Plane) y)

lemma rowBil_apply (c : ℝ) (x y : X) (u u' : X → Plane) :
    rowBil c x y u u' = c * inner ℝ (u x - u y) (u' x - u' y) := by
  simp [rowBil, inner_sub_left]

def actA (X : Finset Plane) : (X × X) ⊕ (X × X) → (X → Plane) →ₗ[ℝ] ℝ
  | Sum.inl p => rowLin (if dist (p.1 : Plane) p.2 = 1 then 2 else 0) p.1 p.2
  | Sum.inr p => rowLin (if dist (p.1 : Plane) p.2 = diam X then -2 else 0) p.1 p.2

def actB (X : Finset Plane) : (X × X) ⊕ (X × X) → (X → Plane) →L[ℝ] (X → Plane) →L[ℝ] ℝ
  | Sum.inl p => rowBil (if dist (p.1 : Plane) p.2 = 1 then 1 else 0) p.1 p.2
  | Sum.inr p => rowBil (if dist (p.1 : Plane) p.2 = diam X then -1 else 0) p.1 p.2

lemma dist_sq_expand (x y a b : Plane) :
    dist (x + a) (y + b) ^ 2 = dist x y ^ 2 + 2 * inner ℝ (x - y) (a - b) + ‖a - b‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, show x + a - (y + b) = (x - y) + (a - b) by abel,
    norm_add_sq_real]

lemma actA_add_actB_inl (p : X × X) (u : X → Plane) :
    actA X (Sum.inl p) u + actB X (Sum.inl p) u u =
      (if dist (p.1 : Plane) p.2 = 1 then 1 else 0) *
        (dist ((p.1 : Plane) + u p.1) (p.2 + u p.2) ^ 2 - dist (p.1 : Plane) p.2 ^ 2) := by
  simp only [actA, actB, rowLin_apply, rowBil_apply, dist_sq_expand, real_inner_self_eq_norm_sq]
  split_ifs <;> ring

lemma actA_add_actB_inr (p : X × X) (u : X → Plane) :
    actA X (Sum.inr p) u + actB X (Sum.inr p) u u =
      (if dist (p.1 : Plane) p.2 = diam X then 1 else 0) *
        (dist (p.1 : Plane) p.2 ^ 2 - dist ((p.1 : Plane) + u p.1) (p.2 + u p.2) ^ 2) := by
  simp only [actA, actB, rowLin_apply, rowBil_apply, dist_sq_expand, real_inner_self_eq_norm_sq]
  split_ifs <;> ring

def ext2 (f : X × X → ℝ) : Plane → Plane → ℝ :=
  fun p q => if h : p ∈ X ∧ q ∈ X then f (⟨p, h.1⟩, ⟨q, h.2⟩) else 0

lemma ext2_coe (f : X × X → ℝ) (i : X × X) : ext2 f i.1 i.2 = f i := by
  simp [ext2]

lemma sum_pairs {M : Type*} [AddCommMonoid M] (H : Plane → Plane → M) :
    ∑ i : X × X, H i.1 i.2 = ∑ p ∈ X, ∑ q ∈ X, H p q := by
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort X]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_coe_sort X (H p)

lemma sum_pairs_inner (c : Plane → Plane → ℝ) {x0 : Plane} (hx0 : x0 ∈ X) (w : Plane) :
    ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (p - q) ((if p = x0 then w else 0) - if q = x0 then w else 0)
      = inner ℝ (∑ q ∈ X, (c x0 q + c q x0) • (x0 - q)) w := by
  simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (p - q) (if p = x0 then w else 0) =
      ∑ q ∈ X, c x0 q * inner ℝ (x0 - q) w := by
    rw [Finset.sum_eq_single x0 (fun p _ hp => by simp [hp]) (fun h => absurd hx0 h)]
    simp
  have h2 : ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (p - q) (if q = x0 then w else 0) =
      ∑ q ∈ X, c q x0 * inner ℝ (q - x0) w := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single x0 (fun q _ hq => by simp [hq]) (fun h => absurd hx0 h)]
    simp
  rw [h1, h2, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_left, show q - x0 = -(x0 - q) by abel, inner_neg_left]
  simp; ring

end ActiveRows

lemma act_stress {X : Finset Plane} (hsep : IsSeparated X) (hcol : ¬ Collinear ℝ (X : Set Plane))
    (η : (X × X) ⊕ (X × X) → ℝ) (hη : ∀ i, 0 ≤ η i) (h0 : ∑ i, η i • actA X i = 0)
    (z : X → Plane) : 0 ≤ ∑ i, η i * actB X i z z := by
  set c1 : Plane → Plane → ℝ := fun p q =>
    if dist p q = 1 then ext2 (fun i : X × X => η (Sum.inl i)) p q else 0
  set c2 : Plane → Plane → ℝ := fun p q =>
    if dist p q = diam X then ext2 (fun i : X × X => η (Sum.inr i)) p q else 0
  have hc1 : ∀ i : X × X, c1 i.1 i.2 =
      if dist (i.1 : Plane) i.2 = 1 then η (Sum.inl i) else 0 := fun i => by
    simp only [c1, ext2_coe]
  have hc2 : ∀ i : X × X, c2 i.1 i.2 =
      if dist (i.1 : Plane) i.2 = diam X then η (Sum.inr i) else 0 := fun i => by
    simp only [c2, ext2_coe]
  have hc1n : ∀ p q, 0 ≤ c1 p q := fun p q => by
    simp only [c1, ext2]; split_ifs <;> simp [hη]
  have hc2n : ∀ p q, 0 ≤ c2 p q := fun p q => by
    simp only [c2, ext2]; split_ifs <;> simp [hη]
  set lam : Plane → Plane → ℝ := fun p q => c1 p q + c1 q p
  set mu : Plane → Plane → ℝ := fun p q => c2 p q + c2 q p

  have heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y) := by
    intro x0 hx0
    refine ext_inner_right ℝ fun w => ?_
    set u : X → Plane := fun x => if (x : Plane) = x0 then w else 0
    have hu : ∑ i, η i * actA X i u = 0 := by
      have := congrArg (fun f : (X → Plane) →ₗ[ℝ] ℝ => f u) h0
      simpa [LinearMap.sum_apply] using this
    rw [Fintype.sum_sum_type] at hu
    simp only [actA, rowLin_apply] at hu
    have k1 : ∑ i : X × X, η (Sum.inl i) * ((if dist (i.1 : Plane) i.2 = 1 then 2 else 0) *
        inner ℝ ((i.1 : Plane) - i.2) (u i.1 - u i.2)) =
        2 * inner ℝ (∑ y ∈ X, lam x0 y • (x0 - y)) w := by
      have hp := sum_pairs (X := X) (fun p q => (2 * c1 p q) *
            inner ℝ (p - q) ((if p = x0 then w else 0) - if q = x0 then w else 0))
      beta_reduce at hp
      calc _ = ∑ i : X × X, (2 * c1 i.1 i.2) *
            inner ℝ ((i.1 : Plane) - i.2)
              ((if (i.1 : Plane) = x0 then w else 0) - if (i.2 : Plane) = x0 then w else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hc1, u]; split_ifs <;> ring
        _ = _ := by
            rw [hp, sum_pairs_inner _ hx0, ← real_inner_smul_left, Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [smul_smul]; congr 1; simp only [lam]; ring
    have k2 : ∑ i : X × X, η (Sum.inr i) *
        ((if dist (i.1 : Plane) i.2 = diam X then -2 else 0) *
        inner ℝ ((i.1 : Plane) - i.2) (u i.1 - u i.2)) =
        -2 * inner ℝ (∑ y ∈ X, mu x0 y • (x0 - y)) w := by
      have hp := sum_pairs (X := X) (fun p q => (-2 * c2 p q) *
            inner ℝ (p - q) ((if p = x0 then w else 0) - if q = x0 then w else 0))
      beta_reduce at hp
      calc _ = ∑ i : X × X, (-2 * c2 i.1 i.2) *
            inner ℝ ((i.1 : Plane) - i.2)
              ((if (i.1 : Plane) = x0 then w else 0) - if (i.2 : Plane) = x0 then w else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hc2, u]; split_ifs <;> ring
        _ = _ := by
            rw [hp, sum_pairs_inner _ hx0, ← real_inner_smul_left, Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [smul_smul]; congr 1; simp only [mu]; ring
    rw [k1, k2] at hu
    linarith
  set z' := extV X z
  have hz' : ∀ i : X, z' i = z i := fun i => extV_mem X z i.2
  have hS := stress_sign hsep hcol lam mu (fun p q => add_nonneg (hc1n p q) (hc1n q p))
    (fun p q => add_nonneg (hc2n p q) (hc2n q p)) (fun p q => add_comm _ _)
    (fun p q => add_comm _ _)
    (fun p q h => by simp only [lam, c1, dist_comm q p, if_neg h, add_zero])
    (fun p q h => by simp only [mu, c2, dist_comm q p, if_neg h, add_zero]) heq z'
  set N : Plane → Plane → ℝ := fun p q => ‖z' p - z' q‖ ^ 2
  have hNs : ∀ p q, N p q = N q p := fun p q => by simp only [N]; rw [norm_sub_rev]
  have hsym : ∀ c : Plane → Plane → ℝ, ∑ p ∈ X, ∑ q ∈ X, (c p q + c q p) * N p q =
      2 * ∑ p ∈ X, ∑ q ∈ X, c p q * N p q := by
    intro c
    simp only [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun p q => c q p * N p q)]
    simp only [hNs]; ring
  have hB : ∑ i, η i * actB X i z z =
      ∑ p ∈ X, ∑ q ∈ X, c1 p q * N p q - ∑ p ∈ X, ∑ q ∈ X, c2 p q * N p q := by
    simp only [Fintype.sum_sum_type, actB, rowBil_apply, real_inner_self_eq_norm_sq]
    rw [sub_eq_add_neg, ← sum_pairs (fun p q => c1 p q * N p q),
      ← sum_pairs (fun p q => c2 p q * N p q), ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc1, N, hz']; split_ifs <;> ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc2, N, hz']; split_ifs <;> ring
  have h1 := hsym c1
  have h2 := hsym c2
  simp only [lam, mu] at hS
  rw [hB]
  change ∑ p ∈ X, ∑ q ∈ X, (c2 p q + c2 q p) * N p q ≤
    ∑ p ∈ X, ∑ q ∈ X, (c1 p q + c1 q p) * N p q at hS
  linarith

end Locking

theorem secondOrder_extension {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) (v : Plane → Plane)
    (hU : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → 0 ≤ inner ℝ (x - y) (v x - v y))
    (hT : ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X → inner ℝ (x - y) (v x - v y) ≤ 0) :
    HasSecondOrderExtension X v := by
  set v' : X → Plane := fun x => v x
  have hv : ∀ i, 0 ≤ actA X i v' := by
    rintro (⟨x, y⟩ | ⟨x, y⟩)
    · simp only [actA, rowLin_apply, v']
      split_ifs with h
      · have := hU x x.2 y y.2 h; linarith
      · simp
    · simp only [actA, rowLin_apply, v']
      split_ifs with h
      · have := hT x x.2 y y.2 h; linarith
      · simp
  obtain ⟨M, δ, hδ, hsol⟩ := exists_secondOrder_solution (actA X) (actB X)
    (fun η hη h0 z => act_stress hsep hcol η hη h0 z) v' hv
  refine ⟨M, δ, hδ, fun t ht => ?_⟩
  obtain ⟨z, hz, hfeas⟩ := hsol t ht
  refine ⟨extV X z, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · rw [extV_mem X z hx]
    calc ‖z ⟨x, hx⟩ - t • v x‖ = ‖(z - t • v') ⟨x, hx⟩‖ := rfl
      _ ≤ ‖z - t • v'‖ := norm_le_pi_norm _ _
      _ ≤ M * t ^ 2 := hz
  · have h := hfeas (Sum.inl (⟨x, hx⟩, ⟨y, hy⟩))
    rw [actA_add_actB_inl] at h
    simp only [hxy, if_true, one_mul, one_pow] at h
    rw [extV_mem X z hx, extV_mem X z hy]
    nlinarith [dist_nonneg (x := x + z ⟨x, hx⟩) (y := y + z ⟨y, hy⟩)]
  · have h := hfeas (Sum.inr (⟨x, hx⟩, ⟨y, hy⟩))
    rw [actA_add_actB_inr] at h
    simp only [hxy, if_true, one_mul] at h
    rw [extV_mem X z hx, extV_mem X z hy]
    have hD : 0 ≤ diam X := by rw [← hxy]; exact dist_nonneg
    nlinarith [dist_nonneg (x := x + z ⟨x, hx⟩) (y := y + z ⟨y, hy⟩)]

end

end FirstOrderLocking

end E99.SecondOrder
