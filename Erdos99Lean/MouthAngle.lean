module

public import Erdos99Lean.Bridge

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3, push 9: `BAYS:B2`, the single-point L5 move (the mouth-angle lemma)

Workspace file `data/erdos-99/lean/Erdos99Lean/MouthAngle.lean` (stage 3, ninth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses, and does not re-prove, one theorem of the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0; their `NOTICE` credits N. Stewart's
Erdos-99-Partial, Apache-2.0), vendored unchanged in `data/erdos-99/lean/vendor/factory/`:
`E99.ContactMinimal.perturbation_of_unit_min` (`SkeletonChain/ContactMinimal.lean`; a first-order motion of a
triangle-free minimizer with the fewest unit pairs that stretches no unit pair and moves every diametral pair rigidly or
strictly closer keeps every unit pair rigid), through push 1's bridge `isMinimalOptimum_iff_factory` (`Bridge.lean`). It is
already on `audit.py`'s VENDOR_AXIOMS list (push 1's `IsMinimalOptimum.isNormalForm` uses it) and is not one of the 52
traps (T53). What is ours: the motion that moves the one point `t` and the statements below.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `BAYS:B2` (Lemma B2): in a minimal optimum, at a diametral `t` with a unit neighbour, no `v` has `⟨w − t, v⟩ > 0` for
  every partner `w` of `t` and `⟨u − t, v⟩ < 0` for every unit neighbour `u` of `t`: `IsMinimalOptimum.b2`,
  `IsLexMinimalOptimum.b2`. The Lean statement holds for every point `t` of the set with a unit neighbour (diametral or
  not; for a non-diametral `t` the partner clause is empty).

## Words

* A **partner** of `t ∈ A` is a `w ∈ A` with `dist t w = diam A`; a **unit neighbour** is a `u ∈ A` with `dist t u = 1`.
  `inner ℝ x y` is the dot product of the plane.

## Theorems, in plain words

* `IsMinimalOptimum.b2_any`: **in a minimal optimum, for every point `t` with a unit neighbour, there is no direction `v`
  in which every partner of `t` lies strictly ahead and every unit neighbour of `t` strictly behind.** (Move `t` alone by
  `v`: no unit pair is stretched to first order the wrong way, every diametral pair at `t` gets strictly shorter, every
  other pair is still; the Factory's theorem then keeps the unit pair at `t` rigid, so `v = 0`, which contradicts the strict
  inequality at a unit neighbour.)
* `IsMinimalOptimum.b2`, `IsLexMinimalOptimum.b2`: the row's statement, for a diametral `t` with a unit neighbour.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- **`BAYS:B2` for any point with a unit neighbour.** In a minimal optimum, if `t ∈ A` has a unit
neighbour, no `v` has every partner of `t` strictly ahead (`⟨w − t, v⟩ > 0`) and every unit
neighbour of `t` strictly behind (`⟨u − t, v⟩ < 0`). -/
theorem IsMinimalOptimum.b2_any {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) {t : ℝ²}
    (htA : t ∈ A) (hu₀ : ∃ u ∈ A, dist t u = 1) (v : ℝ²) :
    ¬ ((∀ w ∈ A, dist t w = Metric.diam (A : Set ℝ²) → 0 < inner ℝ (w - t) v) ∧
       (∀ u ∈ A, dist t u = 1 → inner ℝ (u - t) v < 0)) := by
  rintro ⟨hw, hu⟩
  obtain ⟨u₀, hu₀A, htu₀⟩ := hu₀
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 h
  obtain ⟨f, hft, hfo⟩ : ∃ f : ℝ² → ℝ², f t = v ∧ ∀ p, p ≠ t → f p = 0 :=
    ⟨fun p => if p = t then v else 0, if_pos rfl, fun p hp => if_neg hp⟩
  have hflip : ∀ a b : ℝ², inner ℝ (a - b) v = -inner ℝ (b - a) v := by
    intro a b
    rw [← neg_sub b a, inner_neg_left]
  have hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (f p - f q) := by
    intro p hp q hq hpq
    by_cases hpt : p = t
    · have hqt : q ≠ t := by
        intro hqt
        rw [hpt, hqt, dist_self] at hpq
        norm_num at hpq
      rw [hpt] at hpq ⊢
      rw [hft, hfo q hqt, sub_zero, hflip]
      have := hu q hq hpq
      linarith
    · by_cases hqt : q = t
      · rw [hqt] at hpq ⊢
        rw [hft, hfo p hpt, zero_sub, inner_neg_right]
        have := hu p hp (by rw [dist_comm]; exact hpq)
        linarith
      · rw [hfo p hpt, hfo q hqt, sub_self, inner_zero_right]
  have hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set ℝ²) →
      f p = f q ∨ inner ℝ (p - q) (f p - f q) < 0 := by
    intro p hp q hq hpq
    by_cases hpt : p = t
    · by_cases hqt : q = t
      · left
        rw [hpt, hqt]
      · right
        rw [hpt] at hpq ⊢
        rw [hft, hfo q hqt, sub_zero, hflip]
        have := hw q hq hpq
        linarith
    · by_cases hqt : q = t
      · right
        rw [hqt] at hpq ⊢
        rw [hft, hfo p hpt, zero_sub, inner_neg_right]
        have := hw p hp (by rw [dist_comm]; exact hpq)
        linarith
      · left
        rw [hfo p hpt, hfo q hqt]
  have key := E99.ContactMinimal.perturbation_of_unit_min hT hU f hunit hdiam t htA u₀ hu₀A htu₀
  have hu₀t : u₀ ≠ t := by
    intro e
    rw [e, dist_self] at htu₀
    norm_num at htu₀
  rw [hft, hfo u₀ hu₀t] at key
  have h0 := hu u₀ hu₀A htu₀
  rw [key, inner_zero_right] at h0
  exact lt_irrefl _ h0

/-- **`BAYS:B2` (Lemma B2).** In a minimal optimum, at a diametral point `t` with a unit neighbour,
no `v` has `⟨w − t, v⟩ > 0` for every partner `w` of `t` and `⟨u − t, v⟩ < 0` for every unit
neighbour `u` of `t`. -/
theorem IsMinimalOptimum.b2 {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) {t : ℝ²}
    (ht : t ∈ diamPoints A) (hu₀ : ∃ u ∈ A, dist t u = 1) (v : ℝ²) :
    ¬ ((∀ w ∈ A, dist t w = Metric.diam (A : Set ℝ²) → 0 < inner ℝ (w - t) v) ∧
       (∀ u ∈ A, dist t u = 1 → inner ℝ (u - t) v < 0)) :=
  h.b2_any ((mem_diamPoints A t).1 ht).1 hu₀ v

/-- **`BAYS:B2` for every lex-minimal optimum.** -/
theorem IsLexMinimalOptimum.b2 {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {t : ℝ²}
    (ht : t ∈ diamPoints A) (hu₀ : ∃ u ∈ A, dist t u = 1) (v : ℝ²) :
    ¬ ((∀ w ∈ A, dist t w = Metric.diam (A : Set ℝ²) → 0 < inner ℝ (w - t) v) ∧
       (∀ u ∈ A, dist t u = 1 → inner ℝ (u - t) v < 0)) :=
  h.1.b2 ht hu₀ v

end Erdos99Lean
