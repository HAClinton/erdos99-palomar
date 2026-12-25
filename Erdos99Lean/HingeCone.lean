module

public import Erdos99Lean.Hinge

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 12 (optional step 4): the hinge for minimal optima, and its closed-cone form

Workspace file `data/erdos-99/lean/Erdos99Lean/HingeCone.lean` (stage 3, push 12, 2026-12-05).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

From the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0), vendored unchanged: `E99.ContactMinimal.perturbation_of_unit_min`
(`SkeletonChain/ContactMinimal.lean`: on a triangle-free minimizer with the fewest unit pairs, a
velocity that shortens no unit pair to first order and, on every diametral pair, is equal at both
ends or strictly shortening, is equal at the two ends of every unit pair) and
`E99.Skeleton.inner_eq_coord`. Through `Hinge.lean`, their `E99.ContactMinimal.perturbation_strong`.
The minimal-optimum form is referee sk51's remark (one line from `CHORDS:C-H⁺` with the velocity
`∓J u` on `H`); push 1's `isMinimalOptimum_iff_factory` (`Bridge.lean`) turns our minimal optimum
into theirs. What is ours: the rest.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `SCOPE_PC:HRR: sk51's minimal-optimum form`: the hinge in every minimal optimum, one cut:
  `IsMinimalOptimum.hinge`.
* `SCOPE_PC:PCR: referee sk50's hinge remark`: the closed-cone form of its ribbon-free core, for
  one cut (the brief's step 4: the line `ℝ·u` meets the closed cone of the crossing diametral
  vectors outside 0): `IsMinimalOptimum.hinge_cone` and `IsLexMinimalOptimum.hinge_cone`; the
  equivalence of the two forms rests on `eq_of_antipodal_diam` (no crossing diametral vector `x`
  with `-x` also one). The ribbon setting is prose, as in `Hinge.lean`.

## Theorems, in plain words

* `eq_smul_of_inner_rot90_eq_zero`: in the plane, a vector `z` with `⟨z, rot90 u⟩ = 0`, for
  `u ≠ 0`, is a multiple of `u` (it lies on the line `ℝ·u`).
* `eq_of_antipodal_diam`: if `t1 t1'` and `t2 t2'` are diametral pairs of a finite set `A` with
  `t1 - t1' = -(t2 - t2')`, then `t1 = t2'` (the four points have one midpoint, and the
  parallelogram law leaves no room for anything else).
* `cone_of_two_sides`: for any finite set `A` of positive diameter, `H ⊆ A` and `u ≠ 0`: if some
  crossing diametral pair `t ∈ H`, `t' ∉ H` has `⟨t - t', rot90 u⟩ ≥ 0` and some has `≤ 0`, then
  some nonzero vector of the closed cone they span is a multiple of `u` (the closed-cone form).
* `IsMinimalOptimum.hinge_core`, `IsMinimalOptimum.hinge` (**the hinge for minimal optima**): as
  `IsLexMinimalOptimum.hinge_core` and `IsLexMinimalOptimum.hinge` of `Hinge.lean`, with a minimal
  optimum (fewest unit pairs; not necessarily fewest diametral pairs) in place of a lex-minimal one.
* `IsMinimalOptimum.hinge_cone`, `IsLexMinimalOptimum.hinge_cone` (**the closed-cone form**): in a
  minimal (or lex-minimal) optimum, under the cut hypotheses of `Hinge.lean`, there are crossing
  diametral pairs `t1 t1'`, `t2 t2'` (`t1, t2 ∈ H`, `t1', t2' ∉ H`, possibly the same pair) and reals
  `a, b ≥ 0` with `a (t1 - t1') + b (t2 - t2')` nonzero and equal to `c • u` for some real `c`.

## Proofs

The minimal form: the proof of `IsLexMinimalOptimum.hinge_core` with the Factory's
`perturbation_of_unit_min` (which needs only the fewest unit pairs) in place of
`perturbation_strong`. The cone form: `x1 = t1 - t1'` with `⟨x1, Ju⟩ ≥ 0` and `x2 = t2 - t2'` with
`⟨x2, Ju⟩ ≤ 0`; with `a = -⟨x2, Ju⟩` and `b = ⟨x1, Ju⟩` the combination is orthogonal to `Ju`; if
`a = b = 0`, take `x1` itself. It is nonzero: otherwise `a = b > 0` (the two vectors have the same
length `D`) and `x1 = -x2`, which `eq_of_antipodal_diam` turns into `t1 = t2'`, a point both in `H`
and outside it.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. Two facts of plane geometry -/

theorem eq_smul_of_inner_rot90_eq_zero {u z : ℝ²} (hu : u ≠ 0) (h : inner ℝ z (rot90 u) = 0) :
    z = ((z 0 * u 0 + z 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)) • u := by
  have hpos : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    intro h0
    apply hu
    have h0' : u 0 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (u 1)]) (sq_nonneg _)
    have h1' : u 1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (u 0)]) (sq_nonneg _)
    rw [pow_eq_zero_iff two_ne_zero] at h0' h1'
    ext i
    fin_cases i
    · simpa using h0'
    · simpa using h1'
  rw [E99.Skeleton.inner_eq_coord, rot90_apply_zero, rot90_apply_one] at h
  ext i
  fin_cases i
  · show z 0 = ((z 0 * u 0 + z 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)) * u 0
    rw [div_mul_eq_mul_div, eq_div_iff hpos]
    linear_combination (-(u 1)) * h
  · show z 1 = ((z 0 * u 0 + z 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)) * u 1
    rw [div_mul_eq_mul_div, eq_div_iff hpos]
    linear_combination (u 0) * h

theorem eq_of_antipodal_diam {A : Finset ℝ²} {t1 t1' t2 t2' : ℝ²} (h1 : t1 ∈ A) (h1' : t1' ∈ A)
    (h2 : t2 ∈ A) (h2' : t2' ∈ A) (hd1 : dist t1 t1' = Metric.diam (A : Set ℝ²))
    (hx : t1 - t1' = -(t2 - t2')) : t1 = t2' := by
  have ht2 : t2 = t2' - (t1 - t1') := by
    rw [hx]
    abel
  have e1 : t1 - t2 = (t1 - t1') + (t1 - t2') := by
    rw [ht2]
    abel
  have e2 : t1' - t2' = (t1 - t2') - (t1 - t1') := by abel
  have s1 : ‖(t1 - t1') + (t1 - t2')‖ ≤ Metric.diam (A : Set ℝ²) := by
    rw [← e1, ← dist_eq_norm]
    exact dist_le_diam A t1 t2 h1 h2
  have s2 : ‖(t1 - t2') - (t1 - t1')‖ ≤ Metric.diam (A : Set ℝ²) := by
    rw [← e2, ← dist_eq_norm]
    exact dist_le_diam A t1' t2' h1' h2'
  have hp : ‖t1 - t1'‖ = Metric.diam (A : Set ℝ²) := by
    rw [← dist_eq_norm]
    exact hd1
  have hpar : ‖(t1 - t1') + (t1 - t2')‖ ^ 2 + ‖(t1 - t2') - (t1 - t1')‖ ^ 2 =
      2 * ‖t1 - t1'‖ ^ 2 + 2 * ‖t1 - t2'‖ ^ 2 := by
    rw [norm_add_sq_real (t1 - t1') (t1 - t2'), norm_sub_sq_real (t1 - t2') (t1 - t1'),
      real_inner_comm (t1 - t1') (t1 - t2')]
    ring
  have q1 : ‖(t1 - t1') + (t1 - t2')‖ ^ 2 ≤ Metric.diam (A : Set ℝ²) ^ 2 := by
    nlinarith [norm_nonneg ((t1 - t1') + (t1 - t2'))]
  have q2 : ‖(t1 - t2') - (t1 - t1')‖ ^ 2 ≤ Metric.diam (A : Set ℝ²) ^ 2 := by
    nlinarith [norm_nonneg ((t1 - t2') - (t1 - t1'))]
  rw [hp] at hpar
  have hq : ‖t1 - t2'‖ ^ 2 ≤ 0 := by linarith
  have hq0 : ‖t1 - t2'‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (t1 - t2')]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hq0)

/-- **The closed-cone form from the two clauses**, for any finite set of positive diameter. -/
theorem cone_of_two_sides {A H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²} (hu0 : u ≠ 0)
    (hD : 0 < Metric.diam (A : Set ℝ²))
    (hc1 : ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
      0 ≤ inner ℝ (t - t') (rot90 u))
    (hc2 : ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
      inner ℝ (t - t') (rot90 u) ≤ 0) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set ℝ²) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set ℝ²) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u := by
  obtain ⟨t1, ht1, t1', ht1', ht1'H, hd1, hi1⟩ := hc1
  obtain ⟨t2, ht2, t2', ht2', ht2'H, hd2, hi2⟩ := hc2
  have hx1 : t1 - t1' ≠ 0 := by
    intro h
    rw [dist_eq_norm, h, norm_zero] at hd1
    linarith
  refine ⟨t1, ht1, t1', ht1', ht1'H, hd1, t2, ht2, t2', ht2', ht2'H, hd2, ?_⟩
  by_cases hab : inner ℝ (t2 - t2') (rot90 u) = 0 ∧ inner ℝ (t1 - t1') (rot90 u) = 0
  · refine ⟨1, 0, zero_le_one, le_refl 0, ?_, ?_⟩
    · rw [one_smul, zero_smul, add_zero]
      exact hx1
    · refine ⟨_, eq_smul_of_inner_rot90_eq_zero hu0 ?_⟩
      rw [one_smul, zero_smul, add_zero]
      exact hab.2
  · refine ⟨-inner ℝ (t2 - t2') (rot90 u), inner ℝ (t1 - t1') (rot90 u), by linarith, hi1, ?_, ?_⟩
    · intro hz
      have hn : ‖(-inner ℝ (t2 - t2') (rot90 u)) • (t1 - t1')‖ =
          ‖(inner ℝ (t1 - t1') (rot90 u)) • (t2 - t2')‖ := by
        rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
      have hna : 0 ≤ -inner ℝ (t2 - t2') (rot90 u) := by linarith
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hna,
        abs_of_nonneg hi1, ← dist_eq_norm, ← dist_eq_norm, hd1, hd2] at hn
      have hab' : -inner ℝ (t2 - t2') (rot90 u) = inner ℝ (t1 - t1') (rot90 u) :=
        mul_right_cancel₀ (ne_of_gt hD) hn
      rw [hab', ← smul_add] at hz
      rcases smul_eq_zero.1 hz with h0 | h0
      · apply hab
        constructor <;> linarith
      · have hx : t1 - t1' = -(t2 - t2') := eq_neg_of_add_eq_zero_left h0
        have he := eq_of_antipodal_diam (hHA ht1) ht1' (hHA ht2) ht2' hd1 hx
        exact ht2'H (he ▸ ht1)
    · refine ⟨_, eq_smul_of_inner_rot90_eq_zero hu0 ?_⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring

/- ### 2. The hinge for minimal optima -/

/-- The engine of the hinge for a minimal optimum: under the cut hypotheses, no nonzero `σ` has
`σ ⟨t - t', rot90 u⟩ < 0` on every diametral pair `t ∈ H`, `t' ∈ A \ H`. -/
theorem IsMinimalOptimum.hinge_core {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set ℝ²) →
        σ * inner ℝ (t - t') (rot90 u) < 0 := by
  intro hall
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 hA
  obtain ⟨hu0, p, hp, q, hq, hqH, hpq, -⟩ := exists_rung_ne hcut hrung
  have hcu : inner ℝ u (σ • rot90 u) = 0 := by
    rw [inner_smul_right, inner_rot90_self, mul_zero]
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit hcut hcu x hx y hy hxy).ge
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      cutVel H (σ • rot90 u) x = cutVel H (σ • rot90 u) y ∨
        inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) < 0 := by
    intro x hx y hy hxy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · left
      rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
    · right
      have h := hall x hxH y hy hyH hxy
      rw [cutVel_of_mem hxH, cutVel_of_not_mem hyH, sub_zero, inner_smul_right]
      exact h
    · right
      have h := hall y hyH x hx hxH (by rw [dist_comm]; exact hxy)
      rw [cutVel_of_not_mem hxH, cutVel_of_mem hyH, zero_sub, inner_neg_right, inner_smul_right,
        ← neg_sub y x, inner_neg_left, mul_neg, neg_neg]
      exact h
    · left
      rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]
  have key := E99.ContactMinimal.perturbation_of_unit_min hT hU (cutVel H (σ • rot90 u)) hunit
    hdiam p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact smul_ne_zero hσ (rot90_ne_zero hu0) key

/-- **The hinge for minimal optima** (referee sk51's form). In a minimal optimum `A`, if every unit
pair leaving `H ⊆ A` is the same vector `u` and one exists, then some diametral pair `(t, t')` with
`t ∈ H` and `t' ∈ A \ H` has `⟨t - t', rot90 u⟩ ≥ 0`, and some (possibly the same) has
`⟨t - t', rot90 u⟩ ≤ 0`. The ribbon setting is prose, not part of this statement. -/
theorem IsMinimalOptimum.hinge {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) := by
  constructor
  · by_contra hno
    push Not at hno
    apply hA.hinge_core hHA hcut hrung 1 one_ne_zero
    intro t ht t' ht' ht'H hd
    rw [one_mul]
    exact hno t ht t' ht' ht'H hd
  · by_contra hno
    push Not at hno
    apply hA.hinge_core hHA hcut hrung (-1) (by norm_num)
    intro t ht t' ht' ht'H hd
    have h := hno t ht t' ht' ht'H hd
    linarith

/- ### 3. The closed-cone form -/

/-- **The closed-cone form of the hinge, minimal optima.** Some nonzero vector of the closed cone
spanned by the crossing diametral vectors `t - t'` (`t ∈ H`, `t' ∉ H`) lies on the line `ℝ·u`. -/
theorem IsMinimalOptimum.hinge_cone {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set ℝ²) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set ℝ²) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u :=
  cone_of_two_sides hHA (exists_rung_ne hcut hrung).1
    (lt_of_lt_of_le one_pos (one_le_diam A hA.1.2.1)) (hA.hinge hHA hcut hrung).1
    (hA.hinge hHA hcut hrung).2

/-- **The closed-cone form of the hinge, lex-minimal optima** (from `IsLexMinimalOptimum.hinge`). -/
theorem IsLexMinimalOptimum.hinge_cone {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set ℝ²) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set ℝ²) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u :=
  cone_of_two_sides hHA (exists_rung_ne hcut hrung).1
    (lt_of_lt_of_le one_pos (one_le_diam A hA.1.1.2.1)) (hA.hinge hHA hcut hrung).1
    (hA.hinge hHA hcut hrung).2

end Erdos99Lean
