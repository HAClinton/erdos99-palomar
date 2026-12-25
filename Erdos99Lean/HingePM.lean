module

public import Erdos99Lean.HingeCone

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 13: the hinge and step 1 for cuts with rungs `u` or `-u`, and the all-θ clause

Workspace file `data/erdos-99/lean/Erdos99Lean/HingePM.lean` (stage 3, push 13, 2026-12-05).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

* The hinge in prose is the Factory Droid team's E-04 S13, their track lemma (their `logs/E-04.md`
  line 99, refereed in their E-23; prose, no Lean), found by referee sk53 (log LHR in
  `data/erdos-99/lean/HINGE.md`). Its translation and torque balances are their E-04 S11 (c) and
  S12 (b) (prose).
* The form for cuts whose leaving unit pairs are `u` or `-u` is, in prose, the last sentence of the
  Factory's E-14 Corollary 10a (2) (their `logs/E-14.md` line 128: a column between two parallel
  tracks contains endpoints of leaving diametral pairs with `cross(u, d) ≥ 0` and with `≤ 0`, from
  `a = Ju` and `a = -Ju` in their Lemma 10; refereed correct in their `logs/E-43.md`, S18 to S21);
  the oriented case is their Corollary 10a (1). E-14 notes that its substitution into
  `perturbation_strong` is not machine-checked. Found by this push's prior-art grep
  (`data/erdos-99/scratch/g2/review/lean-hinge2/prior_art.txt`).
* The same form is referee sk53's
  (`data/erdos-99/scratch/g2/review/lean-hinge/sk53_readings.lean`, `parallel_core`,
  `parallel_hinge`, proved there from the Factory's `perturbation_of_unit_min`; the registry row
  `SCOPE_PC:HRR: sk51's minimal-optimum form` speaks of any vertex set whose leaving unit pairs (at
  least one) are all parallel, referee sk52). The all-θ clause is also proved there
  (`unit_kept_all_theta`). Re-proved here in our definitions.
* Used unchanged from the Factory chain (`factory-ahmet-demirbas/erdos99-reduction`, commit
  `6ac62e9`, Apache-2.0, vendored in `data/erdos-99/lean/vendor/factory/`):
  `E99.ContactMinimal.perturbation_of_unit_min` (`SkeletonChain/ContactMinimal.lean`) and
  `E99.Skeleton.inner_eq_coord`. Through `HingeCone.lean`: push 12's `rot90`, `cutVel`, `cutMove`,
  `dist_cutMove_cases`, `exists_flex`, `cone_of_two_sides`.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `SCOPE_PC:HRR: sk51's minimal-optimum form` (CONFIRMED): its note's wider form, any `H` whose
  leaving unit pairs are all `u` or `-u` (at least one): `IsMinimalOptimum.hinge_pm`, with the
  closed-cone form `IsMinimalOptimum.hinge_cone_pm`. The ribbon setting is prose.
* `SCOPE_PC:PCR: referee sk50's hinge remark` (CONFIRMED (fix)): the same for lex-minimal optima,
  `IsLexMinimalOptimum.hinge_pm`, `IsLexMinimalOptimum.hinge_cone_pm`.
* `G2:Lemma 4 (iv)` (CONFIRMED): step 1 for such cuts in every set in normal form,
  `IsNormalForm.exists_diam_cross_pm` (push 12's `IsNormalForm.exists_diam_cross` needs every
  leaving unit pair to be `u` itself, so it does not cover them).
* `G2:Lemma 2 (one cut)` (CONFIRMED): its first clause, for every angle `θ`
  (`cutMove_unit_of_norm`, `unit_kept_all_theta`), and the row's whole statement with the rotation
  `R(θ)` (`lemma2_one_cut`).

## Definitions, in plain words

* `rotAngle θ e`: the vector `e` turned counterclockwise by the angle `θ` (the prose's `R(θ)e`).

## The cut hypotheses with both orientations

`H ⊆ A` and a vector `u` with
* `hpm`: every unit pair `p ∈ H`, `q ∈ A`, `q ∉ H` has `p - q = u` or `p - q = -u` (every unit
  pair leaving `H` is parallel to `u`; both orientations allowed, as in a band between two parallel
  through ribbons);
* `hrung`: at least one such unit pair exists.

## Theorems, in plain words

* `cutVel_inner_unit_pm`: under `hpm`, if `⟨u, c⟩ = 0` then the field `cutVel H c` has
  `⟨p - q, v p - v q⟩ = 0` on every unit pair `p, q` of `A`.
* `exists_rung_ne_pm`: under `hpm` and `hrung`, `u ≠ 0`.
* `cutVel_diam_of_neg`: if `⟨t - t', c⟩ < 0` for every diametral pair `t ∈ H`, `t' ∈ A \ H`, then
  on every diametral pair of `A` the field `cutVel H c` is equal at both ends or strictly shortens
  the pair (in either order of the pair).
* `IsNormalForm.exists_diam_cross_pm` (**step 1** for such cuts): if `A` is in normal form and
  `H ⊆ A`, `u` satisfy `hpm` and `hrung`, some diametral pair `(t, t')` has `t ∈ H`, `t' ∉ H`.
* `IsMinimalOptimum.hinge_pm_core`: in a minimal optimum, under `hpm` and `hrung`, no nonzero `σ`
  has `σ ⟨t - t', rot90 u⟩ < 0` for every diametral pair `t ∈ H`, `t' ∈ A \ H`.
* `IsMinimalOptimum.hinge_pm`, `IsLexMinimalOptimum.hinge_pm` (**the hinge** for such cuts): in a
  minimal (or lex-minimal) optimum, under `hpm` and `hrung`, some diametral pair `(t, t')` with
  `t ∈ H`, `t' ∉ H` has `⟨t - t', rot90 u⟩ ≥ 0`, and some (possibly the same) has `≤ 0`.
* `IsMinimalOptimum.hinge_cone_pm`, `IsLexMinimalOptimum.hinge_cone_pm` (**the closed-cone
  form**): two crossing diametral pairs and `a, b ≥ 0` with `a (t1 - t1') + b (t2 - t2')` nonzero
  and equal to `c • u`.
* `hpm_of_hcut`: push 12's oriented `hcut` gives `hpm` (so the forms here contain push 12's).
* `rotAngle_apply_zero`, `rotAngle_apply_one`, `norm_rotAngle`: coordinates and length of
  `rotAngle θ e` (`‖R(θ)e‖ = ‖e‖`).
* `norm_sq_coord`: `‖x‖² = x 0 ² + x 1 ²` for a vector of the plane.
* `dist_rotAngle_le`: for a unit `e`, `dist (R(θ)e) e ≤ |θ|`.
* `cutMove_unit_of_norm` (**the first clause, for every unit `w`**): under push 12's oriented
  `hcut`, if `‖w‖ = ‖u‖` then moving `H` by `w - u` keeps every unit pair of `A` at length exactly 1.
* `unit_kept_all_theta` (**the first clause, for every `θ`**): under `hcut`, moving `H` by
  `R(θ)u - u` keeps every unit pair of `A` at length exactly 1, for every real `θ`.
* `lemma2_one_cut` (**`G2:Lemma 2 (one cut)` as the registry states it**): for `A` with minimum
  distance 1, `H ⊆ A`, `hcut` and `‖u‖ = 1`, the move by `R(θ)u - u` keeps every unit pair at
  length exactly 1 for every `θ`; and there is `θ₀ > 0` such that for `|θ| < θ₀` it keeps the number
  of points, makes `p, q` unit exactly when they were, keeps minimum distance 1, and keeps every
  pair shorter than the diameter shorter than it.

## Proofs

The hinge: as `IsMinimalOptimum.hinge_core` of push 12, with `cutVel_inner_unit_pm` in place of
`cutVel_inner_unit`: a leaving unit pair `±u` is orthogonal to `σ • rot90 u` in both orientations
(sk53: orientation is needed for the flex, not for the hinge or step 1). The all-θ clause: a
crossing unit pair `p - q = u` becomes `p - q + (R(θ)u - u) = R(θ)u`, of length `‖u‖ = 1`; pairs on
one side keep their distance. `lemma2_one_cut`: push 12's `exists_flex` with `w = R(θ)u`, since
`dist (R(θ)u) u ≤ |θ|` (from `cos θ ≥ 1 - θ²/2`).

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private. Names of the Factory
are always written in full; nothing of theirs is opened.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. Cuts whose leaving unit pairs are `u` or `-u` -/

/-- Under `hpm`, a cut velocity with `⟨u, c⟩ = 0` is zero to first order on every unit pair. -/
theorem cutVel_inner_unit_pm {A H : Finset ℝ²} {u c : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hc : inner ℝ u c = 0) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → inner ℝ (p - q) (cutVel H c p - cutVel H c q) = 0 := by
  have hc' : ∀ w : ℝ², (w = u ∨ w = -u) → inner ℝ w c = 0 := by
    rintro w (rfl | rfl)
    · exact hc
    · rw [inner_neg_left, hc, neg_zero]
  intro p hp q hq hpq
  by_cases hpH : p ∈ H <;> by_cases hqH : q ∈ H
  · rw [cutVel_of_mem hpH, cutVel_of_mem hqH, sub_self, inner_zero_right]
  · rw [cutVel_of_mem hpH, cutVel_of_not_mem hqH, sub_zero]
    exact hc' _ (hpm p hpH q hq hqH hpq)
  · have h := hc' _ (hpm q hqH p hp hpH (by rw [dist_comm]; exact hpq))
    have e : p - q = -(q - p) := (neg_sub q p).symm
    rw [cutVel_of_not_mem hpH, cutVel_of_mem hqH, zero_sub, inner_neg_right, e, inner_neg_left, h,
      neg_zero, neg_zero]
  · rw [cutVel_of_not_mem hpH, cutVel_of_not_mem hqH, sub_self, inner_zero_right]

/-- Under `hpm` and `hrung`, the vector `u` is not zero. -/
theorem exists_rung_ne_pm {A H : Finset ℝ²} {u : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) : u ≠ 0 := by
  obtain ⟨p, hp, q, hq, hqH, hpq⟩ := hrung
  intro h0
  have hpq0 : p - q = 0 := by
    rcases hpm p hp q hq hqH hpq with h | h
    · rw [h, h0]
    · rw [h, h0, neg_zero]
  rw [sub_eq_zero] at hpq0
  rw [hpq0, dist_self] at hpq
  exact zero_ne_one hpq

/-- If a cut velocity strictly shortens every crossing diametral pair (in the orientation `t ∈ H`),
it is equal at both ends of every diametral pair or strictly shortens it, in either order. -/
theorem cutVel_diam_of_neg {A H : Finset ℝ²} {c : ℝ²}
    (hall : ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set ℝ²) →
      inner ℝ (t - t') c < 0) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      cutVel H c x = cutVel H c y ∨ inner ℝ (x - y) (cutVel H c x - cutVel H c y) < 0 := by
  intro x hx y hy hxy
  by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
  · left
    rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
  · right
    rw [cutVel_of_mem hxH, cutVel_of_not_mem hyH, sub_zero]
    exact hall x hxH y hy hyH hxy
  · right
    have h := hall y hyH x hx hxH (by rw [dist_comm]; exact hxy)
    rw [cutVel_of_not_mem hxH, cutVel_of_mem hyH, zero_sub, inner_neg_right, ← neg_sub y x,
      inner_neg_left, neg_neg]
    exact h
  · left
    rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]

/-- Push 12's oriented cut hypothesis gives the one with both orientations. -/
theorem hpm_of_hcut {A H : Finset ℝ²} {u : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) :
    ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u :=
  fun p hp q hq hqH hpq => Or.inl (hcut p hp q hq hqH hpq)

/- ### 2. Step 1 for such cuts -/

/-- **Step 1** (`G2:Lemma 4` (iv) for one cut, both orientations). In a set in normal form, if
every unit pair leaving `H` is `u` or `-u` and one exists, some diametral pair has one end in `H`
and the other in `A \ H`. -/
theorem IsNormalForm.exists_diam_cross_pm {A H : Finset ℝ²} (hA : IsNormalForm A) (hHA : H ⊆ A)
    {u : ℝ²} (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) := by
  by_contra hno
  push Not at hno
  have hu0 := exists_rung_ne_pm hpm hrung
  obtain ⟨p, hp, q, hq, hqH, hpq⟩ := hrung
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (rot90 u) x - cutVel H (rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit_pm hpm (inner_rot90_self u) x hx y hy hxy).ge
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      cutVel H (rot90 u) x = cutVel H (rot90 u) y := by
    intro x hx y hy hxy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
    · exact (hno x hxH y hy hyH hxy).elim
    · exact (hno y hyH x hx hxH (by rw [dist_comm]; exact hxy)).elim
    · rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]
  have key := hA (cutVel H (rot90 u)) hunit hdiam p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact rot90_ne_zero hu0 key

/- ### 3. The hinge for such cuts -/

/-- The engine of the hinge for cuts with rungs `u` or `-u`, every minimal optimum. -/
theorem IsMinimalOptimum.hinge_pm_core {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set ℝ²) →
        σ * inner ℝ (t - t') (rot90 u) < 0 := by
  intro hall
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 hA
  have hu0 := exists_rung_ne_pm hpm hrung
  obtain ⟨p, hp, q, hq, hqH, hpq⟩ := hrung
  have hcu : inner ℝ u (σ • rot90 u) = 0 := by
    rw [inner_smul_right, inner_rot90_self, mul_zero]
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit_pm hpm hcu x hx y hy hxy).ge
  have hneg : ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set ℝ²) →
      inner ℝ (t - t') (σ • rot90 u) < 0 := by
    intro t ht t' ht' ht'H hd
    rw [inner_smul_right]
    exact hall t ht t' ht' ht'H hd
  have key := E99.ContactMinimal.perturbation_of_unit_min hT hU (cutVel H (σ • rot90 u)) hunit
    (cutVel_diam_of_neg hneg) p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact smul_ne_zero hσ (rot90_ne_zero hu0) key

/-- **The hinge for cuts with rungs `u` or `-u`**, every minimal optimum (referee sk53's form of
`SCOPE_PC:HRR: sk51's minimal-optimum form`). In a minimal optimum `A`, if every unit pair leaving
`H ⊆ A` is `u` or `-u` and one exists, then some diametral pair `(t, t')` with `t ∈ H` and
`t' ∈ A \ H` has `⟨t - t', rot90 u⟩ ≥ 0`, and some (possibly the same) has `⟨t - t', rot90 u⟩ ≤ 0`.
The ribbon setting is prose, not part of this statement. -/
theorem IsMinimalOptimum.hinge_pm {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) := by
  constructor
  · by_contra hno
    push Not at hno
    apply hA.hinge_pm_core hHA hpm hrung 1 one_ne_zero
    intro t ht t' ht' ht'H hd
    rw [one_mul]
    exact hno t ht t' ht' ht'H hd
  · by_contra hno
    push Not at hno
    apply hA.hinge_pm_core hHA hpm hrung (-1) (by norm_num)
    intro t ht t' ht' ht'H hd
    have h := hno t ht t' ht' ht'H hd
    linarith

/-- **The hinge for cuts with rungs `u` or `-u`, lex-minimal optima** (a lex-minimal optimum is a
minimal optimum). -/
theorem IsLexMinimalOptimum.hinge_pm {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) :=
  hA.1.hinge_pm hHA hpm hrung

/-- **The closed-cone form, minimal optima, rungs `u` or `-u`.** -/
theorem IsMinimalOptimum.hinge_cone_pm {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set ℝ²) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set ℝ²) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u :=
  cone_of_two_sides hHA (exists_rung_ne_pm hpm hrung)
    (lt_of_lt_of_le one_pos (one_le_diam A hA.1.2.1)) (hA.hinge_pm hHA hpm hrung).1
    (hA.hinge_pm hHA hpm hrung).2

/-- **The closed-cone form, lex-minimal optima, rungs `u` or `-u`.** -/
theorem IsLexMinimalOptimum.hinge_cone_pm {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set ℝ²) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set ℝ²) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u :=
  hA.1.hinge_cone_pm hHA hpm hrung

/- ### 4. The all-θ clause of `G2:Lemma 2 (one cut)` -/

/-- `e` turned counterclockwise by the angle `θ` (the prose's `R(θ)e`). -/
noncomputable def rotAngle (θ : ℝ) (e : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![Real.cos θ * e 0 - Real.sin θ * e 1, Real.sin θ * e 0 + Real.cos θ * e 1]

theorem rotAngle_apply_zero (θ : ℝ) (e : ℝ²) :
    rotAngle θ e 0 = Real.cos θ * e 0 - Real.sin θ * e 1 := by simp [rotAngle]

theorem rotAngle_apply_one (θ : ℝ) (e : ℝ²) :
    rotAngle θ e 1 = Real.sin θ * e 0 + Real.cos θ * e 1 := by simp [rotAngle]

theorem norm_sq_coord (x : ℝ²) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, E99.Skeleton.inner_eq_coord]
  ring

theorem norm_rotAngle (θ : ℝ) (e : ℝ²) : ‖rotAngle θ e‖ = ‖e‖ := by
  have h : ‖rotAngle θ e‖ ^ 2 = ‖e‖ ^ 2 := by
    rw [norm_sq_coord, norm_sq_coord, rotAngle_apply_zero, rotAngle_apply_one]
    linear_combination (e 0 ^ 2 + e 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem dist_rotAngle_le (θ : ℝ) {e : ℝ²} (he : ‖e‖ = 1) : dist (rotAngle θ e) e ≤ |θ| := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← norm_sq_coord, he]; norm_num
  have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h : dist (rotAngle θ e) e ^ 2 ≤ θ ^ 2 := by
    rw [dist_eq_norm, norm_sq_coord]
    have s0 : (rotAngle θ e - e) 0 = rotAngle θ e 0 - e 0 := rfl
    have s1 : (rotAngle θ e - e) 1 = rotAngle θ e 1 - e 1 := rfl
    rw [s0, s1, rotAngle_apply_zero, rotAngle_apply_one]
    have : (Real.cos θ * e 0 - Real.sin θ * e 1 - e 0) ^ 2 +
        (Real.sin θ * e 0 + Real.cos θ * e 1 - e 1) ^ 2 = 2 - 2 * Real.cos θ := by
      linear_combination (e 0 ^ 2 + e 1 ^ 2) * Real.cos_sq_add_sin_sq θ +
        2 * (1 - Real.cos θ) * he2
    rw [this]
    linarith
  rw [← sq_abs θ] at h
  exact (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg θ) two_ne_zero).1 h

/-- **The first clause of `G2:Lemma 2 (one cut)`, for every turned rung vector.** Under the oriented
`hcut`, for every `w` with `‖w‖ = ‖u‖`, moving `H` by `w - u` keeps every unit pair of `A` at
length exactly 1. -/
theorem cutMove_unit_of_norm {A H : Finset ℝ²} {u w : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) (hw : ‖w‖ = ‖u‖) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      dist (cutMove H (w - u) p) (cutMove H (w - u) q) = 1 := by
  intro p hp q hq hpq
  rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, h⟩ | ⟨hpH, hqH, h⟩ | ⟨_, h⟩
  · have e := hcut p hpH q hq hqH hpq
    have hw' : p - q + (w - u) = w := by rw [e]; abel
    rw [h, hw', hw, ← e, ← dist_eq_norm]
    exact hpq
  · have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have e := hcut q hqH p hp hpH hqp
    have hw' : q - p + (w - u) = w := by rw [e]; abel
    rw [h, hw', hw, ← e, ← dist_eq_norm]
    exact hqp
  · rw [h]
    exact hpq

/-- **The first clause of `G2:Lemma 2 (one cut)`, for every `θ`.** Under the oriented `hcut`,
moving `H` by `R(θ)u - u` keeps every unit pair of `A` at length exactly 1, for every real `θ`. -/
theorem unit_kept_all_theta {A H : Finset ℝ²} {u : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) (θ : ℝ) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      dist (cutMove H (rotAngle θ u - u) p) (cutMove H (rotAngle θ u - u) q) = 1 :=
  cutMove_unit_of_norm hcut (norm_rotAngle θ u)

/-- **`G2:Lemma 2 (one cut)`, as the registry states it.** For a finite set `A` with minimum
distance 1, `H ⊆ A`, and every unit pair leaving `H` equal to the unit vector `u`: translating `H` by
`R(θ)u - u` keeps every unit pair at length exactly 1, for every `θ`; and for `|θ| < θ₀` it keeps
the number of points, makes two points unit exactly when they were (the same unit pairs), keeps
minimum distance 1, and keeps every pair shorter than the diameter shorter than it. -/
theorem lemma2_one_cut {A H : Finset ℝ²} (hA : Erdos99.HasMinDist1 A) (hHA : H ⊆ A) {u : ℝ²}
    (hu : ‖u‖ = 1) (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) :
    (∀ θ : ℝ, ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      dist (cutMove H (rotAngle θ u - u) p) (cutMove H (rotAngle θ u - u) q) = 1) ∧
    ∃ θ₀ > 0, ∀ θ : ℝ, |θ| < θ₀ →
      (A.image (cutMove H (rotAngle θ u - u))).card = A.card ∧
      (∀ p ∈ A, ∀ q ∈ A,
        dist (cutMove H (rotAngle θ u - u) p) (cutMove H (rotAngle θ u - u) q) = 1 ↔
          dist p q = 1) ∧
      Erdos99.HasMinDist1 (A.image (cutMove H (rotAngle θ u - u))) ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q < Metric.diam (A : Set ℝ²) →
        dist (cutMove H (rotAngle θ u - u) p) (cutMove H (rotAngle θ u - u) q) <
          Metric.diam (A : Set ℝ²)) := by
  refine ⟨fun θ => unit_kept_all_theta hcut θ, ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_flex hHA (fun p hp q hq hne => hA.1 p hp q hq hne) hcut
  refine ⟨δ, hδ, fun θ hθ => ?_⟩
  obtain ⟨hinj, hsep', hiff, hlt, -⟩ :=
    h (rotAngle θ u) (by rw [norm_rotAngle, hu]) (lt_of_le_of_lt (dist_rotAngle_le θ hu) hθ)
  refine ⟨Finset.card_image_of_injOn hinj, hiff, ⟨?_, ?_⟩, hlt⟩
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact hsep' p hp q hq (fun hpq => hxy (by rw [hpq]))
  · obtain ⟨p, hp, q, hq, hpq⟩ := hA.2
    exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hq, (hiff p hp q hq).2 hpq⟩

end Erdos99Lean
