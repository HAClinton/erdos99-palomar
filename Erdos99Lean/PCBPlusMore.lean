module

public import Erdos99Lean.PCBPlus

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 15: push 14's stress theorems with no size bound, and four points

Workspace file `data/erdos-99/lean/Erdos99Lean/PCBPlusMore.lean` (stage 3, push 15, 2026-12-06).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).
`PCBPlus.lean` (push 14) is frozen; this file adds to it and changes nothing in it.

## Credit

No new mathematics is claimed here.

* **The stress theorem** is the Factory Droid team's (`factory-ahmet-demirbas/erdos99-reduction`,
  commit `6ac62e9`, Apache-2.0): in prose their E-05 Theorem 2 (`logs/E-05.md` line 46: a
  contact-minimal triangle-free minimizer has an equilibrium stress positive on every unit pair and
  every diametral pair) and their E-20; in Lean `E99.SkeletonMain.hasPointwiseStress_of_isContactMinimal`
  and `firstOrder_locking` (E-27, E-39), on N. Stewart's `secondOrder_extension` (his
  Erdos-99-Partial, Apache-2.0, copied by them per their `NOTICE`). `PCBPlus.lean`'s header did not
  name E-05 and E-20 (referee sk56, log LPBR in `data/erdos-99/lean/PCB.md`); this header does.
* **The case of fewer than three points** is referee sk56's (its `sk56_examples.lean`, part C, in
  `data/erdos-99/scratch/g2/review/lean-pcb/sk56/`: the weight 1 on the pairs at distance 1 is a
  strict stress of every set of diameter 1; locking is trivial there; a two-point set of minimum
  distance exactly 1 has diameter 1; `pcb_plus_every_n`, `strict_every_n`, `locking_every_n`).
  Re-proved here in our names, following sk56's proofs.
* **The strict alternative for one piece and the strict hinge** are push 14's proofs
  (`PCBPlus.lean`), restated for any set on which first-order locking holds (`IsLocked`).
* **Four points pairwise at least 1 apart have diameter at least `√2`** is classical (Bateman and
  Erdős 1951 give `D(4) = √2`; quoted in the Factory's write-up, `writeup/erdos99.md` line 73, as
  literature). The route to a non-empty class at `n = 4` from the square's optimality alone, with no
  classification of the optimal 4-sets, is sk56's (its notes, `sk56_notes.md` line 92). The Lean
  proof here (three vectors in the plane have Gram determinant 0, while pairwise acute angles force
  it positive) is ours; it claims nothing new.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `SCOPE_PC:PC-B⁺` (OPEN in our registry; the Factory's theorem), **as the row is written, with no
  size bound**: `IsLexMinimalOptimum.diam_pair_loaded_all`; stronger,
  `IsLexMinimalOptimum.exists_isStrictStress_all`. For `n ≤ 1` there is no optimum, and for
  `n = 2` the diameter is 1 and `ω = μ` does it.
* `SCOPE_PC:HSR: the one-rigid-piece lemma` and `SCOPE_PC:HRR: sk51's minimal-optimum form`: not
  re-proved; `IsLexMinimalOptimum.rigidPiece_strict_all` and `IsLexMinimalOptimum.hinge_pm_strict_all`
  are push 14's strict forms for lex-minimal optima of every size.
* `CAPS:C9.3` and `G2:Corollary 11′` name the unit square as a triangle-free optimum at `n = 4`;
  `isOptimal_of_card_four` is the optimality half for any 4-set of minimum distance exactly 1 and
  diameter at most `√2` (the square itself is in `PCBPlusMoreExamples.lean`).

## Definitions, in plain words

* `IsLocked A`: first-order locking holds on `A`: every velocity field `v` with
  `⟨p - q, v p - v q⟩ ≥ 0` on every unit pair and `≤ 0` on every diametral pair of `A` has all
  these products equal to 0. (The conclusion of push 14's `IsLexMinimalOptimum.firstOrder_locking`,
  as a property of `A`.)
* `unitWeight x y`: 1 if `dist x y = 1`, else 0 (sk56's `w1`).

## Theorems, in plain words

Part A, no size bound (goal 2 (a)):

* `unitWeight_pos`, `unitWeight_neg`, `unitWeight_nonneg`, `unitWeight_comm`: the values of
  `unitWeight`, that it is at least 0 and symmetric.
* `isStrictStress_of_diam_eq_one`, `isLocked_of_diam_eq_one`: every finite set of diameter 1 has
  the strict stress `ω = μ = unitWeight`, and locking holds on it (a unit pair is a diametral
  pair). No optimality.
* `diam_eq_one_of_card_two`: a two-point set of minimum distance exactly 1 has diameter 1.
* `IsLexMinimalOptimum.diam_eq_one_of_not_three_le`: a lex-minimal optimum of size below 3 has
  diameter 1 (its size is 2).
* `IsLexMinimalOptimum.exists_isStrictStress_all`, `IsLexMinimalOptimum.hasPointwiseStress_all`,
  `IsLexMinimalOptimum.diam_pair_loaded_all` (**`SCOPE_PC:PC-B⁺` as written**),
  `IsLexMinimalOptimum.isLocked`: push 14's four statements for a lex-minimal optimum of every
  size. So `3 ≤ n` was not needed in any of them.
* `IsLocked.rigidPiece_strict`, `IsLocked.hinge_pm_strict`: the strict alternative for one rigid
  piece and the strict hinge on any set where locking holds.
* `IsLexMinimalOptimum.rigidPiece_strict_all`, `IsLexMinimalOptimum.hinge_pm_strict_all`: for a
  lex-minimal optimum of every size.

Part B, four points (goal 2 (b)):

* `gram_pos_aux`, `gram_pos`: for reals `A, B, C, x, y, z` with `x, y, z > 0`, each of `A, B, C`
  above the two off-diagonal entries of its row, and `A + x > y + z`, `B + y > x + z`,
  `C + z > x + y`: the determinant `ABC + 2xyz - Ax² - By² - Cz²` of the symmetric matrix with
  diagonal `A, B, C` and off-diagonal entries `z, y, x` is positive.
* `gram_det_zero`: the Gram determinant of three vectors of the plane is 0.
* `no_three_vectors`: no three vectors `u, v, w` of the plane have all of `|u|²`, `|v|²`, `|w|²`,
  `|u - v|²`, `|u - w|²`, `|v - w|²` in `[1, 2)`.
* `dist_sq_coord`: `dist p q ^ 2 = (p 0 - q 0)² + (p 1 - q 1)²`.
* `sqrt_two_le_diam_of_card_four`: **four points of the plane pairwise at distance at least 1 have
  diameter at least `√2`.**
* `isOptimal_of_card_four`: a 4-point set of minimum distance exactly 1 and diameter at most `√2`
  is an optimal 4-set.

## Proofs

Part A: below size 3 a set of minimum distance exactly 1 has two points at distance 1, so its
diameter is 1, every unit pair is a diametral pair and conversely, `ω = μ` balances, and the two
sign conditions of locking give equality. Part B: translate one point to the origin; if all six
squared distances are in `[1, 2)`, then all inner products `⟨u, v⟩` are positive, each is below the
squared lengths of its two vectors, and each angle of the triangle `u, v, w` is acute; these
inequalities make the Gram determinant positive (written as a sum of products of non-negative
terms, according to which off-diagonal entry is least), and three vectors of the plane have Gram
determinant 0.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private. Names of the Factory
are always written in full; nothing of theirs is opened.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### A. Push 14's statements with no size bound -/

/-- First-order locking holds on `A`: a velocity field with products `≥ 0` on the unit pairs and
`≤ 0` on the diametral pairs has all these products equal to 0. -/
def IsLocked (A : Finset ℝ²) : Prop :=
  ∀ v : ℝ² → ℝ²,
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q)) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set ℝ²) →
      inner ℝ (p - q) (v p - v q) ≤ 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → inner ℝ (p - q) (v p - v q) = 0) ∧
    ∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set ℝ²) →
      inner ℝ (p - q) (v p - v q) = 0

/-- The weight 1 on the pairs at distance 1, 0 elsewhere (sk56's `w1`). -/
noncomputable def unitWeight (x y : ℝ²) : ℝ := if dist x y = 1 then 1 else 0

theorem unitWeight_pos {x y : ℝ²} (h : dist x y = 1) : unitWeight x y = 1 := if_pos h

theorem unitWeight_neg {x y : ℝ²} (h : dist x y ≠ 1) : unitWeight x y = 0 := if_neg h

theorem unitWeight_nonneg (x y : ℝ²) : 0 ≤ unitWeight x y := by
  by_cases h : dist x y = 1
  · rw [unitWeight_pos h]
    exact zero_le_one
  · rw [unitWeight_neg h]

theorem unitWeight_comm (x y : ℝ²) : unitWeight x y = unitWeight y x := by
  unfold unitWeight
  rw [dist_comm x y]

/-- Every finite set of diameter 1 has the strict stress `ω = μ = unitWeight` (sk56). No
optimality. -/
theorem isStrictStress_of_diam_eq_one (A : Finset ℝ²) (hD : Metric.diam (A : Set ℝ²) = 1) :
    IsStrictStress A unitWeight unitWeight :=
  ⟨⟨fun x _ y _ => unitWeight_nonneg x y, fun x _ y _ => unitWeight_nonneg x y,
    fun x _ y _ => unitWeight_comm x y, fun x _ y _ => unitWeight_comm x y,
    fun _ _ _ _ h => unitWeight_neg h,
    fun _ _ _ _ h => unitWeight_neg (fun e => h (e.trans hD.symm)), fun _ _ => rfl⟩,
    fun _ _ _ _ h => by rw [unitWeight_pos h]; exact one_pos,
    fun _ _ _ _ h => by rw [unitWeight_pos (h.trans hD)]; exact one_pos⟩

/-- Locking holds on every finite set of diameter 1: a unit pair is a diametral pair (sk56). -/
theorem isLocked_of_diam_eq_one (A : Finset ℝ²) (hD : Metric.diam (A : Set ℝ²) = 1) :
    IsLocked A := fun _ hU hT =>
  ⟨fun p hp q hq h => le_antisymm (hT p hp q hq (h.trans hD.symm)) (hU p hp q hq h),
    fun p hp q hq h => le_antisymm (hT p hp q hq h) (hU p hp q hq (h.trans hD))⟩

/-- A two-point set of minimum distance exactly 1 has diameter 1 (sk56). -/
theorem diam_eq_one_of_card_two (A : Finset ℝ²) (hc : A.card = 2)
    (hm : Erdos99.HasMinDist1 A) : Metric.diam (A : Set ℝ²) = 1 := by
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.1 hc
  obtain ⟨p, hp, q, hq, hd⟩ := hm.2
  have hpq : p ≠ q := by
    intro h
    rw [h, dist_self] at hd
    exact zero_ne_one hd
  rw [Finset.mem_insert, Finset.mem_singleton] at hp hq
  have hdab : dist a b = 1 := by
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact absurd (hp.trans hq.symm) hpq
    · rw [← hp, ← hq]
      exact hd
    · rw [← hp, ← hq, dist_comm]
      exact hd
    · exact absurd (hp.trans hq.symm) hpq
  rw [Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair, hdab]

/-- A lex-minimal optimum of size below 3 has diameter 1 (its size is 2) (sk56). -/
theorem IsLexMinimalOptimum.diam_eq_one_of_not_three_le {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) (hn : ¬ 3 ≤ n) : Metric.diam (A : Set ℝ²) = 1 := by
  have hc : A.card = n := hA.1.1.1
  have hm : Erdos99.HasMinDist1 A := hA.1.1.2.1
  have h2 : 2 ≤ A.card := two_le_card A hm
  have hc2 : A.card = 2 := by omega
  exact diam_eq_one_of_card_two A hc2 hm

/-- **A lex-minimal optimum of every size has a strict stress.** -/
theorem IsLexMinimalOptimum.exists_isStrictStress_all {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) : ∃ ω μ : ℝ² → ℝ² → ℝ, IsStrictStress A ω μ := by
  by_cases hn : 3 ≤ n
  · exact hA.exists_isStrictStress hn
  · exact ⟨unitWeight, unitWeight,
      isStrictStress_of_diam_eq_one A (hA.diam_eq_one_of_not_three_le hn)⟩

/-- A lex-minimal optimum of every size has the Factory's pointwise strict stress. -/
theorem IsLexMinimalOptimum.hasPointwiseStress_all {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) : E99.Skeleton.HasPointwiseStress A :=
  (hasPointwiseStress_iff A).2 hA.exists_isStrictStress_all

/-- **`SCOPE_PC:PC-B⁺` as the registry row is written, with no size bound.** In a lex-minimal
optimum every diametral pair is loaded by some proper stress. -/
theorem IsLexMinimalOptimum.diam_pair_loaded_all {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      ∃ ω μ : ℝ² → ℝ² → ℝ, IsProperStress A ω μ ∧ 0 < μ x y := by
  obtain ⟨ω, μ, h⟩ := hA.exists_isStrictStress_all
  intro x hx y hy hd
  exact ⟨ω, μ, h.loads hx hy hd⟩

/-- **First-order locking holds on a lex-minimal optimum of every size.** -/
theorem IsLexMinimalOptimum.isLocked {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    IsLocked A := by
  by_cases hn : 3 ≤ n
  · exact fun v hU hT => hA.firstOrder_locking hn v hU hT
  · exact isLocked_of_diam_eq_one A (hA.diam_eq_one_of_not_three_le hn)

/-- **The strict alternative for one rigid piece, on any set where locking holds** (push 14's
proof). Let `S ⊆ A` move with the velocity `β + ω J(x - c)` and the rest stay still. If no crossing
unit pair is shortened to first order, then either some crossing diametral pair is lengthened to
first order, or the product is 0 on every crossing diametral pair and every crossing unit pair. -/
theorem IsLocked.rigidPiece_strict {A : Finset ℝ²} (hA : IsLocked A) {S : Finset ℝ²}
    (hSA : S ⊆ A) (β : ℝ²) (ω : ℝ) (c : ℝ²)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) (β + ω • rot90 (p - c))) :
    (∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        0 < inner ℝ (t - t') (β + ω • rot90 (t - c))) ∨
    ((∀ t ∈ S, ∀ t' ∈ A, t' ∉ S → dist t t' = Metric.diam (A : Set ℝ²) →
        inner ℝ (t - t') (β + ω • rot90 (t - c)) = 0) ∧
      ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 →
        inner ℝ (p - q) (β + ω • rot90 (p - c)) = 0) := by
  by_cases hex : ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
      0 < inner ℝ (t - t') (β + ω • rot90 (t - c))
  · exact Or.inl hex
  · right
    have hle : ∀ t ∈ S, ∀ t' ∈ A, t' ∉ S → dist t t' = Metric.diam (A : Set ℝ²) →
        inner ℝ (t - t') (β + ω • rot90 (t - c)) ≤ 0 := by
      intro t ht t' ht' ht'S hd
      by_contra hpos
      exact hex ⟨t, ht, t', ht', ht'S, hd, not_le.1 hpos⟩
    have hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
        0 ≤ inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) := by
      intro x hx y hy hxy
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · exact le_of_eq (pieceVel_inner_mem_mem hxS hyS).symm
      · rw [pieceVel_inner_mem_not hxS hyS]
        exact hb x hxS y hy hyS hxy
      · rw [pieceVel_inner_not_mem hxS hyS]
        exact hb y hyS x hx hxS (by rw [dist_comm]; exact hxy)
      · exact le_of_eq (pieceVel_inner_not_not hxS hyS).symm
    have hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
        inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) ≤ 0 := by
      intro x hx y hy hxy
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · exact le_of_eq (pieceVel_inner_mem_mem hxS hyS)
      · rw [pieceVel_inner_mem_not hxS hyS]
        exact hle x hxS y hy hyS hxy
      · rw [pieceVel_inner_not_mem hxS hyS]
        exact hle y hyS x hx hxS (by rw [dist_comm]; exact hxy)
      · exact le_of_eq (pieceVel_inner_not_not hxS hyS)
    obtain ⟨hU0, hT0⟩ := hA (pieceVel S β ω c) hU hT
    constructor
    · intro t ht t' ht' ht'S hd
      rw [← pieceVel_inner_mem_not (β := β) (ω := ω) (c := c) ht ht'S]
      exact hT0 t (hSA ht) t' ht' hd
    · intro p hp q hq hqS hd
      rw [← pieceVel_inner_mem_not (β := β) (ω := ω) (c := c) hp hqS]
      exact hU0 p (hSA hp) q hq hd

/-- **The strict hinge, on any set where locking holds** (push 14's proof). Let every unit pair
leaving `H ⊆ A` be `u` or `-u`. Then either every crossing diametral pair is parallel to `u`, or
crossing diametral pairs lie strictly on both sides of the line `ℝu`. -/
theorem IsLocked.hinge_pm_strict {A : Finset ℝ²} (hA : IsLocked A) {H : Finset ℝ²}
    (hHA : H ⊆ A) {u : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u) :
    (∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set ℝ²) →
        inner ℝ (t - t') (rot90 u) = 0) ∨
    ((∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        0 < inner ℝ (t - t') (rot90 u)) ∧
      ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        inner ℝ (t - t') (rot90 u) < 0) := by
  have hperp : ∀ σ : ℝ, ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 →
      0 ≤ inner ℝ (p - q) (σ • rot90 u + (0 : ℝ) • rot90 (p - 0)) := by
    intro σ p hp q hq hqH hpq
    rw [zero_smul, add_zero]
    rcases hpm p hp q hq hqH hpq with h | h
    · rw [h, inner_smul_right, inner_rot90_self, mul_zero]
    · rw [h, inner_neg_left, inner_smul_right, inner_rot90_self, mul_zero, neg_zero]
  rcases hA.rigidPiece_strict hHA ((1 : ℝ) • rot90 u) 0 0 (hperp 1) with h1 | h1
  · rcases hA.rigidPiece_strict hHA ((-1 : ℝ) • rot90 u) 0 0 (hperp (-1)) with h2 | h2
    · right
      obtain ⟨t, ht, t', ht', ht'H, hd, hin⟩ := h1
      obtain ⟨s, hs, s', hs', hs'H, hd', hin'⟩ := h2
      rw [zero_smul, add_zero, one_smul] at hin
      rw [zero_smul, add_zero, neg_one_smul, inner_neg_right] at hin'
      exact ⟨⟨t, ht, t', ht', ht'H, hd, hin⟩, s, hs, s', hs', hs'H, hd', by linarith⟩
    · left
      intro t ht t' ht' ht'H hd
      have h := h2.1 t ht t' ht' ht'H hd
      rw [zero_smul, add_zero, neg_one_smul, inner_neg_right] at h
      linarith
  · left
    intro t ht t' ht' ht'H hd
    have h := h1.1 t ht t' ht' ht'H hd
    rw [zero_smul, add_zero, one_smul] at h
    exact h

/-- The strict alternative for one rigid piece, for a lex-minimal optimum of every size. -/
theorem IsLexMinimalOptimum.rigidPiece_strict_all {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) {S : Finset ℝ²} (hSA : S ⊆ A) (β : ℝ²) (ω : ℝ) (c : ℝ²)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) (β + ω • rot90 (p - c))) :
    (∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        0 < inner ℝ (t - t') (β + ω • rot90 (t - c))) ∨
    ((∀ t ∈ S, ∀ t' ∈ A, t' ∉ S → dist t t' = Metric.diam (A : Set ℝ²) →
        inner ℝ (t - t') (β + ω • rot90 (t - c)) = 0) ∧
      ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 →
        inner ℝ (p - q) (β + ω • rot90 (p - c)) = 0) :=
  hA.isLocked.rigidPiece_strict hSA β ω c hb

/-- The strict hinge, for a lex-minimal optimum of every size. -/
theorem IsLexMinimalOptimum.hinge_pm_strict_all {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u) :
    (∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set ℝ²) →
        inner ℝ (t - t') (rot90 u) = 0) ∨
    ((∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        0 < inner ℝ (t - t') (rot90 u)) ∧
      ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        inner ℝ (t - t') (rot90 u) < 0) :=
  hA.isLocked.hinge_pm_strict hHA hpm

/- ### B. Four points pairwise at least 1 apart have diameter at least `√2` -/

/-- The determinant is positive when the entry `z` is the least of the three off-diagonal
entries. -/
theorem gram_pos_aux (A B C x y z : ℝ) (hy : 0 < y) (hz : 0 < z) (hx : 0 < x)
    (hAy : y < A) (hBx : x < B) (hCx : x < C) (hCy : y < C) (hC : x + y < C + z)
    (hzx : z ≤ x) (hzy : z ≤ y) :
    0 < A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 := by
  have key : A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 =
      (A - y) * ((B - x) * (C - x) + x * (B - x) + x * (C - x)) + (B - x) * (y * (C - y)) +
        (C + z - x - y) * ((x - z) * (y - z) + z * (x - z) + z * (y - z)) +
        z * ((x - z) * (y - z)) := by ring
  rw [key]
  have t1 : 0 < (A - y) * ((B - x) * (C - x) + x * (B - x) + x * (C - x)) := by
    have a1 : 0 < (B - x) * (C - x) := mul_pos (by linarith) (by linarith)
    have a2 : 0 < x * (B - x) := mul_pos hx (by linarith)
    have a3 : 0 < x * (C - x) := mul_pos hx (by linarith)
    exact mul_pos (by linarith) (by linarith)
  have t2 : 0 ≤ (B - x) * (y * (C - y)) :=
    mul_nonneg (by linarith) (mul_nonneg hy.le (by linarith))
  have t3 : 0 ≤ (C + z - x - y) * ((x - z) * (y - z) + z * (x - z) + z * (y - z)) := by
    have b1 : 0 ≤ (x - z) * (y - z) := mul_nonneg (by linarith) (by linarith)
    have b2 : 0 ≤ z * (x - z) := mul_nonneg hz.le (by linarith)
    have b3 : 0 ≤ z * (y - z) := mul_nonneg hz.le (by linarith)
    exact mul_nonneg (by linarith) (by linarith)
  have t4 : 0 ≤ z * ((x - z) * (y - z)) :=
    mul_nonneg hz.le (mul_nonneg (by linarith) (by linarith))
  linarith

/-- **A positive determinant.** For reals with `x, y, z > 0`, each diagonal entry above the two
off-diagonal entries of its row, and `A + x > y + z`, `B + y > x + z`, `C + z > x + y`, the
determinant of the symmetric matrix with diagonal `A, B, C` and off-diagonal entries `z, y, x` is
positive. -/
theorem gram_pos (A B C x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hAy : y < A) (hAz : z < A) (hBx : x < B) (hBz : z < B) (hCx : x < C) (hCy : y < C)
    (hA : y + z < A + x) (hB : x + z < B + y) (hC : x + y < C + z) :
    0 < A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 := by
  have e1 : A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 =
      A * C * B + 2 * x * z * y - A * x ^ 2 - C * z ^ 2 - B * y ^ 2 := by ring
  have e2 : A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 =
      C * B * A + 2 * z * y * x - C * z ^ 2 - B * y ^ 2 - A * x ^ 2 := by ring
  rcases le_total z x with hzx | hxz
  · rcases le_total z y with hzy | hyz
    · exact gram_pos_aux A B C x y z hy hz hx hAy hBx hCx hCy hC hzx hzy
    · rw [e1]
      exact gram_pos_aux A C B x z y hz hy hx hAz hCx hBx hBz hB (le_trans hyz hzx) hyz
  · rcases le_total x y with hxy | hyx
    · rw [e2]
      exact gram_pos_aux C B A z y x hy hx hz hCy hBz hAz hAy (by linarith) hxz hxy
    · rw [e1]
      exact gram_pos_aux A C B x z y hz hy hx hAz hCx hBx hBz hB hyx (le_trans hyx hxz)

/-- The Gram determinant of three vectors of the plane is 0. -/
theorem gram_det_zero (u1 u2 v1 v2 w1 w2 : ℝ) :
    (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) * (w1 ^ 2 + w2 ^ 2) +
        2 * (v1 * w1 + v2 * w2) * (u1 * w1 + u2 * w2) * (u1 * v1 + u2 * v2) -
        (u1 ^ 2 + u2 ^ 2) * (v1 * w1 + v2 * w2) ^ 2 -
        (v1 ^ 2 + v2 ^ 2) * (u1 * w1 + u2 * w2) ^ 2 -
        (w1 ^ 2 + w2 ^ 2) * (u1 * v1 + u2 * v2) ^ 2 = 0 := by
  ring

/-- No three vectors `u, v, w` of the plane have all six of `|u|²`, `|v|²`, `|w|²`, `|u - v|²`,
`|u - w|²`, `|v - w|²` in `[1, 2)`. -/
theorem no_three_vectors (u1 u2 v1 v2 w1 w2 : ℝ)
    (lu : 1 ≤ u1 ^ 2 + u2 ^ 2) (lv : 1 ≤ v1 ^ 2 + v2 ^ 2) (lw : 1 ≤ w1 ^ 2 + w2 ^ 2)
    (luv : 1 ≤ (u1 - v1) ^ 2 + (u2 - v2) ^ 2) (luw : 1 ≤ (u1 - w1) ^ 2 + (u2 - w2) ^ 2)
    (lvw : 1 ≤ (v1 - w1) ^ 2 + (v2 - w2) ^ 2)
    (uu : u1 ^ 2 + u2 ^ 2 < 2) (uv : v1 ^ 2 + v2 ^ 2 < 2) (uw : w1 ^ 2 + w2 ^ 2 < 2)
    (uuv : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 < 2) (uuw : (u1 - w1) ^ 2 + (u2 - w2) ^ 2 < 2)
    (uvw : (v1 - w1) ^ 2 + (v2 - w2) ^ 2 < 2) : False := by
  have euv : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2) - 2 * (u1 * v1 + u2 * v2) := by ring
  have euw : (u1 - w1) ^ 2 + (u2 - w2) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) + (w1 ^ 2 + w2 ^ 2) - 2 * (u1 * w1 + u2 * w2) := by ring
  have evw : (v1 - w1) ^ 2 + (v2 - w2) ^ 2 =
      (v1 ^ 2 + v2 ^ 2) + (w1 ^ 2 + w2 ^ 2) - 2 * (v1 * w1 + v2 * w2) := by ring
  rw [euv] at luv uuv
  rw [euw] at luw uuw
  rw [evw] at lvw uvw
  have hpos := gram_pos (u1 ^ 2 + u2 ^ 2) (v1 ^ 2 + v2 ^ 2) (w1 ^ 2 + w2 ^ 2)
    (v1 * w1 + v2 * w2) (u1 * w1 + u2 * w2) (u1 * v1 + u2 * v2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hzero := gram_det_zero u1 u2 v1 v2 w1 w2
  linarith

/-- The squared distance in coordinates. -/
theorem dist_sq_coord (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- **Four points of the plane pairwise at distance at least 1 have diameter at least `√2`**
(classical: Bateman and Erdős 1951, `D(4) = √2`). -/
theorem sqrt_two_le_diam_of_card_four (B : Finset ℝ²) (hc : B.card = 4)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) :
    Real.sqrt 2 ≤ Metric.diam (B : Set ℝ²) := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < B.card := by
    rw [hc]
    norm_num
  obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
  have hc3 : (B.erase d).card = 3 := by
    rw [Finset.card_erase_of_mem hd, hc]
  obtain ⟨a, b, c, hab, hac, hbc, hE⟩ := Finset.card_eq_three.1 hc3
  have ha' : a ∈ B.erase d := by
    rw [hE]
    simp
  have hb' : b ∈ B.erase d := by
    rw [hE]
    simp
  have hc' : c ∈ B.erase d := by
    rw [hE]
    simp
  obtain ⟨had, ha⟩ := Finset.mem_erase.1 ha'
  obtain ⟨hbd, hb⟩ := Finset.mem_erase.1 hb'
  obtain ⟨hcd, hcB⟩ := Finset.mem_erase.1 hc'
  have key : ∀ p ∈ B, ∀ q ∈ B, p ≠ q →
      1 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ∧ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 2 := by
    intro p hp q hq hpq
    have h1 := hsep p hp q hq hpq
    have h2 : dist p q < Real.sqrt 2 := lt_of_le_of_lt (dist_le_diam B p q hp hq) hlt
    have h0 : (0 : ℝ) ≤ dist p q := dist_nonneg
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 := mul_self_lt_mul_self h0 h2
    rw [← dist_sq_coord p q]
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨l1, u1⟩ := key a ha d hd had
  obtain ⟨l2, u2⟩ := key b hb d hd hbd
  obtain ⟨l3, u3⟩ := key c hcB d hd hcd
  obtain ⟨l4, u4⟩ := key a ha b hb hab
  obtain ⟨l5, u5⟩ := key a ha c hcB hac
  obtain ⟨l6, u6⟩ := key b hb c hcB hbc
  have e4 : (a 0 - d 0 - (b 0 - d 0)) ^ 2 + (a 1 - d 1 - (b 1 - d 1)) ^ 2 =
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by ring
  have e5 : (a 0 - d 0 - (c 0 - d 0)) ^ 2 + (a 1 - d 1 - (c 1 - d 1)) ^ 2 =
      (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 := by ring
  have e6 : (b 0 - d 0 - (c 0 - d 0)) ^ 2 + (b 1 - d 1 - (c 1 - d 1)) ^ 2 =
      (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 := by ring
  exact no_three_vectors (a 0 - d 0) (a 1 - d 1) (b 0 - d 0) (b 1 - d 1) (c 0 - d 0) (c 1 - d 1)
    l1 l2 l3 (by rw [e4]; exact l4) (by rw [e5]; exact l5) (by rw [e6]; exact l6) u1 u2 u3
    (by rw [e4]; exact u4) (by rw [e5]; exact u5) (by rw [e6]; exact u6)

/-- **A 4-point set of minimum distance exactly 1 and diameter at most `√2` is an optimal
4-set.** -/
theorem isOptimal_of_card_four {A : Finset ℝ²} (hc : A.card = 4) (hm : Erdos99.HasMinDist1 A)
    (hD : Metric.diam (A : Set ℝ²) ≤ Real.sqrt 2) : IsOptimal 4 A := by
  rw [isOptimal_iff]
  exact ⟨hc, hm, fun B hB1 hB2 =>
    le_trans hD (sqrt_two_le_diam_of_card_four B hB1 hB2.1)⟩

end Erdos99Lean
