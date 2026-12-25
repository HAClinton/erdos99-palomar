module

public import Erdos99Lean.RigidPiece
public import SkeletonChain.SkeletonMain

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 14: the Factory's pointwise stress in our definitions (`SCOPE_PC:PC-B⁺`)

Workspace file `data/erdos-99/lean/Erdos99Lean/PCBPlus.lean` (stage 3, push 14, 2026-12-05).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

No new mathematics is claimed here. The stress theorem and the locking theorem are the Factory Droid
team's (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0):
`E99.SkeletonMain.hasPointwiseStress_of_isContactMinimal` and `E99.SkeletonMain.firstOrder_locking`
(`SkeletonChain/SkeletonMain.lean`, their experiment E-27; the proofs are their E-39's
`E99.PointwiseStress.hasPointwiseStress` and `isFlex_of_admissible`, on N. Stewart's theorem
`secondOrder_extension`, copied by them from his Erdos-99-Partial, Apache-2.0, per their `NOTICE`).
The five modules of their batch 4 are vendored unchanged in `data/erdos-99/lean/vendor/factory/`
with their LICENSE and NOTICE. The bridge between their `IsContactMinimal` and our
`IsLexMinimalOptimum` is push 1's `isLexMinimalOptimum_iff_isContactMinimal` (`Bridge.lean`). The
strict alternative for one piece is, in prose and with a strict stress as a hypothesis, the
Factory's E-14 Remark 12 (their `logs/E-14.md` line 154: with a stress positive on all diametral
pairs no cut motion shortens a diametral pair at first order); for an oriented track their E-14
Lemma 4 (line 82) is an exact move and says more. The velocity of one piece (`pieceVel`) and the
one-rigid-piece lemma are push 13's (`RigidPiece.lean`; referees sk51, sk52). What is ours: the
definitions `IsStress`, `IsProperStress`, `IsStrictStress`, the statements below in our vocabulary
and their short proofs.

## A correction to `RigidPiece.lean` (frozen)

The header of `RigidPiece.lean` names `CAPS:C8 translation cone` among the registry rows it covers.
That line is wrong (referee sk54, log LH2R in `data/erdos-99/lean/HINGE2.md`): a cap of C8 holds
rattlers only, so no unit pair leaves it, and hypothesis (c) of `IsMinimalOptimum.rigidPiece_translate`
is false there for every translation. The theorem says nothing about C8. `RigidPiece.lean` is not
edited (the registry cites its hash); this header records the correction.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `SCOPE_PC:PC-B⁺` (OPEN in our registry; the Factory's theorem): for lex-minimal optima with
  `3 ≤ n`, in the row's own words (`IsLexMinimalOptimum.diam_pair_loaded`) and in the stronger form
  of one stress positive on every unit pair and every diametral pair
  (`IsLexMinimalOptimum.exists_isStrictStress`). The row has no size bound; for `n ≤ 2` this file
  says nothing. The form for minimal optima that are not lex-minimal does not follow and is not
  here.
* `SCOPE_PC:HSR: the one-rigid-piece lemma` and `SCOPE_PC:HRR: sk51's minimal-optimum form`: not
  re-proved; `IsLexMinimalOptimum.rigidPiece_strict` and `IsLexMinimalOptimum.hinge_pm_strict` are
  their strict forms for lex-minimal optima with `3 ≤ n`, which the rows do not state.

## Definitions, in plain words

A weight is a real function of two points of the plane; only its values on pairs of points of `A`
are used.

* `IsStress A ω μ`: an equilibrium stress of `A` in pointwise form. On the pairs of points of `A`:
  `ω ≥ 0` and `μ ≥ 0`; both are symmetric; `ω` is zero off the pairs at distance 1 and `μ` is zero
  off the pairs at distance `diam A`; and at every point `x` of `A` the forces balance,
  `∑ y ∈ A, ω x y • (x - y) = ∑ y ∈ A, μ x y • (x - y)`. This is (EQ) of `g2/G2.md` §1 with
  `ω` on the unit pairs and `μ` on the diametral pairs, each unordered pair written as a symmetric
  function.
* `IsProperStress A ω μ`: a proper stress in the sense of `g2/G2.md` §1: a stress with `μ ≠ 0`
  (`μ x y ≠ 0` for some `x, y` in `A`).
* `IsStrictStress A ω μ`: a stress with `ω > 0` on every unit pair of `A` and `μ > 0` on every
  diametral pair of `A`.
* `onPairs A f`: the weight `f` cut down to the pairs of points of `A` (zero elsewhere).

## Theorems, in plain words

The bridge (goal 1 (a)):

* `IsLexMinimalOptimum.hasPointwiseStress`: **a lex-minimal optimum with `3 ≤ n` has the Factory's
  `E99.Skeleton.HasPointwiseStress`.** The hypothesis of their theorem is
  `E99.ContactMinimal.IsContactMinimal n A`, the constant that push 1 bridged (one definition in
  the vendored chain, `SkeletonChain/ContactMinimal.lean` line 64; the statement here type-checks
  with the name written in full).

Stresses in our words (goal 1 (b)):

* `onPairs_of_mem`, `onPairs_of_not`: the values of `onPairs`.
* `exists_isStrictStress_of_hasPointwiseStress`, `hasPointwiseStress_of_isStrictStress`,
  `hasPointwiseStress_iff`: the Factory's `HasPointwiseStress A` holds if and only if `A` has a
  strict stress in our sense. Their weights carry their conditions on all pairs of the plane and
  ours only on pairs of `A`; cutting a weight down to `A` (`onPairs`) passes from ours to theirs.
* `IsLexMinimalOptimum.exists_isStrictStress`: a lex-minimal optimum with `3 ≤ n` has one stress
  with `ω > 0` on every unit pair and `μ > 0` on every diametral pair.
* `IsStrictStress.loads`: a strict stress is a proper stress as soon as `A` has a diametral pair
  `x, y`, and it has `μ x y > 0`.
* `IsLexMinimalOptimum.diam_pair_loaded` (**`SCOPE_PC:PC-B⁺`**): in a lex-minimal optimum with
  `3 ≤ n`, every diametral pair `x, y` is loaded by some proper stress: there is a proper stress
  `(ω, μ)` of `A` with `μ x y > 0`.

Locking and one rigid piece (goal 1 (c)):

* `IsLexMinimalOptimum.firstOrder_locking`: the Factory's `firstOrder_locking` in our words. In a
  lex-minimal optimum with `3 ≤ n`, a velocity field with `⟨p - q, v p - v q⟩ ≥ 0` on every unit
  pair and `≤ 0` on every diametral pair has all these products equal to 0.
* `pieceVel_inner_mem_mem`, `pieceVel_inner_mem_not`, `pieceVel_inner_not_mem`,
  `pieceVel_inner_not_not`: the product `⟨x - y, v x - v y⟩` for push 13's `v = pieceVel S β ω c`:
  0 for a pair inside `S` or outside `S`, and `⟨x - y, β + ω J(x - c)⟩` for `x ∈ S`, `y ∉ S`.
* `IsLexMinimalOptimum.rigidPiece_strict` (**the strict alternative for one rigid piece**): in a
  lex-minimal optimum `A` with `3 ≤ n`, let `S ⊆ A` move with the velocity `β + ω J(x - c)` and the
  rest stay still, and let no crossing unit pair `p ∈ S`, `q ∉ S` be shortened to first order. Then
  either some crossing diametral pair `t ∈ S`, `t' ∉ S` has `⟨t - t', β + ω J(t - c)⟩ > 0`, or the
  product is 0 on every crossing diametral pair and on every crossing unit pair. Neither (a) nor
  (c) of the one-rigid-piece lemma is asked.
* `IsLexMinimalOptimum.hinge_pm_strict` (**the strict hinge**): in a lex-minimal optimum with
  `3 ≤ n`, let every unit pair leaving `H ⊆ A` be `u` or `-u`. Then either every crossing
  diametral pair `t ∈ H`, `t' ∉ H` has `⟨t - t', J u⟩ = 0` (it is parallel to `u`), or some
  crossing diametral pair has `⟨t - t', J u⟩ > 0` and some has `< 0`. No rung is asked: with no
  crossing diametral pair the first case holds.

Non-vacuity of the class:

* `exists_isLexMinimalOptimum_iff`: a lex-minimal optimum of size `n` exists if and only if a
  triangle-free optimal `n`-set exists. So the hypotheses of this file are met at `n` exactly when
  the conclusion of Erdős 99 fails at `n`; our Lean has no such set with `3 ≤ n`
  (`PCBPlusExamples.lean` and the report `data/erdos-99/lean/PCB.md` §4).

## Proofs

The bridge is one substitution of push 1's equivalence into the Factory's theorem. A strict stress
of theirs is one of ours by forgetting the conditions off `A`; one of ours becomes one of theirs
after `onPairs`. For one piece, the field `v = pieceVel S β ω c` has product 0 on pairs inside and
outside `S`; if no crossing diametral pair has a positive product, `v` meets both hypotheses of
locking, so every product is 0. The strict hinge is the strict alternative for the two translations
`J u` and `-J u`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private. Names of the Factory
are always written in full; nothing of theirs is opened.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. The bridge: the Factory's pointwise stress for a lex-minimal optimum -/

/-- **A lex-minimal optimum with at least three points has the Factory's pointwise strict
stress** (`E99.SkeletonMain.hasPointwiseStress_of_isContactMinimal`, through push 1's bridge). -/
theorem IsLexMinimalOptimum.hasPointwiseStress {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) : E99.Skeleton.HasPointwiseStress A :=
  E99.SkeletonMain.hasPointwiseStress_of_isContactMinimal
    (n := n) (A := A) ((isLexMinimalOptimum_iff_isContactMinimal n A).1 hA :
      E99.ContactMinimal.IsContactMinimal n A) hn

/- ### 2. Stresses in our words -/

/-- An equilibrium stress of `A` in pointwise form (`g2/G2.md` §1, (EQ)): weights `ω` on the unit
pairs and `μ` on the diametral pairs, both non-negative and symmetric, in equilibrium at every
point of `A`. Only the values on pairs of points of `A` are constrained. -/
def IsStress (A : Finset ℝ²) (ω μ : ℝ² → ℝ² → ℝ) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, 0 ≤ ω x y) ∧ (∀ x ∈ A, ∀ y ∈ A, 0 ≤ μ x y) ∧
  (∀ x ∈ A, ∀ y ∈ A, ω x y = ω y x) ∧ (∀ x ∈ A, ∀ y ∈ A, μ x y = μ y x) ∧
  (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1 → ω x y = 0) ∧
  (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ Metric.diam (A : Set ℝ²) → μ x y = 0) ∧
  ∀ x ∈ A, ∑ y ∈ A, ω x y • (x - y) = ∑ y ∈ A, μ x y • (x - y)

/-- A proper stress of `A` (`g2/G2.md` §1): a stress with `μ ≠ 0`. -/
def IsProperStress (A : Finset ℝ²) (ω μ : ℝ² → ℝ² → ℝ) : Prop :=
  IsStress A ω μ ∧ ∃ x ∈ A, ∃ y ∈ A, μ x y ≠ 0

/-- A strict stress of `A`: a stress with `ω > 0` on every unit pair and `μ > 0` on every diametral
pair of `A`. -/
def IsStrictStress (A : Finset ℝ²) (ω μ : ℝ² → ℝ² → ℝ) : Prop :=
  IsStress A ω μ ∧ (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 < ω x y) ∧
    ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → 0 < μ x y

/-- A weight cut down to the pairs of points of `A`. -/
noncomputable def onPairs (A : Finset ℝ²) (f : ℝ² → ℝ² → ℝ) (x y : ℝ²) : ℝ :=
  if x ∈ A ∧ y ∈ A then f x y else 0

theorem onPairs_of_mem {A : Finset ℝ²} {f : ℝ² → ℝ² → ℝ} {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ A) :
    onPairs A f x y = f x y := if_pos ⟨hx, hy⟩

theorem onPairs_of_not {A : Finset ℝ²} {f : ℝ² → ℝ² → ℝ} {x y : ℝ²} (h : ¬ (x ∈ A ∧ y ∈ A)) :
    onPairs A f x y = 0 := if_neg h

/-- The Factory's pointwise strict stress is a strict stress in our sense (forget the conditions
off `A`). -/
theorem exists_isStrictStress_of_hasPointwiseStress {A : Finset ℝ²}
    (h : E99.Skeleton.HasPointwiseStress A) : ∃ ω μ : ℝ² → ℝ² → ℝ, IsStrictStress A ω μ := by
  obtain ⟨lam, mu, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨lam, mu, ⟨fun x _ y _ => h1 x y, fun x _ y _ => h2 x y, fun x _ y _ => h3 x y,
    fun x _ y _ => h4 x y, fun x _ y _ => h5 x y, fun x _ y _ => h6 x y, h9⟩, h7, h8⟩

/-- A strict stress in our sense gives the Factory's pointwise strict stress (cut the weights down
to the pairs of `A`). -/
theorem hasPointwiseStress_of_isStrictStress {A : Finset ℝ²} {ω μ : ℝ² → ℝ² → ℝ}
    (h : IsStrictStress A ω μ) : E99.Skeleton.HasPointwiseStress A := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h9⟩, h7, h8⟩ := h
  refine ⟨onPairs A ω, onPairs A μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2]
      exact h1 x hxy.1 y hxy.2
    · rw [onPairs_of_not hxy]
  · intro x y
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2]
      exact h2 x hxy.1 y hxy.2
    · rw [onPairs_of_not hxy]
  · intro x y
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2, onPairs_of_mem hxy.2 hxy.1]
      exact h3 x hxy.1 y hxy.2
    · rw [onPairs_of_not hxy, onPairs_of_not (x := y) (y := x) (fun hyx => hxy ⟨hyx.2, hyx.1⟩)]
  · intro x y
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2, onPairs_of_mem hxy.2 hxy.1]
      exact h4 x hxy.1 y hxy.2
    · rw [onPairs_of_not hxy, onPairs_of_not (x := y) (y := x) (fun hyx => hxy ⟨hyx.2, hyx.1⟩)]
  · intro x y hd
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2]
      exact h5 x hxy.1 y hxy.2 hd
    · exact onPairs_of_not hxy
  · intro x y hd
    by_cases hxy : x ∈ A ∧ y ∈ A
    · rw [onPairs_of_mem hxy.1 hxy.2]
      exact h6 x hxy.1 y hxy.2 hd
    · exact onPairs_of_not hxy
  · intro x hx y hy hd
    rw [onPairs_of_mem hx hy]
    exact h7 x hx y hy hd
  · intro x hx y hy hd
    rw [onPairs_of_mem hx hy]
    exact h8 x hx y hy hd
  · intro x hx
    have e1 : ∑ y ∈ A, onPairs A ω x y • (x - y) = ∑ y ∈ A, ω x y • (x - y) :=
      Finset.sum_congr rfl (fun y hy => by rw [onPairs_of_mem hx hy])
    have e2 : ∑ y ∈ A, onPairs A μ x y • (x - y) = ∑ y ∈ A, μ x y • (x - y) :=
      Finset.sum_congr rfl (fun y hy => by rw [onPairs_of_mem hx hy])
    rw [e1, e2]
    exact h9 x hx

/-- The Factory's `HasPointwiseStress A` says exactly: `A` has a strict stress in our sense. -/
theorem hasPointwiseStress_iff (A : Finset ℝ²) :
    E99.Skeleton.HasPointwiseStress A ↔ ∃ ω μ : ℝ² → ℝ² → ℝ, IsStrictStress A ω μ :=
  ⟨exists_isStrictStress_of_hasPointwiseStress,
    fun ⟨_, _, h⟩ => hasPointwiseStress_of_isStrictStress h⟩

/-- **A lex-minimal optimum with at least three points has a strict stress**: one equilibrium
stress with `ω > 0` on every unit pair and `μ > 0` on every diametral pair. -/
theorem IsLexMinimalOptimum.exists_isStrictStress {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) : ∃ ω μ : ℝ² → ℝ² → ℝ, IsStrictStress A ω μ :=
  exists_isStrictStress_of_hasPointwiseStress (hA.hasPointwiseStress hn)

/-- A strict stress loads every diametral pair, and is then a proper stress. -/
theorem IsStrictStress.loads {A : Finset ℝ²} {ω μ : ℝ² → ℝ² → ℝ} (h : IsStrictStress A ω μ)
    {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ A) (hd : dist x y = Metric.diam (A : Set ℝ²)) :
    IsProperStress A ω μ ∧ 0 < μ x y :=
  ⟨⟨h.1, x, hx, y, hy, (h.2.2 x hx y hy hd).ne'⟩, h.2.2 x hx y hy hd⟩

/-- **`SCOPE_PC:PC-B⁺` for lex-minimal optima with at least three points.** Every diametral pair
is loaded by some proper stress: for all `x, y` in `A` at distance `diam A` there is a proper
stress `(ω, μ)` of `A` with `μ x y > 0`. (One stress serves every pair:
`IsLexMinimalOptimum.exists_isStrictStress`.) -/
theorem IsLexMinimalOptimum.diam_pair_loaded {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      ∃ ω μ : ℝ² → ℝ² → ℝ, IsProperStress A ω μ ∧ 0 < μ x y := by
  obtain ⟨ω, μ, h⟩ := hA.exists_isStrictStress hn
  intro x hx y hy hd
  exact ⟨ω, μ, h.loads hx hy hd⟩

/- ### 3. First-order locking, and the strict alternative for one rigid piece -/

/-- **First-order locking for a lex-minimal optimum with at least three points** (the Factory's
`E99.SkeletonMain.firstOrder_locking`, through push 1's bridge, with their `IsFlex` written out): a
velocity field with products `≥ 0` on the unit pairs and `≤ 0` on the diametral pairs has all
these products equal to 0. -/
theorem IsLexMinimalOptimum.firstOrder_locking {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (v : ℝ² → ℝ²)
    (hU : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q))
    (hT : ∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set ℝ²) →
      inner ℝ (p - q) (v p - v q) ≤ 0) :
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → inner ℝ (p - q) (v p - v q) = 0) ∧
    ∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set ℝ²) →
      inner ℝ (p - q) (v p - v q) = 0 :=
  E99.SkeletonMain.firstOrder_locking
    ((isLexMinimalOptimum_iff_isContactMinimal n A).1 hA) hn hU hT

theorem pieceVel_inner_mem_mem {S : Finset ℝ²} {β : ℝ²} {ω : ℝ} {c x y : ℝ²} (hx : x ∈ S)
    (hy : y ∈ S) : inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) = 0 := by
  rw [pieceVel_sub_of_mem hx hy, inner_smul_right, inner_rot90_self, mul_zero]

theorem pieceVel_inner_mem_not {S : Finset ℝ²} {β : ℝ²} {ω : ℝ} {c x y : ℝ²} (hx : x ∈ S)
    (hy : y ∉ S) : inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) =
      inner ℝ (x - y) (β + ω • rot90 (x - c)) := by
  rw [pieceVel_of_mem hx, pieceVel_of_not_mem hy, sub_zero]

theorem pieceVel_inner_not_mem {S : Finset ℝ²} {β : ℝ²} {ω : ℝ} {c x y : ℝ²} (hx : x ∉ S)
    (hy : y ∈ S) : inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) =
      inner ℝ (y - x) (β + ω • rot90 (y - c)) := by
  rw [pieceVel_of_not_mem hx, pieceVel_of_mem hy, zero_sub, inner_neg_right, ← neg_sub y x,
    inner_neg_left, neg_neg]

theorem pieceVel_inner_not_not {S : Finset ℝ²} {β : ℝ²} {ω : ℝ} {c x y : ℝ²} (hx : x ∉ S)
    (hy : y ∉ S) : inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) = 0 := by
  rw [pieceVel_of_not_mem hx, pieceVel_of_not_mem hy, sub_self, inner_zero_right]

/-- **The strict alternative for one rigid piece** (lex-minimal optima with at least three points;
the Factory's E-14 Remark 12 in prose, with their strict stress now a theorem). Let `S ⊆ A` move
with the velocity `β + ω J(x - c)` and the rest stay still. If no crossing unit pair `p ∈ S`,
`q ∉ S` is shortened to first order, then either some crossing diametral pair `t ∈ S`, `t' ∉ S` is
lengthened to first order (`⟨t - t', β + ω J(t - c)⟩ > 0`), or the product is 0 on every crossing
diametral pair and on every crossing unit pair. -/
theorem IsLexMinimalOptimum.rigidPiece_strict {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {S : Finset ℝ²} (hSA : S ⊆ A) (β : ℝ²) (ω : ℝ)
    (c : ℝ²)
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
    obtain ⟨hU0, hT0⟩ := hA.firstOrder_locking hn (pieceVel S β ω c) hU hT
    constructor
    · intro t ht t' ht' ht'S hd
      rw [← pieceVel_inner_mem_not (β := β) (ω := ω) (c := c) ht ht'S]
      exact hT0 t (hSA ht) t' ht' hd
    · intro p hp q hq hqS hd
      rw [← pieceVel_inner_mem_not (β := β) (ω := ω) (c := c) hp hqS]
      exact hU0 p (hSA hp) q hq hd

/-- **The strict hinge** (lex-minimal optima with at least three points). Let every unit pair
leaving `H ⊆ A` be `u` or `-u`. Then either every crossing diametral pair is parallel to `u`
(`⟨t - t', J u⟩ = 0`), or crossing diametral pairs lie strictly on both sides of the line `ℝu`. -/
theorem IsLexMinimalOptimum.hinge_pm_strict {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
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
  rcases hA.rigidPiece_strict hn hHA ((1 : ℝ) • rot90 u) 0 0 (hperp 1) with h1 | h1
  · rcases hA.rigidPiece_strict hn hHA ((-1 : ℝ) • rot90 u) 0 0 (hperp (-1)) with h2 | h2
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

/- ### 4. When the class is non-empty -/

/-- A lex-minimal optimum of size `n` exists exactly when a triangle-free optimal `n`-set
exists. -/
theorem exists_isLexMinimalOptimum_iff (n : ℕ) :
    (∃ A : Finset ℝ², IsLexMinimalOptimum n A) ↔
      ∃ A : Finset ℝ², IsOptimal n A ∧ TriangleFree A :=
  ⟨fun ⟨A, h⟩ => ⟨A, h.1.1, h.1.2.1⟩, exists_isLexMinimalOptimum n⟩

end Erdos99Lean
