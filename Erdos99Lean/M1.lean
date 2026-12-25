module

public import Erdos99Lean.Counts

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the sub-patch count (`MANTLE:M1`) for lex-minimal optima

Workspace file `data/erdos-99/lean/Erdos99Lean/M1.lean` (stage 3, first push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The proof of `sub_patch_count_of_isPinned` localises the Factory Droid chain's proof of
`E99.Skeleton.skeleton_pinnedCount` (`SkeletonChain/SkeletonEHyp.lean`, lines 1291 to 1358;
`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0, vendored unchanged in
`data/erdos-99/lean/vendor/factory/`). Their theorem is the case where S is the set of all
non-diametral core points. Here S is any non-empty set of such points, as in the prose proof of
`MANTLE:M1` (the map R_S). Theorems of theirs used and not re-proved:
`E99.Skeleton.pinned_locking` (a velocity field that vanishes at the diametral points and is
non-negative on every unit pair vanishes on the core; used in `IsLexMinimalOptimum.isPinned`),
`E99.Skeleton.edgeFunSym`, `E99.Skeleton.edgeFunSym_mk`, `E99.StrictStress.exists_extension`,
`E99.StrictStress.stiemke_pointwise`, `E99.StrictStress.finrank_add_one_le_of_relation`,
`E99.StrictStress.finrank_fun_plane`. rathmango (`rathmango/erdos-103`, tag `flagship-v1.0.0`,
`pinned_interior_maxwell_bound`) has the count for every S under the hypothesis h(n) < ∞, in
another Lean version; nothing of it is used here.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `MANTLE:M1` (CONFIRMED, MR, sk10), parts (a) and (b), **for lex-minimal optima**. The row is
  stated for every optimal set in normal form and a component K of the unit graph on its core;
  for a lex-minimal optimum the core is connected (`unitGraph_core_connected`), so K is the whole
  core. The row's own class (every set in normal form) is in `NF.lean`. Parts (c) and (d) are
  NOT in Lean.

## Definitions, in plain words

* `IsPinned A`: the pinned-locking property. Every velocity field `v` on the plane that is zero
  at every diametral point of `A` and has `⟨p - q, v p - v q⟩ ≥ 0` on every unit pair `p, q` of
  `A` is zero at every core point of `A`. (This is what the prose proof of `MANTLE:M1` derives
  from (NF), connectedness and `G2:Lemma 13 (a)–(c)` part (a) before it counts.)

## Theorems, in plain words

In every theorem `S` is a non-empty set of core points of `A` none of which is diametral.
e(S) is the number of unordered unit pairs of `A` with both ends in `S`
(`(edgesWithin A S).card`), ∂(S) the number with exactly one end in `S`
(`(edgesLeaving A S).card`), and `unitDegree A p` the number of unit neighbours of `p` in `A`.
These are the counts of `g2/MANTLE.md` §M1; they are defined in `Counts.lean`.

* `IsLexMinimalOptimum.isPinned`: a lex-minimal optimum has the pinned-locking property (the
  Factory's `pinned_locking`, in our vocabulary).
* `sub_patch_count_of_isPinned`: the counting step alone. If `A` has the pinned-locking property,
  then `e(S) + ∂(S) ≥ 2|S| + 1`.
* `degree_of_count`, `cyclomatic_of_count`: arithmetic, for any finite sets `S ⊆ A`: if
  `e(S) + ∂(S) ≥ 2|S| + 1` then `Σ_{v ∈ S} deg v ≥ e(S) + 2|S| + 1`, and
  `Σ_{v ∈ S} (deg v - 3) ≥ e(S) - |S| + 1` in the integers.

For a lex-minimal optimum `A`:

* `sub_patch_count`: **`MANTLE:M1` (a).** `e(S) + ∂(S) ≥ 2|S| + 1`.
* `sub_patch_count_ordered`: the same with ordered pairs: (number of ordered unit pairs inside
  `S`) `+ 2 ·` (number of ordered unit pairs from `S` to its complement) `≥ 4|S| + 2`.
* `sub_patch_count_degree`: the second equivalent form in (a): `Σ_{v ∈ S} deg v ≥ e(S) + 2|S| + 1`,
  that is, `Σ_{v ∈ S} (deg v - 2) ≥ e(S) + 1`.
* `sub_patch_count_boundary`: the first equivalent form in (a): `Σ_{v ∈ S} deg v + ∂(S) ≥ 4|S| + 2`,
  that is, `Σ_{v ∈ S} (4 - deg v) ≤ ∂(S) - 2`.
* `sub_patch_count_cyclomatic`: **`MANTLE:M1` (b).** `Σ_{v ∈ S} (deg v - 3) ≥ e(S) - |S| + 1`, as an
  inequality between integers. The row assumes that the graph (S, unit pairs inside S) is
  connected and calls the right-hand side its cyclomatic number r(S). The inequality itself needs
  no connectedness, so none is assumed here, and r(S) is not defined here.

Dialect: the site checker's (`context/checker-rules.md`); the Factory import comes through
`Bridge.lean` (stage 3 is private).
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- The pinned-locking property of a finite set `A`: a velocity field that is zero at every
diametral point and non-negative on every unit pair is zero at every core point. -/
def IsPinned (A : Finset ℝ²) : Prop :=
  ∀ v : ℝ² → ℝ², (∀ p ∈ diamPoints A, v p = 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q)) →
    ∀ x ∈ core A, v x = 0

/-- A lex-minimal optimum has the pinned-locking property (the Factory's `pinned_locking`). -/
theorem IsLexMinimalOptimum.isPinned {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    IsPinned A := by
  have hc : E99.ContactMinimal.IsContactMinimal n A :=
    (isLexMinimalOptimum_iff_isContactMinimal n A).1 hA
  intro v hH hunit x hx
  rw [core_eq_skeleton] at hx
  exact E99.Skeleton.pinned_locking hc v
    (fun p hp q hq hpq => hH p ((mem_diamPoints A p).2 ⟨hp, q, hq, hpq⟩)) hunit x hx

/-- **The counting step of `MANTLE:M1` (a).** If `A` has the pinned-locking property and `S` is a
non-empty set of non-diametral core points of `A`, then `e(S) + ∂(S) ≥ 2|S| + 1`. -/
theorem sub_patch_count_of_isPinned {A : Finset ℝ²} (hA : IsPinned A) (S : Finset ℝ²)
    (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card := by
  rw [← card_edgesMeeting]
  -- velocities on `S`, extended by zero
  obtain ⟨L, hL1, hL0⟩ := E99.StrictStress.exists_extension (ι := S) (M := ℝ²) S id
  -- the rows: the unit pairs with an end in `S`
  have hrow : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → (p ∈ S ∨ q ∈ S) →
      s(p, q) ∈ edgesMeeting A S :=
    fun p hp q hq hpq hor => (mk_mem_edgesMeeting A S p q).2 ⟨⟨hp, hq, hpq⟩, hor⟩
  -- pinned locking for the velocities on `S`
  have hlock : ∀ u : S → ℝ²,
      (∀ e ∈ edgesMeeting A S, 0 ≤ (E99.Skeleton.edgeFunSym e).comp L u) → u = 0 := by
    intro u hu
    have h0 : ∀ x ∈ core A, L u x = 0 := by
      refine hA (L u) (fun p hp => hL0 u p (fun h => hST p h hp)) (fun p hp q hq hpq => ?_)
      by_cases hor : p ∈ S ∨ q ∈ S
      · have h := hu _ (hrow p hp q hq hpq hor)
        rw [LinearMap.comp_apply, E99.Skeleton.edgeFunSym_mk] at h
        exact h
      · have hp' : p ∉ S := fun h => hor (Or.inl h)
        have hq' : q ∉ S := fun h => hor (Or.inr h)
        rw [hL0 u p hp', hL0 u q hq', sub_self, inner_zero_right]
    funext i
    have h := h0 i.1 (hSC i.2)
    rw [hL1 u i.1 i.2] at h
    exact h
  -- a strictly positive relation between the rows
  obtain ⟨μ, hμpos, hμsum⟩ := E99.StrictStress.stiemke_pointwise (edgesMeeting A S)
    (fun e => (E99.Skeleton.edgeFunSym e).comp L)
    (fun u hu e _ => by rw [hlock u hu, map_zero])
  -- one row
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hx₀A, y₀, hy₀, hxy₀⟩ := (mem_core A x₀).1 (hSC hx₀)
  have he₀ : s(x₀, y₀) ∈ edgesMeeting A S := hrow x₀ hx₀A y₀ hy₀ hxy₀ (Or.inl hx₀)
  have hcount := E99.StrictStress.finrank_add_one_le_of_relation (edgesMeeting A S)
    (fun e => (E99.Skeleton.edgeFunSym e).comp L) μ
    (0 : (S → ℝ²) →ₗ[ℝ] (Fin 0 → ℝ))
    (fun u hu _ => hlock u fun e he => (hu e he).ge) he₀ (hμpos _ he₀).ne' hμsum
  rw [E99.StrictStress.finrank_fun_plane, Module.finrank_fin_fun, Nat.card_eq_fintype_card,
    Fintype.card_coe] at hcount
  omega

/-- Arithmetic: from `e(S) + ∂(S) ≥ 2|S| + 1` to `Σ_{v ∈ S} deg v ≥ e(S) + 2|S| + 1`. -/
theorem degree_of_count (A S : Finset ℝ²) (hS : S ⊆ A)
    (h : 2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card) :
    (edgesWithin A S).card + 2 * S.card + 1 ≤ ∑ p ∈ S, unitDegree A p := by
  rw [sum_unitDegree A S hS]
  omega

/-- Arithmetic: from `e(S) + ∂(S) ≥ 2|S| + 1` to `Σ_{v ∈ S} (deg v - 3) ≥ e(S) - |S| + 1`. -/
theorem cyclomatic_of_count (A S : Finset ℝ²) (hS : S ⊆ A)
    (h : 2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card) :
    ((edgesWithin A S).card : ℤ) - (S.card : ℤ) + 1 ≤ ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) := by
  have h1 := degree_of_count A S hS h
  have h2 : ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) =
      ((∑ p ∈ S, unitDegree A p : ℕ) : ℤ) - 3 * (S.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  have h3 : (((edgesWithin A S).card + 2 * S.card + 1 : ℕ) : ℤ) ≤
      ((∑ p ∈ S, unitDegree A p : ℕ) : ℤ) := Int.ofNat_le.2 h1
  rw [h2]
  push_cast at h3 ⊢
  linarith

/-- **`MANTLE:M1` (a), for lex-minimal optima.** If `S` is a non-empty set of non-diametral core
points of a lex-minimal optimum `A`, then `e(S) + ∂(S) ≥ 2|S| + 1`: the unit pairs inside `S`
and the unit pairs with exactly one end in `S` number at least `2|S| + 1` together. -/
theorem sub_patch_count {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) (S : Finset ℝ²)
    (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card :=
  sub_patch_count_of_isPinned hA.isPinned S hne hSC hST

/-- `MANTLE:M1` (a) with ordered pairs: the ordered unit pairs inside `S`, plus twice the ordered
unit pairs from `S` to its complement, number at least `4|S| + 2`. -/
theorem sub_patch_count_ordered {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    4 * S.card + 2 ≤ (pairsWithin A S).card + 2 * (pairsLeaving A S).card := by
  have h := sub_patch_count hA S hne hSC hST
  rw [card_pairsWithin, card_pairsLeaving]
  omega

/-- `MANTLE:M1` (a), second equivalent form: `Σ_{v ∈ S} deg v ≥ e(S) + 2|S| + 1`. -/
theorem sub_patch_count_degree {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    (edgesWithin A S).card + 2 * S.card + 1 ≤ ∑ p ∈ S, unitDegree A p :=
  degree_of_count A S (fun _ hp => core_subset A (hSC hp)) (sub_patch_count hA S hne hSC hST)

/-- `MANTLE:M1` (a), first equivalent form: `Σ_{v ∈ S} deg v + ∂(S) ≥ 4|S| + 2`. -/
theorem sub_patch_count_boundary {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    4 * S.card + 2 ≤ ∑ p ∈ S, unitDegree A p + (edgesLeaving A S).card := by
  have h := sub_patch_count hA S hne hSC hST
  rw [sum_unitDegree A S (fun _ hp => core_subset A (hSC hp))]
  omega

/-- **`MANTLE:M1` (b), for lex-minimal optima.** `Σ_{v ∈ S} (deg v - 3) ≥ e(S) - |S| + 1`, in the
integers. For connected `S` the right-hand side is the cyclomatic number of the unit graph on
`S`; the inequality holds for every `S`. -/
theorem sub_patch_count_cyclomatic {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    ((edgesWithin A S).card : ℤ) - (S.card : ℤ) + 1 ≤ ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) :=
  cyclomatic_of_count A S (fun _ hp => core_subset A (hSC hp)) (sub_patch_count hA S hne hSC hST)

end Erdos99Lean
