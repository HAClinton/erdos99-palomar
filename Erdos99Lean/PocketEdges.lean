module

public import Erdos99Lean.Pockets

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3, push 9: the pockets with the hull side given as an edge of `conv T`

Workspace file `data/erdos-99/lean/Erdos99Lean/PocketEdges.lean` (stage 3, ninth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses, and does not re-prove, theorems of the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0; their `NOTICE` credits N. Stewart's
Erdos-99-Partial, Apache-2.0), vendored unchanged in `data/erdos-99/lean/vendor/factory/`: the definitions
`Erdos99.IsCcwHullSide`, `Erdos99.det2`, `Erdos99.toC`, `Erdos99.cVerts`, `Erdos99.cSides` and
`EstablishedExternalResults.bdryEdges`, and through `Pockets.lean` the Factory theorems its header lists. What is ours: the
predicate `IsEdgeT`, the target `PocketSidesUnit`, and the statements below (restatements of push 8's
`IsNormalForm.pocket_spec` and `IsLexMinimalOptimum.pocket_spec`).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

None new: `BAYS:B1` and `FAMILIES:FD4` (in part) are push 8's (`Pockets.lean`, log LPR). This file restates the pocket
theorems with the hull side given as an edge of `conv T` (review sk43, advice 2), so later pushes need not pass through
`IsNormalForm.isCcwHullSide_core_iff` each time.

## Words

* `T = diamPoints A`, `C = core A`. `IsEdgeT A v w`: `v` and `w` are distinct diametral points and every diametral point
  lies on the closed left of the line from `v` to `w` (`det2 (w - v) (y - v) ≥ 0`): `v → w` is an edge of the polygon
  `conv T`, directed counterclockwise. In normal form with `T ⊆ C` every diametral point is a hull vertex
  (`IsNormalForm.hullVertices_core_eq`), so no diametral point lies strictly between `v` and `w`
  (`IsNormalForm.edgeT_not_mem_openSegment`): `v` and `w` are consecutive corners of `conv T`.
* `PocketSidesUnit A v w` (a target, not proved here; `BAYS:B3′`'s pocket-sides clause, for the next push): every boundary
  edge of the pocket of `v → w` in `G′`, other than `s(v, w)` itself, is a unit pair of core points.

## Theorems, in plain words

* `IsNormalForm.isCcwHullSide_core_iff_edgeT`, `IsLexMinimalOptimum.isCcwHullSide_core_iff_edgeT`: **a hull side of the
  core is exactly an edge of `conv T`** (in normal form with `T ⊆ C`; for every lex-minimal optimum).
* `IsNormalForm.edgeT_not_mem_openSegment`: no core point (in particular no diametral point) lies strictly between the
  ends of an edge of `conv T`.
* `IsNormalForm.pocket_spec_T`, `IsLexMinimalOptimum.pocket_spec_T`: **push 8's pocket theorem with the hull side given
  as an edge of `conv T`, and the sides of the pocket's polygon read as unit pairs or edges of `conv T`.** The pocket of
  an edge `v → w` of `conv T` longer than 1 is a bounded face of `G′`, inside `conv C` and inside the outer face of `G`,
  holding no core point and meeting no unit segment; it is the interior of a convex polygon with corners in `C`, every
  corner extreme; its sides are its boundary edges in `G′`, `s(v, w)` among them; and each side is a unit pair of core
  points or an edge of `conv T`.
* `pocketSidesUnit_iff`: `PocketSidesUnit` restated on the polygon's sides (`cSides S`), for any polygon of
  `pocket_spec_T`'s form.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- `v → w` is an edge of `conv T`, directed counterclockwise: two distinct diametral points with
every diametral point on the closed left of the line from `v` to `w`. -/
def IsEdgeT (A : Finset ℝ²) (v w : ℝ²) : Prop :=
  v ∈ diamPoints A ∧ w ∈ diamPoints A ∧ v ≠ w ∧
    ∀ y ∈ diamPoints A, 0 ≤ Erdos99.det2 (w - v) (y - v)

/-- **`BAYS:B3′`'s pocket-sides clause, as a target (not proved here).** Every boundary edge in `G′`
of the pocket of `v → w`, other than `s(v, w)`, is a unit pair of core points. -/
def PocketSidesUnit (A : Finset ℝ²) (v w : ℝ²) : Prop :=
  ∀ e ∈ EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w),
    e ≠ s(Erdos99.toC v, Erdos99.toC w) →
      ∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)

/-- In normal form with `T ⊆ C`, a hull side of the core is exactly an edge of `conv T`. -/
theorem IsNormalForm.isCcwHullSide_core_iff_edgeT {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (v w : ℝ²) :
    Erdos99.IsCcwHullSide (core A) v w ↔ IsEdgeT A v w :=
  hA.isCcwHullSide_core_iff hTC v w

/-- In every lex-minimal optimum, a hull side of the core is exactly an edge of `conv T`. -/
theorem IsLexMinimalOptimum.isCcwHullSide_core_iff_edgeT {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) (v w : ℝ²) :
    Erdos99.IsCcwHullSide (core A) v w ↔ IsEdgeT A v w :=
  h.isNormalForm.isCcwHullSide_core_iff_edgeT (diamPoints_subset_core n A h) v w

/-- In normal form with `T ⊆ C`, no core point lies strictly between the ends of an edge of
`conv T` (so its ends are consecutive corners of `conv T`). -/
theorem IsNormalForm.edgeT_not_mem_openSegment {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) {v w : ℝ²} (hs : IsEdgeT A v w) {p : ℝ²} (hp : p ∈ core A) :
    p ∉ openSegment ℝ v w :=
  hA.not_mem_openSegment_hullSide ((hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs) hp

/-- **The pockets, with the hull side given as an edge of `conv T`** (normal form, `T ⊆ C`, minimum
distance at least 1, the edge longer than 1): push 8's `IsNormalForm.pocket_spec`, with each side of
the pocket's polygon a unit pair of core points or an edge of `conv T`. -/
theorem IsNormalForm.pocket_spec_T {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    pocket A v w ∈ primeFaces A ∧ Bornology.IsBounded (pocket A v w) ∧
    pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∧
    pocket A v w ⊆ outerFace (core A) ∧
    (∀ p ∈ core A, Erdos99.toC p ∉ pocket A v w) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w) ∧
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      ∀ e ∈ Erdos99.cSides S,
        (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
          ∃ v' w', IsEdgeT A v' w' ∧ e = s(Erdos99.toC v', Erdos99.toC w') := by
  have hiff := hA.isCcwHullSide_core_iff_edgeT hTC
  obtain ⟨h1, h2, h3, h4, h5, h6, S, hS, hext, hFS, hbd, hside, hsides⟩ :=
    hA.pocket_spec hsep ((hiff v w).2 hs) hlong
  refine ⟨h1, h2, h3, h4, h5, h6, S, hS, hext, hFS, hbd, hside, fun e he => ?_⟩
  rcases hsides e he with hu | ⟨v', w', hs', he'⟩
  · exact Or.inl hu
  · exact Or.inr ⟨v', w', (hiff v' w').1 hs', he'⟩

/-- **The pockets of every lex-minimal optimum, with the hull side given as an edge of `conv T`.** -/
theorem IsLexMinimalOptimum.pocket_spec_T {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    pocket A v w ∈ primeFaces A ∧ Bornology.IsBounded (pocket A v w) ∧
    pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∧
    pocket A v w ⊆ outerFace (core A) ∧
    (∀ p ∈ core A, Erdos99.toC p ∉ pocket A v w) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w) ∧
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      ∀ e ∈ Erdos99.cSides S,
        (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
          ∃ v' w', IsEdgeT A v' w' ∧ e = s(Erdos99.toC v', Erdos99.toC w') :=
  h.isNormalForm.pocket_spec_T (diamPoints_subset_core n A h) h.1.1.2.1.1 hs hlong

/-- `PocketSidesUnit`, read on the sides of a polygon whose sides are the pocket's boundary edges. -/
theorem pocketSidesUnit_iff {A : Finset ℝ²} {v w : ℝ²} {S : Finset ℂ}
    (hbd : EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S) :
    PocketSidesUnit A v w ↔ ∀ e ∈ Erdos99.cSides S, e ≠ s(Erdos99.toC v, Erdos99.toC w) →
      ∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b) := by
  unfold PocketSidesUnit
  rw [hbd]

end Erdos99Lean
