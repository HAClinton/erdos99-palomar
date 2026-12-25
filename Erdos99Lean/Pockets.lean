module

public import Erdos99Lean.OuterWalk

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3, push 8: `FAMILIES:FD3`, `BAYS:B1` and the pockets

Workspace file `data/erdos-99/lean/Erdos99Lean/Pockets.lean` (stage 3, push 8, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses, and does not re-prove, theorems of the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: `E99.Skeleton.exists_support_of_mem_frontier`
(`SkeletonChain/SkeletonEHyp.lean`); `Erdos99.hullVertices`, `Erdos99.IsCcwHullSide`,
`Erdos99.hullSideEdges`, `Erdos99.det2` (definitions, `Reduction/Core01.lean`, `SkeletonChain/Interface.lean`);
`Erdos99.augEdges_isPlaneGraph_of`, `Erdos99.boundedFace_polygon`, `Erdos99.no_point_on_side`,
`Erdos99.seg_inter_hull_side`, `Erdos99.hull_subset_halfplane`, `Erdos99.convex_det2_halfplane`,
`Erdos99.mem_ccwHullSides`, `Erdos99.cUnitEdges_cases`, `Erdos99.hullSideEdges_cases`,
`Erdos99.mem_edgeSeg_toC`, `Erdos99.im_wc_toC`, `Erdos99.mem_openSegment_wc` (`Reduction/Core03.lean`). Of the Factory's
`aug…` layer only `augEdges_isPlaneGraph_of` is used: a general theorem (any separated set whose frontier points are hull
vertices), not one of the 52 traps (T53); `audit.py` exempts exactly this name. What is ours: the hypotheses (normal form,
proved for our sets in pushes 1 and 3), the edge set `primeEdges`, the pockets, and the statements below.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `FAMILIES:FD3`, all three clauses, for every set in normal form whose diametral points are core points (so for every
  lex-minimal optimum): `IsNormalForm.fd3`, `IsLexMinimalOptimum.fd3`.
* `BAYS:B1` (a), (b), (c): (a) and (c) for every set in normal form with minimum distance at least 1; (b) for every
  lex-minimal optimum (from (St)), and for a set in normal form whose unit graph on the core is connected.
* `FAMILIES:FD4`, in part: a pocket is a face of `G′`, misses every core point and unit segment, and lies in the outer face
  of `G`.

## Words

* `C = core A`, `T = diamPoints A`; `G` is the unit graph on `C` drawn in `ℂ` (push 2); its outer face is `outerFace (core A)`
  (push 5).
* A **hull side** is the Factory's `Erdos99.IsCcwHullSide (core A) v w`: `v` and `w` are distinct hull vertices of `C` (core
  points that are extreme points of `conv C`) and every point of `C` lies on the closed left of the line from `v` to `w`
  (`det2 (w - v) (y - v) ≥ 0`). When `T ⊆ C` and `A` is in normal form these are exactly the edges of the polygon `conv T`,
  directed counterclockwise (`IsNormalForm.isCcwHullSide_core_iff`).
* `primeEdges A`: the edges of `G′`, the unit pairs of `C` and the hull sides, drawn in `ℂ`; `primeFaces A`: the faces of `G′`.
* `pocket A v w`: the face of `G′` on the left (inner) side of the hull side from `v` to `w` (the left face of push 5).

## Theorems, in plain words

`FAMILIES:FD3` (for a set in normal form; `T ⊆ C` where `conv T` is named):

* `IsNormalForm.diamPoint_of_mem_frontier`: **a core point on the frontier of `conv C` is diametral.**
* `mem_hullVertices_core_of_diamPoint`, `IsNormalForm.mem_hullVertices_of_mem_frontier`: a diametral core point is a hull
  vertex of `C`; so every core point on the frontier of `conv C` is a hull vertex (the Factory's frontier hypothesis).
* `IsNormalForm.hullVertices_core_subset`, `IsNormalForm.hullVertices_core_eq`: the hull vertices of `C` are diametral, and
  with `T ⊆ C` they are exactly `T`.
* `IsNormalForm.convexHull_core_eq` (`FAMILIES:FD1`): with `T ⊆ C`, `conv C = conv T`.
* `IsNormalForm.isCcwHullSide_core_iff`: with `T ⊆ C`, a hull side is a pair of distinct diametral points with every
  diametral point on the closed left of the line through them (an edge of `conv T`).
* `IsNormalForm.mem_diamPoints_of_mem_frontier_hullT`: with `T ⊆ C`, a core point on the frontier of `conv T` is diametral.
* `IsNormalForm.not_mem_openSegment_hullSide`: **no core point lies on an open edge** (open hull side).
* `IsNormalForm.eq_of_unit_segment_meets_openSegment`: **a unit segment meets an open hull side only if it is that side.**
* `unit_segment_left_of_hullSide`: **no unit segment meets the open half-plane beyond a hull side's line.**
* `IsNormalForm.fd3`, `IsLexMinimalOptimum.fd3`: the three clauses of the row in one statement each.

`BAYS:B1`:

* `mem_primeEdges`: an edge of `G′` is a unit pair of core points or a hull side.
* `IsNormalForm.primeEdges_isPlaneGraph`: **(a) `G′` is a plane straight-line graph.**
* `IsNormalForm.primeFanCondition`: the Factory's fan condition for `G′` (from push 3's fan condition for `G`).
* `IsNormalForm.primeFace_polygon`: **(c) every bounded face of `G′` is the interior of a convex polygon whose corners
  are core points in strictly convex position (every angle `< π`), whose sides are its boundary edges, and each side is a
  unit segment or a hull side.**
* `primeEdges_connected_of_unit`, `IsNormalForm.primeEdges_connected`: **(b)** `G′` is connected when `G` is.
* `IsLexMinimalOptimum.primeEdges_connected`: **(b) for every lex-minimal optimum**, from (St).
* `IsLexMinimalOptimum.b1`: (a), (b), (c) in one statement for every lex-minimal optimum.

Pockets (a hull side from `v` to `w`, `|vw| > 1` where named):

* `hullSide_mem_primeEdges`, `IsNormalForm.pocket_isLeftFace`, `IsNormalForm.pocket_mem_primeFaces`: the pocket is the
  face of `G′` on the left of the hull side.
* `mem_primeDrawing_of_mem_edge`, `IsNormalForm.pocket_free`: the pocket holds no core point and meets no unit segment
  and no point of its own hull side.
* `mem_openSegment_toC`, `drawing_unit_subset_prime`, `im_wc_nonneg_of_mem_unitDrawing`,
  `IsNormalForm.not_mem_unitDrawing_of_openSegment`, `not_isBounded_ray`: helpers.
* `IsNormalForm.pocket_subset_outerFace`: **the pocket lies in the outer face of `G`** (`|vw| > 1`).
* `IsNormalForm.hullSide_mem_bdryEdges_pocket`: the hull side is a boundary edge of its pocket.
* `IsNormalForm.pocket_polygon`: a bounded pocket is the interior of a strictly convex polygon of `G′` with the hull side
  among its sides.

The pocket is bounded (`|vw| > 1`):

* `mem_frontier_of_halfplane`: a point of `X` with all of `X` on the closed left of a line through it is on the frontier
  of `conv X`.
* `IsNormalForm.exists_strict_left`: a long hull side has a core point strictly on its left (so `C` spans the plane).
* `not_collinear_of_wc_im_ne`, `interior_convexHull_nonempty_of_not_collinear`: three points of `S ⊆ ℂ` off one line
  make `conv S` have interior points.
* `IsNormalForm.mem_primeDrawing_of_frontier`: **the frontier of `conv C` lies in the drawing of `G′`** (a frontier
  point is a core point or on an open hull side; by `FAMILIES:FD3`).
* `IsNormalForm.pocket_subset_interior`: **the pocket lies inside `conv C`**; `IsNormalForm.pocket_isBounded`: so it is
  bounded.
* `IsNormalForm.pocket_spec`, `IsLexMinimalOptimum.pocket_spec`: **the pocket in one statement**: a bounded face of
  `G′`, inside `conv C` and inside the outer face of `G`, free of core points and unit segments, the interior of a strictly
  convex polygon with corners in `C` whose sides are unit segments and hull sides, its own hull side among them.

Dialect: the site checker's (`context/checker-rules.md`), except for the import above (stage 3 is private). Names of the
Factory are always written in full; nothing of theirs is opened.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. `FAMILIES:FD3` -/

/-- **`FAMILIES:FD3`, the key step.** In a set in normal form, a core point on the frontier of
`conv C` is diametral (a supporting line through it would hold all its unit neighbours on one
closed side, against `P:Proposition 5(b)`). -/
theorem IsNormalForm.diamPoint_of_mem_frontier {A : Finset ℝ²} (hA : IsNormalForm A) {x : ℝ²}
    (hxC : x ∈ core A) (hfr : x ∈ frontier (convexHull ℝ (core A : Set ℝ²))) :
    x ∈ diamPoints A := by
  by_contra hxd
  obtain ⟨w, hw, hsupp⟩ := E99.Skeleton.exists_support_of_mem_frontier hfr
  obtain ⟨q, hq, hxq, hpos⟩ := hA.not_in_closed_half_plane x hxC hxd w hw
  have hqC : q ∈ core A :=
    (mem_core A q).2 ⟨hq, x, core_subset A hxC, by rw [dist_comm]; exact hxq⟩
  exact absurd (hsupp q hqC) (not_le.mpr hpos)

/-- A diametral core point is a hull vertex of the core (the Factory's `hullVertices`). -/
theorem mem_hullVertices_core_of_diamPoint {A : Finset ℝ²} {t : ℝ²} (htC : t ∈ core A)
    (htd : t ∈ diamPoints A) : t ∈ Erdos99.hullVertices (core A) :=
  Finset.mem_filter.2 ⟨htC, diamPoint_extreme_core A t htC htd⟩

/-- In a set in normal form every core point on the frontier of `conv C` is a hull vertex of `C`
(the frontier hypothesis of the Factory's `augEdges_isPlaneGraph_of` and `no_point_on_side`). -/
theorem IsNormalForm.mem_hullVertices_of_mem_frontier {A : Finset ℝ²} (hA : IsNormalForm A) :
    ∀ x ∈ core A, x ∈ frontier (convexHull ℝ (core A : Set ℝ²)) →
      x ∈ Erdos99.hullVertices (core A) :=
  fun _ hxC hfr => mem_hullVertices_core_of_diamPoint hxC (hA.diamPoint_of_mem_frontier hxC hfr)

/-- In a set in normal form the hull vertices of the core are diametral. -/
theorem IsNormalForm.hullVertices_core_subset {A : Finset ℝ²} (hA : IsNormalForm A) :
    Erdos99.hullVertices (core A) ⊆ diamPoints A := by
  intro x hx
  obtain ⟨hxC, hext⟩ := Finset.mem_filter.1 hx
  exact hA.diamPoint_of_extremePoint_core hxC hext

/-- In a set in normal form with `T ⊆ C`, the hull vertices of the core are exactly `T`. -/
theorem IsNormalForm.hullVertices_core_eq {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) : Erdos99.hullVertices (core A) = diamPoints A :=
  Finset.Subset.antisymm hA.hullVertices_core_subset
    (fun _ ht => mem_hullVertices_core_of_diamPoint (hTC ht) ht)

/-- **`FAMILIES:FD1`** for a set in normal form with `T ⊆ C`: `conv C = conv T`. -/
theorem IsNormalForm.convexHull_core_eq {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) :
    convexHull ℝ (core A : Set ℝ²) = convexHull ℝ (diamPoints A : Set ℝ²) :=
  Set.Subset.antisymm (convexHull_min hA.core_subset_convexHull_diamPoints (convex_convexHull ℝ _))
    (convexHull_mono (fun _ ht => Finset.mem_coe.2 (hTC (Finset.mem_coe.1 ht))))

/-- With `T ⊆ C`, a hull side of the core is an edge of `conv T`: two distinct diametral points
with every diametral point on the closed left of the line from the first to the second. -/
theorem IsNormalForm.isCcwHullSide_core_iff {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (v w : ℝ²) :
    Erdos99.IsCcwHullSide (core A) v w ↔
      v ∈ diamPoints A ∧ w ∈ diamPoints A ∧ v ≠ w ∧
        ∀ y ∈ diamPoints A, 0 ≤ Erdos99.det2 (w - v) (y - v) := by
  unfold Erdos99.IsCcwHullSide
  rw [hA.hullVertices_core_eq hTC]
  constructor
  · rintro ⟨hv, hw, hne, hl⟩
    exact ⟨hv, hw, hne, fun y hy => hl y (hTC hy)⟩
  · rintro ⟨hv, hw, hne, hl⟩
    refine ⟨hv, hw, hne, fun y hy => ?_⟩
    have hyT := hA.core_subset_convexHull_diamPoints (Finset.mem_coe.2 hy)
    exact convexHull_min (fun x hx => hl x (Finset.mem_coe.1 hx))
      (Erdos99.convex_det2_halfplane (w - v) v) hyT

/-- **`FAMILIES:FD3`, first clause, boundary form.** With `T ⊆ C`, a core point on the frontier of
`conv T` is diametral. -/
theorem IsNormalForm.mem_diamPoints_of_mem_frontier_hullT {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) {x : ℝ²} (hxC : x ∈ core A)
    (hfr : x ∈ frontier (convexHull ℝ (diamPoints A : Set ℝ²))) : x ∈ diamPoints A := by
  rw [← hA.convexHull_core_eq hTC] at hfr
  exact hA.diamPoint_of_mem_frontier hxC hfr

/-- **`FAMILIES:FD3`, first clause.** No core point lies on an open hull side. -/
theorem IsNormalForm.not_mem_openSegment_hullSide {A : Finset ℝ²} (hA : IsNormalForm A)
    {v w : ℝ²} (hs : Erdos99.IsCcwHullSide (core A) v w) {p : ℝ²} (hp : p ∈ core A) :
    p ∉ openSegment ℝ v w := by
  intro hpo
  rcases Erdos99.no_point_on_side hA.mem_hullVertices_of_mem_frontier hs hp
      (openSegment_subset_segment ℝ v w hpo) with h | h
  · rw [h] at hpo
    exact hs.2.2.1 (left_mem_openSegment_iff.1 hpo)
  · rw [h] at hpo
    exact hs.2.2.1 (right_mem_openSegment_iff.1 hpo)

/-- **`FAMILIES:FD3`, second clause.** A unit segment meets an open hull side only if it is that
hull side. -/
theorem IsNormalForm.eq_of_unit_segment_meets_openSegment {A : Finset ℝ²} (hA : IsNormalForm A)
    {v w : ℝ²} (hs : Erdos99.IsCcwHullSide (core A) v w) {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A)
    (hab : dist a b = 1) {z : ℝ²} (hza : z ∈ segment ℝ a b) (hzo : z ∈ openSegment ℝ v w) :
    s(a, b) = s(v, w) := by
  have haC : a ∈ core A := (mem_core A a).2 ⟨ha, b, hb, hab⟩
  have hbC : b ∈ core A := (mem_core A b).2 ⟨hb, a, ha, by rw [dist_comm]; exact hab⟩
  by_contra hne
  obtain ⟨-, h2⟩ := Erdos99.seg_inter_hull_side hA.mem_hullVertices_of_mem_frontier hs haC hbC hne
    hza (openSegment_subset_segment ℝ v w hzo)
  rcases h2 with h | h
  · rw [h] at hzo
    exact hs.2.2.1 (left_mem_openSegment_iff.1 hzo)
  · rw [h] at hzo
    exact hs.2.2.1 (right_mem_openSegment_iff.1 hzo)

/-- **`FAMILIES:FD3`, third clause.** No unit segment meets the open half-plane beyond the line of
a hull side: every point of a unit segment lies on the closed left of the line from `v` to `w`. -/
theorem unit_segment_left_of_hullSide {A : Finset ℝ²} {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A)
    (hab : dist a b = 1) : ∀ z ∈ segment ℝ a b, 0 ≤ Erdos99.det2 (w - v) (z - v) := by
  intro z hz
  have haC : a ∈ core A := (mem_core A a).2 ⟨ha, b, hb, hab⟩
  have hbC : b ∈ core A := (mem_core A b).2 ⟨hb, a, ha, by rw [dist_comm]; exact hab⟩
  have hzK : z ∈ convexHull ℝ (core A : Set ℝ²) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 haC))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hbC)) hz
  exact Erdos99.hull_subset_halfplane hs hzK

/-- **`FAMILIES:FD3`, the row in one statement**, for a set in normal form with `T ⊆ C`: (1) a core
point on the frontier of `conv T` is diametral, and no core point lies on an open edge of `conv T`;
(2) a unit segment meets an open edge only if it is that edge; (3) no unit segment meets the open
half-plane beyond an edge's line. Edges of `conv T` are the hull sides (`isCcwHullSide_core_iff`). -/
theorem IsNormalForm.fd3 {A : Finset ℝ²} (hA : IsNormalForm A) (hTC : diamPoints A ⊆ core A) :
    (∀ x ∈ core A, x ∈ frontier (convexHull ℝ (diamPoints A : Set ℝ²)) → x ∈ diamPoints A) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ p ∈ core A, p ∉ openSegment ℝ v w) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
        ∀ z ∈ segment ℝ a b, z ∈ openSegment ℝ v w → s(a, b) = s(v, w)) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
        ∀ z ∈ segment ℝ a b, 0 ≤ Erdos99.det2 (w - v) (z - v)) :=
  ⟨fun _ hxC hfr => hA.mem_diamPoints_of_mem_frontier_hullT hTC hxC hfr,
    fun _ _ hs _ hp => hA.not_mem_openSegment_hullSide hs hp,
    fun _ _ hs _ ha _ hb hab _ hza hzo => hA.eq_of_unit_segment_meets_openSegment hs ha hb hab hza hzo,
    fun _ _ hs _ ha _ hb hab => unit_segment_left_of_hullSide hs ha hb hab⟩

/-- **`FAMILIES:FD3` for every lex-minimal optimum** (the row's class). -/
theorem IsLexMinimalOptimum.fd3 {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) :
    (∀ x ∈ core A, x ∈ frontier (convexHull ℝ (diamPoints A : Set ℝ²)) → x ∈ diamPoints A) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ p ∈ core A, p ∉ openSegment ℝ v w) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
        ∀ z ∈ segment ℝ a b, z ∈ openSegment ℝ v w → s(a, b) = s(v, w)) ∧
    (∀ v w, Erdos99.IsCcwHullSide (core A) v w → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
        ∀ z ∈ segment ℝ a b, 0 ≤ Erdos99.det2 (w - v) (z - v)) :=
  h.isNormalForm.fd3 (diamPoints_subset_core n A h)

/- ### 2. `BAYS:B1`: the graph `G′` -/

/-- The edges of `G′`: the unit pairs of the core and the hull sides of the core, drawn in `ℂ`. -/
noncomputable def primeEdges (A : Finset ℝ²) : Finset (Sym2 ℂ) :=
  Erdos99.cUnitEdges (core A) ∪ Erdos99.hullSideEdges (core A)

/-- The faces of `G′`. -/
noncomputable def primeFaces (A : Finset ℝ²) : Set (Set ℂ) :=
  EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A)

/-- An edge of `G′` is a unit pair of core points or a hull side. -/
theorem mem_primeEdges (A : Finset ℝ²) (e : Sym2 ℂ) :
    e ∈ primeEdges A ↔
      (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
        ∃ v w, Erdos99.IsCcwHullSide (core A) v w ∧ e = s(Erdos99.toC v, Erdos99.toC w) := by
  unfold primeEdges
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact Or.inl (Erdos99.cUnitEdges_cases h)
    · exact Or.inr (Erdos99.hullSideEdges_cases h)
  · rintro (⟨a, ha, b, hb, hab, rfl⟩ | ⟨v, w, hs, rfl⟩)
    · exact Or.inl ((mk_mem_cUnitEdges (core A) a b).2 ⟨ha, hb, hab⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨(v, w), Erdos99.mem_ccwHullSides.2 hs, rfl⟩)

/-- **`BAYS:B1` (a).** For a set in normal form with minimum distance at least 1, `G′` is a plane
straight-line graph. -/
theorem IsNormalForm.primeEdges_isPlaneGraph {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (primeEdges A) :=
  Erdos99.augEdges_isPlaneGraph_of (isSeparated_of_subset hsep (core_subset A))
    hA.mem_hullVertices_of_mem_frontier

/-- The fan condition of the Factory's `boundedFace_polygon` for `G′`: push 3's fan condition for
`G` (same vertices, fewer edges). -/
theorem IsNormalForm.primeFanCondition {A : Finset ℝ²} (hA : IsNormalForm A) :
    Erdos99.FanCondition (Erdos99.cVerts (core A)) (primeEdges A) := by
  intro y hy hext ν hν
  obtain ⟨y', hy', hpos⟩ := hA.fanCondition y hy hext ν hν
  exact ⟨y', Finset.mem_union_left _ hy', hpos⟩

/-- **`BAYS:B1` (c).** For a set in normal form with minimum distance at least 1, every bounded
face of `G′` is the interior of a convex polygon: its corner set `S` consists of core points, each an
extreme point of `conv S` (every angle `< π`), its boundary edges are the sides of `S`, and every
side is a unit segment or a hull side. -/
theorem IsNormalForm.primeFace_polygon {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {F : Set ℂ} (hF : F ∈ primeFaces A)
    (hb : Bornology.IsBounded F) :
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      F = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) F = Erdos99.cSides S ∧
      ∀ e ∈ Erdos99.cSides S,
        (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
          ∃ v w, Erdos99.IsCcwHullSide (core A) v w ∧ e = s(Erdos99.toC v, Erdos99.toC w) := by
  obtain ⟨S, hS, hext, hFS, hbd⟩ :=
    Erdos99.boundedFace_polygon (hA.primeEdges_isPlaneGraph hsep) hA.primeFanCondition hF hb
  refine ⟨S, hS, hext, hFS, hbd, fun e he => (mem_primeEdges A e).1 ?_⟩
  rw [← hbd] at he
  exact (Finset.mem_filter.1 he).1

/-- `G′` is connected when `G` is (same vertices, more edges). -/
theorem primeEdges_connected_of_unit {A : Finset ℝ²}
    (hG : EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A))) :
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (primeEdges A) := by
  refine ⟨hG.1, fun u hu w hw => ?_⟩
  exact Relation.ReflTransGen.mono (fun x y hxy => Finset.mem_union_left _ hxy) _ _ (hG.2 u hu w hw)

/-- **`BAYS:B1` (b)** for a set in normal form whose unit graph on the core is connected. -/
theorem IsNormalForm.primeEdges_connected {A : Finset ℝ²} (_hA : IsNormalForm A)
    (hG : EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A))) :
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (primeEdges A) :=
  primeEdges_connected_of_unit hG

/-- **`BAYS:B1` (b) for every lex-minimal optimum:** `G′` is connected (from (St), push 1's
`core_unit_chain`, on the Factory's `skeleton_connected`). -/
theorem IsLexMinimalOptimum.primeEdges_connected {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) :
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (primeEdges A) := by
  refine ⟨(core_nonempty A h.1.1.2.1).image _, ?_⟩
  intro z hz w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
  refine Relation.ReflTransGen.lift Erdos99.toC (fun a b hab => ?_) _ _ (core_unit_chain h x y hx hy)
  exact Finset.mem_union_left _ ((mk_mem_cUnitEdges (core A) a b).2 hab)

/-- **`BAYS:B1`, the row in one statement, for every lex-minimal optimum:** (a) `G′` is a plane
straight-line graph; (b) `G′` is connected; (c) every bounded face of `G′` is the interior of a
convex polygon with corners in `C`, every corner extreme (every angle `< π`), and sides the unit
segments and hull sides on its boundary. -/
theorem IsLexMinimalOptimum.b1 {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) :
    EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (primeEdges A) ∧
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (primeEdges A) ∧
    ∀ F ∈ primeFaces A, Bornology.IsBounded F →
      ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
        (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
        F = interior (convexHull ℝ (S : Set ℂ)) ∧
        EstablishedExternalResults.bdryEdges (primeEdges A) F = Erdos99.cSides S ∧
        ∀ e ∈ Erdos99.cSides S,
          (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
            ∃ v w, Erdos99.IsCcwHullSide (core A) v w ∧ e = s(Erdos99.toC v, Erdos99.toC w) := by
  have hNF := h.isNormalForm
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := h.1.1.2.1.1
  exact ⟨hNF.primeEdges_isPlaneGraph hsep, h.primeEdges_connected,
    fun F hF hb => hNF.primeFace_polygon hsep hF hb⟩

/- ### 3. The pockets -/

/-- A hull side is an edge of `G′`. -/
theorem hullSide_mem_primeEdges {A : Finset ℝ²} {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) :
    s(Erdos99.toC v, Erdos99.toC w) ∈ primeEdges A :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(v, w), Erdos99.mem_ccwHullSides.2 hs, rfl⟩)

/-- The pocket of the hull side from `v` to `w`: the face of `G′` on its left (inner) side. -/
noncomputable def pocket (A : Finset ℝ²) (v w : ℝ²) : Set ℂ :=
  leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC v) (Erdos99.toC w)

/-- The pocket is the face of `G′` on the left of the hull side (push 5's left face). -/
theorem IsNormalForm.pocket_isLeftFace {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) :
    IsLeftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC v) (Erdos99.toC w)
      (pocket A v w) :=
  isLeftFace_leftFace (hA.primeEdges_isPlaneGraph hsep) (hullSide_mem_primeEdges hs)

/-- The pocket is a face of `G′`. -/
theorem IsNormalForm.pocket_mem_primeFaces {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) : pocket A v w ∈ primeFaces A :=
  (hA.pocket_isLeftFace hsep hs).1

/-- A point of an edge of `G′` lies in the drawing of `G′`. -/
theorem mem_primeDrawing_of_mem_edge {A : Finset ℝ²} {e : Sym2 ℂ} (he : e ∈ primeEdges A) {z : ℂ}
    (hz : z ∈ EstablishedExternalResults.edgeSeg e) :
    z ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A) := by
  unfold EstablishedExternalResults.drawing
  exact Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨e, he, hz⟩)

/-- **The pocket is free:** it holds no core point, and meets no unit segment and no point of its
own hull side. -/
theorem IsNormalForm.pocket_free {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) :
    (∀ p ∈ core A, Erdos99.toC p ∉ pocket A v w) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w) ∧
    (∀ x ∈ segment ℝ v w, Erdos99.toC x ∉ pocket A v w) := by
  have hsub := face_subset_compl' (hA.pocket_mem_primeFaces hsep hs)
  refine ⟨fun p hp hpP => hsub hpP ?_, fun p hp q hq hpq x hx hxP => hsub hxP ?_,
    fun x hx hxP => hsub hxP ?_⟩
  · unfold EstablishedExternalResults.drawing
    refine Set.mem_union_left _ (Finset.mem_coe.2 (Erdos99.mem_cVerts.2 ?_))
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hp
  · have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    refine mem_primeDrawing_of_mem_edge
      (Finset.mem_union_left _ ((mk_mem_cUnitEdges (core A) p q).2 ⟨hpC, hqC, hpq⟩)) ?_
    rw [Erdos99.mem_edgeSeg_toC, LinearIsometryEquiv.symm_apply_apply]
    exact hx
  · refine mem_primeDrawing_of_mem_edge (hullSide_mem_primeEdges hs) ?_
    rw [Erdos99.mem_edgeSeg_toC, LinearIsometryEquiv.symm_apply_apply]
    exact hx

/-- `toC` carries open segments to open segments. -/
theorem mem_openSegment_toC {a b : ℝ²} {z : ℂ} :
    z ∈ openSegment ℝ (Erdos99.toC a) (Erdos99.toC b) ↔
      Erdos99.toC.symm z ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    rw [map_add, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨s, t, hs, ht, hst, h⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    rw [← Erdos99.toC.apply_symm_apply z, ← h, map_add, map_smul, map_smul]

/-- The drawing of `G` lies in the drawing of `G′` (same vertices, fewer edges). -/
theorem drawing_unit_subset_prime (A : Finset ℝ²) :
    EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) ⊆
      EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A) := by
  intro z hz
  unfold EstablishedExternalResults.drawing at hz ⊢
  rcases hz with hz | hz
  · exact Or.inl hz
  · right
    rw [Set.mem_iUnion₂] at hz ⊢
    obtain ⟨e, he, hze⟩ := hz
    exact ⟨e, Finset.mem_union_left _ he, hze⟩

/-- Every point of the drawing of `G` lies on the closed left of the line of a hull side (in the
coordinate `wc` of push 5: imaginary part at least 0). -/
theorem im_wc_nonneg_of_mem_unitDrawing {A : Finset ℝ²} {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) {y : ℂ}
    (hy : y ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A))) :
    0 ≤ (EstablishedExternalResults.wc (Erdos99.toC v) (Erdos99.toC w) y).im := by
  have hm : Erdos99.toC.symm y ∈ coreDrawingR A := by
    unfold coreDrawingR
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hy
  have hK : Erdos99.toC.symm y ∈ convexHull ℝ (core A : Set ℝ²) := by
    rcases (mem_coreDrawingR A _).1 hm with h | ⟨p, hp, q, hq, -, hx⟩
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 h)
    · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hp))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 hq)) hx
  have h1 : 0 ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm y - v) := Erdos99.hull_subset_halfplane hs hK
  have h2 := Erdos99.im_wc_toC v w (Erdos99.toC.symm y)
  rw [LinearIsometryEquiv.apply_symm_apply] at h2
  rw [h2]
  exact div_nonneg h1 (Complex.normSq_nonneg _)

/-- On a long hull side (`|vw| > 1`) no point of the open side lies in the drawing of `G`
(`FAMILIES:FD3`, clauses 1 and 2). -/
theorem IsNormalForm.not_mem_unitDrawing_of_openSegment {A : Finset ℝ²} (hA : IsNormalForm A)
    {v w : ℝ²} (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) {z : ℂ}
    (hz : z ∈ openSegment ℝ (Erdos99.toC v) (Erdos99.toC w)) :
    z ∉ EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A)) := by
  intro hzD
  have hm : Erdos99.toC.symm z ∈ openSegment ℝ v w := mem_openSegment_toC.1 hz
  have hmD : Erdos99.toC.symm z ∈ coreDrawingR A := by
    unfold coreDrawingR
    rw [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hzD
  rcases (mem_coreDrawingR A _).1 hmD with h | ⟨p, hp, q, hq, hpq, hx⟩
  · exact hA.not_mem_openSegment_hullSide hs h hm
  · have he := hA.eq_of_unit_segment_meets_openSegment hs (core_subset A hp) (core_subset A hq) hpq
      hx hm
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hpq
      exact absurd hpq hlong.ne'
    · rw [h1, h2, dist_comm] at hpq
      exact absurd hpq hlong.ne'

/-- A ray in `ℂ` is unbounded. -/
theorem not_isBounded_ray (z0 d : ℂ) (hd : d ≠ 0) (δ : ℝ) :
    ¬ Bornology.IsBounded ((fun s : ℝ => z0 + (s : ℂ) * d) '' Set.Iic δ) := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hnd : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hK : 0 ≤ (|C| + ‖z0‖ + 1) / ‖d‖ := by positivity
  have hs0 : min δ 0 - (|C| + ‖z0‖ + 1) / ‖d‖ ∈ Set.Iic δ := by
    rw [Set.mem_Iic]
    linarith [min_le_left δ 0]
  have h1 := hC _ ⟨_, hs0, rfl⟩
  have h2 := norm_sub_le (z0 + ((min δ 0 - (|C| + ‖z0‖ + 1) / ‖d‖ : ℝ) : ℂ) * d) z0
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [min_le_right δ 0])] at h2
  have h3 : (|C| + ‖z0‖ + 1) / ‖d‖ * ‖d‖ = |C| + ‖z0‖ + 1 := div_mul_cancel₀ _ hnd.ne'
  have h4 : (|C| + ‖z0‖ + 1) / ‖d‖ * ‖d‖ ≤
      -(min δ 0 - (|C| + ‖z0‖ + 1) / ‖d‖) * ‖d‖ :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_right δ 0]) hnd.le
  linarith [le_abs_self C]

/-- **The pocket of a long hull side lies in the outer face of `G`** (`|vw| > 1`): the ray from a
point of the pocket across the open side runs off to infinity without meeting the drawing of `G`
(on the side's closed left by `FAMILIES:FD3`), and the pocket, a connected set off that drawing,
lies in the same face of `G`. -/
theorem IsNormalForm.pocket_subset_outerFace {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    pocket A v w ⊆ outerFace (core A) := by
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hab : Erdos99.toC v ≠ Erdos99.toC w := ne_of_mem_edges hP (hullSide_mem_primeEdges hs)
  have hba : Erdos99.toC w - Erdos99.toC v ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨hPf, z0, hz0, ρ, hρ, hleft⟩ := hA.pocket_isLeftFace hsep hs
  have hz0D := hA.not_mem_unitDrawing_of_openSegment hs hlong hz0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (EstablishedExternalResults.isClosed_drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A))).isOpen_compl z0 hz0D
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = Complex.I * (Erdos99.toC w - Erdos99.toC v) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact mul_ne_zero Complex.I_ne_zero hba
  have hnd : 0 < ‖d‖ := norm_pos_iff.2 hd0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min r ρ / (2 * ‖d‖) := ⟨_, rfl⟩
  have hm0 : 0 < min r ρ := lt_min hr hρ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδd : δ * ‖d‖ = min r ρ / 2 := by
    rw [hδ]
    field_simp
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun s : ℝ => z0 + (s : ℂ) * d := ⟨_, rfl⟩
  have h0 : ((z0 - Erdos99.toC v) / (Erdos99.toC w - Erdos99.toC v)).im = 0 :=
    (Erdos99.mem_openSegment_wc hab hz0).1
  have him : ∀ s : ℝ, ((f s - Erdos99.toC v) / (Erdos99.toC w - Erdos99.toC v)).im = s := by
    intro s
    have e1 : f s - Erdos99.toC v =
        (z0 - Erdos99.toC v) + ((s : ℂ) * Complex.I) * (Erdos99.toC w - Erdos99.toC v) := by
      rw [hf, hd]
      ring
    rw [e1, add_div, mul_div_assoc, div_self hba, mul_one, Complex.add_im, h0]
    simp
  have hdist : ∀ s : ℝ, dist (f s) z0 = |s| * ‖d‖ := by
    intro s
    rw [dist_eq_norm, hf]
    simp only
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hR : f '' Set.Iic δ ⊆ (EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A)))ᶜ := by
    rintro _ ⟨s, hsδ, rfl⟩ hsD
    rcases lt_or_ge s 0 with hneg | hnn
    · have h1 := im_wc_nonneg_of_mem_unitDrawing hs hsD
      unfold EstablishedExternalResults.wc at h1
      rw [him s] at h1
      linarith
    · refine hball ?_ hsD
      rw [Metric.mem_ball, hdist, abs_of_nonneg hnn]
      have h2 : s * ‖d‖ ≤ δ * ‖d‖ := mul_le_mul_of_nonneg_right hsδ hnd.le
      linarith [min_le_left r ρ]
  have hδmem : f δ ∈ f '' Set.Iic δ := ⟨δ, le_refl δ, rfl⟩
  have hfδP : f δ ∈ pocket A v w := by
    refine hleft (f δ) ?_ ?_
    · rw [Metric.mem_ball, hdist, abs_of_pos hδ0, hδd]
      linarith [min_le_right r ρ]
    · rw [him δ]
      exact hδ0
  have hRpre : IsPreconnected (f '' Set.Iic δ) := by
    refine (convex_Iic δ).isPreconnected.image f ?_
    rw [hf]
    fun_prop
  have hRg : f '' Set.Iic δ ⊆ connectedComponentIn (EstablishedExternalResults.drawing
      (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ (f δ) :=
    hRpre.subset_connectedComponentIn hδmem hR
  have hgF : connectedComponentIn (EstablishedExternalResults.drawing
      (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ (f δ) ∈ unitFaces (core A) := by
    unfold unitFaces
    exact EstablishedExternalResults.mem_faces_iff.2 ⟨f δ, hR hδmem, rfl⟩
  have hgU : ¬ Bornology.IsBounded (connectedComponentIn (EstablishedExternalResults.drawing
      (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ (f δ)) := by
    intro hb
    apply not_isBounded_ray z0 d hd0 δ
    rw [← hf]
    exact hb.subset hRg
  have hgO := eq_outerFace (core A) (isSeparated_of_subset hsep (core_subset A)) hgF hgU
  have hPpre : IsPreconnected (pocket A v w) := by
    obtain ⟨x, -, hx⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    rw [hx]
    exact isPreconnected_connectedComponentIn
  have hPsub : pocket A v w ⊆ (EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
      (Erdos99.cUnitEdges (core A)))ᶜ :=
    fun y hy hyD => face_subset_compl' hPf hy (drawing_unit_subset_prime A hyD)
  rw [← hgO]
  exact hPpre.subset_connectedComponentIn hfδP hPsub

/-- The hull side is a boundary edge of its pocket. -/
theorem IsNormalForm.hullSide_mem_bdryEdges_pocket {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) :
    s(Erdos99.toC v, Erdos99.toC w) ∈
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) := by
  have hP := hA.primeEdges_isPlaneGraph hsep
  have he := hullSide_mem_primeEdges hs
  have hab := ne_of_mem_edges hP he
  obtain ⟨-, z0, hz0, ρ, hρ, hleft⟩ := hA.pocket_isLeftFace hsep hs
  refine Finset.mem_filter.2 ⟨he, z0, ?_, ?_⟩
  · rw [EstablishedExternalResults.edgeOpenSeg_mk]
    exact hz0
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz0 (lt_min hρ hε)
    refine ⟨y, hleft y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl, ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _)

/-- **A bounded pocket is a strictly convex polygon of `G′`** with the hull side among its sides
(`BAYS:B1` (c) for the pocket). -/
theorem IsNormalForm.pocket_polygon {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hb : Bornology.IsBounded (pocket A v w)) :
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S := by
  obtain ⟨S, hS, hext, hFS, hbd⟩ := Erdos99.boundedFace_polygon (hA.primeEdges_isPlaneGraph hsep)
    hA.primeFanCondition (hA.pocket_mem_primeFaces hsep hs) hb
  refine ⟨S, hS, hext, hFS, hbd, ?_⟩
  rw [← hbd]
  exact hA.hullSide_mem_bdryEdges_pocket hsep hs

/- ### 4. A pocket is bounded: it lies inside `conv C` -/

/-- A point `p` of `X` with all of `X` on the closed left of a line through `p` lies on the frontier
of `conv X` (the argument of the Factory's `segment_subset_frontier`, for one point). -/
theorem mem_frontier_of_halfplane {X : Finset ℝ²} {p d : ℝ²} (hp : p ∈ X) (hd : d ≠ 0)
    (hl : ∀ y ∈ X, 0 ≤ Erdos99.det2 d (y - p)) :
    p ∈ frontier (convexHull ℝ (X : Set ℝ²)) := by
  have hpK : p ∈ convexHull ℝ (X : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
  have hsub : convexHull ℝ (X : Set ℝ²) ⊆ {z : ℝ² | 0 ≤ Erdos99.det2 d (z - p)} :=
    convexHull_min (fun y hy => hl y hy) (Erdos99.convex_det2_halfplane d p)
  refine ⟨subset_closure hpK, fun hint => ?_⟩
  have hc : Continuous fun ε : ℝ => p - ε • Erdos99.rot d := by fun_prop
  have hint' : p - (0 : ℝ) • Erdos99.rot d ∈ interior (convexHull ℝ (X : Set ℝ²)) := by
    rw [zero_smul, sub_zero]
    exact hint
  have hev := (hc.tendsto 0).eventually (mem_interior_iff_mem_nhds.1 hint')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem := hball (y := δ / 2) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have h1 : 0 ≤ Erdos99.det2 d (p - (δ / 2) • Erdos99.rot d - p) := hsub hmem
  have h00 : Erdos99.det2 d 0 = 0 := by
    unfold Erdos99.det2
    simp
  rw [show p - (δ / 2) • Erdos99.rot d - p = (p - p) - (δ / 2) • Erdos99.rot d by abel,
    Erdos99.det2_sub_right, Erdos99.det2_smul_right, Erdos99.det2_rot, real_inner_self_eq_norm_sq,
    sub_self, h00] at h1
  have h2 : 0 < ‖d‖ := norm_pos_iff.2 hd
  have h3 := mul_pos (half_pos hδ) (pow_pos h2 2)
  linarith

/-- In a set in normal form, a hull side longer than 1 has a core point strictly on its left (else
the core would lie on the side's line, and a unit neighbour of `v` would be a core point on the
closed side, hence `w`, by `FAMILIES:FD3`). -/
theorem IsNormalForm.exists_strict_left {A : Finset ℝ²} (hA : IsNormalForm A) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    ∃ y ∈ core A, 0 < Erdos99.det2 (w - v) (y - v) := by
  by_contra hcon'
  have hcon : ∀ y ∈ core A, Erdos99.det2 (w - v) (y - v) ≤ 0 :=
    fun y hy => not_lt.1 (fun h => hcon' ⟨y, hy, h⟩)
  have hvC : v ∈ core A := Erdos99.mem_of_mem_hullVertices hs.1
  obtain ⟨-, q, hq, hvq⟩ := (mem_core A v).1 hvC
  have hqC : q ∈ core A :=
    (mem_core A q).2 ⟨hq, v, core_subset A hvC, by rw [dist_comm]; exact hvq⟩
  have h0 : Erdos99.det2 (w - v) (q - v) = 0 := le_antisymm (hcon q hqC) (hs.2.2.2 q hqC)
  rcases Erdos99.no_point_on_side hA.mem_hullVertices_of_mem_frontier hs hqC
      (Erdos99.mem_segment_of_det2_zero hs hqC h0) with h | h
  · rw [h, dist_self] at hvq
    exact zero_ne_one hvq
  · rw [h] at hvq
    exact hlong.ne' hvq

/-- Three points of `S ⊆ ℂ` off one line: `S` is not collinear. -/
theorem not_collinear_of_wc_im_ne {S : Set ℂ} {a b c : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (him : (EstablishedExternalResults.wc a b c).im ≠ 0) : ¬ Collinear ℝ S := by
  intro hcol
  obtain ⟨u, hu⟩ := (collinear_iff_of_mem ha).1 hcol
  obtain ⟨r1, hr1⟩ := hu b hb
  obtain ⟨r2, hr2⟩ := hu c hc
  rw [vadd_eq_add] at hr1 hr2
  have hb' : b - a = (r1 : ℂ) * u := by
    rw [hr1, Complex.real_smul]
    ring
  have hc' : c - a = (r2 : ℂ) * u := by
    rw [hr2, Complex.real_smul]
    ring
  have hne : (r1 : ℂ) * u ≠ 0 := by
    rw [← hb']
    exact sub_ne_zero.2 hab.symm
  have hu0 : u ≠ 0 := right_ne_zero_of_mul hne
  apply him
  unfold EstablishedExternalResults.wc
  rw [hc', hb', mul_div_mul_right _ _ hu0, ← Complex.ofReal_div, Complex.ofReal_im]

/-- A set in `ℂ` that is not collinear has a convex hull with nonempty interior (the Factory's
`affineSpan_eq_top_of_not_collinear`, for `ℂ`). -/
theorem interior_convexHull_nonempty_of_not_collinear {S : Set ℂ} (h : ¬ Collinear ℝ S) :
    (interior (convexHull ℝ S)).Nonempty := by
  refine interior_convexHull_nonempty_iff_affineSpan_eq_top.2 ?_
  by_contra hne
  apply h
  rw [collinear_iff_finrank_le_one]
  have hs : S.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    subst he
    exact h (collinear_empty _ _)
  have hv : vectorSpan ℝ S ≠ ⊤ := by
    intro hv
    apply hne
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hs),
      direction_affineSpan, hv]
  have := Submodule.finrank_lt hv
  rw [Complex.finrank_real_complex] at this
  omega

/-- **The frontier of `conv C` lies in the drawing of `G′`** (for a set in normal form whose core
spans the plane): a frontier point is a core point or on an open side of `conv C`, and that side is
a hull side (both ends are on the frontier, hence hull vertices by `FAMILIES:FD3`). -/
theorem IsNormalForm.mem_primeDrawing_of_frontier {A : Finset ℝ²} (hA : IsNormalForm A)
    (hint : (interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))).Nonempty) {m : ℂ}
    (hm : m ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))
    (hmi : m ∉ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))) :
    m ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A) := by
  by_cases hmS : m ∈ Erdos99.cVerts (core A)
  · unfold EstablishedExternalResults.drawing
    exact Set.mem_union_left _ (Finset.mem_coe.2 hmS)
  obtain ⟨a, b, hside, hmab⟩ := Erdos99.exists_side_of_frontier hint hm hmi hmS
  obtain ⟨haS, hbS, hab, hl⟩ := hside
  have haC : Erdos99.toC.symm a ∈ core A := Erdos99.mem_cVerts.1 haS
  have hbC : Erdos99.toC.symm b ∈ core A := Erdos99.mem_cVerts.1 hbS
  have hvw : Erdos99.toC.symm a ≠ Erdos99.toC.symm b :=
    fun h => hab (Erdos99.toC.symm.injective h)
  have hn : 0 < Complex.normSq (b - a) := Complex.normSq_pos.2 (sub_ne_zero.2 hab.symm)
  have hdet : ∀ y ∈ core A, 0 ≤ Erdos99.det2 (Erdos99.toC.symm b - Erdos99.toC.symm a)
      (y - Erdos99.toC.symm a) := by
    intro y hy
    have hyS : Erdos99.toC y ∈ Erdos99.cVerts (core A) := by
      rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
      exact hy
    have h1 := hl (Erdos99.toC y) hyS
    have h2 := Erdos99.im_wc_toC (Erdos99.toC.symm a) (Erdos99.toC.symm b) y
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at h2
    rw [h2] at h1
    have h3 := mul_nonneg h1 hn.le
    rwa [div_mul_cancel₀ _ hn.ne'] at h3
  have hd : Erdos99.toC.symm b - Erdos99.toC.symm a ≠ 0 := sub_ne_zero.2 hvw.symm
  have hfa := mem_frontier_of_halfplane haC hd hdet
  have hfb : Erdos99.toC.symm b ∈ frontier (convexHull ℝ (core A : Set ℝ²)) := by
    refine mem_frontier_of_halfplane hbC hd (fun y hy => ?_)
    have hdd : Erdos99.det2 (Erdos99.toC.symm b - Erdos99.toC.symm a)
        (Erdos99.toC.symm b - Erdos99.toC.symm a) = 0 := by
      unfold Erdos99.det2
      ring
    rw [show y - Erdos99.toC.symm b = (y - Erdos99.toC.symm a) -
      (Erdos99.toC.symm b - Erdos99.toC.symm a) by abel, Erdos99.det2_sub_right, hdd, sub_zero]
    exact hdet y hy
  have hs : Erdos99.IsCcwHullSide (core A) (Erdos99.toC.symm a) (Erdos99.toC.symm b) := by
    unfold Erdos99.IsCcwHullSide
    exact ⟨hA.mem_hullVertices_of_mem_frontier _ haC hfa,
      hA.mem_hullVertices_of_mem_frontier _ hbC hfb, hvw, hdet⟩
  have he := hullSide_mem_primeEdges hs
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at he
  refine mem_primeDrawing_of_mem_edge he ?_
  rw [EstablishedExternalResults.edgeSeg_mk]
  exact openSegment_subset_segment ℝ a b hmab

/-- **The pocket of a long hull side lies inside `conv C`** (in the interior of the convex hull of
the core, drawn in `ℂ`): the pocket holds points just inside the side, between it and a core point
strictly on its left; it misses the drawing of `G′`, which holds the frontier of `conv C`; and it is
connected. -/
theorem IsNormalForm.pocket_subset_interior {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hab : Erdos99.toC v ≠ Erdos99.toC w := ne_of_mem_edges hP (hullSide_mem_primeEdges hs)
  have hba : Erdos99.toC w - Erdos99.toC v ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨hPf, z0, hz0, ρ, hρ, hleft⟩ := hA.pocket_isLeftFace hsep hs
  obtain ⟨y, hyC, hy⟩ := hA.exists_strict_left hs hlong
  have hn : 0 < Complex.normSq (Erdos99.toC w - Erdos99.toC v) := Complex.normSq_pos.2 hba
  have hc : 0 < ((Erdos99.toC y - Erdos99.toC v) / (Erdos99.toC w - Erdos99.toC v)).im := by
    have h := Erdos99.im_wc_toC v w y
    unfold EstablishedExternalResults.wc at h
    rw [h]
    exact div_pos hy hn
  have hvS : Erdos99.toC v ∈ Erdos99.cVerts (core A) := by
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact Erdos99.mem_of_mem_hullVertices hs.1
  have hwS : Erdos99.toC w ∈ Erdos99.cVerts (core A) := by
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact Erdos99.mem_of_mem_hullVertices hs.2.1
  have hyS : Erdos99.toC y ∈ Erdos99.cVerts (core A) := by
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hyC
  have hint := interior_convexHull_nonempty_of_not_collinear
    (not_collinear_of_wc_im_ne (Finset.mem_coe.2 hvS) (Finset.mem_coe.2 hwS)
      (Finset.mem_coe.2 hyS) hab hc.ne')
  have hKc : IsCompact (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
    (Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ
  have hz0K : z0 ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hvS))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hwS)) (openSegment_subset_segment ℝ _ _ hz0)
  have h0 : ((z0 - Erdos99.toC v) / (Erdos99.toC w - Erdos99.toC v)).im = 0 :=
    (Erdos99.mem_openSegment_wc hab hz0).1
  have hyz : Erdos99.toC y - z0 ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, h0] at hc
    exact lt_irrefl _ hc
  have hnyz : 0 < ‖Erdos99.toC y - z0‖ := norm_pos_iff.2 hyz
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 (ρ / (2 * ‖Erdos99.toC y - z0‖)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact min_le_left _ _
  have htn : t * ‖Erdos99.toC y - z0‖ < ρ := by
    have h1 : t ≤ ρ / (2 * ‖Erdos99.toC y - z0‖) := by
      rw [ht]
      exact min_le_right _ _
    have h2 : ρ / (2 * ‖Erdos99.toC y - z0‖) * ‖Erdos99.toC y - z0‖ = ρ / 2 := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 hnyz.le
    linarith
  -- the point `z0 + t (y - z0)`: in `conv C`, in the pocket
  have hpK : z0 + t • (Erdos99.toC y - z0) ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) :=
    (convex_convexHull ℝ _).add_smul_sub_mem hz0K (subset_convexHull ℝ _ (Finset.mem_coe.2 hyS))
      ⟨ht0.le, ht1⟩
  have hpP : z0 + t • (Erdos99.toC y - z0) ∈ pocket A v w := by
    refine hleft _ ?_ ?_
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0]
      exact htn
    · have e1 : z0 + t • (Erdos99.toC y - z0) - Erdos99.toC v = (z0 - Erdos99.toC v) +
          (t : ℂ) * ((Erdos99.toC y - Erdos99.toC v) - (z0 - Erdos99.toC v)) := by
        rw [Complex.real_smul]
        ring
      rw [e1, add_div, Complex.add_im, h0, zero_add, mul_div_assoc, Complex.im_ofReal_mul, sub_div,
        Complex.sub_im, h0, sub_zero]
      exact mul_pos ht0 hc
  have hPD := face_subset_compl' hPf
  have hsplit : pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∪
      (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))ᶜ := by
    intro q hq
    by_cases hqK : q ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)
    · left
      by_contra hqi
      exact hPD hq (hA.mem_primeDrawing_of_frontier hint hqK hqi)
    · exact Or.inr hqK
  have hpI : z0 + t • (Erdos99.toC y - z0) ∈
      interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
    rcases hsplit hpP with h | h
    · exact h
    · exact absurd hpK h
  have hPpre : IsPreconnected (pocket A v w) := by
    obtain ⟨x, -, hx⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    rw [hx]
    exact isPreconnected_connectedComponentIn
  exact hPpre.subset_left_of_subset_union isOpen_interior hKc.isClosed.isOpen_compl
    (Set.disjoint_left.2 (fun x hx hxc => hxc (interior_subset hx))) hsplit ⟨_, hpP, hpI⟩

/-- **The pocket of a long hull side is bounded.** -/
theorem IsNormalForm.pocket_isBounded {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
    Bornology.IsBounded (pocket A v w) :=
  ((Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ).isBounded.subset
    ((hA.pocket_subset_interior hsep hs hlong).trans interior_subset)

/-- **`BAYS:B1` for the pockets** (a set in normal form with minimum distance at least 1, a hull side
longer than 1): the pocket is a bounded face of `G′`, inside `conv C` and inside the outer face of
`G`; it is the interior of a convex polygon with corners in `C`, every corner extreme (every angle
`< π`), whose sides are its boundary edges in `G′` (unit segments and hull sides), the hull side
among them; and it holds no core point and meets no unit segment. -/
theorem IsNormalForm.pocket_spec {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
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
          ∃ v' w', Erdos99.IsCcwHullSide (core A) v' w' ∧
            e = s(Erdos99.toC v', Erdos99.toC w') := by
  have hb := hA.pocket_isBounded hsep hs hlong
  have hfree := hA.pocket_free hsep hs
  obtain ⟨S, hS, hext, hFS, hbd, hside⟩ := hA.pocket_polygon hsep hs hb
  refine ⟨hA.pocket_mem_primeFaces hsep hs, hb, hA.pocket_subset_interior hsep hs hlong,
    hA.pocket_subset_outerFace hsep hs hlong, hfree.1, hfree.2.1, S, hS, hext, hFS, hbd, hside,
    fun e he => (mem_primeEdges A e).1 ?_⟩
  rw [← hbd] at he
  exact (Finset.mem_filter.1 he).1

/-- **`BAYS:B1` for the pockets of every lex-minimal optimum.** -/
theorem IsLexMinimalOptimum.pocket_spec {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : Erdos99.IsCcwHullSide (core A) v w) (hlong : 1 < dist v w) :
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
          ∃ v' w', Erdos99.IsCcwHullSide (core A) v' w' ∧
            e = s(Erdos99.toC v', Erdos99.toC w') :=
  h.isNormalForm.pocket_spec h.1.1.2.1.1 hs hlong

end Erdos99Lean
