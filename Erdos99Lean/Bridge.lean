module

public import Erdos99Lean.LexMin
public import SkeletonChain.SkeletonEHyp

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the bridge to the Factory chain

Workspace file `data/erdos-99/lean/Erdos99Lean/Bridge.lean` (stage 3, first push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file imports, and does not re-prove, theorems of the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0; parts of it are adapted
from N. Stewart's Erdos-99-Partial, Apache-2.0). The six modules used are vendored unchanged in
`data/erdos-99/lean/vendor/factory/` with their LICENSE and NOTICE. Theorems of theirs used here:
`E99.ContactMinimal.perturbation_of_unit_min`, `unit_neighbours_not_in_half_plane`,
`three_unit_neighbours`, `three_le_card_unit_neighbours` (`SkeletonChain/ContactMinimal.lean`);
`E99.Skeleton.mem_skeleton`, `mem_freePoints`, `mem_hullVertices`, `mem_skeleton_of_dist_eq_diam`,
`mem_hullVertices_skeleton_iff`, `one_lt_diam`, `skeleton_connected`
(`SkeletonChain/SkeletonEHyp.lean`). What is ours: the definitions of `Defs.lean`, the
equivalences between them and the Factory's definitions, the definition `IsNormalForm`, and the
statements below in our vocabulary.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `CHORDS:C1`, second half: every minimal optimum is in normal form, so satisfies (H):
  `IsMinimalOptimum.isNormalForm`, `IsMinimalOptimum.isStandingH`. (The first half is
  `exists_isMinimalOptimum` in `Defs.lean`.)
* `P:Theorem 3`: only the property (NF), as the definition `IsNormalForm`. The reduction of any
  optimum to a normal-form optimum is NOT here.
* `P:Proposition 5(b)`, second half, for lex-minimal optima only (the row states it for every
  normal-form optimum; that class is in `NF.lean`): `not_in_closed_half_plane`,
  `exists_three_unit_neighbours`, `three_le_unitDegree`.
* `BAYS:B3′`, the statement (St) only: the unit graph on the core of a lex-minimal optimum is
  connected: `unitGraph_core_connected`, `core_unit_chain`.
* `G2:Lemma 13 (a)–(c)`, part (a) only, for lex-minimal optima, where the component K is the whole
  core by (St): `mem_diamPoints_iff_extremePoint`, `diamPoints_eq_hullVertices_core`. (The row's
  own class, a component K of a set in normal form, is in `NF.lean`.)
* `SCOPE_G3o:L1` (already `diamPoints_subset_core` in `LexMin.lean`): the Factory's proof gives the
  same statement, `diamPoints_subset_core_factory`.

## Definitions, in plain words

* `IsNormalForm A`: the property (NF) of `P:Theorem 3`. For every velocity field `v` on the plane
  with (i) `⟨p - q, v p - v q⟩ ≥ 0` on every unit pair `p, q` of `A` and (ii) `v p = v q` on every
  diametral pair `p, q` of `A`, one has `v p = v q` on every unit pair of `A`. A pair is given by
  two points of `A` at distance 1 (unit) or at distance `diam A` (diametral). Only the values of
  `v` on `A` matter.
* `IsStandingH n A`: the standing hypotheses (H) of `g2/CHORDS.md` and `g2/NONPRODUCT.md` N0: `A`
  is an optimal `n`-set, in normal form, triangle-free. The prose also writes `D > 1`; that is a
  consequence for `n ≥ 3` (`one_lt_diam_of_triangleFree`) and is not part of the definition
  (for `n = 2` it fails for a minimal optimum: `TwoPoints.lean`).
* `unitDegree A p`: the number of points of `A` at distance 1 from `p`.

## Theorems, in plain words

The bridge (for every finite set `A` and every `n`; no hypothesis on `A`):

* `numUnitPairs_eq_factory`, `numDiamPairs_eq_factory`: our numbers of ordered unit pairs and of
  ordered diametral pairs are the Factory's `unitPairs` and `diamPairs`. Both sides count ordered
  pairs, so no factor 2 appears.
* `isOptimal_and_triangleFree_iff_factory`: `A` is a triangle-free optimal `n`-set (ours) if and
  only if `A` is a `TriangleFreeMinimizer` (theirs).
* `isMinimalOptimum_iff_factory`: `A` is a minimal optimum if and only if `A` is a
  `TriangleFreeMinimizer` with the fewest unit pairs among all of them.
* `isLexMinimalOptimum_iff_isContactMinimal`: **`A` is a lex-minimal optimum (ours) if and only
  if `A` is contact-minimal (theirs).**
* `core_eq_skeleton`, `rattlers_eq_freePoints`: our core is their skeleton, our rattlers are their
  free points.

Normal form:

* `IsMinimalOptimum.isNormalForm`: **every minimal optimum is in normal form** (`CHORDS:C1`).
* `IsLexMinimalOptimum.isNormalForm`: so is every lex-minimal optimum.
* `IsMinimalOptimum.isStandingH`: every minimal optimum satisfies (H).
* `one_lt_diam_of_triangleFree`: a triangle-free optimal `n`-set with `n ≥ 3` has diameter `> 1`.

For a lex-minimal optimum `A`:

* `not_in_closed_half_plane`: if `p` is a core point and not diametral, then for every vector
  `w ≠ 0` some unit neighbour `q` of `p` has `⟨q - p, w⟩ > 0`. So the unit neighbours of `p` lie in
  no closed half-plane bounded by a line through `p`.
* `exists_three_unit_neighbours`, `three_le_unitDegree`: such a point has three distinct unit
  neighbours; as a count, `unitDegree A p ≥ 3`.
* `unitGraph_core_connected`: the unit graph on the core (the Factory's `Erdos99.contactGraph`:
  vertices the core points, two adjacent when at distance 1) is connected.
* `core_unit_chain`: the same without graphs: any two core points are joined by a chain of core
  points with consecutive distances 1.
* `mem_diamPoints_iff_extremePoint`: a core point is diametral if and only if it is an extreme
  point of the convex hull of the core (Mathlib's `Set.extremePoints`: it lies in no open segment
  between two other points of the hull; this is the strict reading of extreme).
* `diamPoints_eq_hullVertices_core`: the set of diametral points is the Factory's set
  `Erdos99.hullVertices` of the core.
* `diamPoints_subset_core_factory`: every diametral point is a core point, from the Factory's
  theorem. The same statement as `diamPoints_subset_core`, which the pilot proved on its own.

Dialect: the site checker's (`context/checker-rules.md`), except for the two imports above
(stage 3 is private). Names of the Factory are always written in full; nothing of theirs is opened.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. The bridge between the two sets of definitions -/

/-- Our number of ordered unit pairs is the Factory's `unitPairs`. -/
theorem numUnitPairs_eq_factory (A : Finset ℝ²) :
    numUnitPairs A = E99.ContactMinimal.unitPairs A := by
  unfold numUnitPairs unitPairs E99.ContactMinimal.unitPairs
  refine congrArg Finset.card ?_
  ext z
  simp only [Finset.mem_filter]

/-- Our number of ordered diametral pairs is the Factory's `diamPairs`. -/
theorem numDiamPairs_eq_factory (A : Finset ℝ²) :
    numDiamPairs A = E99.ContactMinimal.diamPairs A := by
  unfold numDiamPairs diamPairs E99.ContactMinimal.diamPairs
  refine congrArg Finset.card ?_
  ext z
  simp only [Finset.mem_filter]

/-- A triangle-free optimal `n`-set (ours) is the same as a `TriangleFreeMinimizer` (theirs). -/
theorem isOptimal_and_triangleFree_iff_factory (n : ℕ) (A : Finset ℝ²) :
    IsOptimal n A ∧ TriangleFree A ↔ E99.ContactMinimal.TriangleFreeMinimizer n A := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩

/-- A minimal optimum (ours) is a `TriangleFreeMinimizer` with the fewest unit pairs. -/
theorem isMinimalOptimum_iff_factory (n : ℕ) (A : Finset ℝ²) :
    IsMinimalOptimum n A ↔
      E99.ContactMinimal.TriangleFreeMinimizer n A ∧
        ∀ B : Finset ℝ², E99.ContactMinimal.TriangleFreeMinimizer n B →
          E99.ContactMinimal.unitPairs A ≤ E99.ContactMinimal.unitPairs B := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(isOptimal_and_triangleFree_iff_factory n A).1 ⟨h1, h2⟩, fun B hB => ?_⟩
    obtain ⟨hB1, hB2⟩ := (isOptimal_and_triangleFree_iff_factory n B).2 hB
    rw [← numUnitPairs_eq_factory, ← numUnitPairs_eq_factory]
    exact h3 B hB1 hB2
  · rintro ⟨h1, h2⟩
    obtain ⟨hA1, hA2⟩ := (isOptimal_and_triangleFree_iff_factory n A).2 h1
    refine ⟨hA1, hA2, fun B hB1 hB2 => ?_⟩
    rw [numUnitPairs_eq_factory, numUnitPairs_eq_factory]
    exact h2 B ((isOptimal_and_triangleFree_iff_factory n B).1 ⟨hB1, hB2⟩)

/-- **The bridge.** Our lex-minimal optimum is the Factory's contact-minimal triangle-free
minimizer. -/
theorem isLexMinimalOptimum_iff_isContactMinimal (n : ℕ) (A : Finset ℝ²) :
    IsLexMinimalOptimum n A ↔ E99.ContactMinimal.IsContactMinimal n A := by
  constructor
  · rintro ⟨hmin, hlex⟩
    obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 hmin
    refine ⟨hT, fun B hB => ⟨hU B hB, fun hBA => ?_⟩⟩
    have hBmin : IsMinimalOptimum n B :=
      (isMinimalOptimum_iff_factory n B).2 ⟨hB, fun B' hB' => by rw [hBA]; exact hU B' hB'⟩
    rw [← numDiamPairs_eq_factory, ← numDiamPairs_eq_factory]
    exact hlex B hBmin
  · rintro ⟨hT, hall⟩
    have hmin : IsMinimalOptimum n A :=
      (isMinimalOptimum_iff_factory n A).2 ⟨hT, fun B hB => (hall B hB).1⟩
    refine ⟨hmin, fun B hB => ?_⟩
    obtain ⟨hBT, hBU⟩ := (isMinimalOptimum_iff_factory n B).1 hB
    rw [numDiamPairs_eq_factory, numDiamPairs_eq_factory]
    exact (hall B hBT).2 (le_antisymm (hBU A hT) (hall B hBT).1)

/-- Our core is the Factory's skeleton (for every finite set). -/
theorem core_eq_skeleton (A : Finset ℝ²) : core A = E99.Skeleton.skeleton A := by
  ext p
  rw [mem_core, E99.Skeleton.mem_skeleton]

/-- Our rattlers are the Factory's free points (for every finite set). -/
theorem rattlers_eq_freePoints (A : Finset ℝ²) : rattlers A = E99.Skeleton.freePoints A := by
  ext p
  rw [mem_rattlers, E99.Skeleton.mem_freePoints]

/- ### 2. Normal form -/

/-- The property (NF) of `P:Theorem 3`: every velocity field that is non-negative on the unit
pairs (i) and equal at the two ends of every diametral pair (ii) is equal at the two ends of every
unit pair. -/
def IsNormalForm (A : Finset ℝ²) : Prop :=
  ∀ v : ℝ² → ℝ²,
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q)) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set ℝ²) → v p = v q) →
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q

/-- The standing hypotheses (H) of `g2/CHORDS.md` (`g2/NONPRODUCT.md` N0): an optimal `n`-set in
normal form with no unit triangle. -/
def IsStandingH (n : ℕ) (A : Finset ℝ²) : Prop :=
  IsOptimal n A ∧ IsNormalForm A ∧ TriangleFree A

/-- **`CHORDS:C1`, second half.** Every minimal optimum is in normal form. -/
theorem IsMinimalOptimum.isNormalForm {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) :
    IsNormalForm A := by
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 h
  intro v hunit hdiam
  exact E99.ContactMinimal.perturbation_of_unit_min hT hU v hunit
    (fun p hp q hq hpq => Or.inl (hdiam p hp q hq hpq))

/-- Every lex-minimal optimum is in normal form. -/
theorem IsLexMinimalOptimum.isNormalForm {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) : IsNormalForm A :=
  h.1.isNormalForm

/-- **`CHORDS:C1`, last clause.** Every minimal optimum satisfies (H). -/
theorem IsMinimalOptimum.isStandingH {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) :
    IsStandingH n A :=
  ⟨h.1, h.isNormalForm, h.2.1⟩

/-- A triangle-free optimal `n`-set with `n ≥ 3` has diameter greater than 1. -/
theorem one_lt_diam_of_triangleFree (n : ℕ) (A : Finset ℝ²) (h1 : IsOptimal n A)
    (h2 : TriangleFree A) (hn : 3 ≤ n) : 1 < Metric.diam (A : Set ℝ²) :=
  E99.Skeleton.one_lt_diam ((isOptimal_and_triangleFree_iff_factory n A).1 ⟨h1, h2⟩) hn

/- ### 3. Registry rows restated on the Factory's theorems, for a lex-minimal optimum -/

/-- The number of unit neighbours of `p` in `A`. -/
noncomputable def unitDegree (A : Finset ℝ²) (p : ℝ²) : ℕ :=
  (A.filter (fun q => dist p q = 1)).card

/-- **`P:Proposition 5(b)`, second half (lex-minimal optima).** The unit neighbours of a
non-diametral core point `p` lie in no closed half-plane through `p`: for every `w ≠ 0` some unit
neighbour `q` has `⟨q - p, w⟩ > 0`. -/
theorem not_in_closed_half_plane {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (p : ℝ²) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) (w : ℝ²) (hw : w ≠ 0) :
    ∃ q ∈ A, dist p q = 1 ∧ 0 < inner ℝ (q - p) w := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  obtain ⟨hpA, hpu⟩ := (mem_core A p).1 hp
  exact E99.ContactMinimal.unit_neighbours_not_in_half_plane hc hpA
    (fun q hq hpq => hpd ((mem_diamPoints A p).2 ⟨hpA, q, hq, hpq⟩)) hpu w hw

/-- **`P:Proposition 5(b)`, second half (lex-minimal optima).** A non-diametral core point has
three distinct unit neighbours. -/
theorem exists_three_unit_neighbours {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (p : ℝ²) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist p a = 1 ∧ dist p b = 1 ∧ dist p c = 1 := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  obtain ⟨hpA, hpu⟩ := (mem_core A p).1 hp
  exact E99.ContactMinimal.three_unit_neighbours hc hpA
    (fun q hq hpq => hpd ((mem_diamPoints A p).2 ⟨hpA, q, hq, hpq⟩)) hpu

/-- The same as a count: a non-diametral core point has unit degree at least 3. -/
theorem three_le_unitDegree {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (p : ℝ²) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) : 3 ≤ unitDegree A p := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hpa, hpb, hpc⟩ :=
    exists_three_unit_neighbours h p hp hpd
  unfold unitDegree
  exact Finset.two_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hpa⟩,
    b, Finset.mem_filter.mpr ⟨hb, hpb⟩, c, Finset.mem_filter.mpr ⟨hc, hpc⟩, hab, hac, hbc⟩

/-- **`BAYS:B3′`, statement (St).** The unit graph on the core of a lex-minimal optimum is
connected. The graph is the Factory's `Erdos99.contactGraph`: its vertices are the core points,
and two of them are adjacent when their distance is 1. -/
theorem unitGraph_core_connected {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) :
    (Erdos99.contactGraph (core A)).Connected := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  rw [core_eq_skeleton]
  exact E99.Skeleton.skeleton_connected hc

/-- (St) without graphs: any two core points of a lex-minimal optimum are joined by a chain of
core points with consecutive distances 1. -/
theorem core_unit_chain {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (p q : ℝ²)
    (hp : p ∈ core A) (hq : q ∈ core A) :
    Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q := by
  have hconn := unitGraph_core_connected h
  have key : ∀ x y : core A, (Erdos99.contactGraph (core A)).Reachable x y →
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1)
        x.1 y.1 := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons x y z hadj _ ih =>
      have hd : dist (x : ℝ²) y = 1 := hadj
      exact Relation.ReflTransGen.head ⟨x.2, y.2, hd⟩ ih
  exact key ⟨p, hp⟩ ⟨q, hq⟩ (hconn.preconnected _ _)

/-- **`G2:Lemma 13 (a)–(c)`, part (a) (lex-minimal optima).** A core point is diametral if and
only if it is an extreme point of the convex hull of the core. -/
theorem mem_diamPoints_iff_extremePoint {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (p : ℝ²) (hp : p ∈ core A) :
    p ∈ diamPoints A ↔ p ∈ Set.extremePoints ℝ (convexHull ℝ (core A : Set ℝ²)) := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  have h1 := E99.Skeleton.mem_hullVertices_skeleton_iff hc (x := p)
  rw [E99.Skeleton.mem_hullVertices, ← core_eq_skeleton] at h1
  rw [mem_diamPoints]
  constructor
  · intro hd
    exact (h1.2 hd).2
  · intro he
    exact h1.1 ⟨hp, he⟩

/-- The diametral points of a lex-minimal optimum are the Factory's hull vertices of the core:
the core points that are extreme points of the convex hull of the core. -/
theorem diamPoints_eq_hullVertices_core {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) :
    diamPoints A = Erdos99.hullVertices (core A) := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  ext p
  rw [core_eq_skeleton, E99.Skeleton.mem_hullVertices_skeleton_iff hc, mem_diamPoints]

/-- `SCOPE_G3o:L1` again, from the Factory's theorem: every diametral point of a lex-minimal
optimum is a core point. The statement is that of `diamPoints_subset_core`. -/
theorem diamPoints_subset_core_factory (n : ℕ) (A : Finset ℝ²) (h : IsLexMinimalOptimum n A) :
    diamPoints A ⊆ core A := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  intro p hp
  obtain ⟨hpA, q, hq, hpq⟩ := (mem_diamPoints A p).1 hp
  rw [core_eq_skeleton]
  exact (E99.Skeleton.mem_skeleton_of_dist_eq_diam hc hpA hq hpq).1

end Erdos99Lean
