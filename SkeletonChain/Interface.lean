/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
/-
This file contains declarations and passages of
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean (lines 27 to 50 and 388 to 400)
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: the eight definitions Plane, IsSeparated, diam, HasUnitTriangle, unitEdges, diamPairs,
hullVertices and contactGraph are copied without change; all other text of this file is new.
-/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib

@[expose] public section

/-!
# Theorem E: the interface

Vocabulary, hypotheses and statement of "Theorem E" (the project log E-03, section 2): for all large `n`
no finite set `X` of the plane with `n` points has the eight properties H1 to H8.

The definitions `Plane`, `IsSeparated`, `diam`, `HasUnitTriangle`, `unitEdges`, `diamPairs`,
`hullVertices` and `contactGraph` are copied without change from N. Stewart's Lean development
`Erdos-99-Partial` (commit `d2bab08`, file `Erdos99Proof/Core01.lean`, lines 27 to 50 and 388 to 400),
in the same namespace and under the same `open` lines, so that his proofs apply to them.

`EHyp X` bundles H1 to H8 for one finite set `X`. `TheoremE` is the statement. This file proves
nothing; the proof of `TheoremE` is in the other files of this directory.
-/

section Interface

open scoped BigOperators Real
open Filter

noncomputable section

open Classical

namespace Erdos99

/-- The plane. The same type as `ℝ²` of formal-conjectures. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- All distances between distinct points of `X` are at least 1. -/
def IsSeparated (X : Finset Plane) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y

/-- The diameter of a finite set. -/
def diam (X : Finset Plane) : ℝ := Metric.diam (X : Set Plane)

/-- Three points of `X` pairwise at distance 1. -/
def HasUnitTriangle (X : Finset Plane) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, dist a b = 1 ∧ dist b c = 1 ∧ dist a c = 1

/-- The unordered pairs of points of `X` at distance exactly 1. -/
def unitEdges (X : Finset Plane) : Finset (Sym2 Plane) :=
  ((X ×ˢ X).filter (fun p => dist p.1 p.2 = 1)).image (fun p => s(p.1, p.2))

/-- The unordered pairs of distinct points of `X` at distance `diam X`. -/
def diamPairs (X : Finset Plane) : Finset (Sym2 Plane) :=
  ((X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ dist p.1 p.2 = diam X)).image (fun p => s(p.1, p.2))

/-- The points of `X` that are extreme points of the convex hull of `X`. -/
def hullVertices (X : Finset Plane) : Finset Plane :=
  X.filter (fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set Plane)))

/-- The unit graph on `X`: two points are adjacent if their distance is exactly 1. -/
def contactGraph (X : Finset Plane) : SimpleGraph X where
  Adj x y := dist (x : Plane) y = 1
  symm := ⟨fun x y h => by simpa [dist_comm] using h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The hypotheses H1 to H8 of Theorem E (the project log E-03, section 2) for a finite set `X` of the
plane. Notation of E-03: `n = X.card`, `D = diam X`, `m = (unitEdges X).card`,
`t = (diamPairs X).card`, `b = (hullVertices X).card`. -/
structure EHyp (X : Finset Plane) : Prop where
  /-- H1 (separation): distinct points are at distance at least 1. -/
  separated : IsSeparated X
  /-- H2: no three points pairwise at distance 1. -/
  noUnitTriangle : ¬ HasUnitTriangle X
  /-- H3 (`n` against `D`): `c * D ^ 2 ≤ n` with `c = π / (2 * √3)`. -/
  density : π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ)
  /-- H4, first half: `X` is not contained in a line. -/
  notCollinear : ¬ Collinear ℝ (X : Set Plane)
  /-- H4, second half: every point of `X` on the boundary of the convex hull of `X` is an endpoint
  of a pair at distance `D`. -/
  boundary : ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → ∃ y ∈ X, dist x y = diam X
  /-- H5 (interior fan): if `x ∈ X` is not a hull vertex, no closed half-plane bounded by a line
  through `x` contains all unit neighbours of `x`: for every direction `ν ≠ 0` some unit neighbour
  `y` has `⟪y - x, ν⟫ > 0`. -/
  fan : ∀ x ∈ X, x ∉ hullVertices X → ∀ ν : Plane, ν ≠ 0 →
    ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν
  /-- H6: the unit graph is connected. -/
  connected : (contactGraph X).Connected
  /-- H7 (pinned count): if `b < n`, then `2 * (n - b) + 1 + m_hh ≤ m`, where `m_hh` is the number
  of unit pairs joining two hull vertices. -/
  pinnedCount : (hullVertices X).card < X.card →
    2 * (X.card - (hullVertices X).card) + 1 +
      ((unitEdges X).filter (fun e => ∀ x ∈ e, x ∈ hullVertices X)).card ≤ (unitEdges X).card
  /-- H8 (row count): `2 * n ≤ m + t + 2`. -/
  rowCount : 2 * X.card ≤ (unitEdges X).card + (diamPairs X).card + 2

/-- Theorem E, the statement: there is `N` such that no finite set `X` of the plane with at least
`N` points has H1 to H8. -/
def TheoremE : Prop :=
  ∃ N : ℕ, ∀ X : Finset Plane, N ≤ X.card → ¬ EHyp X

end Erdos99
end

end Interface
