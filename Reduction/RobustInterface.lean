/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib
public import SkeletonChain.Interface

@[expose] public section

/-!
# The robust form of Theorem E: what its interface adds to the frozen interface

Experiment E-45 of the Erdős 99 workstream. The robust chain of experiment E-29
(the files archive of experiment E-29, `RobustE/`) starts from its own `Interface.lean`, a changed copy
of `Interface.lean`. That copy declares `Erdos99.Plane`, `IsSeparated`, `diam`,
`HasUnitTriangle`, `unitEdges`, `diamPairs`, `hullVertices` and `contactGraph` a second time and
uses the names `Erdos99.EHyp` and `Erdos99.TheoremE` for other statements, so it cannot be
imported together with the files for the skeleton, which are built on the frozen interface.

This file imports the frozen interface (module `SkeletonChain.Interface`) and declares only the three things that E-29's interface adds,
under new names:
* `Erdos99.deficitK` (the number 19), as in E-29;
* `Erdos99.EHypR`: E-29's structure `EHyp`, seven fields, H3 with the deficit `deficitK * D`;
* `Erdos99.TheoremER`: E-29's `TheoremE`, the statement for `EHypR`.
The text of the three declarations is cut from E-29's `Interface.lean` by the script
`make_robust_on_interface.py`; only the two names are changed. The eight definitions of the
frozen interface are used as they are, so the hypotheses of the robust theorem and the
conclusions of the files for the skeleton are written in the same declarations.
-/

section RobustInterface

open scoped BigOperators Real
open Filter

noncomputable section

open Classical

namespace Erdos99

/-- E-29. The deficit that the density hypothesis H3 may have, in units of the diameter:
H3 is weakened from `c * D ^ 2 ≤ n` to `c * D ^ 2 ≤ n + deficitK * D`. -/
def deficitK : ℝ := 19

/-- The hypotheses of Theorem E (the project log E-03, section 2) that the proof needs, for a finite set
`X` of the plane: H1, H2, H3 with a deficit, the first half of H4, H5, H6 and H8.  E-29: H7 (pinned
count) and the second half of H4 (boundary points are ends of diametral pairs) are not among the
fields; the proof does not need them. Notation of E-03: `n = X.card`, `D = diam X`, `m = (unitEdges X).card`,
`t = (diamPairs X).card`, `b = (hullVertices X).card`. -/
structure EHypR (X : Finset Plane) : Prop where
  /-- H1 (separation): distinct points are at distance at least 1. -/
  separated : IsSeparated X
  /-- H2: no three points pairwise at distance 1. -/
  noUnitTriangle : ¬ HasUnitTriangle X
  /-- H3 with a deficit (E-29): `c * D ^ 2 ≤ n + deficitK * D` with `c = π / (2 * √3)` and
  `deficitK = 19`.  (In E-26 and in the project log E-03 this field is `c * D ^ 2 ≤ n`.) -/
  density : π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ) + deficitK * diam X
  /-- H4, first half: `X` is not contained in a line. -/
  notCollinear : ¬ Collinear ℝ (X : Set Plane)
  /-- H5 (interior fan): if `x ∈ X` is not a hull vertex, no closed half-plane bounded by a line
  through `x` contains all unit neighbours of `x`: for every direction `ν ≠ 0` some unit neighbour
  `y` has `⟪y - x, ν⟫ > 0`. -/
  fan : ∀ x ∈ X, x ∉ hullVertices X → ∀ ν : Plane, ν ≠ 0 →
    ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν
  /-- H6: the unit graph is connected. -/
  connected : (contactGraph X).Connected
  /-- H8 (row count): `2 * n ≤ m + t + 2`. -/
  rowCount : 2 * X.card ≤ (unitEdges X).card + (diamPairs X).card + 2

/-- Theorem E, the statement: there is `N` such that no finite set `X` of the plane with at least
`N` points has H1 to H8. -/
def TheoremER : Prop :=
  ∃ N : ℕ, ∀ X : Finset Plane, N ≤ X.card → ¬ EHypR X


end Erdos99
end

end RobustInterface
