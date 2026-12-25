/-
The two definitions, the statement, the notation `ℝ²` and the two instances below are taken from formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
`FormalConjectures/ErdosProblems/99.lean` and `FormalConjecturesForMathlib/Geometry/2d.lean`).
Copyright 2025, 2026 The Formal Conjectures Authors. Apache License 2.0.
Changed: the statement is a definition (`Erdos99.Statement`) where formal-conjectures has a theorem with an open proof.
-/
module

public import Mathlib

@[expose] public section

/-! # Erdős 99: the statement, without a dependency on formal-conjectures -/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

/-- Oriented angles make sense in 2d. -/
noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Module.Basis.orientation <| PiLp.basisFun 2 _ _⟩

/-- Two dimensional euclidean space is two-dimensional. -/
instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace Erdos99

open Set Metric EuclideanGeometry

/-- A set has minimum distance $1$ if all pairwise distances are at least $1$,
and the minimum is achieved. -/
def HasMinDist1 (A : Finset ℝ²) : Prop :=
  (∀ᵉ (p ∈ A) (q ∈ A), p ≠ q → dist p q ≥ 1) ∧
  (∃ᵉ (p ∈ A) (q ∈ A), dist p q = 1)

/-- Three points form an equilateral triangle of side length 1. -/
def FormsEquilateralTriangle (p q r : ℝ²) : Prop :=
  dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1

/-- For all sufficiently large n, any set of n points with minimum distance $1$
that minimizes diameter contains an equilateral triangle of side length 1. -/
abbrev Statement : Prop :=
    ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → HasMinDist1 A →
      (IsMinOn (fun B: Finset ℝ² => diam (B : Set ℝ²)) {B : Finset ℝ² | B.card = n ∧ HasMinDist1 B} A) →
      ∃ᵉ (p ∈ A) (q ∈ A) (r ∈ A), FormsEquilateralTriangle p q r

end Erdos99
