module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Erdős Problem 99, for all large `n`

Erdős asked (<https://www.erdosproblems.com/99>): let `A` be a set of `n` points in the plane with minimum distance equal to 1, chosen
so that its diameter is as small as possible. If `n` is sufficiently large, must `A` contain three points which form an equilateral
triangle of side 1?

The theorem below says yes. Everything in it is Mathlib's: the plane is `EuclideanSpace ℝ (Fin 2)`, `dist` is the Euclidean distance,
`Metric.diam` the diameter (the largest distance between two points of a finite set), `Finset.card` the number of points.
It gives no explicit value of `N`, and says nothing about small `n`.
-/

namespace ErdosProblem99

/-- The minimum distance of the finite set `A` in the plane is exactly 1: any two different points of `A` are at distance at least 1,
and some two points of `A` are at distance 1. -/
def MinDistOne (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) ∧ ∃ p ∈ A, ∃ q ∈ A, dist p q = 1

/-- **Erdős Problem 99, answered for all large `n`.** There is an `N` such that for every `n ≥ N` and every set `A` of `n` points in the
plane with minimum distance 1 the following holds. If no set `B` of `n` points with minimum distance 1 has a smaller diameter than `A`,
then `A` contains three points whose three distances are all 1. -/
theorem erdos_99 :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → MinDistOne A →
      (∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card = n → MinDistOne B →
        Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
  sorry

end ErdosProblem99
