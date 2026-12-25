module

public import Erdos99Lean.PlaneStatement
public import E99Hoop.Final.Main
public import E99Hoop.Final.Certificate

@[expose] public section

/-! # Erdős Problem 99, for all large `n`: the proof

The definition and the statement stand here word for word as in `Challenge.lean`. The proof is `E99Hoop.Final.erdos_99_of_waveData` applied to the
certificate `E99Hoop.Final.waveData`; its statement `Erdos99.Statement` (`Erdos99Lean/PlaneStatement.lean`) is the one of formal-conjectures; the two say the same. -/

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
  obtain ⟨N, h⟩ := Filter.eventually_atTop.1 (E99Hoop.Final.erdos_99_of_waveData E99Hoop.Final.waveData)
  exact ⟨N, fun n hn A hc hA hm => h n hn A hc hA fun B hB => hm B hB.1 hB.2⟩

end ErdosProblem99
