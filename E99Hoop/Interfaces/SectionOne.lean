module

public import E99Hoop.Frame
public import Erdos99Lean.OuterPockets

@[expose] public section

/-!
# Interface: Section 1, the reduction to the bare hoop, in three parts

`F` is the hull of the core; its vertices are the points in diametral pairs, `diamPoints A` (Proposition 1.4 (a)). The cells are the
bounded faces of the unit graph of the core with the added sides, `primeFaces A` (as open sets, in `ℂ`).

* `OneLargeCell` (Lemma 1.18 (A) with Propositions 1.19, 1.25): one cell is nearly the whole disk, and has nearly as many sides as `F`;
* `CommonCorner` (Proposition 1.31): this cell and `F` have a common vertex;
* `HoopOfCommonCorner` (Lemma 1.26): then `A` is a bare hoop.

`section1_of_parts`: the three give `Section1`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/-- **Section 1 (Proposition 1.3)**: for large `n` every lex-minimal optimum is a bare hoop. -/
def Section1 : Prop := ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ A : Finset ℝ², Erdos99Lean.IsLexMinimalOptimum n A → Erdos99Lean.IsBareHoop A

/-- `P` is the set of the corners of a cell of `A` that is a disk of the diameter of `A` round `o`, up to the share `κ`; `A` lies in such a disk; and
the number of sides of `F` is at most the number of sides of the cell, up to the share `κ` of the diameter. -/
def LargeCell (κ : ℝ) (A : Finset ℝ²) (o : ℝ²) (P : Finset ℂ) : Prop :=
  interior (convexHull ℝ (P : Set ℂ)) ∈ Erdos99Lean.primeFaces A ∧
    (∀ s ∈ P, s ∈ Set.extremePoints ℝ (convexHull ℝ (P : Set ℂ))) ∧
    Metric.closedBall (Erdos99.toC o) ((1 - κ) * (Metric.diam (A : Set ℝ²) / 2)) ⊆ convexHull ℝ (P : Set ℂ) ∧
    (A : Set ℝ²) ⊆ Metric.closedBall o ((1 + κ) * (Metric.diam (A : Set ℝ²) / 2)) ∧
    ((Erdos99Lean.edgesT A).card : ℝ) - P.card ≤ κ * Metric.diam (A : Set ℝ²)

theorem LargeCell.mono {κ κ' : ℝ} {A : Finset ℝ²} {o : ℝ²} {P : Finset ℂ} (h : LargeCell κ A o P) (hκ : κ ≤ κ') : LargeCell κ' A o P := by
  have hd : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  refine ⟨h.1, h.2.1, (Metric.closedBall_subset_closedBall ?_).trans h.2.2.1, h.2.2.2.1.trans (Metric.closedBall_subset_closedBall ?_), h.2.2.2.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right hκ hd

/-- **I3 (1.4 to 1.7)**: one large cell. -/
def OneLargeCell : Prop :=
  ∀ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², Erdos99Lean.IsLexMinimalOptimum n A → ∃ (o : ℝ²) (P : Finset ℂ), LargeCell κ A o P

/-- **Proposition 1.31 (1.8.2 to 1.9)**: the large cell and `F` have a common vertex. -/
def CommonCorner : Prop :=
  ∃ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², Erdos99Lean.IsLexMinimalOptimum n A → ∀ (o : ℝ²) (P : Finset ℂ), LargeCell κ A o P →
    ∃ z ∈ Erdos99Lean.diamPoints A, Erdos99.toC z ∈ P

/-- **Lemma 1.26**: with a common vertex `A` is a bare hoop. -/
def HoopOfCommonCorner : Prop :=
  ∃ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², Erdos99Lean.IsLexMinimalOptimum n A → ∀ (o : ℝ²) (P : Finset ℂ), LargeCell κ A o P →
    (∃ z ∈ Erdos99Lean.diamPoints A, Erdos99.toC z ∈ P) → Erdos99Lean.IsBareHoop A

/-- **The proof of Proposition 1.3 from its parts.** -/
theorem section1_of_parts (h1 : OneLargeCell) (h2 : CommonCorner) (h3 : HoopOfCommonCorner) : Section1 := by
  obtain ⟨κ₂, hκ₂, N₂, h2⟩ := h2
  obtain ⟨κ₃, hκ₃, N₃, h3⟩ := h3
  obtain ⟨N₁, h1⟩ := h1 (min κ₂ κ₃) (lt_min hκ₂ hκ₃)
  refine ⟨max N₁ (max N₂ N₃), fun n hn A hA => ?_⟩
  obtain ⟨o, P, hP⟩ := h1 n ((le_max_left _ _).trans hn) A hA
  refine h3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) A hA o P (hP.mono (min_le_right _ _)) ?_
  exact h2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) A hA o P (hP.mono (min_le_left _ _))

end

end E99Hoop
