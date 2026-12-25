module

public import Erdos99Lean.DiamBounds

@[expose] public section

/-! Lean scoping 4: the frame. From Theorem 0.1 of CHAIN.md, or from the two halves of its proof, to the formal-conjectures
statement `Erdos99.erdos_99`. Sketch by helper h1, completed. Nothing here proves a half. -/

open scoped EuclideanGeometry

namespace Erdos99Lean

/-- Road 1: from Theorem 0.1 word for word (competitors need least distance at least 1 only). -/
theorem erdos_99_of_theorem01
    (h : ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ A : Finset ℝ², A.card = n →
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
      (∀ B : Finset ℝ², B.card = n → (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) →
        Metric.diam (A : Set ℝ²) ≤ Metric.diam (B : Set ℝ²)) → HasUnitTriangle A) :
    Erdos99.Statement := by
  obtain ⟨n₂, h⟩ := h
  rw [erdos_99_iff_isOptimal]
  filter_upwards [Filter.eventually_ge_atTop n₂] with n hn A hA
  exact h n hn A hA.1 (fun p hp q hq hpq => hA.2.1.1 p hp q hq hpq)
    (fun B hB hsep => hA.diam_le_of_separated hB hsep)

/-- A bare hoop (CHAIN.md, 0.2): corners `v 0, …, v (k-1)` counterclockwise, all sides 1, all other points strictly to the left
of every side, unit pairs only the sides, every corner in a diametral pair. -/
def IsBareHoop (A : Finset ℝ²) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) ∧
  ∃ k : ℕ, 3 ≤ k ∧ ∃ v : ZMod k → ℝ², Function.Injective v ∧ (∀ i, v i ∈ A) ∧
    (∀ i, dist (v i) (v (i + 1)) = 1) ∧
    (∀ i, ∀ p ∈ A, p ≠ v i → p ≠ v (i + 1) →
      0 < (v (i + 1) 0 - v i 0) * (p 1 - v i 1) - (v (i + 1) 1 - v i 1) * (p 0 - v i 0)) ∧
    (∀ i, ∃ p ∈ A, dist (v i) p = Metric.diam (A : Set ℝ²)) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∃ i, (p = v i ∧ q = v (i + 1)) ∨ (q = v i ∧ p = v (i + 1)))

/-- Road 2: the two halves of the proof give the statement. `h1` is Section 1 for lex-minimal optima, `h2` is Sections 2 to 9. -/
theorem erdos_99_of_halves
    (h1 : ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ A : Finset ℝ², IsLexMinimalOptimum n A → IsBareHoop A)
    (h2 : ∃ D₀ : ℝ, ∀ (n : ℕ) (A : Finset ℝ²), IsMinimalOptimum n A → IsBareHoop A →
      Metric.diam (A : Set ℝ²) < D₀) :
    Erdos99.Statement := by
  obtain ⟨n₁, h1⟩ := h1
  obtain ⟨D₀, h2⟩ := h2
  rw [erdos_99_iff_isOptimal]
  have hD : ∀ᶠ n : ℕ in Filter.atTop, D₀ + 2 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
    have hc : (0 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by positivity
    have ht : Filter.Tendsto (fun n : ℕ => 2 * Real.sqrt 3 * (n : ℝ) / Real.pi) Filter.atTop Filter.atTop := by
      refine ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc).congr (fun n => ?_)
      ring
    exact (Real.tendsto_sqrt_atTop.comp ht).eventually_ge_atTop (D₀ + 2)
  filter_upwards [Filter.eventually_ge_atTop n₁, hD] with n hn hDn A hA
  by_contra htri
  obtain ⟨B, hB⟩ := exists_isLexMinimalOptimum n ⟨A, hA, htri⟩
  have h3 := h2 n B hB.isMinimalOptimum (h1 n hn B hB)
  have h4 := hB.isMinimalOptimum.isOptimal.sqrt_sub_two_le_diam
  linarith


end Erdos99Lean
