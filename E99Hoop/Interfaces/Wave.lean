module

public import E99Hoop.Basic

@[expose] public section

/-!
# Interface: the wave function, the condition (C), the certificate (Sections 3.1, 3.2 of the text)

A wave function gives a real number to every oriented segment. `CondC Φ` is the text's condition (C). `Wave θ o Φ P C` is what
Proposition 3.3 gives for one frame, the lattice `unitLattice θ o`. `ExistsWave b` is Proposition 3.3 with Corollary 3.6: for every
frame and every unit vector `ν` there is a wave function whose vector `P` has `⟨P, ν⟩ ≥ b`; the text's `b` is .2044.
From Lean push HWAVE; used by Section 3.3, 6 and the boxes of GAIN30.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/-- **(C)**: the counterclockwise sum of `Φ` round every admissible triangle, in every position and turn, is at most its excess. -/
def CondC (Φ : ℝ² → ℝ² → ℝ) : Prop :=
  ∀ p q r : ℝ², Admissible p q r → Ccw p q r → Φ p q + Φ q r + Φ r p ≤ ex p q r

/-- What Proposition 3.3 gives for the frame lattice `unitLattice θ o`. The one constant `C` serves (c), (c′) and (d). -/
structure Wave (θ : ℝ) (o : ℝ²) (Φ : ℝ² → ℝ² → ℝ) (P : ℝ²) (C : ℝ) : Prop where
  /-- antisymmetry -/
  odd : ∀ p q, Φ q p = -Φ p q
  /-- (d), size -/
  bdd : ∀ p q, dist p q ≤ 2 → |Φ p q| ≤ C
  /-- (d), smoothness near unit length -/
  lip : ∀ p q p' q', dist p q ∈ Set.Icc (3 / 4) (5 / 4) → dist p' q' ∈ Set.Icc (3 / 4) (5 / 4) →
    |Φ p q - Φ p' q'| ≤ C * (dist p p' + dist q q')
  /-- (C) -/
  cond : CondC Φ
  /-- (b), for one unit step in the frame lattice: linear, with the vector `P` -/
  frame : ∀ p ∈ unitLattice θ o, ∀ q ∈ unitLattice θ o, dist p q = 1 → Φ p q = inner ℝ P (J (q - p))
  /-- (c): on a lattice turned against the frame `Φ` is the difference of a function bounded by `C/ω` -/
  turned : ∀ (θ' : ℝ) (o' : ℝ²), 0 < tiltDist θ' θ →
    ∃ f : ℝ² → ℝ, (∀ z, |f z| ≤ C / tiltDist θ' θ) ∧
      ∀ p ∈ unitLattice θ' o', ∀ q ∈ unitLattice θ' o', dist p q = 1 → Φ p q = f q - f p
  /-- (c′) with weights: a chain of unit steps whose directions `t j` increase, within one full turn, and keep the distance `ζ` from the
  rows of the frame. With `ψ = 1` it is the text's bound `C/ζ`. -/
  chain : ∀ (z : ℕ → ℝ²) (t : ℕ → ℝ) (m : ℕ) (ζ : ℝ), 0 < ζ → (∀ j < m, z (j + 1) = z j + e (t j)) →
    (∀ i j, i ≤ j → j < m → t i ≤ t j) → (∀ j < m, t j ≤ t 0 + 2 * π) → (∀ j < m, ζ ≤ tiltDist (t j) θ) →
    ∀ ψ : ℕ → ℝ, |∑ j ∈ Finset.range m, ψ j * Φ (z j) (z (j + 1))| ≤
      C / ζ * (|ψ 0| + ∑ j ∈ Finset.range m, |ψ (j + 1) - ψ j|)

/-- **Hypothesis (B)**: one constant `C`, and for every unit lattice as frame and every unit vector `ν` a wave function with flux at least
`b` across `ν`. (Proposition 3.3, Corollary 3.6.) -/
def ExistsWave (b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (θ : ℝ) (o ν : ℝ²), ‖ν‖ = 1 → ∃ (Φ : ℝ² → ℝ² → ℝ) (P : ℝ²), Wave θ o Φ P C ∧ b ≤ inner ℝ P ν

/-- (b) along a path of unit steps in the frame lattice: only the ends count. -/
theorem Wave.path {θ : ℝ} {o : ℝ²} {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} {C : ℝ} (h : Wave θ o Φ P C) (z : ℕ → ℝ²) (m : ℕ)
    (hz : ∀ j ≤ m, z j ∈ unitLattice θ o) (h1 : ∀ j < m, dist (z j) (z (j + 1)) = 1) :
    ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1)) = inner ℝ P (J (z m - z 0)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hz j (by omega)) (fun j hj => h1 j (by omega)),
      h.frame _ (hz m (by omega)) _ (hz (m + 1) le_rfl) (h1 m (by omega)), ← inner_add_right, ← J_add]
    congr 2
    abel

/-- (c) along a path of unit steps in a turned lattice: bounded, whatever its length. -/
theorem Wave.turned_path {θ : ℝ} {o : ℝ²} {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} {C : ℝ} (h : Wave θ o Φ P C) (θ' : ℝ) (o' : ℝ²)
    (hω : 0 < tiltDist θ' θ) (z : ℕ → ℝ²) (m : ℕ) (hz : ∀ j ≤ m, z j ∈ unitLattice θ' o')
    (h1 : ∀ j < m, dist (z j) (z (j + 1)) = 1) :
    |∑ j ∈ Finset.range m, Φ (z j) (z (j + 1))| ≤ 2 * (C / tiltDist θ' θ) := by
  obtain ⟨f, hf, hΦ⟩ := h.turned θ' o' hω
  have hs : ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1)) = f (z m) - f (z 0) := by
    rw [← Finset.sum_range_sub (fun j => f (z j))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    exact hΦ _ (hz j hj'.le) _ (hz (j + 1) hj') (h1 j hj')
  rw [hs]
  have h2 := abs_sub (f (z m)) (f (z 0))
  linarith [hf (z m), hf (z 0)]

/-- A smaller `b` asks for less. -/
theorem ExistsWave.mono {b b' : ℝ} (h : ExistsWave b) (hb : b' ≤ b) : ExistsWave b' := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun θ o ν hν => ?_⟩
  obtain ⟨Φ, P, h1, h2⟩ := h θ o ν hν
  exact ⟨Φ, P, h1, hb.trans h2⟩

end

end E99Hoop
