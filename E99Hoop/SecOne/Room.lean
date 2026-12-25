module

public import E99Hoop.SecOne.OppositeRoom

@[expose] public section

/-!
# E99Hoop, Section 1: (1.38), the room is positive (Lean push HSECA)

`room_pos`: with the hypotheses of `exists_opposite_room` that it needs, `s(θ) = H(θ) - (√3/2) r(θ) > 0` for every θ outside Z.
Every arc over θ lies within 30 degrees of its centre `α j` and its ends are in Z, so θ is strictly inside and each term
`cos(θ - α j) - √3/2` is positive. Section 1.9 uses it beside Lemma 1.30 (referee sk296, point 4).
-/

namespace E99Hoop.SecOne

/-- Z is invariant under every multiple of 2π. -/
theorem mem_add_int_mul {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (k : ℤ) (θ : ℝ) :
    θ ∈ Z ↔ θ + k * (2 * Real.pi) ∈ Z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [ih, hZper]
    have e : θ + ((n : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi = θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e]
  | pred n ih =>
    rw [ih, hZper (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))]
    have e : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi = θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e]

/-- **(1.38):** the room `s(θ) = H(θ) - (√3/2) r(θ)` is positive outside Z. -/
theorem room_pos {N : ℕ} {α a b : Fin N → ℝ} {H : ℝ → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) {θ : ℝ} (hθ : θ ∉ Z) :
    0 < H θ - Real.sqrt 3 / 2 * (S θ).card := by
  have hterm : ∀ j ∈ S θ, Real.sqrt 3 / 2 < Real.cos (θ - α j) := by
    intro j hj
    obtain ⟨k, hk1, hk2⟩ := (hS θ hθ j).1 hj
    have hk : θ + k * (2 * Real.pi) ∉ Z := fun hz => hθ ((mem_add_int_mul hZper k θ).2 hz)
    have h1 : a j < θ + k * (2 * Real.pi) := lt_of_le_of_ne hk1 fun he => hk (he ▸ (hends j).1)
    have h2 : θ + k * (2 * Real.pi) < b j := lt_of_le_of_ne hk2 fun he => hk (he ▸ (hends j).2)
    have h3 : |θ + k * (2 * Real.pi) - α j| < Real.pi / 6 := by
      rw [abs_lt]
      constructor <;> linarith [hlo j, hhi j]
    have h4 : Real.cos (θ - α j) = Real.cos |θ + k * (2 * Real.pi) - α j| := by
      rw [Real.cos_abs, show θ + k * (2 * Real.pi) - α j = θ - α j + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
    rw [h4, ← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h3
  have h5 := Finset.sum_lt_sum_of_nonempty (hne θ hθ) hterm
  rw [Finset.sum_const, nsmul_eq_mul, ← hH θ hθ] at h5
  linarith

end E99Hoop.SecOne
