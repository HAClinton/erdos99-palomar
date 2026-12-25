module

public import E99Hoop.SecOne.SatDefs

@[expose] public section

/-!
# E99Hoop, Section 1: F1, the bookkeeping (Lean push HSECA)

* `le_of_two_cuts`: the two one-sided cuts: from `-b = X₁ + S₁` and `b = X₂ + S₂` up to `2l`, with both `X` at most `W` in absolute value and both `S`
  within `E` of `m`: `b + |m| ≤ W + E + 2l`.
* `sat_algebra`: the budget has no room, so the inequalities at the single places are nearly equalities.
-/

open scoped Classical

namespace E99Hoop.SecOne

/-- **Two one-sided cuts.** -/
theorem le_of_two_cuts {F₁ F₂ X₁ X₂ S₁ S₂ b m W E l : ℝ} (e1 : F₁ = X₁ + S₁) (e2 : F₂ = X₂ + S₂)
    (h1 : |F₁ + b| ≤ 2 * l) (h2 : |F₂ - b| ≤ 2 * l) (h3 : |X₁| ≤ W) (h4 : |X₂| ≤ W) (h5 : |S₁ - m| ≤ E) (h6 : |S₂ - m| ≤ E) :
    b + |m| ≤ W + E + 2 * l := by
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  have a4 := abs_le.1 h4
  have a5 := abs_le.1 h5
  have a6 := abs_le.1 h6
  rcases abs_cases m with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]

/-- **The bookkeeping of F1.** -/
theorem sat_algebra {M : ℕ} {b w m E l : ℕ → ℝ} {Bad : Finset ℕ} (hBad : Bad ⊆ Finset.range M) {q I θ lam Lc B : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hb : ∀ j, 0 ≤ b j) (hE : ∀ j, 0 ≤ E j) (hl : ∀ j, 0 ≤ l j) (hI : 0 ≤ I) (hθ : 1 ≤ θ) (hlam : 0 ≤ lam)
    (h1 : ∀ j ∈ Finset.range M, j ∉ Bad → b j + |m j| ≤ θ * w j + lam + E j + 2 * l j)
    (h2 : q - Lc ≤ ∑ j ∈ Finset.range M, b j) (h3 : ∑ j ∈ Finset.range M, w j + I ≤ q)
    (h4 : ∑ j ∈ Finset.range M, l j ≤ Lc) (h5 : ∑ j ∈ Bad, b j ≤ B) :
    (∑ j ∈ Finset.range M \ Bad, |m j| ≤ (θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 3 * Lc + B) ∧
    (I ≤ (θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 3 * Lc + B) ∧
    (∑ j ∈ Finset.range M, |b j - w j| ≤ 2 * ((θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 3 * Lc + B)) := by
  set G := Finset.range M \ Bad with hG
  have split : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range M, f j = ∑ j ∈ G, f j + ∑ j ∈ Bad, f j :=
    fun f => (Finset.sum_sdiff hBad).symm
  have mono : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → ∑ j ∈ G, f j ≤ ∑ j ∈ Finset.range M, f j :=
    fun f hf => Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ => hf j
  have hcard : (G.card : ℝ) * lam ≤ M * lam := by
    refine mul_le_mul_of_nonneg_right ?_ hlam
    have := Finset.card_le_card (Finset.sdiff_subset : G ⊆ Finset.range M)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hsumG : ∑ j ∈ G, (b j + |m j|) ≤ ∑ j ∈ G, (θ * w j + lam + E j + 2 * l j) :=
    Finset.sum_le_sum fun j hj => h1 j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsumG
  have gE := mono E hE
  have gl := mono l hl
  have gw := mono w hw
  have g0 : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ j, 0 ≤ f j) → 0 ≤ ∑ j ∈ s, f j := fun s f hf => Finset.sum_nonneg fun j _ => hf j
  have hm0 := g0 G (fun j => |m j|) (fun j => abs_nonneg _)
  have hw0 := g0 G w hw
  have hb' := split b
  have hq0 : 0 ≤ q := by linarith [g0 (Finset.range M) w hw]
  have hθw : θ * ∑ j ∈ G, w j ≤ θ * (q - I) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hθI : I ≤ θ * I := by nlinarith
  have key : ∑ j ∈ G, |m j| + θ * I ≤ (θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 3 * Lc + B := by
    have : θ * (q - I) = (θ - 1) * q + q - θ * I := by ring
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  -- the positive parts
  have hpos : ∑ j ∈ Finset.range M, max (b j - w j) 0 ≤ (θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 2 * Lc + B := by
    rw [split]
    have p1 : ∑ j ∈ Bad, max (b j - w j) 0 ≤ ∑ j ∈ Bad, b j :=
      Finset.sum_le_sum fun j _ => max_le (by linarith [hw j]) (hb j)
    have p2 : ∑ j ∈ G, max (b j - w j) 0 ≤ ∑ j ∈ G, ((θ - 1) * w j + lam + E j + 2 * l j) := by
      refine Finset.sum_le_sum fun j hj => max_le ?_ ?_
      · have := h1 j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2
        linarith [abs_nonneg (m j)]
      · have := mul_nonneg (sub_nonneg.2 hθ) (hw j)
        linarith [hE j, hl j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at p2
    have p3 : (θ - 1) * ∑ j ∈ G, w j ≤ (θ - 1) * q := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have habs : ∀ j, |b j - w j| = 2 * max (b j - w j) 0 - (b j - w j) := by
    intro j
    rcases le_total 0 (b j - w j) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hsum : ∑ j ∈ Finset.range M, |b j - w j| =
      2 * ∑ j ∈ Finset.range M, max (b j - w j) 0 - (∑ j ∈ Finset.range M, b j - ∑ j ∈ Finset.range M, w j) := by
    rw [Finset.sum_congr rfl fun j _ => habs j, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hLc : 0 ≤ Lc := (g0 (Finset.range M) l hl).trans h4
  rw [hsum]
  linarith

end E99Hoop.SecOne
