module

public import E99Hoop.Cut.Good

@[expose] public section

/-!
# The cut 8: distances across an opened cut (Lemma 5.5 (b) of the text; Lean push HCUT)

The points above the cut are kept and moved by a vector `v`; below the cut stand the low sites `y` of another lattice, which the move brings to within `ρ` of
`δ` above their places: `a + v` is `y + δ n` up to `ρ`, `a` the site of the old lattice that belongs to `y`.
- **`Cut.Above.one_le_dist`**: if `(1 + σ + ρ)² ≤ 1 + δ²`, every kept point is at distance at least 1 from every low site. The text's numbers fulfil it: 5.5 has
  `σ ≤ ε`, `ρ = 2 ε`, `δ = 4 √ε`, and 6.2 has `σ ≤ η`, `ρ = 22 η`, `δ = 8 √η`, `η ≤ 1/1024` (`room_five`, `room_six`).
No good level is needed: the sorting `Q.Above` is enough. It serves 5.3/5.5 (b), 6.2, 6.4 and Lemma A of GAIN30.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/-- **One cut lemma for all places.** `p` is above the cut, `a` a low site of its lattice, `y` the site that takes the place of `a`. -/
theorem Cut.Above.one_le_dist {Q : Cut} {p a y v : ℝ²} {δ ρ : ℝ} (hp : Q.Above p) (ha : a ∈ Q.lat) (hac : Q.lv a ≤ Q.c) (hδ : 0 ≤ δ)
    (hρ : ρ ≤ 2) (hy : ‖a + v - y - δ • e (Q.φ + π / 2)‖ ≤ ρ) (hroom : (1 + Q.σ + ρ) ^ 2 ≤ 1 + δ ^ 2) : 1 ≤ dist (p + v) y := by
  set n := e (Q.φ + π / 2) with hn
  set w := a + v - y - δ • n with hw
  have hn1 : ‖n‖ = 1 := norm_e _
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hy
  rcases hp with h | ⟨x, hx, hd, hxc⟩
  · -- far above: compare levels
    have e1 : p + v - y = (p - a) + δ • n + w := by
      rw [hw]
      abel
    have h1 : inner ℝ (p + v - y) n = (Q.lv p - Q.lv a) + δ + inner ℝ w n := by
      rw [e1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1, ← lvl_sub]
      ring
    have h2 := abs_le.1 (abs_real_inner_le_norm w n)
    rw [hn1, mul_one] at h2
    have h3 := (le_abs_self _).trans (abs_real_inner_le_norm (p + v - y) n)
    rw [hn1, mul_one, h1] at h3
    rw [dist_eq_norm]
    linarith [h2.1]
  · -- near the line: compare partners
    set u := x - a with hu
    have hun : 0 < (inner ℝ u n : ℝ) := by
      rw [hu, hn, ← lvl_sub Q.z₀ Q.φ]
      have h1 : Q.c < lvl Q.z₀ Q.φ x := hxc
      have h2 : lvl Q.z₀ Q.φ a ≤ Q.c := hac
      linarith
    have hu1 : 1 ≤ ‖u‖ := by
      rw [hu, ← dist_eq_norm]
      refine sep_unitLattice Q.θ Q.o x hx a ha ?_
      rintro rfl
      exact absurd hxc (not_lt.2 hac)
    have h1 : 1 + δ ^ 2 ≤ ‖u + δ • n‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hn1, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg hδ hun.le]
    have h2 : 1 + Q.σ + ρ ≤ ‖u + δ • n‖ := le_of_sq_le_sq (hroom.trans h1) (norm_nonneg _)
    have e1 : u + δ • n = (p + v - y) - ((p - x) + w) := by
      rw [hu, hw]
      abel
    have h3 := norm_sub_le (p + v - y) ((p - x) + w)
    have h4 := norm_add_le (p - x) w
    rw [← e1] at h3
    rw [dist_eq_norm] at hd ⊢
    linarith

/-- The numbers of 5.5: `σ ≤ ε`, `ρ = 2 ε`, `δ² = 16 ε`. -/
theorem room_five {σ ε δ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ ε) (h2 : ε ≤ 1 / 1024) (h3 : δ ^ 2 = 16 * ε) : (1 + σ + 2 * ε) ^ 2 ≤ 1 + δ ^ 2 := by
  rw [h3]
  have h4 : 1 + σ + 2 * ε ≤ 1 + 3 * ε := by linarith
  have h5 : (1 + σ + 2 * ε) ^ 2 ≤ (1 + 3 * ε) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
  nlinarith

/-- The numbers of 6.2: `σ ≤ η`, `ρ = 22 η`, `δ² = 64 η`. -/
theorem room_six {σ η δ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ η) (h2 : η ≤ 1 / 1024) (h3 : δ ^ 2 = 64 * η) : (1 + σ + 22 * η) ^ 2 ≤ 1 + δ ^ 2 := by
  rw [h3]
  have h4 : 1 + σ + 22 * η ≤ 1 + 23 * η := by linarith
  have h5 : (1 + σ + 22 * η) ^ 2 ≤ (1 + 23 * η) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
  nlinarith

end

end E99Hoop
