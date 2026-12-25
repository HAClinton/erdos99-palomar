module

public import E99Hoop.Interfaces.WallCosts

@[expose] public section

/-!
# Walls near 30°, part 1: the sum of a ramp over heights `1/2` apart

At exactly 30° the lines of the lattice parallel to the wall are `1/2` apart. `Near30.sum_ramp_ge`, `Near30.sum_ramp_le`: the sum of the ramp over the depths
`d, d + 1/2, d + 1, …` is `2(T + K/2 - d) + 1/2` up to `O(1/K)`. Proof by a potential: each value of the ramp is compared with a difference of the potential.
-/

open Real

namespace E99Hoop.Near30

noncomputable section

theorem ramp_mid {T K d : ℝ} (hK : 0 < K) (h1 : T ≤ d) (h2 : d ≤ T + K) : ramp T K d = (T + K - d) / K := by
  have h3 : (T + K - d) / K ≤ 1 := by
    rw [div_le_one hK]
    linarith
  have h4 : 0 ≤ (T + K - d) / K := div_nonneg (by linarith) hK.le
  rw [ramp, min_eq_right h3, max_eq_right h4]

theorem ramp_anti {T K d d' : ℝ} (hK : 0 < K) (h : d ≤ d') : ramp T K d' ≤ ramp T K d := by
  unfold ramp
  gcongr

/-- The potential from below. -/
def pLo (T K d : ℝ) : ℝ :=
  if d ≤ T then 2 * (T - d) + K + 1 / 2 - 1 / (16 * K) else if d ≤ T + K then ((T + K - d) ^ 2 + (T + K - d) / 2) / K else 0

/-- The potential from above. -/
def pUp (T K d : ℝ) : ℝ :=
  if d ≤ T then 2 * (T - d) + K + 1 / 2 + 1 / (16 * K) else if d ≤ T + K then ((T + K - d) ^ 2 + (T + K - d) / 2) / K + 1 / (16 * K) else 0

theorem pLo_step {T K : ℝ} (hK : 1 ≤ K) (d : ℝ) : pLo T K d - pLo T K (d + 1 / 2) ≤ ramp T K d := by
  have hK0 : 0 < K := by linarith
  unfold pLo
  by_cases h1 : d + 1 / 2 ≤ T
  · rw [if_pos (by linarith), if_pos h1, ramp_eq_one hK0 (by linarith)]
    linarith
  by_cases h2 : d ≤ T
  · rw [if_pos h2, if_neg h1, if_pos (by linarith), ramp_eq_one hK0 h2]
    have e1 : 2 * (T - d) + K + 1 / 2 - 1 / (16 * K) - ((T + K - (d + 1 / 2)) ^ 2 + (T + K - (d + 1 / 2)) / 2) / K =
        1 - (T - d - 1 / 4) ^ 2 / K := by
      field_simp
      ring
    rw [e1]
    have : 0 ≤ (T - d - 1 / 4) ^ 2 / K := by positivity
    linarith
  rw [if_neg h2, if_neg h1]
  by_cases h3 : d + 1 / 2 ≤ T + K
  · rw [if_pos (by linarith), if_pos h3, ramp_mid hK0 (by linarith) (by linarith), ← sub_div]
    refine div_le_div_of_nonneg_right (le_of_eq ?_) hK0.le
    ring
  by_cases h4 : d ≤ T + K
  · rw [if_pos h4, if_neg h3, ramp_mid hK0 (by linarith) h4, sub_zero]
    refine div_le_div_of_nonneg_right ?_ hK0.le
    nlinarith
  · rw [if_neg h4, if_neg h3, sub_zero]
    exact ramp_nonneg _ _ _

theorem pUp_step {T K : ℝ} (hK : 1 ≤ K) (d : ℝ) : ramp T K d ≤ pUp T K d - pUp T K (d + 1 / 2) := by
  have hK0 : 0 < K := by linarith
  unfold pUp
  by_cases h1 : d + 1 / 2 ≤ T
  · rw [if_pos (by linarith), if_pos h1, ramp_eq_one hK0 (by linarith)]
    linarith
  by_cases h2 : d ≤ T
  · rw [if_pos h2, if_neg h1, if_pos (by linarith), ramp_eq_one hK0 h2]
    have e1 : 2 * (T - d) + K + 1 / 2 + 1 / (16 * K) - (((T + K - (d + 1 / 2)) ^ 2 + (T + K - (d + 1 / 2)) / 2) / K + 1 / (16 * K)) =
        1 + (T - d) * (1 / 2 - (T - d)) / K := by
      field_simp
      ring
    rw [e1]
    have : 0 ≤ (T - d) * (1 / 2 - (T - d)) / K := div_nonneg (mul_nonneg (by linarith) (by linarith)) hK0.le
    linarith
  rw [if_neg h2, if_neg h1]
  by_cases h3 : d + 1 / 2 ≤ T + K
  · rw [if_pos (by linarith), if_pos h3, ramp_mid hK0 (by linarith) (by linarith), add_sub_add_right_eq_sub, ← sub_div]
    refine div_le_div_of_nonneg_right (le_of_eq ?_) hK0.le
    ring
  by_cases h4 : d ≤ T + K
  · rw [if_pos h4, if_neg h3, ramp_mid hK0 (by linarith) h4, sub_zero]
    have e1 : ((T + K - d) ^ 2 + (T + K - d) / 2) / K + 1 / (16 * K) - (T + K - d) / K = (T + K - d - 1 / 4) ^ 2 / K := by
      field_simp
      ring
    have : 0 ≤ (T + K - d - 1 / 4) ^ 2 / K := by positivity
    linarith
  · rw [if_neg h4, if_neg h3, sub_zero, ramp_eq_zero hK0 (by linarith)]

theorem pUp_nonneg {T K : ℝ} (hK : 1 ≤ K) (d : ℝ) : 0 ≤ pUp T K d := by
  have hK0 : 0 < K := by linarith
  have h0 : 0 < 1 / (16 * K) := by positivity
  unfold pUp
  split_ifs with h1 h2
  · linarith
  · have : 0 ≤ ((T + K - d) ^ 2 + (T + K - d) / 2) / K := div_nonneg (by nlinarith) hK0.le
    linarith
  · exact le_rfl

/-- **From below**: enough terms of the ramp, from a depth `d ≤ T` on in steps of `1/2`. -/
theorem sum_ramp_ge {T K d : ℝ} (hK : 1 ≤ K) (hd : d ≤ T) {I : ℕ} (hI : 2 * (T + K - d) < I) :
    2 * (T - d) + K + 1 / 2 - 1 / (16 * K) ≤ ∑ i ∈ Finset.range I, ramp T K (d + i / 2) := by
  have h1 : ∀ n : ℕ, pLo T K d - pLo T K (d + n / 2) ≤ ∑ i ∈ Finset.range n, ramp T K (d + i / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h2 := pLo_step (T := T) hK (d + n / 2)
      rw [show d + (n : ℝ) / 2 + 1 / 2 = d + ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring] at h2
      linarith
  have h2 := h1 I
  have h3 : pLo T K (d + I / 2) = 0 := by
    unfold pLo
    rw [if_neg (by linarith), if_neg (by linarith)]
  have h4 : pLo T K d = 2 * (T - d) + K + 1 / 2 - 1 / (16 * K) := by
    unfold pLo
    rw [if_pos hd]
  linarith

/-- **From above**: any number of terms, from any depth `0 ≤ d ≤ T + K` on. -/
theorem sum_ramp_le {T K d : ℝ} (hK : 1 ≤ K) (hT : 0 ≤ T) (hd0 : 0 ≤ d) (hd : d ≤ T + K) (I : ℕ) :
    ∑ i ∈ Finset.range I, ramp T K (d + i / 2) ≤ 2 * (T - d) + K + 1 / 2 + (1 + d ^ 2) / K := by
  have hK0 : 0 < K := by linarith
  have h1 : ∀ n : ℕ, ∑ i ∈ Finset.range n, ramp T K (d + i / 2) ≤ pUp T K d - pUp T K (d + n / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h2 := pUp_step (T := T) hK (d + n / 2)
      rw [show d + (n : ℝ) / 2 + 1 / 2 = d + ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring] at h2
      linarith
  have h2 := h1 I
  have h3 := pUp_nonneg (T := T) hK (d + I / 2)
  have h4 : pUp T K d ≤ 2 * (T - d) + K + 1 / 2 + (1 + d ^ 2) / K := by
    unfold pUp
    split_ifs with h5
    · have : 1 / (16 * K) ≤ (1 + d ^ 2) / K := by
        rw [div_le_div_iff₀ (by positivity) hK0]
        nlinarith [sq_nonneg d]
      linarith
    · have e1 : 2 * (T - d) + K + 1 / 2 + (1 + d ^ 2) / K - (((T + K - d) ^ 2 + (T + K - d) / 2) / K + 1 / (16 * K)) =
          (15 / 16 + d ^ 2 - (d - T) ^ 2 + (d - T) / 2) / K := by
        field_simp
        ring
      have : 0 ≤ (15 / 16 + d ^ 2 - (d - T) ^ 2 + (d - T) / 2) / K := div_nonneg (by nlinarith) hK0.le
      linarith
  linarith

end

end E99Hoop.Near30
