module

public import Mathlib

@[expose] public section

/-!
# Walls near 30°, part 4: the mean of the saving over the gap

Over a tilted lattice the gap between the wall and the first line of the lattice moves by a fixed small amount from block to block. A block with gap `φ/2`, `0 ≤ φ < 1`,
saves `sv a φ = max 0 (a - φ/2)`, `a = c_* - C0`. `mean_saving`: over many blocks the mean saving is at least `a²`, up to the step. The proof is a potential again:
`sv` is a decreasing function, so its value at the start of a step is at least its mean over the step.
-/

namespace E99Hoop.Near30

noncomputable section

/-- The saving of a block with gap `φ/2`. -/
def sv (a φ : ℝ) : ℝ := max 0 (a - φ / 2)

theorem sv_nonneg (a φ : ℝ) : 0 ≤ sv a φ := le_max_left _ _

theorem sv_sq (a : ℝ) {t u : ℝ} (h : t ≤ u) : sv a t ^ 2 - sv a u ^ 2 ≤ (u - t) * sv a t := by
  have h1 : sv a u ≤ sv a t := max_le_max le_rfl (by linarith)
  have h2 : sv a t ≤ sv a u + (u - t) / 2 := by
    refine max_le (add_nonneg (sv_nonneg _ _) (by linarith)) ?_
    have := le_max_right 0 (a - u / 2)
    unfold sv
    linarith
  nlinarith [sv_nonneg a u, sv_nonneg a t, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1),
    mul_nonneg (sv_nonneg a t) (show 0 ≤ sv a u + (u - t) / 2 - sv a t by linarith), mul_nonneg (sv_nonneg a u) (show 0 ≤ sv a u + (u - t) / 2 - sv a t by linarith),
    mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]

/-- The potential. -/
def pot (a y : ℝ) : ℝ := ⌊y⌋ * a ^ 2 - sv a (Int.fract y) ^ 2

theorem pot_step {a ω : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 < ω) (h1 : ω < 1) (y : ℝ) :
    pot a (y + ω) - pot a y ≤ ω * sv a (Int.fract y) + ω * a * ((⌊y + ω⌋ : ℝ) - ⌊y⌋) := by
  have f0 := Int.fract_nonneg y
  have f1 := Int.fract_lt_one y
  have e1 := Int.floor_add_fract y
  by_cases h : Int.fract y + ω < 1
  · have hfl : ⌊y + ω⌋ = ⌊y⌋ := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have hfr : Int.fract (y + ω) = Int.fract y + ω := by
      rw [Int.fract, hfl]
      linarith
    unfold pot
    rw [hfl, hfr]
    have := sv_sq a (show Int.fract y ≤ Int.fract y + ω by linarith)
    rw [add_sub_cancel_left] at this
    linarith
  · rw [not_lt] at h
    have hfl : ⌊y + ω⌋ = ⌊y⌋ + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract (y + ω) = Int.fract y + ω - 1 := by
      rw [Int.fract, hfl]
      push_cast
      linarith
    unfold pot
    rw [hfl, hfr]
    push_cast
    have a1 := sv_sq a f1.le
    have a2 := sv_sq a (show 0 ≤ Int.fract y + ω - 1 by linarith)
    have a3 : sv a 1 = 0 := max_eq_left (by linarith)
    have a4 : sv a 0 = a := by
      unfold sv
      rw [zero_div, sub_zero, max_eq_right ha0]
    rw [a3] at a1
    rw [a4] at a2
    have a5 := mul_le_mul_of_nonneg_right (show 1 - Int.fract y ≤ ω by linarith) (sv_nonneg a (Int.fract y))
    have a6 := mul_le_mul_of_nonneg_right (show Int.fract y + ω - 1 - 0 ≤ ω by linarith) ha0
    linarith

theorem sum_sv {a ω : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 < ω) (h1 : ω < 1) (y : ℝ) (B : ℕ) :
    B * a ^ 2 - 1 / (2 * ω) - (B * ω + 1) / 2 ≤ ∑ i ∈ Finset.range B, sv a (Int.fract (y + i * ω)) := by
  have h2 : ∀ n : ℕ, pot a (y + n * ω) - pot a y ≤ ω * ∑ i ∈ Finset.range n, sv a (Int.fract (y + i * ω)) + ω * a * ((⌊y + n * ω⌋ : ℝ) - ⌊y⌋) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 := pot_step ha0 ha h0 h1 (y + n * ω)
      rw [show y + (n : ℝ) * ω + ω = y + ((n + 1 : ℕ) : ℝ) * ω by push_cast; ring] at h3
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have h3 := h2 B
  have a1 := Int.lt_floor_add_one (y + B * ω)
  have a2 := Int.floor_le (y + B * ω)
  have a3 := Int.lt_floor_add_one y
  have a4 := Int.floor_le y
  have a5 : a ^ 2 ≤ 1 / 4 := by nlinarith
  have b1 : sv a (Int.fract (y + B * ω)) ^ 2 ≤ a ^ 2 := by
    refine pow_le_pow_left₀ (sv_nonneg _ _) (max_le ha0 ?_) 2
    linarith [Int.fract_nonneg (y + B * ω)]
  have b2 : (B * ω - 1) * a ^ 2 ≤ ((⌊y + B * ω⌋ : ℝ) - ⌊y⌋) * a ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)
  have b3 : ω * a * ((⌊y + B * ω⌋ : ℝ) - ⌊y⌋) ≤ ω * (1 / 2) * (B * ω + 1) := by
    have hB : 0 ≤ (B : ℝ) * ω := by positivity
    calc _ ≤ ω * a * (B * ω + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha h0.le) (by linarith)
  unfold pot at h3
  have h4 : ω * (B * a ^ 2 - 1 / (2 * ω) - (B * ω + 1) / 2) ≤ ω * ∑ i ∈ Finset.range B, sv a (Int.fract (y + i * ω)) := by
    have e1 : ω * (B * a ^ 2 - 1 / (2 * ω) - (B * ω + 1) / 2) = B * ω * a ^ 2 - 1 / 2 - ω * (1 / 2) * (B * ω + 1) := by
      field_simp
    rw [e1]
    nlinarith [sq_nonneg (sv a (Int.fract y))]
  exact le_of_mul_le_mul_left h4 h0

/-- **The mean saving** over some long run of blocks is at least `a² - |θ|`, `θ` the step. The run starts at block 0 or ends there, by the sign of `θ`. -/
theorem mean_saving {a θ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (h0 : θ ≠ 0) (h1 : |θ| < 1) (y : ℝ) (M : ℕ) :
    ∃ (b : ℤ) (B : ℕ), M ≤ B ∧ B * (a ^ 2 - |θ|) ≤ ∑ i ∈ Finset.range B, sv a (Int.fract (y + θ * (b + i))) := by
  have hω : 0 < |θ| := abs_pos.2 h0
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge (1 / |θ| ^ 2 + 1 / |θ|)
  set B := max M B₀ with hB
  have hB1 : 1 / |θ| ^ 2 + 1 / |θ| ≤ B := hB₀.trans (by exact_mod_cast le_max_right M B₀)
  have key : B * (a ^ 2 - |θ|) ≤ B * a ^ 2 - 1 / (2 * |θ|) - (B * |θ| + 1) / 2 := by
    have h2 := mul_le_mul_of_nonneg_right hB1 hω.le
    have e1 : (1 / |θ| ^ 2 + 1 / |θ|) * |θ| = 1 / |θ| + 1 := by field_simp
    have e2 : 1 / (2 * |θ|) = 1 / |θ| / 2 := by field_simp
    rw [e1] at h2
    rw [e2]
    linarith
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · refine ⟨-B, B, le_max_left _ _, (key.trans (sum_sv ha0 ha hω h1 (y - θ) B)).trans (le_of_eq ?_)⟩
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ B := Finset.mem_range.1 hi
    have e1 : ((B - 1 - i : ℕ) : ℝ) = B - 1 - i := by
      rw [Nat.sub_sub, Nat.cast_sub (by linarith)]
      push_cast
      ring
    rw [e1, abs_of_neg hneg]
    congr 2
    push_cast
    ring
  · refine ⟨0, B, le_max_left _ _, (key.trans (sum_sv ha0 ha hω h1 y B)).trans (le_of_eq ?_)⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_of_pos hpos]
    congr 2
    push_cast
    ring

end

end E99Hoop.Near30
