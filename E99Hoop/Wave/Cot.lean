module

public import E99Hoop.Basic

@[expose] public section

/-!
# `3cot 3t` away from the multiples of 60° (CHAIN2 Proposition 3.3 (c), (c′), the estimates)

* `abs_cot3_le`: `|3cot 3t| ≤ 1/d`, `d` the distance of `t` from the multiples of 60°;
* `sum_abs_cot3_sub_le`: along increasing directions within one full turn, all at distance `≥ ζ` from the multiples of 60°, the variation
  of `3cot 3t` is at most `26/ζ`;
* `norm_abel_le`: summation by parts, formula (3.6) of the text.
-/

open Real

namespace E99Hoop

noncomputable section

/-- `3cot 3t`. -/
def cot3 (t : ℝ) : ℝ := 3 * (Real.cos (3 * t) / Real.sin (3 * t))

theorem tiltDist_le_pi_div_six (α β : ℝ) : tiltDist α β ≤ π / 6 := by
  have h := AddCircle.norm_le_half_period (π / 3) (x := ((α - β : ℝ) : AddCircle (π / 3))) (by positivity)
  rw [abs_of_pos (by positivity)] at h
  rw [tiltDist]
  linarith

theorem tiltDist_sub (α β γ : ℝ) : tiltDist (α - γ) (β - γ) = tiltDist α β := by
  rw [tiltDist, tiltDist, sub_sub_sub_cancel_right]

theorem tiltDist_sub_zero (α β : ℝ) : tiltDist (α - β) 0 = tiltDist α β := by
  rw [tiltDist, tiltDist, sub_zero]

theorem tiltDist_add_int_left (α β : ℝ) (k : ℤ) : tiltDist (α + k * (π / 3)) β = tiltDist α β := by
  rw [tiltDist, tiltDist, show α + k * (π / 3) - β = (α - β) + k • (π / 3) by rw [zsmul_eq_mul]; ring, AddCircle.coe_add,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- `t` is a multiple of 60° plus or minus its distance from them. -/
theorem exists_near (t : ℝ) : ∃ n : ℤ, |t - n * (π / 3)| = tiltDist t 0 := by
  refine ⟨round ((π / 3)⁻¹ * t), ?_⟩
  rw [tiltDist, sub_zero, AddCircle.norm_eq]

theorem mul_cos_le_sin {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 2) : y * Real.cos y ≤ Real.sin y := by
  rcases h1.eq_or_lt with h | h
  · rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  · have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have := Real.le_tan h0 h
    rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at this

theorem abs_sin_cos_near (t : ℝ) :
    |Real.sin (3 * t)| = Real.sin (3 * tiltDist t 0) ∧ |Real.cos (3 * t)| = Real.cos (3 * tiltDist t 0) := by
  obtain ⟨n, hn⟩ := exists_near t
  have h6 := tiltDist_le_pi_div_six t 0
  have h0 := tiltDist_nonneg t 0
  have hpi := Real.pi_pos
  have e1 : 3 * t = 3 * (t - n * (π / 3)) + n * π := by ring
  have hsgn : |((-1 : ℝ)) ^ n| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  have e3 : 3 * tiltDist t 0 = |3 * (t - n * (π / 3))| := by rw [abs_mul, hn, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have p1 : 0 ≤ Real.sin (3 * tiltDist t 0) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have p2 : 0 ≤ Real.cos (3 * tiltDist t 0) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  constructor
  · rw [← abs_of_nonneg p1, e1, Real.sin_add_int_mul_pi, abs_mul, hsgn, one_mul, e3]
    rcases abs_choice (3 * (t - n * (π / 3))) with h | h <;> rw [h]
    rw [Real.sin_neg, abs_neg]
  · rw [← abs_of_nonneg p2, e1, Real.cos_add_int_mul_pi, abs_mul, hsgn, one_mul, e3, Real.cos_abs]

theorem sin_three_ne_zero {t : ℝ} (h : 0 < tiltDist t 0) : Real.sin (3 * t) ≠ 0 := by
  have h6 := tiltDist_le_pi_div_six t 0
  have hpi := Real.pi_pos
  have : 0 < Real.sin (3 * tiltDist t 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [← (abs_sin_cos_near t).1] at this
  exact abs_pos.1 this

/-- `|3cot 3t| ≤ 1/d`. -/
theorem abs_cot3_le {t : ℝ} (h : 0 < tiltDist t 0) : |cot3 t| ≤ 1 / tiltDist t 0 := by
  have h6 := tiltDist_le_pi_div_six t 0
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (3 * tiltDist t 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hm := mul_cos_le_sin (y := 3 * tiltDist t 0) (by linarith) (by linarith)
  rw [cot3, abs_mul, abs_div, (abs_sin_cos_near t).1, (abs_sin_cos_near t).2, abs_of_pos (by norm_num : (0 : ℝ) < 3), ← mul_div_assoc,
    div_le_div_iff₀ hs h]
  linarith

theorem abs_cot3_le' {t ζ : ℝ} (hζ : 0 < ζ) (h : ζ ≤ tiltDist t 0) : |cot3 t| ≤ 1 / ζ :=
  (abs_cot3_le (hζ.trans_le h)).trans (one_div_le_one_div_of_le hζ h)

/-- Between two neighbouring multiples of 60° `3cot 3t` falls. -/
theorem cot3_anti {s t : ℝ} (hst : s ≤ t) (hs : Real.sin (3 * s) ≠ 0) (ht : Real.sin (3 * t) ≠ 0)
    (hf : ⌊3 * s / π⌋ = ⌊3 * t / π⌋) : cot3 t ≤ cot3 s := by
  have hpi := Real.pi_pos
  have a1 := Int.floor_le (3 * s / π)
  have a2 := Int.lt_floor_add_one (3 * s / π)
  have b1 := Int.floor_le (3 * t / π)
  have b2 := Int.lt_floor_add_one (3 * t / π)
  rw [← hf] at b1 b2
  generalize ⌊3 * s / π⌋ = n at *
  rw [le_div_iff₀ hpi] at a1 b1
  rw [div_lt_iff₀ hpi] at a2 b2
  have q1 : 0 ≤ Real.sin (3 * s - n * π) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have q2 : 0 ≤ Real.sin (3 * t - n * π) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have q3 : 0 ≤ Real.sin (3 * t - 3 * s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsgn : ((-1 : ℝ)) ^ n * (-1) ^ n = 1 := by
    rcases Int.even_or_odd n with h | h
    · rw [h.neg_one_zpow]; norm_num
    · rw [h.neg_one_zpow]; norm_num
  have q4 : 0 ≤ Real.sin (3 * s) * Real.sin (3 * t) := by
    have h := mul_nonneg q1 q2
    rw [Real.sin_sub_int_mul_pi, Real.sin_sub_int_mul_pi] at h
    calc 0 ≤ _ := h
      _ = ((-1 : ℝ)) ^ n * (-1) ^ n * (Real.sin (3 * s) * Real.sin (3 * t)) := by ring
      _ = _ := by rw [hsgn, one_mul]
  have key : cot3 s - cot3 t = 3 * (Real.sin (3 * t - 3 * s) / (Real.sin (3 * s) * Real.sin (3 * t))) := by
    rw [cot3, cot3, Real.sin_sub]
    field_simp
  have := div_nonneg q3 q4
  linarith

/-- The jumping function that carries the variation of `3cot 3t`. -/
def cotG (ζ t : ℝ) : ℝ := -cot3 t + 4 / ζ * ⌊3 * t / π⌋

theorem abs_cot3_sub_le {ζ s t : ℝ} (hζ : 0 < ζ) (hs : ζ ≤ tiltDist s 0) (ht : ζ ≤ tiltDist t 0) (hst : s ≤ t) :
    |cot3 t - cot3 s| ≤ cotG ζ t - cotG ζ s := by
  have b1 := abs_le.1 (abs_cot3_le' hζ hs)
  have b2 := abs_le.1 (abs_cot3_le' hζ ht)
  have hfl : ⌊3 * s / π⌋ ≤ ⌊3 * t / π⌋ := Int.floor_mono (by gcongr)
  have hz : 0 < 4 / ζ := by positivity
  have e4 : 4 / ζ = 4 * (1 / ζ) := by ring
  rw [cotG, cotG]
  rcases hfl.eq_or_lt with h | h
  · have := cot3_anti hst (sin_three_ne_zero (hζ.trans_le hs)) (sin_three_ne_zero (hζ.trans_le ht)) h
    rw [abs_of_nonpos (by linarith), h]
    linarith
  · have h1 : ((⌊3 * s / π⌋ : ℤ) : ℝ) + 1 ≤ ⌊3 * t / π⌋ := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left h1 hz.le
    rw [abs_le]
    constructor <;> linarith

theorem cotG_sub_le {ζ s t : ℝ} (hζ : 0 < ζ) (hs : ζ ≤ tiltDist s 0) (ht : ζ ≤ tiltDist t 0) (hst : t ≤ s + 2 * π) :
    cotG ζ t - cotG ζ s ≤ 26 / ζ := by
  have b1 := abs_le.1 (abs_cot3_le' hζ hs)
  have b2 := abs_le.1 (abs_cot3_le' hζ ht)
  have hpi := Real.pi_pos
  have hfl : ⌊3 * t / π⌋ ≤ ⌊3 * s / π⌋ + 6 := by
    rw [← Int.floor_add_ofNat]
    apply Int.floor_mono
    rw [div_add' _ _ _ hpi.ne']
    gcongr
    linarith
  have h1 : ((⌊3 * t / π⌋ : ℤ) : ℝ) ≤ ⌊3 * s / π⌋ + 6 := by exact_mod_cast hfl
  have hz : 0 < 4 / ζ := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hz.le
  have e4 : 4 / ζ = 4 * (1 / ζ) := by ring
  have e26 : 26 / ζ = 26 * (1 / ζ) := by ring
  rw [cotG, cotG, e26]
  rw [e4] at h2 ⊢
  linarith

/-- **The variation of `3cot 3t`** along increasing directions within one full turn, all at distance `≥ ζ` from the multiples of 60°. -/
theorem sum_abs_cot3_sub_le {ζ : ℝ} (hζ : 0 < ζ) (t : ℕ → ℝ) (n : ℕ) (hmono : ∀ j < n, t j ≤ t (j + 1))
    (hturn : t n ≤ t 0 + 2 * π) (hd : ∀ j ≤ n, ζ ≤ tiltDist (t j) 0) :
    ∑ j ∈ Finset.range n, |cot3 (t (j + 1)) - cot3 (t j)| ≤ 26 / ζ := by
  calc ∑ j ∈ Finset.range n, |cot3 (t (j + 1)) - cot3 (t j)|
      ≤ ∑ j ∈ Finset.range n, (cotG ζ (t (j + 1)) - cotG ζ (t j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        exact abs_cot3_sub_le hζ (hd j hj.le) (hd (j + 1) hj) (hmono j hj)
    _ = cotG ζ (t n) - cotG ζ (t 0) := Finset.sum_range_sub (fun j => cotG ζ (t j)) n
    _ ≤ 26 / ζ := cotG_sub_le hζ (hd 0 (Nat.zero_le _)) (hd n le_rfl) hturn

/-- **Summation by parts** ((3.6) of the text). -/
theorem abel_eq (a E : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), a j * (E (j + 1) - E j) =
      a n * E (n + 1) - a 0 * E 0 - ∑ j ∈ Finset.range n, (a (j + 1) - a j) * E (j + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => (a (j + 1) - a j) * E (j + 1))]
    ring

theorem norm_abel_le (a E : ℕ → ℂ) (hE : ∀ j, ‖E j‖ ≤ 1) (n : ℕ) :
    ‖∑ j ∈ Finset.range (n + 1), a j * (E (j + 1) - E j)‖ ≤
      ‖a 0‖ + ‖a n‖ + ∑ j ∈ Finset.range n, ‖a (j + 1) - a j‖ := by
  have hm : ∀ (x : ℂ) j, ‖x * E j‖ ≤ ‖x‖ := fun x j => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hE j)
  rw [abel_eq]
  have h1 := norm_sub_le (a n * E (n + 1) - a 0 * E 0) (∑ j ∈ Finset.range n, (a (j + 1) - a j) * E (j + 1))
  have h2 := norm_sub_le (a n * E (n + 1)) (a 0 * E 0)
  have h3 : ‖∑ j ∈ Finset.range n, (a (j + 1) - a j) * E (j + 1)‖ ≤ ∑ j ∈ Finset.range n, ‖a (j + 1) - a j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hm _ _)
  linarith [hm (a n) (n + 1), hm (a 0) 0]

/-- The same with weights `ψ`: the bound is the size and the variation of `a`, times the size and the variation of `ψ`. -/
theorem norm_abel_weight_le (a E : ℕ → ℂ) (hE : ∀ j, ‖E j‖ ≤ 1) (ψ : ℕ → ℝ) (n : ℕ) {A V : ℝ} (hA : ∀ j ≤ n, ‖a j‖ ≤ A)
    (hV : ∑ j ∈ Finset.range n, ‖a (j + 1) - a j‖ ≤ V) :
    ‖∑ j ∈ Finset.range (n + 1), (ψ j * a j) * (E (j + 1) - E j)‖ ≤
      (3 * A + V) * (|ψ 0| + ∑ j ∈ Finset.range n, |ψ (j + 1) - ψ j|) := by
  set M := |ψ 0| + ∑ j ∈ Finset.range n, |ψ (j + 1) - ψ j| with hM
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hψ : ∀ j ≤ n, |ψ j| ≤ M := by
    intro j hj
    have h1 : ψ j = ψ 0 + ∑ i ∈ Finset.range j, (ψ (i + 1) - ψ i) := by rw [Finset.sum_range_sub]; ring
    have h2 : ∑ i ∈ Finset.range j, |ψ (i + 1) - ψ i| ≤ ∑ i ∈ Finset.range n, |ψ (i + 1) - ψ i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun _ _ _ => abs_nonneg _
    rw [h1]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans h2))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hψ 0 (Nat.zero_le _))
  have hb : ∀ j ≤ n, ‖(ψ j : ℂ) * a j‖ ≤ M * A := by
    intro j hj
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hψ j hj) (hA j hj) (norm_nonneg _) hM0
  have hv : ∑ j ∈ Finset.range n, ‖(ψ (j + 1) : ℂ) * a (j + 1) - ψ j * a j‖ ≤ M * V + M * A := by
    have h1 : ∀ j ∈ Finset.range n, ‖(ψ (j + 1) : ℂ) * a (j + 1) - ψ j * a j‖ ≤
        M * ‖a (j + 1) - a j‖ + |ψ (j + 1) - ψ j| * A := by
      intro j hj
      have hj := Finset.mem_range.1 hj
      have e1 : (ψ (j + 1) : ℂ) * a (j + 1) - ψ j * a j =
          (ψ (j + 1) : ℂ) * (a (j + 1) - a j) + ((ψ (j + 1) - ψ j : ℝ) : ℂ) * a j := by push_cast; ring
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ (j + 1) hj) (norm_nonneg _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hA j hj.le) (abs_nonneg _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left hV hM0) (mul_le_mul_of_nonneg_right ?_ hA0)
    rw [hM]
    linarith [abs_nonneg (ψ 0)]
  have h := norm_abel_le (fun j => (ψ j : ℂ) * a j) E hE n
  have h0 := hb 0 (Nat.zero_le _)
  have hn := hb n le_rfl
  calc _ ≤ _ := h
    _ ≤ M * A + M * A + (M * V + M * A) := add_le_add (add_le_add h0 hn) hv
    _ = _ := by ring

end

end E99Hoop
