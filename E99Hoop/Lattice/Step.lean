module

public import E99Hoop.Lattice.Reset

@[expose] public section

/-!
# One lattice on a clean disk: one step on the grid (`LDTWO:STEP`; Lean push HD2)

`abs_step`: there is an absolute `ε₀`, and for every `B` constants `C`, `κ₀`, such that: if `κ ≤ κ₀`, `R ≥ 1/(Bκ)`, the waves obey the local law on the hexagon
of size `1.2 R` with errors that add up to at most `κ² R`, and they are near 1 in mean on the hexagon of size `R` up to `ε₀ R²`, then on the hexagon of size
`1.05 R` they are plane waves of one family up to `C κ R²`. (`κ = √η` of the text; `m² ≈ R/κ` steps are averaged. The conditions `η ≤ η₀` and `s ≥ s₁` of
referee sk295 are `κ ≤ κ₀` and `R ≥ 1/(Bκ)`.)
-/

open Real

namespace E99Hoop.Lat

noncomputable section

/-- The number of steps in an average: `m² ≈ R/κ` up to the factor `B`. -/
theorem exists_scale {B κ R N : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hR : 1 ≤ B * κ * R) (hN : 1 ≤ N) (h : 300 * B * (2 * N) * κ ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ N ≤ m ∧ 300 * (m : ℝ) ≤ R ∧ (m : ℝ) ^ 2 * κ ≤ R / B ∧ R ≤ 360000 * B * κ * (m : ℝ) ^ 2 := by
  have hBκ : 0 < B * κ := by positivity
  have hR0 : 0 < R := by
    by_contra h0
    have := mul_nonneg hBκ.le (neg_nonneg.2 (not_lt.1 h0))
    linarith
  set x := √(R / (90000 * B * κ)) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = R / (90000 * B * κ) := Real.sq_sqrt (by positivity)
  have hx2' : 90000 * B * κ * x ^ 2 = R := by rw [hx2]; field_simp
  have h1 : 300 * x ≤ R := by
    refine abs_le_of_sq_le_sq' ?_ hR0.le |>.2
    have : R * (90000 * x ^ 2) ≤ R * R ^ 2 := by
      calc R * (90000 * x ^ 2) ≤ (B * κ * R) * (90000 * x ^ 2) * R := by
            have := mul_le_mul_of_nonneg_right hR (show 0 ≤ (90000 * x ^ 2) * R by positivity)
            linarith
        _ = (90000 * B * κ * x ^ 2) * R * R := by ring
        _ = R * R ^ 2 := by rw [hx2']; ring
    have := le_of_mul_le_mul_left this hR0
    linarith
  have h2 : 2 * N ≤ x := by
    refine abs_le_of_sq_le_sq' ?_ hx0 |>.2
    have a1 : (300 * B * (2 * N) * κ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h
    have a2 : (B * κ) * (90000 * (B * κ) * (2 * N) ^ 2) ≤ (B * κ) * (90000 * (B * κ) * x ^ 2) := by
      have : 90000 * (B * κ) * x ^ 2 = R := by linarith
      rw [this]
      calc _ = (300 * B * (2 * N) * κ) ^ 2 := by ring
        _ ≤ 1 := a1
        _ ≤ _ := hR
    have a3 := le_of_mul_le_mul_left a2 hBκ
    exact le_of_mul_le_mul_left a3 (by positivity)
  have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have h4 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h5 : x / 2 ≤ ⌊x⌋₊ := by linarith
  have h6 : N ≤ ⌊x⌋₊ := by linarith
  refine ⟨⌊x⌋₊, ?_, h6, by linarith, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ⌊x⌋₊ := hN.trans h6
    exact_mod_cast this
  · have : (⌊x⌋₊ : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
    calc (⌊x⌋₊ : ℝ) ^ 2 * κ ≤ x ^ 2 * κ := by gcongr
      _ = R / B / 90000 := by rw [hx2]; field_simp
      _ ≤ R / B := div_le_self (by positivity) (by norm_num)
  · have : (x / 2) ^ 2 ≤ (⌊x⌋₊ : ℝ) ^ 2 := by gcongr
    calc R = 360000 * B * κ * (x / 2) ^ 2 := by rw [← hx2']; ring
      _ ≤ _ := by gcongr

/-- From one step to all shifts. -/
theorem shiftLE_of_step {W : G → ℂ} {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (i : Fin 3) (h : L1 (act (X i) W - W) r ≤ K) (t : ℕ) : ShiftLE W r i t (r * K) := by
  by_cases ht : (t : ℝ) ≤ r
  · have h1 : Dh W r ((1 : ℤ) • E i) ≤ K := by
      refine le_trans ?_ h
      rw [Dh, L1]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [one_smul, Pi.sub_apply, act_X]
    have h2 := Dh_nat_mul (by norm_num) h1 t
    rw [mul_one] at h2
    rw [shiftLE_iff]
    exact h2.trans (mul_le_mul_of_nonneg_right ht hK)
  · have : (HX r).filter (fun n => n + t • E i ∈ HX r) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun n hn hn' => ht ?_
      rw [mem_HX] at hn hn'
      have h1 := hN_add (n + t • E i) (-n)
      rw [hN_neg, add_neg_cancel_comm, hN_smul_E] at h1
      have h2 : (2 : ℝ) * t ≤ hN (n + t • E i) + hN n := by exact_mod_cast h1
      linarith
    rw [ShiftLE, this, Finset.sum_empty]
    positivity

theorem act_KK_const {m : ℕ} (hm : 1 ≤ m) : act (KK m) (fun _ => 1) = fun _ => 1 := by
  have hm' : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have h : ∀ j, act (avg m j) (fun _ => 1) = fun _ => 1 := by
    intro j
    funext n
    rw [act_avg]
    simp [hm']
  rw [act_KK, h, h, h, h, h, h]

/-- **One step.** -/
theorem abs_step : ∃ ε₀ > 0, ∀ B : ℝ, 1 ≤ B → ∃ C κ₀ : ℝ, 0 ≤ C ∧ 0 < κ₀ ∧ ∀ κ R : ℝ, 0 < κ → κ ≤ κ₀ → 1 ≤ B * κ * R →
    ∀ (δ : G → ℝ) (u : Fin 3 → G → ℂ) (μ : G → ℝ), WaveData (6 / 5 * R) δ u μ → ∑ n ∈ HX (6 / 5 * R), μ n ≤ κ ^ 2 * R →
    (∀ i, ∑ n ∈ HX R, ‖wv δ u i n - 1‖ ≤ ε₀ * R ^ 2) →
    ∃ (l : ℝ) (c : Fin 3 → ℂ), (∀ i, ‖c i‖ = 1) ∧ c 0 * c 1 * c 2 = 1 ∧ |l| * R ≤ 1 / 100 ∧
      ∀ i, ∑ n ∈ HX (105 / 100 * R), ‖wv δ u i n - plane l c i n‖ ≤ C * (κ * R ^ 2) := by
  obtain ⟨ε₀, hε₀, C', R₁, c₁, N, hC', hc₁, hreset⟩ := reset
  obtain ⟨C1, hC1, hKK⟩ := L1_KK_sub
  obtain ⟨C2, hC2, hWs⟩ := L1_W_step
  refine ⟨ε₀, hε₀, fun B hB => ?_⟩
  have hB0 : 0 < B := by linarith
  set C3 : ℝ := 2 * C2 * (476100 * B + 1) + C1 with hC3
  have hC30 : 0 ≤ C3 := by positivity
  set Q : ℝ := B * |R₁| + 400 * B + C3 / c₁ + 300 * B * (2 * (|N| + 1)) + 1 with hQ
  have q1 : 0 ≤ B * |R₁| := by positivity
  have q2 : 0 ≤ 400 * B := by positivity
  have q3 : 0 ≤ C3 / c₁ := by positivity
  have q4 : 0 ≤ 300 * B * (2 * (|N| + 1)) := by positivity
  have hQ0 : 0 < Q := by positivity
  refine ⟨C' * C3, 1 / Q, by positivity, by positivity, fun κ R hκ hκ0 hR δ u μ hW hM hone => ?_⟩
  have hκQ : κ * Q ≤ 1 := by
    rw [le_div_iff₀ hQ0] at hκ0
    exact hκ0
  have use : ∀ q : ℝ, q ≤ Q → κ * q ≤ 1 := fun q hq => (mul_le_mul_of_nonneg_left hq hκ.le).trans hκQ
  have u1 := use (B * |R₁|) (by linarith)
  have u2 := use (400 * B) (by linarith)
  have u3 := use (C3 / c₁) (by linarith)
  have u4 := use (300 * B * (2 * (|N| + 1))) (by linarith)
  have u5 := use 1 (by linarith)
  have hBκ : 0 < B * κ := by positivity
  have hRR : R₁ ≤ R := by
    refine (le_abs_self _).trans (le_of_mul_le_mul_left ?_ hBκ)
    linarith
  have hR400 : 400 ≤ R := by
    refine le_of_mul_le_mul_left ?_ hBκ
    linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨m, hm1, hmN, hmR, hm2, hm3⟩ := exists_scale hB0 hκ hR (N := |N| + 1) (by linarith [abs_nonneg N]) (by linarith)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  set M := ∑ n ∈ HX (6 / 5 * R), μ n with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  have hRad : 115 / 100 * R + 12 * m + 4 ≤ 6 / 5 * R := by linarith
  set W : Fin 3 → G → ℂ := fun i => act (KK m) (wv δ u i) with hWdef
  have t1 : ∀ i, L1 (act (X i) (W i) - W i) (115 / 100 * R) ≤ C2 * (476100 * B + 1) * (κ * R) := by
    intro i
    refine (hWs hW i m (115 / 100 * R) hm1 (by linarith) hRad).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC2
    have a1 : (115 / 100 * R) ^ 2 / (m : ℝ) ^ 2 ≤ 476100 * B * (κ * R) := by
      rw [div_le_iff₀ (by positivity)]
      calc (115 / 100 * R) ^ 2 = 13225 / 10000 * R * R := by ring
        _ ≤ 13225 / 10000 * R * (360000 * B * κ * (m : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    have a2 : κ ^ 2 * R ≤ κ * R := by
      have : κ ^ 2 ≤ κ := by nlinarith
      gcongr
    linarith
  have t2 : ∀ i, L1 (W i - fun n => fm m (δ n) * wv δ u i n) (115 / 100 * R) ≤ C1 * (κ * R ^ 2) := by
    intro i
    refine (hKK hW i m (115 / 100 * R) hm1 (by linarith)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC1
    have a1 : (m : ℝ) ^ 2 * κ ≤ R := hm2.trans (div_le_self hR0.le hB)
    calc (m : ℝ) ^ 2 * M ≤ (m : ℝ) ^ 2 * (κ ^ 2 * R) := by gcongr
      _ = ((m : ℝ) ^ 2 * κ) * (κ * R) := by ring
      _ ≤ R * (κ * R) := by gcongr
      _ = κ * R ^ 2 := by ring
  have b0 : 0 ≤ κ * R ^ 2 := by positivity
  obtain ⟨l, c, h1, h2, h3, h4⟩ := hreset R (C3 * (κ * R ^ 2)) m δ u W hRR (by linarith) (by positivity) (by
      have : κ * C3 ≤ c₁ := by
        rw [mul_div_assoc', div_le_one hc₁] at u3
        exact u3
      calc C3 * (κ * R ^ 2) = (κ * C3) * R ^ 2 := by ring
        _ ≤ c₁ * R ^ 2 := by gcongr) hm1 (by linarith [le_abs_self N]) hW.unit hW.prod
    (fun i t => (shiftLE_of_step (by positivity) (by positivity) i (t1 i) t).mono le_rfl (by
      have a1 : 0 ≤ C2 * (476100 * B + 1) * (κ * R ^ 2) := by positivity
      have a2 : 0 ≤ C1 * (κ * R ^ 2) := by positivity
      rw [hC3]
      calc 115 / 100 * R * (C2 * (476100 * B + 1) * (κ * R)) = 115 / 100 * (C2 * (476100 * B + 1) * (κ * R ^ 2)) := by ring
        _ ≤ _ := by linarith))
    (fun i => (t2 i).trans (by
      rw [hC3]
      refine mul_le_mul_of_nonneg_right ?_ b0
      have : 0 ≤ 2 * C2 * (476100 * B + 1) := by positivity
      linarith))
    (fun i => by
      have a1 : ∀ n, W i n - 1 = act (KK m) (wv δ u i - fun _ => 1) n := by
        intro n
        rw [act_sub_right, act_KK_const hm1]
        rfl
      simp only [a1]
      refine (L1_act_KK hm1 (wv δ u i - fun _ => 1) (9 / 10 * R)).trans ((L1_mono _ (s := R) (by linarith)).trans ?_)
      exact hone i)
  exact ⟨l, c, h1, h2, h3, fun i => (h4 i).trans (le_of_eq (by ring))⟩

end

end E99Hoop.Lat
