module

public import E99Hoop.Exchange.RimBound
public import E99Hoop.Interfaces.HoopLimit
public import E99Hoop.Interfaces.WEven
public import E99Hoop.Poly.RoundOpt

@[expose] public section

/-!
# Corollary 5.2: long hoops cost at most the mean free wall (Lean push HEXCH)

**`exchangeFree_holds : ExchangeFree`**: for bare hoops that are minimal optima with diameters → ∞, `Ex(A_n) ≤ (∫ w + ε) R_n` for large `n`, the integral over a full turn.
Nothing is kept: the whole rim is rebuilt with flat walls over one unit lattice (`rim_bound` with no window). Only that `A_n` is an optimum is used, not that it is minimal.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop

noncomputable section

namespace Exchange

/-- The error terms are small against the diameter. -/
theorem err_small (C₁ C₂ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℝ in atTop, C₁ * (D / √√D) + C₂ ≤ ε * (D / 2) := by
  have h1 : Tendsto (fun D : ℝ => √√D) atTop atTop := Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  filter_upwards [h1.eventually_ge_atTop (4 * |C₁| / ε + 1), eventually_ge_atTop (4 * |C₂| / ε), eventually_gt_atTop 0] with D h2 h3 h4
  have h5 : 0 < √√D := lt_of_lt_of_le (by positivity) h2
  have h6 : |C₁| * (D / √√D) ≤ ε * D / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ h5]
    have h7 : 4 * |C₁| / ε ≤ √√D := by linarith
    rw [div_le_iff₀ hε] at h7
    nlinarith
  have h8 : |C₂| ≤ ε * D / 4 := by
    rw [div_le_iff₀ hε] at h3
    linarith
  have h9 : C₁ * (D / √√D) ≤ |C₁| * (D / √√D) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  linarith [le_abs_self C₂]

theorem w_bound (x : ℝ) : 0 ≤ w x ∧ w x ≤ 1 := by
  obtain ⟨h1, h2⟩ := wallBasics_holds.2 x
  refine ⟨h1, h2.trans ?_⟩
  have : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

theorem intervalIntegrable_w (f : ℝ → ℝ) (hf : Measurable f) (a b : ℝ) : IntervalIntegrable (fun x => w (f x)) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ((wallBasics_holds.1.comp hf).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  change ‖w (f x)‖ ≤ ‖(1 : ℝ)‖
  rw [Real.norm_of_nonneg (w_bound _).1, norm_one]
  exact (w_bound _).2

theorem w_two_pi : Function.Periodic w (2 * π) := by
  intro x
  have := w_add_int x 6
  rwa [show x + ((6 : ℤ) : ℝ) * (π / 3) = x + 2 * π by push_cast; ring] at this

/-- Over a full round of directions the tilts run through a full turn. -/
theorem round_integral (θ a : ℝ) : ∫ x in Set.Ioc a (a + 2 * π), w (θ - (x + π)) = ∫ x in turn, w x := by
  have hpi := Real.pi_pos
  rw [turn, ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith)]
  have h1 : (fun x => w (θ - (x + π))) = fun x => w ((θ - π) - x) := by
    funext x
    congr 1
    ring
  rw [h1, intervalIntegral.integral_comp_sub_left (fun x => w x)]
  have h2 := w_two_pi.intervalIntegral_add_eq (θ - π - (a + 2 * π)) 0
  rw [zero_add] at h2
  rw [← h2]
  congr 1
  ring

/-- The cells of a round. -/
theorem sum_cells (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b) (a : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∑ q ∈ Finset.range Q, ∫ x in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), f x = ∫ x in Set.Ioc a (a + 2 * π), f x := by
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL : 0 < 2 * π / Q := by positivity
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (a := fun q : ℕ => a + q * (2 * π / Q)) (n := Q) fun q _ => hf _ _
  have h2 : a + (Q : ℝ) * (2 * π / Q) = a + 2 * π := by field_simp
  simp only [Nat.cast_zero, zero_mul, add_zero, h2] at h1
  rw [← intervalIntegral.integral_of_le (by linarith), ← h1]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← intervalIntegral.integral_of_le (by nlinarith)]
  push_cast
  rfl

/-- One hoop with everything the count needs, the directions starting in `[0, 2π]`. -/
theorem exists_blocks {N : ℕ} {B η : ℝ} (hN : 4 ≤ N) (hB : 0 ≤ B) (hη : 0 < η) (hη1 : η ≤ 1 / 8) : ∃ β > 0, ∃ D₀ : ℝ, 400 ≤ D₀ ∧
    ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (o : ℝ²), Hoop A k v → RoundAt A o → D₀ ≤ Metric.diam (A : Set ℝ²) →
      ∃ α φ : ℤ → ℝ, IsAngles k v α ∧ IsPolar A v α o φ ∧ 0 ≤ α 0 ∧ α 0 ≤ 2 * π ∧ Blocks A v α N B η β := by
  obtain ⟨β, hβ, D₀, hD₀, H⟩ := blockGeometry N B η hN hB hη hη1
  refine ⟨β, hβ, D₀, hD₀, fun A k v o h ho hD => ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨α, hα⟩ := h.exists_angles
  obtain ⟨φ, hφ⟩ := ho.exists_polar h hα (hD₀.trans hD)
  set m := -⌊α 0 / (2 * π)⌋ with hm
  have e1 : α 0 / (2 * π) * (2 * π) = α 0 := div_mul_cancel₀ _ (by positivity)
  have e2 := mul_le_mul_of_nonneg_right (Int.floor_le (α 0 / (2 * π))) (show 0 ≤ 2 * π by positivity)
  have e3 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (α 0 / (2 * π))) (show 0 < 2 * π by positivity)
  obtain ⟨h1, h2, h3, h4⟩ := H A k v _ o _ h (hα.shift m) ho (hφ.shift m) hD
  refine ⟨_, _, hα.shift m, hφ.shift m, ?_, ?_, ⟨h1, h2, h3, h4⟩⟩
  · rw [hm]
    push_cast
    linarith
  · rw [hm]
    push_cast
    linarith

end Exchange

open Exchange

/-- **Corollary 5.2.** -/
theorem exchangeFree_holds : ExchangeFree := by
  intro A hA 𝒯 h𝒯 ε hε
  have hpi := Real.pi_pos
  set ε₁ := ε / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨N, B, ρ, hN, hB, hρ, H⟩ := tiltRates4 0 ε₁ hε₁0
  set η := min ε₁ (1 / 4) / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 8 := by
    have := min_le_right ε₁ (1 / 4)
    linarith
  obtain ⟨β, hβ, D₀, hD₀, hgeo⟩ := exists_blocks hN hB hη0 hη1
  obtain ⟨Q, hQ1⟩ := exists_nat_gt (2 * π / ρ)
  have hQ' : (0 : ℝ) < Q := lt_trans (by positivity) hQ1
  have hQ : 0 < Q := by exact_mod_cast hQ'
  have hQρ : 2 * π / Q ≤ ρ := by
    rw [div_lt_iff₀ hρ] at hQ1
    rw [div_le_iff₀ hQ']
    linarith
  obtain ⟨P, hP⟩ := exists_tile 0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  filter_upwards [hA.diam.eventually_ge_atTop D₀,
    hA.diam.eventually (err_small (90 * Q) (9 * Q * N + 5 * (N + 8) ^ 2 * (2 * π / β + 1) + 1) (show 0 < ε / 2 by positivity))] with n hn herr
  obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
  obtain ⟨o, ho⟩ := h.exists_roundAt_opt (hA.opt n).1 (hD₀.trans hn)
  obtain ⟨α, φ, hα, hφ, ha0, ha1, hBl⟩ := hgeo _ k v o h ho hn
  obtain ⟨c, g, hc, hc9, hw, hsum⟩ := H (α 0) ha0 ha1 Q hQ hQρ
  have hb := rim_bound h (hA.opt n).1 (h𝒯 n) hα hφ (hD₀.trans hn) hP 0 hN hB hη0 hη1 hβ hBl hQ hc hc9
    (fun q hq hg x h1 h2 o' P' hP' => by
      obtain ⟨V, h3, h4, h5⟩ := hw q hq hg x h1 h2 0 (by simpa using hρ.le) o' P' hP'
      exact ⟨V, ⟨h3, h4⟩, h5⟩)
    (U := Finset.range Q) (M := ∅) (In := ∅) (fun j hj => Or.inr (Or.inl (Finset.mem_range.2 (cellOf_spec hα hQ hj).1)))
    (K := ∅) (by simp [Sep]) (by simp) (by simp) (Kb := ∅) (by simp) (by simp) (by simp)
  have hs := hsum _ subset_rfl
  rw [sum_cells _ (intervalIntegrable_w _ (by fun_prop)) _ hQ, round_integral, ← Finset.mul_sum] at hs
  have hsc : ∑ q ∈ Finset.range Q, c q ≤ 9 * Q := by
    refine (Finset.sum_le_sum fun q _ => (hc q).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hsc0 : 0 ≤ ∑ q ∈ Finset.range Q, c q := Finset.sum_nonneg fun q _ => (hc q).1
  simp only [measureReal_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero] at hb
  set D := Metric.diam (A n : Set ℝ²) with hD
  have hD4 : 400 ≤ D := hD₀.trans hn
  set I := ∫ x in turn, w x with hI
  set s := ∑ q ∈ Finset.range Q, c q with hs'
  set y := D / √√D with hy
  have hy0 : 0 ≤ y := by positivity
  have e1 : N * perCell D N Q * s = D / 2 * (2 * π / Q * s) + (10 * y + N) * s := by
    have e0 : N * perCell D N Q = D / 2 * (2 * π / Q) + 10 * y + N := by
      rw [perCell, ← hy, mul_add, mul_div_cancel₀ _ hN0.ne', mul_one]
    rw [e0]
    ring
  have e2 : D / 2 * (2 * π / Q * s) ≤ D / 2 * (I + 4 * ε₁) := mul_le_mul_of_nonneg_left hs (by linarith)
  have e3 : (10 * y + N) * s ≤ (10 * y + N) * (9 * Q) := mul_le_mul_of_nonneg_left hsc (by positivity)
  rw [e1] at hb
  rw [radius, ← hD]
  have e4 : D / 2 * (I + 4 * ε₁) = (I + ε / 2) * (D / 2) := by rw [hε₁]; ring
  have e5 : (I + ε) * (D / 2) = (I + ε / 2) * (D / 2) + ε / 2 * (D / 2) := by ring
  rw [e5]
  linarith

end

end E99Hoop
