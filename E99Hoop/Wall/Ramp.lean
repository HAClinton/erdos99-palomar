module

public import E99Hoop.Wall.LatSum

@[expose] public section

/-!
# The ramp doesn't matter (Lean push HWALL, helper A)

* `abs_ramp_sub_le`, `ramp_affine`, `integral_ramp`, `rampSum_eq`: small facts on ramps.
* `stretchChange : StretchChange` (with the constant 54: `stretchChange_explicit`).
* `costLE_of_stretches`: one ramp, arbitrarily long stretches of cost at most `c·N` give `CostLE … (c + 54/K₁)`; `costLE_of_forall`: ramps as long as wanted give `CostLE … c`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

theorem abs_ramp_sub_le {T K : ℝ} (hK : 0 < K) (d d' : ℝ) : |ramp T K d - ramp T K d'| ≤ 1 / K * |d - d'| := by
  have h1 : (T + K - d) / K - (T + K - d') / K = -(1 / K * (d - d')) := by
    field_simp
    ring
  have h2 : |(T + K - d) / K - (T + K - d') / K| = 1 / K * |d - d'| := by
    rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / K)]
  rw [← h2]
  unfold ramp
  generalize (T + K - d) / K = x
  generalize (T + K - d') / K = y
  rw [max_comm 0, max_comm 0, min_comm 1, min_comm 1]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

theorem ramp_mid {T K d : ℝ} (hK : 0 < K) (h1 : T ≤ d) (h2 : d ≤ T + K) : ramp T K d = (T + K - d) / K := by
  rw [ramp, min_eq_right (by rw [div_le_one hK]; linarith), max_eq_right (div_nonneg (by linarith) hK.le)]

/-- Farther than 2 from both kinks a ramp is affine on an interval of radius 2. -/
theorem ramp_affine {T K y : ℝ} (hK : 0 < K) (h1 : 2 < |y - T|) (h2 : 2 < |y - (T + K)|) :
    ∃ a b : ℝ, ∀ z, |z - y| ≤ 2 → ramp T K z = a * z + b := by
  rcases lt_abs.1 h1 with h1 | h1
  · rcases lt_abs.1 h2 with h2 | h2
    · refine ⟨0, 0, fun z hz => ?_⟩
      rw [ramp_eq_zero hK (by linarith [(abs_le.1 hz).1])]
      ring
    · refine ⟨-1 / K, (T + K) / K, fun z hz => ?_⟩
      rw [ramp_mid hK (by linarith [(abs_le.1 hz).1]) (by linarith [(abs_le.1 hz).2])]
      ring
  · refine ⟨0, 1, fun z hz => ?_⟩
    rw [ramp_eq_one hK (by linarith [(abs_le.1 hz).2])]
    ring

theorem continuous_ramp (T K : ℝ) : Continuous (ramp T K) := by
  unfold ramp
  fun_prop

/-- The area under a ramp. -/
theorem integral_ramp {T K D : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (hD : T + K ≤ D) : ∫ d in (0 : ℝ)..D, ramp T K d = T + K / 2 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (ramp T K) volume a b := fun a b => (continuous_ramp T K).intervalIntegrable a b
  have h1 : ∫ d in (0 : ℝ)..T, ramp T K d = T := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro d hd
      rw [Set.uIcc_of_le hT] at hd
      exact ramp_eq_one hK hd.2
  have h2 : ∫ d in T..(T + K), ramp T K d = K / 2 := by
    rw [intervalIntegral.integral_congr (g := fun d => (T + K - d) / K)]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun d => -((T + K - d) ^ 2 / (2 * K)))]
      · field_simp
        ring
      · intro y _
        have h5 : HasDerivAt (fun d : ℝ => T + K - d) (-1) y := by simpa using (hasDerivAt_id y).const_sub (T + K)
        refine ((h5.pow 2).div_const (2 * K)).neg.congr_deriv ?_
        field_simp
        norm_num
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro d hd
      rw [Set.uIcc_of_le (by linarith)] at hd
      exact ramp_mid hK hd.1 hd.2
  have h3 : ∫ d in (T + K)..D, ramp T K d = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro d hd
      rw [Set.uIcc_of_le hD] at hd
      exact ramp_eq_zero hK hd.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (T + K)) (hi _ D), ← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi _ (T + K)),
    h1, h2, h3, add_zero]

/-- The ramp sum may run over a deeper strip. -/
theorem rampSum_eq (X : Set ℝ²) {T K D : ℝ} (hK : 0 < K) (hD : T + K ≤ D) (s N : ℝ) :
    ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) = ∑ᶠ p ∈ strip X s N D, ramp T K (-p 1) := by
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext p
  simp only [Set.mem_inter_iff, Function.mem_support]
  refine and_congr_left fun hp => ?_
  have h : -p 1 < T + K := by
    by_contra hc
    exact hp (ramp_eq_zero hK (not_lt.1 hc))
  exact ⟨fun h1 => ⟨h1.1, h1.2.1, h1.2.2.1, by linarith⟩, fun h1 => ⟨h1.1, h1.2.1, h1.2.2.1, by linarith⟩⟩

/-- **`StretchChange`, with the constant 54.** -/
theorem stretchChange_explicit {τ : ℝ} {o : ℝ²} {X : Set ℝ²} {T₀ T K T' K' : ℝ} (s : ℝ) {N : ℝ} (hX : IsWallBelow (unitLattice τ o) X T₀) (h0 : 0 ≤ T₀)
    (hT : T₀ ≤ T) (hT' : T₀ ≤ T') (hK : 1 ≤ K) (hK' : 1 ≤ K') (hN : 0 ≤ N) :
    |stretchCost X T K s N - stretchCost X T' K' s N| ≤ 54 * (N * (1 / K + 1 / K') + (T + K + T' + K' + 1)) := by
  classical
  have k0 : 0 < K := by linarith
  have k0' : 0 < K' := by linarith
  set D := T + K + T' + K' with hD
  set L := 1 / K + 1 / K' with hL
  have hL0 : 0 ≤ L := by positivity
  have hL2 : L ≤ 2 := by
    have h1 : 1 / K ≤ 1 := (div_le_one k0).2 hK
    have h2 : 1 / K' ≤ 1 := (div_le_one k0').2 hK'
    linarith
  set φ : ℝ → ℝ := fun y => ramp T K (-y) - ramp T' K' (-y) with hφ
  have hdeep : ∀ y, φ y ≠ 0 → y < -T₀ ∧ -D < y := by
    intro y hy
    constructor
    · by_contra hc
      refine hy ?_
      change ramp T K (-y) - ramp T' K' (-y) = 0
      rw [ramp_eq_one k0 (by linarith), ramp_eq_one k0' (by linarith), sub_self]
    · by_contra hc
      refine hy ?_
      change ramp T K (-y) - ramp T' K' (-y) = 0
      rw [ramp_eq_zero k0 (by linarith), ramp_eq_zero k0' (by linarith), sub_self]
  have hfin := strip_finite hX.1 hX.2.1 s N D
  -- the difference of the ramp sums is a lattice sum
  have hsum : ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) - ∑ᶠ p ∈ strip X s N (T' + K'), ramp T' K' (-p 1) =
      ∑ᶠ p ∈ latStretch τ o s N, φ (p 1) := by
    rw [rampSum_eq X k0 (show T + K ≤ D by linarith) s N, rampSum_eq X k0' (show T' + K' ≤ D by linarith) s N, ← finsum_mem_sub_distrib _ _ hfin]
    refine finsum_mem_inter_support_eq _ _ _ ?_
    ext p
    simp only [Set.mem_inter_iff, Function.mem_support]
    refine and_congr_left fun hp => ?_
    obtain ⟨h1, h2⟩ := hdeep (p 1) hp
    exact ⟨fun h => ⟨(hX.2.2 p h1).1 h.1, h.2.1, h.2.2.1⟩, fun h => ⟨(hX.2.2 p h1).2 h.1, h.2.1, h.2.2, h2.le⟩⟩
  have hint : ∫ y, φ y = T + K / 2 - (T' + K' / 2) := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -D) (b := 0) (fun y hy => ⟨(hdeep y hy).2, by linarith [(hdeep y hy).1]⟩)]
    have h1 := intervalIntegral.integral_comp_neg (a := -D) (b := 0) (fun d => ramp T K d - ramp T' K' d)
    rw [neg_neg, neg_zero] at h1
    refine h1.trans ?_
    rw [intervalIntegral.integral_sub ((continuous_ramp T K).intervalIntegrable _ _) ((continuous_ramp T' K').intervalIntegrable _ _),
      integral_ramp (by linarith) k0 (by linarith), integral_ramp (by linarith) k0' (by linarith)]
  set kinks : Finset ℝ := {-T, -(T + K), -T', -(T' + K')} with hkinks
  have hcard : (kinks.card : ℝ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  have main := latSum_explicit τ o φ L (-D) 0 kinks s N hL0 (by linarith) hN
    (fun y z => by
      have h1 := abs_ramp_sub_le (T := T) k0 (-y) (-z)
      have h2 := abs_ramp_sub_le (T := T') k0' (-y) (-z)
      have h3 : |(-y) - (-z)| = |y - z| := by rw [← abs_neg]; congr 1; ring
      rw [h3] at h1 h2
      have h4 : φ y - φ z = (ramp T K (-y) - ramp T K (-z)) - (ramp T' K' (-y) - ramp T' K' (-z)) := by rw [hφ]; ring
      rw [h4, hL, add_mul]
      exact (abs_sub _ _).trans (add_le_add h1 h2))
    (fun y => abs_le.2 ⟨by
      change -1 ≤ ramp T K (-y) - ramp T' K' (-y)
      linarith [ramp_nonneg T K (-y), ramp_le_one T' K' (-y)], by
      change ramp T K (-y) - ramp T' K' (-y) ≤ 1
      linarith [ramp_nonneg T' K' (-y), ramp_le_one T K (-y)]⟩)
    (fun y hy => by
      by_contra hc
      obtain ⟨h1, h2⟩ := hdeep y hc
      exact hy ⟨h2.le, by linarith⟩)
    (fun y hy => by
      have q : ∀ t : ℝ, 2 < |y - -t| → 2 < |-y - t| := fun t ht => by
        rw [← abs_neg]
        convert ht using 2
        ring
      obtain ⟨a, b, hab⟩ := ramp_affine k0 (q _ (hy (-T) (by simp [hkinks]))) (q _ (hy (-(T + K)) (by simp [hkinks])))
      obtain ⟨a', b', hab'⟩ := ramp_affine k0' (q _ (hy (-T') (by simp [hkinks]))) (q _ (hy (-(T' + K')) (by simp [hkinks])))
      refine ⟨-a + a', b - b', fun z hz => ?_⟩
      have hz' : |-z - -y| ≤ 2 := by
        rw [← abs_neg]
        convert hz using 2
        ring
      change ramp T K (-z) - ramp T' K' (-z) = _
      rw [hab _ hz', hab' _ hz']
      ring)
  have hdiff : stretchCost X T K s N - stretchCost X T' K' s N = -(√3 / 2 * (∑ᶠ p ∈ latStretch τ o s N, φ (p 1)) - N * ∫ y, φ y) := by
    rw [hint, ← hsum]
    unfold stretchCost
    ring
  rw [hdiff, abs_neg]
  refine main.trans ?_
  have h5 : L * kinks.card * (N + 1) ≤ L * 4 * (N + 1) := by gcongr
  have h6 : 0 ≤ N * L := by positivity
  have h7 : 0 ≤ D := by linarith
  linarith

/-- **`StretchChange` holds**: the ramp doesn't matter. -/
theorem stretchChange : StretchChange :=
  ⟨54, by norm_num, fun _ _ _ _ _ _ _ _ s _ hX h0 hT hT' hK hK' hN => stretchChange_explicit s hX h0 hT hT' hK hK' hN⟩

/-- **One ramp, arbitrarily long cheap stretches**: a wall whose stretches with the ramp `T₁, K₁` cost at most `c·N` for arbitrarily large `N` costs at most `c + 54/K₁`. -/
theorem costLE_of_stretches {τ : ℝ} {o : ℝ²} {X : Set ℝ²} {T₀ T₁ K₁ c : ℝ} (hX : IsWallBelow (unitLattice τ o) X T₀) (h0 : 0 ≤ T₀) (hT : T₀ ≤ T₁) (hK : 1 ≤ K₁)
    (h : ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ stretchCost X T₁ K₁ s N ≤ c * N) : CostLE (unitLattice τ o) X (c + 54 / K₁) := by
  intro δ hδ M
  set K := max (max M 1) (216 / δ) with hKdef
  have hKM : M ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK1 : 1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKδ : 216 / δ ≤ K := le_max_right _ _
  have k0 : 0 < K := by linarith
  have k1 : 0 < K₁ := by linarith
  set E := 54 * (T₁ + K + T₁ + K₁ + 1) with hE
  obtain ⟨s, N, hN, hcost⟩ := h (max 1 (max (M * (T₁ + K + 1)) (4 * E / δ)))
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNM : M * (T₁ + K + 1) ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNE : 4 * E / δ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  refine ⟨T₁, K, s, N, h0.trans hT, k0, by linarith, hKM, hNM, hX.mono hT, ?_⟩
  have h1 := (abs_le.1 (stretchChange_explicit (T := T₁) (K := K) (T' := T₁) (K' := K₁) s hX h0 hT hT hK1 hK (by linarith : 0 ≤ N))).2
  have h2 : 54 * (1 / K) ≤ δ / 4 := by
    rw [div_le_iff₀ hδ] at hKδ
    rw [mul_one_div, div_le_iff₀ k0]
    linarith
  have h3 : E ≤ δ / 4 * N := by
    rw [div_le_iff₀ hδ] at hNE
    linarith
  have h4 : 54 * (N * (1 / K + 1 / K₁) + (T₁ + K + T₁ + K₁ + 1)) = 54 * (1 / K) * N + 54 / K₁ * N + E := by
    rw [hE]
    ring
  have h5 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ N)
  have h6 : 0 ≤ δ * N := by positivity
  rw [h4] at h1
  linarith

/-- **Ramps as long as wanted**: if for every `ε` there is a ramp with `K₁ ≥ 1/ε` for which arbitrarily long stretches cost at most `(c + ε)·N`, the wall costs at most `c`. -/
theorem costLE_of_forall {τ : ℝ} {o : ℝ²} {X : Set ℝ²} {T₀ c : ℝ} (hX : IsWallBelow (unitLattice τ o) X T₀) (h0 : 0 ≤ T₀)
    (h : ∀ ε > 0, ∃ T₁ K₁ : ℝ, T₀ ≤ T₁ ∧ 1 ≤ K₁ ∧ 1 / ε ≤ K₁ ∧ ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ stretchCost X T₁ K₁ s N ≤ (c + ε) * N) :
    CostLE (unitLattice τ o) X c := by
  intro δ hδ M
  obtain ⟨T₁, K₁, hT, hK, hKε, h1⟩ := h (δ / 110) (by positivity)
  obtain ⟨T, K, s, N, a1, a2, a3, a4, a5, a6, a7⟩ := costLE_of_stretches hX h0 hT hK h1 (δ / 2) (by positivity) M
  refine ⟨T, K, s, N, a1, a2, a3, a4, a5, a6, a7.trans (mul_le_mul_of_nonneg_right ?_ a3.le)⟩
  have h2 : 54 / K₁ ≤ 54 * (δ / 110) := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ (by positivity)] at hKε
    linarith
  linarith

end

end E99Hoop
