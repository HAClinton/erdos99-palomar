module

public import E99Hoop.Wall.Ramp

@[expose] public section

/-!
# The bare lattice as a wall (Lean push HWALL, helper A)

* `bare τ`: the sites of `unitLattice τ 0` with height ≤ 0. `isWall_bare`: a wall of skin depth 0.
* `stretchCost_add`: the costs of two stretches side by side add up.
* `half_sum_ge`: the ramp sum of `bare τ` over `[-N, N)` is at least `(2/√3)N(2T + K)`, up to `C(N/K + T + K + 1)`, by the point reflection in 0; sites on the line count half.
* `bare_double`, `bare_finite`: the finite form, one of the stretches `[0, N)`, `[-N, 0)` costs at most `√3/4·N + 12(N/K + T + K + 1)`.
* `sqrt3_div_four_mem`: `√3/4 ∈ wallCosts τ` at every tilt.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- The bare lattice wall at tilt `τ`. -/
def bare (τ : ℝ) : Set ℝ² := {p ∈ unitLattice τ 0 | p 1 ≤ 0}

theorem isWall_bare (τ : ℝ) : IsWallBelow (unitLattice τ 0) (bare τ) 0 :=
  ⟨(sep_unitLattice τ 0).mono fun _ hp => hp.1, fun _ hp => hp.2, fun _ hp => ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩⟩

/-- **Stretches side by side**: their costs add up. -/
theorem stretchCost_add {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K s : ℝ) {N N' : ℝ} (hN : 0 ≤ N) (hN' : 0 ≤ N') :
    stretchCost X T K s N + stretchCost X T K (s + N) N' = stretchCost X T K s (N + N') := by
  have hu : strip X s (N + N') (T + K) = strip X s N (T + K) ∪ strip X (s + N) N' (T + K) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_ge (p 0) (s + N) with h | h
      · exact Or.inl ⟨h1, h2, h, h4⟩
      · exact Or.inr ⟨h1, h, by linarith, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, h2, by linarith, h4⟩
      · exact ⟨h1, by linarith, by linarith, h4⟩
  have hd : Disjoint (strip X s N (T + K)) (strip X (s + N) N' (T + K)) := by
    rw [Set.disjoint_left]
    rintro p ⟨-, -, h1, -⟩ ⟨-, h2, -⟩
    linarith
  unfold stretchCost
  rw [hu, finsum_mem_union hd (strip_finite hs hy _ _ _) (strip_finite hs hy _ _ _)]
  ring

theorem integral_ramp_abs {T K : ℝ} (hT : 0 ≤ T) (hK : 0 < K) : ∫ y, ramp T K |y| = 2 * T + K := by
  have hc : Continuous fun y : ℝ => ramp T K |y| := (continuous_ramp T K).comp continuous_abs
  have hD : 0 ≤ T + K := by linarith
  have hsupp : Function.support (fun y : ℝ => ramp T K |y|) ⊆ Set.Ioc (-(T + K)) (T + K) := by
    intro y hy
    have h : |y| < T + K := by
      by_contra h
      exact hy (ramp_eq_zero hK (not_lt.1 h))
    exact ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩
  have h1 : ∫ y in (0 : ℝ)..(T + K), ramp T K |y| = T + K / 2 := by
    rw [← integral_ramp hT hK le_rfl]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hD] at hy
    rw [abs_of_nonneg hy.1]
  have h2 : ∫ y in (-(T + K))..0, ramp T K |y| = T + K / 2 := by
    have h3 := intervalIntegral.integral_comp_neg (a := -(T + K)) (b := 0) fun y => ramp T K |y|
    rw [neg_neg, neg_zero, h1] at h3
    simpa only [abs_neg] using h3
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), h1, h2]
  ring

theorem ramp_abs_affine {T K y : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (h1 : 2 < |y - T|) (h2 : 2 < |y - -T|) (h3 : 2 < |y - (T + K)|) (h4 : 2 < |y - -(T + K)|) :
    ∃ a b : ℝ, ∀ z, |z - y| ≤ 2 → ramp T K |z| = a * z + b := by
  rcases le_or_gt 2 y with hy | hy
  · obtain ⟨a, b, h⟩ := ramp_affine hK h1 h3
    refine ⟨a, b, fun z hz => ?_⟩
    rw [abs_of_nonneg (by linarith [(abs_le.1 hz).1]), h z hz]
  rcases le_or_gt y (-2) with hy' | hy'
  · have q : ∀ t : ℝ, 2 < |y - -t| → 2 < |-y - t| := fun t ht => by
      rw [← abs_neg]
      convert ht using 2
      ring
    obtain ⟨a, b, h⟩ := ramp_affine hK (q _ h2) (q _ h4)
    refine ⟨-a, b, fun z hz => ?_⟩
    have hz' : |-z - -y| ≤ 2 := by
      rw [← abs_neg]
      convert hz using 2
      ring
    rw [abs_of_nonpos (by linarith [(abs_le.1 hz).2]), h _ hz']
    ring
  · refine ⟨0, 1, fun z hz => ?_⟩
    have hz' := abs_le.1 hz
    have e1 : y - T < -2 := by
      rcases lt_abs.1 h1 with h | h <;> linarith
    have e2 : 2 < y - -T := by
      rcases lt_abs.1 h2 with h | h <;> linarith
    rw [ramp_eq_one hK (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring

/-- **The reflection trick.** The ramp sum of the bare lattice over `[-N, N)` is at least the integral, and sites on the line `y = 0` (any finite set `Z₀` of them)
count half on top of it. -/
theorem half_sum_ge (τ : ℝ) {T K N : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 0 ≤ N) (Z₀ : Finset ℝ²)
    (hZ : ∀ p ∈ Z₀, p ∈ unitLattice τ 0 ∧ -N ≤ p 0 ∧ p 0 < N ∧ p 1 = 0) :
    N * (2 * T + K) + √3 / 4 * Z₀.card - 24 * (N / K + T + K + 1) ≤ √3 / 2 * ∑ᶠ p ∈ strip (bare τ) (-N) (2 * N) (T + K), ramp T K (-p 1) := by
  classical
  have k0 : 0 < K := by linarith
  set D := T + K with hD
  have hD0 : 0 < D := by linarith
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h3 : √3 ≤ 9 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  set F : ℝ² → ℝ := fun p => ramp T K |p 1| with hF
  have hF0 : ∀ p, 0 ≤ F p := fun p => ramp_nonneg _ _ _
  have hF1 : ∀ p, F p ≤ 1 := fun p => ramp_le_one _ _ _
  have hsep := sep_unitLattice τ 0
  have hfin : {p | p ∈ unitLattice τ 0 ∧ (-N ≤ p 0 ∧ p 0 < N) ∧ -D ≤ p 1 ∧ p 1 ≤ D}.Finite := by
    refine (rect_finite hsep (-N) N (-D) D).subset ?_
    rintro p ⟨hp, ⟨h4, h5⟩, h6⟩
    exact ⟨hp, ⟨h4, h5.le⟩, h6⟩
  set S := hfin.toFinset with hSdef
  have hS : ∀ p, p ∈ S ↔ p ∈ unitLattice τ 0 ∧ (-N ≤ p 0 ∧ p 0 < N) ∧ -D ≤ p 1 ∧ p 1 ≤ D := fun p => by
    rw [hSdef, Set.Finite.mem_toFinset]
    rfl
  -- the whole sum
  have hall : ∑ᶠ p ∈ latStretch τ 0 (-N) (2 * N), ramp T K |p 1| = ∑ p ∈ S, F p := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext p
    simp only [Set.mem_inter_iff, Finset.mem_coe, Function.mem_support]
    refine and_congr_left fun hp => ?_
    have h : |p 1| < T + K := by
      by_contra h
      exact hp (ramp_eq_zero k0 (not_lt.1 h))
    have h' := abs_lt.1 h
    rw [hS]
    exact ⟨fun h4 => ⟨h4.1, ⟨h4.2.1, by linarith [h4.2.2]⟩, h'.1.le, h'.2.le⟩, fun h4 => ⟨h4.1, h4.2.1.1, by linarith [h4.2.1.2]⟩⟩
  -- the lower half
  have hlow : ∑ᶠ p ∈ strip (bare τ) (-N) (2 * N) (T + K), ramp T K (-p 1) = ∑ p ∈ S.filter (fun p => p 1 ≤ 0), F p := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (strip_finite (isWall_bare τ).1 (isWall_bare τ).2.1 (-N) (2 * N) (T + K))]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      rw [Set.Finite.mem_toFinset, Finset.mem_filter, hS]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6, h7, h8⟩
        exact ⟨⟨h4, ⟨h6, by linarith⟩, h8, by linarith⟩, h5⟩
      · rintro ⟨⟨h4, ⟨h6, h7⟩, h8, -⟩, h5⟩
        exact ⟨⟨h4, h5⟩, h6, by linarith, h8⟩
    · rw [hF]
      change ramp T K (-p 1) = ramp T K |p 1|
      rw [abs_of_nonpos (Finset.mem_filter.1 hp).2]
  set H := ∑ p ∈ S.filter (fun p => p 1 ≤ 0), F p with hH
  -- below the line, and on it
  have hneg : ∑ p ∈ S.filter (fun p => p 1 < 0), F p + Z₀.card ≤ H := by
    have hdis : Disjoint (S.filter fun p => p 1 < 0) Z₀ := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      have h4 := (Finset.mem_filter.1 hp).2
      rw [(hZ p hp').2.2.2] at h4
      exact lt_irrefl _ h4
    have h5 : (Z₀.card : ℝ) = ∑ p ∈ Z₀, F p := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun p hp => ?_]
      · simp
      · change ramp T K |p 1| = 1
        rw [(hZ p hp).2.2.2, abs_zero, ramp_eq_one k0 hT]
    rw [h5, ← Finset.sum_union hdis]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hF0 p
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2.le⟩
    · obtain ⟨h4, h6, h7, h8⟩ := hZ p hp
      exact Finset.mem_filter.2 ⟨(hS p).2 ⟨h4, ⟨h6, h7⟩, by linarith, by linarith⟩, h8.le⟩
  -- the upper half, by the point reflection
  have hEfin := rect_finite hsep N N (-D) 0
  set E := hEfin.toFinset with hE
  have hEcard : (E.card : ℝ) ≤ 4 / 3 * (D + 1) := by
    have h4 := card_rect_le (S := E) (x₀ := N) (y₀ := -D) (a := 0) (b := D) (hsep.mono fun p hp => ((hEfin.mem_toFinset).1 hp).1) le_rfl hD0.le fun p hp => by
      have := ((hEfin.mem_toFinset).1 hp).2
      rwa [add_zero, neg_add_cancel]
    linarith
  have hpos : ∑ p ∈ S.filter (fun p => ¬p 1 ≤ 0), F p ≤ ∑ p ∈ S.filter (fun p => p 1 < 0), F p + E.card := by
    have h4 : ∑ p ∈ S.filter (fun p => ¬p 1 ≤ 0), F p = ∑ p ∈ (S.filter fun p => ¬p 1 ≤ 0).image fun p => -p, F p := by
      rw [Finset.sum_image fun p _ q _ h => neg_injective h]
      refine Finset.sum_congr rfl fun p _ => ?_
      change ramp T K |p 1| = ramp T K |(-p) 1|
      rw [PiLp.neg_apply, abs_neg]
    have h5 : ((S.filter fun p => ¬p 1 ≤ 0).image fun p => -p) ⊆ (S.filter fun p => p 1 < 0) ∪ E := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨hp, hp1⟩ := Finset.mem_filter.1 hp
      obtain ⟨h6, ⟨h7, h8⟩, h9, h10⟩ := (hS p).1 hp
      have h11 : -p ∈ unitLattice τ 0 := by
        rw [mem_unitLattice_iff_sub, sub_zero] at h6 ⊢
        exact neg_mem h6
      rw [not_le] at hp1
      have e0 : (-p) 0 = -(p 0) := PiLp.neg_apply _ _ _
      have e1 : (-p) 1 = -(p 1) := PiLp.neg_apply _ _ _
      rcases eq_or_lt_of_le h7 with h | h
      · refine Finset.mem_union_right _ ((hEfin.mem_toFinset).2 ⟨h11, ⟨?_, ?_⟩, ?_, ?_⟩) <;> simp only [e0, e1] <;> linarith
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(hS _).2 ⟨h11, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩) <;> simp only [e0, e1] <;> linarith
    rw [h4]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h5 fun p _ _ => hF0 p).trans ?_
    have h6 := Finset.sum_union_inter (s₁ := S.filter fun p => p 1 < 0) (s₂ := E) (f := F)
    have h7 : 0 ≤ ∑ p ∈ (S.filter fun p => p 1 < 0) ∩ E, F p := Finset.sum_nonneg fun p _ => hF0 p
    have h8 : ∑ p ∈ E, F p ≤ E.card := by
      refine (Finset.sum_le_sum fun p _ => hF1 p).trans ?_
      simp
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p 1 ≤ 0) F
  -- the integral
  set kinks : Finset ℝ := {T, -T, T + K, -(T + K)} with hkinks
  have hcard : (kinks.card : ℝ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  have main := latSum_explicit τ 0 (fun y => ramp T K |y|) (1 / K) (-D) D kinks (-N) (2 * N) (by positivity) (by linarith) (by linarith)
    (fun y z => (abs_ramp_sub_le k0 _ _).trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by positivity)))
    (fun y => by
      rw [abs_of_nonneg (ramp_nonneg _ _ _)]
      exact ramp_le_one _ _ _)
    (fun y hy => by
      refine ramp_eq_zero k0 ?_
      by_contra hc
      have := abs_lt.1 (not_le.1 hc)
      exact hy ⟨this.1.le, this.2.le⟩)
    (fun y hy => ramp_abs_affine hT k0 (hy _ (by simp [hkinks])) (hy _ (by simp [hkinks])) (hy _ (by simp [hkinks])) (hy _ (by simp [hkinks])))
  rw [integral_ramp_abs hT k0, hall] at main
  have h4 := (abs_le.1 main).1
  have h5 : 1 / K * kinks.card * (2 * N + 1) ≤ 8 * (N / K) + 4 := by
    have h6 : 1 / K ≤ 1 := (div_le_one k0).2 hK
    calc 1 / K * kinks.card * (2 * N + 1) ≤ 1 / K * 4 * (2 * N + 1) := by gcongr
      _ = 8 * (N / K) + 4 * (1 / K) := by ring
      _ ≤ _ := by linarith
  have h6 : ∑ p ∈ S, F p ≤ 2 * H - Z₀.card + 4 / 3 * (D + 1) := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ √3 / 2)
  have h8 : √3 * (D + 1) ≤ 9 / 5 * (D + 1) := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h9 : 0 ≤ N / K := by positivity
  rw [hlow]
  have h10 : √3 / 2 * (2 * H - Z₀.card + 4 / 3 * (D + 1)) = 2 * (√3 / 2 * H) - 2 * (√3 / 4 * Z₀.card) + 2 / 3 * (√3 * (D + 1)) := by ring
  rw [h10] at h7
  linarith

/-- The bare lattice over `[-N, N)`. -/
theorem bare_double (τ : ℝ) {T K N : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 0 ≤ N) :
    stretchCost (bare τ) T K (-N) (2 * N) ≤ √3 / 4 * (2 * N) + 24 * (N / K + T + K + 1) := by
  have h := half_sum_ge τ hT hK hN ∅ (by simp)
  rw [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at h
  unfold stretchCost
  linarith

/-- One of two stretches side by side costs at most half of both. -/
theorem exists_half {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K : ℝ) {N a : ℝ} (hN : 0 ≤ N) (h : stretchCost X T K (-N) (2 * N) ≤ 2 * a) :
    ∃ s : ℝ, (s = 0 ∨ s = -N) ∧ stretchCost X T K s N ≤ a := by
  have h1 := stretchCost_add hs hy T K (-N) hN hN
  rw [neg_add_cancel, ← two_mul] at h1
  by_cases h2 : stretchCost X T K 0 N ≤ a
  · exact ⟨0, Or.inl rfl, h2⟩
  · exact ⟨-N, Or.inr rfl, by linarith⟩

/-- **The bare lattice, finite form**: one of the stretches `[0, N)`, `[-N, 0)` costs at most `√3/4·N`, up to `12(N/K + T + K + 1)`. -/
theorem bare_finite (τ : ℝ) {T K N : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 0 ≤ N) :
    ∃ s : ℝ, (s = 0 ∨ s = -N) ∧ stretchCost (bare τ) T K s N ≤ √3 / 4 * N + 12 * (N / K + T + K + 1) := by
  refine exists_half (isWall_bare τ).1 (isWall_bare τ).2.1 T K hN ((bare_double τ hT hK hN).trans (le_of_eq ?_))
  ring

/-- From finite forms with error `C(N/K + K + 1)` at one depth `T₁` to a cost: for arbitrarily large `N` some stretch of length `N` costs at most `c·N + C(N/K + K + 1)`. -/
theorem costLE_of_finite {τ : ℝ} {o : ℝ²} {X : Set ℝ²} {T₀ T₁ c C : ℝ} (hX : IsWallBelow (unitLattice τ o) X T₀) (h0 : 0 ≤ T₀) (hT : T₀ ≤ T₁) (hC : 0 ≤ C)
    (h : ∀ K : ℝ, 1 ≤ K → ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ stretchCost X T₁ K s N ≤ c * N + C * (N / K + K + 1)) : CostLE (unitLattice τ o) X c := by
  refine costLE_of_forall hX h0 fun ε hε => ?_
  set K := max 1 ((2 * C + 1) / ε) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have k0 : 0 < K := by linarith
  have hKC : (2 * C + 1) / ε ≤ K := le_max_right _ _
  refine ⟨T₁, K, hT, hK1, (div_le_div_of_nonneg_right (by linarith) hε.le).trans hKC, fun M => ?_⟩
  obtain ⟨s, N, hN, hcost⟩ := h K hK1 (max M (max 0 (2 * C * (K + 1) / ε)))
  have hN0 : 0 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN1 : 2 * C * (K + 1) / ε ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  refine ⟨s, N, (le_max_left _ _).trans hN, hcost.trans ?_⟩
  rw [div_le_iff₀ hε] at hN1 hKC
  have h1 : C * (N / K) ≤ ε / 2 * N := by
    rw [mul_div_assoc', div_le_iff₀ k0]
    have := mul_le_mul_of_nonneg_right (show 2 * C ≤ K * ε by linarith) hN0
    linarith
  linarith

theorem sqrt3_div_four_costLE (τ : ℝ) : CostLE (unitLattice τ 0) (bare τ) (√3 / 4) :=
  costLE_of_finite (T₁ := 0) (C := 12) (isWall_bare τ) le_rfl le_rfl (by norm_num) fun K hK M => by
    obtain ⟨s, -, h⟩ := bare_finite τ le_rfl hK (le_max_right M 0)
    refine ⟨s, max M 0, le_max_left _ _, h.trans (le_of_eq ?_)⟩
    ring

/-- **The bare lattice**: `√3/4` is the cost of a wall at every tilt. -/
theorem sqrt3_div_four_mem (τ : ℝ) : √3 / 4 ∈ wallCosts τ := ⟨0, bare τ, sqrt3_div_four_costLE τ⟩

theorem w_le_sqrt3_div_four (h : WallPacking) (τ : ℝ) : w τ ≤ √3 / 4 := w_le_of_mem h (sqrt3_div_four_mem τ)

end

end E99Hoop
