module

public import E99Hoop.Interfaces.WallCosts

@[expose] public section

/-!
# `w` and `eRim` are even (referee sk297's own claim, NOT REVIEWED; Lemma 4.2, last sentence)

The mirror image in the vertical axis takes walls at tilt `τ` to walls at tilt `-τ`. A stretch `[s, s + N)` becomes `(-(s + N), -s]`, so the
half-open ends change sides: the cost of a stretch may grow by the points of `X` on the line `x = s`, at most `T + K + 1` of them. `CostLE` forgives this.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

/-- The mirror image in the vertical axis. -/
noncomputable def mir (p : ℝ²) : ℝ² := !₂[-p 0, p 1]

@[simp] theorem mir_zero_coord (p : ℝ²) : mir p 0 = -p 0 := rfl
@[simp] theorem mir_one_coord (p : ℝ²) : mir p 1 = p 1 := rfl
@[simp] theorem mir_mir (p : ℝ²) : mir (mir p) = p := by
  apply ext2 <;> simp

theorem dist_mir (p q : ℝ²) : dist (mir p) (mir q) = dist p q := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, mir_zero_coord, mir_zero_coord, mir_one_coord, mir_one_coord]
  ring

theorem mir_mem {τ : ℝ} {o p : ℝ²} (h : p ∈ unitLattice τ o) : mir p ∈ unitLattice (-τ) (mir o) := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨-a - b, b, ?_⟩
  apply ext2
  · simp only [mir_zero_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  · simp only [mir_one_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring

theorem mir_mem_iff {τ : ℝ} {o p : ℝ²} : mir p ∈ unitLattice τ o ↔ p ∈ unitLattice (-τ) (mir o) := by
  constructor
  · intro h
    simpa using mir_mem h
  · intro h
    simpa using mir_mem h

theorem IsWallBelow.mir {τ T : ℝ} {o : ℝ²} {X : Set ℝ²} (h : IsWallBelow (unitLattice τ o) X T) :
    IsWallBelow (unitLattice (-τ) (E99Hoop.mir o)) {p | E99Hoop.mir p ∈ X} T := by
  refine ⟨?_, fun p hp => by simpa using h.2.1 _ hp, fun p hp => ?_⟩
  · intro p hp q hq hne
    rw [← dist_mir]
    refine h.1 _ hp _ hq fun h' => hne ?_
    rw [← mir_mir p, h', mir_mir]
  · rw [← mir_mem_iff]
    exact h.2.2 _ (by simpa using hp)

/-- A 1-separated set has at most `D + 1` points on a vertical segment of length `D`. -/
theorem vertical_card {V : Finset ℝ²} {s D : ℝ} (hs : Sep (V : Set ℝ²)) (hV : ∀ p ∈ V, p 0 = s ∧ -D ≤ p 1 ∧ p 1 ≤ 0) (hD : 0 ≤ D) :
    (V.card : ℝ) ≤ D + 1 := by
  have h1 : V.card ≤ (Finset.range (⌊D⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⌊-p 1⌋₊) ?_ ?_
    · intro p hp
      obtain ⟨_, h2, _⟩ := hV p hp
      rw [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))
    · intro p hp q hq hpq
      by_contra hne
      obtain ⟨a1, _, a3⟩ := hV p hp
      obtain ⟨b1, _, b3⟩ := hV q hq
      have h3 := hs p hp q hq hne
      have h4 : 1 ≤ dist p q ^ 2 := by nlinarith
      rw [dist_sq_eq, a1, b1] at h4
      have c1 := Nat.floor_le (show 0 ≤ -p 1 by linarith)
      have c2 := Nat.lt_floor_add_one (-p 1)
      have c3 := Nat.floor_le (show 0 ≤ -q 1 by linarith)
      have c4 := Nat.lt_floor_add_one (-q 1)
      simp only at hpq
      rw [hpq] at c1 c2
      nlinarith
  rw [Finset.card_range] at h1
  have h2 : (V.card : ℝ) ≤ (⌊D⌋₊ : ℝ) + 1 := by exact_mod_cast h1
  linarith [Nat.floor_le hD]

theorem stretchCost_mir {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (s N : ℝ) (hN : 0 < N) :
    stretchCost {p | mir p ∈ X} T K (-(s + N)) N ≤ stretchCost X T K s N + √3 / 2 * (T + K + 1) := by
  classical
  set A : Set ℝ² := {p ∈ X | s < p 0 ∧ p 0 ≤ s + N ∧ -(T + K) ≤ p 1} with hA
  set V : Set ℝ² := {p ∈ X | p 0 = s ∧ -(T + K) ≤ p 1} with hV
  have big := strip_finite hs hy s (N + 1) (T + K)
  have fS := strip_finite hs hy s N (T + K)
  have fA : A.Finite := big.subset fun p hp => ⟨hp.1, hp.2.1.le, by linarith [hp.2.2.1], hp.2.2.2⟩
  have fV : V.Finite := big.subset fun p hp => ⟨hp.1, hp.2.1.ge, by linarith [hp.2.1], hp.2.2⟩
  have e1 : ∑ᶠ p ∈ strip {p | mir p ∈ X} (-(s + N)) N (T + K), ramp T K (-p 1) = ∑ᶠ p ∈ A, ramp T K (-p 1) := by
    refine finsum_mem_eq_of_bijOn mir ⟨?_, ?_, ?_⟩ fun p _ => by simp
    · rintro p ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by simp only [mir_zero_coord]; linarith, by simp only [mir_zero_coord]; linarith, by simpa using h4⟩
    · intro p _ q _ h
      rw [← mir_mir p, h, mir_mir]
    · rintro q ⟨h1, h2, h3, h4⟩
      refine ⟨mir q, ⟨?_, by simp only [mir_zero_coord]; linarith, by simp only [mir_zero_coord]; linarith, by simpa using h4⟩, mir_mir q⟩
      change mir (mir q) ∈ X
      rwa [mir_mir]
  have e2 : ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) ≤ ∑ᶠ p ∈ A, ramp T K (-p 1) + (T + K + 1) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ fS, finsum_mem_eq_finite_toFinset_sum _ fA]
    have sub : fS.toFinset ⊆ fA.toFinset ∪ fV.toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset] at hp
      obtain ⟨h1, h2, h3, h4⟩ := hp
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      rcases h2.eq_or_lt with h | h
      · exact Or.inr ⟨h1, h.symm, h4⟩
      · exact Or.inl ⟨h1, h, h3.le, h4⟩
    have c : (fV.toFinset.card : ℝ) ≤ T + K + 1 := by
      refine vertical_card (s := s) (hs.mono fun p hp => ?_) (fun p hp => ?_) (by linarith)
      · exact (fV.mem_toFinset.1 hp).1
      · have := fV.mem_toFinset.1 hp
        exact ⟨this.2.1, this.2.2, hy p this.1⟩
    calc ∑ p ∈ fS.toFinset, ramp T K (-p 1) ≤ ∑ p ∈ fA.toFinset ∪ fV.toFinset, ramp T K (-p 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ => ramp_nonneg _ _ _
      _ ≤ ∑ p ∈ fA.toFinset, ramp T K (-p 1) + ∑ p ∈ fV.toFinset, ramp T K (-p 1) := by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _)
      _ ≤ ∑ p ∈ fA.toFinset, ramp T K (-p 1) + ∑ _p ∈ fV.toFinset, (1 : ℝ) := by
          gcongr
          exact ramp_le_one _ _ _
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          linarith
  unfold stretchCost
  rw [e1]
  have h3 : 0 ≤ √3 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e2 h3]

theorem CostLE.mir {τ c : ℝ} {o : ℝ²} {X : Set ℝ²} (h : CostLE (unitLattice τ o) X c) :
    CostLE (unitLattice (-τ) (E99Hoop.mir o)) {p | E99Hoop.mir p ∈ X} c := by
  intro δ hδ M
  obtain ⟨T, K, s, N, hT, hK, hN, hM, hMN, hW, hc⟩ := h (δ / 2) (by positivity) (max M (2 / δ))
  have hD : 0 < T + K + 1 := by linarith
  refine ⟨T, K, -(s + N), N, hT, hK, hN, (le_max_left _ _).trans hM, (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le).trans hMN, hW.mir, ?_⟩
  have h1 := stretchCost_mir hW.1 hW.2.1 hT hK s N hN
  have h2 : 2 / δ * (T + K + 1) ≤ N := (mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le).trans hMN
  have h3 : T + K + 1 ≤ δ / 2 * N := by
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ / 2 by positivity)
    have h5 : δ / 2 * (2 / δ * (T + K + 1)) = T + K + 1 := by field_simp
    linarith
  have h6 : √3 / 2 ≤ 1 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  nlinarith [mul_le_mul_of_nonneg_right h6 hD.le]

theorem HasRow.mir {X : Set ℝ²} (h : HasRow X) : HasRow {p | E99Hoop.mir p ∈ X} := by
  intro m
  have h1 : E99Hoop.mir !₂[(m : ℝ), 0] = !₂[((-m : ℤ) : ℝ), 0] := by
    apply ext2 <;> simp
  change E99Hoop.mir !₂[(m : ℝ), 0] ∈ X
  rw [h1]
  exact h (-m)

theorem wallCosts_neg_subset (τ : ℝ) : wallCosts τ ⊆ wallCosts (-τ) := fun _ ⟨_, _, h⟩ => ⟨_, _, h.mir⟩

theorem rimCosts_neg_subset (τ : ℝ) : rimCosts τ ⊆ rimCosts (-τ) := fun _ ⟨_, _, h1, h2⟩ => ⟨_, _, h1.mir, h2.mir⟩

theorem wallCosts_neg (τ : ℝ) : wallCosts (-τ) = wallCosts τ :=
  Set.Subset.antisymm (by simpa using wallCosts_neg_subset (-τ)) (wallCosts_neg_subset τ)

theorem rimCosts_neg (τ : ℝ) : rimCosts (-τ) = rimCosts τ :=
  Set.Subset.antisymm (by simpa using rimCosts_neg_subset (-τ)) (rimCosts_neg_subset τ)

/-- **`w` is even** (Lemma 4.2). -/
theorem w_neg (τ : ℝ) : w (-τ) = w τ := by rw [w, w, wallCosts_neg]

/-- **`e` is even.** -/
theorem eRim_neg (τ : ℝ) : eRim (-τ) = eRim τ := by rw [eRim, eRim, rimCosts_neg]

end E99Hoop

