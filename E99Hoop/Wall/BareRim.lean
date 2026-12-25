module

public import E99Hoop.Wall.Bare

@[expose] public section

/-!
# The upper bound (9.2) for `c_*` (Lean push HWALL, helper A)

The row `ℤ × {0}` over the sites at depth ≥ 1 of a lattice at exactly 30° with a line of sites (√3 apart) at depth 1. `cStarUpper_mem : (3 - √3)/4 ∈ rimCosts (π/6)`,
and with `WallPacking` `cStarUpper : CStarUpper`. Finite form: `rimBare_finite`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- The offset of the lattice below the row. -/
def rimO : ℝ² := !₂[0, -1]

/-- The row, and the lattice at 30° at depth ≥ 1. -/
def rimBare : Set ℝ² := {p | (∃ m : ℤ, p = !₂[(m : ℝ), 0]) ∨ (p ∈ unitLattice (π / 6) rimO ∧ p 1 ≤ -1)}

theorem hasRow_rimBare : HasRow rimBare := fun m => Or.inl ⟨m, rfl⟩

theorem sep_rimBare : Sep rimBare := by
  have far : ∀ p q : ℝ², p 1 = 0 → q 1 ≤ -1 → 1 ≤ dist p q := by
    intro p q hp hq
    have h2 : (1 : ℝ) ≤ dist p q ^ 2 := by
      rw [dist_sq_eq p q, hp]
      nlinarith [sq_nonneg (p 0 - q 0)]
    exact (one_le_sq_iff₀ dist_nonneg).1 h2
  rintro p (⟨m, rfl⟩ | ⟨hp, hp1⟩) q (⟨k, rfl⟩ | ⟨hq, hq1⟩) hne
  · have hmk : m ≠ k := fun h => hne (by rw [h])
    have h1 : (1 : ℝ) ≤ dist (!₂[(m : ℝ), 0] : ℝ²) !₂[(k : ℝ), 0] ^ 2 := by
      rw [dist_sq_eq]
      have h2 : (1 : ℤ) ≤ (m - k) ^ 2 := by
        have h4 : m - k ≠ 0 := sub_ne_zero.2 hmk
        have h5 : 0 < (m - k) ^ 2 := by positivity
        linarith [Int.add_one_le_of_lt h5]
      have h3 : (1 : ℝ) ≤ ((m : ℝ) - k) ^ 2 := by exact_mod_cast h2
      simpa using h3
    exact (one_le_sq_iff₀ dist_nonneg).1 h1
  · exact far _ _ (by simp) hq1
  · rw [dist_comm]
    exact far _ _ (by simp) hp1
  · exact sep_unitLattice _ _ p hp q hq hne

theorem isWall_rimBare : IsWallBelow (unitLattice (π / 6) rimO) rimBare 1 := by
  refine ⟨sep_rimBare, ?_, fun p hp => ⟨?_, fun h => Or.inr ⟨h, hp.le⟩⟩⟩
  · rintro p (⟨m, rfl⟩ | ⟨-, hp⟩)
    · simp
    · linarith
  · rintro (⟨m, rfl⟩ | ⟨h, -⟩)
    · simp at hp
      linarith
    · exact h

/-- At 30° the lattice has the horizontal vector `(√3, 0)`. -/
theorem sqrt3_mem_latVec (m : ℤ) : (!₂[(m : ℝ) * √3, 0] : ℝ²) ∈ latVec (π / 6) := by
  rw [mem_latVec]
  refine ⟨2 * m, -m, ?_⟩
  have h1 : π / 6 + π / 3 = π / 2 := by ring
  rw [h1]
  apply ext2
  · simp [Real.cos_pi_div_six]
    ring
  · simp [Real.sin_pi_div_six]
    ring

theorem mem_rimO_iff {τ : ℝ} {p : ℝ²} : p + rimO ∈ unitLattice τ rimO ↔ p ∈ unitLattice τ 0 := by
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, add_sub_cancel_right, sub_zero]

theorem rimBare_double {T K : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (n : ℕ) :
    stretchCost rimBare (T + 1) K (-n) (2 * n) ≤ 2 * ((3 - √3) / 4 * n + 13 * (n / K + T + K + 1)) := by
  classical
  have k0 : 0 < K := by linarith
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3 : √3 ≤ 9 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the sites on the line at depth 1
  set k : ℕ := ⌊(n : ℝ) / √3⌋₊ with hk
  have hk1 : (k : ℝ) * √3 ≤ n := by
    have := Nat.floor_le (show 0 ≤ (n : ℝ) / √3 by positivity)
    rwa [le_div_iff₀ h30] at this
  have hk2 : (n : ℝ) ≤ (k + 1) * √3 := by
    have := (Nat.lt_floor_add_one ((n : ℝ) / √3)).le
    rwa [div_le_iff₀ h30] at this
  have inj : ∀ c : ℝ, c ≠ 0 → Function.Injective fun m : ℤ => (!₂[(m : ℝ) * c, 0] : ℝ²) := fun c hc a b h => by
    have h1 := congrArg (fun p : ℝ² => p 0) h
    simp only [Matrix.cons_val_zero] at h1
    exact_mod_cast mul_right_cancel₀ hc h1
  set Z₀ : Finset ℝ² := (Finset.Ico (-(k : ℤ)) k).image fun m : ℤ => (!₂[(m : ℝ) * √3, 0] : ℝ²) with hZ₀
  have hZcard : (Z₀.card : ℝ) = 2 * k := by
    rw [hZ₀, Finset.card_image_of_injective _ (inj _ h30.ne'), Int.card_Ico]
    have : ((k : ℤ) - -(k : ℤ)).toNat = 2 * k := by omega
    rw [this]
    push_cast
    ring
  have hZ : ∀ p ∈ Z₀, p ∈ unitLattice (π / 6) 0 ∧ -(n : ℝ) ≤ p 0 ∧ p 0 < n ∧ p 1 = 0 := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h4, h5⟩ := Finset.mem_Ico.1 hm
    have h6 : -(k : ℝ) ≤ m := by exact_mod_cast h4
    have h7 : (m : ℝ) < k := by exact_mod_cast h5
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_unitLattice_iff_sub, sub_zero]
      exact sqrt3_mem_latVec m
    · change -(n : ℝ) ≤ (m : ℝ) * √3
      have := mul_le_mul_of_nonneg_right h6 h30.le
      linarith
    · change (m : ℝ) * √3 < n
      have := mul_lt_mul_of_pos_right h7 h30
      linarith
    · rfl
  have half := half_sum_ge (π / 6) hT hK hn Z₀ hZ
  have hbf := strip_finite (isWall_bare (π / 6)).1 (isWall_bare (π / 6)).2.1 (-n) (2 * n) (T + K)
  rw [finsum_mem_eq_finite_toFinset_sum _ hbf] at half
  set H := ∑ p ∈ hbf.toFinset, ramp T K (-p 1) with hH
  -- the points of the structure
  have hXf := strip_finite isWall_rimBare.1 isWall_rimBare.2.1 (-n) (2 * n) (T + 1 + K)
  set R : Finset ℝ² := (Finset.Ico (-(n : ℤ)) n).image fun m : ℤ => (!₂[(m : ℝ) * 1, 0] : ℝ²) with hR
  set Q : Finset ℝ² := hbf.toFinset.image fun p => p + rimO with hQ
  have o0 : ∀ p : ℝ², (p + rimO) 0 = p 0 := fun p => by simp [rimO]
  have o1 : ∀ p : ℝ², (p + rimO) 1 = p 1 - 1 := fun p => by simp [rimO]; ring
  have hR1 : ∀ p ∈ R, p 1 = 0 := by
    intro p hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hp
    rfl
  have hQ1 : ∀ p ∈ Q, p 1 ≤ -1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have := ((hbf.mem_toFinset).1 hq).1.2
    rw [o1]
    linarith
  have hdis : Disjoint R Q := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h4 := hR1 p hp
    have h5 := hQ1 p hp'
    linarith
  have hsub : R ∪ Q ⊆ hXf.toFinset := by
    intro p hp
    rw [Set.Finite.mem_toFinset]
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h4, h5⟩ := Finset.mem_Ico.1 hm
      have h6 : -(n : ℝ) ≤ m := by exact_mod_cast h4
      have h7 : (m : ℝ) < n := by exact_mod_cast h5
      refine ⟨Or.inl ⟨m, by rw [mul_one]⟩, ?_, ?_, ?_⟩
      · change -(n : ℝ) ≤ (m : ℝ) * 1
        linarith
      · change (m : ℝ) * 1 < -n + 2 * n
        linarith
      · change -(T + 1 + K) ≤ (0 : ℝ)
        linarith
    · have h8 := hQ1 p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨⟨h4, -⟩, h5, h6, h7⟩ := (hbf.mem_toFinset).1 hq
      refine ⟨Or.inr ⟨mem_rimO_iff.2 h4, h8⟩, ?_, ?_, ?_⟩
      · rw [o0]
        exact h5
      · rw [o0]
        exact h6
      · rw [o1]
        linarith
  have hsum : 2 * (n : ℝ) + H ≤ ∑ᶠ p ∈ strip rimBare (-n) (2 * n) (T + 1 + K), ramp (T + 1) K (-p 1) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hXf]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ramp_nonneg _ _ _)
    rw [Finset.sum_union hdis]
    congr 1
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun p hp => ?_]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hR, Finset.card_image_of_injective _ (inj 1 one_ne_zero), Int.card_Ico]
        have : ((n : ℤ) - -(n : ℤ)).toNat = 2 * n := by omega
        rw [this]
        push_cast
        ring
      · rw [hR1 p hp]
        exact ramp_eq_one k0 (by linarith)
    · rw [hQ, Finset.sum_image fun p _ q _ h => add_right_cancel h]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [o1]
      unfold ramp
      congr 3
      ring
  have h4 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ √3 / 2)
  have h5 : 0 ≤ (n : ℝ) / K := by positivity
  rw [hZcard] at half
  unfold stretchCost
  have h6 : √3 / 2 * (2 * n + H) = √3 * n + √3 / 2 * H := by ring
  rw [h6] at h4
  linarith

/-- **The rim structure of (9.2), finite form.** -/
theorem rimBare_finite {T K : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (n : ℕ) :
    ∃ s : ℝ, (s = 0 ∨ s = -n) ∧ stretchCost rimBare (T + 1) K s n ≤ (3 - √3) / 4 * n + 13 * (n / K + T + K + 1) :=
  exists_half isWall_rimBare.1 isWall_rimBare.2.1 (T + 1) K (Nat.cast_nonneg n) (rimBare_double hT hK n)

/-- **(9.2)**: `(3 - √3)/4` is the cost of a rim structure at 30°. -/
theorem cStarUpper_mem : (3 - √3) / 4 ∈ rimCosts (π / 6) := by
  refine ⟨rimO, rimBare, hasRow_rimBare, costLE_of_finite (T₁ := 0 + 1) (C := 13) isWall_rimBare zero_le_one (by norm_num) (by norm_num) fun K hK M => ?_⟩
  obtain ⟨s, -, h⟩ := rimBare_finite le_rfl hK ⌈M⌉₊
  refine ⟨s, ⌈M⌉₊, Nat.le_ceil M, h.trans (le_of_eq ?_)⟩
  ring

/-- **(9.2)**: `c_* ≤ (3 - √3)/4`, once walls are known to cost at least 0. -/
theorem cStarUpper (h : WallPacking) : CStarUpper :=
  csInf_le ((h.bddBelow (π / 6)).mono (rimCosts_subset _)) cStarUpper_mem

end

end E99Hoop
