module

public import E99Hoop.Exchange.Setup

@[expose] public section

/-!
# The blocks of the rim: how many (Lean push HEXCH, helper D)

`N` sides to a block, the blocks `j < k / N`; `bd α N j` is the direction of the first side of the block `j`.
* `card_not_flat_le`: at most `2π / β` blocks turn by more than `β`;
* `card_block_directions_le`: the blocks whose first side has its direction in `[a, b)` number at most `(R (b - a) + 10 D^(3/4)) / N + 1`;
* `IsAngles.shift`, `IsPolar.shift`: the directions (and the polar angles) may be shifted by a multiple of `2π`;
* `bd_mem_round`: the directions of the blocks lie in one round `[α 0, α 0 + 2π)`.

Credit: `IsPolar.count_directions` (`Poly/Polar.lean`), push HPOLY.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α φ : ℤ → ℝ} {o : ℝ²}

/-- The directions of the sides may be shifted by a multiple of `2π`. -/
theorem IsAngles.shift (hα : IsAngles k v α) (m : ℤ) : IsAngles k v fun i => α i + 2 * π * m where
  dir i := by
    rw [show α i + 2 * π * m = α i + m * (2 * π) by ring, e_add_int_two_pi]
    exact hα.dir i
  lo i := by linarith [hα.lo i]
  hi i := by linarith [hα.hi i]
  period i := by linarith [hα.period i]

/-- The polar angles are shifted with the directions. -/
theorem IsPolar.shift (hφ : IsPolar A v α o φ) (m : ℤ) : IsPolar A v (fun i => α i + 2 * π * m) o fun i => φ i + 2 * π * m where
  polar i := by
    rw [show φ i + 2 * π * m = φ i + m * (2 * π) by ring, e_add_int_two_pi]
    exact hφ.polar i
  near i := by
    rw [show φ i + 2 * π * m - (α i + 2 * π * m - π / 2) = φ i - (α i - π / 2) by ring]
    exact hφ.near i
  near_next i := by
    rw [show φ (i + 1) + 2 * π * m - (α i + 2 * π * m - π / 2) = φ (i + 1) - (α i - π / 2) by ring]
    exact hφ.near_next i
  period i := by linarith [hφ.period i]
  step i := by
    rw [show φ (i + 1) + 2 * π * m - (φ i + 2 * π * m) = φ (i + 1) - φ i by ring]
    exact hφ.step i

namespace Exchange

noncomputable section

theorem cnt_bd_mono (hα : IsAngles k v α) (N : ℕ) : Monotone (bd α N) := fun i j hij =>
  hα.strictMono.monotone (by exact_mod_cast Nat.mul_le_mul_right N hij)

/-- The directions of the first sides of the blocks lie in one round. -/
theorem bd_mem_round (hα : IsAngles k v α) {N j : ℕ} (hj : j < k / N) : α 0 ≤ bd α N j ∧ bd α N j < α 0 + 2 * π := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hj
    · exact h
  have h1 : j * N < k := by
    have h2 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hj)
    have h3 := Nat.div_mul_le_self k N
    rw [Nat.succ_mul] at h2
    omega
  refine ⟨hα.strictMono.monotone (by positivity), ?_⟩
  have h4 := hα.period 0
  rw [zero_add] at h4
  rw [← h4]
  exact hα.strictMono (by exact_mod_cast h1)

/-- All blocks together turn by at most `2π`. -/
theorem cnt_sum_turn_le (hα : IsAngles k v α) (N : ℕ) : ∑ j ∈ Finset.range (k / N), (bd α N (j + 1) - bd α N j) ≤ 2 * π := by
  rw [Finset.sum_range_sub]
  have h1 : bd α N (k / N) ≤ α k := hα.strictMono.monotone (by exact_mod_cast Nat.div_mul_le_self k N)
  have h2 : bd α N 0 = α 0 := by simp [bd]
  have h3 := hα.period 0
  rw [zero_add] at h3
  linarith

/-- **Few blocks are not flat**: at most `2π / β` of them turn by more than `β`. -/
theorem card_not_flat_le (hα : IsAngles k v α) (N : ℕ) {β : ℝ} (hβ : 0 < β) [DecidablePred fun j => ¬ Flat α N β j] :
    (((Finset.range (k / N)).filter fun j => ¬ Flat α N β j).card : ℝ) ≤ 2 * π / β := by
  rw [le_div_iff₀ hβ, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ (fun j => bd α N (j + 1) - bd α N j) β fun j hj => ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_).trans (cnt_sum_turn_le hα N))
  · exact (not_le.1 (Finset.mem_filter.1 hj).2).le
  · exact sub_nonneg.2 (cnt_bd_mono hα N (Nat.le_succ j))

/-- `Finset.mem_filter` for whatever decision procedure the filter carries. -/
theorem cnt_of_mem_filter {p : ℕ → Prop} {_ : DecidablePred p} {S : Finset ℕ} {j : ℕ} (hj : j ∈ S.filter p) : p j :=
  (Finset.mem_filter.1 hj).2

/-- The multiples of `N` in `[m, n)`. -/
theorem cnt_multiples {N : ℕ} (hN : 0 < N) {m n : ℤ} (hmn : m ≤ n) (S : Finset ℕ)
    (hS : ∀ j ∈ S, m ≤ ((j * N : ℕ) : ℤ) ∧ ((j * N : ℕ) : ℤ) < n) : (S.card : ℝ) ≤ ((n : ℝ) - m) / N + 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : S.card ≤ (Finset.Ico ⌈(m : ℝ) / N⌉ ⌈(n : ℝ) / N⌉).card := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => (j : ℤ)) (fun j hj => ?_) (fun a _ b _ hab => Nat.cast_injective hab)
    obtain ⟨h2, h3⟩ := hS j hj
    have h2' : (m : ℝ) ≤ j * N := by exact_mod_cast h2
    have h3' : (j : ℝ) * N < n := by exact_mod_cast h3
    simp only [Finset.coe_Ico, Set.mem_Ico]
    refine ⟨Int.ceil_le.2 ?_, Int.lt_ceil.2 ?_⟩
    · rw [div_le_iff₀ hN0]
      exact_mod_cast h2'
    · rw [lt_div_iff₀ hN0]
      exact_mod_cast h3'
  rw [Int.card_Ico] at h1
  have hle : ⌈(m : ℝ) / N⌉ ≤ ⌈(n : ℝ) / N⌉ := Int.ceil_le_ceil (div_le_div_of_nonneg_right (by exact_mod_cast hmn) hN0.le)
  have h4 : (S.card : ℤ) ≤ ⌈(n : ℝ) / N⌉ - ⌈(m : ℝ) / N⌉ := by omega
  have h5 : (S.card : ℝ) ≤ (⌈(n : ℝ) / N⌉ : ℝ) - ⌈(m : ℝ) / N⌉ := by exact_mod_cast h4
  have h6 := Int.ceil_lt_add_one ((n : ℝ) / N)
  have h7 := Int.le_ceil ((m : ℝ) / N)
  rw [sub_div]
  linarith

/-- **How many blocks have a given direction** (from N3): the blocks whose first side has its direction in `[a, b)`. -/
theorem card_block_directions_le (h : Hoop A k v) (hα : IsAngles k v α) (hφ : IsPolar A v α o φ) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) {N : ℕ}
    (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π) [DecidablePred fun j => a ≤ bd α N j ∧ bd α N j < b] :
    (((Finset.range (k / N)).filter fun j => a ≤ bd α N j ∧ bd α N j < b).card : ℝ) ≤
      (Metric.diam (A : Set ℝ²) / 2 * (b - a) + 10 * (Metric.diam (A : Set ℝ²) / √√(Metric.diam (A : Set ℝ²)))) / N + 1 := by
  obtain ⟨m, n, h1, -, h3, h4⟩ := hφ.count_directions h hα hD hab hb
  refine (cnt_multiples hN h1 _ fun j hj => (h3 _).1 (cnt_of_mem_filter hj)).trans ?_
  have h5 := (abs_le.1 h4).2
  gcongr
  linarith

end

end Exchange

end E99Hoop
