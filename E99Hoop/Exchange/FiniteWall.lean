module

public import E99Hoop.Exchange.FiniteWallLat
public import E99Hoop.Wall.Bare
public import E99Hoop.Wall.RepeatTools
public import E99Hoop.Wall.Packing

@[expose] public section

/-!
# A good finite stretch of every length (Lean push HEXCH, helper A)

* `exists_cheap`: a wall, one skin depth `T` and one ramp `K` as long as wanted, such that some stretch of EVERY length `N ≥ 1` costs at most `(w τ + ε)N`.
* `finiteWall : FiniteWall`. The level is the skin depth itself, `t = T₁ = T`: below it the wall is the lattice, so no mean over levels is needed; the ramp is
  compared with the tiles in `lattice_side`.

From push HWALL: `stretchChange_explicit`, `stretchCost_add`, `Rep.le_stretchCost`, `w_nonneg`, `bddBelow_wallCosts`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

theorem stretchCost_zero (X : Set ℝ²) (T K s : ℝ) : stretchCost X T K s 0 = 0 := by
  have h : strip X s 0 (T + K) = ∅ := by
    ext p
    simp only [strip, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, h1, h2, -⟩
    linarith
  rw [stretchCost, h, finsum_mem_empty]
  ring

/-- If every stretch of length `N` costs more than `a`, then `n` of them side by side cost at least `n·a`. -/
theorem le_cost_pieces {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K N a : ℝ} (hN : 0 ≤ N) (h : ∀ s, a < stretchCost X T K s N) (s : ℝ) (n : ℕ) :
    n * a ≤ stretchCost X T K s (n * N) := by
  induction n with
  | zero => simp [stretchCost_zero]
  | succ n ih =>
    have h1 := stretchCost_add hs hy T K s (N := n * N) (N' := N) (by positivity) hN
    have h2 := h (s + n * N)
    push_cast
    rw [add_mul, add_mul, one_mul, one_mul, ← h1]
    linarith

/-- **One wall, one ramp, a cheap stretch of every length.** -/
theorem exists_cheap (τ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (T K : ℝ) (o : ℝ²) (X : Set ℝ²), 2 ≤ T ∧ 1 ≤ K ∧ 1 / ε ≤ K ∧ IsWallBelow (unitLattice τ o) X T ∧
    ∀ N : ℝ, 1 ≤ N → ∃ s : ℝ, stretchCost X T K s N ≤ (w τ + ε) * N := by
  set δ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨c, hc, hcw⟩ := exists_lt_of_csInf_lt (wallCosts_nonempty τ) (show sInf (wallCosts τ) < w τ + δ from lt_add_of_pos_right _ hδ0)
  have hc0 : 0 ≤ c := (w_nonneg τ).trans (csInf_le (bddBelow_wallCosts τ) hc)
  obtain ⟨o, X, hX⟩ := hc
  obtain ⟨T₀, -, -, -, hT₀, -, -, -, -, hw₀, -⟩ := hX 1 one_pos 1
  set T := max T₀ 2 with hT
  set K := max 1 (max (1 / ε) (54 / δ)) with hK
  have hT2 : 2 ≤ T := le_max_right _ _
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKε : 1 / ε ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKδ : 54 / δ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hwT : IsWallBelow (unitLattice τ o) X T := hw₀.mono (le_max_left _ _)
  refine ⟨T, K, o, X, hT2, hK1, hKε, hwT, fun N hN => ?_⟩
  by_contra hno
  push Not at hno
  have hexp : ∀ s, (c + 6 * δ) * N < stretchCost X T K s N := fun s => by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by linarith)) (hno s)
    rw [hδ] at hcw ⊢
    linarith
  set Q := 4 * (N + 1) * (T + K + 1) + (c + 6 * δ) * N with hQ
  set M := max 1 (max (54 / δ) (max (54 * (T + K) / δ) (Q / δ + 1))) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 54 / δ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : 54 * (T + K) / δ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM4 : Q / δ + 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨T', K', s, N', hT', hK', hN', hMK, hMN, hw', hcost⟩ := hX δ hδ0 M
  have hK'1 : 1 ≤ K' := hM1.trans hMK
  have hMN' : M ≤ N' := by
    refine le_trans ?_ hMN
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  -- the same stretch with the fixed ramp
  have hmin : IsWallBelow (unitLattice τ o) X (min T T') := by
    rcases le_total T T' with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have h1 := (abs_le.1 (stretchChange_explicit (T := T) (K := K) (T' := T') (K' := K') s hmin (le_min (by linarith) hT') (min_le_left _ _) (min_le_right _ _)
    hK1 hK'1 hN'.le)).2
  have a1 : 54 * (1 / K) ≤ δ := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at hKδ
    linarith
  have a2 : 54 * (1 / K') ≤ δ := by
    have := hM2.trans hMK
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at this
    linarith
  have a3 : 54 * (T' + K' + 1) ≤ δ * N' := by
    rw [div_le_iff₀ hδ0] at hM2
    have h2 := mul_le_mul_of_nonneg_right hM2 (show 0 ≤ T' + K' + 1 by linarith)
    have h3 := mul_le_mul_of_nonneg_left hMN hδ0.le
    linarith
  have a4 : 54 * (T + K) ≤ δ * N' := by
    have := hM3.trans hMN'
    rw [div_le_iff₀ hδ0] at this
    linarith
  have a5 := mul_le_mul_of_nonneg_right a1 hN'.le
  have a6 := mul_le_mul_of_nonneg_right a2 hN'.le
  have h2 : stretchCost X T K s N' ≤ (c + 5 * δ) * N' := by linarith
  -- cut it into pieces of length `N`
  have hN0 : 0 < N := by linarith
  set n := ⌊N' / N⌋₊ with hn
  have hn1 : n * N ≤ N' := by
    have := Nat.floor_le (div_nonneg hN'.le hN0.le)
    rwa [le_div_iff₀ hN0] at this
  have hn2 : N' < (n + 1) * N := by
    have := Nat.lt_floor_add_one (N' / N)
    rwa [div_lt_iff₀ hN0] at this
  have h3 := le_cost_pieces hwT.1 hwT.2.1 hN0.le hexp s n
  have h4 := stretchCost_add hwT.1 hwT.2.1 T K s (N := n * N) (N' := N' - n * N) (by positivity) (by linarith)
  rw [add_sub_cancel] at h4
  have h5 := Rep.le_stretchCost (s := s + n * N) hwT.1 hwT.2.1 (T := T) (K := K) (show 0 ≤ N' - n * N by linarith) (by linarith) (by linarith)
  have h6 : 4 * (N' - n * N + 1) * (T + K + 1) ≤ 4 * (N + 1) * (T + K + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h7 := mul_le_mul_of_nonneg_left (show N' - N ≤ n * N by linarith) (show 0 ≤ c + 6 * δ by linarith)
  have h8 : Q + δ ≤ δ * N' := by
    have := mul_le_mul_of_nonneg_left (hM4.trans hMN') hδ0.le
    rwa [mul_add, mul_div_cancel₀ _ hδ0.ne', mul_one] at this
  have h9 : (c + 6 * δ) * (N' - N) = (c + 5 * δ) * N' + δ * N' - (c + 6 * δ) * N := by ring
  have h10 : (n : ℝ) * ((c + 6 * δ) * N) = (c + 6 * δ) * (n * N) := by ring
  linarith

/-- **`FiniteWall` holds**: a wall of nearly the least cost has over some stretch of every length `N ≥ 1` points that pay for the area of the tiles above its skin depth. -/
theorem finiteWall : FiniteWall := by
  classical
  intro τ ε hε
  obtain ⟨T, K, o, X, hT, hK, hKε, hX, hcheap⟩ := exists_cheap τ (show 0 < ε / 32 by positivity)
  have k0 : 0 < K := by linarith
  refine ⟨T, T, 6 * K + 20, o, X, hT, le_rfl, by linarith, hX, fun P hP N hN => ?_⟩
  obtain ⟨s, hs⟩ := hcheap N hN
  refine ⟨s, T, le_rfl, le_rfl, ?_⟩
  have hN0 : 0 < N := by linarith
  have hfin := strip_finite hX.1 hX.2.1 s N (T + K)
  set S := hfin.toFinset with hS
  have mS : ∀ p, p ∈ S ↔ p ∈ X ∧ s ≤ p 0 ∧ p 0 < s + N ∧ -(T + K) ≤ p 1 := fun p => by
    rw [hS, Set.Finite.mem_toFinset]
    rfl
  have h1 := lattice_side (o := o) hP hT hK s hN0.le (S.filter fun p => p 1 < -T) fun x hx => by
    obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨h3, h4, h5, h6⟩ := (mS x).1 hx
    exact ⟨(hX.2.2 x h2).1 h3, ⟨h4, h5.le⟩, h6, h2⟩
  have hncard : ((strip X s N T).ncard : ℝ) = ∑ p ∈ S.filter (fun p => ¬p 1 < -T), ramp T K (-p 1) := by
    have h2 : strip X s N T = ↑(S.filter fun p => ¬p 1 < -T) := by
      ext p
      rw [Finset.mem_coe, Finset.mem_filter, mS, not_lt]
      constructor
      · rintro ⟨h3, h4, h5, h6⟩
        exact ⟨⟨h3, h4, h5, by linarith⟩, h6⟩
      · rintro ⟨⟨h3, h4, h5, -⟩, h6⟩
        exact ⟨h3, h4, h5, h6⟩
    rw [h2, Set.ncard_coe_finset, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun p hp => ?_]
    · simp
    · exact ramp_eq_one k0 (by linarith [not_lt.1 (Finset.mem_filter.1 hp).2])
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p 1 < -T) fun p => ramp T K (-p 1)
  rw [stretchCost, finsum_mem_eq_finite_toFinset_sum _ hfin, ← hS, ← hsplit, ← hncard, mul_add] at hs
  have h2 : 15 * (N / K) ≤ 15 / 32 * ε * N := by
    rw [one_div, inv_le_iff_one_le_mul₀ (by positivity)] at hKε
    have h3 : N / K ≤ ε / 32 * N := by
      rw [div_le_iff₀ k0]
      nlinarith
    linarith
  have h3 : 0 < ε * N := by positivity
  linarith

end

end Exchange

end E99Hoop
