module

public import E99Hoop.Wall.FloorCount

@[expose] public section

/-!
# The floor of `c_*`, 5: from the levels to the ramp, and `c_* ≥ b` (Lean push HWALL, helper L)

* `ramp_comb`: at the depths that occur, `2K · ramp T K d` is at most a combination of the indicators `d ≤ D₀ + k/2` of the levels, with total weight `2K`.
* `stretch_ge`: every stretch of a wall with the unit row at exactly 30° costs at least `(b - 40/K) N - C (T + K + 1)`.
* **`cStarFloor`**: `ExistsWave b → 0 ≤ b → CStarFloor b` (`GAINR:CSTAR`, section 4 of GAIN30 with fix S1 of referee sk293).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Floor

noncomputable section

/-- One point: `d` is at most `D₀`, or `D₀ + i/2` with `i ≤ m`. -/
theorem ramp_comb {T K D₀ θ d : ℝ} {m : ℕ} (hK : 0 < K) (hθ : 0 ≤ θ) (hm : 2 * (T + K - D₀) = m + θ)
    (hd : d ≤ D₀ ∨ ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ d = D₀ + i / 2) :
    2 * K * ramp T K d ≤ ∑ k ∈ Finset.range m, (if d ≤ D₀ + (k : ℝ) / 2 then (1 : ℝ) else 0) + θ * (if d ≤ D₀ + (m : ℝ) / 2 then (1 : ℝ) else 0) +
      2 * (D₀ - T) * (if d ≤ D₀ then (1 : ℝ) else 0) := by
  rcases hd with hd | ⟨i, hi, him, rfl⟩
  · have h1 : ∀ k : ℕ, d ≤ D₀ + (k : ℝ) / 2 := fun k => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    simp only [h1, hd, if_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have := mul_le_mul_of_nonneg_left (ramp_le_one T K d) (show 0 ≤ 2 * K by linarith)
    linarith
  · have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have him' : (i : ℝ) ≤ m := by exact_mod_cast him
    have h1 : ∀ k : ℕ, (D₀ + (i : ℝ) / 2 ≤ D₀ + (k : ℝ) / 2) ↔ i ≤ k := fun k => by
      constructor
      · intro h
        have : (i : ℝ) ≤ k := by linarith
        exact_mod_cast this
      · intro h
        have : (i : ℝ) ≤ k := by exact_mod_cast h
        linarith
    have h2 : ∑ k ∈ Finset.range m, (if D₀ + (i : ℝ) / 2 ≤ D₀ + (k : ℝ) / 2 then (1 : ℝ) else 0) = m - i := by
      simp only [h1]
      rw [Finset.sum_boole]
      have : (Finset.range m).filter (fun k => i ≤ k) = Finset.Ico i m := by
        ext k
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        tauto
      rw [this, Nat.card_Ico, Nat.cast_sub him]
    rw [h2, if_pos ((h1 m).2 him), if_neg (by linarith)]
    have h3 : 0 ≤ (T + K - (D₀ + i / 2)) / K := div_nonneg (by linarith) hK.le
    have h4 : ramp T K (D₀ + i / 2) ≤ (T + K - (D₀ + i / 2)) / K := max_le h3 (min_le_right _ _)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * K by linarith)
    have h6 : 2 * K * ((T + K - (D₀ + i / 2)) / K) = 2 * (T + K - (D₀ + i / 2)) := by field_simp
    linarith

theorem sum_levels (N D₀ q E : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (N * (D₀ + (k : ℝ) / 2 + 1 / 4 + q) + E) = N * (m * D₀ + (m : ℝ) ^ 2 / 4 + m * q) + m * E := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The arithmetic at the end of `stretch_ge`: the terms in `T` and `K` cancel. -/
theorem algebra_end {N E q D₀ a θ K T m r Q S₁ nm n0 : ℝ} (hN : 0 ≤ N) (hK : 0 < K) (eK : 2 * K = m + θ + 2 * a) (eT : T = D₀ - a) (θ0 : 0 ≤ θ)
    (θ1 : θ < 1) (a1 : 0 ≤ a) (a2 : a < 8.5) (s4 : r * (2 * K * Q) ≤ r * (S₁ + θ * nm + 2 * a * n0))
    (s1 : r * S₁ ≤ N * (m * D₀ + m ^ 2 / 4 + m * q) + m * E) (s2 : θ * (r * nm) ≤ θ * (N * (D₀ + m / 2 + 1 / 4 + q) + E))
    (s3 : 2 * a * (r * n0) ≤ 2 * a * (N * (D₀ + 1 / 4 + q) + E)) : r * Q ≤ N * (T + K / 2 + q) + E + 40 / K * N := by
  have e1 : r * (S₁ + θ * nm + 2 * a * n0) = r * S₁ + θ * (r * nm) + 2 * a * (r * n0) := by ring
  have e2 : r * (2 * K * Q) = 2 * K * (r * Q) := by ring
  rw [e1, e2] at s4
  have e3 : (N * (m * D₀ + m ^ 2 / 4 + m * q) + m * E) + θ * (N * (D₀ + m / 2 + 1 / 4 + q) + E) + 2 * a * (N * (D₀ + 1 / 4 + q) + E) =
      2 * K * (N * (T + K / 2 + q) + E) + N * ((θ - θ ^ 2) / 4 + a / 2 + a ^ 2) := by
    have eK' : K = (m + θ + 2 * a) / 2 := by linarith
    rw [eK', eT]
    ring
  have e4 : (θ - θ ^ 2) / 4 + a / 2 + a ^ 2 ≤ 80 := by nlinarith
  have e5 := mul_le_mul_of_nonneg_left e4 hN
  have e6 : 2 * K * (N * (T + K / 2 + q) + E + 40 / K * N) = 2 * K * (N * (T + K / 2 + q) + E) + N * 80 := by
    field_simp
    ring
  have e7 : 2 * K * (r * Q) ≤ 2 * K * (N * (T + K / 2 + q) + E + 40 / K * N) := by
    rw [e6]
    linarith
  exact le_of_mul_le_mul_left e7 (by linarith)

/-- **Every stretch of a wall with the unit row at exactly 30°.** The skin depth of the wall may be one more than the `T` of the ramp. -/
theorem stretch_ge {b : ℝ} (hw : ExistsWave b) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Set ℝ²) (o : ℝ²) (T K s N : ℝ), IsWallBelow (unitLattice (π / 6) o) X (T + 1) → HasRow X → 0 ≤ T → 10 ≤ K → 0 ≤ N →
      (b - 40 / K) * N - C * (T + K + 1) ≤ stretchCost X T K s N := by
  classical
  obtain ⟨C, hC, hlev⟩ := level hw hb
  refine ⟨C, hC, fun X o T K s N hX hr hT hK hN => ?_⟩
  have h30 := s3_pos
  have hK0 : 0 < K := by linarith
  obtain ⟨M, hXM, hF⟩ := exists_filled hX (by linarith) hr
  -- the first level
  set j := ⌈2 * (T + 8 + o 1)⌉ with hj
  set D₀ : ℝ := -o 1 + j / 2 with hD₀
  have j1 := Int.le_ceil (2 * (T + 8 + o 1))
  have j2 := Int.ceil_lt_add_one (2 * (T + 8 + o 1))
  have D1 : T + 8 ≤ D₀ := by rw [hD₀]; linarith
  have D2 : D₀ < T + 8.5 := by rw [hD₀]; linarith
  set m := ⌊2 * (T + K - D₀)⌋₊ with hm
  have hm0 : 0 ≤ 2 * (T + K - D₀) := by linarith
  have m1 := Nat.floor_le hm0
  have m2 := Nat.lt_floor_add_one (2 * (T + K - D₀))
  rw [← hm] at m1 m2
  set θ := 2 * (T + K - D₀) - m with hθ
  have θ0 : 0 ≤ θ := by linarith
  have θ1 : θ < 1 := by linarith
  -- the points
  have hfin := strip_finite hX.1 hX.2.1 s N (T + K)
  have hcost : stretchCost X T K s N = N * (√3 / 4 + T + K / 2) - √3 / 2 * ∑ p ∈ hfin.toFinset, ramp T K (-p 1) := by
    rw [stretchCost, finsum_mem_eq_finite_toFinset_sum _ hfin]
  set S := hfin.toFinset with hS
  have hSm : ∀ p ∈ S, p ∈ X ∧ s ≤ p 0 ∧ p 0 < s + N ∧ -(T + K) ≤ p 1 := fun p hp => (Set.Finite.mem_toFinset hfin).1 hp
  set n : ℕ → ℝ := fun k => ((S.filter fun p => -p 1 ≤ D₀ + (k : ℝ) / 2).card : ℝ) with hn
  set q := √3 / 4 - b with hq
  set E := C * (T + K + 1) with hE
  have hnk : ∀ k ≤ m, √3 / 2 * n k ≤ N * (D₀ + (k : ℝ) / 2 + 1 / 4 + q) + E := by
    intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 := hlev M o (T + 1 + 1) s N (D₀ + k / 2) hF (by linarith) ⟨-j - k, by rw [hD₀]; push_cast; ring⟩ hN
    have hb : (M ∩ {p : ℝ² | s ≤ p 0 ∧ p 0 < s + N ∧ -(D₀ + (k : ℝ) / 2) ≤ p 1 ∧ p 1 ≤ 0}).Finite := by
      have h2 := strip_finite (X := M ∩ {p : ℝ² | p 1 ≤ 0}) (hF.sep.mono Set.inter_subset_left) (fun p hp => hp.2) s N (D₀ + k / 2)
      refine h2.subset ?_
      rintro p ⟨p1, p2, p3, p4, p5⟩
      exact ⟨⟨p1, p5⟩, p2, p3, p4⟩
    have h2 : (S.filter fun p => -p 1 ≤ D₀ + (k : ℝ) / 2).card ≤
        (M ∩ {p : ℝ² | s ≤ p 0 ∧ p 0 < s + N ∧ -(D₀ + (k : ℝ) / 2) ≤ p 1 ∧ p 1 ≤ 0}).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ hb
      intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨p3, p4, p5, -⟩ := hSm p p1
      exact ⟨hXM p3, p4, p5, by linarith, hX.2.1 p p3⟩
    have h3 : n k ≤ ((M ∩ {p : ℝ² | s ≤ p 0 ∧ p 0 < s + N ∧ -(D₀ + (k : ℝ) / 2) ≤ p 1 ∧ p 1 ≤ 0}).ncard : ℝ) := by
      exact Nat.cast_le.2 h2
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ √3 / 2 by positivity)
    have h5 : C * (D₀ + k / 2 + 1) ≤ E := mul_le_mul_of_nonneg_left (by linarith) hC
    have h6 : N * (D₀ + (k : ℝ) / 2 + 1 / 4 + √3 / 4 - b) = N * (D₀ + (k : ℝ) / 2 + 1 / 4 + q) := by rw [hq]; ring
    rw [h6] at h1
    linarith
  -- the sum of the pointwise inequality
  have hsum : 2 * K * ∑ p ∈ S, ramp T K (-p 1) ≤ ∑ k ∈ Finset.range m, n k + θ * n m + 2 * (D₀ - T) * n 0 := by
    have h1 : ∀ p ∈ S, 2 * K * ramp T K (-p 1) ≤
        ∑ k ∈ Finset.range m, (if -p 1 ≤ D₀ + (k : ℝ) / 2 then (1 : ℝ) else 0) + θ * (if -p 1 ≤ D₀ + (m : ℝ) / 2 then (1 : ℝ) else 0) +
          2 * (D₀ - T) * (if -p 1 ≤ D₀ then (1 : ℝ) else 0) := by
      intro p hp
      obtain ⟨p1, p2, p3, p4⟩ := hSm p hp
      refine ramp_comb hK0 θ0 (by linarith) ?_
      by_cases h : -p 1 ≤ D₀
      · exact Or.inl h
      · right
        rw [not_le] at h
        obtain ⟨i, hi⟩ := low_height (D := D₀) hF ⟨-j, by rw [hD₀]; push_cast; ring⟩ (hXM p1) (by linarith)
        have i0 : i < 0 := by
          have : (i : ℝ) < 0 := by linarith
          exact_mod_cast this
        obtain ⟨l, rfl⟩ : ∃ l : ℕ, i = -(l : ℤ) := ⟨i.natAbs, by omega⟩
        push_cast at hi
        refine ⟨l, by omega, Nat.le_floor ?_, by rw [hi]; ring⟩
        linarith
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    simp only [Finset.sum_boole] at h2
    have h3 : n 0 = ((S.filter fun p => -p 1 ≤ D₀).card : ℝ) := by simp [hn]
    rw [h3]
    exact h2
  have s1 : √3 / 2 * ∑ k ∈ Finset.range m, n k ≤ N * (m * D₀ + (m : ℝ) ^ 2 / 4 + m * q) + m * E := by
    rw [Finset.mul_sum, ← sum_levels]
    exact Finset.sum_le_sum fun k hk => hnk k (Finset.mem_range.1 hk).le
  have s2 := mul_le_mul_of_nonneg_left (hnk m le_rfl) θ0
  have s3 := mul_le_mul_of_nonneg_left (hnk 0 (Nat.zero_le _)) (show 0 ≤ 2 * (D₀ - T) by linarith)
  rw [Nat.cast_zero, zero_div, add_zero] at s3
  have s4 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ √3 / 2 by positivity)
  set a := D₀ - T with ha
  have a1 : 8 ≤ a := by linarith
  have a2 : a < 8.5 := by linarith
  have eK : 2 * K = m + θ + 2 * a := by rw [hθ, ha]; ring
  have eT : T = D₀ - a := by rw [ha]; ring
  have fin := algebra_end hN hK0 eK eT θ0 θ1 (by linarith) a2 s4 s1 s2 s3
  rw [hcost]
  have : N * (√3 / 4 + T + K / 2) - (N * (T + K / 2 + q) + E + 40 / K * N) = (b - 40 / K) * N - E := by rw [hq]; ring
  linarith

/-- **`c_* ≥ b`** (`GAINR:CSTAR`; section 4 of GAIN30 with fix S1): the floor of the cost of the walls with the full unit row over a lattice at exactly 30°, from the
wave function alone. -/
theorem _root_.E99Hoop.cStarFloor {b : ℝ} (h : ExistsWave b) (hb : 0 ≤ b) : CStarFloor b := by
  obtain ⟨C, hC, hst⟩ := stretch_ge h hb
  refine le_csInf (rimCosts_nonempty _) ?_
  rintro c ⟨o, X, hr, hX⟩
  by_contra hlt
  rw [not_le] at hlt
  set δ := (b - c) / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hwall, hcost⟩ := hX δ hδ0 (max 10 (max (40 / δ) (C / δ)))
  have hP : 0 < T + K + 1 := by linarith
  have h1 := hst X o T K s N (hwall.mono (by linarith)) hr hT ((le_max_left _ _).trans hMK) hN.le
  have h2 : 40 / K ≤ δ := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hMK
    rw [div_le_iff₀ hδ0] at this
    rw [div_le_iff₀ hK]
    linarith
  have h3 : C * (T + K + 1) ≤ δ * N := by
    have h4 := (mul_le_mul_of_nonneg_right ((le_max_right (40 / δ) (C / δ)).trans (le_max_right _ _)) hP.le).trans hMN
    have h5 := mul_le_mul_of_nonneg_left h4 hδ0.le
    rwa [show δ * (C / δ * (T + K + 1)) = C * (T + K + 1) by field_simp] at h5
  have h4 : 40 / K * N ≤ δ * N := mul_le_mul_of_nonneg_right h2 hN.le
  have h5 : b = c + 4 * δ := by rw [hδ]; ring
  have h6 : 0 < δ * N := mul_pos hδ0 hN
  rw [h5] at h1
  nlinarith

end

end E99Hoop.Floor
