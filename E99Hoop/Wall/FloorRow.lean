module

public import E99Hoop.Wall.Floor
public import E99Hoop.Interfaces.Triangles

@[expose] public section

/-!
# The floor of `c_*`, 6: the finite form (Lean push HWALL, helper L)

* **`RowBound.le_eRim`**: `RowBound τ c → c ≤ eRim τ`, at every tilt. The stretches of `CostLE` start at real `s`, the row of `RowBound` at whole numbers: the start is
  moved to the next whole number, which costs one strip of width 1.
* **`rowBound_floor`**: `ExistsWave b → 0 ≤ b → RowBound (π/6) b`, the floor for finite pieces: outside the stretch a piece is continued by the row and by the lattice
  below depth `T + 1` (`extend`), so `stretch_ge` applies.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Floor

noncomputable section

/-- Two stretches that differ by points in a strip of width 1. -/
theorem ramp_strip_le {X X' : Set ℝ²} {s N s' N' D T K x : ℝ} (hX : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hX' : Sep X') (hy' : ∀ p ∈ X', p 1 ≤ 0)
    (hD : 0 ≤ D) (hsub : ∀ p ∈ strip X s N D, p ∈ strip X' s' N' D ∨ (x ≤ p 0 ∧ p 0 ≤ x + 1)) :
    ∑ᶠ p ∈ strip X s N D, ramp T K (-p 1) ≤ ∑ᶠ p ∈ strip X' s' N' D, ramp T K (-p 1) + 3 * (2 * D + 1) := by
  classical
  have hf := strip_finite hX hy s N D
  have hf' := strip_finite hX' hy' s' N' D
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf']
  set S := hf.toFinset with hS
  set S' := hf'.toFinset with hS'
  set F := S.filter fun p => x ≤ p 0 ∧ p 0 ≤ x + 1 with hF
  have hmem : ∀ p ∈ S, p ∈ strip X s N D := fun p hp => (Set.Finite.mem_toFinset hf).1 hp
  have h1 : S ⊆ S' ∪ F := by
    intro p hp
    rcases hsub p (hmem p hp) with h | h
    · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset hf').2 h)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
  have h2 : ∑ p ∈ S, ramp T K (-p 1) ≤ ∑ p ∈ S' ∪ F, ramp T K (-p 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg h1 fun p _ _ => ramp_nonneg _ _ _
  have h3 : ∑ p ∈ S' ∪ F, ramp T K (-p 1) + ∑ p ∈ S' ∩ F, ramp T K (-p 1) = ∑ p ∈ S', ramp T K (-p 1) + ∑ p ∈ F, ramp T K (-p 1) :=
    Finset.sum_union_inter
  have h4 : 0 ≤ ∑ p ∈ S' ∩ F, ramp T K (-p 1) := Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _
  have h5 : ∑ p ∈ F, ramp T K (-p 1) ≤ F.card := by
    have := Finset.sum_le_card_nsmul F (fun p => ramp T K (-p 1)) 1 fun p _ => ramp_le_one _ _ _
    rwa [nsmul_eq_mul, mul_one] at this
  have h6 : (F.card : ℝ) ≤ (2 * 1 + 1) * (2 * D + 1) := by
    refine card_rect_le (x := x) (y := -D) (hX.mono fun p hp => (hmem p (Finset.mem_filter.1 hp).1).1) zero_le_one hD fun p hp => ?_
    obtain ⟨p1, p2, p3⟩ := Finset.mem_filter.1 hp
    obtain ⟨p4, -, -, p5⟩ := hmem p p1
    exact ⟨p2, p3, p5, by linarith [hy p p4]⟩
  linarith

/-- **The finite form of a lower bound for walls with the unit row is a lower bound for `eRim`.** -/
theorem _root_.E99Hoop.RowBound.le_eRim {τ c : ℝ} (h : RowBound τ c) : c ≤ eRim τ := by
  refine le_csInf (rimCosts_nonempty _) ?_
  rintro c' ⟨o, X, hr, hX⟩
  by_contra hlt
  rw [not_le] at hlt
  have h30 := s3_pos
  have hhi := s3_hi
  set δ := (c - c') / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨K₀, C, hKC⟩ := h δ hδ0
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hw, hcost⟩ := hX δ hδ0 (max (max K₀ 2) ((|C| + |c - δ| + 6) / δ))
  have hP : 0 < T + K + 1 := by linarith
  have hMK1 : K₀ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hMK
  have hN2 : 2 * (T + K + 1) ≤ N := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hP.le).trans hMN
  have hN1 : 1 < N := by linarith
  set j := ⌈s⌉ with hj
  have j1 := Int.le_ceil s
  have j2 := Int.ceil_lt_add_one s
  rw [← hj] at j1 j2
  set N' := s + N - j with hN'
  have c0 : ∀ p : ℝ², (p + (j : ℝ) • e 0) 0 = p 0 + j := fun p => by simp
  have c1 : ∀ p : ℝ², (p + (j : ℝ) • e 0) 1 = p 1 := fun p => by simp
  have h1 := hKC N' K T (o - (j : ℝ) • e 0) {p | p + (j : ℝ) • e 0 ∈ X} (by linarith) hK hMK1 hT
    (fun p hp q hq hne => by
      have := hw.1 _ hp _ hq fun h => hne (add_right_cancel h)
      rwa [dist_add_right] at this)
    (fun p hp => by rw [← c1]; exact hw.2.1 _ hp)
    (fun m _ _ => by
      have : (!₂[(m : ℝ), 0] : ℝ²) + (j : ℝ) • e 0 = !₂[((m + j : ℤ) : ℝ), 0] := by
        apply ext2 <;> simp
      rw [Set.mem_ofPred_eq, this]
      exact hr (m + j))
    (fun p _ _ _ hp => by
      rw [Set.mem_ofPred_eq, hw.2.2 _ (by rw [c1]; exact hp), mem_unitLattice, mem_unitLattice]
      refine exists_congr fun a => exists_congr fun b => ?_
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq])
  rw [stretchCost_shift] at h1
  have h2 := ramp_strip_le (X := X) (X' := X) (s := s) (N := N) (s' := j) (N' := N') (D := T + K) (T := T) (K := K) (x := s) hw.1 hw.2.1 hw.1 hw.2.1
    (by linarith) (by
      rintro p ⟨p1, p2, p3, p4⟩
      by_cases h : (j : ℝ) ≤ p 0
      · exact Or.inl ⟨p1, h, by linarith, p4⟩
      · exact Or.inr ⟨p2, by linarith⟩)
  have h3 : stretchCost X T K j N' ≤ stretchCost X T K s N + 6 * (T + K + 1) := by
    unfold stretchCost
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √3 / 2 by positivity)
    have h5 : N' * (√3 / 4 + T + K / 2) ≤ N * (√3 / 4 + T + K / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : √3 / 2 * (3 * (2 * (T + K) + 1)) ≤ 6 * (T + K + 1) := by
      have : √3 / 2 * (3 * (2 * (T + K) + 1)) ≤ 1 * (3 * (2 * (T + K) + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    linarith
  have h7 : (|C| + |c - δ| + 6) * (T + K + 1) ≤ δ * N := by
    have h8 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le).trans hMN) hδ0.le
    rwa [show δ * ((|C| + |c - δ| + 6) / δ * (T + K + 1)) = (|C| + |c - δ| + 6) * (T + K + 1) by field_simp] at h8
  have h8 : C * (T + K + 1) ≤ |C| * (T + K + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) hP.le
  have h9 : (c - δ) * N - |c - δ| * (T + K + 1) ≤ (c - δ) * N' := by
    have k1 : (c - δ) * (N - N') ≤ |c - δ| * 1 :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have k2 : |c - δ| * 1 ≤ |c - δ| * (T + K + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have h10 : (c - δ) * N ≤ (c' + 2 * δ) * N := by linarith
  have h11 := le_of_mul_le_mul_right h10 hN
  linarith

/-- **A finite piece with the unit row, continued to a whole wall**, by the row and by the lattice below. -/
theorem extend {X : Set ℝ²} {τ : ℝ} {o : ℝ²} {T K N : ℝ} (hN : 0 < N) (hT : 0 ≤ T) (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0)
    (hr : ∀ m : ℤ, 0 ≤ (m : ℝ) → (m : ℝ) < N → (!₂[(m : ℝ), 0] : ℝ²) ∈ X)
    (hl : ∀ p : ℝ², 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ o)) :
    ∃ X', IsWallBelow (unitLattice τ o) X' (T + 1) ∧ HasRow X' ∧
      ∀ p ∈ strip X 0 N (T + K), p ∈ strip X' 0 N (T + K) ∨ (N - 1 ≤ p 0 ∧ p 0 ≤ N - 1 + 1) := by
  set n : ℤ := ⌈N⌉ - 1 with hn
  have n1 : (n : ℝ) < N := by
    have := Int.ceil_lt_add_one N
    rw [hn]
    push_cast
    linarith
  have n2 : N - 1 ≤ n := by
    have := Int.le_ceil N
    rw [hn]
    push_cast
    linarith
  have n0 : 0 ≤ n := by
    have : 0 < ⌈N⌉ := Int.ceil_pos.2 hN
    omega
  have n0' : (0 : ℝ) ≤ n := by exact_mod_cast n0
  set X' : Set ℝ² := {p | (p ∈ X ∧ 0 ≤ p 0 ∧ p 0 ≤ n ∧ -(T + K) ≤ p 1) ∨ (∃ m : ℤ, p = !₂[(m : ℝ), 0]) ∨
    (p ∈ unitLattice τ o ∧ p 1 < -(T + 1) ∧ (p 0 < 0 ∨ n < p 0 ∨ p 1 < -(T + K)))} with hX'
  have rowsep : ∀ m k : ℤ, m ≠ k → 1 ≤ dist (!₂[(m : ℝ), 0] : ℝ²) !₂[(k : ℝ), 0] := by
    intro m k hmk
    apply one_le_dist
    have h2 : (1 : ℤ) ≤ (m - k) ^ 2 := by
      have h5 : 0 < (m - k) ^ 2 := by
        have := sub_ne_zero.2 hmk
        positivity
      omega
    have h3 : (1 : ℝ) ≤ ((m : ℝ) - k) ^ 2 := by exact_mod_cast h2
    simpa using h3
  have inRow : ∀ p ∈ X, 0 ≤ p 0 → p 0 ≤ n → ∀ m : ℤ, p ≠ !₂[(m : ℝ), 0] → 1 ≤ dist p !₂[(m : ℝ), 0] := by
    intro p hp p0 pn m hne
    have base : ∀ k : ℤ, 0 ≤ k → k ≤ n → p ≠ !₂[(k : ℝ), 0] → 1 ≤ (p 0 - k) ^ 2 + p 1 ^ 2 := by
      intro k k0 kn hpk
      have k0' : (0 : ℝ) ≤ k := by exact_mod_cast k0
      have kn' : (k : ℝ) ≤ n := by exact_mod_cast kn
      have h1 := hs p hp _ (hr k k0' (by linarith)) hpk
      have h2 : (1 : ℝ) ≤ dist p !₂[(k : ℝ), 0] ^ 2 := one_le_pow₀ h1
      rw [dist_sq_eq] at h2
      simpa using h2
    rcases lt_or_ge m 0 with hm | hm
    · by_cases h0 : p = !₂[((0 : ℤ) : ℝ), 0]
      · rw [h0]
        exact rowsep 0 m hm.ne'
      · have h1 := base 0 le_rfl n0 h0
        have hm' : (m : ℝ) < 0 := by exact_mod_cast hm
        apply one_le_dist
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
        push_cast at h1
        nlinarith
    · rcases le_or_gt m n with hmn | hmn
      · apply one_le_dist
        have := base m hm hmn hne
        simpa using this
      · by_cases h0 : p = !₂[(n : ℝ), 0]
        · rw [h0]
          exact rowsep n m hmn.ne
        · have h1 := base n n0 le_rfl h0
          have hm' : (n : ℝ) < m := by exact_mod_cast hmn
          apply one_le_dist
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
          nlinarith
  have far : ∀ p q : ℝ², q 1 + 1 ≤ p 1 → 1 ≤ dist p q := by
    intro p q h
    have := (abs_le.1 (abs_sub1_le p q)).2
    linarith
  have inLow : ∀ p ∈ X, 0 ≤ p 0 → p 0 ≤ n → -(T + K) ≤ p 1 → ∀ q ∈ unitLattice τ o, q 1 < -(T + 1) → p ≠ q → 1 ≤ dist p q := by
    intro p hp p0 pn p1 q hq q1 hne
    by_cases h : p 1 < -T
    · exact sep_unitLattice τ o p ((hl p p0 (by linarith) p1 h).1 hp) q hq hne
    · exact far p q (by linarith)
  have rowLow : ∀ (m : ℤ) (q : ℝ²), q 1 < -(T + 1) → 1 ≤ dist (!₂[(m : ℝ), 0] : ℝ²) q := by
    intro m q hq
    refine far _ q ?_
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  refine ⟨X', ⟨?_, ?_, ?_⟩, fun m => Or.inr (Or.inl ⟨m, rfl⟩), ?_⟩
  · rintro p (⟨hp, p0, pn, p1⟩ | ⟨m, rfl⟩ | ⟨hp, p1, -⟩) q (⟨hq, q0, qn, q1⟩ | ⟨k, rfl⟩ | ⟨hq, q1, -⟩) hne
    · exact hs p hp q hq hne
    · exact inRow p hp p0 pn k hne
    · exact inLow p hp p0 pn p1 q hq q1 hne
    · rw [dist_comm]
      exact inRow q hq q0 qn m hne.symm
    · exact rowsep m k fun h => hne (by rw [h])
    · exact rowLow m q q1
    · rw [dist_comm]
      exact inLow q hq q0 qn q1 p hp p1 hne.symm
    · rw [dist_comm]
      exact rowLow k p p1
    · exact sep_unitLattice τ o p hp q hq hne
  · rintro p (⟨hp, -⟩ | ⟨m, rfl⟩ | ⟨-, p1, -⟩)
    · exact hy p hp
    · simp
    · linarith
  · intro p p1
    constructor
    · rintro (⟨hp, p0, pn, p2⟩ | ⟨m, rfl⟩ | ⟨hp, -⟩)
      · exact (hl p p0 (by linarith) p2 (by linarith)).1 hp
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at p1
        linarith
      · exact hp
    · intro hp
      by_cases h : 0 ≤ p 0 ∧ p 0 ≤ n ∧ -(T + K) ≤ p 1
      · exact Or.inl ⟨(hl p h.1 (by linarith [h.2.1]) h.2.2 (by linarith)).2 hp, h⟩
      · refine Or.inr (Or.inr ⟨hp, p1, ?_⟩)
        by_contra hcon
        push Not at hcon
        exact h hcon
  · rintro p ⟨p1, p2, p3, p4⟩
    by_cases h : p 0 ≤ n
    · exact Or.inl ⟨Or.inl ⟨p1, p2, h, p4⟩, p2, p3, p4⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- **The floor for finite pieces.** -/
theorem _root_.E99Hoop.rowBound_floor {b : ℝ} (h : ExistsWave b) (hb : 0 ≤ b) : RowBound (π / 6) b := by
  obtain ⟨C, hC, hst⟩ := stretch_ge h hb
  intro δ hδ
  refine ⟨max 10 (40 / δ), C + 6, fun N K T o X hN hK hK0 hT hs hy hr hl => ?_⟩
  have h30 := s3_pos
  have hhi := s3_hi
  obtain ⟨X', hw, hr', hsub⟩ := extend hN hT hs hy hr hl
  have h1 := hst X' o T K 0 N hw hr' hT ((le_max_left _ _).trans hK0) hN.le
  have h2 := ramp_strip_le (T := T) (K := K) hs hy hw.1 hw.2.1 (by linarith) hsub
  have h3 : stretchCost X' T K 0 N ≤ stretchCost X T K 0 N + 6 * (T + K + 1) := by
    unfold stretchCost
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √3 / 2 by positivity)
    have h6 : √3 / 2 * (3 * (2 * (T + K) + 1)) ≤ 1 * (3 * (2 * (T + K) + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h5 : 40 / K ≤ δ := by
    have := (le_max_right _ _).trans hK0
    rw [div_le_iff₀ hδ] at this
    rw [div_le_iff₀ hK]
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hN.le
  linarith

/-- With the wave function 0: walls that carry the unit row at exactly 30° cost at least 0, with no hypothesis. -/
theorem _root_.E99Hoop.cStar_nonneg : 0 ≤ cStar := cStarFloor existsWave_zero le_rfl

end

end E99Hoop.Floor
