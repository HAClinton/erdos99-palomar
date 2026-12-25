module

public import E99Hoop.Basic

@[expose] public section

/-!
# Two terms are enough (Lean push HZIG, helper C)

A nonnegative combination `Σ lam_i ν_i = e_y` of unit vectors with the cost `Σ lam_i φ_i`, all `φ_i > 0`, may be replaced by one with at most two terms that costs no more
(Carathéodory's theorem for cones, with a cost): `two_terms`. And the numbers for a pair of normals near two given ones: `cramer`, `one_plane`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace Zigzag

noncomputable section

namespace Rd

/-- One step: a relation among the vectors that carry weight takes one of them away, at no cost. -/
theorem drop_one {m : ℕ} {lam g φ : Fin m → ℝ} {ν : Fin m → ℝ²} (hl : ∀ i, 0 ≤ lam i) (hφ : ∀ i, 0 < φ i) (hg : ∀ i, lam i = 0 → g i = 0)
    (h0 : ∑ i, g i • ν i = 0) (h1 : 0 ≤ ∑ i, g i * φ i) (h2 : ∃ i, g i ≠ 0) :
    ∃ lam' : Fin m → ℝ, (∀ i, 0 ≤ lam' i) ∧ ∑ i, lam' i • ν i = ∑ i, lam i • ν i ∧ ∑ i, lam' i * φ i ≤ ∑ i, lam i * φ i ∧
      (Finset.univ.filter fun i => lam' i ≠ 0).card < (Finset.univ.filter fun i => lam i ≠ 0).card := by
  classical
  have h3 : ∃ i, 0 < g i := by
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := h2
    have h4 : ∑ i, g i * φ i < ∑ _i : Fin m, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (hφ i).le)
        ⟨j, Finset.mem_univ j, mul_neg_of_neg_of_pos (lt_of_le_of_ne (h j) hj) (hφ j)⟩
    rw [Finset.sum_const_zero] at h4
    linarith
  obtain ⟨j₀, hj₀⟩ := h3
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => 0 < g i) (fun i => lam i / g i) ⟨j₀, by simp [hj₀]⟩
  have hgk : 0 < g k := (Finset.mem_filter.1 hk).2
  obtain ⟨t, ht⟩ : ∃ t, t = lam k / g k := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg (hl k) hgk.le
  refine ⟨fun i => lam i - t * g i, fun i => ?_, ?_, ?_, ?_⟩
  · rcases le_or_gt (g i) 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos ht0 h
      have := hl i
      simp only
      linarith
    · have h4 := hmin i (by simp [h])
      rw [← ht, le_div_iff₀ h] at h4
      simp only
      linarith
  · have h4 : ∀ i, (lam i - t * g i) • ν i = lam i • ν i - t • (g i • ν i) := fun i => by module
    simp only [h4]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h0, smul_zero, sub_zero]
  · have h4 : ∀ i, (lam i - t * g i) * φ i = lam i * φ i - t * (g i * φ i) := fun i => by ring
    simp only [h4]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have := mul_nonneg ht0 h1
    linarith
  · refine Finset.card_lt_card ⟨fun i hi => ?_, fun h => ?_⟩
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun h4 => hi.2 ?_⟩
      show lam i - t * g i = 0
      rw [h4, hg i h4, mul_zero, sub_zero]
    · have h4 : k ∈ Finset.univ.filter fun i => lam i ≠ 0 := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ k, fun h5 => hgk.ne' (hg k h5)⟩
      have h5 := (Finset.mem_filter.1 (h h4)).2
      refine h5 ?_
      show lam k - t * g k = 0
      rw [ht, div_mul_cancel₀ _ hgk.ne', sub_self]

/-- Carathéodory for cones, with a cost: the vectors that carry weight may be taken independent. -/
theorem exists_indep {m : ℕ} {lam φ : Fin m → ℝ} {ν : Fin m → ℝ²} (hl : ∀ i, 0 ≤ lam i) (hφ : ∀ i, 0 < φ i) :
    ∃ lam' : Fin m → ℝ, (∀ i, 0 ≤ lam' i) ∧ ∑ i, lam' i • ν i = ∑ i, lam i • ν i ∧ ∑ i, lam' i * φ i ≤ ∑ i, lam i * φ i ∧
      LinearIndepOn ℝ ν ((Finset.univ.filter fun i => lam' i ≠ 0 : Finset (Fin m)) : Set (Fin m)) := by
  classical
  let P : ℕ → Prop := fun k => ∃ lam' : Fin m → ℝ, (∀ i, 0 ≤ lam' i) ∧ ∑ i, lam' i • ν i = ∑ i, lam i • ν i ∧
    ∑ i, lam' i * φ i ≤ ∑ i, lam i * φ i ∧ (Finset.univ.filter fun i => lam' i ≠ 0).card = k
  have hP : ∃ k, P k := ⟨_, lam, hl, rfl, le_rfl, rfl⟩
  obtain ⟨lam', h1, h2, h3, h4⟩ := Nat.find_spec hP
  refine ⟨lam', h1, h2, h3, ?_⟩
  by_contra hdep
  rw [linearIndepOn_finset_iff] at hdep
  push Not at hdep
  obtain ⟨f, hf, j, hj, hfj⟩ := hdep
  -- the relation, with a sign
  obtain ⟨g, hg, hg0, hg1, hg2⟩ : ∃ g : Fin m → ℝ, (∀ i, lam' i = 0 → g i = 0) ∧ ∑ i, g i • ν i = 0 ∧ 0 ≤ ∑ i, g i * φ i ∧ ∃ i, g i ≠ 0 := by
    let g₀ : Fin m → ℝ := fun i => if lam' i ≠ 0 then f i else 0
    have k0 : ∀ i, lam' i = 0 → g₀ i = 0 := fun i hi => by simp [g₀, hi]
    have k1 : ∑ i, g₀ i • ν i = 0 := by
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : lam' i = 0 <;> simp [g₀, hi]
    have k2 : g₀ j ≠ 0 := by
      have h5 := (Finset.mem_filter.1 hj).2
      simpa [g₀, h5] using hfj
    rcases le_total 0 (∑ i, g₀ i * φ i) with h | h
    · exact ⟨g₀, k0, k1, h, j, k2⟩
    · refine ⟨fun i => -g₀ i, fun i hi => by simp [k0 i hi], ?_, ?_, j, neg_ne_zero.2 k2⟩
      · simp only [neg_smul, Finset.sum_neg_distrib, k1, neg_zero]
      · simp only [neg_mul, Finset.sum_neg_distrib]
        linarith
  obtain ⟨lam'', q1, q2, q3, q4⟩ := drop_one h1 hφ hg hg0 hg1 hg2
  exact Nat.find_min hP (h4 ▸ q4) ⟨lam'', q1, q2.trans h2, q3.trans h3, rfl⟩

/-- Independent unit vectors aren't parallel. -/
theorem cross_ne_of_indep {m : ℕ} {ν : Fin m → ℝ²} {i j : Fin m} (hij : i ≠ j) (hi : ‖ν i‖ = 1)
    (h : LinearIndepOn ℝ ν (({i, j} : Finset (Fin m)) : Set (Fin m))) : cross (ν i) (ν j) ≠ 0 := by
  classical
  intro h0
  rw [linearIndepOn_finset_iff] at h
  have h1 : ν i 0 ^ 2 + ν i 1 ^ 2 = 1 := by rw [← norm_sq_eq, hi, one_pow]
  have h2 := h (fun k => if k = j then 1 else -(ν i 0 * ν j 0 + ν i 1 * ν j 1)) ?_ j (by simp)
  · simp at h2
  · rw [Finset.sum_pair hij, if_neg hij, if_pos rfl]
    rw [cross] at h0
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      linear_combination -(ν i 1) * h0 - ν j 0 * h1
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      linear_combination (ν i 0) * h0 - ν j 1 * h1

/-- **Two terms are enough.** -/
theorem two_terms {m : ℕ} {lam φ : Fin m → ℝ} {ν : Fin m → ℝ²} (hl : ∀ i, 0 ≤ lam i) (hφ : ∀ i, 0 < φ i) (hν : ∀ i, ‖ν i‖ = 1)
    (hs : ∑ i, lam i • ν i = e (π / 2)) :
    (∃ i, ν i = e (π / 2) ∧ φ i ≤ ∑ i, lam i * φ i) ∨
      ∃ (i j : Fin m) (a b : ℝ), 0 < a ∧ 0 < b ∧ cross (ν i) (ν j) ≠ 0 ∧ a • ν i + b • ν j = e (π / 2) ∧ a * φ i + b * φ j ≤ ∑ i, lam i * φ i := by
  classical
  obtain ⟨lam', h1, h2, h3, h4⟩ := exists_indep (ν := ν) hl hφ
  rw [hs] at h2
  obtain ⟨s, hs'⟩ : ∃ s, s = Finset.univ.filter fun i => lam' i ≠ 0 := ⟨_, rfl⟩
  rw [← hs'] at h4
  have hpos : ∀ i ∈ s, 0 < lam' i := fun i hi => lt_of_le_of_ne (h1 i) (by rw [hs'] at hi; exact (Finset.mem_filter.1 hi).2.symm)
  have hout : ∀ i, i ∉ s → lam' i = 0 := fun i hi => by
    by_contra h5
    exact hi (by rw [hs']; exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h5⟩)
  have k1 : ∑ i ∈ s, lam' i • ν i = e (π / 2) := by
    rw [← h2]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hout i hi, zero_smul]
  have k2 : ∑ i ∈ s, lam' i * φ i ≤ ∑ i, lam i * φ i := by
    refine le_trans (le_of_eq ?_) h3
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hout i hi, zero_mul]
  have hcard : s.card ≤ 2 := by
    have h5 := LinearIndependent.fintype_card_le_finrank h4
    simpa using h5
  have hcard0 : s.card ≠ 0 := by
    intro h5
    rw [Finset.card_eq_zero.1 h5, Finset.sum_empty] at k1
    have h6 := norm_e (π / 2)
    rw [← k1, norm_zero] at h6
    exact zero_ne_one h6
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with h5 | h5
  · left
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h5
    rw [Finset.sum_singleton] at k1 k2
    have h6 : lam' i = 1 := by
      have h7 := norm_e (π / 2)
      rwa [← k1, norm_smul, hν i, mul_one, Real.norm_of_nonneg (h1 i)] at h7
    rw [h6, one_smul] at k1
    rw [h6, one_mul] at k2
    exact ⟨i, k1, k2⟩
  · right
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h5
    rw [Finset.sum_pair hij] at k1 k2
    exact ⟨i, j, lam' i, lam' j, hpos i (by simp), hpos j (by simp), cross_ne_of_indep hij (hν i) h4, k1, k2⟩

/-- Cramer's rule in the plane. -/
theorem cramer (u v w : ℝ²) : cross v w • u = cross u w • v + cross v u • w := by
  apply ext2 <;> simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- A normal near the vertical and one on the other side of it: the weights that give the vertical. -/
theorem one_plane {A c p q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hA0 : 0 ≤ A) (hA : A ≤ ε) (hc : 1 - ε ≤ c) (hp : p ≤ -(7 / 10)) (hq : 0 ≤ q) :
    ∃ l₁ l₂ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ l₁ ≤ 1 + 2 * ε ∧ l₂ ≤ 4 * ε ∧ l₁ * A + l₂ * p = 0 ∧ l₁ * c + l₂ * q = 1 := by
  obtain ⟨P, hP⟩ : ∃ P, P = -p := ⟨_, rfl⟩
  have hP1 : 7 / 10 ≤ P := by linarith
  have h1 : (1 - ε) * P ≤ c * P := mul_le_mul_of_nonneg_right hc (by linarith)
  have h2 : 0 ≤ A * q := mul_nonneg hA0 hq
  obtain ⟨D, hD⟩ : ∃ D, D = c * P + A * q := ⟨_, rfl⟩
  have h3 : (1 - ε) * P ≤ D := by linarith
  have h4 : 63 / 100 ≤ (1 - ε) * P := by nlinarith
  have hD0 : 0 < D := by linarith
  refine ⟨P / D, A / D, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hD0]
    have h5 : (1 + 2 * ε) * ((1 - ε) * P) ≤ (1 + 2 * ε) * D := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : 0 ≤ ε * (1 - 2 * ε) * P := by
      have : 0 ≤ 1 - 2 * ε := by linarith
      positivity
    linarith
  · rw [div_le_iff₀ hD0]
    nlinarith
  · field_simp
    rw [hP]
    ring
  · field_simp
    rw [hD]
    ring

end Rd

end

end Zigzag

end E99Hoop
