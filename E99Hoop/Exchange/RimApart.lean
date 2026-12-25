module

public import E99Hoop.Exchange.RimInside

@[expose] public section

/-!
# The blocks of the rim 2: different flat blocks are apart (Lean push HEXCH, helper C)

Seen from the centre `o`, the block `j` fills the sector between the polar angles `φ (j N)` and `φ ((j + 1) N)`. A point of the block at distance ≥ 1 from its ends
is at distance ≥ 1/2 from both rays (`block_sector` of `RimInside.lean`), so all points at distance < 1/2 from it are in the open sector (`near_sector`). The sectors of
different blocks don't meet, as the polar angles increase and `k` sides take `2π` (`sector_disjoint`). Two points of different blocks at distance < 1 would have their
midpoint in both sectors: `block_apart`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α φ : ℤ → ℝ} {o : ℝ²}

namespace RimBlock

theorem abs_cross_e_le (a : ℝ) (w : ℝ²) : |cross (e a) w| ≤ ‖w‖ := by
  have h := abs_real_inner_le_norm (J (e a)) w
  rwa [inner_J_left, norm_J, norm_e, one_mul] at h

/-- A direction in the open sector between `a` and `b`. -/
theorem exists_angle {a b : ℝ} (hab : a < b) {w : ℝ²} (h1 : 0 < cross (e a) w) (h2 : cross (e b) w < 0) :
    ∃ t, a < t ∧ t < b ∧ w = ‖w‖ • e t := by
  have h0 : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp [cross] at h1
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  obtain ⟨t, t1, t2, t3⟩ := exists_e_eq_Ico hu a
  have hw : w = ‖w‖ • e t := by rw [← t3, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  rw [hw, cross_smul_right, cross_e_e] at h1 h2
  have s1 : 0 < Real.sin (t - a) := pos_of_mul_pos_right h1 h0.le
  have s2 : Real.sin (t - b) < 0 := by
    by_contra hc
    linarith [mul_nonneg h0.le (not_lt.1 hc)]
  have ha : a < t := by
    refine lt_of_le_of_ne t1 ?_
    rintro rfl
    simp at s1
  have hpi : t < a + π := by
    by_contra hc
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - a - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  refine ⟨t, ha, ?_, hw⟩
  by_contra hc
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - b) (by linarith) (by linarith)
  linarith

/-- Two sectors one after the other within one turn don't meet. -/
theorem sector_disjoint {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b') (h1 : b ≤ a') (h2 : b' ≤ a + 2 * π) {w : ℝ²} (w1 : 0 < cross (e a) w) (w2 : cross (e b) w < 0) (w3 : 0 < cross (e a') w)
    (w4 : cross (e b') w < 0) : False := by
  obtain ⟨t, t1, t2, t3⟩ := exists_angle hab w1 w2
  obtain ⟨t', t1', t2', t3'⟩ := exists_angle hab' w3 w4
  have h0 : ‖w‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    rintro rfl
    simp [cross] at w1
  have h3 : e t = e t' := smul_right_injective _ h0 (t3.symm.trans t3')
  have h4 : t = t' := by
    apply eq_of_e_eq h3
    rw [abs_lt]
    constructor <;> linarith
  linarith

/-- The points near a point well inside the sector are in the sector. -/
theorem near_sector {a b : ℝ} {p m : ℝ²} (h1 : 1 / 2 ≤ cross (e a) (p - o)) (h2 : cross (e b) (p - o) ≤ -(1 / 2)) (hm : dist m p < 1 / 2) :
    0 < cross (e a) (m - o) ∧ cross (e b) (m - o) < 0 := by
  have h3 : m - o = (m - p) + (p - o) := by abel
  rw [dist_eq_norm] at hm
  have h4 := abs_le.1 (abs_cross_e_le a (m - p))
  have h5 := abs_le.1 (abs_cross_e_le b (m - p))
  rw [h3, cross_add_right, cross_add_right]
  constructor <;> linarith

end RimBlock

open RimBlock

/-- **Different flat blocks are apart** (the third part of `BlockGeometry`, for every small `β`). -/
theorem block_apart : ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β₁ > 0, ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ β, 0 < β → β ≤ β₁ →
    ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (α : ℤ → ℝ) (o : ℝ²) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set ℝ²) →
      (∀ i j, i < k / N → j < k / N → i ≠ j → Flat α N β i → Flat α N β j → ∀ p q, 1 ≤ bf v α N η i p 0 → bf v α N η i p 0 ≤ N - 1 →
        -B ≤ bf v α N η i p 1 → bf v α N η i p 1 ≤ 0 → 1 ≤ bf v α N η j q 0 → bf v α N η j q 0 ≤ N - 1 →
        -B ≤ bf v α N η j q 1 → bf v α N η j q 1 ≤ 0 → 1 ≤ dist p q) := by
  intro N B η hN4 hB hη0 hη
  obtain ⟨κ, hκ0, hκ⟩ := exists_small N hB hη0
  obtain ⟨D₀, hD1, hD2⟩ := exists_diam hκ0
  refine ⟨κ, hκ0, D₀, hD1, fun β hβ0 hβ A k v α o φ h hα ho hφ hD => ?_⟩
  have hD' := hD1.trans hD
  have hN : 0 < N := by omega
  -- a point of a block, and all points near it
  have key : ∀ j, Flat α N β j → ∀ p m, 1 ≤ bf v α N η j p 0 → bf v α N η j p 0 ≤ N - 1 → -B ≤ bf v α N η j p 1 → bf v α N η j p 1 ≤ 0 →
      dist m p < 1 / 2 → 0 < cross (e (φ ((j * N : ℕ) : ℤ))) (m - o) ∧ cross (e (φ (((j + 1) * N : ℕ) : ℤ))) (m - o) < 0 := by
    intro j hf p m h1 h2 h3 h4 hm
    obtain ⟨s1, s2⟩ := block_sector hα hφ hB hη0 hη hκ0 hκ hβ0 hβ (hD2 _ hD) hf (by norm_num) le_rfl h1 h2 (by linarith) h4
    exact near_sector (by linarith) (by linarith) hm
  -- the case `i < j`
  have main : ∀ i j, j < k / N → i < j → Flat α N β i → Flat α N β j → ∀ p q, 1 ≤ bf v α N η i p 0 → bf v α N η i p 0 ≤ N - 1 →
      -B ≤ bf v α N η i p 1 → bf v α N η i p 1 ≤ 0 → 1 ≤ bf v α N η j q 0 → bf v α N η j q 0 ≤ N - 1 →
      -B ≤ bf v α N η j q 1 → bf v α N η j q 1 ≤ 0 → 1 ≤ dist p q := by
    intro i j hj hij fi fj p q p1 p2 p3 p4 q1 q2 q3 q4
    by_contra hlt
    rw [not_le] at hlt
    have m1 : dist (midpoint ℝ p q) p < 1 / 2 := by
      rw [dist_midpoint_left, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have m2 : dist (midpoint ℝ p q) q < 1 / 2 := by
      rw [dist_midpoint_right, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    obtain ⟨w1, w2⟩ := key i fi p _ p1 p2 p3 p4 m1
    obtain ⟨w3, w4⟩ := key j fj q _ q1 q2 q3 q4 m2
    have inc : ∀ l : ℕ, φ ((l * N : ℕ) : ℤ) < φ (((l + 1) * N : ℕ) : ℤ) := fun l => hφ.strictMono hD' (by rw [succ_block]; omega)
    have mono := (hφ.strictMono hD').monotone
    refine sector_disjoint (inc i) (inc j) (mono ?_) ?_ w1 w2 w3 w4
    · exact_mod_cast Nat.mul_le_mul_right N hij
    · rw [← hφ.period]
      refine mono ?_
      have h1 : (j + 1) * N ≤ k := (Nat.mul_le_mul_right N hj).trans (Nat.div_mul_le_self k N)
      have h2 : (j + 1) * N ≤ i * N + k := by omega
      exact_mod_cast h2
  intro i j hi hj hij fi fj p q p1 p2 p3 p4 q1 q2 q3 q4
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact main i j hj hlt fi fj p q p1 p2 p3 p4 q1 q2 q3 q4
  · rw [dist_comm]
    exact main j i hi hlt fj fi q p q1 q2 q3 q4 p1 p2 p3 p4

end

end Exchange

end E99Hoop
