module

public import E99Hoop.Exchange.Setup

@[expose] public section

/-!
# The blocks of the rim 1: below the line of a flat block one is inside the hull (Lean push HEXCH, helper C)

A block `j` of `N` sides runs from the corner `a = bv v N j` to the corner `b = bv v N (j + 1)`; `γ = bd α N j` is the direction of its first side. In the
coordinates `x = ⟨z - a, e γ⟩`, `y = ⟨z - a, e (γ + π/2)⟩` one has `bf v α N η j z = (N - x, η - y)` (`bf_zero`, `bf_one`).
* `chord`: for a flat block `b = (X, Y)` with `N (1 - β²/2) ≤ X`, `0 ≤ Y ≤ N β`.
* `block_sector`: a point below the line of a flat block, at distance ≥ `m` from both ends, lies in the sector of the block seen from the centre `o`,
  between the rays through `a` and `b`, and at distance ≥ `m - 1/20` from both.
* `block_inside`: with `m = 1/2` the point lies inside the triangle `a b o`, so inside the hull.

Uses `Poly/Polar.lean`, `Poly/Round.lean`, `Poly/Angles.lean` (push HPOLY) and `mem_interior_tri` of `Delaunay/Tri.lean` (push HDEL).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α φ : ℤ → ℝ} {o : ℝ²}

namespace RimBlock

/- ### Coordinates of a block -/

theorem bf_zero (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : ℝ²) :
    bf v α N η j z 0 = N - inner ℝ (z - bv v N j) (e (bd α N j)) := by
  have h := Real.sin_sq_add_cos_sq (bd α N j)
  simp only [bf, fr, rot, inner_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord,
    e_one_coord, Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (N : ℝ) * h

theorem bf_one (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : ℝ²) :
    bf v α N η j z 1 = η - inner ℝ (z - bv v N j) (e (bd α N j + π / 2)) := by
  have h := Real.sin_sq_add_cos_sq (bd α N j)
  simp only [bf, fr, rot, inner_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord,
    e_one_coord, Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination η * h

/-- The cross product in the coordinates of a direction `γ`. -/
theorem cross_frame (γ : ℝ) (u w : ℝ²) :
    cross u w = inner ℝ u (e γ) * inner ℝ w (e (γ + π / 2)) - inner ℝ u (e (γ + π / 2)) * inner ℝ w (e γ) := by
  have h := Real.sin_sq_add_cos_sq γ
  simp only [cross, inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (-(u 0 * w 1 - u 1 * w 0)) * h

/-- The distance from the ray of direction `γ - π/2 + ξ`, in the coordinates of `γ`. -/
theorem cross_e_frame (γ ξ : ℝ) (w : ℝ²) :
    cross (e (γ - π / 2 + ξ)) w = Real.cos ξ * inner ℝ w (e γ) + Real.sin ξ * inner ℝ w (e (γ + π / 2)) := by
  rw [show γ - π / 2 + ξ = γ + ξ - π / 2 by ring]
  simp only [cross, inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two]
  rw [Real.cos_add, Real.sin_add]
  ring

/-- The distance of a point from the ray from `o` through the corner `v i`, in coordinates at this corner. -/
theorem cross_corner (hφ : IsPolar A v α o φ) (i : ℤ) (γ : ℝ) (z : ℝ²) :
    cross (e (φ i)) (z - o) = Real.cos (φ i - (γ - π / 2)) * inner ℝ (z - v (i : ZMod k)) (e γ) +
      Real.sin (φ i - (γ - π / 2)) * inner ℝ (z - v (i : ZMod k)) (e (γ + π / 2)) := by
  have h1 : cross (e (φ i)) (v (i : ZMod k) - o) = 0 := by
    rw [hφ.polar i, cross_smul_right, cross_self, mul_zero]
  rw [← cross_e_frame, show γ - π / 2 + (φ i - (γ - π / 2)) = φ i by ring,
    show z - o = (z - v (i : ZMod k)) + (v (i : ZMod k) - o) by abel, cross_add_right, h1, add_zero]

/- ### The chord of a flat block -/

theorem succ_block (N j : ℕ) : (((j + 1) * N : ℕ) : ℤ) = ((j * N : ℕ) : ℤ) + (N : ℕ) := by
  push_cast
  ring

/-- The last corner of a flat block, in the coordinates of the block. -/
theorem chord (hα : IsAngles k v α) {N j : ℕ} {β : ℝ} (hf : Flat α N β j) (hβ : β ≤ 1) :
    N * (1 - β ^ 2 / 2) ≤ inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j)) ∧
      0 ≤ inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j + π / 2)) ∧
      inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j + π / 2)) ≤ N * β := by
  have hpi := Real.pi_gt_three
  have hm := hα.strictMono.monotone
  have hr : ∀ i, ((j * N : ℕ) : ℤ) ≤ i → i < ((j * N : ℕ) : ℤ) + (N : ℕ) → 0 ≤ α i - bd α N j ∧ α i - bd α N j ≤ β := by
    intro i h1 h2
    have h3 : bd α N j ≤ α i := hm h1
    have h4 : α i ≤ bd α N (j + 1) := by
      refine hm ?_
      rw [succ_block]
      exact h2.le
    have h5 : bd α N (j + 1) - bd α N j ≤ β := hf
    constructor <;> linarith
  have hs : ∀ i, inner ℝ (e (α i)) (e (bd α N j + π / 2)) = Real.sin (α i - bd α N j) := by
    intro i
    rw [inner_e_e, show α i - (bd α N j + π / 2) = α i - bd α N j - π / 2 by ring, Real.cos_sub_pi_div_two]
  have key := fun u m => hα.le_inner_chord u m ((j * N : ℕ) : ℤ) N
  rw [← succ_block] at key
  refine ⟨?_, ?_, ?_⟩
  · refine key _ _ fun i h1 h2 => ?_
    obtain ⟨h3, h4⟩ := hr i h1 (by rw [← succ_block]; exact h2)
    rw [inner_e_e]
    have h5 := Real.one_sub_sq_div_two_le_cos (x := α i - bd α N j)
    have h6 := pow_le_pow_left₀ h3 h4 2
    linarith
  · have := key (e (bd α N j + π / 2)) 0 fun i h1 h2 => by
      obtain ⟨h3, h4⟩ := hr i h1 (by rw [← succ_block]; exact h2)
      rw [hs]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h3 (by linarith)
    rwa [mul_zero] at this
  · have := key (-e (bd α N j + π / 2)) (-β) fun i h1 h2 => by
      obtain ⟨h3, h4⟩ := hr i h1 (by rw [← succ_block]; exact h2)
      rw [inner_neg_right, hs]
      linarith [Real.sin_le h3]
    rw [inner_neg_right] at this
    have h5 : N * -β ≤ -inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j + π / 2)) := this
    linarith

/- ### Numbers -/

/-- A diameter from which on the polar angles are as near to the normals as one likes. -/
theorem exists_diam {κ : ℝ} (hκ : 0 < κ) : ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ D, D₀ ≤ D → 33 / 10 / √√D ≤ κ := by
  refine ⟨max 400 ((33 / 10 / κ) ^ 4), le_max_left _ _, fun D hD => ?_⟩
  have h0 : 0 < 33 / 10 / κ := by positivity
  have h1 : 33 / 10 / κ ≤ √√D := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (le_max_right _ _).trans hD
  rw [div_le_iff₀ (h0.trans_le h1)]
  rw [div_le_iff₀ hκ] at h1
  linarith

/-- A small number for given `N`, `B`, `η`. -/
theorem exists_small (N : ℕ) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) : ∃ κ > 0, κ * (N + B + 20) ≤ η / 16 := by
  have h : 0 < (N : ℝ) + B + 20 := by positivity
  exact ⟨η / 16 / (N + B + 20), by positivity, (div_mul_cancel₀ _ h.ne').le⟩

theorem small_le {N : ℕ} {B η κ : ℝ} (hB : 0 ≤ B) (hη : η ≤ 1 / 8) (hκ0 : 0 < κ) (hκ : κ * (N + B + 20) ≤ η / 16) :
    κ ≤ 1 / 2560 ∧ κ * N ≤ 1 / 128 ∧ κ * N ≤ η / 16 ∧ κ * (B + 20) ≤ 1 / 128 := by
  have h1 : 0 ≤ κ * N := by positivity
  have h2 : 0 ≤ κ * B := by positivity
  have h3 : κ * (N + B + 20) = κ * N + κ * B + 20 * κ := by ring
  have h4 : κ * (B + 20) = κ * B + 20 * κ := by ring
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A small turn moves a point at `x ≥ m` and `|y| ≤ B + 12` by at most `1/30`. -/
theorem le_turned {κ B ξ x y m : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2560) (hκB : κ * (B + 20) ≤ 1 / 128) (hξ : |ξ| ≤ 2 * κ) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) (hx : m ≤ x) (hy : |y| ≤ B + 12) : m - 1 / 30 ≤ Real.cos ξ * x + Real.sin ξ * y := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := ξ)
  have h2 : ξ ^ 2 ≤ (2 * κ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
  have h3 : (2 * κ) ^ 2 ≤ 1 / 100 := by nlinarith
  have h4 : 99 / 100 ≤ Real.cos ξ := by linarith
  have h5 : |Real.sin ξ| ≤ 2 * κ := (Real.abs_sin_le_abs).trans hξ
  have h6 : |Real.sin ξ * y| ≤ 2 * κ * (B + 12) := by
    rw [abs_mul]
    exact mul_le_mul h5 hy (abs_nonneg _) (by linarith)
  have h7 := (abs_le.1 h6).1
  have h8 : 99 / 100 * m ≤ Real.cos ξ * x := mul_le_mul h4 hx hm0 (by linarith)
  have h9 : 2 * κ * (B + 12) = 2 * (κ * (B + 20)) - 16 * κ := by ring
  linarith

/- ### The sector of a flat block -/

/-- A point below the line of a flat block and at distance `m` from its ends lies in the sector of the block, away from the two rays. -/
theorem block_sector (hα : IsAngles k v α) (hφ : IsPolar A v α o φ) {N j : ℕ} {B η κ β m : ℝ} (hB : 0 ≤ B) (hη0 : 0 < η) (hη : η ≤ 1 / 8)
    (hκ0 : 0 < κ) (hκ : κ * (N + B + 20) ≤ η / 16) (hβ0 : 0 < β) (hβ : β ≤ κ) (hD : 33 / 10 / √√(Metric.diam (A : Set ℝ²)) ≤ κ)
    (hf : Flat α N β j) (hm0 : 1 / 100 ≤ m) (hm1 : m ≤ 1) {z : ℝ²} (h1 : m ≤ bf v α N η j z 0) (h2 : bf v α N η j z 0 ≤ N - m)
    (h3 : -(B + 10) ≤ bf v α N η j z 1) (h4 : bf v α N η j z 1 ≤ 0) :
    m - 1 / 20 ≤ cross (e (φ ((j * N : ℕ) : ℤ))) (z - o) ∧ cross (e (φ (((j + 1) * N : ℕ) : ℤ))) (z - o) ≤ -(m - 1 / 20) := by
  obtain ⟨k1, k2, -, k4⟩ := small_le hB hη hκ0 hκ
  obtain ⟨c1, c2, c3⟩ := chord hα hf (by linarith)
  rw [bf_zero] at h1 h2
  rw [bf_one] at h3 h4
  have hN : (0 : ℝ) ≤ N := by positivity
  constructor
  · rw [cross_corner hφ _ (bd α N j)]
    have n1 : |φ ((j * N : ℕ) : ℤ) - (bd α N j - π / 2)| ≤ 2 * κ := by
      have := hφ.near ((j * N : ℕ) : ℤ)
      exact (this.trans hD).trans (by linarith)
    have n2 := le_turned (x := inner ℝ (z - bv v N j) (e (bd α N j))) (y := inner ℝ (z - bv v N j) (e (bd α N j + π / 2)))
      hκ0 k1 k4 n1 (by linarith) hm1 (by linarith) (by rw [abs_le]; constructor <;> linarith)
    have n3 : bv v N j = v (((j * N : ℕ) : ℤ) : ZMod k) := rfl
    rw [n3] at n2
    linarith
  · rw [cross_corner hφ _ (bd α N j)]
    have n1 : |φ (((j + 1) * N : ℕ) : ℤ) - (bd α N j - π / 2)| ≤ 2 * κ := by
      have h5 := abs_le.1 ((hφ.near (((j + 1) * N : ℕ) : ℤ)).trans hD)
      have h6 : bd α N (j + 1) - bd α N j ≤ β := hf
      have h7 : bd α N j ≤ bd α N (j + 1) := by
        refine hα.strictMono.monotone ?_
        rw [succ_block]
        omega
      have h8 : bd α N (j + 1) = α (((j + 1) * N : ℕ) : ℤ) := rfl
      rw [← h8] at h5
      rw [abs_le]
      constructor <;> linarith
    have e1 : ∀ u, inner ℝ (z - bv v N (j + 1)) u = inner ℝ (z - bv v N j) u - inner ℝ (bv v N (j + 1) - bv v N j) u := fun u => by
      rw [← inner_sub_left]
      congr 1
      abel
    have p1 : N * β ^ 2 ≤ 1 / 100 := by
      have p2 : β ^ 2 ≤ κ * 1 := by
        rw [sq]
        exact mul_le_mul hβ (by linarith) hβ0.le hκ0.le
      have := mul_le_mul_of_nonneg_left p2 hN
      linarith
    have p3 : N * β ≤ 1 / 128 := by
      have := mul_le_mul_of_nonneg_left hβ hN
      linarith
    have n2 := le_turned (m := m - 1 / 100) (x := -inner ℝ (z - bv v N (j + 1)) (e (bd α N j)))
      (y := -inner ℝ (z - bv v N (j + 1)) (e (bd α N j + π / 2))) hκ0 k1 k4 n1 (by linarith) (by linarith)
      (by rw [e1]; linarith) (by rw [abs_neg, e1, abs_le]; constructor <;> linarith)
    have n3 : bv v N (j + 1) = v ((((j + 1) * N : ℕ) : ℤ) : ZMod k) := rfl
    rw [n3] at n2
    linarith

/-- The centre lies in the hull. -/
theorem centre_mem (ho : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) : o ∈ convexHull ℝ (A : Set ℝ²) := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  exact ho.inside (Metric.mem_closedBall_self (by nlinarith))

/-- The corners are away from the centre. -/
theorem corner_pos (h : Hoop A k v) (ho : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) (i : ZMod k) : 0 < ‖v i - o‖ := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  rw [← dist_eq_norm]
  exact lt_of_lt_of_le (by nlinarith) (ho.le_dist_frontier (h.segment_subset_frontier i (left_mem_segment ℝ _ _)))

end RimBlock

open RimBlock

/-- **Below the line of a flat block one is inside** (the second part of `BlockGeometry`, for every small `β`). -/
theorem block_inside : ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β₁ > 0, ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ β, 0 < β → β ≤ β₁ →
    ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (α : ℤ → ℝ) (o : ℝ²) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set ℝ²) →
      (∀ j, Flat α N β j → ∀ z, 1 / 2 ≤ bf v α N η j z 0 → bf v α N η j z 0 ≤ N - 1 / 2 → -(B + 10) ≤ bf v α N η j z 1 → bf v α N η j z 1 ≤ 0 →
        z ∈ interior (convexHull ℝ (A : Set ℝ²))) := by
  intro N B η _ hB hη0 hη
  obtain ⟨κ, hκ0, hκ⟩ := exists_small N hB hη0
  obtain ⟨D₀, hD1, hD2⟩ := exists_diam hκ0
  refine ⟨κ, hκ0, D₀, hD1, fun β hβ0 hβ A k v α o φ h hα ho hφ hD j hf z h1 h2 h3 h4 => ?_⟩
  have hD' := hD1.trans hD
  obtain ⟨s1, s2⟩ := block_sector hα hφ hB hη0 hη hκ0 hκ hβ0 hβ (hD2 _ hD) hf (by norm_num) (by norm_num) h1 h2 h3 h4
  obtain ⟨k1, k2, k3, -⟩ := small_le hB hη hκ0 hκ
  obtain ⟨c1, c2, c3⟩ := chord hα hf (by linarith)
  have hN : (0 : ℝ) ≤ N := by positivity
  -- the three orientations
  have o1 : 0 < ori (bv v N j) (bv v N (j + 1)) z := by
    rw [bf_zero] at h1 h2
    rw [bf_one] at h3 h4
    rw [ori, cross_frame (bd α N j)]
    set x := inner ℝ (z - bv v N j) (e (bd α N j))
    set y := inner ℝ (z - bv v N j) (e (bd α N j + π / 2))
    set X := inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j))
    set Y := inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j + π / 2))
    have p1 : N * β ≤ η / 16 := by
      have := mul_le_mul_of_nonneg_left hβ hN
      linarith
    have p2 : Y * x ≤ η / 16 * N := mul_le_mul (c3.trans p1) (by linarith) (by linarith) (by linarith)
    have hN2 : (0 : ℝ) < N := by linarith
    have p3 : (N : ℝ) * (1 / 2) ≤ X := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hN) c1
      nlinarith
    have p4 : N * (1 / 2) * η ≤ X * y := mul_le_mul p3 (by linarith) hη0.le (by linarith)
    have p5 : 0 < N * η := mul_pos hN2 hη0
    linarith
  have o2 : 0 < ori o (bv v N j) z := by
    rw [ori, show bv v N j = v (((j * N : ℕ) : ℤ) : ZMod k) from rfl, hφ.polar, cross_smul_left]
    exact mul_pos (corner_pos h ho hD' _) (by linarith)
  have o3 : 0 < ori (bv v N (j + 1)) o z := by
    rw [ori_swap, ori, show bv v N (j + 1) = v ((((j + 1) * N : ℕ) : ℤ) : ZMod k) from rfl, hφ.polar, cross_smul_left, ← mul_neg]
    exact mul_pos (corner_pos h ho hD' _) (by linarith)
  have o4 : 0 < ori (bv v N j) (bv v N (j + 1)) o := by
    rw [← ori_sum _ _ _ z]
    linarith
  refine interior_mono (convexHull_min ?_ (convex_convexHull ℝ _)) ((mem_interior_tri o4).2 ⟨o1, o3, o2⟩)
  have hm : ∀ i, v i ∈ convexHull ℝ (A : Set ℝ²) := fun i => subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem i))
  intro w hw
  rcases hw with rfl | rfl | rfl
  · exact hm _
  · exact hm _
  · exact centre_mem ho hD'

end

end Exchange

end E99Hoop
