module

public import E99Hoop.Corner.Statements

@[expose] public section

/-!
# E99Hoop, Proposition 1.31, piece GLUE: the frame of a block and the kept points (Lean push HCORNER)

`pt v φ i c` is the new point with coordinates `c = (ξ, y)` in the frame of side number `i` of the cell: `ξ` along the side from `v i`, `y` outwards.

* `norm_sq_frame`: the square of the length in the frame of a direction.
* `foot`: inside a block the corners are near the places `j` on the line of the first side.
* `kept_height`: every point of the hull of the cell has height at most 0 over a side.
* `kept_sep`: a new point has distance at least 1 from every kept point.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition)

namespace E99Hoop.Corner.Glue

open E99Hoop.SecOne E99Hoop.Close

noncomputable section

/-- The point with coordinates `c` in the frame of side number `i`. -/
def pt (v : ℕ → ℝ²) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) : ℝ² := v i + c.1 • J (e (φ i)) + c.2 • e (φ i)

theorem norm_sq_frame (α : ℝ) (w : ℝ²) : ‖w‖ ^ 2 = (inner ℝ (J (e α)) w) ^ 2 + (inner ℝ (e α) w) ^ 2 := by
  rw [norm_sq_eq, inner_eq, inner_eq]
  simp only [J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  linear_combination (-(w 0 ^ 2) - w 1 ^ 2) * Real.sin_sq_add_cos_sq α

theorem inner_e_J (α β : ℝ) : inner ℝ (e α) (J (e β)) = Real.sin (α - β) := by
  rw [inner_eq, Real.sin_sub]
  simp only [J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  ring

theorem inner_J_e (α β : ℝ) : inner ℝ (J (e α)) (e β) = Real.sin (β - α) := by
  rw [inner_eq, Real.sin_sub]
  simp only [J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  ring

theorem inner_J_J_e (α β : ℝ) : inner ℝ (J (e α)) (J (e β)) = Real.cos (β - α) := by
  rw [inner_J_J, inner_e_e, ← Real.cos_neg]
  congr 1
  ring

theorem norm_Je (α : ℝ) : ‖J (e α)‖ = 1 := by rw [norm_J, norm_e]

theorem norm_e_sub_le (α β : ℝ) : ‖e α - e β‖ ≤ |α - β| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sub_sq_real, norm_e, norm_e, inner_e_e]
  have := Real.one_sub_sq_div_two_le_cos (x := α - β)
  linarith

theorem inner_J_pt (v : ℕ → ℝ²) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) : inner ℝ (J (e (φ i))) (pt v φ i c - v i) = c.1 := by
  have h : pt v φ i c - v i = c.1 • J (e (φ i)) + c.2 • e (φ i) := by unfold pt; abel
  rw [h, inner_add_right, inner_smul_right, inner_smul_right, inner_J_J_e, inner_J_e]
  simp

theorem inner_e_pt (v : ℕ → ℝ²) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) : inner ℝ (e (φ i)) (pt v φ i c - v i) = c.2 := by
  have h : pt v φ i c - v i = c.1 • J (e (φ i)) + c.2 • e (φ i) := by unfold pt; abel
  rw [h, inner_add_right, inner_smul_right, inner_smul_right, inner_e_J, inner_e_e]
  simp

/-- The squared distance of a new point from any point, in the frame of the block. -/
theorem dist_pt_sq (v : ℕ → ℝ²) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) (z : ℝ²) :
    dist (pt v φ i c) z ^ 2 = (c.1 - inner ℝ (J (e (φ i))) (z - v i)) ^ 2 + (c.2 - inner ℝ (e (φ i)) (z - v i)) ^ 2 := by
  have h : pt v φ i c - z = (pt v φ i c - v i) - (z - v i) := by abel
  rw [dist_eq_norm, norm_sq_frame (φ i), h, inner_sub_right _ (pt v φ i c - v i), inner_sub_right _ (pt v φ i c - v i), inner_J_pt, inner_e_pt]

theorem dist_pt_pt_sq (v : ℕ → ℝ²) (φ : ℕ → ℝ) (i : ℕ) (c c' : ℝ × ℝ) :
    dist (pt v φ i c) (pt v φ i c') ^ 2 = (c.1 - c'.1) ^ 2 + (c.2 - c'.2) ^ 2 := by
  rw [dist_pt_sq, inner_J_pt, inner_e_pt]

theorem norm_pt_sub_le (v : ℕ → ℝ²) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) : ‖pt v φ i c - v i‖ ≤ |c.1| + |c.2| := by
  have h : pt v φ i c - v i = c.1 • J (e (φ i)) + c.2 • e (φ i) := by unfold pt; abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_Je, norm_e, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

variable {X : Finset ℝ²} {o : ℝ²} {R ε : ℝ} {v : ℕ → ℝ²} {φ : ℕ → ℝ}

/-- The turn of the normal over at most `B` sides. -/
theorem turn_le (w : Walk X o R ε v φ) (hR : 0 < R) {B k : ℕ} (hk : k ≤ B) (hB : B ≤ X.card) (i : ℕ) :
    |φ (i + k) - φ i| ≤ B / R + ε := by
  have h1 := w.lin i (i + k) (by omega) (by omega)
  have h2 : (((i + k : ℕ) : ℝ) - i) / R ≤ B / R := by
    apply div_le_div_of_nonneg_right _ hR.le
    push_cast
    have : (k : ℝ) ≤ B := by exact_mod_cast hk
    linarith
  have h3 := (abs_le.1 h1).2
  rw [abs_of_nonneg (sub_nonneg.2 (w.mono (by omega)))]
  linarith

/-- Inside a block the corners are near the places `j` on the line of the first side. -/
theorem foot (w : Walk X o R ε v φ) (hR : 0 < R) {B : ℕ} (hB : B ≤ X.card) (i : ℕ) :
    ∀ j ≤ B, ‖v (i + j) - v i - (j : ℝ) • J (e (φ i))‖ ≤ j * (B / R + ε) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := w.dir (i + j)
    have h3 : v (i + (j + 1)) - v i - ((j + 1 : ℕ) : ℝ) • J (e (φ i)) =
        (v (i + j) - v i - (j : ℝ) • J (e (φ i))) + J (e (φ (i + j)) - e (φ i)) := by
      rw [J_sub, ← h2, ← add_assoc]
      push_cast
      module
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖J (e (φ (i + j)) - e (φ i))‖ ≤ B / R + ε := by
      rw [norm_J]
      exact (norm_e_sub_le _ _).trans (turn_le w hR (by omega) hB i)
    push_cast
    linarith

theorem foot' (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {B : ℕ} (hB : B ≤ X.card) {σ : ℝ} (hσ : B * (B / R + ε) ≤ σ) (i : ℕ)
    {j : ℕ} (hj : j ≤ B) : ‖v (i + j) - v i - (j : ℝ) • J (e (φ i))‖ ≤ σ := by
  refine (foot w hR hB i j hj).trans (le_trans ?_ hσ)
  have : (j : ℝ) ≤ B := by exact_mod_cast hj
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem kept_height (w : Walk X o R ε v φ) {z : ℝ²} (hz : z ∈ convexHull ℝ (X : Set ℝ²)) (i : ℕ) : inner ℝ (e (φ i)) (z - v i) ≤ 0 := by
  have h := cross_nonneg_of_mem_hull (w.side i) hz
  rw [w.dir i] at h
  rw [inner_eq]
  simp only [cross, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord] at h ⊢
  linarith

theorem v_mem (w : Walk X o R ε v φ) (i : ℕ) : v i ∈ X := (w.side i).1

/-- **A new point and a kept point are at distance at least 1.** -/
theorem kept_sep (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {A : Finset ℝ²} (hXA : X ⊆ A) (hA : Sep (A : Set ℝ²)) {B : ℕ} (hB : B ≤ X.card)
    {σ ρ : ℝ} (hσ : B * (B / R + ε) ≤ σ) (hσ1 : σ ≤ 1 / 20) (hσρ : σ ≤ ρ) (hρ : 0 < ρ) (i : ℕ) {z : ℝ²} (hzA : z ∈ A)
    (hz : z ∈ convexHull ℝ (X : Set ℝ²)) {c : ℝ × ℝ} (h3 : 3 ≤ c.1) (hB3 : c.1 ≤ B - 3) (hy : √3 / 2 + ρ ≤ c.2)
    (hc : 1 + ρ ≤ c.2 ∨ ∃ k : ℤ, c.1 = k + 1 / 2) : 1 ≤ dist (pt v φ i c) z := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hd : dist (pt v φ i c) z ^ 2 < 1 := by
    have := dist_nonneg (x := pt v φ i c) (y := z)
    nlinarith
  rw [dist_pt_sq] at hd
  have hy' := kept_height w hz i
  have hcor : ∀ j ≤ B, z ≠ v (i + j) →
      (1 - σ) ^ 2 ≤ (inner ℝ (J (e (φ i))) (z - v i) - j) ^ 2 + (inner ℝ (e (φ i)) (z - v i)) ^ 2 := by
    intro j hj hne
    have h1 := hA z hzA _ (hXA (v_mem w (i + j))) hne
    have h2 := foot' w hR hε hB hσ i hj
    have h4 : ‖z - v (i + j)‖ ≤ ‖z - v i - (j : ℝ) • J (e (φ i))‖ + ‖v (i + j) - v i - (j : ℝ) • J (e (φ i))‖ := by
      have : z - v (i + j) = (z - v i - (j : ℝ) • J (e (φ i))) - (v (i + j) - v i - (j : ℝ) • J (e (φ i))) := by abel
      rw [this]
      exact norm_sub_le _ _
    rw [dist_eq_norm] at h1
    have h5 : 1 - σ ≤ ‖z - v i - (j : ℝ) • J (e (φ i))‖ := by linarith
    have h6 : ‖z - v i - (j : ℝ) • J (e (φ i))‖ ^ 2 =
        (inner ℝ (J (e (φ i))) (z - v i) - j) ^ 2 + (inner ℝ (e (φ i)) (z - v i)) ^ 2 := by
      rw [norm_sq_frame (φ i), inner_sub_right, inner_sub_right (e (φ i)), inner_smul_right, inner_smul_right, inner_J_J_e, inner_e_J]
      simp
    rw [← h6]
    exact pow_le_pow_left₀ (by linarith) h5 2
  have hcor' : ∀ j ≤ B, z = v (i + j) → |inner ℝ (J (e (φ i))) (z - v i) - j| ≤ σ := by
    intro j hj hzj
    have h2 := foot' w hR hε hB hσ i hj
    rw [← hzj] at h2
    have h6 : inner ℝ (J (e (φ i))) (z - v i) - j = inner ℝ (J (e (φ i))) (z - v i - (j : ℝ) • J (e (φ i))) := by
      rw [inner_sub_right _ (z - v i), inner_smul_right, inner_J_J_e]
      simp
    rw [h6]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_Je, one_mul]
    exact h2
  generalize inner ℝ (J (e (φ i))) (z - v i) = ξ at hd hcor hcor'
  generalize inner ℝ (e (φ i)) (z - v i) = y at hd hcor hy'
  have hs3 : (1.7 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h10 : |c.1 - ξ| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sq_nonneg (c.2 - y)]
  have h11 : c.2 - y < 1 := by nlinarith [sq_nonneg (c.1 - ξ)]
  obtain ⟨h12, h13⟩ := abs_lt.1 h10
  have hξ : 0 ≤ ξ := by linarith
  have hj1 := Nat.floor_le hξ
  have hj2 := Nat.lt_floor_add_one ξ
  have hjB : ⌊ξ⌋₊ + 1 ≤ B := by
    have : ((⌊ξ⌋₊ + 1 : ℕ) : ℝ) ≤ B := by push_cast; linarith
    exact_mod_cast this
  have hfin : ∀ j ≤ B, z = v (i + j) → False := by
    intro j hj hzj
    have h1 := hcor' j hj hzj
    rcases hc with hc | ⟨k, hk⟩
    · linarith
    · have h2 : 1 / 2 ≤ |c.1 - j| := by
        rw [hk]
        rcases le_or_gt (j : ℤ) k with h | h
        · have : (j : ℝ) ≤ k := by exact_mod_cast h
          exact le_trans (by linarith) (le_abs_self _)
        · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
          exact le_trans (by linarith) (neg_le_abs _)
      have h4 : 1 / 2 - σ ≤ |c.1 - ξ| := by
        have : |c.1 - j| ≤ |c.1 - ξ| + |ξ - j| := abs_sub_le _ _ _
        linarith
      have h5 : (1 / 2 - σ) ^ 2 ≤ (c.1 - ξ) ^ 2 := by
        rw [← sq_abs (c.1 - ξ)]
        exact pow_le_pow_left₀ (by linarith) h4 2
      have h6 : (√3 / 2 + ρ) ^ 2 ≤ (c.2 - y) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h7 : 1 * ρ ≤ √3 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      have h8 : (1 / 2 - σ) ^ 2 = 1 / 4 - σ + σ ^ 2 := by ring
      have h9 : (√3 / 2 + ρ) ^ 2 = 3 / 4 + √3 * ρ + ρ ^ 2 := by linear_combination hs3' / 4
      linarith [sq_nonneg σ, pow_pos hρ 2]
  have hy2 : y ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← neg_sq y]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hσ2 : (19 / 20 : ℝ) ^ 2 ≤ (1 - σ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rcases le_or_gt (ξ - ⌊ξ⌋₊) (1 / 2) with h | h
  · have h1 := hcor ⌊ξ⌋₊ (by omega) (fun h => hfin _ (by omega) h)
    have h2 : (ξ - ⌊ξ⌋₊) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    linarith
  · have h1 := hcor (⌊ξ⌋₊ + 1) hjB (fun h => hfin _ hjB h)
    push_cast at h1
    have h2 : (⌊ξ⌋₊ + 1 - ξ) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : (ξ - (⌊ξ⌋₊ + 1)) ^ 2 = (⌊ξ⌋₊ + 1 - ξ) ^ 2 := by ring
    linarith

end

end E99Hoop.Corner.Glue
