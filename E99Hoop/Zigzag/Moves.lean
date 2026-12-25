module

public import E99Hoop.Zigzag.Defs
public import E99Hoop.Wall.Slides

@[expose] public section

/-!
# The density of the moves (Lean push HZIG, helper A)

`moves : Moves`: near a tilt `τ₀` that is no coincidence angle, a vector of bounded length brings two unit lattices, of the directions 0 and `τ`, to any two
prescribed places at once, up to `ε`.

* `Mv.near`: every point of the plane is within `7s/8` of the triangular lattice of side `s`, in any direction (round the two coordinates).
* `Mv.small`: the group `G = latVec 0 + latVec τ₀` has nonzero vectors of every small length. If not, take `u ∈ G` with a length below `8/7` of the infimum `m`:
  each `g ∈ G` differs from a vector of the lattice of `u` and `rot (π/3) u` by less than `m`, so `G` is that lattice, and its dual lattice lies in both dual lattices.
  (The near-least vector spares the proof that a least one exists.)
* `moves`: a small `u = p₀ + q₀` and its turn by 60° reach every vector of length at most 4 with bounded coefficients; the bounded part in `latVec τ₀` is turned into `latVec τ`.

Used: `Slides.exists_near`, `norm_rot_sub_le` (`Wall/Slides`).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

noncomputable section

namespace Mv

/-- Every vector is a real combination of `e α` and `e (α + 60°)`. -/
theorem exists_coord (α : ℝ) (w : ℝ²) : ∃ x y : ℝ, w = x • e α + y • e (α + π / 3) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs := Real.sin_sq_add_cos_sq α
  refine ⟨w 0 * (Real.cos α + Real.sin α * (√3 / 3)) + w 1 * (Real.sin α - Real.cos α * (√3 / 3)),
    (2 * √3 / 3) * (w 1 * Real.cos α - w 0 * Real.sin α), ?_⟩
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul]
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(w 0)) * hs + (1 / 3) * (w 1 * Real.cos α - w 0 * Real.sin α) * Real.sin α * h3
  · simp only [PiLp.add_apply, PiLp.smul_apply, e_one_coord, smul_eq_mul]
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(w 1)) * hs - (1 / 3) * (w 1 * Real.cos α - w 0 * Real.sin α) * Real.cos α * h3

/-- Every vector is within `7s/8` of the triangular lattice of side `s` with a row in the direction `e α`. -/
theorem near (α : ℝ) {s : ℝ} (hs : 0 < s) (w : ℝ²) :
    ∃ a b : ℤ, ‖w - s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3))‖ ≤ 7 / 8 * s := by
  obtain ⟨x, y, hw⟩ := exists_coord α (s⁻¹ • w)
  refine ⟨round x, round y, ?_⟩
  have h1 : w - s • ((round x : ℝ) • e α + (round y : ℝ) • e (α + π / 3)) =
      s • ((x - round x) • e α + (y - round y) • e (α + π / 3)) := by
    have h2 : w = s • (x • e α + y • e (α + π / 3)) := by rw [← hw, smul_inv_smul₀ hs.ne']
    rw [h2]
    module
  rw [h1, norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hs.le
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  rw [norm_sq_lat]
  have hx := abs_le.1 (abs_sub_round x)
  have hy := abs_le.1 (abs_sub_round y)
  nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hx.1), mul_nonneg (sub_nonneg.2 hy.2) (sub_nonneg.2 hy.1),
    sq_nonneg ((x - round x) - (y - round y))]

/-- A vector is its length times a unit vector. -/
theorem exists_polar {u : ℝ²} (hu : u ≠ 0) : ∃ α : ℝ, u = ‖u‖ • e α := by
  have h0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  obtain ⟨α, -, h⟩ := exists_e_eq (v := ‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
  exact ⟨α, by rw [← h, smul_inv_smul₀ h0]⟩

theorem rot_mem {θ : ℝ} {v : ℝ²} (hv : v ∈ latVec θ) : rot (π / 3) v ∈ latVec θ := by
  obtain ⟨a, b, rfl⟩ := hv
  rw [← latVec_add_pi_div_three θ]
  exact ⟨a, b, by rw [rot_add, rot_smul, rot_smul, rot_e, rot_e]⟩

theorem rot_mem_latVec {τ₀ : ℝ} (τ : ℝ) {v : ℝ²} (hv : v ∈ latVec τ₀) : rot (τ - τ₀) v ∈ latVec τ := by
  obtain ⟨a, b, rfl⟩ := hv
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_smul, rot_smul, rot_e, rot_e]
  congr 3 <;> ring

/-- The integer combination of `u = p + q` and its turn by 60°, split into its two parts. -/
theorem comb_split {s α : ℝ} {p q : ℝ²} (h : p + q = s • e α) (a b : ℤ) :
    s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) = (a • p + b • rot (π / 3) p) + (a • q + b • rot (π / 3) q) := by
  have h1 : rot (π / 3) p + rot (π / 3) q = s • e (α + π / 3) := by rw [← rot_add, h, rot_smul, rot_e]
  have h2 : s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) = (a : ℝ) • (p + q) + (b : ℝ) • (rot (π / 3) p + rot (π / 3) q) := by
    rw [h, h1]
    module
  rw [h2, ← Int.cast_smul_eq_zsmul ℝ a p, ← Int.cast_smul_eq_zsmul ℝ a q, ← Int.cast_smul_eq_zsmul ℝ b, ← Int.cast_smul_eq_zsmul ℝ b]
  module

theorem comb_mem {θ : ℝ} {p : ℝ²} (hp : p ∈ latVec θ) (a b : ℤ) : a • p + b • rot (π / 3) p ∈ latVec θ :=
  add_mem (zsmul_mem hp a) (zsmul_mem (rot_mem hp) b)

/-- **The two lattices together have nonzero vectors of every small length**, if `τ₀` is no coincidence angle. -/
theorem small {τ₀ : ℝ} (hτ : NoCoincidence τ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ latVec 0, ∃ q ∈ latVec τ₀, p + q ≠ 0 ∧ ‖p + q‖ < ε := by
  by_contra hcon
  push Not at hcon
  set N : Set ℝ := {r | ∃ p ∈ latVec 0, ∃ q ∈ latVec τ₀, p + q ≠ 0 ∧ ‖p + q‖ = r} with hN
  have hne : N.Nonempty := ⟨_, e 0, Slides.e_mem 0, 0, zero_mem _, by rw [add_zero]; exact Slides.e_ne_zero 0, rfl⟩
  have hbd : BddBelow N := ⟨ε, by
    rintro _ ⟨p, hp, q, hq, h0, rfl⟩
    exact hcon p hp q hq h0⟩
  have hm : ε ≤ sInf N := le_csInf hne (by
    rintro _ ⟨p, hp, q, hq, h0, rfl⟩
    exact hcon p hp q hq h0)
  obtain ⟨_, ⟨p, hp, q, hq, h0, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf N < 8 / 7 * sInf N by linarith)
  have hs : 0 < ‖p + q‖ := norm_pos_iff.2 h0
  obtain ⟨α, hα⟩ := exists_polar h0
  set s := ‖p + q‖ with hsdef
  -- every vector of the group is in the lattice of `u` and its turn
  have key : ∀ p' ∈ latVec 0, ∀ q' ∈ latVec τ₀, ∃ a b : ℤ, p' + q' = s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) := by
    intro p' hp' q' hq'
    obtain ⟨a, b, hab⟩ := near α hs (p' + q')
    refine ⟨a, b, ?_⟩
    by_contra hne'
    have h1 : (p' + q') - s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) =
        (p' - (a • p + b • rot (π / 3) p)) + (q' - (a • q + b • rot (π / 3) q)) := by
      rw [comb_split hα]
      abel
    have h2 := sub_ne_zero.2 hne'
    rw [h1] at hab h2
    have h3 := csInf_le hbd ⟨_, sub_mem hp' (comb_mem hp a b), _, sub_mem hq' (comb_mem hq a b), h2, rfl⟩
    linarith
  -- a vector of the dual lattice
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  set k : ℝ² := (s⁻¹ * (2 * √3 / 3)) • J (e α) with hk
  have k0 : inner ℝ k (e α) = 0 := by rw [hk, real_inner_smul_left, inner_J_left, cross_self, mul_zero]
  have k1 : inner ℝ k (s • e (α + π / 3)) = 1 := by
    rw [hk, real_inner_smul_left, real_inner_smul_right, inner_J_left, cross_basis]
    field_simp
    linarith
  have kint : ∀ a b : ℤ, inner ℝ k (s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3))) = b := by
    intro a b
    have h5 : s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3)) = (s * a) • e α + (b : ℝ) • (s • e (α + π / 3)) := by module
    rw [h5, inner_add_right, real_inner_smul_right, real_inner_smul_right, k0, k1, mul_zero, zero_add, mul_one]
  have hk0 : k = 0 := by
    refine hτ k (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨a, b, hab⟩ := key v hv 0 (zero_mem _)
      exact ⟨b, by rw [← kint a b, ← hab, add_zero]⟩
    · obtain ⟨a, b, hab⟩ := key 0 (zero_mem _) v hv
      exact ⟨b, by rw [← kint a b, ← hab, zero_add]⟩
  rw [hk0, inner_zero_left] at k1
  exact zero_ne_one k1

/-- The coefficients of a lattice vector are at most twice its length. -/
theorem abs_coord_le {α x y K : ℝ} (hK : 0 ≤ K) (h : ‖x • e α + y • e (α + π / 3)‖ ≤ K) : |x| ≤ 2 * K ∧ |y| ≤ 2 * K := by
  have h1 : x ^ 2 + x * y + y ^ 2 ≤ K ^ 2 := by
    rw [← norm_sq_lat α]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  constructor
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (x + 2 * y), sq_nonneg K]
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (2 * x + y), sq_nonneg K]

theorem norm_comb_le {a b : ℤ} {K : ℝ} (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K) (p : ℝ²) :
    ‖a • p + b • rot (π / 3) p‖ ≤ 2 * K * ‖p‖ := by
  rw [← Int.cast_smul_eq_zsmul ℝ a, ← Int.cast_smul_eq_zsmul ℝ b]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_rot, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg p), mul_le_mul_of_nonneg_right hb (norm_nonneg p)]

/-- Every vector of length at most 4 is within `ε` of a sum of two lattice vectors of bounded length. -/
theorem reach {τ₀ : ℝ} (hτ : NoCoincidence τ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ w : ℝ², ‖w‖ ≤ 4 → ∃ p ∈ latVec 0, ∃ q ∈ latVec τ₀, ‖p‖ ≤ Q ∧ ‖q‖ ≤ Q ∧ ‖w - (p + q)‖ ≤ ε := by
  obtain ⟨p₀, hp₀, q₀, hq₀, h0, hlt⟩ := small hτ hε
  have hs : 0 < ‖p₀ + q₀‖ := norm_pos_iff.2 h0
  obtain ⟨α, hα⟩ := exists_polar h0
  set s := ‖p₀ + q₀‖ with hsdef
  set K : ℝ := (4 + s) / s with hK
  have hK0 : 0 ≤ K := by positivity
  have hm : 0 ≤ 2 * (2 * K) := by positivity
  refine ⟨2 * (2 * K) * (‖p₀‖ + ‖q₀‖), by positivity, fun w hw => ?_⟩
  obtain ⟨a, b, hab⟩ := near α hs w
  have h1 : ‖(a : ℝ) • e α + (b : ℝ) • e (α + π / 3)‖ ≤ K := by
    rw [hK, le_div_iff₀ hs]
    have h2 : ‖s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3))‖ ≤ 4 + s := by
      have h3 := norm_sub_norm_le (s • ((a : ℝ) • e α + (b : ℝ) • e (α + π / 3))) w
      rw [norm_sub_rev] at h3
      linarith
    rwa [norm_smul, Real.norm_of_nonneg hs.le, mul_comm] at h2
  obtain ⟨ha, hb⟩ := abs_coord_le hK0 h1
  refine ⟨_, comb_mem hp₀ a b, _, comb_mem hq₀ a b, (norm_comb_le ha hb p₀).trans ?_, (norm_comb_le ha hb q₀).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg q₀]) hm
  · exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg p₀]) hm
  · rw [← comb_split hα]
    linarith

end Mv

/-- **The density of the moves**: near a tilt `τ₀` that is no coincidence angle, a vector of bounded length brings two unit lattices, of the directions 0 and `τ`, to
any two prescribed places at once, up to `ε`. -/
theorem moves : Moves := by
  intro τ₀ hτ ε hε
  obtain ⟨Q, hQ, h⟩ := Mv.reach hτ (half_pos hε)
  refine ⟨2 + Q, by linarith, ε / 2 / (Q + 1), by positivity, fun τ hr x y => ?_⟩
  obtain ⟨l, hl, hx⟩ := Slides.exists_near 0 x
  obtain ⟨l', hl', hy⟩ := Slides.exists_near τ y
  obtain ⟨p, hp, q, hq, hpQ, hqQ, hw⟩ := h ((y + l') - (x + l)) ((norm_sub_le _ _).trans (by linarith))
  refine ⟨x + l + p, (norm_add_le _ _).trans (by linarith), ⟨l + p, add_mem hl hp, ?_⟩,
    l' - rot (τ - τ₀) q, sub_mem hl' (Mv.rot_mem_latVec τ hq), ?_⟩
  · rw [show x + l + p - x - (l + p) = 0 by abel, norm_zero]
    exact hε.le
  · have h1 : x + l + p - y - (l' - rot (τ - τ₀) q) = (rot (τ - τ₀) q - q) - ((y + l') - (x + l) - (p + q)) := by abel
    have h2 : ‖rot (τ - τ₀) q - q‖ ≤ ε / 2 := by
      refine (norm_rot_sub_le _ _).trans ?_
      calc |τ - τ₀| * ‖q‖ ≤ ε / 2 / (Q + 1) * (Q + 1) := mul_le_mul hr (by linarith) (norm_nonneg _) (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    linarith

end

end Zigzag

end E99Hoop
