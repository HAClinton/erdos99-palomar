module

public import E99Hoop.SecOne.Sides

@[expose] public section

/-!
# E99Hoop, Section 1.3.3: nearly round convex polygons (Lean push HSECA, helper ROUND)

The text's (1.17) and (1.18), with explicit constants, for one polygon. `NearRound X o R δ`: the convex polygon with
corner set `X` contains the disk of radius `R - δ` about `o` and lies in the disk of radius `R + δ`, and `100 δ ≤ R`.
For a side `a → b` (all of `X` on its left) put `sideDir a b = ‖b - a‖⁻¹ • (b - a)`; the outer unit normal is
`-J (sideDir a b)`.

* `NearRound.le_inner_normal`, `NearRound.le_dist`, `NearRound.dist_le`: for `x` on the side,
  `R - δ ≤ ⟪x - o, -J u⟫`, `R - δ ≤ dist x o ≤ R + δ`.
* `NearRound.norm_sub_normal_le` (1.17): `‖x - o - R • (-J u)‖ ≤ 21/10 * √(δ * R)`.
* `NearRound.norm_dir_sub_le` (1.17): `‖u - J (‖x - o‖⁻¹ • (x - o))‖ ≤ 2 * √(δ / R)`.
* `NearRound.abs_inner_dir_le`: `|⟪x - o, u⟫| ≤ 2 * √(δ * R)`.
* `NearRound.side_length_le`: every side has `dist a b ≤ 4 * √(δ * R)`.
* `NearRound.le_cross`, `NearRound.cross_pos`: `(R - δ) * dist a b ≤ cross (a - o) (b - o)`, and this is `> 0`.
* `NearRound.abs_dist_sub_dist_le` (1.18): `|dist b o - dist a o| ≤ 21/10 * √(δ / R) * dist a b`.
-/

open scoped EuclideanGeometry
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc)

namespace E99Hoop.SecOne

/-- The polygon with corners X lies between the disks of radii R - δ and R + δ about o. -/
structure NearRound (X : Finset ℝ²) (o : ℝ²) (R δ : ℝ) : Prop where
  conv : InConvexPosition X
  three : 3 ≤ X.card
  nonneg : 0 ≤ δ
  small : 100 * δ ≤ R
  pos : 0 < R
  protected inner : Metric.closedBall o (R - δ) ⊆ convexHull ℝ (X : Set ℝ²)
  outer : ∀ x ∈ X, dist x o ≤ R + δ

/-- The unit direction of the side `a → b`. -/
noncomputable def sideDir (a b : ℝ²) : ℝ² := ‖b - a‖⁻¹ • (b - a)

theorem norm_sideDir {a b : ℝ²} (h : a ≠ b) : ‖sideDir a b‖ = 1 := by
  unfold sideDir
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))

theorem dist_smul_sideDir {a b : ℝ²} (h : a ≠ b) : dist a b • sideDir a b = b - a := by
  unfold sideDir
  rw [dist_comm, dist_eq_norm, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)), one_smul]

theorem inner_neg_J (v u : ℝ²) : inner ℝ v (-J u) = cross v u := by
  simp only [inner_eq, PiLp.neg_apply, J_zero_coord, J_one_coord, cross]
  ring

/-- A unit vector `u` splits a vector: `|v|² = ⟨v, -J u⟩² + ⟨v, u⟩²`. -/
theorem norm_sq_split (v : ℝ²) {u : ℝ²} (hu : ‖u‖ = 1) :
    ‖v‖ ^ 2 = (inner ℝ v (-J u)) ^ 2 + (inner ℝ v u) ^ 2 := by
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  rw [inner_neg_J, norm_sq_eq, inner_eq, cross]
  linear_combination (-(v 0 ^ 2) - v 1 ^ 2) * h

/-- All of the polygon is on the left of a side. -/
theorem cross_nonneg_of_mem_hull {X : Finset ℝ²} {a b p : ℝ²} (hs : IsSide X a b)
    (hp : p ∈ convexHull ℝ (X : Set ℝ²)) : 0 ≤ cross (b - a) (p - a) := by
  have hconv : Convex ℝ {q : ℝ² | 0 ≤ cross (b - a) (q - a)} := by
    intro q hq r hr s t hs' ht hst
    have hq' : 0 ≤ cross (b - a) (q - a) := hq
    have hr' : 0 ≤ cross (b - a) (r - a) := hr
    have : cross (b - a) (s • q + t • r - a) =
        s * cross (b - a) (q - a) + t * cross (b - a) (r - a) := by
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hst
    show 0 ≤ cross (b - a) (s • q + t • r - a)
    rw [this]
    positivity
  exact convexHull_min (fun c hc => hs.2.2.2 c hc) hconv hp

namespace NearRound

variable {X : Finset ℝ²} {o : ℝ²} {R δ : ℝ}

theorem sub_pos (h : NearRound X o R δ) : 0 < R - δ := by
  linarith [h.small, h.pos, h.nonneg]

/-- The hull is inside the outer disk. -/
theorem dist_le_of_mem_hull (h : NearRound X o R δ) {x : ℝ²} (hx : x ∈ convexHull ℝ (X : Set ℝ²)) :
    dist x o ≤ R + δ :=
  convexHull_min (fun y hy => Metric.mem_closedBall.2 (h.outer y hy)) (convex_closedBall o (R + δ)) hx

theorem segment_subset {a b x : ℝ²} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    x ∈ convexHull ℝ (X : Set ℝ²) :=
  (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hs.1) (subset_convexHull ℝ _ hs.2.1) hx

/-- `⟨x - o, -J u⟩` is the same number at all points of the side line. -/
theorem inner_normal_eq {a b x : ℝ²} (hx : x ∈ segment ℝ a b) :
    inner ℝ (x - o) (-J (sideDir a b)) = inner ℝ (a - o) (-J (sideDir a b)) := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, -, rfl⟩ := hx
  simp only [inner_neg_J, sideDir, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The side line has distance at least `R - δ` from `o`, on the outer side. -/
theorem le_inner_normal (h : NearRound X o R δ) {a b x : ℝ²} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    R - δ ≤ inner ℝ (x - o) (-J (sideDir a b)) := by
  rw [inner_normal_eq hx]
  have hu := norm_sideDir hs.2.2.1
  have hd : 0 < dist a b := dist_pos.2 hs.2.2.1
  have hp : o + (R - δ) • (-J (sideDir a b)) ∈ convexHull ℝ (X : Set ℝ²) := by
    apply h.inner
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, norm_J, hu,
      mul_one, Real.norm_eq_abs, abs_of_pos h.sub_pos]
  have hc := cross_nonneg_of_mem_hull hs hp
  rw [← dist_smul_sideDir hs.2.2.1, cross_smul_left] at hc
  have hc' := nonneg_of_mul_nonneg_right hc hd
  have hn : (sideDir a b) 0 ^ 2 + (sideDir a b) 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  have key : cross (sideDir a b) (o + (R - δ) • (-J (sideDir a b)) - a) =
      inner ℝ (a - o) (-J (sideDir a b)) - (R - δ) := by
    simp only [inner_neg_J, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      J_zero_coord, J_one_coord, smul_eq_mul]
    linear_combination (-(R - δ)) * hn
  linarith

theorem le_dist (h : NearRound X o R δ) {a b x : ℝ²} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    R - δ ≤ dist x o := by
  have h1 := h.le_inner_normal hs hx
  have h2 := real_inner_le_norm (x - o) (-J (sideDir a b))
  rw [norm_neg, norm_J, norm_sideDir hs.2.2.1, mul_one, ← dist_eq_norm] at h2
  linarith

theorem dist_le (h : NearRound X o R δ) {a b x : ℝ²} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    dist x o ≤ R + δ := h.dist_le_of_mem_hull (segment_subset hs hx)

/-- Every corner has distance at least `R - δ` from `o`. -/
theorem le_dist_corner (h : NearRound X o R δ) {a : ℝ²} (ha : a ∈ X) : R - δ ≤ dist a o :=
  h.le_dist (isSide_polySucc h.conv h.three ha) (left_mem_segment ℝ _ _)

theorem dist_corner_pos (h : NearRound X o R δ) {a : ℝ²} (ha : a ∈ X) : 0 < dist a o :=
  h.sub_pos.trans_le (h.le_dist_corner ha)

/-- (1.17): on a side, `x - o` is `R` times the outer normal up to `21/10 √(δ R)`. -/
theorem norm_sub_normal_le (h : NearRound X o R δ) {a b x : ℝ²} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    ‖x - o - R • (-J (sideDir a b))‖ ≤ 21 / 10 * √(δ * R) := by
  have h1 := h.le_inner_normal hs hx
  have h2 := h.dist_le hs hx
  have hδ := h.nonneg
  have hR := h.pos
  have hsm := h.small
  have hsq : ‖x - o - R • (-J (sideDir a b))‖ ^ 2 ≤ (21 / 10 * √(δ * R)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, inner_smul_right, norm_smul, norm_neg, norm_J,
      norm_sideDir hs.2.2.1, mul_one, Real.norm_eq_abs, sq_abs, ← dist_eq_norm]
    have h3 : dist x o ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
    have h4 : R * (R - δ) ≤ R * inner ℝ (x - o) (-J (sideDir a b)) := mul_le_mul_of_nonneg_left h1 hR.le
    nlinarith [mul_le_mul_of_nonneg_left hsm hδ, mul_nonneg hδ hR.le]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The part of `x - o` along the side is at most `2 √(δ R)`. -/
theorem abs_inner_dir_le (h : NearRound X o R δ) {a b x : ℝ²} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    |inner ℝ (x - o) (sideDir a b)| ≤ 2 * √(δ * R) := by
  have h1 := h.le_inner_normal hs hx
  have h2 := h.dist_le hs hx
  have hsp := norm_sq_split (x - o) (norm_sideDir hs.2.2.1)
  rw [← dist_eq_norm] at hsp
  have h3 : dist x o ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  have h4 := pow_le_pow_left₀ h.sub_pos.le h1 2
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg h.nonneg h.pos.le)]
  nlinarith

/-- (1.17): the direction of a side is `J` of the direction of any of its points, up to `2 √(δ / R)`. -/
theorem norm_dir_sub_le (h : NearRound X o R δ) {a b x : ℝ²} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    ‖sideDir a b - J (‖x - o‖⁻¹ • (x - o))‖ ≤ 2 * √(δ / R) := by
  have h1 := h.le_inner_normal hs hx
  have h2 := h.dist_le hs hx
  have h0 := h.le_dist hs hx
  have hδ := h.nonneg
  have hR := h.pos
  have hpos : 0 < ‖x - o‖ := by rw [← dist_eq_norm]; exact h.sub_pos.trans_le h0
  rw [dist_eq_norm] at h2
  have hin : inner ℝ (sideDir a b) (J (‖x - o‖⁻¹ • (x - o))) =
      ‖x - o‖⁻¹ * inner ℝ (x - o) (-J (sideDir a b)) := by
    rw [J_smul, inner_smul_right, real_inner_comm, inner_J_left, inner_neg_J]
  have hsq : ‖sideDir a b - J (‖x - o‖⁻¹ • (x - o))‖ ^ 2 ≤ (2 * √(δ / R)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, hin, norm_J, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hpos.ne', norm_sideDir hs.2.2.1]
    have h5 : (R - δ) / (R + δ) ≤ ‖x - o‖⁻¹ * inner ℝ (x - o) (-J (sideDir a b)) := by
      rw [← div_eq_inv_mul]
      exact div_le_div₀ (h.sub_pos.le.trans h1) h1 hpos h2
    have h6 : 1 - 2 * (δ / R) ≤ (R - δ) / (R + δ) := by
      rw [le_div_iff₀ (by positivity)]
      have h7 : δ / R * R = δ := div_mul_cancel₀ _ hR.ne'
      have h8 : 0 ≤ δ / R * δ := by positivity
      nlinarith
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

theorem inner_dir_sub {a b : ℝ²} (hab : a ≠ b) :
    inner ℝ (b - o) (sideDir a b) - inner ℝ (a - o) (sideDir a b) = dist a b := by
  rw [← inner_sub_left, sub_sub_sub_cancel_right, ← dist_smul_sideDir hab, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_sideDir hab]
  ring

/-- Every side is short: at most `4 √(δ R)`. -/
theorem side_length_le (h : NearRound X o R δ) {a b : ℝ²} (hs : IsSide X a b) :
    dist a b ≤ 4 * √(δ * R) := by
  have h1 := abs_le.1 (h.abs_inner_dir_le hs (left_mem_segment ℝ a b))
  have h2 := abs_le.1 (h.abs_inner_dir_le hs (right_mem_segment ℝ a b))
  have h3 := inner_dir_sub (o := o) hs.2.2.1
  linarith [h1.1, h2.2]

/-- The signed area over a side, seen from `o`, is the length times the distance of the side line. -/
theorem cross_eq {a b : ℝ²} (hab : a ≠ b) :
    cross (a - o) (b - o) = dist a b * inner ℝ (a - o) (-J (sideDir a b)) := by
  rw [inner_neg_J, ← cross_smul_right, dist_smul_sideDir hab]
  simp only [cross, PiLp.sub_apply]
  ring

theorem le_cross (h : NearRound X o R δ) {a b : ℝ²} (hs : IsSide X a b) :
    (R - δ) * dist a b ≤ cross (a - o) (b - o) := by
  rw [cross_eq hs.2.2.1, mul_comm]
  exact mul_le_mul_of_nonneg_left (h.le_inner_normal hs (left_mem_segment ℝ a b)) dist_nonneg

theorem cross_pos (h : NearRound X o R δ) {a b : ℝ²} (hs : IsSide X a b) :
    0 < cross (a - o) (b - o) :=
  (mul_pos h.sub_pos (dist_pos.2 hs.2.2.1)).trans_le (h.le_cross hs)

/-- (1.18): along a side the distance from `o` changes by at most `21/10 √(δ / R)` per length. -/
theorem abs_dist_sub_dist_le (h : NearRound X o R δ) {a b : ℝ²} (hs : IsSide X a b) :
    |dist b o - dist a o| ≤ 21 / 10 * √(δ / R) * dist a b := by
  have hR := h.pos
  have hδ := h.nonneg
  have ha := h.le_dist hs (left_mem_segment ℝ a b)
  have hb := h.le_dist hs (right_mem_segment ℝ a b)
  have h1 := h.abs_inner_dir_le hs (left_mem_segment ℝ a b)
  have h2 := h.abs_inner_dir_le hs (right_mem_segment ℝ a b)
  have hu := norm_sideDir hs.2.2.1
  have sa := norm_sq_split (a - o) hu
  have sb := norm_sq_split (b - o) hu
  rw [← dist_eq_norm] at sa sb
  rw [inner_normal_eq (right_mem_segment ℝ a b)] at sb
  have h3 := inner_dir_sub (o := o) hs.2.2.1
  set A := inner ℝ (a - o) (sideDir a b)
  set B := inner ℝ (b - o) (sideDir a b)
  have hsum : |B + A| ≤ 4 * √(δ * R) := (abs_add_le _ _).trans (by linarith)
  have hsq : √(δ * R) = √(δ / R) * R := by
    rw [show δ * R = δ / R * R ^ 2 by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
  have hprod : (dist b o - dist a o) * (dist b o + dist a o) = dist a b * (B + A) := by
    rw [← h3]
    linear_combination sb - sa
  have habs : |dist b o - dist a o| * (dist b o + dist a o) ≤ dist a b * (4 * (√(δ / R) * R)) := by
    rw [← hsq, ← abs_of_nonneg (add_nonneg (dist_nonneg (x := b) (y := o)) (dist_nonneg (x := a) (y := o))),
      ← abs_mul, hprod, abs_mul, abs_of_nonneg (dist_nonneg (x := a) (y := b))]
    exact mul_le_mul_of_nonneg_left hsum dist_nonneg
  have hlow : 198 / 100 * R ≤ dist b o + dist a o := by linarith [h.small]
  have h4 : |dist b o - dist a o| * (198 / 100 * R) ≤ dist a b * (4 * (√(δ / R) * R)) :=
    (mul_le_mul_of_nonneg_left hlow (abs_nonneg _)).trans habs
  have h5 : 0 ≤ √(δ / R) * dist a b := by positivity
  have h6 : (|dist b o - dist a o| * (198 / 100)) * R ≤ (4 * (√(δ / R) * dist a b)) * R := by linarith
  have h7 := le_of_mul_le_mul_right h6 hR
  linarith

end NearRound

end E99Hoop.SecOne
