module

public import E99Hoop.SecOne.SatDefs

@[expose] public section

/-!
# E99Hoop, Section 1: the sides of F at the places of the circle (Lean push HSECA, helper RIMSIDES)

`D = diam A`, the scale is `R = D/2`, `o` is the centre of `RimRound`. A side of F is short if its length is at most `cD`.

* `place_le`, `place_le_core`: the scaled midpoint of two points of A (of the core) lies in the disk of radius `1 + δ/4`.
* `le_place`: the scaled midpoint of a short side of F is at distance at least `1 - δ/4` from the centre.
* `sideDir_near`: a short side of F that the tent `j` sees has the direction of the tangent at the place `j`, up to `2δ`;
  `sign_cutPos_side`, `sign_cutNeg_side`: so it is on the right of the left cut and on the left of the right cut.
* `sum_edgesT_cutPos`, `sum_edgesT_cutNeg`: the test functions of the two cuts, summed over the sides of F, are `-b_j` and `b_j`,
  up to twice the long sides' share of `b_j`.
* `rimF_nonneg`, `rimLong_nonneg`; `sum_rimF_ge`: the `b_j` add up to at least the number of sides of F less `π/c`;
  `sum_rimLong_le`: the long sides' shares add up to at most `π/c`.
* `rimF_le`: `b_j ≤ 13δD + 1 + π/c` for every j.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT)

namespace E99Hoop.SecOne

noncomputable section

variable {n : ℕ} {A : Finset ℝ²} {o : ℝ²} {δ κ c : ℝ} {p : ℝ² × ℝ²}

/- ### Places -/

theorem norm_place {R : ℝ} (hR : 0 < R) (o : ℝ²) (p : ℝ² × ℝ²) : ‖place o R p‖ = dist (midpt p) o / R := by
  unfold place
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, dist_eq_norm, inv_mul_eq_div]

theorem dist_midpt_centre_le (p : ℝ² × ℝ²) (y : ℝ²) : dist (midpt p) y ≤ (dist p.1 y + dist p.2 y) / 2 := by
  have h : midpt p - y = (1 / 2 : ℝ) • ((p.1 - y) + (p.2 - y)) := by
    unfold midpt
    module
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), dist_eq_norm, dist_eq_norm]
  have := norm_add_le (p.1 - y) (p.2 - y)
  linarith

theorem dist_fst_midpt (p : ℝ² × ℝ²) : dist p.1 (midpt p) = dist p.1 p.2 / 2 := by
  have h : p.1 - midpt p = (1 / 2 : ℝ) • (p.1 - p.2) := by
    unfold midpt
    module
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), dist_eq_norm]
  ring

theorem midpt_mem_segment (p : ℝ² × ℝ²) : midpt p ∈ segment ℝ p.1 p.2 :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by unfold midpt; module⟩

/-- The scaled midpoint of two points of A lies in the disk of radius `1 + δ/4`. -/
theorem place_le (hD : 0 < Metric.diam (A : Set ℝ²)) (hκ : κ ≤ δ / 100) (hδ : 0 < δ) (hr : RimRound A o κ c)
    (h1 : p.1 ∈ A) (h2 : p.2 ∈ A) : ‖place o (Metric.diam (A : Set ℝ²) / 2) p‖ ≤ 1 + δ / 4 := by
  rw [norm_place (half_pos hD), div_le_iff₀ (half_pos hD)]
  have h := dist_midpt_centre_le p o
  have a := hr.ball _ h1
  have b := hr.ball _ h2
  have k : κ * Metric.diam (A : Set ℝ²) ≤ δ / 100 * Metric.diam (A : Set ℝ²) := mul_le_mul_of_nonneg_right hκ hD.le
  have := mul_pos hδ hD
  nlinarith

theorem place_le_core (hD : 0 < Metric.diam (A : Set ℝ²)) (hκ : κ ≤ δ / 100) (hδ : 0 < δ) (hr : RimRound A o κ c)
    (h1 : p.1 ∈ core A) (h2 : p.2 ∈ core A) : ‖place o (Metric.diam (A : Set ℝ²) / 2) p‖ ≤ 1 + δ / 4 :=
  place_le hD hκ hδ hr (Erdos99Lean.core_subset A h1) (Erdos99Lean.core_subset A h2)

theorem place_le_edgesT (hD : 0 < Metric.diam (A : Set ℝ²)) (hκ : κ ≤ δ / 100) (hδ : 0 < δ) (hr : RimRound A o κ c)
    (hp : p ∈ edgesT A) : ‖place o (Metric.diam (A : Set ℝ²) / 2) p‖ ≤ 1 + δ / 4 :=
  have h := mem_edgesT.1 hp
  place_le hD hκ hδ hr (Finset.mem_filter.1 h.1).1 (Finset.mem_filter.1 h.2.1).1

/-- The scaled midpoint of a short side of F is at least `1 - 3δ/100` from the centre. -/
theorem le_place_sharp (hD : 0 < Metric.diam (A : Set ℝ²)) (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100)
    (hr : RimRound A o κ c) (hp : p ∈ edgesT A) (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set ℝ²)) :
    1 - 3 * δ / 100 ≤ ‖place o (Metric.diam (A : Set ℝ²) / 2) p‖ := by
  rw [norm_place (half_pos hD), le_div_iff₀ (half_pos hD)]
  have a := (hr.corner _ (mem_edgesT.1 hp).1).1
  have t := dist_triangle p.1 (midpt p) o
  rw [dist_fst_midpt] at t
  have k : κ * Metric.diam (A : Set ℝ²) ≤ δ / 100 * Metric.diam (A : Set ℝ²) := mul_le_mul_of_nonneg_right hκ hD.le
  have l : c * Metric.diam (A : Set ℝ²) ≤ δ / 100 * Metric.diam (A : Set ℝ²) := mul_le_mul_of_nonneg_right hc hD.le
  nlinarith

/-- The scaled midpoint of a short side of F is at least `1 - δ/4` from the centre. -/
theorem le_place (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100)
    (hr : RimRound A o κ c) (hp : p ∈ edgesT A) (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set ℝ²)) :
    1 - δ / 4 ≤ ‖place o (Metric.diam (A : Set ℝ²) / 2) p‖ := by
  have := le_place_sharp hD hκ hc hr hp hs
  linarith

/- ### Directions -/

/-- A short side of F that the tent `j` sees has the direction of the tangent at the place `j`, up to `2δ`. -/
theorem sideDir_near (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (hp : p ∈ edgesT A)
    (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set ℝ²)) {j : ℕ}
    (hj : tent δ j (place o (Metric.diam (A : Set ℝ²) / 2) p) ≠ 0) : ‖sideDir p.1 p.2 - rimTan δ j‖ ≤ 2 * δ := by
  have h1 := hr.dir _ _ (mem_edgesT.1 hp) hs _ (midpt_mem_segment p)
  have h2 := hT.supp j _ hj
  have h3 := le_place_sharp hD hκ hc hr hp hs
  have h4 : ‖place o (Metric.diam (A : Set ℝ²) / 2) p‖ ≤ 1 + δ / 4 := place_le_edgesT hD hκ hδ hr hp
  have hR : (0 : ℝ) < (Metric.diam (A : Set ℝ²) / 2)⁻¹ := inv_pos.2 (half_pos hD)
  have h5 : ‖midpt p - o‖⁻¹ • (midpt p - o) = ‖place o (Metric.diam (A : Set ℝ²) / 2) p‖⁻¹ •
      place o (Metric.diam (A : Set ℝ²) / 2) p := by
    unfold place
    rw [norm_smul, Real.norm_of_nonneg hR.le, smul_smul, mul_inv]
    congr 1
    field_simp
  rw [h5] at h1
  set y := place o (Metric.diam (A : Set ℝ²) / 2) p with hy
  have hy0 : 0 < ‖y‖ := by linarith
  have h6 : ‖‖y‖⁻¹ • y - y‖ ≤ δ / 4 := by
    have e1 : ‖y‖⁻¹ • y - y = (‖y‖⁻¹ - 1) • y := by module
    have e2 : ‖(‖y‖⁻¹ - 1) • y‖ = |1 - ‖y‖| := by
      rw [norm_smul, Real.norm_eq_abs]
      conv_lhs => rw [← abs_of_pos hy0, ← abs_mul]
      rw [abs_of_pos hy0, sub_mul, inv_mul_cancel₀ hy0.ne', one_mul]
    rw [e1, e2, abs_le]
    constructor <;> linarith
  have h7 : sideDir p.1 p.2 - rimTan δ j =
      (sideDir p.1 p.2 - J (‖y‖⁻¹ • y)) + J (‖y‖⁻¹ • y - y) + J (y - rimPt δ j) := by
    unfold rimTan
    rw [J_sub, J_sub]
    abel
  rw [h7]
  have h8 := norm_add₃_le (a := sideDir p.1 p.2 - J (‖y‖⁻¹ • y)) (b := J (‖y‖⁻¹ • y - y)) (c := J (y - rimPt δ j))
  rw [norm_J, norm_J] at h8
  linarith

theorem sign_pos_mul {d x : ℝ} (hd : 0 < d) : Real.sign (d * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hd h)]
  · rw [h, mul_zero]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hd h)]

theorem sign_cross_edir (ξ : ℝ²) (h : p.1 ≠ p.2) :
    Real.sign (cross ξ (edir p)) = Real.sign (cross ξ (sideDir p.1 p.2)) := by
  unfold edir
  rw [← dist_smul_sideDir h, cross_smul_right, sign_pos_mul (dist_pos.2 h)]

/-- Such a side is on the right of the left cut. -/
theorem sign_cutPos_side (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (hp : p ∈ edgesT A)
    (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set ℝ²)) {j : ℕ}
    (hj : tent δ j (place o (Metric.diam (A : Set ℝ²) / 2) p) ≠ 0) : Real.sign (cross (cutPos δ j) (edir p)) = -1 := by
  have hne := (mem_edgesT.1 hp).2.2.1
  rw [sign_cross_edir _ hne]
  exact hT.sign_pos_near j _ (norm_sideDir hne) (sideDir_near hT hD hδ hδ1 hκ hc hr hp hs hj)

/-- Such a side is on the left of the right cut. -/
theorem sign_cutNeg_side (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (hp : p ∈ edgesT A)
    (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set ℝ²)) {j : ℕ}
    (hj : tent δ j (place o (Metric.diam (A : Set ℝ²) / 2) p) ≠ 0) : Real.sign (cross (cutNeg δ j) (edir p)) = 1 := by
  have hne := (mem_edgesT.1 hp).2.2.1
  rw [sign_cross_edir _ hne]
  exact hT.sign_neg_near j _ (norm_sideDir hne) (sideDir_near hT hD hδ hδ1 hκ hc hr hp hs hj)

/- ### The two cuts -/

theorem abs_sign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

/-- If the test function is `-σ tent` on the short sides, its sum over F is `-σ b_j` up to twice the long part. -/
theorem abs_sum_edgesT_le (hT : TentFacts δ) {R : ℝ} {j : ℕ} {ξ : ℝ²} {σ : ℝ} (hσ : |σ| ≤ 1)
    (h : ∀ p ∈ edgesT A, dist p.1 p.2 ≤ c * Metric.diam (A : Set ℝ²) → tent δ j (place o R p) ≠ 0 →
      Real.sign (cross ξ (edir p)) = -σ) :
    |∑ p ∈ edgesT A, cutFun o R δ j ξ p + σ * rimF A o R δ j| ≤ 2 * rimLong A o R δ c j := by
  unfold rimF rimLong
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have ht := hT.tent_nonneg j (place o R p)
  have e : cutFun o R δ j ξ p + σ * tent δ j (place o R p) =
      tent δ j (place o R p) * (Real.sign (cross ξ (edir p)) + σ) := by
    unfold cutFun
    ring
  rw [e]
  split_ifs with hl
  · rw [abs_mul, abs_of_nonneg ht, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ht
    have := abs_add_le (Real.sign (cross ξ (edir p))) σ
    have := abs_sign_le (cross ξ (edir p))
    linarith
  · by_cases h0 : tent δ j (place o R p) = 0
    · rw [h0, zero_mul, abs_zero]
    · rw [h p hp (not_lt.1 hl) h0, neg_add_cancel, mul_zero, abs_zero]

/-- The sides of F against the left cut: `-b_j` up to twice the long sides' share. -/
theorem sum_edgesT_cutPos (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (j : ℕ) :
    |∑ p ∈ edgesT A, cutFun o (Metric.diam (A : Set ℝ²) / 2) δ j (cutPos δ j) p +
      rimF A o (Metric.diam (A : Set ℝ²) / 2) δ j| ≤ 2 * rimLong A o (Metric.diam (A : Set ℝ²) / 2) δ c j := by
  have h := abs_sum_edgesT_le (A := A) (o := o) (c := c) hT (R := Metric.diam (A : Set ℝ²) / 2) (j := j)
    (ξ := cutPos δ j) (σ := 1) (by norm_num)
    (fun p hp hs h0 => sign_cutPos_side hT hD hδ hδ1 hκ hc hr hp hs h0)
  rwa [one_mul] at h

/-- The sides of F against the right cut: `b_j` up to twice the long sides' share. -/
theorem sum_edgesT_cutNeg (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (j : ℕ) :
    |∑ p ∈ edgesT A, cutFun o (Metric.diam (A : Set ℝ²) / 2) δ j (cutNeg δ j) p -
      rimF A o (Metric.diam (A : Set ℝ²) / 2) δ j| ≤ 2 * rimLong A o (Metric.diam (A : Set ℝ²) / 2) δ c j := by
  have h := abs_sum_edgesT_le (A := A) (o := o) (c := c) hT (R := Metric.diam (A : Set ℝ²) / 2) (j := j)
    (ξ := cutNeg δ j) (σ := -1) (by norm_num)
    (fun p hp hs h0 => by rw [neg_neg]; exact sign_cutNeg_side hT hD hδ hδ1 hκ hc hr hp hs h0)
  rwa [neg_one_mul, ← sub_eq_add_neg] at h

/- ### The sums of the `b_j` -/

theorem rimF_nonneg (hT : TentFacts δ) (A : Finset ℝ²) (o : ℝ²) (R : ℝ) (j : ℕ) : 0 ≤ rimF A o R δ j :=
  Finset.sum_nonneg fun _ _ => hT.tent_nonneg _ _

theorem rimLong_nonneg (hT : TentFacts δ) (A : Finset ℝ²) (o : ℝ²) (R c : ℝ) (j : ℕ) : 0 ≤ rimLong A o R δ c j :=
  Finset.sum_nonneg fun _ _ => hT.tent_nonneg _ _

/-- At most `π/c` sides of F are long. -/
theorem card_long_le (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (hc0 : 0 < c) :
    (((edgesT A).filter (fun p => c * Metric.diam (A : Set ℝ²) < dist p.1 p.2)).card : ℝ) ≤ Real.pi / c :=
  card_long_sides_le h hn hc0

/-- The `b_j` add up to at least the number of sides of F less `π/c`. -/
theorem sum_rimF_ge (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²))
    (hδ : 0 < δ) (hκ : κ ≤ δ / 100) (hc0 : 0 < c) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) :
    ((edgesT A).card : ℝ) - Real.pi / c ≤
      ∑ j ∈ Finset.range (rimM δ), rimF A o (Metric.diam (A : Set ℝ²) / 2) δ j := by
  have h1 := card_long_le h hn hc0
  have h2 : ((edgesT A).card : ℝ) - (((edgesT A).filter
      (fun p => c * Metric.diam (A : Set ℝ²) < dist p.1 p.2)).card : ℝ) =
      ∑ p ∈ edgesT A, (1 - if c * Metric.diam (A : Set ℝ²) < dist p.1 p.2 then (1 : ℝ) else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : ∑ p ∈ edgesT A, (1 - if c * Metric.diam (A : Set ℝ²) < dist p.1 p.2 then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.range (rimM δ), rimF A o (Metric.diam (A : Set ℝ²) / 2) δ j := by
    unfold rimF
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p hp => ?_
    split_ifs with hl
    · rw [sub_self]
      exact Finset.sum_nonneg fun _ _ => hT.tent_nonneg _ _
    · have a := hT.sum_eq _ (place_le_edgesT hD hκ hδ hr hp)
      have b := hT.core_zero _ (le_place hD hδ hκ hc hr hp (not_lt.1 hl))
      linarith
  linarith

/-- The long sides' shares add up to at most `π/c`. -/
theorem sum_rimLong_le (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (hT : TentFacts δ)
    (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hκ : κ ≤ δ / 100) (hc0 : 0 < c) (hr : RimRound A o κ c) :
    ∑ j ∈ Finset.range (rimM δ), rimLong A o (Metric.diam (A : Set ℝ²) / 2) δ c j ≤ Real.pi / c := by
  refine le_trans ?_ (card_long_le h hn hc0)
  unfold rimLong
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have a := hT.sum_eq _ (place_le_edgesT hD hκ hδ hr (Finset.mem_filter.1 hp).1)
  have b := hT.coreTent_nonneg (place o (Metric.diam (A : Set ℝ²) / 2) p)
  rw [Nat.cast_one]
  linarith

/- ### One place -/

theorem rimM_pos (hδ : 0 < δ) : 0 < rimM δ := Nat.ceil_pos.2 (by positivity)

/-- The places repeat after `M` steps. -/
theorem rimPt_mod (hδ : 0 < δ) (j : ℕ) : rimPt δ (j % rimM δ) = rimPt δ j := by
  have hM : (rimM δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (rimM_pos hδ).ne'
  have h : (j : ℝ) = rimM δ * ((j / rimM δ : ℕ) : ℝ) + ((j % rimM δ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j (rimM δ)).symm
  have e1 : 2 * Real.pi * j / rimM δ =
      2 * Real.pi * ((j % rimM δ : ℕ) : ℝ) / rimM δ + (((j / rimM δ : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [h, Int.cast_natCast]
    field_simp
    ring
  unfold rimPt
  rw [e1, e_add_int_two_pi]

theorem tent_mod (hδ : 0 < δ) (j : ℕ) (y : ℝ²) : tent δ (j % rimM δ) y = tent δ j y := by
  unfold tent rimBump
  rw [rimPt_mod hδ]

/-- The tents are at most 1 on the disk. -/
theorem tent_le_one (hT : TentFacts δ) (hδ : 0 < δ) (j : ℕ) {y : ℝ²} (hy : ‖y‖ ≤ 1 + δ / 4) : tent δ j y ≤ 1 := by
  rw [← tent_mod hδ]
  have a := hT.sum_eq y hy
  have b := hT.coreTent_nonneg y
  have d := Finset.single_le_sum (f := fun i => tent δ i y) (fun i _ => hT.tent_nonneg i y)
    (Finset.mem_range.2 (Nat.mod_lt j (rimM_pos hδ)))
  linarith

/-- The first corner of a short side that the tent `j` sees is within `2δD` of the place `j` of the circle. -/
theorem dist_fst_place (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hc : c ≤ δ / 100)
    (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set ℝ²)) {j : ℕ}
    (hj : tent δ j (place o (Metric.diam (A : Set ℝ²) / 2) p) ≠ 0) :
    dist p.1 (o + (Metric.diam (A : Set ℝ²) / 2) • rimPt δ j) ≤ 2 * δ * Metric.diam (A : Set ℝ²) := by
  have h2 := hT.supp j _ hj
  have hR := half_pos hD
  have e1 : midpt p - (o + (Metric.diam (A : Set ℝ²) / 2) • rimPt δ j) =
      (Metric.diam (A : Set ℝ²) / 2) • (place o (Metric.diam (A : Set ℝ²) / 2) p - rimPt δ j) := by
    unfold place
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    abel
  have t := dist_triangle p.1 (midpt p) (o + (Metric.diam (A : Set ℝ²) / 2) • rimPt δ j)
  rw [dist_fst_midpt, dist_eq_norm (midpt p), e1, norm_smul, Real.norm_of_nonneg hR.le] at t
  have a := mul_le_mul_of_nonneg_left h2.le hR.le
  have b : c * Metric.diam (A : Set ℝ²) ≤ δ / 100 * Metric.diam (A : Set ℝ²) := mul_le_mul_of_nonneg_right hc hD.le
  have := mul_pos hδ hD
  nlinarith

/-- `b_j ≤ 13δD + 1 + π/c`. -/
theorem rimF_le (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²))
    (hδ : 0 < δ) (hκ : κ ≤ δ / 100) (hc0 : 0 < c) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (j : ℕ) :
    rimF A o (Metric.diam (A : Set ℝ²) / 2) δ j ≤ 13 * δ * Metric.diam (A : Set ℝ²) + 1 + Real.pi / c := by
  have h1 := card_long_le h hn hc0
  have hs0 : 0 ≤ 2 * δ * Metric.diam (A : Set ℝ²) := by positivity
  have h2 : (((edgesT A).filter (fun p => dist p.1 (o + (Metric.diam (A : Set ℝ²) / 2) • rimPt δ j) ≤
      2 * δ * Metric.diam (A : Set ℝ²))).card : ℝ) ≤ 2 * Real.pi * (2 * δ * Metric.diam (A : Set ℝ²)) + 1 :=
    card_sides_diam_ball_le h _ hs0
  have h3 : rimF A o (Metric.diam (A : Set ℝ²) / 2) δ j ≤
      ∑ p ∈ edgesT A, ((if dist p.1 (o + (Metric.diam (A : Set ℝ²) / 2) • rimPt δ j) ≤
        2 * δ * Metric.diam (A : Set ℝ²) then (1 : ℝ) else 0) +
        if c * Metric.diam (A : Set ℝ²) < dist p.1 p.2 then (1 : ℝ) else 0) := by
    unfold rimF
    refine Finset.sum_le_sum fun p hp => ?_
    have a := tent_le_one hT hδ j (place_le_edgesT hD hκ hδ hr hp)
    by_cases hl : c * Metric.diam (A : Set ℝ²) < dist p.1 p.2
    · rw [if_pos hl]
      split_ifs <;> linarith
    · by_cases h0 : tent δ j (place o (Metric.diam (A : Set ℝ²) / 2) p) = 0
      · rw [h0]
        split_ifs <;> norm_num
      · rw [if_pos (dist_fst_place hT hD hδ hc (not_lt.1 hl) h0), if_neg hl]
        linarith
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at h3
  have h4 := Real.pi_lt_d2
  have := mul_pos hδ hD
  nlinarith

end

end E99Hoop.SecOne
