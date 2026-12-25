module

public import E99Hoop.Slim.S04.Tip5Step
public import E99Hoop.Slim.S04.Tip5Geo
public import E99Hoop.Slim.S04.Tab24
public import E99Hoop.Slim.S04.Const5

@[expose] public section

/-!
# The turn error near the two tips: the theorems

* `near_zero'`: `near_zero` with sharper radii (`1.0762`, `2.7222`);
* `turn_of_near`: a shape near a tip triangle (`TipNear`) has a fourth derivative in the turn of at most `U·(qB + qB) + W·(qZ + qZ)`, because the sum round a tip triangle
  is 0 for every turn and centre;
* `ok_unit`, `ok_zero`: `TipK.Ok` from two inequalities between numbers;
* **`okRunit`, `okRzero`, `okAunit`, `okAzero`**: the four pairs of constants for the tables of `b = .198`, given the bounds of order five (`FiveBounds`).
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05

set_option autoImplicit false

namespace E99Hoop.Slim.S04.Tip5

noncomputable section

open Geo_ Step_

/-- `near_zero` with sharper radii. The proof is that of `near_zero` (`Tip5Geo.lean`), with other numbers. -/
theorem near_zero' {α b₁ b₂ : ℝ} (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) (hα : α ≤ π / 6 + π / 180)
    (hs : b₁ + b₂ ≤ π / 180) :
    TipNear (5381 / 5000) (13611 / 5000) (π / 6) α b₁ b₂ (3 * (α - π / 6) + 7 / 2 * (b₁ + b₂)) (7 * (α - π / 6) + 9 * (b₁ + b₂)) := by
  have hpi := Real.pi_pos
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨hα3, -, hR, hR1, hRs, -⟩ := h.basic
  obtain ⟨s1, s2, s3⟩ := h.side
  obtain ⟨g0, g1, g2, g3, -⟩ := id h
  have b1 : 0 ≤ b₁ := by linarith
  have b2 : 0 ≤ b₂ := by linarith
  have hsα : circR α * Real.sin α = 1 / 2 := by linarith
  have hR2 : circR α ^ 2 ≤ 1 := by nlinarith
  -- the radius
  have hR3 : 97064 / 100000 ≤ circR α := by
    have k1 : Real.sin α ≤ 51512 / 100000 := by
      have k2 : Real.sin α = 1 / 2 * Real.cos (α - π / 6) + √3 / 2 * Real.sin (α - π / 6) := by
        rw [← Real.sin_pi_div_six, ← Real.cos_pi_div_six, ← Real.sin_add]
        congr 1
        ring
      have k3 := Real.cos_le_one (α - π / 6)
      have k4 := Real.sin_le (by linarith : 0 ≤ α - π / 6)
      have k5 : √3 ≤ 17321 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have k6 := Real.sqrt_nonneg 3
      have k7 := mul_le_mul_of_nonneg_left k4 k6
      have k8 := mul_le_mul k5 (by linarith : α - π / 6 ≤ 174534 / 10000000) (by linarith) (by norm_num : (0 : ℝ) ≤ 17321 / 10000)
      linarith
    have k9 := mul_le_mul_of_nonneg_left k1 hR.le
    linarith
  have hθ : |(b₂ - b₁) / 2| ≤ π / 360 := abs_le.2 ⟨by linarith, by linarith⟩
  have hv : 2 * ‖circR α • e 0 - circR (π / 6) • e ((b₂ - b₁) / 2)‖ ≤ 381 / 5000 := by
    have k := v_norm (R₀ := circR (π / 6)) (by rw [circR_thirty]; norm_num) (circR α) ((b₂ - b₁) / 2)
    have k1 : |circR α - circR (π / 6)| ≤ 2936 / 100000 := by
      rw [circR_thirty]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : circR (π / 6) * |(b₂ - b₁) / 2| ≤ π / 360 := by
      rw [circR_thirty, one_mul]
      exact hθ
    linarith
  -- the radii of the shape
  have hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ circR α ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ (13611 / 5000 : ℝ) ^ 2 := by
    intro x y _ _ hx hy
    nlinarith [sq_nonneg (x - y)]
  have cY : 0 ≤ circR α * Real.cos (α + b₂) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cX : 0 ≤ circR α * Real.cos (α + b₁) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cF : circR α * Real.cos (π - (α + b₁) - (α + b₂)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hR.le (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
  -- the openings
  have o1 := op_at hsα
  have o2 := op_at tipZ_mul
  have o3 := op_far hsα (by linarith) (by linarith)
  have o4 := op_far tipZ_mul (by linarith) (by linarith)
  refine near_core (c := 17321 / 10000) (D := α - π / 6 + (b₁ + b₂) / 2) (β₁ := b₁) (β₂ := b₂) (β₃ := α - π / 6 + (b₁ + b₂)) h tipZ_mul ?_ ?_ ?_ ?_ ?_
    ⟨radPos _ s2.1 s2.2 hR2 cY (by norm_num) (by norm_num) hq, rad_shift (tipZ _) hv (by norm_num) (by norm_num)⟩
    ⟨radPos _ s1.1 s1.2 hR2 cX (by norm_num) (by norm_num) hq, rad_shift (tipZ _) hv (by norm_num) (by norm_num)⟩
    (Or.inr ⟨radNeg _ s3.1 s3.2 hR2 cF (by norm_num) (by norm_num) hq, rad_shift (tipZF _) hv (by norm_num) (by norm_num)⟩) (by linarith) (by linarith)
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by norm_num))
    have k : (2 * (circR α * Real.cos α)) ^ 2 = 4 * circR α ^ 2 - 1 := by
      linear_combination 4 * circR α ^ 2 * Real.sin_sq_add_cos_sq α - (4 * (circR α * Real.sin α) + 2) * hsα
    rw [k]
    linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [o2, ← o1]
    refine (lip_one hR hR1 (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b2]
  · rw [o2, ← o1]
    refine (lip_one hR hR1 (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b1]
  · have k := lip_one (R := circR α) (α := α) (x := π - (α + b₁) - (α + b₂)) (y := π - α - α) hR hR1 (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    rw [o3, show π - (α + b₁) - (α + b₂) - (π - α - α) = -(b₁ + b₂) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ b₁ + b₂)] at k
    rw [o4]
    rw [abs_le] at k ⊢
    constructor <;> linarith [k.1, k.2]

namespace Main_

variable {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5}

theorem q_nonneg (hF : FourBounds ws C) (h5 : FiveBounds ws C5) {Z : ℝ} (hZ : 0 ≤ Z) : 0 ≤ qB C C5 Z ∧ 0 ≤ qZ C C5 Z := by
  obtain ⟨-, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01⟩ := hF.nonneg
  have c50 := (derivSum_nonneg ws 5 0 0).trans (h5.k50 0)
  have c41 := (derivSum_nonneg ws 4 1 0).trans (h5.k41 0)
  have c32 := (derivSum_nonneg ws 3 2 0).trans (h5.k32 0)
  have c23 := (derivSum_nonneg ws 2 3 0).trans (h5.k23 0)
  have c14 := (derivSum_nonneg ws 1 4 0).trans (h5.k14 0)
  have c05 := (derivSum_nonneg ws 0 5 0).trans (h5.k05 0)
  constructor
  · rw [qB]
    positivity
  · rw [qZ]
    positivity

/-- **A shape near a tip triangle.** -/
theorem turn_of_near (hF : FourBounds ws C) (h5 : FiveBounds ws C5) {Z₁ Z₂ α₀ α b₁ b₂ U W : ℝ} (z1 : 0 ≤ Z₁) (z2 : 0 ≤ Z₂)
    (h0 : ∀ (O v : ℝ²) (θ t : ℝ), three ws O v (circR α₀) α₀ α₀ θ t = 0) (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)))
    (hn : TipNear Z₁ Z₂ α₀ α b₁ b₂ U W) :
    TurnB ws α b₁ b₂ (U * (qB C C5 Z₁ + qB C C5 Z₂) + W * (qZ C C5 Z₁ + qZ C C5 Z₂)) := by
  intro O
  obtain ⟨θ, v, u₁, u₂, u₃, w₁, w₂, w₃, n1, n2, n3, hU, hW⟩ := hn
  obtain ⟨_, _, _,a1⟩ := side_chain ws O (mY (circR α) (α + b₂) 0) (dY (α + b₂) 0) (op (circR α) (α + b₂))
  obtain ⟨_, _, _,a2⟩ := side_chain ws O (mF (circR α) (α + b₁) (α + b₂) 0) (dF (α + b₁) (α + b₂) 0) (op (circR α) (π - (α + b₁) - (α + b₂)))
  obtain ⟨_, _, _,a3⟩ := side_chain ws O (mX (circR α) (α + b₁) 0) (dX (α + b₁) 0) (op (circR α) (α + b₁))
  obtain ⟨_, _, _,c1⟩ := side_chain ws O (mY (circR α₀) α₀ θ + v) (dY α₀ θ) (op (circR α₀) α₀)
  obtain ⟨_, _, _,c2⟩ := side_chain ws O (mF (circR α₀) α₀ α₀ θ + v) (dF α₀ α₀ θ) (op (circR α₀) (π - α₀ - α₀))
  obtain ⟨_, _, _,c3⟩ := side_chain ws O (mX (circR α₀) α₀ θ + v) (dX α₀ θ) (op (circR α₀) α₀)
  have k0 : TurnH.Chain4 (fun _ : ℝ => -excess α (α + b₁) (α + b₂)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => (0 : ℝ)) :=
    ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0⟩
  refine ⟨_, _, _, _, (((((a1.add a2).add a3).add (((c1.add c2).add c3).const_mul (-1))).add k0).congr fun s => ?_), fun s => ?_⟩
  · have e1 := three_shape ws O s h
    have e2 := h0 O v θ s
    rw [three] at e1 e2
    rw [e1, add_zero, add_zero, add_zero]
    linarith only [e2]
  · obtain ⟨q1, q2⟩ := q_nonneg hF h5 z1
    obtain ⟨q3, q4⟩ := q_nonneg hF h5 z2
    have d1 := abs_le.1 (side_diff hF h5 O s n1)
    have d2 := abs_le.1 (side_diff hF h5 O s n2)
    have d3 := abs_le.1 (side_diff hF h5 O s n3)
    have m1 := mul_le_mul_of_nonneg_right hU (add_nonneg q1 q3)
    have m2 := mul_le_mul_of_nonneg_right hW (add_nonneg q2 q4)
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [d1.1, d2.1, d3.1, m1, m2]
    · linarith only [d1.2, d2.2, d3.2, m1, m2]

end Main_

open Main_

/-- **The constants of the unit triangle.** -/
theorem ok_unit {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (hF : FourBounds ws C) (h5 : FiveBounds ws C5) {K : TipK} (hK : K.zero = false)
    (h1 : 3 * (qB C C5 1 + qB C C5 (9 / 5)) + 7 * (qZ C C5 1 + qZ C C5 (9 / 5)) ≤ (K.ka : ℝ))
    (h2 : 7 / 6 * (qB C C5 1 + qB C C5 (9 / 5)) + 2 * (qZ C C5 1 + qZ C C5 (9 / 5)) ≤ (K.kb : ℝ)) : K.Ok ws := by
  intro α b₁ b₂ h hr O
  have hn : ¬K.zero = true := by simp [hK]
  rw [TipK.Reg, if_neg hn] at hr
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := turn_of_near hF h5 zero_le_one (by norm_num) (three_tip_unit ws) h (near_unit h hr) O
  refine ⟨F1, F2, F3, F4, hc, fun t => (hb t).trans ?_⟩
  rw [TipK.bd, TipK.da, if_neg hn]
  have m1 := mul_le_mul_of_nonneg_left h1 (by linarith [h.basic.1] : 0 ≤ π / 3 - α)
  have m2 := mul_le_mul_of_nonneg_left h2 (by linarith [h.2.1, h.2.2.1] : 0 ≤ b₁ + b₂)
  linarith only [m1, m2]

/-- **The constants of the zero shape** `(1, 1, √3)`. -/
theorem ok_zero {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (hF : FourBounds ws C) (h5 : FiveBounds ws C5) {K : TipK} (hK : K.zero = true)
    (h1 : 3 * (qB C C5 (5381 / 5000) + qB C C5 (13611 / 5000)) + 7 * (qZ C C5 (5381 / 5000) + qZ C C5 (13611 / 5000)) ≤ (K.ka : ℝ))
    (h2 : 7 / 2 * (qB C C5 (5381 / 5000) + qB C C5 (13611 / 5000)) + 9 * (qZ C C5 (5381 / 5000) + qZ C C5 (13611 / 5000)) ≤ (K.kb : ℝ)) : K.Ok ws := by
  intro α b₁ b₂ h hr O
  rw [TipK.Reg, if_pos hK] at hr
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := turn_of_near hF h5 (by norm_num) (by norm_num) (three_tip_zero ws) h (near_zero' h hr.1 hr.2) O
  refine ⟨F1, F2, F3, F4, hc, fun t => (hb t).trans ?_⟩
  rw [TipK.bd, TipK.da, if_pos hK]
  have m1 := mul_le_mul_of_nonneg_left h1 (by linarith [h.1] : 0 ≤ α - π / 6)
  have m2 := mul_le_mul_of_nonneg_left h2 (by linarith [h.2.1, h.2.2.1] : 0 ≤ b₁ + b₂)
  linarith only [m1, m2]

/- ### The tables of `b = .198` -/

/-- Table R (24 positions a side), the unit triangle. -/
def kRunit : TipK := ⟨false, 5000000, 1700000⟩
/-- Table R, the zero shape. -/
def kRzero : TipK := ⟨true, 10000000, 12500000⟩
/-- Table A (32 positions a side), the unit triangle. -/
def kAunit : TipK := ⟨false, 5800000, 1900000⟩
/-- Table A, the zero shape. -/
def kAzero : TipK := ⟨true, 12000000, 15000000⟩

theorem okRunit (h5 : FiveBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) const5R15N24) :
    kRunit.Ok ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) :=
  ok_unit four_R15N24 h5 rfl (by norm_num [qB, qZ, constR15N24, const5R15N24, kRunit]) (by norm_num [qB, qZ, constR15N24, const5R15N24, kRunit])

theorem okRzero (h5 : FiveBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) const5R15N24) :
    kRzero.Ok ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) :=
  ok_zero four_R15N24 h5 rfl (by norm_num [qB, qZ, constR15N24, const5R15N24, kRzero]) (by norm_num [qB, qZ, constR15N24, const5R15N24, kRzero])

theorem okAunit (h5 : FiveBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) const5A15N32) :
    kAunit.Ok ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) :=
  ok_unit four_A15N32 h5 rfl (by norm_num [qB, qZ, constA15N32, const5A15N32, kAunit]) (by norm_num [qB, qZ, constA15N32, const5A15N32, kAunit])

theorem okAzero (h5 : FiveBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) const5A15N32) :
    kAzero.Ok ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) :=
  ok_zero four_A15N32 h5 rfl (by norm_num [qB, qZ, constA15N32, const5A15N32, kAzero]) (by norm_num [qB, qZ, constA15N32, const5A15N32, kAzero])

end

end E99Hoop.Slim.S04.Tip5
