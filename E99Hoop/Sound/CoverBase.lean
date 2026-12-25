module

public import E99Hoop.Sound.Consts

@[expose] public section

/-!
# The tree of boxes, preparation (push HSOUND, helper TREE)

* `boundB_nonneg`, `boundA_nonneg`, `boundTip_nonneg`: the bounds of the second derivatives are `≥ 0` where they are used;
* `RClaim Φ x y z m`: the claim about the shape `α = 30° + x`, `A₁ = α + y`, `A₂ = α + z`, real `x, y, z` in radians;
* `Ends`, `Ends.le`: which margins at the two ends of a line leave the margin `m` in between (a leaf, or the box at the zero shape);
* `face`: from the four corners of a rectangle on a face `x = const` to every point of it, by two kinds of b-lines.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.Tree_

noncomputable section

/- ### Units -/

theorem ang_add (m n : ℕ) : ang (m + n) = ang m + ang n := by
  simp only [ang]
  push_cast
  ring

theorem ang_mul (k n : ℕ) : ang (k * n) = k * ang n := by
  simp only [ang]
  push_cast
  ring

theorem ang_zero : ang 0 = 0 := by simp [ang]

theorem ang_nonneg (n : ℕ) : 0 ≤ ang n := by
  have := Real.pi_pos
  rw [ang]
  positivity

theorem ang_mono {m n : ℕ} (h : m ≤ n) : ang m ≤ ang n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ang_add]
  linarith [ang_nonneg k]

theorem ang_pos {n : ℕ} (h : 0 < n) : 0 < ang n := by
  have := Real.pi_pos
  have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
  rw [ang]
  positivity

theorem ang_lt {m n : ℕ} (h : m < n) : ang m < ang n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [add_assoc, ang_add]
  linarith [ang_pos (Nat.succ_pos k)]

theorem ang_sub {m n : ℕ} (h : m ≤ n) : ang (n - m) = ang n - ang m := by
  have h1 := ang_add (n - m) m
  rw [Nat.sub_add_cancel h] at h1
  linarith

theorem ang_full : ang (2 ^ 20) = π / 6 := by
  rw [ang]
  norm_num

/- ### The bounds are not negative -/

theorem circR_nonneg {α : ℝ} (h0 : π / 6 ≤ α) (h1 : α ≤ π / 3) : 0 ≤ circR α ∧ circR α ≤ 1 := by
  have hpi := Real.pi_pos
  have h2 : 1 / 2 ≤ Real.sin α := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h0
  rw [circR]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith)]
  linarith

theorem s0_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : 0 ≤ C.s0 ∧ 0 ≤ C.l0 ∧ 0 ≤ C.g2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := StepBounds.nonneg hC
  have h6 : 0 ≤ C.s0 := by
    rw [StepConst.s0]
    positivity
  refine ⟨h6, ?_, ?_⟩
  · rw [StepConst.l0]
    positivity
  · rw [StepConst.g2]
    positivity

theorem boundB_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ boundB C R := by
  obtain ⟨-, -, -, h4, h5⟩ := StepBounds.nonneg hC
  obtain ⟨h6, -, -⟩ := s0_nonneg hC
  have h7 : (0 : ℝ) ≤ if R < 1 then 2 * max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0 := by
    split_ifs
    · exact mul_nonneg (by norm_num) (le_max_left _ _)
    · exact le_rfl
  rw [boundB]
  have h8 : 0 ≤ 8 * C.s0 := by positivity
  have h9 : 0 ≤ 8 * C.a02 * R ^ 2 := by positivity
  have h10 : 0 ≤ 8 * C.a01 * R := by positivity
  linarith

theorem boundTip_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : 0 ≤ boundTip C := by
  obtain ⟨-, -, h3, h4, h5⟩ := StepBounds.nonneg hC
  obtain ⟨h6, h7, h8⟩ := s0_nonneg hC
  rw [boundTip]
  positivity

theorem sideCost_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {c H K c' H' K' : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hK : 0 ≤ K) : 0 ≤ sideCost C c H K c' H' K' := by
  obtain ⟨-, -, h3, h4, h5⟩ := StepBounds.nonneg hC
  obtain ⟨h6, h7, -⟩ := s0_nonneg hC
  have h8 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h9 : 0 ≤ H ^ 2 / (1 - c ^ 2) := by positivity
  simp only [sideCost]
  positivity

theorem longCost_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) {c P Q : ℝ} (hc : 0 ≤ c)
    (hQ : 0 ≤ Q) : 0 ≤ longCost C c P Q := by
  obtain ⟨-, h7, h8⟩ := s0_nonneg hC
  have h9 : 0 ≤ C.g4 := by
    rw [StepConst.g4]
    exact mul_nonneg (by norm_num) (d4_nonneg hF (by norm_num))
  have near : 0 ≤ 0.36 * (C.g4 + C.g2) * P ^ 2 + 1.03 * C.g2 * Q := by positivity
  simp only [longCost]
  split_ifs with h
  · have h10 : 0 ≤ 1 - c ^ 2 := by nlinarith
    exact le_min near (by positivity)
  · exact near

theorem boundA_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) {α₀ α₁ u v s₀ s₁ : ℝ}
    (h0 : π / 6 ≤ α₀) (h1 : α₀ < α₁) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s₀) (hss : s₀ ≤ s₁) (hau : α₀ + u < π / 2) (hav : α₀ + v < π / 2)
    (h3 : 3 * α₁ + s₁ ≤ π) : 0 ≤ boundA C α₀ α₁ u v s₀ s₁ := by
  have hpi := Real.pi_pos
  obtain ⟨hR, hR1⟩ := circR_nonneg h0 (by linarith)
  have cα : 0 ≤ Real.cos α₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have su : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith)
  have sv : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv (by linarith)
  have sau : 0 ≤ Real.sin (α₀ + u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sav : 0 ≤ Real.sin (α₀ + v) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sm : 0 ≤ Real.sin (min s₁ (π / 2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_min (by linarith) (by linarith)) ((min_le_right _ _).trans (by linarith))
  have s2 : 0 ≤ Real.sin (2 * α₀ + s₀) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c1 : 0 ≤ circR α₀ * Real.sin (α₀ + u) := mul_nonneg hR sau
  have c2 : 0 ≤ circR α₀ * Real.sin (α₀ + v) := mul_nonneg hR sav
  have c11 : circR α₀ * Real.sin (α₀ + u) ≤ 1 := mul_le_one₀ hR1 sau (Real.sin_le_one _)
  have c21 : circR α₀ * Real.sin (α₀ + v) ≤ 1 := mul_le_one₀ hR1 sav (Real.sin_le_one _)
  have K1 : 0 ≤ 8 * circR α₀ ^ 3 * Real.cos α₀ * Real.sin u := by positivity
  have K2 : 0 ≤ 8 * circR α₀ ^ 3 * Real.cos α₀ * Real.sin v := by positivity
  have H1 : 0 ≤ 2 * circR α₀ ^ 2 * Real.sin u := by positivity
  have H2 : 0 ≤ 2 * circR α₀ ^ 2 * Real.sin v := by positivity
  have c3 : 0 ≤ circR α₀ * (if 2 * α₀ + s₀ ≤ π / 2 ∧ π / 2 ≤ 2 * α₀ + s₁ then 1 else
      max (Real.sin (2 * α₀ + s₀)) (Real.sin (2 * α₀ + s₁))) := by
    refine mul_nonneg hR ?_
    split_ifs
    · exact zero_le_one
    · exact s2.trans (le_max_left _ _)
  have hQ : 0 ≤ max (Real.cos (α₀ + s₀)) (4 * circR α₀ ^ 3 * (1 + Real.cos α₀ ^ 2) * Real.sin (min s₁ (π / 2)) - Real.cos (α₁ + s₁)) := by
    rcases le_total (α₀ + s₀) (π / 2) with h | h
    · exact (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h4 : Real.cos (α₁ + s₁) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      have h5 : 0 ≤ 4 * circR α₀ ^ 3 * (1 + Real.cos α₀ ^ 2) * Real.sin (min s₁ (π / 2)) := by positivity
      linarith
  have hm : 0 ≤ max 0 (-Real.cos (2 * α₁ + s₁)) := le_max_left _ _
  simp only [boundA]
  refine add_nonneg (add_nonneg (add_nonneg (longCost_nonneg hC hF c3 hQ) (sideCost_nonneg hC c1 c11 K1)) (sideCost_nonneg hC c2 c21 K2)) ?_
  refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (mul_nonneg (by norm_num) ?_) hm)
  · exact add_nonneg (add_nonneg (mul_nonneg K1 c2) (mul_nonneg (mul_nonneg (by norm_num) H1) H2)) (mul_nonneg c1 K2)
  · exact add_nonneg (mul_nonneg H1 c2) (mul_nonneg c1 H2)

/- ### Margins along a line -/

/-- The margins `m₀`, `m₁` at the ends leave `m` in between, when `L` is lost: at a leaf both have the surplus `L`; on a line that starts with
the surplus 0 the other end has the surplus `4L`. -/
def Ends (m m₀ m₁ L : ℝ) : Prop := (m + L ≤ m₀ ∧ m + L ≤ m₁) ∨ (m ≤ m₀ ∧ m + 4 * L ≤ m₁)

theorem Ends.le {m m₀ m₁ L M p q x : ℝ} (h : Ends m m₀ m₁ L) (hpq : p < q) (h0 : p ≤ x) (h1 : x ≤ q) (hM : 0 ≤ M)
    (hL : (q - p) ^ 2 / 8 * M ≤ L) : m ≤ ((q - x) * m₀ + (x - p) * m₁) / (q - p) - M * ((x - p) * (q - x)) / 2 := by
  have hw : 0 < q - p := by linarith
  have a0 : 0 ≤ x - p := by linarith
  have a1 : 0 ≤ q - x := by linarith
  rw [le_sub_iff_add_le, le_div_iff₀ hw]
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have e1 := mul_le_mul_of_nonneg_left h2 a1
    have e2 := mul_le_mul_of_nonneg_left h3 a0
    have e3 : M * ((x - p) * (q - x)) / 2 ≤ L := by
      refine le_trans ?_ hL
      nlinarith [mul_nonneg hM (sq_nonneg ((x - p) - (q - x)))]
    have e4 := mul_le_mul_of_nonneg_right e3 hw.le
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_left h2 a1
    have e2 := mul_le_mul_of_nonneg_left h3 a0
    have e3 := mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) a0)
    have e4 : M * ((x - p) * (q - x)) / 2 * (q - p) ≤ 4 * (x - p) * ((q - p) ^ 2 / 8 * M) := by
      have e5 : 0 ≤ M * (x - p) * (q - p) * (x - p) := by positivity
      nlinarith
    nlinarith

/- ### Claims in real coordinates -/

/-- The claim about the shape `α = 30° + x`, `A₁ = α + y`, `A₂ = α + z`. -/
def RClaim (Φ : ℝ² → ℝ² → ℝ) (x y z m : ℝ) : Prop := Claim Φ (π / 6 + x) (π / 6 + x + y) (π / 6 + x + z) m

theorem RClaim.mono {Φ : ℝ² → ℝ² → ℝ} {x y z m m' : ℝ} (h : RClaim Φ x y z m) (hm : m' ≤ m) : RClaim Φ x y z m' :=
  E99Hoop.PairCert.Claim.mono h hm

/-- A line on which `b₁` varies. -/
theorem lineU {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hB : LineBLemma ws C) {x y₀ y₁ y z m m₀ m₁ L : ℝ} (hx : 0 ≤ x)
    (hy₀ : 0 ≤ y₀) (hyy : y₀ < y₁) (hz : 0 ≤ z) (hsum : 3 * x + y₁ + z ≤ π / 2) (hL : (y₁ - y₀) ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ L)
    (he : Ends m m₀ m₁ L) (c0 : RClaim (tablePhi ws) x y₀ z m₀) (c1 : RClaim (tablePhi ws) x y₁ z m₁) (h0 : y₀ ≤ y) (h1 : y ≤ y₁) :
    RClaim (tablePhi ws) x y z m := by
  have hpi := Real.pi_pos
  have h := hB (π / 6 + x) (π / 6 + x + z) (π / 6 + x + y₀) (π / 6 + x + y₁) m₀ m₁ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) c0 c1 (π / 6 + x + y) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  refine he.le (by linarith) (by linarith) (by linarith) (boundB_nonneg hC (circR_nonneg (by linarith) (by linarith)).1) ?_
  rw [show π / 6 + x + y₁ - (π / 6 + x + y₀) = y₁ - y₀ by ring]
  exact hL

/-- A line on which `b₂` varies: the angles turned round, `A₃` falls while `A₂` grows. -/
theorem lineV {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hB : LineBLemma ws C) {x y z₀ z₁ z m m₀ m₁ L : ℝ} (hx : 0 ≤ x)
    (hz₀ : 0 ≤ z₀) (hzz : z₀ < z₁) (hy : 0 ≤ y) (hsum : 3 * x + y + z₁ ≤ π / 2) (hL : (z₁ - z₀) ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ L)
    (he : Ends m m₀ m₁ L) (c0 : RClaim (tablePhi ws) x y z₀ m₀) (c1 : RClaim (tablePhi ws) x y z₁ m₁) (h0 : z₀ ≤ z) (h1 : z ≤ z₁) :
    RClaim (tablePhi ws) x y z m := by
  have hpi := Real.pi_pos
  have turn : ∀ ζ μ : ℝ, RClaim (tablePhi ws) x y ζ μ →
      Claim (tablePhi ws) (π / 6 + x) (π - (π / 6 + x + y) - (π / 6 + x + ζ)) (π / 6 + x + y) μ := by
    intro ζ μ hc
    have h2 := (E99Hoop.PairCert.Claim.rot (E99Hoop.PairCert.Claim.rot hc))
    rwa [show π - (π / 6 + x + ζ) - (π - (π / 6 + x + y) - (π / 6 + x + ζ)) = π / 6 + x + y by ring] at h2
  have h := hB (π / 6 + x) (π / 6 + x + y) (π - (π / 6 + x + y) - (π / 6 + x + z₁)) (π - (π / 6 + x + y) - (π / 6 + x + z₀)) m₁ m₀ (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (turn _ _ c1) (turn _ _ c0) (π - (π / 6 + x + y) - (π / 6 + x + z)) (by linarith)
    (by linarith)
  have h2 := E99Hoop.PairCert.Claim.rot h
  rw [show π - (π - (π / 6 + x + y) - (π / 6 + x + z)) - (π / 6 + x + y) = π / 6 + x + z by ring] at h2
  refine E99Hoop.PairCert.Claim.mono h2 ?_
  have h3 := he.le hzz h0 h1 (boundB_nonneg hC (circR_nonneg (by linarith : π / 6 ≤ π / 6 + x) (by linarith)).1) hL
  refine h3.trans (le_of_eq ?_)
  rw [show π - (π / 6 + x + y) - (π / 6 + x + z₀) - (π - (π / 6 + x + y) - (π / 6 + x + z₁)) = z₁ - z₀ by ring]
  ring

/-- **A face:** from the four corners of `[y₀, y₁] × [z₀, z₁]` to its points. -/
theorem face {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hB : LineBLemma ws C) {x y₀ y₁ y z₀ z₁ z : ℝ}
    {m n₀ n₁ m₀₀ m₁₀ m₀₁ m₁₁ LU LV : ℝ} (hx : 0 ≤ x) (hy₀ : 0 ≤ y₀) (hyy : y₀ < y₁) (hz₀ : 0 ≤ z₀) (hzz : z₀ < z₁)
    (hsum : 3 * x + y₁ + z₁ ≤ π / 2) (hLU : (y₁ - y₀) ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ LU)
    (hLV : (z₁ - z₀) ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ LV) (e0 : Ends n₀ m₀₀ m₁₀ LU) (e1 : Ends n₁ m₀₁ m₁₁ LU) (e : Ends m n₀ n₁ LV)
    (c00 : RClaim (tablePhi ws) x y₀ z₀ m₀₀) (c10 : RClaim (tablePhi ws) x y₁ z₀ m₁₀) (c01 : RClaim (tablePhi ws) x y₀ z₁ m₀₁)
    (c11 : RClaim (tablePhi ws) x y₁ z₁ m₁₁) (hy0 : y₀ ≤ y) (hy1 : y ≤ y₁) (hz0 : z₀ ≤ z) (hz1 : z ≤ z₁) : RClaim (tablePhi ws) x y z m :=
  lineV hC hB hx hz₀ hzz (hy₀.trans hy0) (by linarith) hLV e
    (lineU hC hB hx hy₀ hyy hz₀ (by linarith) hLU e0 c00 c10 hy0 hy1)
    (lineU hC hB hx hy₀ hyy (hz₀.trans hzz.le) hsum hLU e1 c01 c11 hy0 hy1) hz0 hz1

end

end E99Hoop.Sound.Tree_
