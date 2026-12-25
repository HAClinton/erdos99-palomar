module

public import E99Hoop.Slim.S04.Tip5NumDef
public import E99Hoop.Slim.S04.PanNum

@[expose] public section

/-!
# The numbers of a panel near a tip are right

`panErrTB_ok`: the kernel's test `panErrTB` (`Tip5NumDef.lean`) gives `Pan.ErrT`. New against `PanNum.lean`: `sTopN_eq` (the greatest `b₁ + b₂`), `regB_ok` (the region),
`bd_eq` (`K.bd` is a whole number of units), `e1T_ok` (the error in the turn), `err_okT` (the sum); the sides are `Num_.sideB_ok`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04.Tip5

noncomputable section

namespace TNum_

open Num_

theorem sTopN_eq (p : Pan) : sTopN p = sTop p := by
  unfold sTop sTopN Pan.toRec
  by_cases k0 : p.kind = 0
  · rw [ifN_true (by rw [k0]; rfl), if_pos k0]
    show p.g * (p.j₁ + p.k₁ + 2) = p.g * (p.j₁ + 1) + p.g * (p.k₁ + 1)
    ring
  · rw [ifN_false fun h => k0 (Nat.eq_of_beq_eq_true h), if_neg k0]
    by_cases k1 : p.kind = 1
    · rw [ifN_true (by rw [k1]; rfl), if_pos k1]
      show p.g * 5 = p.g * 2 + p.g * 3
      ring
    · rw [ifN_false fun h => k1 (Nat.eq_of_beq_eq_true h), if_neg k1]
      show p.g * (p.j₀ + p.k₀) = p.g * p.j₀ + p.g * p.k₀
      ring

theorem small_ang {x : ℕ} (h : 30 * x ≤ 1048576) : ang x ≤ π / 180 := by
  have h' : (30 : ℝ) * x ≤ 1048576 := by exact_mod_cast h
  have e : ang x = π / 180 * (30 * x / 1048576) := by
    unfold ang
    ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by norm_num)).2 h')

theorem large_ang {x : ℕ} (h : 4194304 ≤ 5 * x) : 2 * π / 15 ≤ ang x := by
  have h' : (4194304 : ℝ) ≤ 5 * x := by exact_mod_cast h
  have e : ang x = 2 * π / 15 * (5 * x / 4194304) := by
    unfold ang
    ring
  rw [e]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div (by norm_num)).2 h')

theorem regB_ok {K : TipK} {a S : ℕ} (h : regB K a S = true) : K.Reg (π / 6 + ang a) (ang S) := by
  unfold TipK.Reg
  unfold regB at h
  by_cases hz : K.zero = true
  · rw [if_pos hz]
    rw [hz] at h
    have h1 : andB (Nat.ble (Nat.mul 30 a) 1048576) (Nat.ble (Nat.mul 30 S) 1048576) = true := h
    rw [andB_iff, ble_iff, ble_iff] at h1
    exact ⟨by linarith [small_ang h1.1], small_ang h1.2⟩
  · rw [if_neg hz]
    rw [Bool.not_eq_true] at hz
    rw [hz] at h
    have h1 : Nat.ble 4194304 (Nat.mul 5 a) = true := h
    linarith [large_ang (ble_iff.1 h1)]

/-- The bound is a whole number of units. -/
theorem bd_eq (K : TipK) {a : ℕ} (S : ℕ) (ha : a ≤ 1048576) : K.bd (π / 6 + ang a) (ang S) = ang (numT K a S) := by
  have e1 : K.da (π / 6 + ang a) = ang (ifN K.zero a (Nat.sub 1048576 a)) := by
    unfold TipK.da
    by_cases h : K.zero = true
    · rw [if_pos h, ifN_true h]
      ring
    · rw [if_neg h, ifN_false h]
      have e2 : ang (1048576 - a) + ang a = π / 6 := by rw [← ang_plus, Nat.sub_add_cancel ha, ang_30]
      have e3 : ang (Nat.sub 1048576 a) = ang (1048576 - a) := rfl
      rw [e3]
      linarith
  have e2 : numT K a S = K.ka * ifN K.zero a (Nat.sub 1048576 a) + K.kb * S := rfl
  rw [e2]
  unfold TipK.bd
  rw [e1]
  generalize ifN K.zero a (Nat.sub 1048576 a) = x
  unfold ang
  push_cast
  ring

/-- **The error in the turn.** -/
theorem e1T_ok (V : ℕ) {n : ℕ} (hn : 0 < n) : 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * ang V ≤ (e1T V n : ℝ) * uu := by
  have hu := uu_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have t : ((714047602499 * V * 2 ^ 140 : ℕ) : ℝ) / ((28800000000 * n ^ 4 : ℕ) : ℝ) ≤ (e1T V n : ℝ) :=
    succ_div (714047602499 * V * 2 ^ 140) (28800000000 * n ^ 4) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t hu.le)
  have hA : ang V ≤ 31416 / 60000 * ((V : ℝ) / 2 ^ 20) := by
    unfold ang
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) (by positivity)
  have hX : 0 ≤ 35 / 1152 * ang V / (n : ℝ) ^ 4 := by
    have := ang_nonneg V
    positivity
  calc 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * ang V = (2 * π) ^ 4 * (35 / 1152 * ang V / (n : ℝ) ^ 4) := by ring
    _ ≤ 155854546 / 100000 * (35 / 1152 * ang V / (n : ℝ) ^ 4) := mul_le_mul_of_nonneg_right pi4 hX
    _ = 155854546 / 100000 * (35 / 1152) / (n : ℝ) ^ 4 * ang V := by ring
    _ ≤ 155854546 / 100000 * (35 / 1152) / (n : ℝ) ^ 4 * (31416 / 60000 * ((V : ℝ) / 2 ^ 20)) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = _ := by
        unfold uu
        push_cast
        ring

/- ### The sum of the errors -/

theorem err_okT {K : TipK} {a S n g kx ky ν M1 M3 m m' : ℕ} (ha : a ≤ 1048576) (hn : 0 < n)
    (h : m' * 2 ^ 100 + e1T (numT K a S) n + e2N (9 * kx + ν * ky) g (M1 + M3) ≤ m * 2 ^ 100) :
    (m' : ℝ) / 2 ^ 60 + errT (K.bd (π / 6 + ang a) (ang S)) ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) n (2 * ang g) ((kx : ℝ) / 1152) ((ν : ℝ) / 9) ((ky : ℝ) / 1152) ≤
      (m : ℝ) / 2 ^ 60 := by
  have hu := uu_pos
  have h1 : ((m' * 2 ^ 100 : ℕ) : ℝ) + (e1T (numT K a S) n : ℝ) + (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) ≤ ((m * 2 ^ 100 : ℕ) : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.2 h
  have h2 := mul_le_mul_of_nonneg_right h1 hu.le
  rw [add_mul, add_mul, units60, units60] at h2
  have t1 := e1T_ok (numT K a S) hn
  have t2 : 5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * (2 * ang g) ^ 4 * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) ≤
      (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) * uu := by
    have t : ((779272730 * (9 * kx + ν * ky) * g ^ 4 * (M1 + M3) : ℕ) : ℝ) / ((4031078400000 * 2 ^ 20 : ℕ) : ℝ) ≤ (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) :=
      succ_div (779272730 * (9 * kx + ν * ky) * g ^ 4 * (M1 + M3)) (4031078400000 * 2 ^ 20) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right t hu.le)
    have hX : 0 ≤ 5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * ((g : ℝ) ^ 4 / (1296 * 2 ^ 80)) * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) := by positivity
    calc _ = (2 * π) ^ 4 * (5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * ((g : ℝ) ^ 4 / (1296 * 2 ^ 80)) * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100)) := by
          unfold ang
          ring
      _ ≤ 155854546 / 100000 * (5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * ((g : ℝ) ^ 4 / (1296 * 2 ^ 80)) * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100)) :=
          mul_le_mul_of_nonneg_right pi4 hX
      _ = _ := by
          unfold uu
          push_cast
          ring
  rw [bd_eq K S ha]
  unfold errT
  linarith

end TNum_

open Num_ TNum_

/-- **The test of the numbers of a panel near a tip is right.** -/
theorem panErrTB_ok {C : StepConst} {cn : KConst} (hc : cn.Is C) {K : TipK} {p : Pan} {n1 n3 m' : ℕ} (h : panErrTB cn K p n1 n3 m' = true) : p.ErrT C K m' := by
  unfold panErrTB at h
  simp only [letN_eq, andB_iff] at h
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, h1, h2⟩ := h
  have g3' : p.a ≤ 1048576 := ble_iff.1 g3
  have hs := sin_half (a := p.a) (by omega)
  have e : π / 6 + ang p.a = ang (1048576 + p.a) := by rw [ang_plus, ang_30]
  have hsa : |((csU (Nat.add 1048576 p.a)).s : ℝ) * uu - Real.sin (π / 6 + ang p.a)| ≤ 512 * uu := by
    rw [e]
    exact (parts_of_norm (csU_err (x := 1048576 + p.a) (by omega))).2
  obtain ⟨hL, hL1⟩ : Lw (loN (csU (Nat.add 1048576 p.a)).s) (Real.sin (π / 6 + ang p.a)) ∧ 1 ≤ loN (csU (Nat.add 1048576 p.a)).s := saN_ok (by omega)
  have hU := up_upN hsa (by linarith)
  have hR := ovN_up up_one hL hL1
  have hR1 : circR (π / 6 + ang p.a) ≤ 1 := by
    unfold circR
    rw [div_le_one (by linarith)]
    linarith
  have hr := lw_un lw_DD hU (by linarith)
  have hlev : Lev (Real.sin (π / 6 + ang p.a)) (circR (π / 6 + ang p.a)) (loN (csU (Nat.add 1048576 p.a)).s) (upN (csU (Nat.add 1048576 p.a)).s)
      (ovN (loN (csU (Nat.add 1048576 p.a)).s) DD) (Nat.sub DD (mulL (unN (upN (csU (Nat.add 1048576 p.a)).s) DD) (unN (upN (csU (Nat.add 1048576 p.a)).s) DD))) := by
    refine ⟨by linarith, rfl, hL, hL1, hU, hR, ?_⟩
    have h0 : 0 ≤ circR (π / 6 + ang p.a) := hR.1
    refine (up_one.sub (lw_mul hr hr)).le (by nlinarith) (le_trans (le_of_eq ?_) (le_max_right _ _))
    unfold circR
    ring
  obtain ⟨M1, s1, h3⟩ := sideB_ok hc hlev h2
  obtain ⟨M3, s3, h4⟩ := sideB_ok hc hlev h3
  have p20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have hn : 1 ≤ p.n := ble_iff.1 g1
  have g6' : 2 * p.a + p.g * (p.hx + p.hy) ≤ 4 * 1048576 := ble_iff.1 g6
  rw [minN_eq, maxN_eq] at s1
  unfold Pan.ErrT
  rw [p20, ← sTopN_eq p]
  exact ⟨hn, ble_iff.1 g2, g3', ble_iff.1 g4, ble_iff.1 g5, g6', regB_ok h1, (M1 : ℝ) / 2 ^ 100, (M3 : ℝ) / 2 ^ 100, by positivity, by positivity, s1, s3,
    err_okT g3' hn (ble_iff.1 h4)⟩

end

end E99Hoop.Slim.S04.Tip5
