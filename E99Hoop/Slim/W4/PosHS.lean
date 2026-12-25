module

public import E99Hoop.Slim.W4.PackH
public import E99Hoop.Slim.W4.PosGS

@[expose] public section

/-!
# The finer test is right on a pack with the turn slow

`posD_sound`: as `posG_sound` of `PosGS.lean`, for the rows cut by `2^17`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.H

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part)
open E99Hoop.Slim.S02.Lev

private theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff

variable {n : ℕ}

theorem xOKN_eq (R R1 R2 R3 I1 I2 I3 : ℕ) : xOKN (cmD n) R R1 R2 R3 I1 I2 I3 = xOKN (cmOf n) R R1 R2 R3 I1 I2 I3 := by
  have h : okN (cmD n) = okN (cmOf n) := by funext x; unfold okN; rw [cm_tp]
  unfold xOKN ok4N ok2N
  rw [h]

set_option maxHeartbeats 2000000 in
/-- The 24 positions `x`, for rows of 24 bits. -/
theorem xOKD_lt {R R1 R2 R3 I1 I2 I3 : ℕ} {c0 : ℤ} {a0 a1 a2 a3 b1 b2 b3 : ℕ → ℕ → ℤ}
    (hR : Ge n R (32312 * 64) (fun j y => 32312 * a0 j y + c0) (-(32312 * 8388608) + 1374389534720) (32312 * 8388608 + 3023656976384))
    (h1 : Ge n R1 4 a1 (-8388608) 8388608) (h2 : Ge n R2 16 a2 (-8388608) 8388608) (h3 : Ge n R3 1 a3 (-8388608) 8388608)
    (k1 : Ge n I1 4 b1 (-8388608) 8388608) (k2 : Ge n I2 16 b2 (-8388608) 8388608) (k3 : Ge n I3 1 b3 (-8388608) 8388608)
    (ok : xOKN (cmOf n) R R1 R2 R3 I1 I2 I3 = true) {j y : ℕ} (hj : j < n) (hy : y < 24) {x : ℕ} (hx : x < 24) :
    c0 + 32312 * a0 j y + (ctv x * a1 j y + ctv (2 * x) * a2 j y + ctv (3 * x) * a3 j y) - (snv x * b1 j y + snv (2 * x) * b2 j y + snv (3 * x) * b3 j y) < 2 ^ 41 := by
  simp only [xOKN, andB_iff] at ok
  obtain ⟨o0, o6, o1, o2, o3, o4, o5⟩ := ok
  have f0 := ok2N_lt (hR.add (h2.mul 32312)) ((h1.mul 32312).add (h3.mul 32312)) (by norm_num) o0 j hj y hy
  have f6 := ok2N_lt (hR.sub (h2.mul 32312) (by norm_num)) ((k1.mul 32312).sub (k3.mul 32312) (by norm_num)) (by norm_num) o6 j hj y hy
  have f1 := ok4N_lt (hR.add (h2.mul 27983)) ((h1.mul 31211).add (h3.mul 22848)) (k2.mul 16156) ((k1.mul 8363).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o1 j hj y hy
  have f2 := ok4N_lt (hR.add (h2.mul 16156)) (h1.mul 27983) (k2.mul 27983) ((k1.mul 16156).add (k3.mul 32312)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) o2 j hj y hy
  have f3 := ok4N_lt hR ((h1.mul 22848).sub (h3.mul 22848) (by norm_num)) (k2.mul 32312) ((k1.mul 22848).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o3 j hj y hy
  have f4 := ok4N_lt (hR.sub (h2.mul 16156) (by norm_num)) ((h1.mul 16156).sub (h3.mul 32312) (by norm_num)) (k2.mul 27983) (k1.mul 27983) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) o4 j hj y hy
  have f5 := ok4N_lt (hR.sub (h2.mul 27983) (by norm_num)) ((h1.mul 8363).sub (h3.mul 22848) (by norm_num)) (k2.mul 16156) ((k1.mul 31211).sub (k3.mul 22848) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) o5 j hj y hy
  simp only [Nat.cast_ofNat] at f0 f6 f1 f2 f3 f4 f5
  interval_cases x <;> norm_num [ctv, snv] <;> linarith [f0.1, f0.2, f6.1, f6.2, f1.1.1, f1.1.2, f1.2.1, f1.2.2, f2.1.1, f2.1.2, f2.2.1, f2.2.2, f3.1.1, f3.1.2, f3.2.1, f3.2.2,
    f4.1.1, f4.1.2, f4.2.1, f4.2.2, f5.1.1, f5.1.2, f5.2.1, f5.2.2]

section Test

variable {gs : List (List PairCert.Wave)} {Z a θ : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}

theorem rD_Ge (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) {im : Bool} {p st g : ℕ} (hg : 1 ≤ g) (hl : (gs.getD p []).length ≤ 8) (hs : st + (gs.getD p []).length ≤ 15)
    (hq : ∀ w ∈ gs.getD p [], w.q < 4)
    (hy : ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143) :
    Ge n (rD (cmD n) gs Z im p st g) g (fun j y => (rvN d (tNG im (gs.getD p []) st) j y + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 := by
  have hT : (tNG im (gs.getD p []) st).length ≤ 16 := by rw [tNG_len]; omega
  have hm := tNG_mem im (gs.getD p []) st
  have hk : ∀ t ∈ tNG im (gs.getD p []) st, t.k < 30 := fun t ht => by have := (hm t ht).1; omega
  have hqt : ∀ t ∈ tNG im (gs.getD p []) st, t.q < 4 := fun t ht => by obtain ⟨w, hw, e⟩ := (hm t ht).2; rw [e]; exact hq w hw
  have hdb : ∀ k < 30, ∀ j < n, |d k j| ≤ 2 ^ 22 := fun k hk j hj => by
    have h1 := hu0 (32 * j + k) (by omega)
    have h2 := hu1 (32 * j + k) (by omega)
    rw [hd k hk j hj] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hr : ∀ j < n, ∀ y < 24, |rvN d (tNG im (gs.getD p []) st) j y| ≤ 2 ^ 40 := fun j hj y hy' => by
    have h1 := list_abs (M := 2 ^ 22) (fun t : Tn => d t.k j) (fun t : Tn => (fN t y).z) (tNG im (gs.getD p []) st) (fun t ht => hdb _ (hk t ht) j hj) (by norm_num)
    rw [tNG_abs] at h1
    have h2 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by exact_mod_cast hy y hy'
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 22 * 262143 := by linarith
      _ ≤ 2 ^ 40 := by norm_num
  have e : rD (cmD n) gs Z im p st g = cutD (cmD n) g (rowN (cmD n) Z (tNG im (gs.getD p []) st)) := by rw [rD, nthL_eq]
  refine ⟨?_, fun j hj y hy' => ?_⟩
  · rw [e, cutD_val hn hg hr (rowD_val hn hZ hu0 hu1 hd hT hk hqt)]
  · have h1 := abs_le.1 (hr j hj y hy')
    norm_num at h1 ⊢
    omega

theorem cut_mulD (r c : ℤ) : r * c ≤ 2 ^ 17 * (((r + 2 ^ 16) / 2 ^ 17) * c) + 2 ^ 16 * |c| := by
  have h1 : -2 ^ 16 ≤ r - 2 ^ 17 * ((r + 2 ^ 16) / 2 ^ 17) ∧ r - 2 ^ 17 * ((r + 2 ^ 16) / 2 ^ 17) ≤ 2 ^ 16 := by norm_num; omega
  have h2 : (r - 2 ^ 17 * ((r + 2 ^ 16) / 2 ^ 17)) * c ≤ 2 ^ 16 * |c| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 h1) (abs_nonneg _))
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The finer test is right**, on a pack with the turn slow. -/
theorem posD_sound (hn : 0 < n) (hg : rowsN gs = true) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posD n gs Z a θ = true) :
    ∀ x y j : ℕ, x < 24 → y < 24 → j < n → Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j + 32312 * a ≤ θ := by
  intro x y j hx hy hj
  obtain ⟨g0, g1, g2, g3, hgs, h15, hrow⟩ := rowsN_iff hg
  have s0 : slot0 gs 0 = 0 := by simp [slot0]
  have s1 : slot0 gs 1 = g0.length := by simp [slot0, hgs]
  have s2 : slot0 gs 2 = g0.length + g1.length := by simp [slot0, hgs]
  have s3 : slot0 gs 3 = g0.length + g1.length + g2.length := by simp [slot0, hgs, add_assoc]
  have d0 : gs.getD 0 [] = g0 := by rw [hgs]; rfl
  have d1 : gs.getD 1 [] = g1 := by rw [hgs]; rfl
  have d2 : gs.getD 2 [] = g2 := by rw [hgs]; rfl
  have d3 : gs.getD 3 [] = g3 := by rw [hgs]; rfl
  have d4 : waveNum gs 4 = 0 := by rw [hgs]; rfl
  have t1 : lenL (nthL List.nil gs 0) = g0.length := by rw [lenL_len, nthL_eq, d0]
  have t2 : Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)) = g0.length + g1.length := by rw [t1, lenL_len, nthL_eq, d1]; rfl
  have t3 : Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)) = g0.length + g1.length + g2.length := by
    rw [t2, lenL_len, nthL_eq, d2]; rfl
  have h' : andB (andB (Nat.ble 1374389534720 (c0D a θ)) (Nat.ble (c0D a θ) 3023656976384))
      (xOKN (cmD n) (Nat.add (Nat.mul 32312 (rD (cmD n) gs Z false 0 0 64)) (Nat.mul (c0D a θ) (cmD n).on)) (rD (cmD n) gs Z false 1 g0.length 4)
        (rD (cmD n) gs Z false 2 (g0.length + g1.length) 16) (rD (cmD n) gs Z false 3 (g0.length + g1.length + g2.length) 1)
        (rD (cmD n) gs Z true 1 g0.length 4) (rD (cmD n) gs Z true 2 (g0.length + g1.length) 16) (rD (cmD n) gs Z true 3 (g0.length + g1.length + g2.length) 1)) = true := by
    rw [← t3, ← t2, ← t1]; exact h
  rw [xOKN_eq] at h'
  obtain ⟨hc, hx'⟩ := andB_iff.1 h'
  obtain ⟨hc1, hc2⟩ := andB_iff.1 hc
  have hc1 := Nat.le_of_ble_eq_true hc1
  have hc2 := Nat.le_of_ble_eq_true hc2
  have hK : (2 : ℤ) ^ 17 * (c0D a θ : ℕ) ≥ 288230386750259200 + 32312 * a - θ - 131071 := by
    have e : c0D a θ = (288230386750259200 + 32312 * a - θ) / 131072 := by
      show Nat.shiftRight (Nat.sub (Nat.add 288230386750259200 (Nat.mul 32312 a)) θ) 17 = _
      rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]; rfl
    rw [e] at hc1 ⊢
    push_cast
    omega
  obtain ⟨w0, q0, y0⟩ := hrow 0 (by norm_num)
  obtain ⟨w1, q1, y1⟩ := hrow 1 (by norm_num)
  obtain ⟨w2, q2, y2⟩ := hrow 2 (by norm_num)
  obtain ⟨w3, q3, y3⟩ := hrow 3 (by norm_num)
  have l0 : (gs.getD 0 []).length = g0.length := by rw [d0]
  have l1 : (gs.getD 1 []).length = g1.length := by rw [d1]
  have l2 : (gs.getD 2 []).length = g2.length := by rw [d2]
  have l3 : (gs.getD 3 []).length = g3.length := by rw [d3]
  have R0 := rD_Ge (Z := Z) (im := false) (p := 0) (st := 0) (g := 64) hn hZ hu0 hu1 hd (by norm_num) w0 (by omega) q0 y0
  have R1 := rD_Ge (Z := Z) (im := false) (p := 1) (st := g0.length) (g := 4) hn hZ hu0 hu1 hd (by norm_num) w1 (by omega) q1 y1
  have R2 := rD_Ge (Z := Z) (im := false) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hu0 hu1 hd (by norm_num) w2 (by omega) q2 y2
  have R3 := rD_Ge (Z := Z) (im := false) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hu0 hu1 hd (by norm_num) w3 (by omega) q3 y3
  have I1 := rD_Ge (Z := Z) (im := true) (p := 1) (st := g0.length) (g := 4) hn hZ hu0 hu1 hd (by norm_num) w1 (by omega) q1 y1
  have I2 := rD_Ge (Z := Z) (im := true) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hu0 hu1 hd (by norm_num) w2 (by omega) q2 y2
  have I3 := rD_Ge (Z := Z) (im := true) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hu0 hu1 hd (by norm_num) w3 (by omega) q3 y3
  have hon : Ge n (Nat.mul (c0D a θ) (cmD n).on) 0 (fun _ _ => (c0D a θ : ℤ)) (c0D a θ) (c0D a θ) := by
    refine ⟨?_, fun _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩
    have e : (cmD n).on = rep 42 24 * rep 1024 n := by
      show Nat.mul (repS 42 24) (repR n n) = _
      rw [repS_eq, repR_eq]; rfl
    rw [pn_const, Nat.mul_eq, Nat.cast_mul, e, Nat.cast_mul]; ring
  have hR := ((R0.mul 32312).add hon).mono (G' := 32312 * 64) (w' := fun j y => 32312 * ((rvN d (tNG false (gs.getD 0 []) 0) j y + 2 ^ 16) / 2 ^ 17) + (c0D a θ : ℤ))
    (lo' := -(32312 * 8388608) + 1374389534720) (hi' := 32312 * 8388608 + 3023656976384) (by norm_num)
    (by have : (1374389534720 : ℤ) ≤ (c0D a θ : ℕ) := by exact_mod_cast hc1
        norm_num; linarith)
    (by have : ((c0D a θ : ℕ) : ℤ) ≤ 3023656976384 := by exact_mod_cast hc2
        norm_num; linarith) (fun _ _ _ _ => by norm_num)
  have fin := xOKD_lt hR (R1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (R2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (R3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (I2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) hx' hj hy hx
  have z0 := hz 0 (by norm_num)
  have z1 := hz 1 (by norm_num)
  have z2 := hz 2 (by norm_num)
  have z3 := hz 3 (by norm_num)
  rw [s0] at z0; rw [s1] at z1; rw [s2] at z2; rw [s3] at z3
  have V : Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j =
      rvN d (tNG false (gs.getD 0 []) 0) j y * ctv 0 +
      (rvN d (tNG false (gs.getD 1 []) g0.length) j y * ctv x + rvN d (tNG true (gs.getD 1 []) g0.length) j y * -snv x) +
      (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y * ctv (2 * x) + rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y * -snv (2 * x)) +
      (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y * ctv (3 * x) +
        rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y * -snv (3 * x)) := by
    rw [rvN_re z0 hj, rvN_re z1 hj, rvN_im z1 hj, rvN_re z2 hj, rvN_im z2 hj, rvN_re z3 hj, rvN_im z3 hj]
    have s00 : snv 0 = 0 := by decide
    have y4 : Yint gs (ctN 32312 24) (snN 32312 24) z 4 y j = (0, 0) := by simp only [Yint, d4, Finset.range_zero, Finset.sum_empty]
    rw [Vint, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, y4]
    simp only [ctN_eq, snN_eq, zero_mul, one_mul, s00]
    ring
  have c0' := cut_mulD (rvN d (tNG false (gs.getD 0 []) 0) j y) (ctv 0)
  have c1 := cut_mulD (rvN d (tNG false (gs.getD 1 []) g0.length) j y) (ctv x)
  have c2 := cut_mulD (rvN d (tNG true (gs.getD 1 []) g0.length) j y) (-snv x)
  have c3 := cut_mulD (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y) (ctv (2 * x))
  have c4 := cut_mulD (rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y) (-snv (2 * x))
  have c5 := cut_mulD (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y) (ctv (3 * x))
  have c6 := cut_mulD (rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y) (-snv (3 * x))
  have hs := scal_sum x hx
  rw [abs_neg] at c2 c4 c6
  have ct0 : ctv 0 = 32312 := by decide
  rw [V]
  rw [ct0] at c0' hs ⊢
  generalize (rvN d (tNG false (gs.getD 0 []) 0) j y + 2 ^ 16) / 2 ^ 17 = A0 at *
  generalize (rvN d (tNG false (gs.getD 1 []) g0.length) j y + 2 ^ 16) / 2 ^ 17 = A1 at *
  generalize (rvN d (tNG true (gs.getD 1 []) g0.length) j y + 2 ^ 16) / 2 ^ 17 = B1 at *
  generalize (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y + 2 ^ 16) / 2 ^ 17 = A2 at *
  generalize (rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y + 2 ^ 16) / 2 ^ 17 = B2 at *
  generalize (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y + 2 ^ 16) / 2 ^ 17 = A3 at *
  generalize (rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y + 2 ^ 16) / 2 ^ 17 = B3 at *
  have c0'' : (32312 : ℤ) = |32312| := by norm_num
  rw [← c0''] at hs
  norm_num at c0' c1 c2 c3 c4 c5 c6 fin hK ⊢
  linarith [hs, c0', c1, c2, c3, c4, c5, c6, fin, hK]

end Test

end E99Hoop.Slim.W4.H
