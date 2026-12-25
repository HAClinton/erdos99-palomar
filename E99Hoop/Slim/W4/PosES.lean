module

public import E99Hoop.Slim.W4.CombE
public import E99Hoop.Slim.W4.ConvH

@[expose] public section

/-!
# The test with short products is right

* `rows_end`: from the seven cut rows to the value at every position `x`, whatever the exact rows are;
* `posE_sound`: the test on a pack with the turn slow; **`posGE_sound`**: the statement of `posGL_sound` for `posGE`, 30 products with numbers of 16 limbs.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.E

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part kwOf)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H

private theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The end of the test:** the exact rows `r`, `i` in, the value at the position `x` out. -/
theorem rows_end {a θ : ℕ} {r0 r1 r2 r3 i1 i2 i3 : ℕ → ℕ → ℤ} {N0 N1 N2 N3 M1 M2 M3 : ℕ}
    (R0 : Ge n N0 ((64 : ℕ) : ℤ) (fun j l => (r0 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (R1 : Ge n N1 ((4 : ℕ) : ℤ) (fun j l => (r1 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608)
    (R2 : Ge n N2 ((16 : ℕ) : ℤ) (fun j l => (r2 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (R3 : Ge n N3 ((1 : ℕ) : ℤ) (fun j l => (r3 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608)
    (I1 : Ge n M1 ((4 : ℕ) : ℤ) (fun j l => (i1 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (I2 : Ge n M2 ((16 : ℕ) : ℤ) (fun j l => (i2 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608)
    (I3 : Ge n M3 ((1 : ℕ) : ℤ) (fun j l => (i3 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (hc1 : 1374389534720 ≤ c0D a θ) (hc2 : c0D a θ ≤ 3023656976384)
    (ok : xOKN (cmOf n) (Nat.add (Nat.mul 32312 N0) (Nat.mul (c0D a θ) (cmD n).on)) N1 N2 N3 M1 M2 M3 = true) {j l x : ℕ} (hj : j < n) (hl : l < 24) (hx : x < 24) :
    r0 j l * ctv 0 + (r1 j l * ctv x + i1 j l * -snv x) + (r2 j l * ctv (2 * x) + i2 j l * -snv (2 * x)) + (r3 j l * ctv (3 * x) + i3 j l * -snv (3 * x)) + 32312 * a ≤ θ := by
  have hK : (2 : ℤ) ^ 17 * (c0D a θ : ℕ) ≥ 288230386750259200 + 32312 * a - θ - 131071 := by
    have e : c0D a θ = (288230386750259200 + 32312 * a - θ) / 131072 := by
      show Nat.shiftRight (Nat.sub (Nat.add 288230386750259200 (Nat.mul 32312 a)) θ) 17 = _
      rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]; rfl
    rw [e] at hc1 ⊢
    push_cast
    omega
  have hon : Ge n (Nat.mul (c0D a θ) (cmD n).on) 0 (fun _ _ => (c0D a θ : ℤ)) (c0D a θ) (c0D a θ) := by
    refine ⟨?_, fun _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩
    have e : (cmD n).on = rep 42 24 * rep 1024 n := by
      show Nat.mul (repS 42 24) (repR n n) = _
      rw [repS_eq, repR_eq]; rfl
    rw [pn_const, Nat.mul_eq, Nat.cast_mul, e, Nat.cast_mul]; ring
  have hR := ((R0.mul 32312).add hon).mono (G' := 32312 * 64) (w' := fun j l => 32312 * ((r0 j l + 2 ^ 16) / 2 ^ 17) + (c0D a θ : ℤ))
    (lo' := -(32312 * 8388608) + 1374389534720) (hi' := 32312 * 8388608 + 3023656976384) (by norm_num)
    (by have : (1374389534720 : ℤ) ≤ (c0D a θ : ℕ) := by exact_mod_cast hc1
        norm_num; linarith)
    (by have : ((c0D a θ : ℕ) : ℤ) ≤ 3023656976384 := by exact_mod_cast hc2
        norm_num; linarith) (fun _ _ _ _ => by norm_num)
  have fin := xOKD_lt hR (R1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (R2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (R3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (I2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) ok hj hl hx
  have c0' := cut_mulD (r0 j l) (ctv 0)
  have c1 := cut_mulD (r1 j l) (ctv x)
  have c2 := cut_mulD (i1 j l) (-snv x)
  have c3 := cut_mulD (r2 j l) (ctv (2 * x))
  have c4 := cut_mulD (i2 j l) (-snv (2 * x))
  have c5 := cut_mulD (r3 j l) (ctv (3 * x))
  have c6 := cut_mulD (i3 j l) (-snv (3 * x))
  have hs := scal_sum x hx
  rw [abs_neg] at c2 c4 c6
  have ct0 : ctv 0 = 32312 := by decide
  beta_reduce at fin
  rw [ct0] at c0' hs ⊢
  generalize (r0 j l + 2 ^ 16) / 2 ^ 17 = A0 at c0' fin
  generalize (r1 j l + 2 ^ 16) / 2 ^ 17 = A1 at c1 fin
  generalize (i1 j l + 2 ^ 16) / 2 ^ 17 = B1 at c2 fin
  generalize (r2 j l + 2 ^ 16) / 2 ^ 17 = A2 at c3 fin
  generalize (i2 j l + 2 ^ 16) / 2 ^ 17 = B2 at c4 fin
  generalize (r3 j l + 2 ^ 16) / 2 ^ 17 = A3 at c5 fin
  generalize (i3 j l + 2 ^ 16) / 2 ^ 17 = B3 at c6 fin
  have c0'' : (32312 : ℤ) = |32312| := by norm_num
  rw [← c0''] at hs
  norm_num at c0' c1 c2 c3 c4 c5 c6 fin hK ⊢
  linarith [hs, c0', c1, c2, c3, c4, c5, c6, fin, hK]

/- ### The rows of one group -/

theorem clE_abs (w : PairCert.Wave) (l : ℕ) :
    |clE w l| ≤ ((Nat.add (cosF w.q (if l ≤ 12 then l else l - 12)).v (sinF false w.q (if l ≤ 12 then l else l - 12)).v : ℕ) : ℤ) := by
  have hc : ∀ y, |ctv (w.q * y)| = ((cosF w.q y).v : ℤ) := fun y => by rw [← cosF_z, SIabs]
  have hs : ∀ y, |snv (w.q * y)| = ((sinF false w.q y).v : ℤ) := fun y => by
    have h := SIabs (sinF false w.q y)
    rw [sinF_z] at h
    simpa using h
  have p1 : ∀ y, (0 : ℤ) ≤ (cosF w.q y).v := fun _ => Int.natCast_nonneg _
  have p2 : ∀ y, (0 : ℤ) ≤ (sinF false w.q y).v := fun _ => Int.natCast_nonneg _
  rw [Nat.add_eq, Nat.cast_add]
  unfold clE
  split_ifs
  · rw [hc]; linarith [p2 l]
  · rw [hs]; linarith [p1 (l - 12)]
  · rw [abs_neg, hs]; linarith [p1 (l - 12)]

variable {Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {gs : List (List PairCert.Wave)}

theorem rowX_le (e j l : ℕ) : ∀ (g : List PairCert.Wave) (st : ℕ), (∀ i, st ≤ i → i < st + g.length → |d (2 * i + e) j| ≤ 2 ^ 22) →
    |rowX d e g st j l| ≤ 2 ^ 22 * ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q (if l ≤ 12 then l else l - 12)).v (sinF false w.q (if l ≤ 12 then l else l - 12)).v) g) : ℕ) : ℤ)
  | [], st, _ => by simp [rowX, gsum]
  | w :: g, st, h => by
    have h1 := rowX_le e j l g (st + 1) fun i h1 h2 => h i (by omega) (by simp only [List.length_cons]; omega)
    have h2 := h st le_rfl (by simp only [List.length_cons]; omega)
    have h3 := clE_abs w l
    have e1 : rowX d e (w :: g) st j l = d (2 * st + e) j * clE w l + rowX d e g (st + 1) j l := rfl
    have e2 : ∀ f : PairCert.Wave → ℕ, sumL (mapL f (w :: g)) = f w + sumL (mapL f g) := fun _ => rfl
    rw [e1, e2, Nat.cast_add, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rw [abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)

theorem ylE_lt {l : ℕ} (h : l < 24) : ylE l < 24 := by unfold ylE; split_ifs <;> omega

/-- Both rows of a group, cut. -/
theorem pair_Ge (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) {p st g : ℕ} (hg : 1 ≤ g) (hl : (gs.getD p []).length ≤ 8) (hs : st + (gs.getD p []).length ≤ 15)
    (hq : ∀ w ∈ gs.getD p [], w.q < 4)
    (hy : ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143) :
    Ge n (cutE (ceOf n) (cmD n) g (reE (ceOf n) (rowE (ceOf n) Z 0 (gs.getD p []) st) (rowE (ceOf n) Z 1 (gs.getD p []) st))) g
        (fun j l => (rvN d (tNG false (gs.getD p []) st) j (ylE l) + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 ∧
      Ge n (cutE (ceOf n) (cmD n) g (imE (ceOf n) (rowE (ceOf n) Z 0 (gs.getD p []) st) (rowE (ceOf n) Z 1 (gs.getD p []) st))) g
        (fun j l => (rvN d (tNG true (gs.getD p []) st) j (ylE l) + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 := by
  have hdb : ∀ k < 30, ∀ j < n, |d k j| ≤ 2 ^ 22 := fun k hk j hj => by
    have h1 := hu0 (32 * j + k) (by omega)
    have h2 := hu1 (32 * j + k) (by omega)
    rw [hd k hk j hj] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hU := rowE_val hn hZ hu0 hu1 hd (e := 0) (by norm_num) hl hs hq
  have hW := rowE_val hn hZ hu0 hu1 hd (e := 1) (by norm_num) hl hs hq
  have hx : ∀ e < 2, ∀ j < n, ∀ l < 24, |rowX d e (gs.getD p []) st j l| ≤ 2 ^ 40 := fun e he j hj l hl' => by
    have h1 := rowX_le (d := d) e j l (gs.getD p []) st fun i _ h2 => hdb _ (by omega) j hj
    have h2 := hy (if l ≤ 12 then l else l - 12) (by split_ifs <;> omega)
    have h3 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q (if l ≤ 12 then l else l - 12)).v (sinF false w.q (if l ≤ 12 then l else l - 12)).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by
      exact_mod_cast h2
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 22 * 262143 := by linarith
      _ ≤ 2 ^ 40 := by norm_num
  have hr : ∀ im : Bool, ∀ j < n, ∀ l < 24, |rvN d (tNG im (gs.getD p []) st) j (ylE l)| ≤ 2 ^ 40 := fun im j hj l hl' => by
    have hm := tNG_mem im (gs.getD p []) st
    have h1 := list_abs (M := 2 ^ 22) (fun t : Tn => d t.k j) (fun t : Tn => (fN t (ylE l)).z) (tNG im (gs.getD p []) st)
      (fun t ht => hdb _ (by have := (hm t ht).1; omega) j hj) (by norm_num)
    rw [tNG_abs] at h1
    have h2 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q (ylE l)).v (sinF false w.q (ylE l)).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by exact_mod_cast hy _ (ylE_lt hl')
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 22 * 262143 := by linarith
      _ ≤ 2 ^ 40 := by norm_num
  constructor
  · exact cutE_Ge hn hg (r := fun j l => rvN d (tNG false (gs.getD p []) st) j (ylE l)) (hr false)
      (reE_val (r := fun j l => rvN d (tNG false (gs.getD p []) st) j (ylE l)) hU hW (hx 0 (by norm_num)) (hx 1 (by norm_num)) (hr false) (fun j _ => (rel_re hq st j).1) (fun j _ => (rel_re hq st j).2))
  · exact cutE_Ge hn hg (r := fun j l => rvN d (tNG true (gs.getD p []) st) j (ylE l)) (hr true)
      (imE_val (r := fun j l => rvN d (tNG true (gs.getD p []) st) j (ylE l)) hU hW (hx 0 (by norm_num)) (hx 1 (by norm_num)) (hr true) (fun j _ => (rel_im hq st j).1) (fun j _ => (rel_im hq st j).2))

/- ### The test -/

variable {a θ : ℕ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}

/-- **The test with short products is right**, on a pack with the turn slow. -/
theorem posE_sound (hn : 0 < n) (hg : rowsN gs = true) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posE n gs Z a θ = true) :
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
      (xOKN (cmD n) (Nat.add (Nat.mul 32312 (cutE (ceOf n) (cmD n) 64 (reE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 0) 0) (rowE (ceOf n) Z 1 (nthL List.nil gs 0) 0)))) (Nat.mul (c0D a θ) (cmD n).on))
        (cutE (ceOf n) (cmD n) 4 (reE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 1) g0.length) (rowE (ceOf n) Z 1 (nthL List.nil gs 1) g0.length)))
        (cutE (ceOf n) (cmD n) 16 (reE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 2) (g0.length + g1.length)) (rowE (ceOf n) Z 1 (nthL List.nil gs 2) (g0.length + g1.length))))
        (cutE (ceOf n) (cmD n) 1 (reE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 3) (g0.length + g1.length + g2.length)) (rowE (ceOf n) Z 1 (nthL List.nil gs 3) (g0.length + g1.length + g2.length))))
        (cutE (ceOf n) (cmD n) 4 (imE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 1) g0.length) (rowE (ceOf n) Z 1 (nthL List.nil gs 1) g0.length)))
        (cutE (ceOf n) (cmD n) 16 (imE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 2) (g0.length + g1.length)) (rowE (ceOf n) Z 1 (nthL List.nil gs 2) (g0.length + g1.length))))
        (cutE (ceOf n) (cmD n) 1 (imE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 3) (g0.length + g1.length + g2.length))
          (rowE (ceOf n) Z 1 (nthL List.nil gs 3) (g0.length + g1.length + g2.length))))) = true := by
    rw [← t3, ← t2, ← t1]; exact h
  rw [xOKN_eq] at h'
  obtain ⟨hc, hx'⟩ := andB_iff.1 h'
  obtain ⟨hc1, hc2⟩ := andB_iff.1 hc
  have hc1 := Nat.le_of_ble_eq_true hc1
  have hc2 := Nat.le_of_ble_eq_true hc2
  simp only [nthL_eq] at hx'
  obtain ⟨w0, q0, y0⟩ := hrow 0 (by norm_num)
  obtain ⟨w1, q1, y1⟩ := hrow 1 (by norm_num)
  obtain ⟨w2, q2, y2⟩ := hrow 2 (by norm_num)
  obtain ⟨w3, q3, y3⟩ := hrow 3 (by norm_num)
  have l0 : (gs.getD 0 []).length = g0.length := by rw [d0]
  have l1 : (gs.getD 1 []).length = g1.length := by rw [d1]
  have l2 : (gs.getD 2 []).length = g2.length := by rw [d2]
  have l3 : (gs.getD 3 []).length = g3.length := by rw [d3]
  have P0 := pair_Ge (gs := gs) (p := 0) (st := 0) (g := 64) hn hZ hu0 hu1 hd (by norm_num) w0 (by omega) q0 y0
  have P1 := pair_Ge (gs := gs) (p := 1) (st := g0.length) (g := 4) hn hZ hu0 hu1 hd (by norm_num) w1 (by omega) q1 y1
  have P2 := pair_Ge (gs := gs) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hu0 hu1 hd (by norm_num) w2 (by omega) q2 y2
  have P3 := pair_Ge (gs := gs) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hu0 hu1 hd (by norm_num) w3 (by omega) q3 y3
  -- the lane of the position y
  obtain ⟨l, hl, hyl⟩ : ∃ l < 24, ylE l = y := by
    by_cases h12 : y ≤ 12
    · exact ⟨y, hy, by unfold ylE; rw [if_pos h12]⟩
    · exact ⟨36 - y, by omega, by unfold ylE; rw [if_neg (by omega)]; omega⟩
  have fin := rows_end P0.1 P1.1 P2.1 P3.1 P1.2 P2.2 P3.2 hc1 hc2 hx' hj hl hx
  beta_reduce at fin
  rw [hyl] at fin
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
  rw [V]
  exact fin

/-- **The test with short products on S02's packs is right:** the statement of `posGL_sound`, for `posGE`. -/
theorem posGE_sound (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (hF : P.F = 64) (h16 : 16 ∣ P.n) (h0 : 0 < P.n)
    (hl : l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) (hg : rowsN groups = true) (hk : kwOf groups = 15) (hZ : ZHolds P l groups Z z) (h : posGE P.n groups Z a θ = true) :
    ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ := by
  obtain ⟨hH, htt, hbw⟩ := hl
  have e24 : 2 * l.H = 24 := by rw [hH]
  obtain ⟨g0, g1, g2, g3, hgs, -, -⟩ := rowsN_iff hg
  obtain ⟨u, z', hu, hub, hz, hon⟩ := conv_data hF h16 h0 hbw (by rw [hgs]; rfl) hk hZ
  intro x y j hx hy hj
  unfold Vz
  rw [e24] at hx hy ⊢
  rw [htt]
  obtain ⟨j', hj', e⟩ := hon j hj
  have h' : posE P.n groups (convG P.n Z) a θ = true := by rw [← convD_eq h0]; exact h
  have fin := posE_sound (d := fun k j => u (32 * j + k) - 2 ^ 22) (z := z') h0 hg hu (fun i _ => (hub i).1) (fun i _ => (hub i).2) (fun k _ j _ => by ring) hz h' x y j' hx hy hj'
  have e2 : Vint groups (ctN 32312 24) (snN 32312 24) z' 1 x y j' = Vint groups (ctN 32312 24) (snN 32312 24) z 1 x y j := by
    simp only [Vint, Yint, e]
  rw [e2] at fin
  exact fin

end E99Hoop.Slim.W4.E
