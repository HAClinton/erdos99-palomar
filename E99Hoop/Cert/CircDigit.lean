module

public import E99Hoop.Cert.CircWave

@[expose] public section

/-!
# One pair of digits (push PAIRCERT, task H)

`waveC_sound`, `waveZ_sound`: when the kernel accepts the digits `d`, `e` of a wave at a node, `d - 2^sm` and `e - 2^sm` are the parts of `2^sm g_k(β)` up to one unit.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false
set_option exponentiation.threshold 100000

namespace E99Hoop.PairCert.CT

noncomputable section

attribute [local irreducible] rM rX rY mm Nat.shiftLeft ckC2 K2 resi

/-- What is to be shown of a pair of digits. -/
def DigOK (sm d e : ℕ) (G : ℂ) : Prop := |(d : ℝ) - 2 ^ sm - 2 ^ sm * G.re| ≤ 1 ∧ |(e : ℝ) - 2 ^ sm - 2 ^ sm * G.im| ≤ 1

theorem pow_mul_X_le {k : ℕ} (hk : k ≤ 1000) : 2 ^ k * (rX + 1) ≤ rM := by
  have h1 : 2 ^ k * 2 ≤ rX := by
    rw [rX_eq, ← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := rX_pos
  rw [rM_eq]
  calc 2 ^ k * (rX + 1) ≤ 2 ^ k * (2 * rX) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ k * 2 * rX := by ring
    _ ≤ rX * rX := Nat.mul_le_mul_right _ h1
    _ ≤ rX * rX + 1 := Nat.le_succ _

theorem pow_le_rM {k : ℕ} (hk : k ≤ 1000) : 2 ^ k ≤ rM := (Nat.le_mul_of_pos_right _ (Nat.succ_pos rX)).trans (pow_mul_X_le hk)

theorem digR_cx {sm : ℕ} (hsm : sm ≤ 1000) (d e : ℕ) : Cx (digR sm d e) (((d : ℂ) + (e : ℂ) * Complex.I) + -(((2 ^ sm : ℕ) : ℂ) * (Complex.I + ((1 : ℕ) : ℂ)))) := by
  have h := pow_mul_X_le hsm
  unfold digR
  have hb : Nat.pow 2 sm = 2 ^ sm := rfl
  rw [hb]
  generalize 2 ^ sm = b at *
  exact ((Cx.nat d).add ((Cx.nat e).mul Cx.X)).add (((Cx.nat b).mul (Cx.X.add (Cx.nat 1))).neg h)

theorem sum8 {a b c : ℕ → ℂ} {m : ℕ → ℝ} {t : ℝ} (ha : ∀ j < 8, ‖a j‖ ≤ m j) (hb : ∀ j < 8, ‖b j - c j‖ ≤ t) (hc : ∀ j < 8, ‖c j‖ ≤ 1) (hm : ∀ j < 8, 0 ≤ m j) :
    ‖(∑ j ∈ Finset.range 8, a j * b j) - ∑ j ∈ Finset.range 8, a j * c j‖ ≤ (∑ j ∈ Finset.range 8, m j) * t ∧
      ‖∑ j ∈ Finset.range 8, a j * c j‖ ≤ ∑ j ∈ Finset.range 8, m j := by
  constructor
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (ha j hj') (hb j hj') (norm_nonneg _) (hm j hj')
  · refine norm_sum_le_of_le _ fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [norm_mul]
    calc _ ≤ m j * 1 := mul_le_mul (ha j hj') (hc j hj') (norm_nonneg _) (hm j hj')
      _ = m j := mul_one _

theorem norm_sc (z : ℤ × ℤ) : ‖zi (sc z)‖ ≤ (K2 : ℝ) * l1 z := by
  rw [zi_sc, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_zi z) (Nat.cast_nonneg _)

/-- The eight sums. -/
theorem S_ap {nd : Nd} {β : ℝ} (hn : NodeOK nd β) {w : CW} {r : IntWave} (h : CWOK w r) : ∃ S : ℂ,
    Cx (Nat.add (Nat.mul w.h0 nd.u0) (Nat.add (Nat.mul w.h1 nd.u1) (Nat.add (Nat.mul w.h2 nd.u2) (Nat.add (Nat.mul w.h3 nd.u3)
          (Nat.add (Nat.mul w.h4 nd.u4) (Nat.add (Nat.mul w.h5 nd.u5) (Nat.add (Nat.mul w.h6 nd.u6) (Nat.mul w.h7 nd.u7)))))))) S ∧
      ‖S / (2 ^ 630 * 2 ^ 21) - Sk r β / 2 ^ 21‖ ≤ (w.ck : ℝ) * (10000 * u100) ∧ ‖Sk r β / 2 ^ 21‖ ≤ (w.ck : ℝ) / 2 := by
  obtain ⟨z0, a0, b0⟩ := hn.u0
  obtain ⟨z1, a1, b1⟩ := hn.u1
  obtain ⟨z2, a2, b2⟩ := hn.u2
  obtain ⟨z3, a3, b3⟩ := hn.u3
  obtain ⟨z4, a4, b4⟩ := hn.u4
  obtain ⟨z5, a5, b5⟩ := hn.u5
  obtain ⟨z6, a6, b6⟩ := hn.u6
  obtain ⟨z7, a7, b7⟩ := hn.u7
  obtain ⟨-, ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩, ⟨-, -, -, hsum⟩, -⟩ := h
  refine ⟨_, ((e0 ▸ resi_cx _).mul a0).add (((e1 ▸ resi_cx _).mul a1).add (((e2 ▸ resi_cx _).mul a2).add (((e3 ▸ resi_cx _).mul a3).add
    (((e4 ▸ resi_cx _).mul a4).add (((e5 ▸ resi_cx _).mul a5).add (((e6 ▸ resi_cx _).mul a6).add ((e7 ▸ resi_cx _).mul a7))))))), ?_⟩
  have hs := sum8 (a := fun j => zi (sc (hc r j))) (m := fun j => (K2 : ℝ) * l1 (hc r j)) (t := (20000 : ℕ) * u100)
    (b := fun j => match j with
      | 0 => z0 / 2 ^ 630 | 1 => z1 / 2 ^ 630 | 2 => z2 / 2 ^ 630 | 3 => z3 / 2 ^ 630 | 4 => z4 / 2 ^ 630 | 5 => z5 / 2 ^ 630 | 6 => z6 / 2 ^ 630 | _ => z7 / 2 ^ 630)
    (c := fun j => match j with
      | 0 => ex (3 * β * (-7)) | 1 => ex (3 * β * (-5)) | 2 => ex (3 * β * (-3)) | 3 => ex (3 * β * (-1)) | 4 => ex (3 * β * 1) | 5 => ex (3 * β * 3)
      | 6 => ex (3 * β * 5) | _ => ex (3 * β * 7))
    (fun j _ => norm_sc _) (fun j hj => by interval_cases j <;> assumption) (fun j hj => by interval_cases j <;> exact norm_ex_le _)
    (fun j _ => by positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have hm : (K2 : ℝ) * l1 (hc r 0) + K2 * l1 (hc r 1) + K2 * l1 (hc r 2) + K2 * l1 (hc r 3) + K2 * l1 (hc r 4) + K2 * l1 (hc r 5) + K2 * l1 (hc r 6) +
      K2 * l1 (hc r 7) ≤ w.ck * 2 ^ 20 := by
    have : ((K2 * (l1 (hc r 0) + l1 (hc r 1) + l1 (hc r 2) + l1 (hc r 3) + l1 (hc r 4) + l1 (hc r 5) + l1 (hc r 6) + l1 (hc r 7)) : ℕ) : ℝ) ≤
        ((w.ck * 2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast hsum
    push_cast at this
    linarith
  have hu := u100_pos
  have h21 : ‖(2 : ℂ) ^ 21‖ = 2 ^ 21 := by rw [norm_pow]; norm_num
  have h630 : (2 : ℂ) ^ 630 ≠ 0 := pow_ne_zero _ two_ne_zero
  constructor
  · have e : (zi (sc (hc r 0)) * z0 + (zi (sc (hc r 1)) * z1 + (zi (sc (hc r 2)) * z2 + (zi (sc (hc r 3)) * z3 + (zi (sc (hc r 4)) * z4 + (zi (sc (hc r 5)) * z5 +
        (zi (sc (hc r 6)) * z6 + zi (sc (hc r 7)) * z7))))))) / (2 ^ 630 * 2 ^ 21) - Sk r β / 2 ^ 21 =
        (zi (sc (hc r 0)) * (z0 / 2 ^ 630) + zi (sc (hc r 1)) * (z1 / 2 ^ 630) + zi (sc (hc r 2)) * (z2 / 2 ^ 630) + zi (sc (hc r 3)) * (z3 / 2 ^ 630) +
          zi (sc (hc r 4)) * (z4 / 2 ^ 630) + zi (sc (hc r 5)) * (z5 / 2 ^ 630) + zi (sc (hc r 6)) * (z6 / 2 ^ 630) + zi (sc (hc r 7)) * (z7 / 2 ^ 630) -
          Sk r β) / 2 ^ 21 := by
      generalize (2 : ℂ) ^ 630 = N at *
      field_simp
      ring
    rw [e, norm_div, h21, div_le_iff₀ (by positivity)]
    refine hs.1.trans ?_
    calc _ ≤ (w.ck * 2 ^ 20 : ℝ) * ((20000 : ℕ) * u100) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by push_cast; ring
  · rw [norm_div, h21, div_le_iff₀ (by positivity)]
    refine hs.2.trans (hm.trans (le_of_eq ?_))
    ring

theorem rX_real : (rX : ℝ) = 2 ^ 1800 := by rw [rX_eq, Nat.cast_pow, Nat.cast_ofNat]

/-- From the scaled residue to the reading of its parts. -/
theorem read {R T k : ℕ} {Z X : ℂ} {N : ℝ} (hZ : Cx R Z) (hN : N = 2 ^ k) (hZX : Z = (N : ℂ) * X) (hX : ‖X‖ ≤ 2 ^ (1797 - k)) (hk : k ≤ 1797)
    (hT : (T : ℝ) ≤ 2 ^ 1797) (hd : decR R T = true) : |X.re| ≤ T / N ∧ |X.im| ≤ T / N := by
  have hN0 : 0 < N := by rw [hN]; exact pow_pos two_pos _
  have h8 : (8 : ℝ) * 2 ^ 1797 ≤ 2 ^ 1800 := by
    rw [show (1800 : ℕ) = 3 + 1797 by norm_num, pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
  have h0 : (0 : ℝ) < 2 ^ 1797 := pow_pos two_pos _
  have hn : ‖Z‖ ≤ 2 ^ 1797 := by
    rw [hZX, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
    calc N * ‖X‖ ≤ N * 2 ^ (1797 - k) := mul_le_mul_of_nonneg_left hX hN0.le
      _ = 2 ^ 1797 := by rw [hN, ← pow_add]; congr 1; omega
  have h1 := (Complex.abs_re_le_norm Z).trans hn
  have h2 := (Complex.abs_im_le_norm Z).trans hn
  have h3 : 8 * T ≤ rX := by
    have : (8 : ℝ) * T ≤ rX := by rw [rX_real]; linarith
    exact_mod_cast this
  obtain ⟨p, q⟩ := decR_sound hZ h3 (by rw [rX_real]; linarith) (by rw [rX_real]; linarith) hd
  rw [hZX, Complex.re_ofReal_mul, abs_mul, abs_of_pos hN0] at p
  rw [hZX, Complex.im_ofReal_mul, abs_mul, abs_of_pos hN0] at q
  exact ⟨by rw [le_div_iff₀ hN0]; linarith, by rw [le_div_iff₀ hN0]; linarith⟩

/-- The digits, scaled. -/
def Dg (sm d e : ℕ) : ℂ := (((d : ℝ) / 2 ^ sm - 1 : ℝ) : ℂ) + (((e : ℝ) / 2 ^ sm - 1 : ℝ) : ℂ) * Complex.I

theorem re_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧ ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by constructor <;> simp
theorem Dg_re (sm d e : ℕ) : (Dg sm d e).re = (d : ℝ) / 2 ^ sm - 1 := (re_im _ _).1
theorem Dg_im (sm d e : ℕ) : (Dg sm d e).im = (e : ℝ) / 2 ^ sm - 1 := (re_im _ _).2

theorem Dg_eq (sm d e : ℕ) : ((d : ℂ) + (e : ℂ) * Complex.I) + -(((2 ^ sm : ℕ) : ℂ) * (Complex.I + ((1 : ℕ) : ℂ))) = 2 ^ sm * Dg sm d e := by
  have h : (2 : ℂ) ^ sm ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold Dg
  push_cast
  field_simp
  ring

theorem Dg_norm {sm d e : ℕ} (hd : d < 2 ^ 128) (he : e < 2 ^ 128) : ‖Dg sm d e‖ ≤ 2 ^ 130 := by
  have h1 : (1 : ℝ) ≤ 2 ^ sm := one_le_pow₀ (by norm_num)
  have key : ∀ x : ℕ, x < 2 ^ 128 → |(x : ℝ) / 2 ^ sm - 1| ≤ 2 ^ 129 := by
    intro x hx
    have h2 : (x : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hx.le
    have h3 : (x : ℝ) / 2 ^ sm ≤ x := div_le_self (Nat.cast_nonneg _) h1
    have h4 : 0 ≤ (x : ℝ) / 2 ^ sm := by positivity
    rw [abs_le]
    constructor <;> linarith [(by norm_num : (2 : ℝ) ^ 128 + 1 ≤ 2 ^ 129), (by norm_num : (1 : ℝ) ≤ 2 ^ 129)]
  refine (norm_le_two (key d hd) (key e he)).trans (by norm_num)

theorem digOK_of {sm d e : ℕ} {G : ℂ} (h1 : |(Dg sm d e - G).re| ≤ 1 / 2 ^ sm) (h2 : |(Dg sm d e - G).im| ≤ 1 / 2 ^ sm) : DigOK sm d e G := by
  have hp : (0 : ℝ) < 2 ^ sm := by positivity
  have key : ∀ x g : ℝ, |x / 2 ^ sm - 1 - g| ≤ 1 / 2 ^ sm → |x - 2 ^ sm - 2 ^ sm * g| ≤ 1 := by
    intro x g h
    have e : x - 2 ^ sm - 2 ^ sm * g = 2 ^ sm * (x / 2 ^ sm - 1 - g) := by field_simp
    rw [e, abs_mul, abs_of_pos hp]
    calc _ ≤ 2 ^ sm * (1 / 2 ^ sm) := mul_le_mul_of_nonneg_left h hp.le
      _ = 1 := by field_simp
  rw [Complex.sub_re, Dg_re] at h1
  rw [Complex.sub_im, Dg_im] at h2
  exact ⟨key _ _ h1, key _ _ h2⟩

theorem eta_mem {sm : ℕ} (hsm : sm ≤ 62) : (1 : ℝ) / 2 ^ 62 ≤ 1 / 2 ^ sm ∧ (1 : ℝ) / 2 ^ sm ≤ 1 := by
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hsm)
  · rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)

/-- **A digit pair away from the rows.** -/
theorem waveC_sound {sm d e : ℕ} {nd : Nd} {β : ℝ} (hn : NodeOK nd β) {w : CW} {r : IntWave} (h : CWOK w r) (hsm : sm ≤ 62) (hd : d < 2 ^ 128) (he : e < 2 ^ 128)
    (hok : nd.ok = true) (hG : ‖gw (changed r.toCoef) β‖ ≤ 3 / 10) (hc : waveC sm nd w d e = true) : DigOK sm d e (gw (changed r.toCoef) β) := by
  have hu := u100_pos
  have hs := hn.ok hok
  have hs0 : Real.sin (3 * β) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hs
    exact absurd hs (by norm_num)
  obtain ⟨S, S1, S2, S3⟩ := S_ap hn h
  have hid := wave_id h hs0
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := h.1
  have hAB := (hn.A w.p hc4).mul (hn.B w.h hc5) (norm_ex_le _) (norm_ex_le _) (by norm_num) (by norm_num)
  have hVk : ex (2 * π * Real.cos β * (w.p : ℕ)) * ex (2 * π / √3 * Real.sin β * ((w.h : ℝ) - 6)) = Vk r β := by
    have e1 : ((w.p : ℕ) : ℝ) = (r.p : ℝ) := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hc6
    have e2 : ((w.h : ℕ) : ℝ) = 2 * (r.q : ℝ) - r.p + 6 := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hc7
    rw [e1, e2, add_sub_cancel_right]
    rfl
  rw [hVk] at hAB
  obtain ⟨v, v1, v2⟩ := hAB
  obtain ⟨zW, w1, w2⟩ := hn.W
  have hT := hn.T
  obtain ⟨-, ck0, ckh, -⟩ := h.2.2.1
  have c0 : (0 : ℝ) < w.ck := by exact_mod_cast ck0
  have c1 : (w.ck : ℝ) ≤ 2 ^ 50 := by exact_mod_cast ckh
  have hp : (0 : ℝ) < 2 ^ sm := by positivity
  have hsin := Real.abs_sin_le_one (3 * β)
  have hsmall : 1000000 * u100 ≤ 1 := by unfold u100; norm_num
  -- the residue
  have hR : ∃ R : ℕ, waveC sm nd w d e = decR R (Nat.mul w.ck nd.T) ∧
      Cx R (S * 2 ^ sm * (v + -((2 ^ 900 : ℕ) : ℂ)) + zW * ((w.ck : ℂ) * (((d : ℂ) + (e : ℂ) * Complex.I) + -(((2 ^ sm : ℕ) : ℂ) * (Complex.I + ((1 : ℕ) : ℂ)))))) := by
    refine ⟨_, rfl, ?_⟩
    have h9 : Nat.pow 2 900 = 2 ^ 900 := rfl
    have h9' : 2 ^ 900 ≤ rM := pow_le_rM (by norm_num)
    rw [h9]
    generalize 2 ^ 900 = b at *
    exact ((S1.shl sm).mul (v1.add ((Cx.nat b).neg h9'))).add (w1.mul ((Cx.nat w.ck).mul (digR_cx (by omega) d e)))
  obtain ⟨R, hR1, hR2⟩ := hR
  rw [hR1] at hc
  rw [Dg_eq] at hR2
  have hDn := Dg_norm (sm := sm) hd he
  have hη := eta_mem hsm
  -- the scaled numbers
  have hV0 : ‖Vk r β‖ ≤ 1 := by
    unfold Vk
    rw [norm_mul, norm_ex, norm_ex, mul_one]
  have hv : ‖v / 2 ^ (360 + 540) - Vk r β‖ ≤ 300000 * u100 := by
    refine v2.trans (mul_le_mul_of_nonneg_right (by norm_num) hu.le)
  have hw : ‖zW / 2 ^ 1551 - ((4 * Real.sin (3 * β) : ℝ) : ℂ)‖ ≤ 9000 * u100 := by
    refine w2.trans (le_of_eq (by push_cast; ring))
  have hZ : S * 2 ^ sm * (v + -((2 ^ 900 : ℕ) : ℂ)) + zW * ((w.ck : ℂ) * (2 ^ sm * Dg sm d e)) =
      ((2 ^ (1551 + sm) : ℝ) : ℂ) * (S / (2 ^ 630 * 2 ^ 21) * (v / 2 ^ (360 + 540) - 1) + zW / 2 ^ 1551 * ((((w.ck : ℝ)) : ℂ) * Dg sm d e)) := by
    have e1 : ((2 ^ (1551 + sm) : ℝ) : ℂ) = 2 ^ 630 * 2 ^ 21 * 2 ^ 900 * 2 ^ sm := by
      push_cast
      rw [← pow_add, ← pow_add, ← pow_add]
    have e2 : (2 : ℂ) ^ 1551 = 2 ^ 630 * 2 ^ 21 * 2 ^ 900 := by rw [← pow_add, ← pow_add]
    have e3 : (2 : ℂ) ^ (360 + 540) = 2 ^ 900 := rfl
    have e4 : ((2 ^ 900 : ℕ) : ℂ) = 2 ^ 900 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [e1, e2, e3, e4]
    have n1 : (2 : ℂ) ^ 630 ≠ 0 := pow_ne_zero _ two_ne_zero
    have n2 : (2 : ℂ) ^ 900 ≠ 0 := pow_ne_zero _ two_ne_zero
    have n3 : (2 : ℂ) ^ 21 ≠ 0 := pow_ne_zero _ two_ne_zero
    generalize (2 : ℂ) ^ 630 = N1 at *
    generalize (2 : ℂ) ^ 900 = N2 at *
    generalize (2 : ℂ) ^ 21 = N3 at *
    push_cast
    field_simp
    ring
  -- sizes
  have b1 : ‖v / 2 ^ (360 + 540) - 1‖ ≤ 3 := by
    have e1 : v / 2 ^ (360 + 540) - 1 = (v / 2 ^ (360 + 540) - Vk r β) + (Vk r β - 1) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (Vk r β) 1
    rw [norm_one] at this
    linarith
  have b2 : ‖S / (2 ^ 630 * 2 ^ 21)‖ ≤ w.ck := by
    have e1 : S / (2 ^ 630 * 2 ^ 21) = (S / (2 ^ 630 * 2 ^ 21) - Sk r β / 2 ^ 21) + Sk r β / 2 ^ 21 := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have : (w.ck : ℝ) * (10000 * u100) ≤ w.ck * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) c0.le
    linarith
  have b3 : ‖zW / 2 ^ 1551‖ ≤ 5 := by
    have e1 : zW / 2 ^ 1551 = (zW / 2 ^ 1551 - ((4 * Real.sin (3 * β) : ℝ) : ℂ)) + ((4 * Real.sin (3 * β) : ℝ) : ℂ) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have : ‖((4 * Real.sin (3 * β) : ℝ) : ℂ)‖ ≤ 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hX : ‖S / (2 ^ 630 * 2 ^ 21) * (v / 2 ^ (360 + 540) - 1) + zW / 2 ^ 1551 * ((((w.ck : ℝ)) : ℂ) * Dg sm d e)‖ ≤ 2 ^ (1797 - (1551 + sm)) := by
    have g1 : ‖S / (2 ^ 630 * 2 ^ 21) * (v / 2 ^ (360 + 540) - 1)‖ ≤ 2 ^ 50 * 3 := by
      rw [norm_mul]
      exact mul_le_mul (b2.trans c1) b1 (norm_nonneg _) (by positivity)
    have g2 : ‖zW / 2 ^ 1551 * ((((w.ck : ℝ)) : ℂ) * Dg sm d e)‖ ≤ 5 * (2 ^ 50 * 2 ^ 130) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul b3 (mul_le_mul ?_ hDn (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0]
      exact c1
    have g3 : (2 : ℝ) ^ 184 ≤ 2 ^ (1797 - (1551 + sm)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have g4 : (2 : ℝ) ^ 50 * 3 + 5 * (2 ^ 50 * 2 ^ 130) ≤ 2 ^ 184 := by norm_num
    exact ((norm_add_le _ _).trans (add_le_add g1 g2)).trans (g4.trans g3)
  have hTb : ((Nat.mul w.ck nd.T : ℕ) : ℝ) = w.ck * nd.T := Nat.cast_mul _ _
  have hTr : (nd.T : ℝ) / 2 ^ 1551 ≤ 3 * |Real.sin (3 * β)| + 4000 * u100 := by linarith [(abs_le.1 hT).2]
  have hP : (0 : ℝ) < 2 ^ 1551 := pow_pos two_pos _
  have hT4 : (nd.T : ℝ) ≤ 4 * 2 ^ 1551 := by
    rw [← div_le_iff₀ hP]
    linarith
  have hTle : ((Nat.mul w.ck nd.T : ℕ) : ℝ) ≤ 2 ^ 1797 := by
    rw [hTb]
    calc (w.ck : ℝ) * nd.T ≤ 2 ^ 50 * (4 * 2 ^ 1551) := mul_le_mul c1 hT4 (Nat.cast_nonneg _) (by positivity)
      _ = 2 ^ 1603 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      _ ≤ 2 ^ 1797 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := read hR2 rfl hZ hX (by omega) hTle hc
  have hdiv : ((Nat.mul w.ck nd.T : ℕ) : ℝ) / 2 ^ (1551 + sm) = w.ck * ((nd.T : ℝ) / 2 ^ 1551) * (1 / 2 ^ sm) := by
    rw [hTb, pow_add]
    generalize (2 : ℝ) ^ 1551 = N at *
    field_simp
  rw [hdiv] at r1 r2
  have hfin := core c0 S3 S2 hV0 hv hw hG (by rw [hid]; push_cast; ring) hs hη.1 hη.2 hTr r1 r2
  exact digOK_of hfin.1 hfin.2

/-- **A digit pair on a row.** -/
theorem waveZ_sound {sm d e a : ℕ} (ha : a < 6) {w : CW} {r : IntWave} (h : CWOK w r) (hsm : sm ≤ 62) (hd : d < 2 ^ 128) (he : e < 2 ^ 128)
    (hc : waveZ sm a w d e = true) : DigOK sm d e (gw (changed r.toCoef) (π / 3 * a)) := by
  have hu := u100_pos
  obtain ⟨-, ck0, ckh, -⟩ := h.2.2.1
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := h.2.2.2
  have c0 : (0 : ℝ) < w.ck := by exact_mod_cast ck0
  have c1 : (w.ck : ℝ) ≤ 2 ^ 50 := by exact_mod_cast ckh
  have hη := eta_mem hsm
  have hDn := Dg_norm (sm := sm) hd he
  have hid := row_id h ha
  -- the number `j`
  have hz : nthL 0 [w.z0, w.z1, w.z2] (Nat.mod a 3) = resi (sc (zc r (ja r a))) ∧ (K2 * l1 (zc r (ja r a)) : ℕ) ≤ w.ck * 2 ^ 20 := by
    have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have e : Nat.mod a 3 = a % 3 := rfl
    rw [e]
    unfold ja
    rcases h3 with h3 | h3 | h3 <;> rw [h3]
    · exact ⟨y0, y3⟩
    · exact ⟨y1, y4⟩
    · exact ⟨y2, y5⟩
  obtain ⟨z1, z2⟩ := hz
  have hzn : ‖zi (sc (zc r (ja r a)))‖ ≤ (w.ck : ℝ) * 2 ^ 20 := by
    refine (norm_sc _).trans ?_
    have : ((K2 * l1 (zc r (ja r a)) : ℕ) : ℝ) ≤ ((w.ck * 2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast z2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  set zj := zi (sc (zc r (ja r a))) with hzj
  set σ : ℂ := if 3 ≤ a then -1 else 1 with hσ
  have hσn : ‖σ‖ = 1 := by rw [hσ]; split <;> simp
  have hsel : Cx (sel (Nat.ble 3 a) (Nat.sub rM 1) 1) (-σ) := by
    have h1 : 1 ≤ rM := (Nat.zero_lt_of_lt rX_lt_rM)
    by_cases h3 : 3 ≤ a
    · have : Nat.ble 3 a = true := Nat.ble_eq_true_of_le h3
      rw [this, hσ, if_pos h3, neg_neg]
      exact (Cx.nat 1).congr (by simp)
    · have : Nat.ble 3 a = false := by
        rw [Bool.eq_false_iff]
        intro h4
        exact h3 (Nat.le_of_ble_eq_true h4)
      rw [this, hσ, if_neg h3]
      exact ((Cx.nat 1).neg h1).congr (by simp)
  have hR2 : Cx (Nat.add (Nat.mul (Nat.mul w.ck (Nat.mul 3 (Nat.pow 2 120))) (digR sm d e))
      (Nat.mul (Nat.mul (nthL 0 [w.z0, w.z1, w.z2] (Nat.mod a 3)) (sel (Nat.ble 3 a) (Nat.sub rM 1) 1)) (Nat.mul ckC2 (Nat.pow 2 sm))))
      (((w.ck : ℂ) * (((3 : ℕ) : ℂ) * ((2 ^ 120 : ℕ) : ℂ))) * (((d : ℂ) + (e : ℂ) * Complex.I) + -(((2 ^ sm : ℕ) : ℂ) * (Complex.I + ((1 : ℕ) : ℂ)))) +
        zj * (-σ) * ((ckC2 : ℂ) * ((2 ^ sm : ℕ) : ℂ))) := by
    rw [z1]
    exact (((Cx.nat _).mul ((Cx.nat 3).mul (Cx.nat (2 ^ 120)))).mul (digR_cx (sm := sm) (by omega) d e)).add (((resi_cx _).mul hsel).mul ((Cx.nat _).mul (Cx.nat (2 ^ sm))))
  rw [Dg_eq] at hR2
  have hk := kC_near
  have hkc : (ckC2 : ℝ) * u100 ≤ 6 := by
    have h1 := (abs_le.1 hk).2
    have h2 : π * √3 ≤ 3.1416 * 1.7321 := by
      refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg 3) (by norm_num)
      · have := Real.pi_lt_d4; norm_num at this ⊢; linarith
      · rw [Real.sqrt_le_iff]; norm_num
    have h3 : 500 * u100 ≤ 1 / 100 := by unfold u100; norm_num
    norm_num at h2
    linarith
  have hck : (w.ck : ℂ) ≠ 0 := by exact_mod_cast ck0.ne'
  have hZ : ((w.ck : ℂ) * (((3 : ℕ) : ℂ) * ((2 ^ 120 : ℕ) : ℂ))) * (2 ^ sm * Dg sm d e) + zj * (-σ) * ((ckC2 : ℂ) * ((2 ^ sm : ℕ) : ℂ)) =
      ((2 ^ (120 + sm) : ℝ) : ℂ) * ((w.ck : ℂ) * 3 * Dg sm d e - zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 : ℝ) : ℂ)) := by
    unfold u100
    push_cast
    rw [pow_add]
    ring
  have hzs : ‖zj / 2 ^ 20‖ ≤ w.ck := by
    rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by positivity)]
    exact hzn
  have hX : ‖(w.ck : ℂ) * 3 * Dg sm d e - zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 : ℝ) : ℂ)‖ ≤ 2 ^ (1797 - (120 + sm)) := by
    refine (norm_sub_le _ _).trans ?_
    have g1 : ‖(w.ck : ℂ) * 3 * Dg sm d e‖ ≤ 2 ^ 50 * 3 * 2 ^ 130 := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, show ‖(3 : ℂ)‖ = 3 by norm_num]
      gcongr
    have g2 : ‖zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 : ℝ) : ℂ)‖ ≤ 2 ^ 50 * 6 := by
      rw [norm_mul, norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hzs.trans c1) hkc (by positivity) (by positivity)
    have g3 : (2 : ℝ) ^ 190 ≤ 2 ^ (1797 - (120 + sm)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have g4 : (2 : ℝ) ^ 50 * 3 * 2 ^ 130 + 2 ^ 50 * 6 ≤ 2 ^ 190 := by norm_num
    linarith
  have hTle : ((Nat.mul w.ck (Nat.mul 2 (Nat.pow 2 120)) : ℕ) : ℝ) = w.ck * (2 * 2 ^ 120) := by
    have : (Nat.mul w.ck (Nat.mul 2 (Nat.pow 2 120)) : ℕ) = w.ck * (2 * 2 ^ 120) := rfl
    rw [this, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hTle2 : ((Nat.mul w.ck (Nat.mul 2 (Nat.pow 2 120)) : ℕ) : ℝ) ≤ 2 ^ 1797 := by
    rw [hTle]
    calc (w.ck : ℝ) * (2 * 2 ^ 120) ≤ 2 ^ 50 * (2 * 2 ^ 120) := mul_le_mul_of_nonneg_right c1 (by positivity)
      _ = 2 ^ 171 := by norm_num
      _ ≤ 2 ^ 1797 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := read hR2 rfl hZ hX (by omega) hTle2 hc
  have hdiv : ((Nat.mul w.ck (Nat.mul 2 (Nat.pow 2 120)) : ℕ) : ℝ) / 2 ^ (120 + sm) = w.ck * 2 * (1 / 2 ^ sm) := by
    rw [hTle, pow_add]
    field_simp
  rw [hdiv] at r1 r2
  -- the difference
  have hD : (w.ck : ℂ) * 3 * (Dg sm d e - gw (changed r.toCoef) (π / 3 * a)) =
      ((w.ck : ℂ) * 3 * Dg sm d e - zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 : ℝ) : ℂ)) + zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 - π * √3 : ℝ) : ℂ) := by
    have h1 : (w.ck : ℂ) * 3 * gw (changed r.toCoef) (π / 3 * a) = 3 * (σ * (zj / 2 ^ 20 * ((π * √3 / 3 : ℝ) : ℂ))) := by rw [← hid]; ring
    rw [mul_sub, h1]
    push_cast
    ring
  have hE : ‖zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 - π * √3 : ℝ) : ℂ)‖ ≤ w.ck * (500 * u100) := by
    rw [norm_mul, norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hzs hk (abs_nonneg _) c0.le
  have hsl : 500 * u100 ≤ 1 / 2 ^ sm := le_trans (by unfold u100; norm_num) hη.1
  have h3c : (((w.ck : ℝ) * 3 : ℝ) : ℂ) = (w.ck : ℂ) * 3 := by push_cast; ring
  have hfin : ∀ x y z : ℝ, (w.ck : ℝ) * 3 * x = y + z → |y| ≤ w.ck * 2 * (1 / 2 ^ sm) → |z| ≤ w.ck * (500 * u100) → |x| ≤ 1 / 2 ^ sm := by
    intro x y z hxyz hy hz'
    have h1 : (w.ck : ℝ) * 3 * |x| = |y + z| := by rw [← hxyz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w.ck * 3)]
    have h2 := abs_add_le y z
    have h4 := mul_le_mul_of_nonneg_left hsl c0.le
    refine le_of_mul_le_mul_left (a := (w.ck : ℝ) * 3) ?_ (by positivity)
    linarith
  rw [← h3c] at hD
  refine digOK_of ?_ ?_
  · refine hfin _ _ _ ?_ r1 ((Complex.abs_re_le_norm _).trans hE)
    have := congrArg Complex.re hD
    rw [Complex.re_ofReal_mul, Complex.add_re, h3c] at this
    exact this
  · refine hfin _ _ _ ?_ r2 ((Complex.abs_im_le_norm _).trans hE)
    have := congrArg Complex.im hD
    rw [Complex.im_ofReal_mul, Complex.add_im, h3c] at this
    exact this

end

end E99Hoop.PairCert.CT
