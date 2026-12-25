module

public import E99Hoop.Cert.RealsSpec

@[expose] public section

/-!
# Certified cosines and sines of dyadic angles (push PAIRCERT, task F)

`cv w` is the complex number of a pair `w`, `zz θ = cos θ + i sin θ`. The table is right to `5/2^160` (`tabGood`), by halving: from `‖w² - z²‖ ≤ 8u` and `Re (w + z) ≥ 1.7`
follows `‖w - z‖ ≤ 5u`; each rotation adds at most `8/2^160` (`rotC_err`).
-/

open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/-- one unit -/
def uu : ℝ := 1 / 2 ^ 160
theorem uu_pos : 0 < uu := by unfold uu; positivity
theorem uu_small : uu ≤ 1 / 2 ^ 30 := by
  unfold uu
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
theorem uu_mul : uu * 2 ^ 160 = 1 := by unfold uu; field_simp

def cv (w : Cs) : ℂ := ⟨w.c * uu, w.s * uu⟩
def zz (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

theorem zz_mul (a b : ℝ) : zz a * zz b = zz (a + b) := by
  apply Complex.ext
  · simp [zz, Real.cos_add]
  · simp only [zz, Real.sin_add, Complex.mul_im]; ring

theorem norm_zz (a : ℝ) : ‖zz a‖ = 1 := by
  have h : ‖zz a‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [zz]
    nlinarith [Real.sin_sq_add_cos_sq a]
  nlinarith [norm_nonneg (zz a), sq_nonneg (‖zz a‖ - 1)]

/-- Parts enlarged by at most `e` each. -/
theorem norm_le_parts {a b : ℂ} {e : ℝ} (he : 0 ≤ e) (h1 : |a.re| ≤ |b.re| + e) (h2 : |a.im| ≤ |b.im| + e) : ‖a‖ ≤ ‖b‖ + 2 * e := by
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  have ha : ‖a‖ ^ 2 = |a.re| ^ 2 + |a.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have hb : ‖b‖ ^ 2 = |b.re| ^ 2 + |b.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have h3 := Complex.abs_re_le_norm b
  have h4 := Complex.abs_im_le_norm b
  have h5 : |a.re| ^ 2 ≤ (|b.re| + e) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h6 : |a.im| ^ 2 ≤ (|b.im| + e) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h7 : e * |b.re| ≤ e * ‖b‖ := mul_le_mul_of_nonneg_left h3 he
  have h8 : e * |b.im| ≤ e * ‖b‖ := mul_le_mul_of_nonneg_left h4 he
  nlinarith [sq_nonneg e]

/-- `⌊X/2^160⌋` in units. -/
theorem shift_err (X : ℕ) : (X : ℝ) * uu * uu - uu ≤ ((X >>> 160 : ℕ) : ℝ) * uu ∧ ((X >>> 160 : ℕ) : ℝ) * uu ≤ (X : ℝ) * uu * uu := by
  have hu := uu_pos
  rw [Nat.shiftRight_eq_div_pow]
  have h1 : ((X / 2 ^ 160 : ℕ) : ℝ) ≤ X * uu := by
    have := @Nat.cast_div_le ℝ _ _ _ X (2 ^ 160)
    refine this.trans (le_of_eq ?_)
    unfold uu
    push_cast
    ring
  have h2 : (X : ℝ) * uu < ((X / 2 ^ 160 : ℕ) : ℝ) + 1 := by
    have h3 : X < (X / 2 ^ 160 + 1) * 2 ^ 160 := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
    have h4 : (X : ℝ) < (((X / 2 ^ 160 : ℕ) : ℝ) + 1) * 2 ^ 160 := by exact_mod_cast h3
    calc (X : ℝ) * uu < (((X / 2 ^ 160 : ℕ) : ℝ) + 1) * 2 ^ 160 * uu := mul_lt_mul_of_pos_right h4 hu
      _ = _ := by rw [mul_assoc, mul_comm (2 ^ 160 : ℝ) uu, uu_mul, mul_one]
  constructor
  · nlinarith
  · nlinarith

theorem sub_cast (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.2 (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (sub_nonpos.2 (by exact_mod_cast h)), Nat.cast_zero]

/-- The product of two approximations. -/
theorem mul_err {w t a b : ℂ} {E F : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hw : ‖w - a‖ ≤ E) (ht : ‖t - b‖ ≤ F) : ‖w * t - a * b‖ ≤ E * (1 + F) + F := by
  have h1 : w * t - a * b = (w - a) * t + a * (t - b) := by ring
  have h2 : ‖t‖ ≤ 1 + F := by
    calc ‖t‖ = ‖b + (t - b)‖ := by ring_nf
      _ ≤ ‖b‖ + ‖t - b‖ := norm_add_le _ _
      _ ≤ 1 + F := by rw [hb]; linarith
  have h3 : 0 ≤ E := (norm_nonneg _).trans hw
  rw [h1]
  calc _ ≤ ‖w - a‖ * ‖t‖ + ‖a‖ * ‖t - b‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul]
    _ ≤ E * (1 + F) + F := by
        rw [ha, one_mul]
        exact add_le_add (mul_le_mul hw h2 (norm_nonneg _) h3) ht

/-- **One rotation**, with the result in the first quadrant. -/
theorem rotC_err {t w : Cs} {θ φ E : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (hs : φ + θ ≤ π / 2) (hw : ‖cv w - zz φ‖ ≤ E) (ht : ‖cv t - zz θ‖ ≤ 5 * uu) (hE : E ≤ 4096 * uu) :
    ‖cv (rotC t w) - zz (φ + θ)‖ ≤ E + 8 * uu := by
  have hu := uu_pos
  have hu' := uu_small
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hw
  have h1 := mul_err (norm_zz φ) (norm_zz θ) hw ht
  rw [zz_mul] at h1
  have hc : 0 ≤ Real.cos (φ + θ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hs
  have key : ‖cv (rotC t w) - zz (φ + θ)‖ ≤ ‖cv w * cv t - zz (φ + θ)‖ + 2 * uu := by
    apply norm_le_parts hu.le
    · have h2 := shift_err (w.c * t.c - w.s * t.s)
      rw [sub_cast] at h2
      have e1 : (cv (rotC t w) - zz (φ + θ)).re = (((w.c * t.c - w.s * t.s) >>> 160 : ℕ) : ℝ) * uu - Real.cos (φ + θ) := rfl
      have e2 : (cv w * cv t - zz (φ + θ)).re = (((w.c * t.c : ℕ) : ℝ) - ((w.s * t.s : ℕ) : ℝ)) * uu * uu - Real.cos (φ + θ) := by
        simp only [cv, zz, Complex.sub_re, Complex.mul_re]
        push_cast
        ring
      rw [e1, e2]
      set Y : ℝ := ((w.c * t.c : ℕ) : ℝ) - ((w.s * t.s : ℕ) : ℝ)
      set Z : ℝ := (((w.c * t.c - w.s * t.s) >>> 160 : ℕ) : ℝ) * uu
      have hZ : 0 ≤ Z := by positivity
      rcases le_total 0 Y with h | h
      · rw [max_eq_left h] at h2
        have e3 : Z - Real.cos (φ + θ) = (Y * uu * uu - Real.cos (φ + θ)) + (Z - Y * uu * uu) := by ring
        rw [e3]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_le]
        constructor <;> linarith [h2.1, h2.2]
      · rw [max_eq_right h] at h2
        have h3 : Z = 0 := le_antisymm (by simpa using h2.2) hZ
        have h4 : Y * uu * uu ≤ 0 := by
          have := mul_nonneg hu.le hu.le
          nlinarith
        rw [h3, zero_sub, abs_neg, abs_of_nonneg hc, abs_of_nonpos (by linarith)]
        linarith
    · have h2 := shift_err (w.s * t.c + w.c * t.s)
      have e1 : (cv (rotC t w) - zz (φ + θ)).im = (((w.s * t.c + w.c * t.s) >>> 160 : ℕ) : ℝ) * uu - Real.sin (φ + θ) := rfl
      have e2 : (cv w * cv t - zz (φ + θ)).im = ((w.s * t.c + w.c * t.s : ℕ) : ℝ) * uu * uu - Real.sin (φ + θ) := by
        simp only [cv, zz, Complex.sub_im, Complex.mul_im]
        push_cast
        ring
      rw [e1, e2]
      set Y : ℝ := ((w.s * t.c + w.c * t.s : ℕ) : ℝ)
      set Z : ℝ := (((w.s * t.c + w.c * t.s) >>> 160 : ℕ) : ℝ) * uu
      have e3 : Z - Real.sin (φ + θ) = (Y * uu * uu - Real.sin (φ + θ)) + (Z - Y * uu * uu) := by ring
      rw [e3]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
  have h5 : E * (5 * uu) ≤ uu := by
    have : E * (5 * uu) ≤ 4096 * uu * (5 * uu) := mul_le_mul_of_nonneg_right hE (by positivity)
    nlinarith
  linarith

/- ### The table -/

/-- `t` is half the angle of `t'`, up to rounding. -/
def halfOK (t t' : Cs) : Bool :=
  decide (t.c ^ 2 ≤ t.s ^ 2 + 2 ^ 160 * t'.c + 2 ^ 161) && decide (t.s ^ 2 + 2 ^ 160 * t'.c ≤ t.c ^ 2 + 2 ^ 161) &&
    (decide (2 * t.c * t.s ≤ 2 ^ 160 * t'.s + 2 ^ 161) && decide (2 ^ 160 * t'.s ≤ 2 * t.c * t.s + 2 ^ 161)) && decide (85 * 2 ^ 160 ≤ 100 * t.c)

/-- `cos 60°`, `sin 60°`. -/
def lastOK (t : Cs) : Bool := decide (t.c = 2 ^ 159) && (decide (4 * t.s ^ 2 ≤ 3 * 2 ^ 320) && decide (3 * 2 ^ 320 ≤ 4 * (t.s + 2) ^ 2))

def tabChk : List Cs → Bool
  | [] => true
  | [t] => lastOK t
  | t :: t' :: l => halfOK t t' && tabChk (t' :: l)

theorem csTab_chk : tabChk csTab = true := by decide +kernel
theorem csTab_len : csTab.length = 64 := by decide +kernel

/-- Entry by entry within `5/2^160`, the angles double. -/
def TabGood : List Cs → ℝ → Prop
  | [], _ => True
  | t :: l, θ => ‖cv t - zz θ‖ ≤ 5 * uu ∧ TabGood l (2 * θ)

theorem last_err {t : Cs} (h : lastOK t = true) : ‖cv t - zz (π / 3)‖ ≤ 5 * uu := by
  have hu := uu_pos
  simp only [lastOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have e0 : (2 : ℝ) ^ 320 * uu ^ 2 = 1 := by
    have := uu_mul
    rw [show (320 : ℕ) = 160 + 160 by norm_num, pow_add]
    generalize (2 : ℝ) ^ 160 = q at this ⊢
    calc q * q * uu ^ 2 = (uu * q) ^ 2 := by ring
      _ = 1 := by rw [this]; norm_num
  have h2' : 4 * ((t.s : ℝ) * uu) ^ 2 ≤ 3 := by
    have h : 4 * (t.s : ℝ) ^ 2 ≤ 3 * 2 ^ 320 := by exact_mod_cast h2
    clear h1 h2 h3
    generalize (2 : ℝ) ^ 320 = q at e0 h
    calc 4 * ((t.s : ℝ) * uu) ^ 2 = 4 * (t.s : ℝ) ^ 2 * uu ^ 2 := by ring
      _ ≤ 3 * q * uu ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg uu)
      _ = 3 := by rw [mul_assoc, e0, mul_one]
  have h3' : 3 ≤ 4 * ((t.s : ℝ) * uu + 2 * uu) ^ 2 := by
    have h : 3 * 2 ^ 320 ≤ 4 * ((t.s : ℝ) + 2) ^ 2 := by exact_mod_cast h3
    clear h1 h2 h3
    generalize (2 : ℝ) ^ 320 = q at e0 h
    calc 3 = 3 * q * uu ^ 2 := by rw [mul_assoc, e0, mul_one]
      _ ≤ 4 * ((t.s : ℝ) + 2) ^ 2 * uu ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg uu)
      _ = 4 * ((t.s : ℝ) * uu + 2 * uu) ^ 2 := by ring
  clear h2 h3 e0
  have hs1 : 0 ≤ (t.s : ℝ) * uu := by positivity
  have h4 : (t.s : ℝ) * uu ≤ √3 / 2 := by nlinarith
  have h5 : √3 / 2 ≤ (t.s : ℝ) * uu + 2 * uu := by nlinarith
  have hc : (t.c : ℝ) * uu = 1 / 2 := by
    have h := uu_mul
    have h' : (t.c : ℝ) = 2 ^ 159 := by exact_mod_cast h1
    rw [h']
    rw [show (160 : ℕ) = 159 + 1 by norm_num, pow_succ] at h
    generalize (2 : ℝ) ^ 159 = q at h ⊢
    linarith
  clear h1
  have h6 := @norm_le_parts (cv t - zz (π / 3)) 0 (2 * uu) (by positivity)
    (by simp only [cv, zz, Complex.sub_re, Real.cos_pi_div_three, hc]; simp; positivity)
    (by
      simp only [cv, zz, Complex.sub_im, Real.sin_pi_div_three, Complex.zero_im, abs_zero, zero_add]
      rw [abs_le]
      constructor <;> linarith)
  rw [norm_zero] at h6
  linarith

theorem half_err {t t' : Cs} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 6) (h : halfOK t t' = true) (ht : ‖cv t' - zz (2 * θ)‖ ≤ 5 * uu) : ‖cv t - zz θ‖ ≤ 5 * uu := by
  have hu := uu_pos
  simp only [halfOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := h
  have e0 : (2 : ℝ) ^ 160 * uu = 1 := by rw [mul_comm]; exact uu_mul
  have uu2 : 0 ≤ uu * uu := by positivity
  have b1 : ((t.c : ℝ) * uu) ^ 2 ≤ ((t.s : ℝ) * uu) ^ 2 + t'.c * uu + 2 * uu := by
    have : (t.c : ℝ) ^ 2 ≤ t.s ^ 2 + 2 ^ 160 * t'.c + 2 ^ 161 := by exact_mod_cast a1
    calc ((t.c : ℝ) * uu) ^ 2 = t.c ^ 2 * (uu * uu) := by ring
      _ ≤ (t.s ^ 2 + 2 ^ 160 * t'.c + 2 ^ 161) * (uu * uu) := mul_le_mul_of_nonneg_right this uu2
      _ = (t.s * uu) ^ 2 + (2 ^ 160 * uu) * (t'.c * uu) + 2 * (2 ^ 160 * uu) * uu := by ring
      _ = _ := by rw [e0]; ring
  have b2 : ((t.s : ℝ) * uu) ^ 2 + t'.c * uu ≤ ((t.c : ℝ) * uu) ^ 2 + 2 * uu := by
    have : (t.s : ℝ) ^ 2 + 2 ^ 160 * t'.c ≤ t.c ^ 2 + 2 ^ 161 := by exact_mod_cast a2
    calc ((t.s : ℝ) * uu) ^ 2 + t'.c * uu = (t.s * uu) ^ 2 + (2 ^ 160 * uu) * (t'.c * uu) := by rw [e0]; ring
      _ = (t.s ^ 2 + 2 ^ 160 * t'.c) * (uu * uu) := by ring
      _ ≤ (t.c ^ 2 + 2 ^ 161) * (uu * uu) := mul_le_mul_of_nonneg_right this uu2
      _ = (t.c * uu) ^ 2 + 2 * (2 ^ 160 * uu) * uu := by ring
      _ = _ := by rw [e0]; ring
  have b3 : 2 * ((t.c : ℝ) * uu) * (t.s * uu) ≤ t'.s * uu + 2 * uu := by
    have : 2 * (t.c : ℝ) * t.s ≤ 2 ^ 160 * t'.s + 2 ^ 161 := by exact_mod_cast a3
    calc 2 * ((t.c : ℝ) * uu) * (t.s * uu) = 2 * t.c * t.s * (uu * uu) := by ring
      _ ≤ (2 ^ 160 * t'.s + 2 ^ 161) * (uu * uu) := mul_le_mul_of_nonneg_right this uu2
      _ = (2 ^ 160 * uu) * (t'.s * uu) + 2 * (2 ^ 160 * uu) * uu := by ring
      _ = _ := by rw [e0]; ring
  have b4 : (t'.s : ℝ) * uu ≤ 2 * ((t.c : ℝ) * uu) * (t.s * uu) + 2 * uu := by
    have : 2 ^ 160 * (t'.s : ℝ) ≤ 2 * t.c * t.s + 2 ^ 161 := by exact_mod_cast a4
    calc (t'.s : ℝ) * uu = (2 ^ 160 * uu) * (t'.s * uu) := by rw [e0]; ring
      _ = 2 ^ 160 * t'.s * (uu * uu) := by ring
      _ ≤ (2 * t.c * t.s + 2 ^ 161) * (uu * uu) := mul_le_mul_of_nonneg_right this uu2
      _ = 2 * (t.c * uu) * (t.s * uu) + 2 * (2 ^ 160 * uu) * uu := by ring
      _ = _ := by rw [e0]; ring
  have b5 : 85 / 100 ≤ (t.c : ℝ) * uu := by
    have : 85 * 2 ^ 160 ≤ 100 * (t.c : ℝ) := by exact_mod_cast a5
    have := mul_le_mul_of_nonneg_right this hu.le
    nlinarith
  have c1 : ‖cv t * cv t - cv t'‖ ≤ 3 * uu := by
    have e1 : (cv t * cv t - cv t').re = ((t.c : ℝ) * uu) ^ 2 - ((t.s : ℝ) * uu) ^ 2 - t'.c * uu := by simp only [cv, Complex.sub_re, Complex.mul_re]; ring
    have e2 : (cv t * cv t - cv t').im = 2 * ((t.c : ℝ) * uu) * (t.s * uu) - t'.s * uu := by simp only [cv, Complex.sub_im, Complex.mul_im]; ring
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [Complex.sq_norm, Complex.normSq_apply, e1, e2]
    have f1 : |((t.c : ℝ) * uu) ^ 2 - ((t.s : ℝ) * uu) ^ 2 - t'.c * uu| ≤ 2 * uu := by rw [abs_le]; constructor <;> linarith
    have f2 : |2 * ((t.c : ℝ) * uu) * (t.s * uu) - t'.s * uu| ≤ 2 * uu := by rw [abs_le]; constructor <;> linarith
    have g1 := sq_le_sq' (abs_le.1 f1).1 (abs_le.1 f1).2
    have g2 := sq_le_sq' (abs_le.1 f2).1 (abs_le.1 f2).2
    nlinarith
  have c2 : ‖(cv t - zz θ) * (cv t + zz θ)‖ ≤ 8 * uu := by
    have e1 : (cv t - zz θ) * (cv t + zz θ) = (cv t * cv t - cv t') + (cv t' - zz (2 * θ)) := by rw [two_mul, ← zz_mul]; ring
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith)
  have c3 : 17 / 10 ≤ ‖cv t + zz θ‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have h3 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h4 : θ ≤ 0.525 := by linarith [Real.pi_lt_d2]
    have h5 : θ ^ 2 ≤ 0.525 ^ 2 := pow_le_pow_left₀ h0 h4 2
    simp only [cv, zz, Complex.add_re]
    norm_num at h5
    linarith
  rw [norm_mul] at c2
  nlinarith [norm_nonneg (cv t - zz θ), mul_le_mul_of_nonneg_left c3 (norm_nonneg (cv t - zz θ))]

theorem tabGood_of_chk : ∀ (l : List Cs) (θ : ℝ), tabChk l = true → θ * 2 ^ l.length = 2 * (π / 3) → TabGood l θ
  | [], _, _, _ => trivial
  | [t], θ, h, hθ => by
    have e : θ = π / 3 := by simp at hθ; linarith
    exact ⟨e ▸ last_err h, trivial⟩
  | t :: t' :: l, θ, h, hθ => by
    have h' : halfOK t t' = true ∧ tabChk (t' :: l) = true := by rw [tabChk, Bool.and_eq_true] at h; exact h
    have ih := tabGood_of_chk (t' :: l) (2 * θ) h'.2 (by rw [← hθ, List.length_cons (a := t)]; ring)
    have hp : (1 : ℝ) ≤ 2 ^ l.length := one_le_pow₀ (by norm_num)
    have e1 : θ * (4 * 2 ^ l.length) = 2 * (π / 3) := by rw [← hθ]; simp only [List.length_cons]; ring
    have h0 : 0 ≤ θ := by
      by_contra hn
      have : θ * (4 * 2 ^ l.length) < 0 := mul_neg_of_neg_of_pos (not_le.1 hn) (by positivity)
      linarith [Real.pi_pos]
    have h1 : θ ≤ π / 6 := by nlinarith
    exact ⟨half_err h0 h1 h'.1 ih.1, ih⟩

theorem TabGood.drop : ∀ (l : List Cs) (θ : ℝ) (k : ℕ), TabGood l θ → TabGood (l.drop k) (θ * 2 ^ k)
  | l, θ, 0, h => by simpa using h
  | [], θ, k + 1, _ => by simp [TabGood]
  | t :: l, θ, k + 1, h => by
    have := TabGood.drop l (2 * θ) k h.2
    rw [List.drop_succ_cons, show θ * 2 ^ (k + 1) = 2 * θ * 2 ^ k by ring]
    exact this

theorem dropL_drop {α : Type} : ∀ (i : ℕ) (l : List α), dropL l i = l.drop i
  | 0, _ => rfl
  | i + 1, [] => by
    have := dropL_drop i ([] : List α)
    rw [List.drop_nil] at this ⊢
    exact this
  | i + 1, _ :: l => dropL_drop i l

theorem csTab_good : TabGood csTab (π / 6 / 2 ^ 62) := by
  apply tabGood_of_chk _ _ csTab_chk
  rw [csTab_len]
  ring

/-- The unit of `tabAt J`. -/
theorem tabAt_good {J : ℕ} (hJ : J ≤ 62) : TabGood (tabAt J) (π / 6 / 2 ^ J) ∧ (tabAt J).length = J + 2 := by
  have e : tabAt J = csTab.drop (62 - J) := dropL_drop _ _
  rw [e]
  constructor
  · have h := TabGood.drop csTab _ (62 - J) csTab_good
    have e2 : π / 6 / 2 ^ 62 * 2 ^ (62 - J) = π / 6 / 2 ^ J := by
      have e3 : (2 : ℝ) ^ 62 = 2 ^ J * 2 ^ (62 - J) := by rw [← pow_add]; congr 1; omega
      rw [e3]
      field_simp
    rwa [e2] at h
  · rw [List.length_drop, csTab_len]
    omega

/- ### Cosine and sine of `x` units -/

theorem csGo_err : ∀ (l : List Cs) (θ : ℝ) (x : ℕ), TabGood l θ → 0 ≤ θ → x < 2 ^ l.length → x * θ ≤ π / 2 → l.length ≤ 64 →
    ‖cv (csGo l x) - zz (x * θ)‖ ≤ 8 * l.length * uu
  | [], θ, x, _, _, hx, _, _ => by
    have e : x = 0 := by simpa using hx
    have h1 : cv (csGo [] x) = zz (x * θ) := by
      have e1 : cv (csGo [] x) = cv ⟨2 ^ 160, 0⟩ := rfl
      rw [e1, e]
      apply Complex.ext
      · simp only [cv, zz, Nat.cast_zero, zero_mul, Real.cos_zero]
        rw [Nat.cast_pow, mul_comm]
        exact uu_mul
      · simp [cv, zz]
    rw [h1]
    simp
  | t :: l, θ, x, h, h0, hx, hs, hl => by
    have hu := uu_pos
    have hl' : l.length ≤ 63 := by rw [List.length_cons] at hl; omega
    have hl2 : (l.length : ℝ) ≤ 63 := by exact_mod_cast hl'
    have hx2 : x / 2 < 2 ^ l.length := by
      rw [List.length_cons, pow_succ] at hx
      omega
    have e1 : (x : ℝ) = 2 * ((x / 2 : ℕ) : ℝ) + ((x % 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod x 2).symm
    have hm : (0 : ℝ) ≤ ((x % 2 : ℕ) : ℝ) * θ := by positivity
    have e2 : (x : ℝ) * θ = ((x / 2 : ℕ) : ℝ) * (2 * θ) + ((x % 2 : ℕ) : ℝ) * θ := by rw [e1]; push_cast; ring
    have ih := csGo_err l (2 * θ) (x / 2) h.2 (by positivity) hx2 (by linarith) (by omega)
    have e3 : csGo (t :: l) x = @Bool.rec (fun _ => Cs) (csGo l (x / 2)) (rotC t (csGo l (x / 2))) (Nat.beq (x % 2) 1) := rfl
    have hlen : ((t :: l).length : ℝ) = l.length + 1 := by simp
    rw [e3, hlen]
    rcases Nat.mod_two_eq_zero_or_one x with hm2 | hm2
    · rw [hm2] at e2 ⊢
      have e4 : (x : ℝ) * θ = ((x / 2 : ℕ) : ℝ) * (2 * θ) := by rw [e2]; simp
      rw [e4]
      refine le_trans ih ?_
      nlinarith
    · rw [hm2] at e2 ⊢
      have e4 : (x : ℝ) * θ = ((x / 2 : ℕ) : ℝ) * (2 * θ) + θ := by rw [e2]; simp
      rw [e4]
      refine le_trans (rotC_err h0 (by positivity) (by linarith) ih h.1 ?_) (le_of_eq (by ring))
      nlinarith

/-- Both parts. -/
theorem parts_of_norm {w : Cs} {θ E : ℝ} (h : ‖cv w - zz θ‖ ≤ E) : |(w.c : ℝ) * uu - Real.cos θ| ≤ E ∧ |(w.s : ℝ) * uu - Real.sin θ| ≤ E :=
  ⟨(Complex.abs_re_le_norm (cv w - zz θ)).trans h, (Complex.abs_im_le_norm (cv w - zz θ)).trans h⟩

/-- `x ≤ 90°` in units of `30°/2^J`. -/
theorem csAt_err {J x : ℕ} (hJ : J ≤ 62) (hx : x ≤ 3 * 2 ^ J) : ‖cv (csGo (tabAt J) x) - zz (π / 6 * (x / 2 ^ J))‖ ≤ 512 * uu := by
  obtain ⟨h1, h2⟩ := tabAt_good hJ
  have hu := uu_pos
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have h3 : (x : ℝ) / 2 ^ J ≤ 3 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hx
  have e : (x : ℝ) * (π / 6 / 2 ^ J) = π / 6 * (x / 2 ^ J) := by ring
  have h4 := csGo_err (tabAt J) _ x h1 (by positivity) (by rw [h2, pow_add]; have : 0 < 2 ^ J := by positivity
                                                           omega) (by rw [e]; nlinarith [Real.pi_pos]) (by omega)
  rw [e, h2] at h4
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ hu.le)
  have : ((J + 2 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast (by omega : J + 2 ≤ 64)
  linarith

theorem csU_err {x : ℕ} (hx : x ≤ 3145728) : ‖cv (csU x) - zz (ang x)‖ ≤ 512 * uu := csAt_err (J := 20) (by norm_num) (by norm_num; exact hx)

theorem sinU_err {x : ℕ} (hx : x ≤ 6291456) : |(sinU x : ℝ) * uu - Real.sin (ang x)| ≤ 512 * uu := by
  unfold sinU
  rcases le_or_gt x 3145728 with h | h
  · have e : Nat.ble x 3145728 = true := Nat.ble_eq_true_of_le h
    rw [e]
    exact (parts_of_norm (csU_err h)).2
  · have e : Nat.ble x 3145728 = false := by
      rw [Bool.eq_false_iff]
      intro h'
      exact absurd (Nat.le_of_ble_eq_true h') (by omega)
    rw [e]
    have h2 := (parts_of_norm (csU_err (x := 6291456 - x) (by omega))).2
    have e2 : ang (6291456 - x) = π - ang x := by
      unfold ang
      rw [Nat.cast_sub hx]
      push_cast
      ring
    rw [e2, Real.sin_pi_sub] at h2
    exact h2

end

end E99Hoop.PairCert
