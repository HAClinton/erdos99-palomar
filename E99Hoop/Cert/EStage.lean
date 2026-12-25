module

public import E99Hoop.Cert.EChunk

@[expose] public section

/-!
# The table of `E`: `theorem eStage : EStage 2560` (push PAIRCERT, helper C)

The digit of `w = (z/8) sin θ` is right to 3 units (`w_err`), so `U^k = exp(8 i k w)` to `pwB + 96` units (`pow_true`); of the two factors of `E`, at `θ + 120°` and at `θ`, one has
`|w| ≤ 0.786`, where the bound is 620 and not 1740 (`one_small`). Together `1740 + 620 + 2·96 + 1 ≤ 2560` units of `2^-su`.
-/

open Real

set_option autoImplicit false
set_option maxRecDepth 10000

namespace E99Hoop.PairCert

namespace Tab

/- ### Real numbers -/

theorem abs_sin_add_cos (x : ℝ) : |Real.sin x| + |Real.cos x| ≤ 3 / 2 := by
  have h := Real.sin_sq_add_cos_sq x
  rw [← sq_abs (Real.sin x), ← sq_abs (Real.cos x)] at h
  nlinarith [sq_nonneg (|Real.sin x| - |Real.cos x|), abs_nonneg (Real.sin x), abs_nonneg (Real.cos x)]

/-- `4πR/√3/8` -/
noncomputable def zt (R : ℝ) : ℝ := 4 * π * R / √3 / 8

theorem zt_bd {R : ℝ} (h0 : 1 / 2 ≤ R) (h1 : R ≤ 1) : 0 ≤ zt R ∧ zt R ≤ 906903 / 1000000 := by
  have p1 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have s : (173205 : ℝ) / 100000 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have s0 : 0 < √3 := by positivity
  unfold zt
  refine ⟨by positivity, ?_⟩
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The digit of `w`, in real numbers. -/
theorem w_err {S x1 x2 f g R φ t : ℝ} (hS : 2 ^ 24 ≤ S) (h0 : 1 / 2 ≤ R) (h1 : R ≤ 1) (e1 : |x1 - 2 * S * zt R * Real.cos φ| ≤ 1) (e2 : |x2 - 2 * S * zt R * Real.sin φ| ≤ 1)
    (hf : |f - S * Real.sin t| ≤ 1) (hg : |g - S * Real.cos t| ≤ 1) : |(x1 * f + x2 * g) / (2 * S) - S * (zt R * Real.sin (t + φ))| ≤ 5 / 2 := by
  obtain ⟨z0, z1⟩ := zt_bd h0 h1
  have S0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have a1 := abs_sin_add_cos t
  have a2 := abs_sin_add_cos φ
  set z := zt R
  have e : (x1 * f + x2 * g) / (2 * S) - S * (z * Real.sin (t + φ)) =
      ((x1 - 2 * S * z * Real.cos φ) * f + (x2 - 2 * S * z * Real.sin φ) * g + 2 * S * z * (Real.cos φ * (f - S * Real.sin t) + Real.sin φ * (g - S * Real.cos t))) / (2 * S) := by
    rw [Real.sin_add]; field_simp; ring
  have b1 : |f| ≤ S * |Real.sin t| + 1 := by
    have := abs_add_le (f - S * Real.sin t) (S * Real.sin t)
    rw [sub_add_cancel, abs_mul, abs_of_pos S0] at this; linarith
  have b2 : |g| ≤ S * |Real.cos t| + 1 := by
    have := abs_add_le (g - S * Real.cos t) (S * Real.cos t)
    rw [sub_add_cancel, abs_mul, abs_of_pos S0] at this; linarith
  have c1 : |(x1 - 2 * S * z * Real.cos φ) * f| ≤ |f| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) e1
  have c2 : |(x2 - 2 * S * z * Real.sin φ) * g| ≤ |g| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) e2
  have c3 : |Real.cos φ * (f - S * Real.sin t)| ≤ |Real.cos φ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hf
  have c4 : |Real.sin φ * (g - S * Real.cos t)| ≤ |Real.sin φ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hg
  have c5 : |2 * S * z * (Real.cos φ * (f - S * Real.sin t) + Real.sin φ * (g - S * Real.cos t))| ≤ 2 * S * z * (3 / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * S * z)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (by positivity)
  have c6 : 2 * S * z * (3 / 2) ≤ 2 * S * (13604 / 10000) := by nlinarith
  rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * S), div_le_iff₀ (by positivity)]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have c7 : S * |Real.sin t| + S * |Real.cos t| ≤ S * (3 / 2) := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left a1 S0.le
  linarith

theorem norm_exp_sub (a b : ℝ) : ‖Complex.exp ((a : ℝ) * Complex.I) - Complex.exp ((b : ℝ) * Complex.I)‖ ≤ |a - b| := by
  have e : Complex.exp ((a : ℝ) * Complex.I) - Complex.exp ((b : ℝ) * Complex.I) =
      ((Real.cos a - Real.cos b : ℝ) : ℂ) + ((Real.sin a - Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [e]
  refine norm_le_of_sq (abs_nonneg _) ?_
  rw [sq_abs]
  have h := Real.one_sub_sq_div_two_le_cos (x := a - b)
  rw [Real.cos_sub] at h
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

/-- `sin²θ + sin θ sin(θ + 120°) + sin²(θ + 120°) = 3/4`: one of the two is at most `√3/2`. -/
theorem one_small {R a b θ : ℝ} (h0 : 1 / 2 ≤ R) (h1 : R ≤ 1) (ha : |a - zt R * Real.sin (θ + 2 * π / 3)| ≤ 1 / 1000000) (hb : |b - zt R * Real.sin θ| ≤ 1 / 1000000) :
    pwB a + pwB b ≤ 2360 := by
  obtain ⟨z0, z1⟩ := zt_bd h0 h1
  have key : |a| ≤ 786 / 1000 ∨ |b| ≤ 786 / 1000 := by
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    set z := zt R
    set s := Real.sin (θ + 2 * π / 3) with hs
    set t := Real.sin θ with ht
    have m : ∀ {x y : ℝ}, 786 / 1000 < |x| → |x - z * y| ≤ 1 / 1000000 → 8666 / 10000 < |y| := by
      intro x y hx hy
      have k := abs_add_le (x - z * y) (z * y)
      rw [sub_add_cancel, abs_mul, abs_of_nonneg z0] at k
      by_contra hn
      push Not at hn
      have := mul_le_mul z1 hn (abs_nonneg y) (by norm_num)
      linarith
    have d1 := m c1 ha
    have d2 := m c2 hb
    have e : s ^ 2 + s * t + t ^ 2 = 3 / 4 := by
      have e1 : s = -t / 2 + √3 / 2 * Real.cos θ := by
        rw [hs, Real.sin_add, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
      have e2 := Real.sin_sq_add_cos_sq θ
      have e3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [e1]
      rw [← ht] at e2
      linear_combination (3 / 4 : ℝ) * e2 + (1 / 4 * Real.cos θ ^ 2) * e3
    have e4 : -(|s| * |t|) ≤ s * t := by rw [← abs_mul]; exact neg_abs_le _
    have e5 : (8666 / 10000 : ℝ) * (8666 / 10000) ≤ |s| * |t| := mul_le_mul d1.le d2.le (by norm_num) (abs_nonneg _)
    nlinarith [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
  have pa := pwB_le a
  have pb := pwB_le b
  rcases key with h | h
  · have : pwB a = 620 := by unfold pwB; rw [if_pos h]
    linarith
  · have : pwB b = 620 := by unfold pwB; rw [if_pos h]
    linarith

section

variable {su : ℕ} {cs sn : List ℕ} {cl sl : ℤ} {M : ℕ}

/-- The powers of `U` at the true angle `w`. -/
theorem pow_true (h : CoefOK su cs sn cl sl M) {W : ℤ} {w : ℝ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (hw : |(W : ℝ) - 2 ^ su * w| ≤ 3) {k : ℕ} (hk : k < 5) :
    ‖cx (powI su cs sn cl sl W k) - ((2 ^ su : ℝ) : ℂ) * Complex.exp ((8 * k * w : ℝ) * Complex.I)‖ ≤ pwB ((W : ℝ) / 2 ^ su) + 96 := by
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have h1 := pow_err h hW k hk
  have eS : ((2 : ℂ) ^ su) = ((2 ^ su : ℝ) : ℂ) := by rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [eS] at h1
  generalize powI su cs sn cl sl W k = z at h1 ⊢
  have h2 := norm_exp_sub (8 * k * ((W : ℝ) / 2 ^ su)) (8 * k * w)
  have e : cx z - ((2 ^ su : ℝ) : ℂ) * Complex.exp ((8 * k * w : ℝ) * Complex.I) = (cx z - ((2 ^ su : ℝ) : ℂ) * Complex.exp ((8 * k * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I)) +
      ((2 ^ su : ℝ) : ℂ) * (Complex.exp ((8 * k * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) - Complex.exp ((8 * k * w : ℝ) * Complex.I)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S0.le]
  refine (mul_le_mul_of_nonneg_left h2 S0.le).trans ?_
  have e2 : (2 : ℝ) ^ su * |8 * k * ((W : ℝ) / 2 ^ su) - 8 * k * w| = 8 * k * |(W : ℝ) - 2 ^ su * w| := by
    have e3 : (8 : ℝ) * k * ((W : ℝ) / 2 ^ su) - 8 * k * w = 8 * k * ((W : ℝ) - 2 ^ su * w) / 2 ^ su := by field_simp
    rw [e3, abs_div, abs_of_pos S0, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * k)]
    field_simp
  rw [e2]
  have k4 : (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
  have := mul_le_mul (by linarith : (8 : ℝ) * k ≤ 32) hw (abs_nonneg _) (by norm_num)
  linarith

theorem pow_nrm (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k < 5) :
    Nrm su (powI su cs sn cl sl W k).1 (powI su cs sn cl sl W k).2 := by
  have h1 := (pow_norm h hW hk).1
  have hS := S_big h.su_lo
  generalize powI su cs sn cl sl W k = z at h1 ⊢
  unfold cx at h1
  rw [show ((z.1 : ℤ) : ℂ) = ((z.1 : ℝ) : ℂ) by push_cast; rfl, show ((z.2 : ℤ) : ℂ) = ((z.2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_add_mul_I] at h1
  have h2 := (Real.sqrt_le_iff.1 h1).2
  have h3 : (4 : ℝ) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤ 5 * (2 ^ su * 2 ^ su) := by nlinarith
  unfold Nrm; exact_mod_cast h3

end

/-- The conjugate, or not. -/
theorem cx_sg (w : Wave) {S N x : ℝ} {z : ℤ × ℤ} (h : ‖cx z - (S : ℂ) * Complex.exp ((x : ℝ) * Complex.I)‖ ≤ N) :
    ‖cx (z.1, w.sg * z.2) - (S : ℂ) * Complex.exp (((w.sg : ℝ) * x : ℝ) * Complex.I)‖ ≤ N := by
  unfold Wave.sg; split_ifs
  · simpa using h
  · have e : cx (z.1, (-1) * z.2) - (S : ℂ) * Complex.exp ((((-1 : ℤ) : ℝ) * x : ℝ) * Complex.I) = (starRingEnd ℂ) (cx z - (S : ℂ) * Complex.exp ((x : ℝ) * Complex.I)) := by
      rw [map_sub, map_mul, ← Complex.exp_conj]
      simp [cx]
    rw [e, Complex.norm_conj]; exact h

/-- **The digits of `E`** from those of the two powers. -/
theorem eD_err {P : Par} (hP : P.Good) (w : Wave) {x y : ℤ × ℤ} {A B a b : ℝ} (hx : ‖cx x - ((2 ^ P.su : ℝ) : ℂ) * Complex.exp ((a : ℝ) * Complex.I)‖ ≤ A)
    (hy : ‖cx y - ((2 ^ P.su : ℝ) : ℂ) * Complex.exp ((b : ℝ) * Complex.I)‖ ≤ B) (A0 : 0 ≤ A) (A1 : A ≤ 1836) (B1 : B ≤ 1836) (AB : A + B ≤ 2552) :
    |((eD P w x y).1 : ℝ) - 2 ^ P.se * Real.cos (a + w.sg * b)| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
      |((eD P w x y).2 : ℝ) - 2 ^ P.se * Real.sin (a + w.sg * b)| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) := by
  have hs := hP.su_lo
  have h2 := hP.se_hi
  have hS := S_big hs
  have S0 : (0 : ℝ) < 2 ^ P.su := by positivity
  have E0 : (0 : ℝ) < 2 ^ P.se := by positivity
  have p := prod_err S0 A0 (Complex.norm_exp_ofReal_mul_I a) (Complex.norm_exp_ofReal_mul_I ((w.sg : ℝ) * b)) hx (cx_sg w hy)
  have p2 : A * B / 2 ^ P.su ≤ 1 := by
    rw [div_le_iff₀ S0]
    have B0 : 0 ≤ B := (norm_nonneg _).trans hy
    have : A * B ≤ 1836 * 1836 := mul_le_mul A1 B1 B0 (by norm_num)
    linarith
  have p3 := p.trans (by linarith : A + B + A * B / 2 ^ P.su ≤ 2560)
  set S : ℝ := 2 ^ P.su
  set zr : ℤ := x.1 * y.1 - w.sg * (x.2 * y.2) with hzr
  set zi : ℤ := x.2 * y.1 + w.sg * (x.1 * y.2) with hzi
  have e : cx x * cx (y.1, w.sg * y.2) / (S : ℂ) - (S : ℂ) * (Complex.exp ((a : ℝ) * Complex.I) * Complex.exp (((w.sg : ℝ) * b : ℝ) * Complex.I)) =
      (((zr : ℝ) / S - S * Real.cos (a + w.sg * b) : ℝ) : ℂ) + (((zi : ℝ) / S - S * Real.sin (a + w.sg * b) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hzr, hzi]
    simp only [cx]
    push_cast
    linear_combination ((x.2 : ℂ) * (w.sg * y.2) / (S : ℂ)) * Complex.I_sq
  rw [e] at p3
  have r1 := (Complex.abs_re_le_norm _).trans p3
  have r2 := (Complex.abs_im_le_norm _).trans p3
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero] at r1
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add] at r2
  have fin : ∀ (z : ℤ) (v : ℝ), |(z : ℝ) / S - S * v| ≤ 2560 → |(mE P z : ℝ) - 2 ^ P.se * v| ≤ 1 / 2 + 2 ^ P.se * (2560 / S) := by
    intro z v hv
    have m := floor_err z (k := 2 * P.su - P.se) (by omega)
    have e1 : (2 : ℝ) ^ (2 * P.su - P.se) * 2 ^ P.se = S * S := by
      rw [← pow_add, show 2 * P.su - P.se + P.se = P.su + P.su by omega, pow_add]
    have q0 : (0 : ℝ) < 2 ^ (2 * P.su - P.se) := by positivity
    have e2 : (z : ℝ) / 2 ^ (2 * P.su - P.se) = 2 ^ P.se * ((z : ℝ) / S / S) := by
      rw [div_div, ← e1]; field_simp
    have e3 : 2 ^ P.se * ((z : ℝ) / S / S) - 2 ^ P.se * v = 2 ^ P.se * (((z : ℝ) / S - S * v) / S) := by field_simp
    have e4 : |2 ^ P.se * (((z : ℝ) / S - S * v) / S)| ≤ 2 ^ P.se * (2560 / S) := by
      rw [abs_mul, abs_of_pos E0, abs_div, abs_of_pos S0]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv S0.le) E0.le
    rw [e2] at m
    unfold mE
    rw [← e3] at e4
    rw [abs_le] at m e4 ⊢
    constructor <;> linarith [m.1, m.2, e4.1, e4.2]
  exact ⟨fin zr _ r1, fin zi _ r2⟩

/- ### The theorem -/

theorem powOK_rows {P : Par} {G : Glob} {M : ℕ} (hP : P.Good) (h : PowOK P G M) : ∃ cv sv : ℤ, RowsOK P G.cs G.sn G.cl G.sl G.one G.zero cv sv M := by
  obtain ⟨cv, c1, c2⟩ := h.cl
  obtain ⟨sv, s1, s2⟩ := h.sl
  exact ⟨cv, sv, ⟨⟨hP.su_lo, h.cs_len, h.sn_len, h.cs, h.sn, c1, s1, h.M_lo, h.taylor⟩, c2, s2, h.one, IsPack.congr h.zero fun _ _ => (zero_add _).symm⟩⟩

/-- `θ + 120°` is `nc/3` chunks further. -/
theorem sin_third {c k z l : ℕ} (hc : 0 < c) (hk : 0 < k) (φ : ℝ) :
    Real.sin (2 * π * ((c * ((z + k) % (3 * k)) + l : ℕ) : ℝ) / ((c * (3 * k) : ℕ) : ℝ) + φ) = Real.sin (2 * π * ((c * z + l : ℕ) : ℝ) / ((c * (3 * k) : ℕ) : ℝ) + φ + 2 * π / 3) := by
  have h := Nat.mod_add_div (z + k) (3 * k)
  set r := (z + k) % (3 * k)
  set q := (z + k) / (3 * k)
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h' : (r : ℝ) = z + k - 3 * k * q := by
    have : (r : ℝ) + 3 * k * q = z + k := by exact_mod_cast h
    linarith
  have e : 2 * π * ((c * r + l : ℕ) : ℝ) / ((c * (3 * k) : ℕ) : ℝ) + φ = 2 * π * ((c * z + l : ℕ) : ℝ) / ((c * (3 * k) : ℕ) : ℝ) + φ + 2 * π / 3 - (q : ℕ) * (2 * π) := by
    push_cast; rw [h']; field_simp; ring
  rw [e, Real.sin_sub_nat_mul_two_pi]

end Tab

open Tab in
/-- **Stage 0.** -/
theorem eStage : EStage 2560 := by
  intro P G M R o hP hG R0 R1 hO _ hg5 hgq
  obtain ⟨cv, sv, hR⟩ := powOK_rows hP hG
  obtain ⟨f, f1, f2⟩ := hG.sinT
  obtain ⟨g, g1, g2⟩ := hG.cosT
  obtain ⟨o1, o2⟩ := hO
  have co := hR.coef
  have hs := hP.su_lo
  have hS := S_big hs
  have S0 : (0 : ℝ) < 2 ^ P.su := by positivity
  have hc := Par.Good.c_pos hP
  obtain ⟨k, hk⟩ := hP.nc_three
  have hnc := hP.nc_pos
  have k0 : 0 < k := by omega
  have hk3 : P.con.nc3 = k := by rw [Par.con_nc3, hk]; omega
  obtain ⟨z0, z1⟩ := zt_bd R0 R1
  set φ : ℝ := ang o.f with hφ
  set θ : ℕ → ℝ := fun j => 2 * π * j / P.n + φ with hθ
  set W : ℕ → ℤ := wD P o.x1 o.x2 f g with hW
  -- the digit of `w`
  have o1' : |(o.x1 : ℝ) - 2 * 2 ^ P.su * zt R * Real.cos φ| ≤ 1 := by
    have : (2 : ℝ) ^ (P.su + 1) * (4 * π * R / √3 / 8) = 2 * 2 ^ P.su * zt R := by rw [pow_succ]; unfold zt; ring
    rw [this] at o1; exact o1
  have o2' : |(o.x2 : ℝ) - 2 * 2 ^ P.su * zt R * Real.sin φ| ≤ 1 := by
    have : (2 : ℝ) ^ (P.su + 1) * (4 * π * R / √3 / 8) = 2 * 2 ^ P.su * zt R := by rw [pow_succ]; unfold zt; ring
    rw [this] at o2; exact o2
  have we : ∀ j < P.n, |((o.x1 : ℝ) * f j + o.x2 * g j) / (2 * 2 ^ P.su) - 2 ^ P.su * (zt R * Real.sin (θ j))| ≤ 5 / 2 := fun j hj =>
    w_err hS R0 R1 o1' o2' (f2 j hj) (g2 j hj)
  have wS : ∀ j : ℕ, |zt R * Real.sin (θ j)| ≤ 906903 / 1000000 := by
    intro j
    rw [abs_mul, abs_of_nonneg z0]
    exact (mul_le_of_le_one_right z0 (Real.abs_sin_le_one _)).trans z1
  have w3 : ∀ j < P.n, |(W j : ℝ) - 2 ^ P.su * (zt R * Real.sin (θ j))| ≤ 3 := by
    intro j hj
    have m := floor_err ((o.x1 : ℤ) * f j + o.x2 * g j) (k := P.su + 1) (Nat.succ_pos _)
    have e : (((o.x1 : ℤ) * f j + o.x2 * g j : ℤ) : ℝ) / 2 ^ (P.su + 1) = ((o.x1 : ℝ) * f j + o.x2 * g j) / (2 * 2 ^ P.su) := by push_cast; rw [pow_succ]; ring
    rw [e] at m
    have w := we j hj
    have : (W j : ℝ) = ((((o.x1 : ℤ) * f j + o.x2 * g j + 2 ^ (P.su + 1 - 1)) / 2 ^ (P.su + 1) : ℤ) : ℝ) := rfl
    rw [this]
    rw [abs_le] at m w ⊢
    constructor <;> linarith [m.1, m.2, w.1, w.2]
  have wy : ∀ j < P.n, |(W j : ℝ) / 2 ^ P.su - zt R * Real.sin (θ j)| ≤ 1 / 1000000 := by
    intro j hj
    have e : (W j : ℝ) / 2 ^ P.su - zt R * Real.sin (θ j) = ((W j : ℝ) - 2 ^ P.su * (zt R * Real.sin (θ j))) / 2 ^ P.su := by field_simp
    rw [e, abs_div, abs_of_pos S0, div_le_iff₀ S0]
    have := w3 j hj; linarith
  have w9 : ∀ j < P.n, |(W j : ℝ) / 2 ^ P.su| ≤ 907 / 1000 := by
    intro j hj
    have a := wy j hj
    have b := wS j
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hb : ∀ j < P.n, |(o.x1 : ℤ) * f j + o.x2 * g j| ≤ 3 * (2 ^ P.su * 2 ^ P.su) := by
    intro j hj
    have a := we j hj
    have b := wS j
    have h : |(o.x1 : ℝ) * f j + o.x2 * g j| ≤ 3 * (2 ^ P.su * 2 ^ P.su) := by
      have e : (o.x1 : ℝ) * f j + o.x2 * g j = 2 * 2 ^ P.su * ((((o.x1 : ℝ) * f j + o.x2 * g j) / (2 * 2 ^ P.su) - 2 ^ P.su * (zt R * Real.sin (θ j))) +
          2 ^ P.su * (zt R * Real.sin (θ j))) := by field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * 2 ^ P.su)]
      have b' : |2 ^ P.su * (zt R * Real.sin (θ j))| ≤ 2 ^ P.su * (906903 / 1000000) := by
        rw [abs_mul, abs_of_pos S0]; exact mul_le_mul_of_nonneg_left b S0.le
      have c := (abs_add_le (((o.x1 : ℝ) * f j + o.x2 * g j) / (2 * 2 ^ P.su) - 2 ^ P.su * (zt R * Real.sin (θ j))) (2 ^ P.su * (zt R * Real.sin (θ j)))).trans
        (add_le_add a b')
      have := mul_le_mul_of_nonneg_left c (by positivity : (0 : ℝ) ≤ 2 * 2 ^ P.su)
      nlinarith
    exact_mod_cast h
  -- the rows of the powers
  set wc := wChunks P.con G.sinT G.cosT o.x1 o.x2 with hwc
  have wl : wc.length = P.nc := wChunks_length _ _ _ _ _
  set pf := powers P.con G.cs G.sn G.cl G.sl G.one G.zero with hpf
  have pl : (mapL pf wc).length = P.nc := by rw [mapL_eq, List.length_map, wl]
  have hlen : ∀ y ∈ mapL pf wc, y.re.length = 5 ∧ y.im.length = 5 := by
    intro y hy
    rw [mapL_eq, List.mem_map] at hy
    obtain ⟨w, -, rfl⟩ := hy
    exact ⟨rfl, rfl⟩
  have hin : ∀ {z l : ℕ}, z < P.nc → l < P.c → P.c * z + l < P.n := by
    intro z l hz hl
    unfold Par.n
    calc P.c * z + l < P.c * z + P.c := by omega
      _ = P.c * (z + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hz
  have rows : ∀ z < P.nc, ∀ q < 5, Row P (((mapL pf wc).getD z (pf 0)).re.getD q 0) (fun l => (powI P.su G.cs G.sn cv sv (W (P.c * z + l)) q).1) ∧
      Row P (((mapL pf wc).getD z (pf 0)).im.getD q 0) (fun l => (powI P.su G.cs G.sn cv sv (W (P.c * z + l)) q).2) := by
    intro z hz q hq
    rw [mapL_eq, getD_map' pf wc (by rw [wl]; exact hz) (pf 0) 0]
    exact powers_row hP hR (wChunks_row hP f1 g1 hb hz) (fun l hl => w9 _ (hin hz hl)) q hq
  -- the digits of `E`
  set wv : ℕ → ℕ → Wave := fun p i => (G.groups.getD p []).getD i ⟨0, true⟩ with hwv
  have hq5 : ∀ p < 5, ∀ i < waveNum G.groups p, (wv p i).q < 5 := by
    intro p hp i hi
    have h1 : G.groups.getD p [] ∈ G.groups := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    refine hgq _ h1 _ ?_
    simp only [hwv]
    rw [List.getD_eq_getElem?_getD (l := G.groups.getD p []), List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  let ed : ℕ → ℕ → ℕ → ℤ × ℤ := fun p i j => eD P (wv p i) (powI P.su G.cs G.sn cv sv (W (P.c * ((j / P.c + k) % P.nc) + j % P.c)) p) (powI P.su G.cs G.sn cv sv (W j) (wv p i).q)
  have err : ∀ p < 5, ∀ i < waveNum G.groups p, ∀ j < P.n,
      |((ed p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang o.f) p (wv p i))| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
      |((ed p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang o.f) p (wv p i))| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) := by
    intro p hp i hi j hj
    have hz : (j / P.c + k) % P.nc < P.nc := Nat.mod_lt _ hnc
    have hl : j % P.c < P.c := Nat.mod_lt _ hc
    set j1 := P.c * ((j / P.c + k) % P.nc) + j % P.c with hj1
    have hj1n : j1 < P.n := hin hz hl
    have es : Real.sin (θ j1) = Real.sin (θ j + 2 * π / 3) := by
      have := sin_third (c := P.c) (k := k) (z := j / P.c) (l := j % P.c) hc k0 φ
      rw [Nat.div_add_mod] at this
      simp only [hθ, hj1, Par.n, hk]
      exact this
    have a1 := pow_true co (w9 _ hj1n) (w3 _ hj1n) hp
    have a2 := pow_true co (w9 _ hj) (w3 _ hj) (hq5 p hp i hi)
    have b1 := wy _ hj1n
    rw [es] at a1 b1
    have small := one_small R0 R1 b1 (wy _ hj)
    have n1 := pwB_nonneg ((W j1 : ℝ) / 2 ^ P.su)
    have u1 := pwB_le ((W j1 : ℝ) / 2 ^ P.su)
    have u2 := pwB_le ((W j : ℝ) / 2 ^ P.su)
    have r := eD_err hP (wv p i) a1 a2 (by linarith) (by linarith) (by linarith) (by linarith)
    have ep : 8 * (p : ℝ) * (zt R * Real.sin (θ j + 2 * π / 3)) + ((wv p i).sg : ℝ) * (8 * ((wv p i).q : ℝ) * (zt R * Real.sin (θ j))) =
        phase R (2 * π * j / P.n + ang o.f) p (wv p i) := by
      unfold phase zt; simp only [hθ, hφ]; ring
    rw [ep] at r
    exact r
  refine ⟨ed, ?_, ?_, ?_⟩
  · have hq : P.con.nc3 ≤ (mapL pf wc).length := by rw [pl, hk3, hk]; omega
    obtain ⟨t1, t2⟩ := eTable_length P.con G.groups (mapL pf wc) hg5 hq
    refine ⟨t1, fun p hp => ⟨(t2 p hp).1, fun i hi => ⟨((t2 p hp).2 i hi).trans pl, fun z hz => ?_⟩⟩⟩
    rw [eTable_getD P.con G.groups (mapL pf wc) hg5 hq hlen hp hi (by rw [pl]; exact hz) (hq5 p hp i hi) (pf 0), pl, hk3]
    have hz1 : (z + k) % P.nc < P.nc := Nat.mod_lt _ hnc
    have r1 := rows _ hz1 p hp
    have r2 := rows z hz _ (hq5 p hp i hi)
    have ch := eChunk_row hP (wv p i) (X := fun l => powI P.su G.cs G.sn cv sv (W (P.c * ((z + k) % P.nc) + l)) p)
      (Y := fun l => powI P.su G.cs G.sn cv sv (W (P.c * z + l)) (wv p i).q) r1.1 r1.2 r2.1 r2.2
      (fun l hl => pow_sml co (w9 _ (hin hz hl)) (hq5 p hp i hi)) (fun l hl => pow_nrm co (w9 _ (hin hz1 hl)) hp) (fun l hl => pow_nrm co (w9 _ (hin hz hl)) (hq5 p hp i hi))
    have ee : ∀ l < P.c, ed p i (P.c * z + l) = eD P (wv p i) (powI P.su G.cs G.sn cv sv (W (P.c * ((z + k) % P.nc) + l)) p)
        (powI P.su G.cs G.sn cv sv (W (P.c * z + l)) (wv p i).q) := by
      intro l hl
      have d1 : (P.c * z + l) / P.c = z := by rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hl, add_zero]
      have d2 : (P.c * z + l) % P.c = l := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
      simp only [ed, d1, d2]
    exact ⟨IsPack.congr ch.1 fun l hl => by rw [ee l hl], IsPack.congr ch.2 fun l hl => by rw [ee l hl]⟩
  · intro p hp i hi j hj
    obtain ⟨r1, r2⟩ := err p hp i hi j hj
    have E0 : (0 : ℝ) < 2 ^ P.se := by positivity
    have E8 : (256 : ℝ) ≤ 2 ^ P.se := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hP.se_lo
      linarith
    have q : 2 ^ P.se * (2560 / 2 ^ P.su) ≤ (2 : ℝ) ^ P.se * (1 / 64) := by
      refine mul_le_mul_of_nonneg_left ?_ E0.le
      rw [div_le_iff₀ S0]; linarith
    have fin : ∀ (e : ℤ) (v : ℝ), |v| ≤ 1 → |(e : ℝ) - 2 ^ P.se * v| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) → 16 * |e| ≤ 17 * 2 ^ P.se := by
      intro e v hv he
      have h1 := abs_add_le ((e : ℝ) - 2 ^ P.se * v) (2 ^ P.se * v)
      rw [sub_add_cancel, abs_mul, abs_of_pos E0] at h1
      have h2 : 2 ^ P.se * |v| ≤ 2 ^ P.se := mul_le_of_le_one_right E0.le hv
      have h3 : (16 : ℝ) * |(e : ℝ)| ≤ 17 * 2 ^ P.se := by linarith
      exact_mod_cast h3
    exact ⟨fin _ _ (Real.abs_cos_le_one _) r1, fin _ _ (Real.abs_sin_le_one _) r2⟩
  · intro p hp i hi j hj
    obtain ⟨r1, r2⟩ := err p hp i hi j hj
    exact ⟨r1.trans (by linarith), r2.trans (by linarith)⟩

end E99Hoop.PairCert
