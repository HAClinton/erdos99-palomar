module

public import E99Hoop.Cert.ECells

@[expose] public section

/-!
# The powers of `U` for one turn: the integers that the digits follow, and their errors (push PAIRCERT, helper C)

`powI … W k`, `k = 0, …, 4`: the digits of `U^k` (real and imaginary part, scale `2^su`) from the digit `W` of `w = (z/8) sin θ`, `U = exp(8 i w)`.
`pow_err`: they are within 1740 units (620 for `|W| ≤ 0.786·2^su`) of `2^su·exp(8 i k W/2^su)`, in the complex norm. The bounds of all intermediate numbers for the packs: `horner_bd`, `seq_bd`.
-/

open Real

set_option autoImplicit false
set_option maxRecDepth 10000

namespace E99Hoop.PairCert.Tab

/-- `1 - 2 x²` -/
def dcI (su : ℕ) (x : ℤ) : ℤ := 2 ^ su - 2 * mI su x x
/-- `2 x y` -/
def dsI (su : ℕ) (x y : ℤ) : ℤ := 2 * mI su x y

/-- `cos`, `sin` after `k` doublings. -/
def seqI (su : ℕ) (c s : ℤ) : ℕ → ℤ × ℤ
  | 0 => (c, s)
  | k + 1 => (dcI su (seqI su c s k).2, dsI su (seqI su c s k).2 (seqI su c s k).1)

/-- `cos w` and `sin w` by the series. -/
def baseC (su : ℕ) (cs : List ℕ) (cl W : ℤ) : ℤ := hornerI su (mI su W W) cs cl
def baseS (su : ℕ) (sn : List ℕ) (sl W : ℤ) : ℤ := mI su W (hornerI su (mI su W W) sn sl)
def lev (su : ℕ) (cs sn : List ℕ) (cl sl W : ℤ) (k : ℕ) : ℤ × ℤ := seqI su (baseC su cs cl W) (baseS su sn sl W) k

/-- The digits of `U^k`. -/
def powI (su : ℕ) (cs sn : List ℕ) (cl sl W : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2 ^ su, 0)
  | 1 => lev su cs sn cl sl W 3
  | 2 => lev su cs sn cl sl W 4
  | 3 => (mI su (lev su cs sn cl sl W 4).1 (lev su cs sn cl sl W 3).1 - mI su (lev su cs sn cl sl W 4).2 (lev su cs sn cl sl W 3).2,
      mI su (lev su cs sn cl sl W 4).1 (lev su cs sn cl sl W 3).2 + mI su (lev su cs sn cl sl W 4).2 (lev su cs sn cl sl W 3).1)
  | _ => lev su cs sn cl sl W 5

/-- The coefficients of the two series. -/
structure CoefOK (su : ℕ) (cs sn : List ℕ) (cl sl : ℤ) (M : ℕ) : Prop where
  su_lo : 24 ≤ su
  cs_len : cs.length = M
  sn_len : sn.length = M
  cs : ∀ m < M, |((cs.getD m 0 : ℕ) : ℝ) - 2 ^ su / (2 * m).factorial| ≤ 1
  sn : ∀ m < M, |((sn.getD m 0 : ℕ) : ℝ) - 2 ^ su / (2 * m + 1).factorial| ≤ 1
  cl : |(cl : ℝ) - 2 ^ su / (2 * M).factorial| ≤ 1
  sl : |(sl : ℝ) - 2 ^ su / (2 * M + 1).factorial| ≤ 1
  M_lo : 4 ≤ M
  taylor : ((91 : ℝ) / 100) ^ (2 * M + 2) / (2 * M + 2).factorial ≤ 1 / 2 ^ su

/-- The two rows of coefficients. -/
noncomputable def aC (m : ℕ) : ℝ := 1 / ((2 * m).factorial : ℝ)
noncomputable def aS (m : ℕ) : ℝ := 1 / ((2 * m + 1).factorial : ℝ)

theorem fac_anti {m n : ℕ} (h : m ≤ n) : 1 / (n.factorial : ℝ) ≤ 1 / (m.factorial : ℝ) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le h)
theorem aC_anti (m : ℕ) : aC (m + 1) ≤ aC m := fac_anti (by omega)
theorem aS_anti (m : ℕ) : aS (m + 1) ≤ aS m := fac_anti (by omega)
theorem aC_nonneg (m : ℕ) : 0 ≤ aC m := by unfold aC; positivity
theorem aS_nonneg (m : ℕ) : 0 ≤ aS m := by unfold aS; positivity
theorem aC_le (m : ℕ) : aC m ≤ 1 := by have := fac_anti (Nat.zero_le (2 * m)); simpa [aC] using this
theorem aS_le (m : ℕ) : aS m ≤ 1 := by have := fac_anti (Nat.zero_le (2 * m + 1)); simpa [aS] using this

section

variable {su : ℕ} {cs sn : List ℕ} {cl sl : ℤ} {M : ℕ}

theorem CoefOK.cs' (h : CoefOK su cs sn cl sl M) : ∀ m < cs.length, |((cs.getD m 0 : ℕ) : ℝ) - 2 ^ su * aC m| ≤ 1 := by
  intro m hm; have := h.cs m (h.cs_len ▸ hm); unfold aC; rwa [mul_one_div]
theorem CoefOK.sn' (h : CoefOK su cs sn cl sl M) : ∀ m < sn.length, |((sn.getD m 0 : ℕ) : ℝ) - 2 ^ su * aS m| ≤ 1 := by
  intro m hm; have := h.sn m (h.sn_len ▸ hm); unfold aS; rwa [mul_one_div]
theorem CoefOK.cl' (h : CoefOK su cs sn cl sl M) : |(cl : ℝ) - 2 ^ su * aC cs.length| ≤ 1 := by
  have := h.cl; rw [h.cs_len]; unfold aC; rwa [mul_one_div]
theorem CoefOK.sl' (h : CoefOK su cs sn cl sl M) : |(sl : ℝ) - 2 ^ su * aS sn.length| ≤ 1 := by
  have := h.sl; rw [h.sn_len]; unfold aS; rwa [mul_one_div]

end

theorem S_big {su : ℕ} (hs : 24 ≤ su) : (2 : ℝ) ^ 24 ≤ 2 ^ su := pow_le_pow_right₀ (by norm_num) hs

/-- The digit of `w²`. -/
theorem sq_err {su : ℕ} (hs : 24 ≤ su) (W : ℤ) : |(mI su W W : ℝ) - 2 ^ su * ((W : ℝ) / 2 ^ su) ^ 2| ≤ 1 / 2 := by
  have := mI_err (su := su) (by omega) W W
  rwa [show (2 : ℝ) ^ su * ((W : ℝ) / 2 ^ su) ^ 2 = (W : ℝ) * W / 2 ^ su by field_simp]

theorem sq_le83 {y : ℝ} (hy : |y| ≤ 907 / 1000) : 0 ≤ y ^ 2 ∧ y ^ 2 ≤ 83 / 100 := by
  refine ⟨sq_nonneg _, ?_⟩
  have := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at this; linarith

/-- All partial values of the scheme are at most `2^su + 13`. -/
theorem horner_bd {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) (h1 : ∀ m : ℕ, a m ≤ 1) {su : ℕ} (hs : 24 ≤ su) {W last : ℤ}
    (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (l : List ℕ) (m : ℕ) (hc : ∀ j < l.length, |((l.getD j 0 : ℕ) : ℝ) - 2 ^ su * a (m + j)| ≤ 1)
    (hl : |(last : ℝ) - 2 ^ su * a (m + l.length)| ≤ 1) : |(hornerI su (mI su W W) l last : ℝ)| ≤ 2 ^ su + 13 := by
  obtain ⟨t0, t1⟩ := sq_le83 hW
  have e : (201 / 100 / (1 - ((W : ℝ) / 2 ^ su) ^ 2)) * (1 - ((W : ℝ) / 2 ^ su) ^ 2) = 151 / 100 + 1 / 2 := by
    rw [div_mul_cancel₀ _ (by linarith)]; norm_num
  have h := horner_err ha h0 hs t0 t1 le_rfl e (sq_err hs W) l m (h1 _) zero_le_one hc hl
  have E1 : 201 / 100 / (1 - ((W : ℝ) / 2 ^ su) ^ 2) ≤ 13 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨b1, b2⟩ := HR_bd ha h0 t0 (by linarith : ((W : ℝ) / 2 ^ su) ^ 2 ≤ 1) l.length m
  have b3 := b2.trans (h1 m)
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have b4 : 2 ^ su * HR a (((W : ℝ) / 2 ^ su) ^ 2) l.length m ≤ 2 ^ su := by nlinarith
  have b5 := mul_nonneg S0.le b1
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The scheme with its first step apart. -/
theorem horner_top {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) (h2 : a 2 ≤ 1 / 20) {su : ℕ} (hs : 24 ≤ su) {W last : ℤ}
    (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (l : List ℕ) (hn : 0 < l.length) (hc : ∀ j < l.length, |((l.getD j 0 : ℕ) : ℝ) - 2 ^ su * a j| ≤ 1)
    (hl : |(last : ℝ) - 2 ^ su * a l.length| ≤ 1) :
    |(hornerI su (mI su W W) l last : ℝ) - 2 ^ su * HR a (((W : ℝ) / 2 ^ su) ^ 2) l.length 0| ≤
      3 / 2 + 1535 / 1000 * ((W : ℝ) / 2 ^ su) ^ 2 / (1 - ((W : ℝ) / 2 ^ su) ^ 2) + (a 1 + 1 / 1000000) / 2 := by
  obtain ⟨C, l, rfl⟩ := List.exists_cons_of_length_pos hn
  obtain ⟨t0, t1⟩ := sq_le83 hW
  have hT := sq_err hs W
  set τ : ℝ := ((W : ℝ) / 2 ^ su) ^ 2
  set T : ℤ := mI su W W
  have q0 : 0 < 1 - τ := by linarith
  have e : (1535 / 1000 / (1 - τ)) * (1 - τ) = 151 / 100 + 1 / 20 / 2 := by rw [div_mul_cancel₀ _ q0.ne']; norm_num
  have i1 := horner_err ha h0 hs t0 t1 (by norm_num) e hT l 1 h2 (by norm_num)
    (by intro j hj; have := hc (j + 1) (by simpa using hj); rwa [List.getD_cons_succ, add_comm j 1] at this)
    (by rwa [List.length_cons, add_comm] at hl)
  have E1 : 1535 / 1000 / (1 - τ) ≤ 13 := by rw [div_le_iff₀ q0]; linarith
  have c0 := hc 0 (by simp)
  rw [List.getD_cons_zero] at c0
  obtain ⟨b1, b2⟩ := HR_bd ha h0 t0 (by linarith : τ ≤ 1) l.length 1
  have e' : hornerI su T (C :: l) last = (C : ℤ) - mI su T (hornerI su T l last) := rfl
  rw [e', List.length_cons, HR, zero_add]
  set h : ℤ := hornerI su T l last
  set H : ℝ := HR a τ l.length 1
  have r := mI_err (su := su) (by omega) T h
  have hS := S_big hs
  have hS0 : (0 : ℝ) < 2 ^ su := by positivity
  push_cast
  have hh : |(h : ℝ) / 2 ^ su| ≤ a 1 + 1 / 1000000 := by
    rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
    have : |(h : ℝ)| ≤ |(h : ℝ) - 2 ^ su * H| + |2 ^ su * H| := by simpa using abs_add_le ((h : ℝ) - 2 ^ su * H) (2 ^ su * H)
    rw [abs_of_nonneg (mul_nonneg hS0.le b1)] at this
    have k1 : 2 ^ su * H ≤ 2 ^ su * a 1 := mul_le_mul_of_nonneg_left b2 hS0.le
    have k2 : (13 : ℝ) ≤ 2 ^ su * (1 / 1000000) := by
      have : (13 : ℝ) ≤ 2 ^ 24 * (1 / 1000000) := by norm_num
      nlinarith
    linarith
  have k3 : (T : ℝ) * h / 2 ^ su - 2 ^ su * (τ * H) = τ * (h - 2 ^ su * H) + (T - 2 ^ su * τ) * (h / 2 ^ su) := by field_simp; ring
  have k4 : |τ * ((h : ℝ) - 2 ^ su * H)| ≤ 1535 / 1000 * τ / (1 - τ) := by
    rw [abs_mul, abs_of_nonneg t0]
    exact (mul_le_mul_of_nonneg_left i1 t0).trans (le_of_eq (by ring))
  have k5 : |((T : ℝ) - 2 ^ su * τ) * (h / 2 ^ su)| ≤ 1 / 2 * (a 1 + 1 / 1000000) := by
    rw [abs_mul]; exact mul_le_mul hT hh (abs_nonneg _) (by norm_num)
  have k6 : (C : ℝ) - (mI su T h : ℝ) - 2 ^ su * (a 0 - τ * H) =
      ((C : ℝ) - 2 ^ su * a 0) - ((mI su T h : ℝ) - T * h / 2 ^ su) - (τ * (h - 2 ^ su * H) + (T - 2 ^ su * τ) * (h / 2 ^ su)) := by
    rw [← k3]; ring
  rw [k6]
  rw [abs_le] at c0 r k4 k5 ⊢
  constructor <;> linarith [c0.1, c0.2, r.1, r.2, k4.1, k4.2, k5.1, k5.2]

section

variable {su : ℕ} {cs sn : List ℕ} {cl sl : ℤ} {M : ℕ}

theorem taylor_rest {n : ℕ} {y : ℝ} (hy : |y| ≤ 907 / 1000) : |y| ^ n / (n.factorial : ℝ) ≤ (91 / 100) ^ n / (n.factorial : ℝ) :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) (by linarith) n) (by positivity)

theorem baseC_err (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) :
    |(baseC su cs cl W : ℝ) - 2 ^ su * Real.cos ((W : ℝ) / 2 ^ su)| ≤ 276 / 100 + 1535 / 1000 * ((W : ℝ) / 2 ^ su) ^ 2 / (1 - ((W : ℝ) / 2 ^ su) ^ 2) := by
  have hM := h.M_lo
  have a1 : aC 1 = 1 / 2 := by norm_num [aC, Nat.factorial]
  have a2 : aC 2 = 1 / 24 := by norm_num [aC, Nat.factorial]
  have t := horner_top aC_anti aC_nonneg (by rw [a2]; norm_num) h.su_lo hW cs (by rw [h.cs_len]; omega) h.cs' h.cl'
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  set y : ℝ := (W : ℝ) / 2 ^ su
  have e : HR aC (y ^ 2) cs.length 0 = cosT (M + 1) y := by rw [h.cs_len]; exact HR_cos M y
  have r : 2 ^ su * |Real.cos y - cosT (M + 1) y| ≤ 1 := by
    have r1 := (cos_taylor (M + 1) y).trans (taylor_rest hW)
    have r2 := h.taylor
    rw [show 2 * (M + 1) = 2 * M + 2 by ring] at r1
    have := mul_le_mul_of_nonneg_left (r1.trans r2) S0.le
    rwa [mul_one_div_cancel S0.ne'] at this
  rw [e, a1] at t
  have r' : |2 ^ su * (Real.cos y - cosT (M + 1) y)| ≤ 1 := by rwa [abs_mul, abs_of_pos S0]
  unfold baseC
  rw [abs_le] at t r' ⊢
  constructor <;> linarith [t.1, t.2, r'.1, r'.2]

theorem baseS_err (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) :
    |(baseS su sn sl W : ℝ) - 2 ^ su * Real.sin ((W : ℝ) / 2 ^ su)| ≤
      |(W : ℝ) / 2 ^ su| * (159 / 100 + 1535 / 1000 * ((W : ℝ) / 2 ^ su) ^ 2 / (1 - ((W : ℝ) / 2 ^ su) ^ 2)) + 6 / 10 := by
  have hM := h.M_lo
  have hs := h.su_lo
  have a1 : aS 1 = 1 / 6 := by norm_num [aS, Nat.factorial]
  have a2 : aS 2 = 1 / 120 := by norm_num [aS, Nat.factorial]
  have t := horner_top aS_anti aS_nonneg (by rw [a2]; norm_num) h.su_lo hW sn (by rw [h.sn_len]; omega) h.sn' h.sl'
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have m := mI_err (su := su) (by omega) W (hornerI su (mI su W W) sn sl)
  unfold baseS
  set g : ℤ := hornerI su (mI su W W) sn sl
  rw [show (W : ℝ) * g / 2 ^ su = (W : ℝ) / 2 ^ su * g by ring] at m
  set y : ℝ := (W : ℝ) / 2 ^ su
  have e : y * HR aS (y ^ 2) sn.length 0 = sinT (M + 1) y := by rw [h.sn_len]; exact HR_sin M y
  have r : 2 ^ su * |Real.sin y - sinT (M + 1) y| ≤ 91 / 1100 := by
    have r1 := (sin_taylor (M + 1) y).trans (taylor_rest hW)
    have r2 := h.taylor
    rw [show 2 * (M + 1) + 1 = (2 * M + 2) + 1 by ring] at r1
    have r3 : ((91 : ℝ) / 100) ^ (2 * M + 2 + 1) / ((2 * M + 2 + 1).factorial : ℝ) = (91 / 100) ^ (2 * M + 2) / ((2 * M + 2).factorial : ℝ) * (91 / 100 / (2 * M + 3)) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      have : ((2 * M + 2).factorial : ℝ) ≠ 0 := by positivity
      have : (2 * (M : ℝ) + 3) ≠ 0 := by positivity
      field_simp; ring
    have r4 : (91 : ℝ) / 100 / (2 * M + 3) ≤ 91 / 1100 := by
      have : (4 : ℝ) ≤ M := by exact_mod_cast hM
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [r3] at r1
    have r5 := r1.trans (mul_le_mul r2 r4 (by positivity) (by positivity))
    have := mul_le_mul_of_nonneg_left r5 S0.le
    rwa [← mul_assoc, mul_one_div_cancel S0.ne', one_mul] at this
  have r' : |2 ^ su * (Real.sin y - sinT (M + 1) y)| ≤ 91 / 1100 := by rwa [abs_mul, abs_of_pos S0]
  have t2 : |y * ((g : ℝ) - 2 ^ su * HR aS (y ^ 2) sn.length 0)| ≤ |y| * (159 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2)) := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left (t.trans ?_) (abs_nonneg y)
    rw [a1]; linarith
  have e2 : y * ((g : ℝ) - 2 ^ su * HR aS (y ^ 2) sn.length 0) = y * g - 2 ^ su * sinT (M + 1) y := by rw [← e]; ring
  rw [e2] at t2
  rw [abs_le] at t2 r' m ⊢
  constructor <;> linarith [t2.1, t2.2, r'.1, r'.2, m.1, m.2]

/-- The errors of the two parts after `k` doublings. -/
noncomputable def erA (su : ℕ) (cs sn : List ℕ) (cl sl W : ℤ) (k : ℕ) : ℝ := ((lev su cs sn cl sl W k).1 : ℝ) - 2 ^ su * Real.cos (2 ^ k * ((W : ℝ) / 2 ^ su))
noncomputable def erB (su : ℕ) (cs sn : List ℕ) (cl sl W : ℤ) (k : ℕ) : ℝ := ((lev su cs sn cl sl W k).2 : ℝ) - 2 ^ su * Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su))

theorem erA_succ (hs : 24 ≤ su) (W : ℤ) (k : ℕ) : |erA su cs sn cl sl W (k + 1) -
    (-4 * Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su)) * erB su cs sn cl sl W k - 2 * erB su cs sn cl sl W k ^ 2 / 2 ^ su)| ≤ 1 := by
  have m := mI_err (su := su) (by omega) (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).2
  have S0 : (2 : ℝ) ^ su ≠ 0 := by positivity
  have e1 : (lev su cs sn cl sl W (k + 1)).1 = 2 ^ su - 2 * mI su (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).2 := rfl
  unfold erA erB
  rw [e1, show (2 : ℝ) ^ (k + 1) * ((W : ℝ) / 2 ^ su) = 2 * (2 ^ k * ((W : ℝ) / 2 ^ su)) by ring, Real.cos_two_mul, Real.cos_sq']
  push_cast
  set s : ℝ := ((lev su cs sn cl sl W k).2 : ℝ)
  set q : ℝ := (mI su (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).2 : ℝ)
  set x : ℝ := Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su))
  have : (2 : ℝ) ^ su - 2 * q - 2 ^ su * (2 * (1 - x ^ 2) - 1) - (-4 * x * (s - 2 ^ su * x) - 2 * (s - 2 ^ su * x) ^ 2 / 2 ^ su) = -2 * (q - s * s / 2 ^ su) := by
    field_simp; ring
  rw [this, abs_mul]; norm_num; linarith

theorem erB_succ (hs : 24 ≤ su) (W : ℤ) (k : ℕ) : |erB su cs sn cl sl W (k + 1) -
    (2 * (Real.cos (2 ^ k * ((W : ℝ) / 2 ^ su)) * erB su cs sn cl sl W k + Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su)) * erA su cs sn cl sl W k) +
      2 * (erA su cs sn cl sl W k * erB su cs sn cl sl W k) / 2 ^ su)| ≤ 1 := by
  have m := mI_err (su := su) (by omega) (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).1
  have S0 : (2 : ℝ) ^ su ≠ 0 := by positivity
  have e1 : (lev su cs sn cl sl W (k + 1)).2 = 2 * mI su (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).1 := rfl
  unfold erA erB
  rw [e1, show (2 : ℝ) ^ (k + 1) * ((W : ℝ) / 2 ^ su) = 2 * (2 ^ k * ((W : ℝ) / 2 ^ su)) by ring, Real.sin_two_mul]
  push_cast
  set s : ℝ := ((lev su cs sn cl sl W k).2 : ℝ)
  set c : ℝ := ((lev su cs sn cl sl W k).1 : ℝ)
  set q : ℝ := (mI su (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).1 : ℝ)
  set x : ℝ := Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su))
  set z : ℝ := Real.cos (2 ^ k * ((W : ℝ) / 2 ^ su))
  have : 2 * q - 2 ^ su * (2 * x * z) - (2 * (z * (s - 2 ^ su * x) + x * (c - 2 ^ su * z)) + 2 * ((c - 2 ^ su * z) * (s - 2 ^ su * x)) / 2 ^ su) =
      2 * (q - s * c / 2 ^ su) := by
    field_simp; ring
  rw [this, abs_mul]; norm_num; linarith

/-- The errors after 3, 4 and 5 doublings. -/
theorem lev_err (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) :
    (erA su cs sn cl sl W 3 ^ 2 + erB su cs sn cl sl W 3 ^ 2 ≤ 270 ^ 2 ∧ erA su cs sn cl sl W 4 ^ 2 + erB su cs sn cl sl W 4 ^ 2 ≤ 800 ^ 2 ∧
        erA su cs sn cl sl W 5 ^ 2 + erB su cs sn cl sl W 5 ^ 2 ≤ 1740 ^ 2) ∧
      (|(W : ℝ) / 2 ^ su| ≤ 786 / 1000 → erA su cs sn cl sl W 3 ^ 2 + erB su cs sn cl sl W 3 ^ 2 ≤ 70 ^ 2 ∧
        erA su cs sn cl sl W 4 ^ 2 + erB su cs sn cl sl W 4 ^ 2 ≤ 235 ^ 2 ∧ erA su cs sn cl sl W 5 ^ 2 + erB su cs sn cl sl W 5 ^ 2 ≤ 620 ^ 2) ∧
      ∀ k ≤ 4, |erA su cs sn cl sl W k| ≤ 900 ∧ |erB su cs sn cl sl W k| ≤ 900 := by
  have hS := S_big h.su_lo
  have hA := baseC_err h hW
  have hB := baseS_err h hW
  have sA := fun k : ℕ => erA_succ (cs := cs) (sn := sn) (cl := cl) (sl := sl) h.su_lo W k
  have sB := fun k : ℕ => erB_succ (cs := cs) (sn := sn) (cl := cl) (sl := sl) h.su_lo W k
  have eA : erA su cs sn cl sl W 0 = (baseC su cs cl W : ℝ) - 2 ^ su * Real.cos ((W : ℝ) / 2 ^ su) := by simp [erA, lev, seqI]
  have eB : erB su cs sn cl sl W 0 = (baseS su sn sl W : ℝ) - 2 ^ su * Real.sin ((W : ℝ) / 2 ^ su) := by simp [erB, lev, seqI]
  rw [← eA] at hA
  rw [← eB] at hB
  generalize erA su cs sn cl sl W = A at *
  generalize erB su cs sn cl sl W = B at *
  generalize (W : ℝ) / 2 ^ su = y at *
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at hW hB ⊢
    exact chain hS hy hW hA hB (fun k _ => sA k) (fun k _ => sB k)
  · rw [abs_of_nonpos hy] at hW hB ⊢
    have := chain (y := -y) (A := A) (B := fun k : ℕ => -B k) hS (by linarith) hW (by rwa [neg_sq]) (by rwa [neg_sq, abs_neg])
      (fun k _ => by
        have := sA k
        rw [show (2 : ℝ) ^ k * -y = -(2 ^ k * y) by ring, Real.sin_neg, neg_sq]
        rwa [show -4 * -Real.sin (2 ^ k * y) * -B k = -4 * Real.sin (2 ^ k * y) * B k by ring])
      (fun k _ => by
        have := sB k
        rw [show (2 : ℝ) ^ k * -y = -(2 ^ k * y) by ring, Real.sin_neg, Real.cos_neg, ← abs_neg]
        refine le_of_eq_of_le ?_ this
        congr 1; ring)
    simpa only [neg_sq, abs_neg] using this

/-- Sizes for the packs. -/
theorem lev_bd (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k ≤ 4) :
    |((lev su cs sn cl sl W k).1 : ℝ)| ≤ 2 ^ su + 900 ∧ |((lev su cs sn cl sl W k).2 : ℝ)| ≤ 2 ^ su + 900 := by
  obtain ⟨h1, h2⟩ := (lev_err h hW).2.2 k hk
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  unfold erA at h1; unfold erB at h2
  obtain ⟨c1, c2⟩ := abs_le.1 (Real.abs_cos_le_one (2 ^ k * ((W : ℝ) / 2 ^ su)))
  obtain ⟨s1, s2⟩ := abs_le.1 (Real.abs_sin_le_one (2 ^ k * ((W : ℝ) / 2 ^ su)))
  rw [abs_le] at h1 h2 ⊢
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The complex number of a pair of digits. -/
noncomputable def cx (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

theorem norm_le_of_sq {a b N : ℝ} (hN : 0 ≤ N) (h : a ^ 2 + b ^ 2 ≤ N ^ 2) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ N := by
  rw [Complex.norm_add_mul_I]
  exact Real.sqrt_le_iff.2 ⟨hN, h⟩

theorem cx_lev (W : ℤ) (k : ℕ) : cx (lev su cs sn cl sl W k) - 2 ^ su * Complex.exp ((2 ^ k * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) =
    (erA su cs sn cl sl W k : ℂ) + (erB su cs sn cl sl W k : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold cx erA erB; push_cast; ring

/-- `|z u - S a b|` for `z ≈ S a`, `u ≈ S b`. -/
theorem prod_err {S P Q : ℝ} (S0 : 0 < S) (P0 : 0 ≤ P) {z u a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z - S * a‖ ≤ P) (hu : ‖u - S * b‖ ≤ Q) :
    ‖z * u / S - S * (a * b)‖ ≤ P + Q + P * Q / S := by
  have S1 : (S : ℂ) ≠ 0 := by exact_mod_cast S0.ne'
  have e : z * u / S - S * (a * b) = (z - S * a) * b + a * (u - S * b) + (z - S * a) * (u - S * b) / S := by field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, hb, mul_one]; exact hz
  · rw [norm_mul, ha, one_mul]; exact hu
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg S0.le]
    exact div_le_div_of_nonneg_right (mul_le_mul hz hu (norm_nonneg _) P0) S0.le

/-- The bound of the errors of the powers. -/
noncomputable def pwB (y : ℝ) : ℝ := if |y| ≤ 786 / 1000 then 620 else 1740

/-- **The powers of `U`** with their errors. -/
theorem pow_err (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (k : ℕ) (hk : k < 5) :
    ‖cx (powI su cs sn cl sl W k) - 2 ^ su * Complex.exp ((8 * k * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I)‖ ≤ pwB ((W : ℝ) / 2 ^ su) := by
  obtain ⟨P, Q, R, P0, Q0, hPQ, hQ1, hP1, hR, h3, h4, h5⟩ : ∃ P Q R : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ P + Q + 3 ≤ R ∧ Q ≤ 800 ∧ P ≤ 270 ∧ R = pwB ((W : ℝ) / 2 ^ su) ∧
      erA su cs sn cl sl W 3 ^ 2 + erB su cs sn cl sl W 3 ^ 2 ≤ P ^ 2 ∧ erA su cs sn cl sl W 4 ^ 2 + erB su cs sn cl sl W 4 ^ 2 ≤ Q ^ 2 ∧
        erA su cs sn cl sl W 5 ^ 2 + erB su cs sn cl sl W 5 ^ 2 ≤ R ^ 2 := by
    obtain ⟨g1, g2, -⟩ := lev_err h hW
    by_cases c : |(W : ℝ) / 2 ^ su| ≤ 786 / 1000
    · obtain ⟨g3, g4, g5⟩ := g2 c
      exact ⟨70, 235, 620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [pwB, if_pos c], g3, g4, g5⟩
    · obtain ⟨g3, g4, g5⟩ := g1
      exact ⟨270, 800, 1740, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [pwB, if_neg c], g3, g4, g5⟩
  rw [← hR]
  have hs := h.su_lo
  have hS := S_big hs
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have f3 := norm_le_of_sq P0 h3
  have f4 := norm_le_of_sq Q0 h4
  have f5 := norm_le_of_sq (by linarith) h5
  rw [← cx_lev] at f3 f4 f5
  interval_cases k
  · have e0 : powI su cs sn cl sl W 0 = (2 ^ su, 0) := rfl
    have e1 : cx (powI su cs sn cl sl W 0) - 2 ^ su * Complex.exp ((8 * ((0 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) = 0 := by
      rw [e0, Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      simp only [cx]; push_cast; ring
    rw [e1, norm_zero]; linarith
  · rw [show (8 * ((1 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su)) = 2 ^ 3 * ((W : ℝ) / 2 ^ su) by push_cast; ring]
    exact f3.trans (by linarith)
  · rw [show (8 * ((2 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su)) = 2 ^ 4 * ((W : ℝ) / 2 ^ su) by push_cast; ring]
    exact f4.trans (by linarith)
  · have e3 : cx (powI su cs sn cl sl W 3) - 2 ^ su * Complex.exp ((8 * ((3 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) =
        (cx (powI su cs sn cl sl W 3) - cx (lev su cs sn cl sl W 4) * cx (lev su cs sn cl sl W 3) / ((2 ^ su : ℝ) : ℂ)) +
        (cx (lev su cs sn cl sl W 4) * cx (lev su cs sn cl sl W 3) / ((2 ^ su : ℝ) : ℂ) - ((2 ^ su : ℝ) : ℂ) *
          (Complex.exp ((2 ^ 4 * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) * Complex.exp ((2 ^ 3 * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I))) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        show (2 ^ 4 * ((W : ℝ) / 2 ^ su) + 2 ^ 3 * ((W : ℝ) / 2 ^ su)) = 8 * ((3 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su) by push_cast; ring]
      push_cast; ring
    rw [e3]
    have p := prod_err S0 Q0 (z := cx (lev su cs sn cl sl W 4)) (u := cx (lev su cs sn cl sl W 3)) (Complex.norm_exp_ofReal_mul_I (2 ^ 4 * ((W : ℝ) / 2 ^ su)))
      (Complex.norm_exp_ofReal_mul_I (2 ^ 3 * ((W : ℝ) / 2 ^ su))) (by push_cast at f4 ⊢; exact f4) (by push_cast at f3 ⊢; exact f3)
    have p2 : Q * P / 2 ^ su ≤ 1 / 2 := by
      rw [div_le_iff₀ S0]
      have : Q * P ≤ 800 * 270 := mul_le_mul hQ1 hP1 P0 (by norm_num)
      linarith
    have p3 : ‖cx (powI su cs sn cl sl W 3) - cx (lev su cs sn cl sl W 4) * cx (lev su cs sn cl sl W 3) / ((2 ^ su : ℝ) : ℂ)‖ ≤ 2 := by
      set c4 : ℤ := (lev su cs sn cl sl W 4).1 with hc4
      set s4 : ℤ := (lev su cs sn cl sl W 4).2 with hs4
      set c3 : ℤ := (lev su cs sn cl sl W 3).1 with hc3
      set s3 : ℤ := (lev su cs sn cl sl W 3).2 with hs3
      have m1 := mI_err (su := su) (by omega) c4 c3
      have m2 := mI_err (su := su) (by omega) s4 s3
      have m3 := mI_err (su := su) (by omega) c4 s3
      have m4 := mI_err (su := su) (by omega) s4 c3
      have e : cx (powI su cs sn cl sl W 3) - cx (lev su cs sn cl sl W 4) * cx (lev su cs sn cl sl W 3) / ((2 ^ su : ℝ) : ℂ) =
          (((((mI su c4 c3 : ℤ) : ℝ) - (c4 : ℝ) * c3 / 2 ^ su) - (((mI su s4 s3 : ℤ) : ℝ) - (s4 : ℝ) * s3 / 2 ^ su) : ℝ) : ℂ) +
          (((((mI su c4 s3 : ℤ) : ℝ) - (c4 : ℝ) * s3 / 2 ^ su) + (((mI su s4 c3 : ℤ) : ℝ) - (s4 : ℝ) * c3 / 2 ^ su) : ℝ) : ℂ) * Complex.I := by
        have e0 : powI su cs sn cl sl W 3 = (mI su c4 c3 - mI su s4 s3, mI su c4 s3 + mI su s4 c3) := rfl
        rw [e0]
        simp only [cx, ← hc4, ← hs4, ← hc3, ← hs3]
        push_cast
        linear_combination (-(s4 : ℂ) * s3 / 2 ^ su) * Complex.I_sq
      rw [e]
      refine norm_le_of_sq (by norm_num) ?_
      rw [abs_le] at m1 m2 m3 m4
      have q1 : ∀ x y : ℝ, -(1 / 2) ≤ x → x ≤ 1 / 2 → -(1 / 2) ≤ y → y ≤ 1 / 2 → (x - y) ^ 2 ≤ 1 := fun x y a b c d => by nlinarith
      have q2 : ∀ x y : ℝ, -(1 / 2) ≤ x → x ≤ 1 / 2 → -(1 / 2) ≤ y → y ≤ 1 / 2 → (x + y) ^ 2 ≤ 1 := fun x y a b c d => by nlinarith
      have := q1 _ _ m1.1 m1.2 m2.1 m2.2
      have := q2 _ _ m3.1 m3.2 m4.1 m4.2
      linarith
    refine (norm_add_le _ _).trans ?_
    linarith
  · rw [show (8 * ((4 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su)) = 2 ^ 5 * ((W : ℝ) / 2 ^ su) by push_cast; ring]
    exact f5

/- ### Sizes in integers, for the packs -/

/-- `|x| ≤ 1.2·2^su` -/
def Sml (su : ℕ) (x : ℤ) : Prop := 5 * |x| ≤ 6 * 2 ^ su

theorem sml_of_real {su : ℕ} (hs : 24 ≤ su) {x : ℤ} (hx : |(x : ℝ)| ≤ 2 ^ su + 1740) : Sml su x := by
  have hS := S_big hs
  have : (5 : ℝ) * |(x : ℝ)| ≤ 6 * 2 ^ su := by linarith
  unfold Sml; exact_mod_cast this

theorem cx_bd {z : ℤ × ℤ} {S N x : ℝ} (S0 : 0 ≤ S) (h : ‖cx z - S * Complex.exp ((x : ℝ) * Complex.I)‖ ≤ N) : ‖cx z‖ ≤ S + N ∧ |(z.1 : ℝ)| ≤ S + N ∧ |(z.2 : ℝ)| ≤ S + N := by
  have h1 : ‖cx z‖ ≤ S + N := by
    have e : cx z = S * Complex.exp ((x : ℝ) * Complex.I) + (cx z - S * Complex.exp ((x : ℝ) * Complex.I)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ h)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg S0]
  refine ⟨h1, ?_, ?_⟩
  · have := (Complex.abs_re_le_norm (cx z)).trans h1; simpa [cx] using this
  · have := (Complex.abs_im_le_norm (cx z)).trans h1; simpa [cx] using this

theorem pwB_le (y : ℝ) : pwB y ≤ 1740 := by unfold pwB; split_ifs <;> norm_num
theorem pwB_nonneg (y : ℝ) : 0 ≤ pwB y := by unfold pwB; split_ifs <;> norm_num

theorem pow_norm (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k < 5) :
    ‖cx (powI su cs sn cl sl W k)‖ ≤ 2 ^ su + 1740 ∧ |((powI su cs sn cl sl W k).1 : ℝ)| ≤ 2 ^ su + 1740 ∧ |((powI su cs sn cl sl W k).2 : ℝ)| ≤ 2 ^ su + 1740 := by
  have h1 := (pow_err h hW k hk).trans (pwB_le _)
  have S0 : (0 : ℝ) ≤ 2 ^ su := by positivity
  have eS : ((2 : ℂ) ^ su) = ((2 ^ su : ℝ) : ℂ) := by rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [eS] at h1
  generalize powI su cs sn cl sl W k = z at h1 ⊢
  exact cx_bd S0 h1

theorem pow_sml (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k < 5) :
    Sml su (powI su cs sn cl sl W k).1 ∧ Sml su (powI su cs sn cl sl W k).2 :=
  ⟨sml_of_real h.su_lo (pow_norm h hW hk).2.1, sml_of_real h.su_lo (pow_norm h hW hk).2.2⟩

theorem lev_sml (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k ≤ 5) :
    Sml su (lev su cs sn cl sl W k).1 ∧ Sml su (lev su cs sn cl sl W k).2 := by
  rcases Nat.lt_or_ge k 5 with h4 | h5
  · have := lev_bd h hW (k := k) (by omega)
    exact ⟨sml_of_real h.su_lo (this.1.trans (by linarith)), sml_of_real h.su_lo (this.2.trans (by linarith))⟩
  · obtain rfl : k = 5 := by omega
    exact pow_sml h hW (k := 4) (by norm_num)

theorem w_sml (hs : 24 ≤ su) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) : Sml su W ∧ Sml su (mI su W W) := by
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  constructor
  · refine sml_of_real hs ?_
    rw [abs_div, abs_of_pos S0, div_le_iff₀ S0] at hW; linarith
  · refine sml_of_real hs ?_
    obtain ⟨t0, t1⟩ := sq_le83 hW
    have := sq_err hs W
    rw [abs_le] at this ⊢
    constructor <;> nlinarith [this.1, this.2]

theorem horner_sml {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) (h1 : ∀ m : ℕ, a m ≤ 1) (hs : 24 ≤ su) {W last : ℤ}
    (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (l : List ℕ) (hc : ∀ j < l.length, |((l.getD j 0 : ℕ) : ℝ) - 2 ^ su * a j| ≤ 1)
    (hl : |(last : ℝ) - 2 ^ su * a l.length| ≤ 1) {k : ℕ} (hk : k ≤ l.length) : Sml su (hornerI su (mI su W W) (l.drop k) last) := by
  refine sml_of_real hs ((horner_bd ha h0 h1 hs hW (l.drop k) k ?_ ?_).trans (by linarith))
  · intro j hj
    rw [List.length_drop] at hj
    have := hc (k + j) (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  · rwa [List.length_drop, show k + (l.length - k) = l.length by omega]

end

end E99Hoop.PairCert.Tab
