module

public import E99Hoop.Cert.CircRing
public import E99Hoop.Cert.Trig

@[expose] public section

/-!
# The exponentials of the circle tables (push PAIRCERT, task H)

* `expCS_ap`: `expCS y` is right to `14000/2^100` for `0 ≤ y ≤ 6.3·2^100` (52 terms of the series);
* `pi_near`: `2π` to `240/2^100`, from the table of sines (`30°/2^62`); `ckA2`, `ckB2`, `ckC2` are the rounded `2π`, `2π/√3`, `π√3`;
* `toP_ap`, `toN_ap`: `exp(±iκC)` from a number near `C`, to `21000/2^100`.
-/

open Real

set_option autoImplicit false
set_option exponentiation.threshold 100000

namespace E99Hoop.PairCert.CT

noncomputable section

attribute [local irreducible] rM rX rY

/- ### The series -/

theorem horn_cons (x a : ℕ) (l : List ℕ) : horn x (a :: l) = a + x * horn x l := rfl

theorem horn_eq (x : ℕ) (l : List ℕ) : horn x l = ∑ i ∈ Finset.range l.length, l.getD i 0 * x ^ i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [horn_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ, pow_succ]
      ring
    · simp

theorem ex_ok : (ex0.length = 13 ∧ ex1.length = 13 ∧ ex2.length = 13 ∧ ex3.length = 13) ∧ f51 = Nat.factorial 51 ∧
    ∀ j < 13, ex0.getD j 0 * Nat.factorial (4 * j + 0) = f51 * 2 ^ (100 * (51 - (4 * j + 0))) ∧
      ex1.getD j 0 * Nat.factorial (4 * j + 1) = f51 * 2 ^ (100 * (51 - (4 * j + 1))) ∧
      ex2.getD j 0 * Nat.factorial (4 * j + 2) = f51 * 2 ^ (100 * (51 - (4 * j + 2))) ∧
      ex3.getD j 0 * Nat.factorial (4 * j + 3) = f51 * 2 ^ (100 * (51 - (4 * j + 3))) := by decide +kernel

attribute [local irreducible] ex0 ex1 ex2 ex3 f51 uu

/-- `Σ_(j < n) Y^(4j + r)/(4j + r)!` -/
def ser (Y : ℝ) (n r : ℕ) : ℝ := ∑ j ∈ Finset.range n, Y ^ (4 * j + r) / (Nat.factorial (4 * j + r) : ℝ)

theorem horn_ser (y : ℕ) (l : List ℕ) (r : ℕ) (hr : r ≤ 3) (h13 : l.length = 13)
    (hl : ∀ j < 13, l.getD j 0 * Nat.factorial (4 * j + r) = f51 * 2 ^ (100 * (51 - (4 * j + r)))) :
    ((horn (y * y * (y * y)) l : ℕ) : ℝ) * (y : ℝ) ^ r = (f51 : ℝ) * 2 ^ 5100 * ser ((y : ℝ) * u100) 13 r := by
  rw [horn_eq, h13, ser, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < 13 := Finset.mem_range.1 hj
  have h1 := hl j hj'
  have h2 : ((l.getD j 0 : ℕ) : ℝ) * (Nat.factorial (4 * j + r) : ℝ) = (f51 : ℝ) * 2 ^ (100 * (51 - (4 * j + r))) := by exact_mod_cast h1
  have hf : (0 : ℝ) < (Nat.factorial (4 * j + r) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : (2 : ℝ) ^ 5100 = 2 ^ (100 * (51 - (4 * j + r))) * (2 ^ 100) ^ (4 * j + r) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [mul_div_assoc', eq_div_iff hf.ne', h3, u100, mul_one_div, div_pow]
  have h4 : ((2 : ℝ) ^ 100) ^ (4 * j + r) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  push_cast
  calc _ = ((l.getD j 0 : ℕ) : ℝ) * (Nat.factorial (4 * j + r) : ℝ) * ((y : ℝ) ^ (4 * j) * (y : ℝ) ^ r) := by ring
    _ = _ := by
      rw [h2, ← pow_add]
      field_simp

theorem exp_ser (Y : ℝ) (n : ℕ) : ∑ m ∈ Finset.range (4 * n), ((Y : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ) =
    ((ser Y n 0 - ser Y n 2 : ℝ) : ℂ) + ((ser Y n 1 - ser Y n 3 : ℝ) : ℂ) * Complex.I := by
  induction n with
  | zero => simp [ser]
  | succ n ih =>
    have e : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by ring
    have h4 : Complex.I ^ (4 * n) = 1 := by rw [pow_mul, Complex.I_pow_four, one_pow]
    have h3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
    have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have s : ∀ r : ℕ, ser Y (n + 1) r = ser Y n r + Y ^ (4 * n + r) / (Nat.factorial (4 * n + r) : ℝ) := fun r => Finset.sum_range_succ _ _
    have p0 : ((Y : ℂ) * Complex.I) ^ (4 * n) = (Y : ℂ) ^ (4 * n) := by rw [mul_pow, h4, mul_one]
    have p1 : ((Y : ℂ) * Complex.I) ^ (4 * n + 1) = (Y : ℂ) ^ (4 * n + 1) * Complex.I := by rw [mul_pow, pow_add Complex.I, h4]; ring
    have p2 : ((Y : ℂ) * Complex.I) ^ (4 * n + 1 + 1) = -(Y : ℂ) ^ (4 * n + 2) := by
      rw [show 4 * n + 1 + 1 = 4 * n + 2 by ring, mul_pow, pow_add Complex.I, h4, h2]; ring
    have p3 : ((Y : ℂ) * Complex.I) ^ (4 * n + 1 + 1 + 1) = -(Y : ℂ) ^ (4 * n + 3) * Complex.I := by
      rw [show 4 * n + 1 + 1 + 1 = 4 * n + 3 by ring, mul_pow, pow_add Complex.I, h4, h3]; ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, s, s, s, s, p0, p1, p2, p3]
    push_cast
    ring

/-- The complex number of a pair with the bias `2^91`, scale `2^90`. -/
def cw90 (w : Cs) : ℂ := (((w.c : ℝ) - 2 ^ 91 : ℝ) : ℂ) + (((w.s : ℝ) - 2 ^ 91 : ℝ) : ℂ) * Complex.I

theorem expCS_eq (y : ℕ) : expCS y = ⟨(horn (y * y * (y * y)) ex0 + exH - y * y * horn (y * y * (y * y)) ex2) / exD,
    (y * horn (y * y * (y * y)) ex1 + exH - y * (y * y) * horn (y * y * (y * y)) ex3) / exD⟩ := rfl

theorem exD_eq : exD = f51 * 2 ^ 5010 := rfl
attribute [local irreducible] exD in
theorem exH_eq : exH = exD * 2 ^ 91 := by unfold exH; simp only [k_mul, k_pow]

/-- One of the two quotients. -/
theorem quot_ap {A B f : ℕ} {Q : ℝ} (hf : 0 < f) (h : (A : ℝ) - B = (f : ℝ) * 2 ^ 5100 * Q) (hQ : -2 ≤ Q) :
    |(((A + f * 2 ^ 5010 * 2 ^ 91 - B) / (f * 2 ^ 5010) : ℕ) : ℝ) - 2 ^ 91 - 2 ^ 90 * Q| ≤ 1 := by
  have hD : (0 : ℝ) < (f : ℝ) * 2 ^ 5010 := by
    have : (0 : ℝ) < f := by exact_mod_cast hf
    exact mul_pos this (pow_pos two_pos _)
  have e0 : (2 : ℝ) ^ 5100 = 2 ^ 5010 * 2 ^ 90 := by rw [← pow_add]
  have e1 : (A : ℝ) - B = (f : ℝ) * 2 ^ 5010 * (2 ^ 90 * Q) := by rw [h, e0]; ring
  have hle : B ≤ A + f * 2 ^ 5010 * 2 ^ 91 := by
    have h1 : (B : ℝ) ≤ A + f * 2 ^ 5010 * 2 ^ 91 := by
      have h2 : (f : ℝ) * 2 ^ 5010 * (2 ^ 90 * (-2)) ≤ (f : ℝ) * 2 ^ 5010 * (2 ^ 90 * Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ (by positivity)) hD.le
      rw [← e1] at h2
      have h3 : (f : ℝ) * 2 ^ 5010 * (2 ^ 90 * (-2)) = -(f * 2 ^ 5010 * 2 ^ 91) := by ring
      rw [h3] at h2
      linarith
    exact_mod_cast h1
  have hDn : 0 < f * 2 ^ 5010 := Nat.mul_pos hf (Nat.pow_pos (by norm_num))
  have k1 := Nat.div_mul_le_self (A + f * 2 ^ 5010 * 2 ^ 91 - B) (f * 2 ^ 5010)
  have k2 := Nat.lt_div_mul_add (a := A + f * 2 ^ 5010 * 2 ^ 91 - B) hDn
  have c1 : (((A + f * 2 ^ 5010 * 2 ^ 91 - B) / (f * 2 ^ 5010) : ℕ) : ℝ) * (f * 2 ^ 5010) ≤ ((A + f * 2 ^ 5010 * 2 ^ 91 - B : ℕ) : ℝ) := by exact_mod_cast k1
  have c2 : ((A + f * 2 ^ 5010 * 2 ^ 91 - B : ℕ) : ℝ) < (((A + f * 2 ^ 5010 * 2 ^ 91 - B) / (f * 2 ^ 5010) : ℕ) : ℝ) * (f * 2 ^ 5010) + f * 2 ^ 5010 := by exact_mod_cast k2
  have c3 : ((A + f * 2 ^ 5010 * 2 ^ 91 - B : ℕ) : ℝ) = (f : ℝ) * 2 ^ 5010 * (2 ^ 91 + 2 ^ 90 * Q) := by
    rw [Nat.cast_sub hle, mul_add, ← e1]
    push_cast
    ring
  rw [c3] at c1 c2
  generalize (((A + f * 2 ^ 5010 * 2 ^ 91 - B) / (f * 2 ^ 5010) : ℕ) : ℝ) = N at *
  generalize (f : ℝ) * 2 ^ 5010 = D at *
  have d1 : N ≤ 2 ^ 91 + 2 ^ 90 * Q := by
    refine le_of_mul_le_mul_left ?_ hD
    linarith
  have d2 : 2 ^ 91 + 2 ^ 90 * Q < N + 1 := by
    refine lt_of_mul_lt_mul_left ?_ hD.le
    linarith
  rw [abs_le]
  constructor <;> linarith

theorem norm_le_two {a b : ℝ} {e : ℝ} (h1 : |a| ≤ e) (h2 : |b| ≤ e) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ 2 * e := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- The series itself. -/
theorem ser_ap {Y : ℝ} (hY0 : 0 ≤ Y) (hy : Y ≤ 63 / 10) :
    ‖Complex.exp ((Y : ℂ) * Complex.I) - (((ser Y 13 0 - ser Y 13 2 : ℝ) : ℂ) + ((ser Y 13 1 - ser Y 13 3 : ℝ) : ℂ) * Complex.I)‖ ≤ 11600 * u100 ∧
      -2 ≤ ser Y 13 0 - ser Y 13 2 ∧ -2 ≤ ser Y 13 1 - ser Y 13 3 := by
  have hn : ‖(Y : ℂ) * Complex.I‖ = Y := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hY0]
  have hE := Complex.exp_bound' (x := (Y : ℂ) * Complex.I) (n := 4 * 13) (by
    rw [hn, div_le_iff₀ (by exact_mod_cast Nat.succ_pos _)]
    have h53 : (((4 * 13 : ℕ).succ : ℕ) : ℝ) = 53 := by norm_num
    rw [h53]
    linarith)
  rw [hn, exp_ser] at hE
  have hE2 : Y ^ (4 * 13) / (Nat.factorial (4 * 13) : ℝ) * 2 ≤ 11600 * u100 := by
    have h1 : Y ^ (4 * 13) ≤ (63 / 10) ^ (4 * 13) := pow_le_pow_left₀ hY0 hy _
    have h2 : (0 : ℝ) < (Nat.factorial (4 * 13) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    calc Y ^ (4 * 13) / (Nat.factorial (4 * 13) : ℝ) * 2 ≤ (63 / 10) ^ (4 * 13) / (Nat.factorial (4 * 13) : ℝ) * 2 := by gcongr
      _ ≤ 11600 * u100 := by
        unfold u100
        norm_num [Nat.factorial]
  have hE3 := hE.trans hE2
  have hs : 11600 * u100 ≤ 1 := by unfold u100; norm_num
  have hexp : Complex.exp ((Y : ℂ) * Complex.I) = ((Real.cos Y : ℝ) : ℂ) + ((Real.sin Y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre := (Complex.abs_re_le_norm _).trans (hE3.trans hs)
  have him := (Complex.abs_im_le_norm _).trans (hE3.trans hs)
  rw [hexp] at hre him
  generalize ser Y 13 0 - ser Y 13 2 = C at *
  generalize ser Y 13 1 - ser Y 13 3 = S at *
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at hre him
  refine ⟨hE3, ?_, ?_⟩
  · have := le_abs_self (Real.cos Y - C)
    have := Real.neg_one_le_cos Y
    linarith
  · have := le_abs_self (Real.sin Y - S)
    have := Real.neg_one_le_sin Y
    linarith

/-- **The series in the kernel.** -/
theorem expCS_ap {y : ℕ} (hy : (y : ℝ) * u100 ≤ 63 / 10) :
    ‖cw90 (expCS y) / 2 ^ 90 - Complex.exp (((y : ℝ) * u100 : ℝ) * Complex.I)‖ ≤ 14000 * u100 := by
  have hu := u100_pos
  obtain ⟨⟨l0, l1, l2, l3⟩, hf, hl⟩ := ex_ok
  have hfpos : 0 < f51 := by rw [hf]; exact Nat.factorial_pos _
  have s0 := horn_ser y ex0 0 (by norm_num) l0 fun j hj => (hl j hj).1
  have s1 := horn_ser y ex1 1 (by norm_num) l1 fun j hj => (hl j hj).2.1
  have s2 := horn_ser y ex2 2 (by norm_num) l2 fun j hj => (hl j hj).2.2.1
  have s3 := horn_ser y ex3 3 (by norm_num) l3 fun j hj => (hl j hj).2.2.2
  obtain ⟨hE3, q0, q1⟩ := ser_ap (mul_nonneg (Nat.cast_nonneg y) hu.le) hy
  generalize (y : ℝ) * u100 = Y at *
  -- the quotients
  have hc : |((expCS y).c : ℝ) - 2 ^ 91 - 2 ^ 90 * (ser Y 13 0 - ser Y 13 2)| ≤ 1 := by
    rw [expCS_eq, exH_eq, exD_eq]
    refine quot_ap hfpos ?_ q0
    rw [mul_sub, ← s0, ← s2]
    push_cast
    ring
  have hsn : |((expCS y).s : ℝ) - 2 ^ 91 - 2 ^ 90 * (ser Y 13 1 - ser Y 13 3)| ≤ 1 := by
    rw [expCS_eq, exH_eq, exD_eq]
    refine quot_ap hfpos ?_ q1
    rw [mul_sub, ← s1, ← s3]
    push_cast
    ring
  generalize ser Y 13 0 - ser Y 13 2 = C at *
  generalize ser Y 13 1 - ser Y 13 3 = S at *
  have h90 : (1 : ℝ) / 2 ^ 90 = 1024 * u100 := by unfold u100; norm_num
  have hR : ‖cw90 (expCS y) / 2 ^ 90 - ((C : ℂ) + (S : ℂ) * Complex.I)‖ ≤ 2 * (1024 * u100) := by
    have e : cw90 (expCS y) / 2 ^ 90 - ((C : ℂ) + (S : ℂ) * Complex.I) =
        (((((expCS y).c : ℝ) - 2 ^ 91 - 2 ^ 90 * C) / 2 ^ 90 : ℝ) : ℂ) + (((((expCS y).s : ℝ) - 2 ^ 91 - 2 ^ 90 * S) / 2 ^ 90 : ℝ) : ℂ) * Complex.I := by
      unfold cw90
      push_cast
      field_simp
      ring
    rw [e, ← h90]
    refine norm_le_two ?_ ?_
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 90)]; gcongr
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 90)]; gcongr
  have h3 := norm_sub_le_norm_sub_add_norm_sub (cw90 (expCS y) / 2 ^ 90) ((C : ℂ) + (S : ℂ) * Complex.I) (Complex.exp ((Y : ℂ) * Complex.I))
  rw [norm_sub_rev] at hE3
  linarith

/- ### The two residues -/

theorem toP_cx (w : Cs) : Cx (toP w) (cw90 w) := by
  have hle : 2 ^ 91 * (rX + 1) ≤ rM := by
    rw [rM_eq, rX_eq, show (2 : ℕ) ^ 1800 * 2 ^ 1800 = 2 ^ 91 * (2 ^ 1709 * 2 ^ 1800) by rw [← mul_assoc, ← pow_add 2 91 1709]]
    refine (Nat.mul_le_mul_left _ ?_).trans (Nat.le_succ _)
    calc 2 ^ 1800 + 1 ≤ 2 ^ 1800 + 2 ^ 1800 := Nat.add_le_add_left Nat.one_le_two_pow _
      _ = 2 * 2 ^ 1800 := by ring
      _ ≤ 2 ^ 1709 * 2 ^ 1800 := Nat.mul_le_mul_right _ (by calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ 1709 := Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have h1 := ((Cx.nat w.c).add ((Cx.nat w.s).mul Cx.X)).add (((Cx.nat (2 ^ 91)).mul (Cx.X.add (Cx.nat 1))).neg hle)
  refine Cx.congr h1 ?_
  unfold cw90
  push_cast
  ring

theorem toN_cx (w : Cs) : Cx (toN w) ((starRingEnd ℂ) (cw90 w)) := by
  have hle : 2 ^ 91 ≤ rM := by
    rw [rM_eq']
    have h : 2 ^ 91 ≤ 2 ^ 3600 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact Nat.le_add_right_of_le h
  have hz : (starRingEnd ℂ) (cw90 w) = (w.c : ℂ) + w.s * (-Complex.I) + (-((2 ^ 91 : ℕ) : ℂ) + ((2 ^ 91 : ℕ) : ℂ) * Complex.I) := by
    unfold cw90
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hb : Nat.pow 2 91 = 2 ^ 91 := rfl
  rw [hz]
  unfold toN
  rw [hb]
  generalize 2 ^ 91 = b at *
  exact ((Cx.nat w.c).add ((Cx.nat w.s).mul Cx.Y)).add (((Cx.nat b).neg hle).add ((Cx.nat b).mul Cx.X))

/- ### `2π` -/

theorem csTab_head : csTab.head?.map (fun t : Cs => t.s) = some 165935075541487390153681296415 := by decide +kernel

/-- `2π` to `500/2^100`. -/
theorem pi_near : |(ckA2 : ℝ) * u100 - 2 * π| ≤ 500 * u100 := by
  obtain ⟨t, l, htl⟩ : ∃ t l, csTab = t :: l := by
    rcases h : csTab with _ | ⟨t, l⟩
    · have := csTab_len
      rw [h] at this
      exact absurd this (by norm_num)
    · exact ⟨t, l, rfl⟩
  have hs := csTab_head
  have hg := csTab_good
  rw [htl] at hs hg
  have hs' : t.s = 165935075541487390153681296415 := by simpa using hs
  have h1 := (parts_of_norm hg.1).2
  rw [hs'] at h1
  have hθ0 : 0 < π / 6 / 2 ^ 62 := by have := Real.pi_pos; positivity
  have hθ1 : π / 6 / 2 ^ 62 ≤ 1 / 2 ^ 62 := by
    have := Real.pi_lt_d2
    gcongr
    linarith
  have hpi : 2 * π = 12 * 2 ^ 62 * (π / 6 / 2 ^ 62) := by field_simp; ring
  rw [hpi]
  generalize π / 6 / 2 ^ 62 = θ at *
  have h2 := Real.sin_lt hθ0
  have h3 := Real.sin_gt_sub_cube hθ0
  have h4 : θ ^ 3 ≤ (1 / 2 ^ 62) ^ 3 := pow_le_pow_left₀ hθ0.le hθ1 3
  have h5 := abs_le.1 h1
  have hk : (ckA2 : ℝ) = 7964883625991394727376702227904 := by norm_num [ckA2]
  rw [hk]
  unfold uu at h5
  unfold u100
  push_cast at h5
  norm_num at h4 h5 ⊢
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2]

theorem sqrt3_near : 2302290423542423760813183247545055291 / 2 ^ 120 ≤ √3 ∧ √3 ≤ 2302290423542423760813183247545055292 / 2 ^ 120 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

theorem two_pi_div_sqrt3 : 2 * π / √3 = 2 * π * √3 / 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  field_simp
  linarith

theorem kB_near : |(ckB2 : ℝ) * u100 - 2 * π / √3| ≤ 500 * u100 := by
  rw [two_pi_div_sqrt3]
  obtain ⟨a1, a2⟩ := abs_le.1 pi_near
  obtain ⟨b1, b2⟩ := sqrt3_near
  have hp := Real.pi_pos
  have hk : (ckA2 : ℝ) = 7964883625991394727376702227904 := by norm_num [ckA2]
  have hk' : (ckB2 : ℝ) = 4598527705530174284341139963231 := by norm_num [ckB2]
  rw [hk] at a1 a2
  rw [hk']
  unfold u100 at *
  have c1 : 2 * π * √3 ≤ ((7964883625991394727376702227904 + 500) * (1 / 2 ^ 100)) * (2302290423542423760813183247545055292 / 2 ^ 120) :=
    mul_le_mul (by linarith) b2 (Real.sqrt_nonneg 3) (by norm_num)
  have c2 : ((7964883625991394727376702227904 - 500) * (1 / 2 ^ 100)) * (2302290423542423760813183247545055291 / 2 ^ 120) ≤ 2 * π * √3 :=
    mul_le_mul (by linarith) b1 (by norm_num) (by linarith)
  norm_num at c1 c2 ⊢
  rw [abs_le]
  constructor <;> linarith

theorem kC_near : |(ckC2 : ℝ) * u100 - π * √3| ≤ 500 * u100 := by
  obtain ⟨a1, a2⟩ := abs_le.1 pi_near
  obtain ⟨b1, b2⟩ := sqrt3_near
  have hp := Real.pi_pos
  have hk : (ckA2 : ℝ) = 7964883625991394727376702227904 := by norm_num [ckA2]
  have hk' : (ckC2 : ℝ) = 6897791558295261426511709944847 := by norm_num [ckC2]
  rw [hk] at a1 a2
  rw [hk']
  unfold u100 at *
  have c1 : 2 * π * √3 ≤ ((7964883625991394727376702227904 + 500) * (1 / 2 ^ 100)) * (2302290423542423760813183247545055292 / 2 ^ 120) :=
    mul_le_mul (by linarith) b2 (Real.sqrt_nonneg 3) (by norm_num)
  have c2 : ((7964883625991394727376702227904 - 500) * (1 / 2 ^ 100)) * (2302290423542423760813183247545055291 / 2 ^ 120) ≤ 2 * π * √3 :=
    mul_le_mul (by linarith) b1 (by norm_num) (by linarith)
  norm_num at c1 c2 ⊢
  rw [abs_le]
  constructor <;> linarith

/- ### The argument and the two exponentials -/

theorem kappa_le : 2 * π / √3 ≤ 2 * π := div_le_self (by have := Real.pi_pos; linarith) (Real.one_le_sqrt.2 (by norm_num))

/-- `⌊K c/2^90⌋` for `K ≈ κ·2^100` and `c ≈ C·2^90`. -/
theorem arg_ap {K c : ℕ} {κ C : ℝ} (hK : |(K : ℝ) * u100 - κ| ≤ 500 * u100) (h0 : 0 ≤ κ) (h1 : κ ≤ 2 * π) (hC1 : C ≤ 1) (hC0 : 0 ≤ C)
    (hc : |(c : ℝ) / 2 ^ 90 - C| ≤ 1025 * u100) : |((Nat.shiftRight (Nat.mul K c) 90 : ℕ) : ℝ) * u100 - κ * C| ≤ 7000 * u100 := by
  have hu := u100_pos
  have hκ : κ ≤ 6284 / 1000 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have e : (Nat.shiftRight (Nat.mul K c) 90 : ℕ) = K * c / 2 ^ 90 := Nat.shiftRight_eq_div_pow _ _
  rw [e]
  have k1 := Nat.div_mul_le_self (K * c) (2 ^ 90)
  have k2 := Nat.lt_div_mul_add (a := K * c) (b := 2 ^ 90) (by positivity)
  have c1 : ((K * c / 2 ^ 90 : ℕ) : ℝ) * 2 ^ 90 ≤ (K : ℝ) * c := by exact_mod_cast k1
  have c2 : (K : ℝ) * c < ((K * c / 2 ^ 90 : ℕ) : ℝ) * 2 ^ 90 + 2 ^ 90 := by exact_mod_cast k2
  generalize ((K * c / 2 ^ 90 : ℕ) : ℝ) = N at *
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (c : ℝ) / 2 ^ 90 := ⟨_, rfl⟩
  have hg' : (c : ℝ) = g * 2 ^ 90 := by rw [hg]; field_simp
  rw [← hg] at hc
  rw [hg', ← mul_assoc] at c1 c2
  have d1 : N ≤ K * g := le_of_mul_le_mul_right c1 (by positivity)
  have d2 : (K : ℝ) * g - 1 ≤ N := by
    refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ 90) ?_ (by positivity)
    linarith
  have t1 : |((K : ℝ) * u100 - κ) * g| ≤ 500 * u100 * (1 + 1 / 1000) := by
    rw [abs_mul]
    refine mul_le_mul hK ?_ (abs_nonneg _) (by positivity)
    have h5 : 1025 * u100 ≤ 1 / 1000 := by unfold u100; norm_num
    have := abs_le.1 hc
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have t2 : |κ * (g - C)| ≤ 6284 / 1000 * (1025 * u100) := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul hκ hc (abs_nonneg _) (by norm_num)
  have e1 : ((K : ℝ) * u100 - κ) * g + κ * (g - C) = K * g * u100 - κ * C := by ring
  have m1 := mul_le_mul_of_nonneg_right d1 hu.le
  have m2 := mul_le_mul_of_nonneg_right d2 hu.le
  have t1' := abs_le.1 t1
  have t2' := abs_le.1 t2
  rw [abs_le]
  constructor <;> linarith [t1'.1, t1'.2, t2'.1, t2'.2]

theorem exp_lip (x y : ℝ) : ‖Complex.exp ((x : ℝ) * Complex.I) - Complex.exp ((y : ℝ) * Complex.I)‖ ≤ |x - y| := by
  have h1 : Complex.exp ((x : ℝ) * Complex.I) - Complex.exp ((y : ℝ) * Complex.I) =
      Complex.exp ((y : ℝ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- `exp(iκC)` from the kernel. -/
theorem expP_ap {K c : ℕ} {κ C : ℝ} (hK : |(K : ℝ) * u100 - κ| ≤ 500 * u100) (h0 : 0 ≤ κ) (h1 : κ ≤ 2 * π) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hc : |(c : ℝ) / 2 ^ 90 - C| ≤ 1025 * u100) :
    Ax (toP (expCS (Nat.shiftRight (Nat.mul K c) 90))) 90 (Complex.exp ((κ * C : ℝ) * Complex.I)) 21000 ∧
      Ax (toN (expCS (Nat.shiftRight (Nat.mul K c) 90))) 90 (Complex.exp ((-(κ * C) : ℝ) * Complex.I)) 21000 := by
  have ha := arg_ap hK h0 h1 hC1 hC0 hc
  generalize Nat.shiftRight (Nat.mul K c) 90 = y at *
  have hy : (y : ℝ) * u100 ≤ 63 / 10 := by
    have h2 : κ * C ≤ 6284 / 1000 := by
      have := Real.pi_lt_d4
      norm_num at this
      calc κ * C ≤ κ * 1 := mul_le_mul_of_nonneg_left hC1 h0
        _ ≤ 6284 / 1000 := by linarith
    have h3 : 7000 * u100 ≤ 1 / 1000 := by unfold u100; norm_num
    have := (abs_le.1 ha).2
    linarith
  have h4 := expCS_ap hy
  have h5 := (exp_lip ((y : ℝ) * u100) (κ * C)).trans ha
  have h6 : ‖cw90 (expCS y) / 2 ^ 90 - Complex.exp ((κ * C : ℝ) * Complex.I)‖ ≤ (21000 : ℕ) * u100 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (((y : ℝ) * u100 : ℝ) * Complex.I)) _).trans ?_
    rw [show ((21000 : ℕ) : ℝ) = 21000 by norm_num]
    linarith
  refine ⟨⟨_, toP_cx _, h6⟩, ⟨_, toN_cx _, ?_⟩⟩
  have h7 : (starRingEnd ℂ) (cw90 (expCS y)) / 2 ^ 90 - Complex.exp ((-(κ * C) : ℝ) * Complex.I) =
      (starRingEnd ℂ) (cw90 (expCS y) / 2 ^ 90 - Complex.exp ((κ * C : ℝ) * Complex.I)) := by
    rw [map_sub, map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_pow, Complex.conj_ofNat]
    congr 2
    push_cast
    ring
  rw [h7, Complex.norm_conj]
  exact h6

end

end E99Hoop.PairCert.CT
