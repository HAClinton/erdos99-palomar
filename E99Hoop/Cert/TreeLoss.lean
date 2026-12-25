module

public import E99Hoop.Cert.RealsArc
public import E99Hoop.Cert.TreeKernel

@[expose] public section

/-!
# The losses computed by `TreeKernel.lean` are upper bounds (push PAIRCERT, task J)

`Up x r`: `x/2^100` is at least `r ≥ 0`; `Lw x r`: it is at most `r`. Every step of the kernel function keeps `Up`; so the numbers bound `boundB`, `boundA` and the losses.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/- ### Bounds -/

/-- `2^100` -/
def dd : ℝ := 2 ^ 100
theorem dd_pos : 0 < dd := by unfold dd; positivity
theorem DD_cast : ((DD : ℕ) : ℝ) = dd := by
  have h : DD = 2 ^ 100 := rfl
  rw [h, Nat.cast_pow]
  rfl

def Up (x : ℕ) (r : ℝ) : Prop := 0 ≤ r ∧ r * dd ≤ x
def Lw (x : ℕ) (r : ℝ) : Prop := (x : ℝ) ≤ r * dd

theorem Up.le {x : ℕ} {a b : ℝ} (h : Up x a) (h0 : 0 ≤ b) (hb : b ≤ a) : Up x b := ⟨h0, (mul_le_mul_of_nonneg_right hb dd_pos.le).trans h.2⟩

theorem Lw.pos {x : ℕ} {a : ℝ} (h : Lw x a) (hx : 1 ≤ x) : 0 < a := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  by_contra hn
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) dd_pos.le
  unfold Lw at h
  linarith

theorem up_one : Up DD 1 := ⟨zero_le_one, by rw [DD_cast, one_mul]⟩

theorem Up.add {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Up y b) : Up (Nat.add x y) (a + b) := by
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  have h : ((Nat.add x y : ℕ) : ℝ) = x + y := Nat.cast_add x y
  rw [h, add_mul]
  exact add_le_add hx.2 hy.2

theorem Up.nat {x : ℕ} {a : ℝ} (k : ℕ) (hx : Up x a) : Up (Nat.mul k x) (k * a) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg k) hx.1, ?_⟩
  have h : ((Nat.mul k x : ℕ) : ℝ) = k * x := Nat.cast_mul k x
  rw [h, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg k)

theorem shift_lt (X k : ℕ) : (X : ℝ) / 2 ^ k ≤ ((Nat.succ (Nat.shiftRight X k) : ℕ) : ℝ) := by
  have e : Nat.succ (Nat.shiftRight X k) = X / 2 ^ k + 1 := by
    have : Nat.shiftRight X k = X / 2 ^ k := Nat.shiftRight_eq_div_pow X k
    rw [this]
  rw [e]
  have h := div_succ_le' X (2 ^ k) (by positivity)
  rwa [Nat.cast_pow] at h
where
  div_succ_le' (a b : ℕ) (hb : 0 < b) : (a : ℝ) / ((b : ℕ) : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_le_iff₀ hb']
    have h : a < (a / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
    exact_mod_cast h.le

theorem succ_div (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((Nat.succ (Nat.div a b) : ℕ) : ℝ) := shift_lt.div_succ_le' a b hb

theorem Up.mul {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Up y b) : Up (mulN x y) (a * b) := by
  have hd := dd_pos
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  have h : ((Nat.mul x y : ℕ) : ℝ) / dd ≤ ((mulN x y : ℕ) : ℝ) := shift_lt (Nat.mul x y) 100
  refine le_trans ?_ h
  have e : ((Nat.mul x y : ℕ) : ℝ) = x * y := Nat.cast_mul x y
  rw [e, le_div_iff₀ hd]
  calc a * b * dd * dd = a * dd * (b * dd) := by ring
    _ ≤ x * y := mul_le_mul hx.2 hy.2 (mul_nonneg hy.1 hd.le) (Nat.cast_nonneg x)

theorem Up.cm {x c d : ℕ} {a q : ℝ} (hx : Up x a) (hd : 0 < d) (hq : q = (c : ℝ) / d) : Up (cmN c d x) (q * a) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨mul_nonneg hq0 hx.1, ?_⟩
  refine le_trans ?_ (succ_div (Nat.mul c x) d hd)
  have e : ((Nat.mul c x : ℕ) : ℝ) = c * x := Nat.cast_mul c x
  rw [e, hq]
  calc (c : ℝ) / d * a * dd = c / d * (a * dd) := by ring
    _ ≤ c / d * x := mul_le_mul_of_nonneg_left hx.2 (by positivity)
    _ = _ := by ring

theorem shl_cast (x : ℕ) : ((Nat.shiftLeft x 100 : ℕ) : ℝ) = x * dd := by
  have e : Nat.shiftLeft x 100 = x * 2 ^ 100 := Nat.shiftLeft_eq x 100
  rw [e, Nat.cast_mul, Nat.cast_pow]
  rfl

theorem Up.div {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Lw y b) (hy1 : 1 ≤ y) : Up (divN x y) (a / b) := by
  have hd := dd_pos
  have hb := hy.pos hy1
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy1
  refine ⟨div_nonneg hx.1 hb.le, ?_⟩
  refine le_trans ?_ (succ_div (Nat.shiftLeft x 100) y hy1)
  rw [shl_cast, div_mul_eq_mul_div, div_le_div_iff₀ hb hy']
  calc a * dd * y ≤ x * (b * dd) := mul_le_mul hx.2 hy hy'.le (Nat.cast_nonneg x)
    _ = _ := by ring

theorem Up.sub {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Lw y b) : Up (Nat.sub x y) (max 0 (a - b)) := by
  refine ⟨le_max_left _ _, ?_⟩
  have e : ((Nat.sub x y : ℕ) : ℝ) = max ((x : ℝ) - y) 0 := sub_cast x y
  rw [e, max_mul_of_nonneg _ _ dd_pos.le, zero_mul]
  apply max_le (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  unfold Lw at hy
  linarith [hx.2, sub_mul a b dd]

theorem ifN_true {x y : ℕ} {b : Bool} (h : b = true) : ifN b x y = x := by rw [h]; rfl
theorem ifN_false {x y : ℕ} {b : Bool} (h : ¬b = true) : ifN b x y = y := by rw [Bool.not_eq_true] at h; rw [h]; rfl

theorem maxN_eq (x y : ℕ) : maxN x y = max x y := by
  unfold maxN
  by_cases h : Nat.ble x y = true
  · rw [ifN_true h, max_eq_right (ble_iff.1 h)]
  · rw [ifN_false h, max_eq_left (le_of_not_ge fun h' => h (ble_iff.2 h'))]

theorem minN_eq (x y : ℕ) : minN x y = min x y := by
  unfold minN
  by_cases h : Nat.ble x y = true
  · rw [ifN_true h, min_eq_left (ble_iff.1 h)]
  · rw [ifN_false h, min_eq_right (le_of_not_ge fun h' => h (ble_iff.2 h'))]

theorem Up.max {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Up y b) : Up (maxN x y) (max a b) := by
  rw [maxN_eq]
  refine ⟨le_max_of_le_left hx.1, ?_⟩
  rw [max_mul_of_nonneg _ _ dd_pos.le, Nat.cast_max]
  exact max_le_max hx.2 hy.2

theorem Up.min {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Up y b) : Up (minN x y) (min a b) := by
  rw [minN_eq]
  refine ⟨le_min hx.1 hy.1, ?_⟩
  rw [min_mul_of_nonneg _ _ dd_pos.le, Nat.cast_min]
  exact min_le_min hx.2 hy.2

/- ### Roots -/

theorem heron_ge {Z y : ℕ} (hy : 1 ≤ y) : √(Z : ℝ) ≤ ((heron Z y : ℕ) : ℝ) := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 := succ_div (Nat.add y (Nat.div Z y)) 2 (by norm_num)
  have h1' : ((Nat.add y (Nat.div Z y) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ≤ ((heron Z y : ℕ) : ℝ) := h1
  have k : 2 * (Nat.div (Nat.add y (Nat.div Z y)) 2) + 1 ≥ Nat.add y (Nat.div Z y) := by
    have : Nat.div (Nat.add y (Nat.div Z y)) 2 = (Nat.add y (Nat.div Z y)) / 2 := rfl
    omega
  have k2 : (Z : ℝ) / y ≤ ((Nat.succ (Nat.div Z y) : ℕ) : ℝ) := succ_div Z y hy
  have k3 : (y : ℝ) + ((Nat.div Z y : ℕ) : ℝ) ≤ 2 * ((Nat.div (Nat.add y (Nat.div Z y)) 2 : ℕ) : ℝ) + 1 := by exact_mod_cast k
  have k4 : ((heron Z y : ℕ) : ℝ) = ((Nat.div (Nat.add y (Nat.div Z y)) 2 : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have k5 : ((Nat.succ (Nat.div Z y) : ℕ) : ℝ) = ((Nat.div Z y : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have h2 : (y : ℝ) + Z / y ≤ 2 * ((heron Z y : ℕ) : ℝ) := by rw [k4]; rw [k5] at k2; linarith
  refine le_trans ?_ (by linarith : ((y : ℝ) + Z / y) / 2 ≤ _)
  have hz : 0 ≤ (Z : ℝ) / y := by positivity
  apply Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have e : (Z : ℝ) = y * (Z / y) := by field_simp
  nlinarith [sq_nonneg ((y : ℝ) - Z / y)]

theorem letN_eq {β : Type} (x : ℕ) (f : ℕ → β) : letN x f = f x := by cases x <;> rfl

theorem rtN_ge (X : ℕ) : √((X : ℝ) * dd) ≤ ((rtN X : ℕ) : ℝ) := by
  rw [← shl_cast]
  unfold rtN
  simp only [letN_eq]
  exact heron_ge (Nat.succ_le_succ (Nat.zero_le _))

theorem Up.rt {x : ℕ} {a : ℝ} (hx : Up x a) : Up (rtN x) √a := by
  have hd := dd_pos
  refine ⟨Real.sqrt_nonneg a, le_trans ?_ (rtN_ge x)⟩
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hx.1]
  calc a * dd ^ 2 = a * dd * dd := by ring
    _ ≤ x * dd := mul_le_mul_of_nonneg_right hx.2 hd.le

theorem Lw.isq {x : ℕ} {b : ℝ} (hx : Lw x b) (h1 : 1 ≤ x) : Up (isqN x) (1 / √b) := by
  have hd := dd_pos
  have hb := hx.pos h1
  have hx' : (0 : ℝ) < x := by exact_mod_cast h1
  refine ⟨by positivity, le_trans ?_ (succ_div (Nat.shiftLeft (rtN x) 100) x h1)⟩
  rw [shl_cast]
  have h2 := rtN_ge x
  have h3 : dd / √b ≤ √((x : ℝ) * dd) * dd / x := by
    have hs : √((x : ℝ) * dd) * √((x : ℝ) * dd) = x * dd := Real.mul_self_sqrt (by positivity)
    have hs0 : 0 < √((x : ℝ) * dd) := Real.sqrt_pos.2 (by positivity)
    have h4 : √((x : ℝ) * dd) ≤ √b * dd := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hb.le]
      calc (x : ℝ) * dd ≤ b * dd * dd := mul_le_mul_of_nonneg_right hx hd.le
        _ = _ := by ring
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hb) hx']
    calc dd * x = √((x : ℝ) * dd) * √((x : ℝ) * dd) := by rw [hs]; ring
      _ ≤ √((x : ℝ) * dd) * (√b * dd) := mul_le_mul_of_nonneg_left h4 hs0.le
      _ = _ := by ring
  rw [one_div_mul_eq_div]
  exact h3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hd.le) hx'.le)

theorem Up.cq {c : ℕ} {a : ℝ} (hc : Up c a) (h1 : 1 ≤ cosq c) : Lw (cosq c) (1 - a ^ 2) := by
  have h2 := hc.mul hc
  have h3 : mulN c c ≤ DD := by
    by_contra hn
    have : cosq c = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hn)
    omega
  have e : ((cosq c : ℕ) : ℝ) = (DD : ℝ) - (mulN c c : ℝ) := Nat.cast_sub h3
  unfold Lw
  rw [e, DD_cast]
  have := h2.2
  nlinarith

/- ### Cosines and sines -/

theorem uu_dd (v : ℝ) : v * uu * dd = v / 2 ^ 60 := by
  unfold uu dd
  rw [show (160 : ℕ) = 60 + 100 by norm_num, pow_add]
  field_simp

theorem up_upN {v : ℕ} {c : ℝ} (h : |(v : ℝ) * uu - c| ≤ 512 * uu) (h0 : 0 ≤ c) : Up (upN v) c := by
  have h1 := upper h
  refine ⟨h0, le_trans (mul_le_mul_of_nonneg_right h1 dd_pos.le) ?_⟩
  rw [uu_dd]
  exact shift_lt (Nat.add v 1024) 60

theorem lw_loN {v : ℕ} {c : ℝ} (h : |(v : ℝ) * uu - c| ≤ 512 * uu) (h0 : 0 ≤ c) : Lw (loN v) c := by
  have h1 := lower h h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 dd_pos.le)
  rw [uu_dd]
  have e : loN v = (v - 1024) / 2 ^ 60 := Nat.shiftRight_eq_div_pow (v - 1024) 60
  rw [e]
  have := @Nat.cast_div_le ℝ _ _ _ (v - 1024) (2 ^ 60)
  rwa [Nat.cast_pow] at this

theorem ang_nonneg (x : ℕ) : 0 ≤ ang x := by unfold ang; positivity
theorem ang_le (x y : ℕ) (h : x ≤ y) : ang x ≤ ang y := by
  have h' : (x : ℝ) ≤ y := by exact_mod_cast h
  unfold ang
  gcongr
theorem ang_90 : ang 3145728 = π / 2 := by unfold ang; norm_num; ring
theorem ang_180 : ang 6291456 = π := by unfold ang; norm_num
theorem ang_plus (a b : ℕ) : ang (a + b) = ang a + ang b := by unfold ang; push_cast; ring
theorem ang_30 : ang 1048576 = π / 6 := by unfold ang; norm_num
theorem ang_two (a : ℕ) : ang (2 * a) = 2 * ang a := by unfold ang; push_cast; ring

theorem sU_up {x : ℕ} (hx : x ≤ 6291456) : Up (sU x) (Real.sin (ang x)) :=
  up_upN (sinU_err hx) (Real.sin_nonneg_of_nonneg_of_le_pi (ang_nonneg x) (by rw [← ang_180]; exact ang_le _ _ hx))

theorem cos_nn {x : ℕ} (hx : x ≤ 3145728) : 0 ≤ Real.cos (ang x) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ang_nonneg x, Real.pi_pos]) (by rw [← ang_90]; exact ang_le _ _ hx)

theorem cos_np {x : ℕ} (h1 : 3145728 ≤ x) (h2 : x ≤ 6291456) : Real.cos (ang x) ≤ 0 :=
  Real.cos_nonpos_of_pi_div_two_le_of_le (by rw [← ang_90]; exact ang_le _ _ h1) (by have := ang_le _ _ h2; rw [ang_180] at this; linarith [Real.pi_pos])

theorem csU_c {x : ℕ} (hx : x ≤ 3145728) : |((csU x).c : ℝ) * uu - Real.cos (ang x)| ≤ 512 * uu := (parts_of_norm (csU_err hx)).1

theorem up_zero : Up 0 0 := ⟨le_rfl, by simp⟩

theorem cU_up {x : ℕ} (hx : x ≤ 6291456) : Up (cU x) (max 0 (Real.cos (ang x))) := by
  unfold cU
  by_cases h : Nat.ble x 3145728 = true
  · rw [ifN_true h, max_eq_right (cos_nn (ble_iff.1 h))]
    exact up_upN (csU_c (ble_iff.1 h)) (cos_nn (ble_iff.1 h))
  · rw [ifN_false h, max_eq_left (cos_np (le_of_not_ge fun h' => h (ble_iff.2 h')) hx)]
    exact up_zero

theorem cM_up {x : ℕ} (hx : x ≤ 6291456) : Up (cM x) (max 0 (-Real.cos (ang x))) := by
  unfold cM
  by_cases h : Nat.ble x 3145728 = true
  · rw [ifN_true h, max_eq_left (by linarith [cos_nn (ble_iff.1 h)])]
    exact up_zero
  · have h1 : 3145728 ≤ x := le_of_not_ge fun h' => h (ble_iff.2 h')
    rw [ifN_false h, max_eq_right (by linarith [cos_np h1 hx])]
    have e : -Real.cos (ang x) = Real.cos (ang (6291456 - x)) := by
      rw [← Real.cos_pi_sub]
      congr 1
      have : ang (6291456 - x) + ang x = π := by rw [← ang_plus, Nat.sub_add_cancel hx, ang_180]
      linarith
    rw [e]
    have h2 : 6291456 - x ≤ 3145728 := by omega
    exact up_upN (csU_c h2) (cos_nn h2)

/-- `sin α ≥ 1/2` for `α = 30° + a`, `a ≤ 60°`. -/
theorem sin_half {a : ℕ} (ha : a ≤ 2097152) : 1 / 2 ≤ Real.sin (π / 6 + ang a) := by
  have h1 := ang_nonneg a
  have h2 : ang a ≤ π / 3 := by
    have := ang_le _ _ ha
    have e : ang 2097152 = π / 3 := by unfold ang; norm_num; ring
    linarith
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)

theorem saN_ok {a : ℕ} (ha : a ≤ 2097152) : Lw (saN a) (Real.sin (π / 6 + ang a)) ∧ 1 ≤ saN a := by
  have h := sin_half ha
  have e : π / 6 + ang a = ang (1048576 + a) := by rw [ang_plus, ang_30]
  have h1 : |((csU (1048576 + a)).s : ℝ) * uu - Real.sin (π / 6 + ang a)| ≤ 512 * uu := by rw [e]; exact (parts_of_norm (csU_err (by omega))).2
  refine ⟨lw_loN h1 (by linarith), ?_⟩
  have hu := uu_pos
  have h2 := (abs_le.1 h1).1
  have h3 : (2 : ℝ) ^ 61 + 1024 ≤ ((csU (1048576 + a)).s : ℝ) := by
    by_contra hn
    have h4 := mul_lt_mul_of_pos_right (not_le.1 hn) hu
    have h5 : ((2 : ℝ) ^ 61 + 1024) * uu ≤ 1 / 4 := by unfold uu; norm_num
    have h6 : 512 * uu ≤ 1 / 8 := by unfold uu; norm_num
    linarith
  have h7 : 2 ^ 61 + 1024 ≤ (csU (1048576 + a)).s := by exact_mod_cast h3
  have e2 : saN a = ((csU (1048576 + a)).s - 1024) / 2 ^ 60 := Nat.shiftRight_eq_div_pow _ 60
  rw [e2, Nat.le_div_iff_mul_le (by positivity)]
  omega

theorem ovN_up {sL x : ℕ} {s b : ℝ} (hx : Up x b) (hs : Lw sL s) (h1 : 1 ≤ sL) : Up (ovN sL x) (b / (2 * s)) := by
  have hd := dd_pos
  have hs0 := hs.pos h1
  have hL : (0 : ℝ) < sL := by exact_mod_cast h1
  refine ⟨div_nonneg hx.1 (by linarith), le_trans ?_ (succ_div (Nat.shiftLeft x 99) sL h1)⟩
  have e : ((Nat.shiftLeft x 99 : ℕ) : ℝ) = x * (dd / 2) := by
    have e1 : Nat.shiftLeft x 99 = x * 2 ^ 99 := Nat.shiftLeft_eq x 99
    rw [e1, Nat.cast_mul, Nat.cast_pow]
    unfold dd
    norm_num
  rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hL]
  calc b * dd * sL ≤ x * (s * dd) := mul_le_mul hx.2 hs hL.le (Nat.cast_nonneg x)
    _ = _ := by ring

theorem RN_up {a : ℕ} (ha : a ≤ 2097152) : Up (RN a) (circR (π / 6 + ang a)) := by
  obtain ⟨h1, h2⟩ := saN_ok ha
  have := ovN_up up_one h1 h2
  unfold circR
  exact this

/- ### The constants -/

/-- The thousandths are the constants of `C`. -/
structure LConst.Is (K : LConst) (C : StepConst) : Prop where
  s0 : C.s0 = (K.s0 : ℝ) / 1000
  l0 : C.l0 = (K.l0 : ℝ) / 1000
  g2 : C.g2 = (K.g2 : ℝ) / 1000
  g4 : C.g4 = (K.g4 : ℝ) / 1000
  d0 : 2 * C.s0 - 4 * C.a11 = (K.d0 : ℝ) / 1000
  a11 : C.a11 = (K.a11 : ℝ) / 1000
  a02 : C.a02 = (K.a02 : ℝ) / 1000
  a01 : C.a01 = (K.a01 : ℝ) / 1000
  tip : boundTip C = (K.tip : ℝ) / 1000000

theorem lR_is : lR.Is constR := by
  constructor <;> norm_num [lR, constR, StepConst.s0, StepConst.l0, StepConst.g2, StepConst.g4, StepConst.d4, boundTip]
theorem lA_is : lA.Is constA := by
  constructor <;> norm_num [lA, constA, StepConst.s0, StepConst.l0, StepConst.g2, StepConst.g4, StepConst.d4, boundTip]

theorem mul_q {k c : ℕ} {x : ℝ} {d : ℕ} (h : x = (c : ℝ) / d) : (k : ℝ) * x = ((Nat.mul k c : ℕ) : ℝ) / d := by
  have e : ((Nat.mul k c : ℕ) : ℝ) = k * c := Nat.cast_mul k c
  rw [e, h]
  ring

theorem q3 {c : ℕ} {x : ℝ} (h : x = (c : ℝ) / 1000) : x = (c : ℝ) / ((1000 : ℕ) : ℝ) := by rw [h]; norm_num

variable {K : LConst} {C : StepConst}

/- ### `boundB` -/

theorem bB_up (hK : K.Is C) {a : ℕ} (ha : a ≤ 1048576) (hg : a = 0 ∨ 1 ≤ cosq (RN a)) : Up (bB K a) (boundB C (circR (π / 6 + ang a))) := by
  have hR := RN_up (a := a) (by omega)
  have hR2 := hR.mul hR
  set R : ℝ := circR (π / 6 + ang a) with hRdef
  have t1 : Up (cmN (Nat.mul 8 K.s0) 1000 DD) (8 * C.s0) := by
    have := up_one.cm (c := Nat.mul 8 K.s0) (d := 1000) (q := 8 * C.s0) (by norm_num) (by exact_mod_cast mul_q (k := 8) (q3 hK.s0))
    rwa [mul_one] at this
  have t3 : Up (cmN (Nat.mul 8 K.a02) 1000 (mulN (RN a) (RN a))) (8 * C.a02 * (R * R)) :=
    hR2.cm (by norm_num) (by exact_mod_cast mul_q (k := 8) (q3 hK.a02))
  have t4 : Up (cmN (Nat.mul 8 K.a01) 1000 (RN a)) (8 * C.a01 * R) := hR.cm (by norm_num) (by exact_mod_cast mul_q (k := 8) (q3 hK.a01))
  have t2 : Up (Nat.mul 2 (ifN (Nat.beq a 0) 0 (Nat.sub (cmN K.l0 1000 (isqN (cosq (RN a)))) (Nat.div (Nat.mul K.d0 DD) 1000))))
      (if R < 1 then 2 * max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0) := by
    by_cases h0 : a = 0
    · have hR1 : R = 1 := by
        rw [hRdef, h0]
        unfold circR ang
        simp
      have e : Nat.beq a 0 = true := by rw [h0]; rfl
      rw [if_neg (by rw [hR1]; exact lt_irrefl 1), ifN_true e]
      exact up_zero
    · have e : ¬Nat.beq a 0 = true := fun h => h0 (Nat.eq_of_beq_eq_true h)
      have hX := hg.resolve_left h0
      rw [ifN_false e]
      have h1 := hR.cq hX
      have h2 : Up (cmN K.l0 1000 (isqN (cosq (RN a)))) (C.l0 * (1 / √(1 - R ^ 2))) := (h1.isq hX).cm (by norm_num) (q3 hK.l0)
      have h3 : Lw (Nat.div (Nat.mul K.d0 DD) 1000) (2 * C.s0 - 4 * C.a11) := by
        unfold Lw
        refine (@Nat.cast_div_le ℝ _ _ _ (Nat.mul K.d0 DD) 1000).trans ?_
        have e2 : ((Nat.mul K.d0 DD : ℕ) : ℝ) = K.d0 * dd := by rw [← DD_cast]; exact Nat.cast_mul _ _
        rw [e2, hK.d0]
        push_cast
        exact le_of_eq (by ring)
      have h4 := (h2.sub h3).nat 2
      rw [show C.l0 * (1 / √(1 - R ^ 2)) = C.l0 / √(1 - R ^ 2) by ring] at h4
      have h5 : 0 < 1 - R ^ 2 := h1.pos hX
      rw [if_pos (by nlinarith [hR.1])]
      exact_mod_cast h4
  have key := ((t1.add t2).add t3).add t4
  have e : boundB C R = 8 * C.s0 + (if R < 1 then 2 * max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0) + 8 * C.a02 * (R * R) + 8 * C.a01 * R := by
    unfold boundB
    ring
  rw [e]
  unfold bB
  simp only [letN_eq]
  exact key

/- ### `sideCost`, `longCost` -/

theorem sC_up (hK : K.Is C) {c H k c' H' k' : ℕ} {rc rH rk rc' rH' rk' : ℝ} (h1 : Up c rc) (h2 : Up H rH) (h3 : Up k rk) (h4 : Up c' rc') (h5 : Up H' rH') (h6 : Up k' rk')
    (hg : 1 ≤ cosq c) : Up (sC K c H k c' H' k') (sideCost C rc rH rk rc' rH' rk') := by
  have hX := h1.cq hg
  have he := (h2.mul h2).div hX hg
  have hh2 := h5.mul h5
  have hsc : ∀ v d : ℕ, ((Nat.succ (Nat.add v d) : ℕ) : ℝ) = v + ((Nat.succ d : ℕ) : ℝ) := fun v d => by
    rw [Nat.cast_succ, Nat.cast_succ]
    have : ((Nat.add v d : ℕ) : ℝ) = v + d := Nat.cast_add v d
    rw [this, add_assoc]
  have hV := (h4.mul h4).add hh2
  have hM := h4.max h6
  have hP := (up_one.add he).nat 2
  set ε : ℝ := rH * rH / (1 - rc ^ 2)
  set P : ℝ := ((2 : ℕ) : ℝ) * (1 + ε)
  set V : ℝ := rc' * rc' + rH' * rH'
  have hin : Up (Nat.succ (Nat.add (Nat.mul 2 (Nat.add (mulN c' c') (mulN H' H'))) (Nat.div (Nat.mul 2 (Nat.add DD (divN (mulN H H) (cosq c)))) 4))) (2 * V + P / 4) := by
    have a1 := hV.nat 2
    have a2 := succ_div (Nat.mul 2 (Nat.add DD (divN (mulN H H) (cosq c)))) 4 (by norm_num)
    refine ⟨by linarith [hV.1, hP.1], ?_⟩
    set p : ℕ := Nat.mul 2 (Nat.add DD (divN (mulN H H) (cosq c)))
    set v : ℕ := Nat.mul 2 (Nat.add (mulN c' c') (mulN H' H'))
    rw [hsc]
    have b1 := a1.2
    have b2 := hP.2
    push_cast at b1 a2
    push_cast
    linarith
  have t1 : Up _ (C.s0 * P) := hP.cm (c := K.s0) (d := 1000) (by norm_num) (q3 hK.s0)
  have t2 : Up _ (8 * C.a02 * V) := hV.cm (c := Nat.mul 8 K.a02) (d := 1000) (by norm_num) (by exact_mod_cast mul_q (k := 8) (q3 hK.a02))
  have t3 : Up _ (4 * C.a11 * √(P * (2 * V + P / 4))) := (hP.mul hin).rt.cm (c := Nat.mul 4 K.a11) (d := 1000) (by norm_num) (by exact_mod_cast mul_q (k := 4) (q3 hK.a11))
  have t4 : Up _ (C.l0 * ((rk + rc * ε) * (1 / √(1 - rc ^ 2)))) := ((h3.add (h1.mul he)).mul (hX.isq hg)).cm (c := K.l0) (d := 1000) (by norm_num) (q3 hK.l0)
  have t5 : Up _ (4 * C.a01 * √(max rc' rk' * max rc' rk' + ((4 : ℕ) : ℝ) * (rH' * rH'))) :=
    ((hM.mul hM).add (hh2.nat 4)).rt.cm (c := Nat.mul 4 K.a01) (d := 1000) (by norm_num) (by exact_mod_cast mul_q (k := 4) (q3 hK.a01))
  have key := (((t1.add t2).add t3).add t4).add t5
  have e : sideCost C rc rH rk rc' rH' rk' = C.s0 * P + 8 * C.a02 * V + 4 * C.a11 * √(P * (2 * V + P / 4)) + C.l0 * ((rk + rc * ε) * (1 / √(1 - rc ^ 2))) +
      4 * C.a01 * √(max rc' rk' * max rc' rk' + ((4 : ℕ) : ℝ) * (rH' * rH')) := by
    have e1 : ε = rH ^ 2 / (1 - rc ^ 2) := by rw [sq rH]
    have e2 : P = 2 * (1 + rH ^ 2 / (1 - rc ^ 2)) := by rw [← e1]; norm_num [P]
    have e3 : V = rc' ^ 2 + rH' ^ 2 := by rw [sq rc', sq rH']
    rw [e2, e3, e1]
    unfold sideCost
    rw [mul_one_div, ← sq, ← sq]
    norm_num
  rw [e]
  unfold sC
  simp only [letN_eq]
  exact key

theorem lC_up (hK : K.Is C) {c P Q : ℕ} {rc rP rQ : ℝ} (h1 : Up c rc) (h2 : Up P rP) (h3 : Up Q rQ) : Up (lC K c P Q) (longCost C rc rP rQ) := by
  have hp2 := h2.mul h2
  have hn : Up (Nat.add (cmN (Nat.mul 36 (Nat.add K.g4 K.g2)) 100000 (mulN P P)) (cmN (Nat.mul 103 K.g2) 100000 Q)) (0.36 * (C.g4 + C.g2) * rP ^ 2 + 1.03 * C.g2 * rQ) := by
    have a1 : Up _ (0.36 * (C.g4 + C.g2) * (rP * rP)) := hp2.cm (c := Nat.mul 36 (Nat.add K.g4 K.g2)) (d := 100000) (by norm_num) (by
      have e : ((Nat.mul 36 (Nat.add K.g4 K.g2) : ℕ) : ℝ) = 36 * (K.g4 + K.g2) := by
        have : Nat.mul 36 (Nat.add K.g4 K.g2) = 36 * (K.g4 + K.g2) := rfl
        rw [this]; push_cast; ring
      rw [e, hK.g4, hK.g2]; push_cast; ring)
    have a2 : Up _ (1.03 * C.g2 * rQ) := h3.cm (c := Nat.mul 103 K.g2) (d := 100000) (by norm_num) (by
      have e : ((Nat.mul 103 K.g2 : ℕ) : ℝ) = 103 * K.g2 := by
        have : Nat.mul 103 K.g2 = 103 * K.g2 := rfl
        rw [this]; push_cast; ring
      rw [e, hK.g2]; push_cast; ring)
    rw [sq rP]
    exact a1.add a2
  unfold longCost
  set near : ℝ := 0.36 * (C.g4 + C.g2) * rP ^ 2 + 1.03 * C.g2 * rQ
  by_cases hg : Nat.ble 1 (cosq c) = true
  · have hg' : 1 ≤ cosq c := ble_iff.1 hg
    have hX := h1.cq hg'
    have hpos : 0 < 1 - rc ^ 2 := hX.pos hg'
    have he := hp2.div hX hg'
    have a1 : Up _ (C.g2 * (rP * rP / (1 - rc ^ 2))) := he.cm (c := K.g2) (d := 1000) (by norm_num) (q3 hK.g2)
    have a2 : Up _ (C.l0 * ((rQ + rc * (rP * rP / (1 - rc ^ 2))) * (1 / √(1 - rc ^ 2)))) := ((h3.add (h1.mul he)).mul (hX.isq hg')).cm (c := K.l0) (d := 1000) (by norm_num) (q3 hK.l0)
    have key := hn.min (a1.add a2)
    have e1 : lC K c P Q = minN (Nat.add (cmN (Nat.mul 36 (Nat.add K.g4 K.g2)) 100000 (mulN P P)) (cmN (Nat.mul 103 K.g2) 100000 Q))
        (Nat.add (cmN K.g2 1000 (divN (mulN P P) (cosq c))) (cmN K.l0 1000 (mulN (Nat.add Q (mulN c (divN (mulN P P) (cosq c)))) (isqN (cosq c))))) := by
      unfold lC
      simp only [letN_eq]
      rw [hg]
    rw [e1]
    simp only
    rw [if_pos (by nlinarith [h1.1])]
    have e2 : C.g2 * rP ^ 2 / (1 - rc ^ 2) + C.l0 * ((rQ + rc * rP ^ 2 / (1 - rc ^ 2)) / √(1 - rc ^ 2)) =
        C.g2 * (rP * rP / (1 - rc ^ 2)) + C.l0 * ((rQ + rc * (rP * rP / (1 - rc ^ 2))) * (1 / √(1 - rc ^ 2))) := by ring
    rw [e2]
    exact key
  · have e1 : lC K c P Q = Nat.add (cmN (Nat.mul 36 (Nat.add K.g4 K.g2)) 100000 (mulN P P)) (cmN (Nat.mul 103 K.g2) 100000 Q) := by
      unfold lC
      simp only [letN_eq]
      rw [Bool.not_eq_true] at hg
      rw [hg]
    rw [e1]
    simp only
    split_ifs with h
    · refine hn.le ?_ (min_le_left _ _)
      have hpos : 0 < 1 - rc ^ 2 := by nlinarith [h1.1]
      have g2 : 0 ≤ C.g2 := by rw [hK.g2]; positivity
      have l0 : 0 ≤ C.l0 := by rw [hK.l0]; positivity
      have r1 := h1.1
      have r3 := h3.1
      exact le_min hn.1 (by positivity)
    · exact hn

end

end E99Hoop.PairCert
