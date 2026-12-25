module

public import E99Hoop.Cert.RealsArc

@[expose] public section

/-!
# The soundness of `realOK` (push PAIRCERT, task F)

`rhoOK_sound`, `turnN_sound`: the error of the cubic; `margin_sound`: the threshold; `realsSound`: everything together.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/- ### Division -/

theorem div_succ_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h : a < (a / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
  exact_mod_cast h.le

/- ### The constants of the cubic -/

/-- `C.d4 (p/2)` -/
def d4P (C : StepConst) (p : ℝ) : ℝ :=
  C.c40 + p * (4 * C.c31 + 6 * C.c21 + 4 * C.c11 + C.c01) + p ^ 2 * (6 * C.c22 + 12 * C.c12 + 7 * C.c02) + p ^ 3 * (4 * C.c13 + 6 * C.c03) + p ^ 4 * C.c04

theorem d4_eq (C : StepConst) (r : ℝ) : C.d4 r = d4P C (2 * r) := by unfold StepConst.d4 d4P; ring

theorem d4P_mono {C : StepConst} {cn : KConst} (h : cn.Is C) {p q : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) : d4P C p ≤ d4P C q := by
  have a31 : 0 ≤ C.c31 := by rw [h.h31]; positivity
  have a22 : 0 ≤ C.c22 := by rw [h.h22]; positivity
  have a21 : 0 ≤ C.c21 := by rw [h.h21]; positivity
  have a13 : 0 ≤ C.c13 := by rw [h.h13]; positivity
  have a12 : 0 ≤ C.c12 := by rw [h.h12]; positivity
  have a11 : 0 ≤ C.c11 := by rw [h.h11]; positivity
  have a04 : 0 ≤ C.c04 := by rw [h.h04]; positivity
  have a03 : 0 ≤ C.c03 := by rw [h.h03]; positivity
  have a02 : 0 ≤ C.c02 := by rw [h.h02]; positivity
  have a01 : 0 ≤ C.c01 := by rw [h.h01]; positivity
  unfold d4P
  gcongr

theorem d4N_cast {C : StepConst} {cn : KConst} (h : cn.Is C) (r : ℕ) : ((d4N cn r : ℕ) : ℝ) = 1000 * 2 ^ 80 * d4P C ((r : ℝ) / 2 ^ 20) := by
  have e : d4N cn r = cn.k40 * 2 ^ 80 + ((4 * cn.k31 + 6 * cn.k21 + (4 * cn.k11 + cn.k01)) * (r * 2 ^ 60) +
      ((6 * cn.k22 + 12 * cn.k12 + 7 * cn.k02) * (r ^ 2 * 2 ^ 40) + ((4 * cn.k13 + 6 * cn.k03) * (r ^ 3 * 2 ^ 20) + cn.k04 * r ^ 4))) := rfl
  rw [e]
  unfold d4P
  rw [h.h40, h.h31, h.h22, h.h21, h.h13, h.h12, h.h11, h.h04, h.h03, h.h02, h.h01]
  push_cast
  ring

/- ### `rho` -/

theorem rho_real {s t p : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (h1 : 1 / s ^ 2 ≤ t) (h2 : t ≤ p ^ 2) (h3 : 3 * (t - 1) ≤ (p ^ 2 - t) ^ 2) (hp : 0 ≤ p) :
    2 * √((1 / (2 * s)) ^ 2 + √3 / 2 * √((1 / (2 * s)) ^ 2 - 1 / 4)) ≤ p := by
  set τ : ℝ := 1 / s ^ 2 with hτ
  have hτ1 : 1 ≤ τ := by
    rw [hτ, le_div_iff₀ (by positivity)]
    nlinarith
  have e1 : (1 / (2 * s)) ^ 2 = τ / 4 := by rw [hτ]; field_simp; norm_num
  have e2 : √(τ / 4 - 1 / 4) = √(τ - 1) / 2 := by
    rw [show τ / 4 - 1 / 4 = (τ - 1) / 2 ^ 2 by ring, Real.sqrt_div (by linarith), Real.sqrt_sq (by norm_num)]
  have e3 : √3 * √(τ - 1) ≤ p ^ 2 - t := by
    rw [← Real.sqrt_mul (by norm_num)]
    calc √(3 * (τ - 1)) ≤ √((p ^ 2 - t) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = p ^ 2 - t := Real.sqrt_sq (by linarith)
  rw [e1, e2]
  have h5 : √(τ / 4 + √3 / 2 * (√(τ - 1) / 2)) ≤ p / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

theorem rhoOK_sound {sa rho : ℕ} {α : ℝ} (hα : 1 / 2 ≤ Real.sin α) (ha : |(sa : ℝ) * uu - Real.sin α| ≤ 512 * uu) (h : rhoOK sa rho = true) :
    2 * √(circR α ^ 2 + √3 / 2 * √(circR α ^ 2 - 1 / 4)) ≤ (rho : ℝ) / 2 ^ 20 := by
  have hu := uu_pos
  have a2 := lower ha (by linarith)
  clear ha
  unfold rhoOK at h
  rw [andB_iff, andB_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : 1025 ≤ sa := ble_iff.1 h1
  have hx1 : 1 ≤ sa - 1024 := by omega
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = sa - 1024 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 480 / (sa - 1024) ^ 2 + 1 := ⟨2 ^ 480 / (sa - 1024) ^ 2 + 1, Eq.refl _⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = rho ^ 2 * 2 ^ 120 := ⟨_, rfl⟩
  have h2' : T ≤ Q := by rw [hT, hQ]; exact ble_iff.1 h2
  have h3' : 3 * (T - 2 ^ 160) * 2 ^ 160 ≤ (Q - T) ^ 2 := by rw [hT, hQ]; exact ble_iff.1 h3
  clear h1 h2 h3 h1'
  rw [← hx] at hT hx1 a2
  clear hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hq : (Q : ℝ) * uu = ((rho : ℝ) / 2 ^ 20) ^ 2 := by
    rw [hQ]
    unfold uu
    push_cast
    ring
  have ht : 1 / ((x : ℝ) * uu) ^ 2 ≤ (T : ℝ) * uu := by
    have h4 := div_succ_le (2 ^ 480) (x ^ 2) (by positivity)
    rw [← hT] at h4
    have e : 1 / ((x : ℝ) * uu) ^ 2 = ((2 ^ 480 : ℕ) : ℝ) / ((x ^ 2 : ℕ) : ℝ) * uu := by
      have h5 := uu_mul
      rw [show (480 : ℕ) = 160 * 3 by norm_num, pow_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
      have h6 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h6]
      generalize (2 : ℝ) ^ 160 = q at h5 ⊢
      have h7 : q = 1 / uu := by field_simp; linarith
      rw [h7]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h4 hu.le
  clear hT hQ
  have g1 : (T : ℝ) * uu ≤ Q * uu := mul_le_mul_of_nonneg_right (by exact_mod_cast h2') hu.le
  have g2 : 3 * ((T : ℝ) * uu - 1) ≤ (Q * uu - T * uu) ^ 2 := by
    have h4 : 3 * ((T - 2 ^ 160 : ℕ) : ℝ) * 2 ^ 160 ≤ ((Q - T : ℕ) : ℝ) ^ 2 := by exact_mod_cast h3'
    clear h3'
    rw [Nat.cast_sub h2'] at h4
    have h5 : (T : ℝ) - 2 ^ 160 ≤ ((T - 2 ^ 160 : ℕ) : ℝ) := by
      rw [sub_cast, Nat.cast_pow]
      exact le_max_left _ _
    have h6 := uu_mul
    generalize ((T - 2 ^ 160 : ℕ) : ℝ) = z at h4 h5
    generalize (2 : ℝ) ^ 160 = q at h4 h5 h6
    have hq0 : 0 < q := by
      by_contra hn
      nlinarith
    have h7 : 3 * ((T : ℝ) - q) * q ≤ (Q - T) ^ 2 := le_trans (by nlinarith) h4
    calc 3 * ((T : ℝ) * uu - 1) = 3 * (T * uu * (uu * q) - (uu * q) * (uu * q)) := by rw [h6]; ring
      _ = 3 * ((T : ℝ) - q) * q * (uu * uu) := by ring
      _ ≤ (Q - T) ^ 2 * (uu * uu) := mul_le_mul_of_nonneg_right h7 (mul_pos hu hu).le
      _ = _ := by ring
  clear h3' h2'
  rw [hq] at g1 g2
  have hxu : 0 < (x : ℝ) * uu := mul_pos hx0 hu
  have hs0 : 0 < Real.sin α := by linarith
  have g3 : 1 / Real.sin α ^ 2 ≤ (T : ℝ) * uu :=
    (one_div_le_one_div_of_le (pow_pos hxu 2) (pow_le_pow_left₀ hxu.le a2 2)).trans ht
  exact rho_real hs0 (Real.sin_le_one α) g3 g1 g2 (div_nonneg (Nat.cast_nonneg _) (by norm_num))

/- ### The error of the cubic -/

theorem pi4 : (2 * π) ^ 4 ≤ 155854546 / 100000 := by
  have h : 2 * π ≤ 2 * 3.14159265358979323847 := by linarith [Real.pi_lt_d20]
  exact (pow_le_pow_left₀ (by positivity) h 4).trans (by norm_num)

theorem turnN_sound {C : StepConst} {cn : KConst} (hc : cn.Is C) {n rho : ℕ} {R : ℝ} (hn : 0 < n)
    (hr : 2 * √(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4)) ≤ (rho : ℝ) / 2 ^ 20) : turnErr C R n ≤ (turnN cn n rho : ℝ) * uu := by
  have hu := uu_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have k1 : C.d4 (1 / 2) = d4P C (((1048576 : ℕ) : ℝ) / 2 ^ 20) := by rw [d4_eq]; congr 1; norm_num
  have k2 : C.d4 (√(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4))) ≤ d4P C ((rho : ℝ) / 2 ^ 20) := by
    rw [d4_eq]
    exact d4P_mono hc (by positivity) hr
  have k3 : 0 ≤ d4P C (((1048576 : ℕ) : ℝ) / 2 ^ 20) := by
    have h := d4N_cast hc 1048576
    have h1 : (0 : ℝ) ≤ ((d4N cn 1048576 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [h] at h1
    exact nonneg_of_mul_nonneg_right h1 (by norm_num)
  have k4 : 0 ≤ d4P C ((rho : ℝ) / 2 ^ 20) := by
    have h := d4N_cast hc rho
    have h1 : (0 : ℝ) ≤ ((d4N cn rho : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [h] at h1
    exact nonneg_of_mul_nonneg_right h1 (by norm_num)
  have e : turnN cn n rho = 1402690914 * 2 ^ 80 * (d4N cn 1048576 + d4N cn rho) / (12800000000 * n ^ 4) + 1 := rfl
  have h1 := div_succ_le (1402690914 * 2 ^ 80 * (d4N cn 1048576 + d4N cn rho)) (12800000000 * n ^ 4) (by positivity)
  rw [← e] at h1
  clear e
  rw [Nat.cast_mul, Nat.cast_add, d4N_cast hc, d4N_cast hc] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hu.le)
  clear h1
  unfold turnErr StepConst.d4tot
  rw [k1]
  generalize d4P C (((1048576 : ℕ) : ℝ) / 2 ^ 20) = a at *
  generalize d4P C ((rho : ℝ) / 2 ^ 20) = b at *
  generalize C.d4 (√(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4))) = b' at *
  have e2 : ((1402690914 * 2 ^ 80 : ℕ) : ℝ) * (1000 * 2 ^ 80 * a + 1000 * 2 ^ 80 * b) / ((12800000000 * n ^ 4 : ℕ) : ℝ) * uu =
      3 / 128 * (155854546 / 100000 / (n : ℝ) ^ 4) * (3 * (a + b)) := by
    unfold uu
    push_cast
    field_simp
    ring
  rw [e2, div_pow]
  have h2 : (2 * π) ^ 4 / (n : ℝ) ^ 4 ≤ 155854546 / 100000 / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right pi4 (by positivity)
  have h3 : 0 ≤ (2 * π) ^ 4 / (n : ℝ) ^ 4 := by positivity
  calc 3 / 128 * ((2 * π) ^ 4 / (n : ℝ) ^ 4) * (3 * (a + b')) ≤ 3 / 128 * ((2 * π) ^ 4 / (n : ℝ) ^ 4) * (3 * (a + b)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/- ### The threshold -/

theorem sqrt3_quarter : √3 / 4 ≤ 632848772800556705361020698487109424874094202164 * uu := by
  have h : √3 ≤ 4 * (632848772800556705361020698487109424874094202164 / 2 ^ 160) := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  unfold uu
  linarith

theorem units60 (m : ℕ) : ((m * 2 ^ 100 : ℕ) : ℝ) * uu = (m : ℝ) / 2 ^ 60 := by
  unfold uu
  push_cast
  ring

/-- The product of the three sines, rounded down. -/
theorem prod_low {x₁ x₂ x₃ y : ℕ} {s₁ s₂ s₃ a : ℝ} (h1 : (x₁ : ℝ) * uu ≤ s₁) (h2 : (x₂ : ℝ) * uu ≤ s₂) (h3 : (x₃ : ℝ) * uu ≤ s₃) (ha : 0 < a) (hy : a ≤ (y : ℝ) * uu) :
    ((x₁ * x₂ * x₃ / (2 * y ^ 2) : ℕ) : ℝ) * uu ≤ s₁ * s₂ * s₃ / (2 * a ^ 2) := by
  have hu := uu_pos
  have p1 : 0 ≤ (x₁ : ℝ) * uu := by positivity
  have p2 : 0 ≤ (x₂ : ℝ) * uu := by positivity
  have p3 : 0 ≤ (x₃ : ℝ) * uu := by positivity
  have hy0 : 0 < (y : ℝ) := by
    by_contra hn
    nlinarith
  have k1 : ((x₁ * x₂ * x₃ / (2 * y ^ 2) : ℕ) : ℝ) ≤ (x₁ : ℝ) * x₂ * x₃ / (2 * y ^ 2) := by
    have := @Nat.cast_div_le ℝ _ _ _ (x₁ * x₂ * x₃) (2 * y ^ 2)
    push_cast at this
    exact this
  calc _ ≤ (x₁ : ℝ) * x₂ * x₃ / (2 * y ^ 2) * uu := mul_le_mul_of_nonneg_right k1 hu.le
    _ = (x₁ * uu) * (x₂ * uu) * (x₃ * uu) / (2 * (y * uu) ^ 2) := by field_simp
    _ ≤ s₁ * s₂ * s₃ / (2 * a ^ 2) := by
        apply div_le_div₀
        · exact mul_nonneg (mul_nonneg (p1.trans h1) (p2.trans h2)) (p3.trans h3)
        · exact mul_le_mul (mul_le_mul h1 h2 p2 (p1.trans h1)) h3 p3 (mul_nonneg (p1.trans h1) (p2.trans h2))
        · positivity
        · have := pow_le_pow_left₀ ha.le hy 2
          linarith

theorem margin_real {t S e m L : ℕ} {E p : ℝ} (hS : 0 < S) (h : t * 2 ^ 160 / S + 1 + e + m * 2 ^ 100 ≤ 16 * 2 ^ 160 + L) (hE : E ≤ (e : ℝ) * uu) (hL : (L : ℝ) * uu ≤ p) :
    (t : ℝ) / S + E + (m : ℝ) / 2 ^ 60 ≤ 16 + p := by
  have hu := uu_pos
  have h1 := div_succ_le (t * 2 ^ 160) S hS
  have h2 : ((t * 2 ^ 160 / S + 1 : ℕ) : ℝ) + e + ((m * 2 ^ 100 : ℕ) : ℝ) ≤ 16 * 2 ^ 160 + L := by exact_mod_cast h
  clear h
  have h3 := mul_le_mul_of_nonneg_right h1 hu.le
  have h4 := mul_le_mul_of_nonneg_right h2 hu.le
  have h5 : ((t * 2 ^ 160 : ℕ) : ℝ) / S * uu = t / S := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc (t : ℝ) * ((2 : ℕ) : ℝ) ^ 160 / S * uu = t / S * (uu * 2 ^ 160) := by push_cast; ring
      _ = _ := by rw [uu_mul, mul_one]
  have h6 := units60 m
  have h7 : (16 * 2 ^ 160 + (L : ℝ)) * uu = 16 * (uu * 2 ^ 160) + L * uu := by ring
  rw [h7, uu_mul, add_mul, add_mul, h6] at h4
  rw [h5] at h3
  linarith

/- ### A shape -/

theorem ang_unit : π / 6 = ang 1048576 := by unfold ang; norm_num
theorem ang_add (a b : ℕ) : ang (a + b) = ang a + ang b := by unfold ang; push_cast; ring

theorem fine_eq (P : Par) (x : ℕ) : fine P x = π / 6 * ((x : ℝ) / 2 ^ (20 + P.ff)) := rfl

theorem shapeR_sound {P : Par} {C : StepConst} {cn : KConst} {rest rho a sa m : ℕ} {offs : List Off} {s : Shape} (hP : P.Good) (hC : cn.Is C) (hff : P.ff ≤ 42) (haN : a ≤ 1048576)
    (hoff : 0 < offs.length) (hα : 1 / 2 ≤ Real.sin (π / 6 + ang a)) (hsa : |(sa : ℝ) * uu - Real.sin (π / 6 + ang a)| ≤ 512 * uu) (hrho : rhoOK sa rho = true)
    (h : shapeR (tabAt (20 + P.ff)) (20 + P.ff) (2 ^ P.sx * P.tt ^ 2) (2 ^ (P.sx + 5) * P.tt ^ 2) a sa
      (turnN cn (P.c * P.nc) rho + rest * 2 ^ 100 + 632848772800556705361020698487109424874094202164) offs.length s m = true) : RealGood P C rest a offs s m := by
  have hpi := Real.pi_pos
  unfold shapeR at h
  rw [andB_iff, andB_iff, andB_iff, andB_iff, andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨h1, ⟨h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩ := h
  have h1' : 3 * a + s.b1 + s.b2 ≤ 3145728 := ble_iff.1 h1
  have h2' : s.e2 + 1 ≤ offs.length := ble_iff.1 h2
  have h3' : s.e3 + 1 ≤ offs.length := ble_iff.1 h3
  have h4' : s.t ≤ 2 ^ (P.sx + 5) * P.tt ^ 2 := ble_iff.1 h4
  clear h1 h2 h3 h4
  have e1 : π / 6 + ang a + ang s.b1 = ang (1048576 + a + s.b1) := by rw [ang_add, ang_add, ← ang_unit]
  have e2 : π / 6 + ang a + ang s.b2 = ang (1048576 + a + s.b2) := by rw [ang_add, ang_add, ← ang_unit]
  have e3 : π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2) = ang (4194304 - (2 * a + s.b1 + s.b2)) := by
    unfold ang
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hang0 : ∀ x : ℕ, 0 ≤ ang x := fun x => by unfold ang; positivity
  have hangle : AngleShape (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) := by
    refine ⟨by linarith [hang0 a], by linarith [hang0 s.b1], by linarith [hang0 s.b2], ?_, by ring⟩
    have e : π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2) - (π / 6 + ang a) = π / 6 * ((3145728 - (3 * a + s.b1 + s.b2 : ℝ)) / 2 ^ 20) := by
      unfold ang
      ring
    have : (3 * a + s.b1 + s.b2 : ℝ) ≤ 3145728 := by exact_mod_cast h1'
    have h9 : 0 ≤ π / 6 * ((3145728 - (3 * a + s.b1 + s.b2 : ℝ)) / 2 ^ 20) := mul_nonneg (by linarith) (div_nonneg (by linarith) (by norm_num))
    linarith
  obtain ⟨-, -, -, -, -, b1, b2, b3⟩ := hangle.basic
  have c1 : |(sinU (1048576 + a + s.b1) : ℝ) * uu - Real.sin (π / 6 + ang a + ang s.b1)| ≤ 512 * uu := by rw [e1]; exact sinU_err (by omega)
  have c2 : |(sinU (1048576 + a + s.b2) : ℝ) * uu - Real.sin (π / 6 + ang a + ang s.b2)| ≤ 512 * uu := by rw [e2]; exact sinU_err (by omega)
  have c3 : |(sinU (4194304 - (2 * a + s.b1 + s.b2)) : ℝ) * uu - Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2))| ≤ 512 * uu := by
    rw [e3]; exact sinU_err (by omega)
  clear e1 e2 e3
  have hJ : 20 + P.ff ≤ 62 := by omega
  obtain ⟨d1, a1⟩ := arcOK_sound hJ hα hsa (by linarith) c1 h5
  obtain ⟨d2, a2⟩ := arcOK_sound hJ hα hsa (by linarith) c2 h6
  obtain ⟨d3, a3⟩ := arcOK_sound hJ hα hsa (by linarith) c3 h7
  clear h5 h6 h7
  have hn : 0 < P.c * P.nc := Nat.mul_pos (by have := hP.c_lo; omega) hP.nc_pos
  have htt : 0 < P.tt := by have := hP.tt_lo; omega
  have hSpos : 0 < 2 ^ P.sx * P.tt ^ 2 := by positivity
  have l1 := lower c1 (by linarith)
  have l2 := lower c2 (by linarith)
  have l3 := lower c3 (by linarith)
  have la := upper hsa
  have pl := prod_low l1 l2 l3 (by linarith) la
  have tr := turnN_sound hC hn (rhoOK_sound hα hsa hrho)
  have hE : turnErr C (circR (π / 6 + ang a)) (P.c * P.nc) + (rest : ℝ) / 2 ^ 60 + √3 / 4 ≤
      ((turnN cn (P.c * P.nc) rho + rest * 2 ^ 100 + 632848772800556705361020698487109424874094202164 : ℕ) : ℝ) * uu := by
    rw [Nat.cast_add, Nat.cast_add, add_mul, add_mul, units60]
    exact add_le_add (add_le_add tr le_rfl) (by exact_mod_cast sqrt3_quarter)
  have mr := margin_real hSpos (ble_iff.1 h8) hE pl
  clear h8 hE pl tr l1 l2 l3 la
  refine ⟨⟨h1', by omega, by omega, by omega, by omega, by omega, hoff⟩, ?_, hangle, a1, a2, a3, ?_⟩
  · refine h4'.trans (le_of_eq ?_)
    unfold Par.k0
    ring
  · have hS' : (0 : ℝ) < 2 ^ P.sx * (P.tt : ℝ) ^ 2 := by exact_mod_cast hSpos
    have f1 : ((s.t : ℝ) - P.k0) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) = (s.t : ℝ) / ((2 ^ P.sx * P.tt ^ 2 : ℕ) : ℝ) - 16 := by
      unfold Par.k0
      push_cast
      rw [sub_div]
      congr 1
      rw [div_eq_iff hS'.ne']
      ring
    have f2 : excess (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) =
        Real.sin (π / 6 + ang a + ang s.b1) * Real.sin (π / 6 + ang a + ang s.b2) * Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) /
          (2 * Real.sin (π / 6 + ang a) ^ 2) - √3 / 4 := by
      unfold excess circR
      have : Real.sin (π / 6 + ang a) ≠ 0 := by linarith
      field_simp
    rw [f1, f2, show P.n = P.c * P.nc from rfl]
    linarith

theorem shapesR_sound {f : Shape → ℕ → Bool} {Q : Shape → ℕ → Prop} (hQ : ∀ s m, f s m = true → Q s m) :
    ∀ (l : List Shape) (ms : List ℕ), shapesR f l ms = true → List.Forall₂ Q l ms
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => absurd (show false = true from h) Bool.false_ne_true
  | _ :: _, [], h => absurd (show false = true from h) Bool.false_ne_true
  | s :: l, m :: ms, h => by
    have h' : andB (f s m) (shapesR f l ms) = true := h
    rw [andB_iff] at h'
    exact List.Forall₂.cons (hQ s m h'.1) (shapesR_sound hQ l ms h'.2)

/-- **The second kernel function is right.** -/
theorem realsSound : RealsSound := by
  intro P C cn rest rho g ms hP hC h
  have hpi := Real.pi_pos
  unfold realOK at h
  rw [andB_iff, andB_iff, andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
  have h1' : P.ff ≤ 42 := ble_iff.1 h1
  have h2' : g.a ≤ 1048576 := ble_iff.1 h2
  have h3' : 1 ≤ lenL g.offs := ble_iff.1 h3
  rw [lenL_eq] at h3' h6
  clear h1 h2 h3
  have e1 : π / 6 + ang g.a = ang (1048576 + g.a) := by rw [ang_add, ← ang_unit]
  have hsa : |((csU (1048576 + g.a)).s : ℝ) * uu - Real.sin (π / 6 + ang g.a)| ≤ 512 * uu := by
    rw [e1]
    exact (parts_of_norm (csU_err (by omega))).2
  have hα : 1 / 2 ≤ Real.sin (π / 6 + ang g.a) := by
    have h7 : 0 ≤ ang g.a := by unfold ang; positivity
    have h8 : ang g.a ≤ π / 6 := by
      have : (g.a : ℝ) / 2 ^ 20 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h9 : (g.a : ℝ) ≤ 1048576 := by exact_mod_cast h2'
        norm_num
        linarith
      unfold ang
      nlinarith
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  refine ⟨h3', fun o ho => ?_, ?_⟩
  · exact offOK_sound hα hsa (allL_mem _ _ h5 o ho)
  · exact shapesR_sound (fun s m hs => shapeR_sound hP hC h1' h2' h3' hα hsa h4 hs) _ _ h6

end

end E99Hoop.PairCert
