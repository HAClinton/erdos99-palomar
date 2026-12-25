module

public import E99Hoop.Cert.CircKernel
public import E99Hoop.Cert.Pack

@[expose] public section

/-!
# Complex integers modulo `2^3600 + 1` (push PAIRCERT, task H)

* `Cx x z`: the natural number `x` stands for the complex integer `z = a + bi`: `x ≡ a + b·rX` modulo `rM`; sums, products, `mod`, negatives, shifts;
* `decR_sound`: from `decR R T = true` both parts of `z` are at most `T`, when they are known to be at most `rX/4`;
* `Ax x e ζ n`: `x` stands for a complex integer within `n/2^100` of `ζ`, after division by `2^e`; products of numbers of modulus `≤ 1`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 100000

namespace E99Hoop.PairCert.CT

noncomputable section

theorem rX_eq : rX = 2 ^ 1800 := rfl
theorem rM_eq' : rM = 2 ^ 3600 + 1 := rfl

attribute [local irreducible] rM rX rY

theorem rM_eq : rM = rX * rX + 1 := by rw [rM_eq', rX_eq, ← pow_add]
theorem rX_pos : 0 < rX := by rw [rX_eq]; exact Nat.pow_pos (by norm_num)
theorem rX_lt_rM : rX < rM := by
  rw [rM_eq]
  have := rX_pos
  nlinarith
theorem rY_eq : rY = rM - rX := by unfold rY; rfl

theorem meq {n a b : ℤ} (h : a = b) : a ≡ b [ZMOD n] := by rw [h]

/-- `x` stands for the complex integer `z`. -/
def Cx (x : ℕ) (z : ℂ) : Prop := ∃ a b : ℤ, (x : ℤ) ≡ a + b * (rX : ℤ) [ZMOD (rM : ℤ)] ∧ z = (a : ℂ) + (b : ℂ) * Complex.I

theorem sq_X : (rX : ℤ) * rX ≡ -1 [ZMOD (rM : ℤ)] := by
  rw [rM_eq]
  refine (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)
  push_cast
  ring

theorem Cx.nat (n : ℕ) : Cx n (n : ℂ) := ⟨n, 0, by simp, by simp⟩

theorem Cx.X : Cx rX Complex.I := ⟨0, 1, by simp, by simp⟩

theorem Cx.add {x y : ℕ} {z w : ℂ} (h : Cx x z) (k : Cx y w) : Cx (x + y) (z + w) := by
  obtain ⟨a, b, h1, rfl⟩ := h
  obtain ⟨c, d, h2, rfl⟩ := k
  refine ⟨a + c, b + d, ?_, by push_cast; ring⟩
  have := h1.add h2
  push_cast
  refine this.trans (meq ?_)
  ring

theorem Cx.mul {x y : ℕ} {z w : ℂ} (h : Cx x z) (k : Cx y w) : Cx (x * y) (z * w) := by
  obtain ⟨a, b, h1, rfl⟩ := h
  obtain ⟨c, d, h2, rfl⟩ := k
  refine ⟨a * c - b * d, a * d + b * c, ?_, ?_⟩
  · have h3 := h1.mul h2
    push_cast
    refine h3.trans ?_
    have h4 : (a + b * (rX : ℤ)) * (c + d * rX) = a * c + (a * d + b * c) * rX + b * d * (rX * rX) := by ring
    rw [h4]
    refine (Int.ModEq.add_left _ (sq_X.mul_left (b * d))).trans (meq ?_)
    ring
  · push_cast
    have := Complex.I_mul_I
    linear_combination (b * d : ℂ) * this

theorem Cx.mod {x : ℕ} {z : ℂ} (h : Cx x z) : Cx (x % rM) z := by
  obtain ⟨a, b, h1, rfl⟩ := h
  refine ⟨a, b, ?_, rfl⟩
  push_cast
  exact (Int.mod_modEq _ _).trans h1

theorem Cx.mm {x y : ℕ} {z w : ℂ} (h : Cx x z) (k : Cx y w) : Cx (mm x y) (z * w) := (h.mul k).mod

theorem mm_lt (x y : ℕ) : PairCert.mm x y < rM := Nat.mod_lt _ (by rw [rM_eq]; omega)

theorem Cx.neg {x : ℕ} {z : ℂ} (h : Cx x z) (hx : x ≤ rM) : Cx (rM - x) (-z) := by
  obtain ⟨a, b, h1, rfl⟩ := h
  refine ⟨-a, -b, ?_, by push_cast; ring⟩
  rw [Nat.cast_sub hx]
  have h2 : (rM : ℤ) - x ≡ 0 - (a + b * rX) [ZMOD (rM : ℤ)] := (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩ : (rM : ℤ) ≡ 0 [ZMOD (rM : ℤ)]).sub h1
  refine h2.trans (meq ?_)
  ring

theorem Cx.Y : Cx rY (-Complex.I) := by rw [rY_eq]; exact Cx.X.neg rX_lt_rM.le

theorem Cx.pow {x : ℕ} {z : ℂ} (h : Cx x z) (n : ℕ) : Cx (x ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using Cx.nat 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Cx.shl {x : ℕ} {z : ℂ} (h : Cx x z) (k : ℕ) : Cx (Nat.shiftLeft x k) (z * 2 ^ k) := by
  have h1 : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k
  rw [h1]
  have := h.mul (Cx.nat (2 ^ k))
  push_cast at this
  exact this

theorem Cx.congr {x : ℕ} {z w : ℂ} (h : Cx x z) (e : z = w) : Cx x w := e ▸ h

/-- The integers behind `decR_sound`. -/
theorem int_parts {X t a b y0 y1 k : ℤ} (hX : 0 < X) (ht : 0 ≤ t) (hT : 8 * t ≤ X) (h1 : 4 * |a| ≤ X) (h2 : 4 * |b| ≤ X) (k1 : y0 ≤ 2 * t) (k2 : y1 ≤ 2 * t)
    (k3 : 0 ≤ y0) (k4 : 0 ≤ y1) (hk : (X * X + 1) * k = (a + t + (b + t) * X) - (y0 + y1 * X)) : |a| ≤ t ∧ |b| ≤ t := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = a + t - y0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = b + t - y1 := ⟨_, rfl⟩
  have hpq : p + q * X = (X * X + 1) * k := by rw [hp, hq, hk]; ring
  have p1 : 2 * p ≤ X ∧ -X ≤ 2 * p := by
    have := le_abs_self a
    have := neg_abs_le a
    constructor <;> linarith
  have q1 : 2 * q ≤ X ∧ -X ≤ 2 * q := by
    have := le_abs_self b
    have := neg_abs_le b
    constructor <;> linarith
  have hX8 : 1 ≤ X := hX
  have hk0 : k = 0 := by
    have u1 : 2 * (q * X) ≤ X * X := by nlinarith
    have u2 : -(X * X) ≤ 2 * (q * X) := by nlinarith
    have u3 : X ≤ X * X := by nlinarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  rw [hk0, mul_zero] at hpq
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  have hp0 : p = 0 := by rw [hq0, zero_mul, add_zero] at hpq; exact hpq
  constructor <;> (rw [abs_le]; constructor <;> linarith)

theorem andB_true {a b : Bool} (h : andB a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [andB]

theorem decR_eq (R T : ℕ) : decR R T = andB (Nat.ble ((R + T * (rX + 1)) % rM % rX) (2 * T)) (Nat.ble ((R + T * (rX + 1)) % rM / rX) (2 * T)) := rfl

/-- **Reading the two parts.** -/
theorem decR_sound {R T : ℕ} {z : ℂ} (h : Cx R z) (hT : 8 * T ≤ rX) (h1 : 4 * |z.re| ≤ rX) (h2 : 4 * |z.im| ≤ rX) (hd : decR R T = true) :
    |z.re| ≤ T ∧ |z.im| ≤ T := by
  obtain ⟨a, b, hab, rfl⟩ := h
  have e1 : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  have e2 : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  rw [e1] at h1 ⊢
  rw [e2] at h2 ⊢
  have h1' : 4 * |a| ≤ (rX : ℤ) := by exact_mod_cast h1
  have h2' : 4 * |b| ≤ (rX : ℤ) := by exact_mod_cast h2
  rw [decR_eq] at hd
  obtain ⟨d1, d2⟩ := andB_true hd
  have hd1 := Nat.le_of_ble_eq_true d1
  have hd2 := Nat.le_of_ble_eq_true d2
  have hy2 : (((R + T * (rX + 1)) % rM : ℕ) : ℤ) ≡ (a + T) + (b + T) * rX [ZMOD (rM : ℤ)] := by
    push_cast
    refine (Int.mod_modEq _ _).trans ((hab.add_right _).trans (meq ?_))
    ring
  generalize (R + T * (rX + 1)) % rM = y at *
  have hdm : (y : ℤ) = ((y % rX : ℕ) : ℤ) + ((y / rX : ℕ) : ℤ) * rX := by
    have := Nat.mod_add_div y rX
    rw [mul_comm] at this
    exact_mod_cast this.symm
  rw [hdm] at hy2
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hy2
  have hM : (rM : ℤ) = rX * rX + 1 := by exact_mod_cast rM_eq
  rw [hM] at hk
  have := int_parts (X := rX) (t := T) (a := a) (b := b) (by exact_mod_cast rX_pos) (Int.natCast_nonneg _) (by exact_mod_cast hT) h1' h2' (by exact_mod_cast hd1)
    (by exact_mod_cast hd2) (Int.natCast_nonneg _) (Int.natCast_nonneg _) hk.symm
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/- ### Approximation -/

/-- The unit of the errors. -/
def u100 : ℝ := 1 / 2 ^ 100
theorem u100_pos : 0 < u100 := by unfold u100; positivity

/-- `x`, divided by `2^e`, is within `n/2^100` of `ζ`. -/
def Ax (x e : ℕ) (ζ : ℂ) (n : ℕ) : Prop := ∃ z : ℂ, Cx x z ∧ ‖z / 2 ^ e - ζ‖ ≤ n * u100

theorem Ax.mono {x e n m : ℕ} {ζ : ℂ} (h : Ax x e ζ n) (hn : n ≤ m) : Ax x e ζ m := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, h1, h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) u100_pos.le)⟩

theorem Ax.congr {x e n : ℕ} {ζ η : ℂ} (h : Ax x e ζ n) (he : ζ = η) : Ax x e η n := he ▸ h

theorem Ax.mul {x y e f n m : ℕ} {ζ η : ℂ} (h : Ax x e ζ n) (k : Ax y f η m) (hζ : ‖ζ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hn : n ≤ 2 ^ 50) (hm : m ≤ 2 ^ 50) :
    Ax (x * y) (e + f) (ζ * η) (n + m + 1) := by
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨w, k1, k2⟩ := k
  refine ⟨z * w, h1.mul k1, ?_⟩
  have e1 : z * w / 2 ^ (e + f) - ζ * η = (z / 2 ^ e - ζ) * (w / 2 ^ f - η) + (z / 2 ^ e - ζ) * η + ζ * (w / 2 ^ f - η) := by
    rw [pow_add]
    field_simp
    ring
  rw [e1]
  generalize z / 2 ^ e - ζ = a at *
  generalize w / 2 ^ f - η = b at *
  have hu := u100_pos
  have t1 : ‖a * b‖ ≤ (n * u100) * (m * u100) := by rw [norm_mul]; exact mul_le_mul h2 k2 (norm_nonneg _) (by positivity)
  have t2 : ‖a * η‖ ≤ n * u100 := by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hη).trans h2
  have t3 : ‖ζ * b‖ ≤ m * u100 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hζ).trans k2
  have t4 : (n : ℝ) * m * u100 ≤ 1 := by
    have h3 : (n : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hn
    have h4 : (m : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hm
    calc (n : ℝ) * m * u100 ≤ 2 ^ 50 * 2 ^ 50 * u100 := by gcongr
      _ = 1 := by unfold u100; norm_num
  have t5 : (n * u100) * (m * u100) ≤ u100 := by
    calc (n * u100) * (m * u100) = (n * m * u100) * u100 := by ring
      _ ≤ 1 * u100 := mul_le_mul_of_nonneg_right t4 hu.le
      _ = u100 := one_mul _
  push_cast
  calc _ ≤ ‖a * b‖ + ‖a * η‖ + ‖ζ * b‖ := norm_add₃_le
    _ ≤ _ := by linarith

theorem Ax.mod {x e n : ℕ} {ζ : ℂ} (h : Ax x e ζ n) : Ax (x % rM) e ζ n := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, h1.mod, h2⟩

theorem Ax.mm {x y e f n m : ℕ} {ζ η : ℂ} (h : Ax x e ζ n) (k : Ax y f η m) (hζ : ‖ζ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hn : n ≤ 2 ^ 50) (hm : m ≤ 2 ^ 50) :
    Ax (mm x y) (e + f) (ζ * η) (n + m + 1) := (h.mul k hζ hη hn hm).mod

theorem Ax.shl {x e n : ℕ} {ζ : ℂ} (h : Ax x e ζ n) (k : ℕ) : Ax (Nat.shiftLeft x k) (e + k) ζ n := by
  obtain ⟨z, h1, h2⟩ := h
  refine ⟨z * 2 ^ k, h1.shl k, ?_⟩
  rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)]
  exact h2

theorem Ax.one (e : ℕ) : Ax (2 ^ e) e 1 0 := by
  refine ⟨((2 ^ e : ℕ) : ℂ), Cx.nat _, ?_⟩
  push_cast
  rw [div_self (pow_ne_zero _ two_ne_zero)]
  simp

end

end E99Hoop.PairCert.CT
