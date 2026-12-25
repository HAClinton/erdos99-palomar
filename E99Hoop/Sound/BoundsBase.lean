module

public import E99Hoop.Sound.BoundsGrid

@[expose] public section

/-!
# `StepBounds` from what the kernel checks (push HSOUND, helper BOUNDS)

* `wN i ch r`: the weight of a line in units of `2^-24`, `(π‖k‖)^i`, divided by `b_|p| b_|q|` when `ch` (the changed table);
* `aprS`, `aprP`: a priori bounds (units `2^-10`) of the derivatives of `sinP`, `polP` for the six values of `p² - pq + q²` in the tables;
  `apr_all`: they satisfy `Apri`; `apW`: the bound of one wave;
* **`stepBounds_of_check`**: sixteen keys, a chain of nodes and the finite checks give `StepBounds`. Orders 4, 3 with weights 0, 1 rest on
  the a priori bounds of orders 6, 5; the other fourteen on those two and on each other.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.Bounds

noncomputable section

/- ### Weights -/

/-- `p² - pq + q²` -/
def nn (r : IntWave) : ℕ := (r.p * r.p - r.p * r.q + r.q * r.q).toNat

/-- An upper bound of `π√(4n/3)` in units of `2^-24`. -/
def Zn (n : ℕ) : ℕ := nsq (31415927 ^ 2 * (4 * n) * 2 ^ 48 / (3 * 10 ^ 14) + 1)

/-- `Σ s_j s_(j+n)` -/
def KI (n : ℕ) : ℕ :=
  match n with
  | 0 => 22501250
  | 1 => 22446435
  | 2 => 22287166
  | 3 => 22029001
  | _ => 21678028

theorem kerB_KI {n : ℕ} (hn : n ≤ 4) : kerB n = (KI n : ℝ) / (KI 0 : ℝ) := by
  have h : ∀ n ≤ 4, ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum = (KI n : ℤ) := by decide +kernel
  have h0 := h 0 (by norm_num)
  rw [kerB_eq n _ _ (h n hn) h0]
  push_cast
  rfl

/-- The weight of a line. -/
def gw (i : ℕ) (ch : Bool) (r : IntWave) : ℝ := (π * ‖r.toCoef.k‖) ^ i / (if ch then kerB r.p.natAbs * kerB r.q.natAbs else 1)

/-- The weight in units of `2^-24`, rounded up. -/
def wN (i : ℕ) (ch : Bool) (r : IntWave) : ℕ :=
  if ch then Zn (nn r) ^ i * 2 ^ 24 * (KI 0 * KI 0) / (2 ^ (24 * i) * (KI r.p.natAbs * KI r.q.natAbs)) + 1
  else Zn (nn r) ^ i * 2 ^ 24 / 2 ^ (24 * i) + 1

theorem nn_cast (r : IntWave) : ((nn r : ℕ) : ℝ) = ((r.p * r.p - r.p * r.q + r.q * r.q : ℤ) : ℝ) := by
  have h : 0 ≤ r.p * r.p - r.p * r.q + r.q * r.q := by nlinarith [sq_nonneg (r.p - r.q), sq_nonneg r.p, sq_nonneg r.q, sq_nonneg (r.p + r.q)]
  have h2 : ((nn r : ℕ) : ℤ) = r.p * r.p - r.p * r.q + r.q * r.q := Int.toNat_of_nonneg h
  exact_mod_cast h2

theorem le_Zn (r : IntWave) : π * ‖r.toCoef.k‖ ≤ (Zn (nn r) : ℝ) / 2 ^ 24 := by
  have h1 := norm_k_sq r.toCoef
  have h2 : ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) := (nn_cast r).symm
  rw [h2] at h1
  have h3 := nsq_sq (31415927 ^ 2 * (4 * nn r) * 2 ^ 48 / (3 * 10 ^ 14) + 1)
  have h4 : ((31415927 ^ 2 * (4 * nn r) * 2 ^ 48 : ℕ) : ℝ) ≤ ((31415927 ^ 2 * (4 * nn r) * 2 ^ 48 / (3 * 10 ^ 14) + 1 : ℕ) : ℝ) * (3 * 10 ^ 14) := by
    have := Nat.lt_div_mul_add (a := 31415927 ^ 2 * (4 * nn r) * 2 ^ 48) (b := 3 * 10 ^ 14) (by norm_num)
    have h5 : 31415927 ^ 2 * (4 * nn r) * 2 ^ 48 ≤ (31415927 ^ 2 * (4 * nn r) * 2 ^ 48 / (3 * 10 ^ 14) + 1) * (3 * 10 ^ 14) := by linarith
    exact_mod_cast h5
  rw [← Zn] at h3
  rw [le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ h3
  generalize ((31415927 ^ 2 * (4 * nn r) * 2 ^ 48 / (3 * 10 ^ 14) + 1 : ℕ) : ℝ) = X at *
  have h6 : π ^ 2 ≤ (31415927 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le (by have := Real.pi_lt_d20; norm_num at this ⊢; linarith) 2
  have h7 : (0 : ℝ) ≤ nn r := Nat.cast_nonneg _
  push_cast at h4
  rw [mul_pow, mul_pow, h1]
  have h8 : π ^ 2 * (4 * (nn r : ℝ) / 3) * (2 ^ 24) ^ 2 ≤ (31415927 / 10 ^ 7) ^ 2 * (4 * (nn r : ℝ) / 3) * (2 ^ 24) ^ 2 := by gcongr
  refine h8.trans ?_
  have h9 : (31415927 / 10 ^ 7) ^ 2 * (4 * (nn r : ℝ) / 3) * (2 ^ 24) ^ 2 * (3 * 10 ^ 14) = 31415927 ^ 2 * (4 * (nn r : ℝ)) * 2 ^ 48 := by ring
  refine le_of_mul_le_mul_right (a := (3 * 10 ^ 14 : ℝ)) ?_ (by norm_num)
  rw [h9]
  norm_num at h4 ⊢
  linarith

theorem gw_nonneg {r : IntWave} (hr : RowOK r) (i : ℕ) (ch : Bool) : 0 ≤ gw i ch r := by
  have h1 := (kerB_mem hr.2.1).1
  have h2 := (kerB_mem hr.2.2.1).1
  have h3 := Real.pi_pos
  unfold gw
  cases ch <;> simp <;> positivity

theorem div_cast_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := Nat.lt_div_mul_add (a := a) (b := b) hb
  have h5 : a ≤ (a / b + 1) * b := by linarith
  exact_mod_cast h5

theorem KI_pos (n : ℕ) : 0 < KI n := by
  unfold KI
  split <;> norm_num

theorem gw_le {r : IntWave} (hr : RowOK r) (i : ℕ) (ch : Bool) : gw i ch r * 2 ^ 24 ≤ (wN i ch r : ℝ) := by
  have h0 : 0 ≤ π * ‖r.toCoef.k‖ := by have := Real.pi_pos; positivity
  have h1 : (π * ‖r.toCoef.k‖) ^ i ≤ ((Zn (nn r) : ℝ) / 2 ^ 24) ^ i := pow_le_pow_left₀ h0 (le_Zn r) i
  cases ch
  · refine le_trans ?_ (div_cast_le _ _ (by positivity))
    simp only [gw, Bool.false_eq_true, if_false, div_one]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
    push_cast
    rw [div_pow, ← pow_mul]
    ring
  · have k0 : (0 : ℝ) < KI 0 := by exact_mod_cast KI_pos 0
    have k1 : (0 : ℝ) < KI r.p.natAbs := by exact_mod_cast KI_pos _
    have k2 : (0 : ℝ) < KI r.q.natAbs := by exact_mod_cast KI_pos _
    refine le_trans ?_ (div_cast_le _ _ (Nat.mul_pos (by positivity) (Nat.mul_pos (KI_pos _) (KI_pos _))))
    simp only [gw, if_true]
    rw [kerB_KI hr.2.1, kerB_KI hr.2.2.1]
    have h2 : (π * ‖r.toCoef.k‖) ^ i / ((KI r.p.natAbs : ℝ) / KI 0 * ((KI r.q.natAbs : ℝ) / KI 0)) * 2 ^ 24 ≤
        ((Zn (nn r) : ℝ) / 2 ^ 24) ^ i / ((KI r.p.natAbs : ℝ) / KI 0 * ((KI r.q.natAbs : ℝ) / KI 0)) * 2 ^ 24 := by gcongr
    refine h2.trans (le_of_eq ?_)
    push_cast
    rw [div_pow, ← pow_mul]
    field_simp
    norm_num

/- ### A priori -/

/-- The rational points `(X/D, Y/D)` of the unit disc that decide between the two bounds of `Apri`. -/
def XYD (j : ℕ) : ℕ × ℕ × ℕ :=
  match j with
  | 0 => (4, 3, 5)
  | 1 => (4, 3, 5)
  | 2 => (20, 21, 29)
  | 3 => (3, 4, 5)
  | 4 => (28, 45, 53)
  | _ => (8, 15, 17)

/-- `Apri` in integers: `S`, `P` in units of `2^-10`. -/
def AprOK (n : ℕ) (S P : ℕ → ℕ) : Prop :=
  1024 ≤ S 0 ∧ (∀ j < 7, ∑ i ∈ Finset.range (j + 1), j.choose i * Zn n * S (j - i) ≤ S (j + 1) * 2 ^ 24) ∧
  ∀ j < 7, (XYD j).2.2 * (3 * (∑ i ∈ Finset.range (j + 1 + 1), (j + 1).choose i * 3 ^ i * S (j + 1 - i)) +
      ∑ i ∈ Finset.range j, (j + 1).choose (i + 1 + 1) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1))) ≤ 3 * (j + 1) * (XYD j).1 * P j ∧
    (XYD j).2.2 * (3 * (∑ i ∈ Finset.range (j + 1), j.choose i * 3 ^ i * S (j - i)) +
      ∑ i ∈ Finset.range j, j.choose (i + 1) * 3 ^ (i + 1) * P (j - (i + 1))) ≤ (XYD j).2.1 * P j

instance (n : ℕ) (S P : ℕ → ℕ) : Decidable (AprOK n S P) := by unfold AprOK; infer_instance

theorem XYD_ok (j : ℕ) : 0 < (XYD j).1 ∧ 0 < (XYD j).2.1 ∧ 0 < (XYD j).2.2 ∧ (XYD j).1 ^ 2 + (XYD j).2.1 ^ 2 ≤ (XYD j).2.2 ^ 2 := by
  unfold XYD
  split <;> norm_num

theorem AprOK.apri {n : ℕ} {S P : ℕ → ℕ} (h : AprOK n S P) :
    Apri ((Zn n : ℝ) / 2 ^ 24) (fun j => (S j : ℝ) / 1024) (fun j => (P j : ℝ) / 1024) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [le_div_iff₀ (by norm_num), one_mul]
    exact_mod_cast h0
  · have h3 : ((∑ i ∈ Finset.range (j + 1), j.choose i * Zn n * S (j - i) : ℕ) : ℝ) ≤ ((S (j + 1) * 2 ^ 24 : ℕ) : ℝ) := by exact_mod_cast h1 j hj
    push_cast at h3
    have e : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((Zn n : ℝ) / 2 ^ 24) * ((S (j - i) : ℝ) / 1024) =
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Zn n : ℝ) * (S (j - i) : ℝ)) / (2 ^ 24 * 1024) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    ring
  · obtain ⟨hX, hY, hD, hXY⟩ := XYD_ok j
    obtain ⟨h3, h4⟩ := h2 j hj
    generalize (XYD j).1 = X at *
    generalize (XYD j).2.1 = Y at *
    generalize (XYD j).2.2 = D at *
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    refine ⟨(X : ℝ) / D, (Y : ℝ) / D, by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      exact_mod_cast hXY
    · have h5 : ((D * (3 * (∑ i ∈ Finset.range (j + 1 + 1), (j + 1).choose i * 3 ^ i * S (j + 1 - i)) +
          ∑ i ∈ Finset.range j, (j + 1).choose (i + 1 + 1) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1))) : ℕ) : ℝ) ≤
          ((3 * (j + 1) * X * P j : ℕ) : ℝ) := by exact_mod_cast h3
      have e : ∀ i : ℕ, j + 1 - (i + 1 + 1) = j - (i + 1) := fun i => by omega
      push_cast at h5
      simp only [e]
      simp only [mul_div_assoc', ← Finset.sum_div, ← add_div]
      rw [show 3 * ((j : ℝ) + 1) * X / D * (P j : ℝ) / 1024 = (3 * ((j : ℝ) + 1) * X * P j) / D / 1024 by ring]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [le_div_iff₀ hD', mul_comm]
      exact h5
    · have h5 : ((D * (3 * (∑ i ∈ Finset.range (j + 1), j.choose i * 3 ^ i * S (j - i)) +
          ∑ i ∈ Finset.range j, j.choose (i + 1) * 3 ^ (i + 1) * P (j - (i + 1))) : ℕ) : ℝ) ≤ ((Y * P j : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at h5
      simp only [mul_div_assoc', ← Finset.sum_div, ← add_div]
      rw [show (Y : ℝ) / D * (P j : ℝ) / 1024 = (Y * P j : ℝ) / D / 1024 by ring]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [le_div_iff₀ hD', mul_comm]
      exact h5

/-- A priori bounds of `sinP`, orders 0 to 7, in units of `2^-10`; written by `hsound/bounds/gen_lean.py`. -/
def aprS (n : ℕ) : List ℕ :=
  match n with
  | 1 => [1024, 3715, 17192, 93034, 568732, 3844907, 28333093, 225184609]
  | 3 => [1024, 6434, 46860, 381717, 3409401, 32950212, 341278637, 3760472603]
  | 4 => [1024, 7430, 61336, 560247, 5568865, 59555110, 679474205, 8216572383]
  | 7 => [1024, 9829, 104165, 1198248, 14792531, 194362104, 2700790566, 39489247048]
  | 9 => [1024, 11144, 132422, 1694822, 23142746, 334778388, 5102086753, 81554031751]
  | 12 => [1024, 12868, 174573, 2530026, 38872473, 629481070, 10693413451, 189836197314]
  | _ => []

/-- A priori bounds of `polP`, orders 0 to 6, in units of `2^-10`; written by `hsound/bounds/gen_lean.py`. -/
def aprP (n : ℕ) : List ℕ :=
  match n with
  | 1 => [8484, 76355, 939849, 14845549, 291058327, 6879505050, 196242127068]
  | 3 => [11883, 106945, 1426051, 23821605, 482033092, 11568536914, 332148903444]
  | 4 => [13128, 118150, 1619095, 27672435, 568621676, 13767764891, 397065078308]
  | 7 => [16127, 145140, 2117067, 38367630, 823899445, 20530590118, 602078969541]
  | 9 => [17770, 163633, 2440466, 45634429, 1006132836, 25560650781, 759124023131]
  | 12 => [19925, 200483, 3122304, 60037188, 1364245636, 36278794019, 1088363820564]
  | _ => []

theorem apr_all : ∀ n ∈ ([1, 3, 4, 7, 9, 12] : List ℕ), AprOK n (fun j => (aprS n).getD j 0) (fun j => (aprP n).getD j 0) := by decide +kernel

/-- `‖w_r^(j)‖` is at most `apW r j` in units of `2^-30`. -/
def apW (r : IntWave) (j : ℕ) : ℕ :=
  nsq (r.c.1.natAbs ^ 2 + r.c.2.natAbs ^ 2) * (aprP (nn r)).getD j 0 +
    ∑ l ∈ Finset.range 3, (nsq ((r.α.getD l (0, 0)).1.natAbs ^ 2 + (r.α.getD l (0, 0)).2.natAbs ^ 2) +
      nsq ((r.β.getD l (0, 0)).1.natAbs ^ 2 + (r.β.getD l (0, 0)).2.natAbs ^ 2)) *
      ∑ i ∈ Finset.range (j + 1), j.choose i * (6 * (l + 1)) ^ i * (aprS (nn r)).getD (j - i) 0

theorem norm_coef20 (x : ℤ × ℤ) : ‖coef20 x‖ * 2 ^ 20 ≤ (nsq (x.1.natAbs ^ 2 + x.2.natAbs ^ 2) : ℝ) := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) (nsq_sq _)
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
  have h : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  push_cast
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, sq_abs, sq_abs]
  simp only [coef20]
  ring

/-- What is asked of a line beyond `RowOK`. -/
def RowN (r : IntWave) : Prop := nn r ∈ ([1, 3, 4, 7, 9, 12] : List ℕ)

instance (r : IntWave) : Decidable (RowN r) := by unfold RowN; infer_instance

theorem apW_ge {r : IntWave} (hr : RowOK r) (hn : RowN r) (j : ℕ) (hj : j < 7) (t : ℝ) :
    ‖iteratedDeriv j (wt r.toCoef) t‖ * 2 ^ 30 ≤ (apW r j : ℝ) := by
  have h := (apr_all _ hn).apri.wave (le_Zn r) j hj t
  have hd : r.toCoef.deg = 3 := hr.1
  rw [hd] at h
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 30)
  refine h1.trans ?_
  rw [add_mul, Finset.sum_mul, apW]
  push_cast
  refine add_le_add ?_ (Finset.sum_le_sum fun l _ => ?_)
  · have h2 := mul_le_mul_of_nonneg_right (norm_coef20 r.c) (Nat.cast_nonneg ((aprP (nn r)).getD j 0) : (0 : ℝ) ≤ _)
    refine le_trans (le_of_eq ?_) h2
    rw [show r.toCoef.c = coef20 r.c from rfl]
    ring
  · have h2 := add_le_add (norm_coef20 (r.α.getD l (0, 0))) (norm_coef20 (r.β.getD l (0, 0)))
    have h3 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (6 * ((l : ℝ) + 1)) ^ i * (((aprS (nn r)).getD (j - i) 0 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    refine le_trans (le_of_eq ?_) h4
    rw [show r.toCoef.α l = coef20 (r.α.getD l (0, 0)) from rfl, show r.toCoef.β l = coef20 (r.β.getD l (0, 0)) from rfl]
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring

theorem apW_sum (T : List IntWave) (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (i : ℕ) (ch : Bool) (j : ℕ) (hj : j < 7) (t : ℝ) :
    wsum (gw i ch) T j t * 2 ^ 54 ≤ (((T.map fun r => wN i ch r * apW r j).sum : ℕ) : ℝ) := by
  induction T with
  | nil => simp [wsum]
  | cons r T ih =>
    have h1 := ih fun r' h => hT r' (by simp [h])
    obtain ⟨h2, h3⟩ := hT r (by simp)
    have h4 := mul_le_mul (gw_le h2 i ch) (apW_ge h2 h3 j hj t) (by positivity) (Nat.cast_nonneg _)
    rw [wsum_cons, List.map_cons, List.sum_cons]
    push_cast at h1 ⊢
    nlinarith

theorem polSize_all : ∀ n ∈ ([1, 3, 4, 7, 9, 12] : List ℕ), (aprP n).getD 0 0 ≤ 20 * 1024 ∧ (aprP n).getD 1 0 ≤ 196 * 1024 ∧
    (aprP n).getD 2 0 ≤ 3050 * 1024 ∧ (aprP n).getD 3 0 ≤ 58640 * 1024 ∧ (aprP n).getD 4 0 ≤ 1332300 * 1024 := by decide

theorem polSize {r : IntWave} (hn : RowN r) (t : ℝ) : PolSize r.toCoef t := by
  have h := (apr_all _ hn).apri
  obtain ⟨h0, h1, h2, h3, h4⟩ := polSize_all _ hn
  have key : ∀ j < 7, ∀ B : ℕ, (aprP (nn r)).getD j 0 ≤ B * 1024 → |Pd r.toCoef j t| ≤ (B : ℝ) := by
    intro j hj B hB
    refine (h.pol (le_Zn r) j hj t).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast hB
  exact ⟨key 0 (by norm_num) _ h0, key 1 (by norm_num) _ h1, key 2 (by norm_num) _ h2, key 3 (by norm_num) _ h3, key 4 (by norm_num) _ h4⟩

/- ### The two sums of `StepBounds` -/

theorem derivSum_eq_wsum (T : List IntWave) (j i : ℕ) (t : ℝ) : derivSum (T.map IntWave.toCoef) j i t = wsum (gw i false) T j t := by
  rw [derivSum_eq, wsum, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp [gw]

theorem derivSum_changed_eq_wsum (T : List IntWave) (hT : ∀ r ∈ T, RowOK r) (j i : ℕ) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map changed) j i t = wsum (gw i true) T j t := by
  rw [derivSum_eq, wsum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  have h1 := (kerB_mem (hT r hr).2.1).1
  have h2 := (kerB_mem (hT r hr).2.2.1).1
  have h3 : 0 < kerB r.p.natAbs * kerB r.q.natAbs := mul_pos h1 h2
  simp only [Function.comp_apply, k_changed, iteratedDeriv_wt_changed, gw, if_true]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show r.toCoef.p = r.p from rfl, show r.toCoef.q = r.q from rfl, abs_of_pos h3]
  ring

/-- One key says: order `j`, weights `i`, `ch`; the bound of order `j + 2` is `m`, the constant `c`. -/
def KeyOK (T : List IntWave) (κ : Key) (j i : ℕ) (ch : Bool) (m c : ℝ) : Prop :=
  κ.j = j ∧ κ.W = T.map (wN i ch) ∧ m * 2 ^ 21 ≤ (κ.M : ℝ) ∧ (κ.C : ℝ) ≤ c * 2 ^ 64

/-- **`StepBounds` from the checks of the kernel.** -/
theorem stepBounds_of_check {T : List IntWave} {C : StepConst} {ns : List (ℤ × ℕ)} (hns : spans ns) (hT : ∀ r ∈ T, RowOK r ∧ RowN r)
    {a20 a10 a11 a02 a01 c40 c31 c22 c21 c13 c12 c11 c04 c03 c02 c01 : Key}
    (hok : ∀ n ∈ ns, nodeOK T [a20, a10, a11, a02, a01, c40, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01] n = true)
    (M60 M51 : ℕ) (h60 : (T.map fun r => wN 0 true r * apW r 6).sum ≤ M60 * 2 ^ 54) (h51 : (T.map fun r => wN 1 true r * apW r 5).sum ≤ M51 * 2 ^ 54)
    (k40 : KeyOK T c40 4 0 true M60 C.c40) (k31 : KeyOK T c31 3 1 true M51 C.c31)
    (k22 : KeyOK T c22 2 2 true (158 * C.c40) C.c22) (k21 : KeyOK T c21 2 1 true (13 * C.c40) C.c21)
    (k13 : KeyOK T c13 1 3 true (158 * C.c31) C.c13) (k12 : KeyOK T c12 1 2 true (13 * C.c31) C.c12) (k11 : KeyOK T c11 1 1 true C.c31 C.c11)
    (k04 : KeyOK T c04 0 4 true (158 * C.c22) C.c04) (k03 : KeyOK T c03 0 3 true (13 * C.c22) C.c03) (k02 : KeyOK T c02 0 2 true C.c22 C.c02)
    (k01 : KeyOK T c01 0 1 true C.c21 C.c01)
    (l20 : KeyOK T a20 2 0 false C.c40 C.a20) (l10 : KeyOK T a10 1 0 false (C.c31 * (10 / 36)) C.a10) (l11 : KeyOK T a11 1 1 false C.c31 C.a11)
    (l02 : KeyOK T a02 0 2 false C.c22 C.a02) (l01 : KeyOK T a01 0 1 false C.c21 C.a01) :
    StepBounds (T.map IntWave.toCoef) C := by
  have hT1 : ∀ r ∈ T, RowOK r := fun r hr => (hT r hr).1
  -- one key
  have key : ∀ {κ : Key} {j i : ℕ} {ch : Bool} {m c : ℝ}, κ ∈ [a20, a10, a11, a02, a01, c40, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01] →
      KeyOK T κ j i ch m c → j ≤ 4 → (∀ t : ℝ, wsum (gw i ch) T (j + 2) t ≤ m) → ∀ t : ℝ, wsum (gw i ch) T j t ≤ c := by
    intro κ j i ch m c hκ hk hj hm t
    obtain ⟨rfl, h2, h3, h4⟩ := hk
    have h5 := grid hns hok hT1 (fun r hr t => polSize (hT r hr).2 t) (fun r hr => gw_nonneg (hT1 r hr) i ch) (wN i ch)
      (fun r hr => gw_le (hT1 r hr) i ch) hκ hj h2 h3 hm t
    exact le_of_mul_le_mul_right (h5.trans h4) (by positivity)
  -- comparison of weights
  have z13 : ∀ r ∈ T, π * ‖r.toCoef.k‖ ≤ 12567 / 1000 ∧ 36 / 10 ≤ π * ‖r.toCoef.k‖ := by
    intro r hr
    have h1 := norm_k_sq r.toCoef
    rw [show ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) from (nn_cast r).symm] at h1
    have h2 : 1 ≤ nn r ∧ nn r ≤ 12 := by
      have := (hT r hr).2
      simp only [RowN, List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    have h3 : (1 : ℝ) ≤ nn r := by exact_mod_cast h2.1
    have h4 : ((nn r : ℕ) : ℝ) ≤ 12 := by exact_mod_cast h2.2
    have h5 := Real.pi_lt_d4
    have h6 := Real.pi_gt_d4
    have h7 := norm_nonneg r.toCoef.k
    have h8 : ‖r.toCoef.k‖ ≤ 4 := le_of_sq_le_sq (by rw [h1]; linarith) (by norm_num)
    have h9 : 1154 / 1000 ≤ ‖r.toCoef.k‖ := le_of_sq_le_sq (by rw [h1]; linarith) h7
    constructor
    · norm_num at h5
      nlinarith
    · norm_num at h6
      nlinarith
  have up1 : ∀ (i : ℕ) (r : IntWave), r ∈ T → gw (i + 1) true r ≤ 12567 / 1000 * gw i true r := by
    intro i r hr
    have h1 := gw_nonneg (hT1 r hr) i true
    have h2 : gw (i + 1) true r = π * ‖r.toCoef.k‖ * gw i true r := by simp only [gw, pow_succ]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (z13 r hr).1 h1
  have up2 : ∀ (i : ℕ) (r : IntWave), r ∈ T → gw (i + 2) true r ≤ 158 * gw i true r := by
    intro i r hr
    have h1 := gw_nonneg (hT1 r hr) i true
    have h2 := up1 (i + 1) r hr
    have h3 := up1 i r hr
    linarith
  have dn : ∀ (i : ℕ) (r : IntWave), r ∈ T → gw i false r ≤ 1 * gw i true r := by
    intro i r hr
    obtain ⟨a1, a2⟩ := kerB_mem (hT1 r hr).2.1
    obtain ⟨b1, b2⟩ := kerB_mem (hT1 r hr).2.2.1
    have h1 := gw_nonneg (hT1 r hr) i false
    simp only [gw, Bool.false_eq_true, if_false, if_true, div_one, one_mul] at h1 ⊢
    exact le_div_self h1 (mul_pos a1 b1) (mul_le_one₀ a2 b1.le b2)
  have dn1 : ∀ r : IntWave, r ∈ T → gw 0 false r ≤ 10 / 36 * gw 1 true r := by
    intro r hr
    have h1 := dn 0 r hr
    have h2 : gw 1 true r = π * ‖r.toCoef.k‖ * gw 0 true r := by simp only [gw]; ring
    have h3 := mul_le_mul_of_nonneg_right (z13 r hr).2 (gw_nonneg (hT1 r hr) 0 true)
    rw [h2]
    linarith
  -- the changed table
  have q40 := key (by simp) k40 (by norm_num) fun t => by
    have h1 : wsum (gw 0 true) T 6 t * 2 ^ 54 ≤ (M60 : ℝ) * 2 ^ 54 := (apW_sum T hT 0 true 6 (by norm_num) t).trans (by exact_mod_cast h60)
    exact le_of_mul_le_mul_right h1 (by positivity)
  have q31 := key (by simp) k31 (by norm_num) fun t => by
    have h1 : wsum (gw 1 true) T 5 t * 2 ^ 54 ≤ (M51 : ℝ) * 2 ^ 54 := (apW_sum T hT 1 true 5 (by norm_num) t).trans (by exact_mod_cast h51)
    exact le_of_mul_le_mul_right h1 (by positivity)
  have n40 : 0 ≤ C.c40 := le_trans (List.sum_nonneg fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (gw_nonneg (hT1 r hr) 0 true) (norm_nonneg _)) (q40 0)
  have n31 : 0 ≤ C.c31 := le_trans (List.sum_nonneg fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (gw_nonneg (hT1 r hr) 1 true) (norm_nonneg _)) (q31 0)
  have q22 := key (by simp) k22 (by norm_num) fun t => (wsum_le_wsum 158 (up2 0) 4 t).trans (by linarith [q40 t])
  have q21 := key (by simp) k21 (by norm_num) fun t => (wsum_le_wsum _ (up1 0) 4 t).trans (by linarith [q40 t])
  have n22 : 0 ≤ C.c22 := le_trans (List.sum_nonneg fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (gw_nonneg (hT1 r hr) 2 true) (norm_nonneg _)) (q22 0)
  have q13 := key (by simp) k13 (by norm_num) fun t => (wsum_le_wsum 158 (up2 1) 3 t).trans (by linarith [q31 t])
  have q12 := key (by simp) k12 (by norm_num) fun t => (wsum_le_wsum _ (up1 1) 3 t).trans (by linarith [q31 t])
  have q11 := key (by simp) k11 (by norm_num) q31
  have q04 := key (by simp) k04 (by norm_num) fun t => (wsum_le_wsum 158 (up2 2) 2 t).trans (by linarith [q22 t])
  have q03 := key (by simp) k03 (by norm_num) fun t => (wsum_le_wsum _ (up1 2) 2 t).trans (by linarith [q22 t])
  have q02 := key (by simp) k02 (by norm_num) q22
  have q01 := key (by simp) k01 (by norm_num) q21
  -- the table itself
  have p20 := key (by simp) l20 (by norm_num) fun t => (wsum_le_wsum 1 (dn 0) 4 t).trans (by linarith [q40 t])
  have p10 := key (by simp) l10 (by norm_num) fun t => (wsum_le_wsum _ dn1 3 t).trans (by linarith [q31 t])
  have p11 := key (by simp) l11 (by norm_num) fun t => (wsum_le_wsum 1 (dn 1) 3 t).trans (by linarith [q31 t])
  have p02 := key (by simp) l02 (by norm_num) fun t => (wsum_le_wsum 1 (dn 2) 2 t).trans (by linarith [q22 t])
  have p01 := key (by simp) l01 (by norm_num) fun t => (wsum_le_wsum 1 (dn 1) 2 t).trans (by linarith [q21 t])
  have e := derivSum_eq_wsum T
  have e' := derivSum_changed_eq_wsum T hT1
  exact ⟨fun t => (e 2 0 t).trans_le (p20 t), fun t => (e 1 0 t).trans_le (p10 t), fun t => (e 1 1 t).trans_le (p11 t),
    fun t => (e 0 2 t).trans_le (p02 t), fun t => (e 0 1 t).trans_le (p01 t), fun t => (e' 4 0 t).trans_le (q40 t),
    fun t => (e' 3 1 t).trans_le (q31 t), fun t => (e' 2 2 t).trans_le (q22 t), fun t => (e' 2 1 t).trans_le (q21 t),
    fun t => (e' 1 3 t).trans_le (q13 t), fun t => (e' 1 2 t).trans_le (q12 t), fun t => (e' 1 1 t).trans_le (q11 t),
    fun t => (e' 0 4 t).trans_le (q04 t), fun t => (e' 0 3 t).trans_le (q03 t), fun t => (e' 0 2 t).trans_le (q02 t),
    fun t => (e' 0 1 t).trans_le (q01 t)⟩

end

end E99Hoop.Sound.Bounds
