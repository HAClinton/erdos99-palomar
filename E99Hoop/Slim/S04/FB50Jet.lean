module

public import E99Hoop.Slim.S04.FB5

@[expose] public section

/-!
# A priori bounds one order further

Written by a script; don't edit by hand. The structure `Apri`, the integers and the proofs of
`E99Hoop/Sound/BoundsJet.lean` and `E99Hoop/Sound/BoundsBase.lean` with 8 for 7: `sinP` up to order 8, `polP` and the waves up to order 7. The constant
`c50` needs a bound of order 7.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds

namespace E99Hoop.Slim.S04.FB_.A8

noncomputable section

/-- `S j` will bound the derivatives of `sinP`, `P j` those of `polP`, for `π‖k‖ ≤ z`. -/
structure Apri (z : ℝ) (S P : ℕ → ℝ) : Prop where
  s0 : 1 ≤ S 0
  s1 : ∀ j < 8, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * z * S (j - i) ≤ S (j + 1)
  p1 : ∀ j < 8, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 ≤ 1 ∧
    3 * (∑ i ∈ Finset.range (j + 1 + 1), ((j + 1).choose i : ℝ) * 3 ^ i * S (j + 1 - i)) +
      ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) ≤ 3 * (j + 1) * x * P j ∧
    3 * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 3 ^ i * S (j - i)) +
      ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) ≤ y * P j

variable {w : WaveCoef} {z : ℝ} {S P : ℕ → ℝ}

theorem Apri.sin_cos (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j ≤ 8) :
    ∀ t : ℝ, |iteratedDeriv j (sinP w) t| ≤ S j ∧ |iteratedDeriv j (cosP w) t| ≤ S j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro t
    rcases j with _ | j
    · simp only [iteratedDeriv_zero]
      exact ⟨(Real.abs_sin_le_one _).trans h.s0, (Real.abs_cos_le_one _).trans h.s0⟩
    · have h1 : ∀ i ≤ j, |iteratedDeriv i (ph1 w) t| ≤ z := fun i _ => by
        rw [iter_ph1]
        exact (abs_ph1_le w _).trans hz
      rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_sinP, deriv_cosP]
      constructor
      · exact (abs_iter_mul_le (contDiff_ph1 w) (contDiff_cosP w) (fun _ => z) S j t h1 fun i hi =>
          (ih i (by omega) (by omega) t).2).trans (h.s1 j (by omega))
      · refine (abs_iter_mul_le (contDiff_ph1 w) (contDiff_sinP w).neg (fun _ => z) S j t h1 fun i hi => ?_).trans (h.s1 j (by omega))
        rw [iteratedDeriv_fun_neg, abs_neg]
        exact (ih i (by omega) (by omega) t).1

theorem Apri.pol (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j < 8) : ∀ t : ℝ, |iteratedDeriv j (polP w) t| ≤ P j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨t₀, h1, h2⟩ := exists_max ((contDiff_polP w (m := (⊤ : ℕ∞))).continuous_iteratedDeriv j (by exact_mod_cast le_top))
      (periodic_iter (periodic_polP w) j)
    rw [← iteratedDeriv_succ] at h2
    intro t
    refine (h1 t).trans ?_
    obtain ⟨x, y, hx, hy, hxy, hX, hY⟩ := h.p1 j hj
    have hR : ∀ n ≤ 8, |iteratedDeriv n (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀| ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 3 ^ i * S (n - i) := fun n hn =>
      abs_iter_mul_le (contDiff_cosN 3) (contDiff_sinP w) (fun i => 3 ^ i) S n t₀ (fun i _ => abs_iter_cosN 3 (by norm_num) i t₀)
        fun i hi => (h.sin_cos hz i (hi.trans hn) t₀).1
    have key : |Real.cos (3 * t₀)| ≥ x ∨ |Real.sin (3 * t₀)| ≥ y := by
      by_contra hcon
      push Not at hcon
      have a1 := mul_self_lt_mul_self (abs_nonneg _) hcon.1
      have a2 := mul_self_lt_mul_self (abs_nonneg _) hcon.2
      rw [abs_mul_abs_self] at a1 a2
      nlinarith [Real.sin_sq_add_cos_sq (3 * t₀)]
    have hD : ∀ i : ℕ, |iteratedDeriv i (fun t : ℝ => Real.sin (3 * t)) t₀| ≤ 3 ^ i := fun i => abs_iter_sinN 3 (by norm_num) i t₀
    rcases key with hc | hs
    · have e1 := polP_leibniz w (j + 1) t₀
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at e1
      simp only [Nat.sub_zero, zero_add, Nat.add_sub_cancel, h2, mul_zero, add_zero, Nat.choose_one_right] at e1
      have e2 : iteratedDeriv 1 (fun t : ℝ => Real.sin (3 * t)) t₀ = 3 * Real.cos (3 * t₀) := by
        rw [iter_sinN]
        simp only [pow_one, Nat.cast_one, one_mul, Real.sin_add_pi_div_two]
      rw [e2] at e1
      set Z₁ := ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * iteratedDeriv (i + 1 + 1) (fun t : ℝ => Real.sin (3 * t)) t₀ *
        iteratedDeriv (j + 1 - (i + 1 + 1)) (polP w) t₀ with hZ
      have hZ1 : |Z₁| ≤ ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) := by
        rw [hZ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) (Nat.cast_nonneg _)) (ih _ (by omega) (by omega) t₀) (abs_nonneg _) (by positivity)
      have e3 : ((j + 1 : ℕ) : ℝ) * (3 * Real.cos (3 * t₀)) * iteratedDeriv j (polP w) t₀ =
          3 * iteratedDeriv (j + 1) (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀ - Z₁ := by linarith
      have e4 : 3 * ((j : ℝ) + 1) * |Real.cos (3 * t₀)| * |iteratedDeriv j (polP w) t₀| ≤
          3 * (∑ i ∈ Finset.range (j + 1 + 1), ((j + 1).choose i : ℝ) * 3 ^ i * S (j + 1 - i)) +
            ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) := by
        have e5 := congrArg abs e3
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e5
        have e6 := abs_sub (3 * iteratedDeriv (j + 1) (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀) Z₁
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e6
        have e7 := hR (j + 1) (by omega)
        push_cast at e5
        linarith
      have e8 : 3 * ((j : ℝ) + 1) * x * |iteratedDeriv j (polP w) t₀| ≤ 3 * ((j : ℝ) + 1) * |Real.cos (3 * t₀)| * |iteratedDeriv j (polP w) t₀| := by
        gcongr
      exact le_of_mul_le_mul_left ((e8.trans e4).trans hX) (by positivity)
    · have e1 := polP_leibniz w j t₀
      rw [Finset.sum_range_succ'] at e1
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero] at e1
      set Z₁ := ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * iteratedDeriv (i + 1) (fun t : ℝ => Real.sin (3 * t)) t₀ *
        iteratedDeriv (j - (i + 1)) (polP w) t₀ with hZ
      have hZ1 : |Z₁| ≤ ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) := by
        rw [hZ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) (Nat.cast_nonneg _)) (ih _ (by omega) (by omega) t₀) (abs_nonneg _) (by positivity)
      have e3 : Real.sin (3 * t₀) * iteratedDeriv j (polP w) t₀ =
          3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀ - Z₁ := by linarith
      have e4 : |Real.sin (3 * t₀)| * |iteratedDeriv j (polP w) t₀| ≤ 3 * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 3 ^ i * S (j - i)) +
          ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) := by
        have e5 := congrArg abs e3
        rw [abs_mul] at e5
        have e6 := abs_sub (3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀) Z₁
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e6
        have e7 := hR j (by omega)
        linarith
      have e8 : y * |iteratedDeriv j (polP w) t₀| ≤ |Real.sin (3 * t₀)| * |iteratedDeriv j (polP w) t₀| := by gcongr
      exact le_of_mul_le_mul_left ((e8.trans e4).trans hY) hy

/-- **A priori bound of a derivative of the wave.** -/
theorem Apri.wave (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j < 8) (t : ℝ) :
    ‖iteratedDeriv j (wt w) t‖ ≤ ‖w.c‖ * P j + ∑ l ∈ Finset.range w.deg, (‖w.α l‖ + ‖w.β l‖) *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((6 * (l + 1) : ℕ) : ℝ) ^ i * S (j - i) := by
  rw [iter_W]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.pol hz j hj t) (norm_nonneg _)
  · have hS : ∀ i ≤ j, |iteratedDeriv i (sinP w) t| ≤ S i := fun i hi => (h.sin_cos hz i (by omega) t).1
    have h1 := abs_iter_mul_le (contDiff_cosN ((6 * (l + 1) : ℕ) : ℝ)) (contDiff_sinP w) (fun i => ((6 * (l + 1) : ℕ) : ℝ) ^ i) S j t
      (fun i _ => abs_iter_cosN _ (Nat.cast_nonneg _) i t) hS
    have h2 := abs_iter_mul_le (contDiff_sinN ((6 * (l + 1) : ℕ) : ℝ)) (contDiff_sinP w) (fun i => ((6 * (l + 1) : ℕ) : ℝ) ^ i) S j t
      (fun i _ => abs_iter_sinN _ (Nat.cast_nonneg _) i t) hS
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- `Apri` in integers: `S`, `P` in units of `2^-10`. -/
def AprOK (n : ℕ) (S P : ℕ → ℕ) : Prop :=
  1024 ≤ S 0 ∧ (∀ j < 8, ∑ i ∈ Finset.range (j + 1), j.choose i * Zn n * S (j - i) ≤ S (j + 1) * 2 ^ 24) ∧
  ∀ j < 8, (XYD j).2.2 * (3 * (∑ i ∈ Finset.range (j + 1 + 1), (j + 1).choose i * 3 ^ i * S (j + 1 - i)) +
      ∑ i ∈ Finset.range j, (j + 1).choose (i + 1 + 1) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1))) ≤ 3 * (j + 1) * (XYD j).1 * P j ∧
    (XYD j).2.2 * (3 * (∑ i ∈ Finset.range (j + 1), j.choose i * 3 ^ i * S (j - i)) +
      ∑ i ∈ Finset.range j, j.choose (i + 1) * 3 ^ (i + 1) * P (j - (i + 1))) ≤ (XYD j).2.1 * P j

instance (n : ℕ) (S P : ℕ → ℕ) : Decidable (AprOK n S P) := by unfold AprOK; infer_instance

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

/-- A priori bounds of `sinP`, orders 0 to 8, in units of `2^-10`. -/
def aprS (n : ℕ) : List ℕ :=
  match n with
  | 1 => [1024, 3715, 17192, 93034, 568732, 3844907, 28333093, 225184609, 1914679953]
  | 3 => [1024, 6434, 46860, 381717, 3409401, 32950212, 341278637, 3760472603, 43825826321]
  | 4 => [1024, 7430, 61336, 560247, 5568865, 59555110, 679474205, 8216572383, 104760766302]
  | 7 => [1024, 9829, 104165, 1198248, 14792531, 194362104, 2700790566, 39489247048, 605024410715]
  | 9 => [1024, 11144, 132422, 1694822, 23142746, 334778388, 5102086753, 81554031751, 1362212242206]
  | 12 => [1024, 12868, 174573, 2530026, 38872473, 629481070, 10693413451, 189836197314, 3510566976252]
  | _ => []

/-- A priori bounds of `polP`, orders 0 to 7, in units of `2^-10`. -/
def aprP (n : ℕ) : List ℕ :=
  match n with
  | 1 => [8484, 76355, 939849, 14845549, 291058327, 6879505050, 196242127068, 6517826759020]
  | 3 => [11883, 106945, 1426051, 23821605, 482033092, 11568536914, 332148903444, 11058708908771]
  | 4 => [13128, 118150, 1619095, 27672435, 568621676, 13767764891, 397065078308, 13246403794043]
  | 7 => [16127, 145140, 2117067, 38367630, 823899445, 20530590118, 602078969541, 20258987321422]
  | 9 => [17770, 163633, 2440466, 45634429, 1006132836, 25560650781, 759124023131, 25731433265895]
  | 12 => [19925, 200483, 3122304, 60037188, 1364245636, 36278794019, 1088363820564, 37313250818246]
  | _ => []

theorem apr_all : ∀ n ∈ ([1, 3, 4, 7, 9, 12] : List ℕ), AprOK n (fun j => (aprS n).getD j 0) (fun j => (aprP n).getD j 0) := by decide +kernel

/-- `‖w_r^(j)‖` is at most `apW r j` in units of `2^-30`. -/
def apW (r : IntWave) (j : ℕ) : ℕ :=
  nsq (r.c.1.natAbs ^ 2 + r.c.2.natAbs ^ 2) * (aprP (nn r)).getD j 0 +
    ∑ l ∈ Finset.range 3, (nsq ((r.α.getD l (0, 0)).1.natAbs ^ 2 + (r.α.getD l (0, 0)).2.natAbs ^ 2) +
      nsq ((r.β.getD l (0, 0)).1.natAbs ^ 2 + (r.β.getD l (0, 0)).2.natAbs ^ 2)) *
      ∑ i ∈ Finset.range (j + 1), j.choose i * (6 * (l + 1)) ^ i * (aprS (nn r)).getD (j - i) 0

theorem apW_ge {r : IntWave} (hr : RowOK r) (hn : RowN r) (j : ℕ) (hj : j < 8) (t : ℝ) :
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

theorem apW_sum (T : List IntWave) (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (i : ℕ) (ch : Bool) (j : ℕ) (hj : j < 8) (t : ℝ) :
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

theorem size5_all : ∀ n ∈ ([1, 3, 4, 7, 9, 12] : List ℕ), (aprP n).getD 5 0 ≤ 35430000 * 1024 := by decide

theorem size5 {r : IntWave} (hn : RowN r) (t : ℝ) : |Pd r.toCoef 5 t| ≤ ((35430000 : ℕ) : ℝ) := by
  refine ((apr_all _ hn).apri.pol (le_Zn r) 5 (by norm_num) t).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast size5_all _ hn

end

end E99Hoop.Slim.S04.FB_.A8
