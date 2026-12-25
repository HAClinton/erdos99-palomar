module

public import E99Hoop.Sound.BoundsEval
public import E99Hoop.Sound.Paths

@[expose] public section

/-!
# Fixed-point numbers and their errors (push HSOUND, helper BOUNDS)

`Ap x X r A`: the integer `X` stands for the real `x` in units of `2^-80`, error at most `r` units, and `|x| ≤ A`. The rules for sums, integer
multiples, products (`mu`), quotients (`dv`); `expI_ap`: the Taylor sum for `cos y`, `sin y`, `|y| ≤ 39/10`.
-/

set_option autoImplicit false

open Real

namespace E99Hoop.Sound.Bounds

noncomputable section

/-- `|x·2^80 - X| ≤ r`, `|x| ≤ A`. -/
structure Ap (x : ℝ) (X : ℤ) (r A : ℕ) : Prop where
  err : |x * 2 ^ 80 - (X : ℝ)| ≤ (r : ℝ)
  mag : |x| ≤ (A : ℝ)

namespace Ap

variable {x y : ℝ} {X Y : ℤ} {r s A B : ℕ}

theorem weaken (h : Ap x X r A) (r' : ℕ) (hr : r ≤ r') {A' : ℕ} (hA : |x| ≤ (A' : ℝ)) : Ap x X r' A' :=
  ⟨h.err.trans (by exact_mod_cast hr), hA⟩

theorem weaken' (h : Ap x X r A) (r' A' : ℕ) (hr : r ≤ r') (hA : A ≤ A') : Ap x X r' A' :=
  ⟨h.err.trans (by exact_mod_cast hr), h.mag.trans (by exact_mod_cast hA)⟩

theorem congr (h : Ap x X r A) (hxy : x = y) : Ap y X r A := hxy ▸ h

theorem add (h : Ap x X r A) (k : Ap y Y s B) : Ap (x + y) (X + Y) (r + s) (A + B) := by
  have h1 := abs_le.1 h.err
  have h2 := abs_le.1 k.err
  have h3 := abs_le.1 h.mag
  have h4 := abs_le.1 k.mag
  constructor <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

theorem sub (h : Ap x X r A) (k : Ap y Y s B) : Ap (x - y) (X - Y) (r + s) (A + B) := by
  have h1 := abs_le.1 h.err
  have h2 := abs_le.1 k.err
  have h3 := abs_le.1 h.mag
  have h4 := abs_le.1 k.mag
  constructor <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

theorem neg (h : Ap x X r A) : Ap (-x) (-X) r A := by
  have h1 := abs_le.1 h.err
  have h3 := abs_le.1 h.mag
  constructor <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

/-- An integer multiple; `N` bounds the integer. -/
theorem imul (h : Ap x X r A) (n : ℤ) (N : ℕ) (hn : |n| ≤ (N : ℤ)) : Ap ((n : ℝ) * x) (n * X) (N * r) (N * A) := by
  have h1 : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hn
  constructor
  · rw [show (n : ℝ) * x * 2 ^ 80 - ((n * X : ℤ) : ℝ) = n * (x * 2 ^ 80 - X) by push_cast; ring, abs_mul]
    push_cast
    exact mul_le_mul h1 h.err (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [abs_mul]
    push_cast
    exact mul_le_mul h1 h.mag (abs_nonneg _) (Nat.cast_nonneg _)

theorem mul (h : Ap x X r A) (k : Ap y Y s B) : Ap (x * y) (mu X Y) (A * s + B * r + r * s / 2 ^ 80 + 2) (A * B) := by
  have hQ : (0 : ℝ) < 2 ^ 80 := by positivity
  constructor
  · have e0 : mu X Y = X * Y / 2 ^ 80 := by
      have := Int.shiftRight_eq_div_pow (X * Y) 80
      rw [mu, show Int.mul X Y = X * Y from rfl]
      exact_mod_cast this
    have f1 : ((mu X Y : ℤ) : ℝ) * 2 ^ 80 ≤ X * Y := by
      rw [e0]
      exact_mod_cast Int.ediv_mul_le (X * Y) (by norm_num : (2 : ℤ) ^ 80 ≠ 0)
    have f2 : (X : ℝ) * Y < ((mu X Y : ℤ) + 1 : ℝ) * 2 ^ 80 := by
      rw [e0]
      exact_mod_cast Int.lt_ediv_add_one_mul_self (X * Y) (by norm_num : (0 : ℤ) < 2 ^ 80)
    have f3 : ((r * s : ℕ) : ℝ) < ((r * s / 2 ^ 80 : ℕ) + 1 : ℝ) * 2 ^ 80 := by
      have := Nat.lt_div_mul_add (a := r * s) (b := 2 ^ 80) (by positivity)
      have h2 : r * s < (r * s / 2 ^ 80 + 1) * 2 ^ 80 := by linarith
      exact_mod_cast h2
    set u : ℝ := X - x * 2 ^ 80 with hu
    set v : ℝ := Y - y * 2 ^ 80 with hv
    have hu1 : |u| ≤ r := by rw [hu, abs_sub_comm]; exact h.err
    have hv1 : |v| ≤ s := by rw [hv, abs_sub_comm]; exact k.err
    have g1 : |x * v| ≤ A * s := by rw [abs_mul]; exact mul_le_mul h.mag hv1 (abs_nonneg _) (Nat.cast_nonneg _)
    have g2 : |y * u| ≤ B * r := by rw [abs_mul]; exact mul_le_mul k.mag hu1 (abs_nonneg _) (Nat.cast_nonneg _)
    have g3 : |u * v| ≤ r * s := by rw [abs_mul]; exact mul_le_mul hu1 hv1 (abs_nonneg _) (Nat.cast_nonneg _)
    have e1 : (X : ℝ) * Y = (x * y * 2 ^ 80 + x * v + y * u) * 2 ^ 80 + u * v := by rw [hu, hv]; ring
    push_cast at f3 ⊢
    generalize ((mu X Y : ℤ) : ℝ) = Z at *
    generalize ((r * s / 2 ^ 80 : ℕ) : ℝ) = D at *
    rw [abs_le] at g1 g2 g3 ⊢
    generalize x * v = a at *
    generalize y * u = b at *
    generalize u * v = c at *
    generalize x * y = d at *
    generalize (X : ℝ) * Y = W at *
    generalize (A : ℝ) * s = a' at *
    generalize (B : ℝ) * r = b' at *
    generalize (r : ℝ) * s = c' at *
    constructor
    · have : (Z - d * 2 ^ 80 - a - b) * 2 ^ 80 ≤ (D + 1) * 2 ^ 80 := by linarith
      have := le_of_mul_le_mul_right this hQ
      linarith
    · have : (d * 2 ^ 80 + a + b - Z - 1) * 2 ^ 80 ≤ (D + 1) * 2 ^ 80 := by linarith
      have := le_of_mul_le_mul_right this hQ
      linarith
  · rw [abs_mul]
    push_cast
    exact mul_le_mul h.mag k.mag (abs_nonneg _) (Nat.cast_nonneg _)

/-- The quotient `p = x/y`, when `|y| ≥ 1/400` in the integers and a bound `P` of `p` is known. -/
theorem div (h : Ap x X r A) (k : Ap y Y s B) {p : ℝ} (hp : p * y = x) (hY : 3022314549036572936766 ≤ Y.natAbs) (P : ℕ) (hP : |p| ≤ (P : ℝ)) :
    Ap p (dv X Y) (400 * (r + P * s) + 1) P := by
  refine ⟨?_, hP⟩
  have hQ : (0 : ℝ) < 2 ^ 80 := by positivity
  have hY0 : Y ≠ 0 := by rintro rfl; simp at hY
  have hY1 : (2 : ℝ) ^ 80 ≤ 400 * |(Y : ℝ)| := by
    have h0 : (3022314549036572936766 : ℤ) ≤ (Y.natAbs : ℤ) := by exact_mod_cast hY
    have h1 : (2 : ℤ) ^ 80 ≤ 400 * |Y| := by
      rw [Int.abs_eq_natAbs]
      calc (2 : ℤ) ^ 80 ≤ 400 * 3022314549036572936766 := by norm_num
        _ ≤ _ := by linarith
    exact_mod_cast h1
  have hY2 : (0 : ℝ) < |(Y : ℝ)| := by
    rcases (abs_nonneg (Y : ℝ)).eq_or_lt with h0 | h0
    · rw [← h0] at hY1; linarith
    · exact h0
  have e0 : dv X Y = X * 2 ^ 80 / Y := by
    rw [dv, show Int.mul X 1208925819614629174706176 = X * 2 ^ 80 by rw [show (2 : ℤ) ^ 80 = 1208925819614629174706176 by norm_num]; rfl]
    rfl
  have e1 : Y * dv X Y + X * 2 ^ 80 % Y = X * 2 ^ 80 := by rw [e0]; exact Int.mul_ediv_add_emod _ _
  have e2 : 0 ≤ X * 2 ^ 80 % Y := Int.emod_nonneg _ hY0
  have e3 : X * 2 ^ 80 % Y < |Y| := Int.emod_lt_abs _ hY0
  generalize X * 2 ^ 80 % Y = R at *
  have e1' : (Y : ℝ) * (dv X Y : ℤ) + R = X * 2 ^ 80 := by exact_mod_cast e1
  have e2' : (0 : ℝ) ≤ R := by exact_mod_cast e2
  have e3' : (R : ℝ) < |(Y : ℝ)| := by exact_mod_cast e3
  generalize ((dv X Y : ℤ) : ℝ) = Z at *
  have k1 : |p * ((Y : ℝ) - y * 2 ^ 80)| ≤ (P : ℝ) * (s : ℝ) := by
    rw [abs_mul, abs_sub_comm (Y : ℝ)]
    exact mul_le_mul hP k.err (abs_nonneg _) (Nat.cast_nonneg _)
  have k2 : |p * ((Y : ℝ) - y * 2 ^ 80) + (x * 2 ^ 80 - (X : ℝ))| ≤ (P : ℝ) * (s : ℝ) + (r : ℝ) := (abs_add_le _ _).trans (add_le_add k1 h.err)
  have k3 : (p * 2 ^ 80 - Z) * Y = (p * (Y - y * 2 ^ 80) + (x * 2 ^ 80 - X)) * 2 ^ 80 + R := by
    rw [← hp]
    linear_combination -e1'
  have k4 : |p * 2 ^ 80 - Z| * |(Y : ℝ)| ≤ (P * s + r) * 2 ^ 80 + |(Y : ℝ)| := by
    rw [← abs_mul, k3]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_of_nonneg e2']; exact e3'.le))
    rw [abs_mul, abs_of_pos hQ]
    exact mul_le_mul_of_nonneg_right k2 hQ.le
  have k5 : (P * s + r : ℝ) * 2 ^ 80 ≤ (P * s + r) * (400 * |(Y : ℝ)|) := mul_le_mul_of_nonneg_left hY1 (by positivity)
  refine le_of_mul_le_mul_right (a := |(Y : ℝ)|) ?_ hY2
  push_cast
  linarith

/-- A number that is exact. -/
theorem exact (X : ℤ) (x : ℝ) (A : ℕ) (h : x * 2 ^ 80 = X) (hA : |x| ≤ (A : ℝ)) : Ap x X 0 A := ⟨by rw [h]; simp, hA⟩

/-- An upper bound for `|x|·2^40` when `x` carries the factor `2^20`. -/
theorem up_le (h : Ap x X r A) (δ : ℕ) (hr : r + 2 ^ 60 ≤ δ * 2 ^ 60) : |x| * 2 ^ 20 ≤ (up δ X : ℝ) := by
  have h1 : |x| * 2 ^ 80 ≤ |(X : ℝ)| + r := by
    have := abs_sub_abs_le_abs_sub (x * 2 ^ 80) (X : ℝ)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)] at this
    linarith [h.err]
  have h2 : X.natAbs < (X.natAbs / 2 ^ 60 + 1) * 2 ^ 60 := by
    have := Nat.lt_div_mul_add (a := X.natAbs) (b := 2 ^ 60) (by positivity)
    linarith
  have h3 : (up δ X : ℕ) = X.natAbs / 2 ^ 60 + δ := by
    rw [up, show (2 : ℕ) ^ 60 = 1152921504606846976 by norm_num]; rfl
  have h4 : X.natAbs + r ≤ up δ X * 2 ^ 60 := by rw [h3]; linarith
  have h5 : |(X : ℝ)| + r ≤ (up δ X : ℝ) * 2 ^ 60 := by
    have : ((X.natAbs + r : ℕ) : ℝ) ≤ ((up δ X * 2 ^ 60 : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at this
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    linarith
  have h6 : |x| * 2 ^ 20 * 2 ^ 60 ≤ (up δ X : ℝ) * 2 ^ 60 := by
    calc |x| * 2 ^ 20 * 2 ^ 60 = |x| * 2 ^ 80 := by ring
      _ ≤ _ := h1.trans h5
  exact le_of_mul_le_mul_right h6 (by positivity)

end Ap

/- ### The square root -/

theorem newton_step (X a : ℕ) (ha : 0 < a) : (X : ℝ) ≤ ((Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2) : ℕ) : ℝ) ^ 2 := by
  have h1 : X < (X / a + 1) * a := by
    have := Nat.lt_div_mul_add (a := X) (b := a) ha
    linarith
  set b := X / a with hb
  have h2 : a + b + 1 ≤ 2 * ((a + b) / 2 + 1) := by omega
  have e : Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2) = (a + b) / 2 + 1 := rfl
  rw [e]
  set c := (a + b) / 2 + 1
  have h1' : (X : ℝ) ≤ (b + 1) * a := by exact_mod_cast h1.le
  have h2' : (a : ℝ) + b + 1 ≤ 2 * c := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  nlinarith [sq_nonneg ((a : ℝ) - (b + 1)), mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (a : ℝ) + b + 1) h2']

theorem nsq_sq (X : ℕ) : (X : ℝ) ≤ (nsq X : ℝ) ^ 2 := by
  rw [nsq]
  exact newton_step X _ (Nat.succ_pos _)

theorem sqrt_le_nsq (X : ℕ) : √(X : ℝ) ≤ nsq X := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact nsq_sq X

/-- The modulus of a complex number from its two parts. -/
theorem norm_le_modB {z : ℂ} {X Y : ℤ} {r A s B : ℕ} (h : Ap z.re X r A) (k : Ap z.im Y s B) (δ : ℕ) (hr : r + 2 ^ 60 ≤ δ * 2 ^ 60)
    (hs : s + 2 ^ 60 ≤ δ * 2 ^ 60) : ‖z‖ * 2 ^ 20 ≤ (modB δ X Y : ℝ) := by
  have h1 := h.up_le δ hr
  have h2 := k.up_le δ hs
  have h3 := nsq_sq (Nat.add (Nat.mul (up δ X) (up δ X)) (Nat.mul (up δ Y) (up δ Y)))
  have e : (modB δ X Y : ℕ) = nsq (Nat.add (Nat.mul (up δ X) (up δ X)) (Nat.mul (up δ Y) (up δ Y))) := rfl
  rw [e]
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ h3
  have e2 : ((Nat.add (Nat.mul (up δ X) (up δ X)) (Nat.mul (up δ Y) (up δ Y)) : ℕ) : ℝ) = (up δ X : ℝ) * up δ X + (up δ Y : ℝ) * up δ Y := by
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
  rw [e2, mul_pow, Complex.sq_norm, Complex.normSq_apply]
  have k1 := mul_self_le_mul_self (by positivity) h1
  have k2 := mul_self_le_mul_self (by positivity) h2
  have k3 : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self _
  have k4 : |z.im| * |z.im| = z.im * z.im := abs_mul_abs_self _
  nlinarith

/- ### The exponential -/

/-- The errors of the term and of the sum in `expN`. -/
def expErr (n : ℕ) : ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (0, 0) (fun k p => ((4 * p.1 + 1) / (k + 1) + 2, p.2 + p.1)) n

theorem ediv_err (a : ℝ) (Z : ℤ) (e k : ℕ) (h : |a - Z| ≤ (e : ℝ)) :
    |a / ((k + 1 : ℕ) : ℝ) - ((Int.ediv Z (Int.ofNat (Nat.succ k)) : ℤ) : ℝ)| ≤ ((e / (k + 1) + 2 : ℕ) : ℝ) := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkz : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
  have e0 : Int.ediv Z (Int.ofNat (Nat.succ k)) = Z / ((k + 1 : ℕ) : ℤ) := rfl
  rw [e0]
  have f1 : ((Z / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ Z := by exact_mod_cast Int.ediv_mul_le Z hkz.ne'
  have f2 : (Z : ℝ) < ((Z / ((k + 1 : ℕ) : ℤ) : ℤ) + 1 : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Int.lt_ediv_add_one_mul_self Z hkz
  have f3 : (e : ℝ) < ((e / (k + 1) : ℕ) + 1 : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := e) (b := k + 1) (by positivity)
    have h2 : e < (e / (k + 1) + 1) * (k + 1) := by linarith
    exact_mod_cast h2
  have f4 : a / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = a := div_mul_cancel₀ _ hk.ne'
  rw [abs_le] at h ⊢
  rw [Nat.cast_add (e / (k + 1)) 2]
  generalize ((k + 1 : ℕ) : ℝ) = K at *
  generalize ((Z / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = z at *
  generalize ((e / (k + 1) : ℕ) : ℝ) = d at *
  generalize a / K = q at *
  constructor
  · refine le_of_mul_le_mul_right (a := K) ?_ hk
    push_cast
    nlinarith
  · refine le_of_mul_le_mul_right (a := K) ?_ hk
    push_cast
    nlinarith

theorem mu_err (Y Z : ℤ) (a : ℝ) (e : ℕ) (hY : |(Y : ℝ)| ≤ 4 * 2 ^ 80) (h : |a - Z| ≤ (e : ℝ)) :
    |(Y : ℝ) / 2 ^ 80 * a - ((mu Y Z : ℤ) : ℝ)| ≤ ((4 * e + 1 : ℕ) : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ 80 := by positivity
  have e0 : mu Y Z = Y * Z / 2 ^ 80 := by
    have := Int.shiftRight_eq_div_pow (Y * Z) 80
    rw [mu, show Int.mul Y Z = Y * Z from rfl]
    exact_mod_cast this
  have f1 : ((mu Y Z : ℤ) : ℝ) * 2 ^ 80 ≤ Y * Z := by
    rw [e0]
    exact_mod_cast Int.ediv_mul_le (Y * Z) (by norm_num : (2 : ℤ) ^ 80 ≠ 0)
  have f2 : (Y : ℝ) * Z < ((mu Y Z : ℤ) + 1 : ℝ) * 2 ^ 80 := by
    rw [e0]
    exact_mod_cast Int.lt_ediv_add_one_mul_self (Y * Z) (by norm_num : (0 : ℤ) < 2 ^ 80)
  have g : |(Y : ℝ) * (a - Z)| ≤ 4 * 2 ^ 80 * e := by
    rw [abs_mul]
    exact mul_le_mul hY h (abs_nonneg _) (by positivity)
  have e1 : (Y : ℝ) / 2 ^ 80 * a * 2 ^ 80 = Y * (a - Z) + Y * Z := by field_simp; ring
  generalize ((mu Y Z : ℤ) : ℝ) = z at *
  generalize (Y : ℝ) / 2 ^ 80 * a = q at *
  generalize (Y : ℝ) * (a - Z) = c at *
  generalize (Y : ℝ) * Z = d at *
  rw [abs_le] at g ⊢
  push_cast
  constructor
  · refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ 80) ?_ hQ
    linarith
  · refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ 80) ?_ hQ
    linarith

/-- The recursion of `expN` follows the terms and the partial sums of the exponential series. -/
theorem expN_err (Y : ℤ) (hY : |(Y : ℝ)| ≤ 4 * 2 ^ 80) (n : ℕ) :
    (|(((((Y : ℝ) / 2 ^ 80 : ℝ) : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)).re * 2 ^ 80 - ((expN Y n).1.re : ℝ)| ≤ ((expErr n).1 : ℝ) ∧
      |(((((Y : ℝ) / 2 ^ 80 : ℝ) : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)).im * 2 ^ 80 - ((expN Y n).1.im : ℝ)| ≤ ((expErr n).1 : ℝ)) ∧
    |(∑ m ∈ Finset.range n, (((Y : ℝ) / 2 ^ 80 : ℝ) * Complex.I) ^ m / (m.factorial : ℂ)).re * 2 ^ 80 - ((expN Y n).2.re : ℝ)| ≤ ((expErr n).2 : ℝ) ∧
      |(∑ m ∈ Finset.range n, (((Y : ℝ) / 2 ^ 80 : ℝ) * Complex.I) ^ m / (m.factorial : ℂ)).im * 2 ^ 80 - ((expN Y n).2.im : ℝ)| ≤ ((expErr n).2 : ℝ) := by
  set w : ℝ := (Y : ℝ) / 2 ^ 80 with hw
  induction n with
  | zero => simp [expN, expErr, CI.one]; norm_num
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    have eT : ((w : ℂ) * Complex.I) ^ (n + 1) / ((n + 1).factorial : ℂ) =
        ((w : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) * ((w / ((n + 1 : ℕ) : ℝ) : ℝ) * Complex.I) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h5 : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp
    have e1 : (expN Y (n + 1)).1.re = -(Int.ediv (mu Y (expN Y n).1.im) (Int.ofNat (Nat.succ n))) := rfl
    have e2 : (expN Y (n + 1)).1.im = Int.ediv (mu Y (expN Y n).1.re) (Int.ofNat (Nat.succ n)) := rfl
    have e3 : (expN Y (n + 1)).2.re = (expN Y n).2.re + (expN Y n).1.re := rfl
    have e4 : (expN Y (n + 1)).2.im = (expN Y n).2.im + (expN Y n).1.im := rfl
    have e5 : (expErr (n + 1)).1 = (4 * (expErr n).1 + 1) / (n + 1) + 2 := rfl
    have e6 : (expErr (n + 1)).2 = (expErr n).2 + (expErr n).1 := rfl
    rw [Finset.sum_range_succ, eT, e1, e2, e3, e4, e5, e6]
    generalize ((w : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) = τ at *
    generalize ∑ m ∈ Finset.range n, ((w : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) = σ at *
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := ediv_err _ _ _ n (mu_err Y _ _ _ hY h2)
      rw [← hw] at this
      rw [abs_sub_comm] at this
      convert this using 2
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      push_cast
      ring
    · have := ediv_err _ _ _ n (mu_err Y _ _ _ hY h1)
      rw [← hw] at this
      convert this using 2
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      push_cast
      ring
    · rw [Complex.add_re]
      rw [abs_le] at h1 h3 ⊢
      push_cast
      constructor <;> linarith
    · rw [Complex.add_im]
      rw [abs_le] at h2 h4 ⊢
      push_cast
      constructor <;> linarith

/-- **`expI` is right:** `cos y` and `sin y` with the error of `y` and 210 units more. -/
theorem expI_ap {y : ℝ} {Y : ℤ} {r A : ℕ} (h : Ap y Y r A) (hy : |y| ≤ 39 / 10) (hr : r ≤ 2 ^ 70) :
    Ap (Real.cos y) (expI Y).re (r + 210) 1 ∧ Ap (Real.sin y) (expI Y).im (r + 210) 1 := by
  have hQ : (0 : ℝ) < 2 ^ 80 := by positivity
  have hr' : (r : ℝ) ≤ 2 ^ 70 := by exact_mod_cast hr
  have hY : |(Y : ℝ)| ≤ 4 * 2 ^ 80 := by
    have h1 := abs_sub_abs_le_abs_sub (Y : ℝ) (y * 2 ^ 80)
    rw [abs_mul, abs_of_pos hQ, abs_sub_comm] at h1
    have h2 := h.err
    have h3 := mul_le_mul_of_nonneg_right hy hQ.le
    have h4 : (2 : ℝ) ^ 70 ≤ 1 / 10 * 2 ^ 80 := by norm_num
    linarith
  obtain ⟨-, h3, h4⟩ := expN_err Y hY 40
  set w : ℝ := (Y : ℝ) / 2 ^ 80 with hw
  have hE : (expErr 40).2 ≤ 200 := by decide +kernel
  have hE' : ((expErr 40).2 : ℝ) ≤ 200 := by exact_mod_cast hE
  have hw4 : |w| ≤ 4 := by rw [hw, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]; exact hY
  have hn : ‖(w : ℂ) * Complex.I‖ = |w| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hT := Complex.exp_bound' (x := (w : ℂ) * Complex.I) (n := 40) (by
    rw [hn, div_le_iff₀ (by positivity)]
    push_cast
    linarith)
  rw [hn] at hT
  have hT2 : ‖Complex.exp ((w : ℂ) * Complex.I) - ∑ m ∈ Finset.range 40, ((w : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ * 2 ^ 80 ≤ 9 := by
    have h5 : |w| ^ 40 ≤ 4 ^ 40 := pow_le_pow_left₀ (abs_nonneg _) hw4 40
    have h6 : |w| ^ 40 / ((Nat.factorial 40 : ℕ) : ℝ) * 2 ≤ 4 ^ 40 / ((Nat.factorial 40 : ℕ) : ℝ) * 2 := by gcongr
    have h7 : (4 : ℝ) ^ 40 / ((Nat.factorial 40 : ℕ) : ℝ) * 2 * 2 ^ 80 ≤ 9 := by
      norm_num [Nat.factorial]
    calc _ ≤ 4 ^ 40 / ((Nat.factorial 40 : ℕ) : ℝ) * 2 * 2 ^ 80 := mul_le_mul_of_nonneg_right (hT.trans h6) hQ.le
      _ ≤ 9 := h7
  generalize ∑ m ∈ Finset.range 40, ((w : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) = σ at *
  have hd : |y - w| * 2 ^ 80 ≤ r := by
    have : y * 2 ^ 80 - Y = (y - w) * 2 ^ 80 := by rw [hw]; field_simp
    have h5 := h.err
    rwa [this, abs_mul, abs_of_pos hQ] at h5
  have hre : |(Complex.exp ((w : ℂ) * Complex.I) - σ).re| * 2 ^ 80 ≤ 9 :=
    (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) hQ.le).trans hT2
  have him : |(Complex.exp ((w : ℂ) * Complex.I) - σ).im| * 2 ^ 80 ≤ 9 :=
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) hQ.le).trans hT2
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at him
  have key : ∀ (a b c : ℝ) (Z : ℤ), |a - b| ≤ |y - w| → |b - c| * 2 ^ 80 ≤ 9 → |c * 2 ^ 80 - Z| ≤ ((expErr 40).2 : ℝ) →
      |a * 2 ^ 80 - Z| ≤ ((r + 210 : ℕ) : ℝ) := by
    intro a b c Z h5 h6 h7
    have h8 : |a - b| * 2 ^ 80 ≤ r := (mul_le_mul_of_nonneg_right h5 hQ.le).trans hd
    rw [← abs_of_pos hQ, ← abs_mul, abs_le] at h6 h8
    rw [abs_le] at h7 ⊢
    push_cast
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
  exact ⟨⟨key _ _ _ _ (Real.abs_cos_sub_cos_le y w) hre h3, by simpa using Real.abs_cos_le_one y⟩,
    ⟨key _ _ _ _ (Real.abs_sin_sub_sin_le y w) him h4, by simpa using Real.abs_sin_le_one y⟩⟩

end

end E99Hoop.Sound.Bounds
