module

public import E99Hoop.Wave.Kernel
public import E99Hoop.Wave.Cot

@[expose] public section

/-!
# One wave (CHAIN2 section 3.1.1)

`WaveCoef` holds the data of one wave: the pair `(p, q) = (⟨k, e 0⟩, ⟨k, e 60°⟩)`, `c`, and `α_j`, `β_j` for the frequencies `6(j + 1)`,
`j < deg` (the text's `α_{k,j+1}`). `w.phi p q` is the wave's part of `Φ(p, q)` by the closed formula (3.4).
* `phi_neg`: antisymmetric (Lemma 3.2 (i)); `shape_unit`: on unit steps it is `U` (Lemma 3.2 (ii));
* `phi_step`: off the rows `Φ(p, p + e t)` is the difference of one function at the ends, formula (3.2);
* `phi_step_row`: the value on the rows; `phi_frame`: `Φ(p, q) = ⟨P, J(q - p)⟩` on unit edges of the frame lattice (3.3 (b));
* `phi_unit_triangle`, `phi_rhomb_triangle`: the sum is 0 round the triangles with sides 1, 1, 1 and 1, 1, √3 (Lemma 3.2 (iii)).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/-- The data of one wave. -/
structure WaveCoef where
  /-- `⟨k, e 0⟩` -/
  p : ℤ
  /-- `⟨k, e 60°⟩` -/
  q : ℤ
  /-- the coefficient of `3cot 3t` -/
  c : ℂ
  /-- the number of harmonics (the text's `J`) -/
  deg : ℕ
  /-- the coefficients of `cos 6(j+1)t` -/
  α : ℕ → ℂ
  /-- the coefficients of `sin 6(j+1)t` -/
  β : ℕ → ℂ

namespace WaveCoef

variable (w : WaveCoef)

/-- The dual vector `k = (p, (2q - p)/√3)`. -/
def k : ℝ² := !₂[(w.p : ℝ), (2 * w.q - w.p) / √3]

theorem k_e_zero : inner ℝ w.k (e 0) = w.p := by
  rw [inner_eq]
  simp [k]

theorem k_e_sixty : inner ℝ w.k (e (π / 3)) = w.q := by
  have h3 : √3 ≠ 0 := by positivity
  rw [inner_eq]
  simp only [k, e_zero_coord, e_one_coord, Real.cos_pi_div_three, Real.sin_pi_div_three, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

theorem k_mem : w.k ∈ dualLat 0 := by
  rw [mem_dualLat_iff, zero_add]
  exact ⟨⟨w.p, w.k_e_zero⟩, w.q, w.k_e_sixty⟩

/-- `κ_k(t) = 3c cot 3t + Σ (α_j cos 6jt + β_j sin 6jt)`. -/
def kappa (t : ℝ) : ℂ :=
  w.c * cot3 t + ∑ j ∈ Finset.range w.deg, (w.α j * Real.cos ((6 * (j + 1) : ℕ) * t) + w.β j * Real.sin ((6 * (j + 1) : ℕ) * t))

/-- The trigonometric part of `κ_k` as a polynomial in the vector `u = e t`. -/
def trigU (u : ℝ²) : ℂ :=
  ∑ j ∈ Finset.range w.deg, (w.α j * (((⟨u 0, u 1⟩ : ℂ) ^ (6 * (j + 1))).re : ℝ) + w.β j * (((⟨u 0, u 1⟩ : ℂ) ^ (6 * (j + 1))).im : ℝ))

/-- **`w_k`** as a function of the vector `u = e t`, without a pole. -/
def W (u : ℝ²) : ℂ := w.c * polK w.k u + w.trigU u * Real.sin (π * inner ℝ w.k u)

/-- `E_k(z) = exp(2πi⟨k, z⟩)`. -/
def E (z : ℝ²) : ℂ := Complex.exp ((2 * π * inner ℝ w.k z : ℝ) * Complex.I)

end WaveCoef

/-- The first step `e(t + B)` of the two-step path over `v = 2cos B·e t`. -/
def stepL (v : ℝ²) : ℝ² := (1 / 2 : ℝ) • v + (√(1 - ‖v‖ ^ 2 / 4) / ‖v‖) • J v
/-- The step `e(t - B)`. -/
def stepR (v : ℝ²) : ℝ² := (1 / 2 : ℝ) • v - (√(1 - ‖v‖ ^ 2 / 4) / ‖v‖) • J v

namespace WaveCoef

variable (w : WaveCoef)

/-- The bracket of (3.4), a function of `v = q - p`. -/
def shape (v : ℝ²) : ℂ :=
  w.W (stepL v) * Real.cos (π * inner ℝ w.k (stepR v)) + w.W (stepR v) * Real.cos (π * inner ℝ w.k (stepL v))

/-- One wave's part of **`Φ(p, q)`, formula (3.4)**. -/
def phi (p q : ℝ²) : ℝ := (w.shape (q - p) * w.E ((1 / 2 : ℝ) • (p + q))).re

/-- One wave's part of the vector `P = π Σ Re(c_k) k`. -/
def vecP : ℝ² := (π * w.c.re) • w.k

/- ### `W` on unit vectors -/

theorem trigU_e (t : ℝ) : w.trigU (e t) =
    ∑ j ∈ Finset.range w.deg, (w.α j * Real.cos ((6 * (j + 1) : ℕ) * t) + w.β j * Real.sin ((6 * (j + 1) : ℕ) * t)) := by
  have h : ∀ n : ℕ, (⟨e t 0, e t 1⟩ : ℂ) ^ n = ⟨Real.cos (n * t), Real.sin (n * t)⟩ := by
    intro n
    have h1 : (⟨e t 0, e t 1⟩ : ℂ) = Complex.cos t + Complex.sin t * Complex.I := by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [h1, Complex.cos_add_sin_mul_I_pow]
    apply Complex.ext
    · simp [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.cos_ofReal_re]
    · simp [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.sin_ofReal_re]
  simp only [trigU, h]

/-- `w_k(t) = κ_k(t)·sin(π⟨k, e t⟩)` off the rows. -/
theorem W_e {t : ℝ} (ht : Real.sin (3 * t) ≠ 0) : w.W (e t) = w.kappa t * Real.sin (π * inner ℝ w.k (e t)) := by
  rw [W, polK_e w.k_mem ht, trigU_e, kappa, cot3]
  push_cast
  ring

/-- The value on the rows. -/
theorem W_row {t : ℝ} (ht : Real.sin (3 * t) = 0) :
    w.W (e t) = w.c * (Real.cos (π * inner ℝ w.k (e t)) * (π * inner ℝ w.k (J (e t))) : ℝ) := by
  rw [W, polK_row w.k_mem ht, sin_pi_inner_row w.k_mem ht, Complex.ofReal_zero, mul_zero, add_zero]

theorem trigU_neg (u : ℝ²) : w.trigU (-u) = w.trigU u := by
  have h : ∀ j : ℕ, (⟨(-u) 0, (-u) 1⟩ : ℂ) ^ (6 * (j + 1)) = (⟨u 0, u 1⟩ : ℂ) ^ (6 * (j + 1)) := by
    intro j
    have h1 : (⟨(-u) 0, (-u) 1⟩ : ℂ) = -⟨u 0, u 1⟩ := by apply Complex.ext <;> simp
    rw [h1, Even.neg_pow ⟨3 * (j + 1), by ring⟩]
  simp only [trigU, h]

theorem W_neg (u : ℝ²) : w.W (-u) = -w.W u := by
  rw [W, W, polK_neg, trigU_neg, inner_neg_right, mul_neg, Real.sin_neg]
  push_cast
  ring

theorem kappa_add_int (t : ℝ) (m : ℤ) : w.kappa (t + m * (π / 3)) = w.kappa t := by
  have h1 : cot3 (t + m * (π / 3)) = cot3 t := by
    rw [cot3, cot3, show 3 * (t + m * (π / 3)) = 3 * t + m * π by ring, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
    congr 1
    exact mul_div_mul_left _ _ (zpow_ne_zero _ (by norm_num))
  have h2 : ∀ j : ℕ, ((6 * (j + 1) : ℕ) : ℝ) * (t + m * (π / 3)) = (6 * (j + 1) : ℕ) * t + (((j : ℤ) + 1) * m : ℤ) * (2 * π) := by
    intro j
    push_cast
    ring
  simp only [kappa, h1, h2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem sin_three_add_int (t : ℝ) (m : ℤ) : Real.sin (3 * (t + m * (π / 3))) = 0 ↔ Real.sin (3 * t) = 0 := by
  rw [show 3 * (t + m * (π / 3)) = 3 * t + m * π by ring, Real.sin_add_int_mul_pi]
  constructor
  · intro h
    exact (mul_eq_zero.1 h).resolve_left (zpow_ne_zero _ (by norm_num))
  · intro h
    rw [h, mul_zero]

/- ### `E` -/

theorem E_add (x y : ℝ²) : w.E (x + y) = w.E x * w.E y := by
  rw [E, E, E, ← Complex.exp_add, inner_add_right]
  congr 1
  push_cast
  ring

theorem norm_E (z : ℝ²) : ‖w.E z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- Half a step: `E(x/2) = cos π⟨k, x⟩ + i sin π⟨k, x⟩`. -/
theorem E_half (x : ℝ²) : w.E ((1 / 2 : ℝ) • x) =
    Real.cos (π * inner ℝ w.k x) + Real.sin (π * inner ℝ w.k x) * Complex.I := by
  rw [E, inner_smul_right, show 2 * π * (1 / 2 * inner ℝ w.k x) = π * inner ℝ w.k x by ring, Complex.exp_mul_I, Complex.ofReal_cos,
    Complex.ofReal_sin]

theorem E_neg_half (x : ℝ²) : w.E (-((1 / 2 : ℝ) • x)) =
    Real.cos (π * inner ℝ w.k x) - Real.sin (π * inner ℝ w.k x) * Complex.I := by
  rw [← smul_neg, E_half, inner_neg_right, mul_neg, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- `E` doesn't change under a lattice vector. -/
theorem E_lat {v : ℝ²} (hv : v ∈ latVec 0) : w.E v = 1 := by
  obtain ⟨n, hn⟩ := mem_dualLat.1 w.k_mem v hv
  rw [E, hn, show (2 * π * (n : ℝ) : ℝ) = n * (2 * π) by ring]
  push_cast
  rw [mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I n

/- ### Lemma 3.2 (i) -/

theorem _root_.E99Hoop.stepL_neg (v : ℝ²) : stepL (-v) = -stepL v := by
  rw [stepL, stepL, norm_neg, J_neg]
  module
theorem _root_.E99Hoop.stepR_neg (v : ℝ²) : stepR (-v) = -stepR v := by
  rw [stepR, stepR, norm_neg, J_neg]
  module

theorem shape_neg (v : ℝ²) : w.shape (-v) = -w.shape v := by
  rw [shape, shape, stepL_neg, stepR_neg, W_neg, W_neg, inner_neg_right, inner_neg_right, mul_neg, mul_neg, Real.cos_neg, Real.cos_neg]
  ring

/-- **Lemma 3.2 (i):** `Φ(q, p) = -Φ(p, q)`. -/
theorem phi_neg (p q : ℝ²) : w.phi q p = -w.phi p q := by
  rw [phi, phi, ← neg_sub q p, shape_neg, add_comm q p, neg_mul, Complex.neg_re]

/- ### Unit steps -/

theorem _root_.E99Hoop.stepL_e (t : ℝ) : stepL (e t) = e (t + π / 3) := by
  have h : √(1 - ‖e t‖ ^ 2 / 4) / ‖e t‖ = √3 / 2 := by
    rw [norm_e, div_one, show (1 : ℝ) - 1 ^ 2 / 4 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [stepL, h]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_add, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.sin_add, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    ring

theorem _root_.E99Hoop.stepR_e (t : ℝ) : stepR (e t) = e (t - π / 3) := by
  have h : √(1 - ‖e t‖ ^ 2 / 4) / ‖e t‖ = √3 / 2 := by
    rw [norm_e, div_one, show (1 : ℝ) - 1 ^ 2 / 4 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [stepR, h]
  apply ext2
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.sin_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    ring

theorem _root_.E99Hoop.e_add_sixty (t : ℝ) : e (t + π / 3) + e (t - π / 3) = e t := by
  have h := e_add_two_pi_div_three (t - π / 3)
  rw [sub_add_cancel] at h
  rw [h]
  abel

/-- **Lemma 3.2 (ii):** on a unit step the bracket of (3.4) is `w_k(t)` itself. -/
theorem shape_unit (t : ℝ) : w.shape (e t) = w.W (e t) := by
  have hL : t + π / 3 = t + (1 : ℤ) * (π / 3) := by push_cast; ring
  have hR : t - π / 3 = t + (-1 : ℤ) * (π / 3) := by push_cast; ring
  have hsum : π * inner ℝ w.k (e t) = π * inner ℝ w.k (e (t + π / 3)) + π * inner ℝ w.k (e (t - π / 3)) := by
    rw [← mul_add, ← inner_add_right, e_add_sixty]
  rw [shape, stepL_e, stepR_e]
  by_cases ht : Real.sin (3 * t) = 0
  · have h1 : Real.sin (3 * (t + π / 3)) = 0 := by rw [hL]; exact (sin_three_add_int t 1).2 ht
    have h2 : Real.sin (3 * (t - π / 3)) = 0 := by rw [hR]; exact (sin_three_add_int t (-1)).2 ht
    have hJ : inner ℝ w.k (J (e t)) = inner ℝ w.k (J (e (t + π / 3))) + inner ℝ w.k (J (e (t - π / 3))) := by
      rw [← inner_add_right, ← J_add, e_add_sixty]
    rw [W_row w h1, W_row w h2, W_row w ht, hsum, hJ, Real.cos_add, sin_pi_inner_row w.k_mem h1]
    push_cast
    ring
  · have h1 : Real.sin (3 * (t + π / 3)) ≠ 0 := by rw [hL]; exact fun h => ht ((sin_three_add_int t 1).1 h)
    have h2 : Real.sin (3 * (t - π / 3)) ≠ 0 := by rw [hR]; exact fun h => ht ((sin_three_add_int t (-1)).1 h)
    have k1 : w.kappa (t + π / 3) = w.kappa t := by rw [hL]; exact w.kappa_add_int t 1
    have k2 : w.kappa (t - π / 3) = w.kappa t := by rw [hR]; exact w.kappa_add_int t (-1)
    rw [W_e w h1, W_e w h2, W_e w ht, hsum, Real.sin_add, k1, k2]
    push_cast
    ring

theorem phi_unit (p : ℝ²) (t : ℝ) : w.phi p (p + e t) = (w.W (e t) * (w.E p * w.E ((1 / 2 : ℝ) • e t))).re := by
  rw [phi, add_sub_cancel_left, shape_unit, ← E_add]
  congr 3
  module

/-- **Formula (3.2):** off the rows `Φ` on a unit step is the difference of one function at the two ends. -/
theorem phi_step (p : ℝ²) {t : ℝ} (ht : Real.sin (3 * t) ≠ 0) :
    w.phi p (p + e t) = (w.kappa t * (w.E (p + e t) - w.E p) / (2 * Complex.I)).re := by
  have h1 : w.E (p + e t) = w.E p * (w.E ((1 / 2 : ℝ) • e t) * w.E ((1 / 2 : ℝ) • e t)) := by
    rw [← E_add, ← E_add]
    congr 2
    module
  rw [phi_unit, W_e w ht, h1, E_half]
  congr 1
  have hc : ((Real.sin (π * inner ℝ w.k (e t)) : ℝ) : ℂ) ^ 2 + ((Real.cos (π * inner ℝ w.k (e t)) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π * inner ℝ w.k (e t))
  generalize ((Real.sin (π * inner ℝ w.k (e t)) : ℝ) : ℂ) = S at *
  generalize ((Real.cos (π * inner ℝ w.k (e t)) : ℝ) : ℂ) = G at *
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  linear_combination (-(w.kappa t * w.E p)) * hc + w.kappa t * w.E p * S ^ 2 * hI

/-- The value on the rows. -/
theorem phi_step_row (p : ℝ²) {t : ℝ} (ht : Real.sin (3 * t) = 0) :
    w.phi p (p + e t) = (w.c * w.E p).re * (π * inner ℝ w.k (J (e t))) := by
  have hs := sin_pi_inner_row w.k_mem ht
  have hc : Real.cos (π * inner ℝ w.k (e t)) * Real.cos (π * inner ℝ w.k (e t)) = 1 := by
    have := Real.sin_sq_add_cos_sq (π * inner ℝ w.k (e t))
    rw [hs] at this
    linarith [sq (Real.cos (π * inner ℝ w.k (e t)))]
  have hc' : ((Real.cos (π * inner ℝ w.k (e t)) : ℝ) : ℂ) * ((Real.cos (π * inner ℝ w.k (e t)) : ℝ) : ℂ) = 1 := by exact_mod_cast hc
  rw [phi_unit, W_row w ht, E_half, hs, ← Complex.re_mul_ofReal]
  congr 1
  push_cast at hc' ⊢
  linear_combination (w.c * w.E p * ((π : ℂ) * ((inner ℝ w.k (J (e t)) : ℝ) : ℂ))) * hc'

/-- `E` doesn't change along a unit step in a row direction. -/
theorem E_step_row (p : ℝ²) {t : ℝ} (ht : Real.sin (3 * t) = 0) : w.E (p + e t) = w.E p := by
  have h1 : w.E (p + e t) = w.E p * (w.E ((1 / 2 : ℝ) • e t) * w.E ((1 / 2 : ℝ) • e t)) := by
    rw [← E_add, ← E_add]
    congr 2
    module
  have hs := sin_pi_inner_row w.k_mem ht
  have hc : Real.cos (π * inner ℝ w.k (e t)) * Real.cos (π * inner ℝ w.k (e t)) = 1 := by
    have := Real.sin_sq_add_cos_sq (π * inner ℝ w.k (e t))
    rw [hs] at this
    linarith [sq (Real.cos (π * inner ℝ w.k (e t)))]
  have hc' : ((Real.cos (π * inner ℝ w.k (e t)) : ℝ) : ℂ) * ((Real.cos (π * inner ℝ w.k (e t)) : ℝ) : ℂ) = 1 := by exact_mod_cast hc
  rw [h1, E_half, hs, Complex.ofReal_zero, zero_mul, add_zero, hc', mul_one]

theorem _root_.E99Hoop.sin_three_int (m : ℤ) : Real.sin (3 * ((0 : ℝ) + m * (π / 3))) = 0 := by
  rw [show 3 * ((0 : ℝ) + m * (π / 3)) = m * π by ring]
  exact Real.sin_int_mul_pi m

/-- **Proposition 3.3 (b)**, one step: on unit edges of the frame lattice `Φ(p, q) = ⟨P, J(q - p)⟩`. -/
theorem phi_frame {p q : ℝ²} (hp : p ∈ unitLattice 0 0) (hq : q ∈ unitLattice 0 0) (h1 : dist p q = 1) :
    w.phi p q = inner ℝ w.vecP (J (q - p)) := by
  have hv := sub_mem_latVec hq hp
  have hn : ‖q - p‖ = 1 := by rwa [← dist_eq_norm, dist_comm]
  obtain ⟨m, -, hm⟩ := exists_e_of_mem_latVec hv hn
  have hp0 : p ∈ latVec 0 := by simpa using mem_unitLattice_iff_sub.1 hp
  have hqe : q = p + e (0 + (m : ℤ) * (π / 3)) := by rw [← sub_eq_iff_eq_add', hm]; simp
  have ht := sin_three_int (m : ℤ)
  rw [hm, show (0 : ℝ) + (m : ℝ) * (π / 3) = 0 + ((m : ℤ) : ℝ) * (π / 3) by push_cast; ring, hqe, phi_step_row w p ht, E_lat w hp0,
    mul_one, vecP, real_inner_smul_left]
  ring

/- ### Lemma 3.2 (iii) -/

/-- **Lemma 3.2 (iii), the unit triangle:** the sum round it is 0, at every position and turn. -/
theorem phi_unit_triangle (p : ℝ²) (t : ℝ) :
    w.phi p (p + e t) + w.phi (p + e t) (p + e (t + π / 3)) + w.phi (p + e (t + π / 3)) p = 0 := by
  have hv : e (t + π / 3 + π / 3) = e (t + π / 3) - e t := e_add_two_pi_div_three t
  have hq : p + e (t + π / 3) = p + e t + e (t + π / 3 + π / 3) := by rw [hv]; abel
  have a1 : t + π / 3 = t + (1 : ℤ) * (π / 3) := by push_cast; ring
  have a2 : t + π / 3 + π / 3 = t + (2 : ℤ) * (π / 3) := by push_cast; ring
  rw [w.phi_neg p (p + e (t + π / 3))]
  by_cases ht : Real.sin (3 * t) = 0
  · have h1 : Real.sin (3 * (t + π / 3)) = 0 := by rw [a1]; exact (sin_three_add_int t 1).2 ht
    have h2 : Real.sin (3 * (t + π / 3 + π / 3)) = 0 := by rw [a2]; exact (sin_three_add_int t 2).2 ht
    rw [phi_step_row w p h1, hq, phi_step_row w _ h2, phi_step_row w p ht, E_step_row w p ht, hv, J_sub, inner_sub_right]
    ring
  · have h1 : Real.sin (3 * (t + π / 3)) ≠ 0 := by rw [a1]; exact fun h => ht ((sin_three_add_int t 1).1 h)
    have h2 : Real.sin (3 * (t + π / 3 + π / 3)) ≠ 0 := by rw [a2]; exact fun h => ht ((sin_three_add_int t 2).1 h)
    have k1 : w.kappa (t + π / 3) = w.kappa t := by rw [a1]; exact w.kappa_add_int t 1
    have k2 : w.kappa (t + π / 3 + π / 3) = w.kappa t := by rw [a2]; exact w.kappa_add_int t 2
    rw [phi_step w p h1, phi_step w p ht, hq, phi_step w _ h2, k1, k2, ← hq, ← Complex.add_re, ← Complex.neg_re, ← Complex.add_re,
      ← Complex.zero_re]
    congr 1
    ring

theorem _root_.E99Hoop.norm_rhomb (t : ℝ) : ‖e t + e (t + π / 3)‖ ^ 2 = 3 := by
  have := norm_sq_lat t 1 1
  rw [one_smul, one_smul] at this
  rw [this]; norm_num

theorem _root_.E99Hoop.step_rhomb (t : ℝ) :
    stepL (e t + e (t + π / 3)) = e (t + π / 3) ∧ stepR (e t + e (t + π / 3)) = e t := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √3 := by positivity
  have hn : ‖e t + e (t + π / 3)‖ = √3 := by
    rw [← Real.sqrt_sq (norm_nonneg (e t + e (t + π / 3))), norm_rhomb]
  have h : √(1 - ‖e t + e (t + π / 3)‖ ^ 2 / 4) / ‖e t + e (t + π / 3)‖ = √3 / 6 := by
    rw [norm_rhomb, hn, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [div_eq_div_iff hpos.ne' (by norm_num)]
    linarith
  rw [stepL, stepR, h]
  constructor
  · apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_add, Real.sin_add,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      linear_combination (-(Real.cos t) / 12) * h3
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.cos_add, Real.sin_add,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      linear_combination (-(Real.sin t) / 12) * h3
  · apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_add,
        Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      linear_combination ((Real.cos t) / 12) * h3
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.cos_add,
        Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      linear_combination ((Real.sin t) / 12) * h3

/-- **Lemma 3.2 (iii), the triangle with sides 1, 1, √3:** the sum round it is 0. -/
theorem phi_rhomb_triangle (p : ℝ²) (t : ℝ) :
    w.phi p (p + e t) + w.phi (p + e t) (p + e t + e (t + π / 3)) + w.phi (p + e t + e (t + π / 3)) p = 0 := by
  have a1 : t + π / 3 = t + (1 : ℤ) * (π / 3) := by push_cast; ring
  rw [w.phi_neg p (p + e t + e (t + π / 3)), phi_unit, phi_unit]
  have h3 : w.phi p (p + e t + e (t + π / 3)) =
      ((w.W (e (t + π / 3)) * Real.cos (π * inner ℝ w.k (e t)) + w.W (e t) * Real.cos (π * inner ℝ w.k (e (t + π / 3)))) *
        (w.E p * w.E ((1 / 2 : ℝ) • e t) * w.E ((1 / 2 : ℝ) • e (t + π / 3)))).re := by
    rw [phi, show p + e t + e (t + π / 3) - p = e t + e (t + π / 3) by abel, shape, (step_rhomb t).1, (step_rhomb t).2, ← E_add, ← E_add]
    congr 3
    module
  have h4 : w.E (p + e t) = w.E p * (w.E ((1 / 2 : ℝ) • e t) * w.E ((1 / 2 : ℝ) • e t)) := by
    rw [← E_add, ← E_add]
    congr 2
    module
  have key : w.W (e t) * Real.sin (π * inner ℝ w.k (e (t + π / 3))) = w.W (e (t + π / 3)) * Real.sin (π * inner ℝ w.k (e t)) := by
    by_cases ht : Real.sin (3 * t) = 0
    · have h1 : Real.sin (3 * (t + π / 3)) = 0 := by rw [a1]; exact (sin_three_add_int t 1).2 ht
      rw [sin_pi_inner_row w.k_mem h1, sin_pi_inner_row w.k_mem ht]
      simp
    · have h1 : Real.sin (3 * (t + π / 3)) ≠ 0 := by rw [a1]; exact fun h => ht ((sin_three_add_int t 1).1 h)
      have k1 : w.kappa (t + π / 3) = w.kappa t := by rw [a1]; exact w.kappa_add_int t 1
      rw [W_e w h1, W_e w ht, k1]
      ring
  rw [h3, h4, E_half, E_half, ← Complex.add_re, ← Complex.neg_re, ← Complex.add_re, ← Complex.zero_re]
  congr 1
  have hc : ∀ x : ℝ, ((Real.sin x : ℝ) : ℂ) ^ 2 + ((Real.cos x : ℝ) : ℂ) ^ 2 = 1 := fun x => by exact_mod_cast Real.sin_sq_add_cos_sq x
  have hA := hc (π * inner ℝ w.k (e t))
  have hB := hc (π * inner ℝ w.k (e (t + π / 3)))
  generalize ((Real.sin (π * inner ℝ w.k (e t)) : ℝ) : ℂ) = S at *
  generalize ((Real.cos (π * inner ℝ w.k (e t)) : ℝ) : ℂ) = G at *
  generalize ((Real.sin (π * inner ℝ w.k (e (t + π / 3))) : ℝ) : ℂ) = S' at *
  generalize ((Real.cos (π * inner ℝ w.k (e (t + π / 3))) : ℝ) : ℂ) = G' at *
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination w.E p * (G + S * Complex.I) * ((S' - Complex.I * G') * key - w.W (e t) * hB + w.W (e (t + π / 3)) * S * S' * hI)

end WaveCoef

end

end E99Hoop
