module

public import E99Hoop.Sound.Fourth

@[expose] public section

/-!
# Between the turns (push HSOUND, helper TURN; `cert/CERT_READY.md`, 9)

* `TurnH.cubic_error`: the cubic through the values at `-1, 0, 1, 2` is within `(3/128)·sup|g''''|` of `g` on `[0, 1]` (Rolle four times);
* `TurnH.cubic_le`: the six tests of `CubicLE` bound that cubic on `[0, 1]`;
* `TurnH.side_turn`: a side that turns rigidly about `O` has a fourth derivative at most `d4(1/2) + d4(√(R² + (√3/2)√(R² - 1/4)))`;
* `turnLemma`: `TurnLemma ws C`; `nclaim_of_grid`: a grid margin and the position lemma give the claim about the shape.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

namespace TurnH

/- ### The cubic -/

theorem rolle {f f' : ℝ → ℝ} (h : ∀ s : ℝ, HasDerivAt f (f' s) s) {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ∃ c : ℝ, a < c ∧ c < b ∧ f' c = 0 := by
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab (fun x _ => (h x).continuousAt.continuousWithinAt) (ha.trans hb.symm) fun x _ => h x
  exact ⟨c, hc.1, hc.2, h0⟩

/-- Five zeros of a function give a zero of its fourth derivative. -/
theorem Chain4.exists_zero {F F1 F2 F3 F4 : ℝ → ℝ} (h : Chain4 F F1 F2 F3 F4) {a b c d f : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdf : d < f) (ha : F a = 0) (hb : F b = 0) (hc : F c = 0) (hd : F d = 0) (hf : F f = 0) : ∃ x : ℝ, F4 x = 0 := by
  obtain ⟨p1, -, u1, z1⟩ := rolle h.d1 hab ha hb
  obtain ⟨p2, l2, u2, z2⟩ := rolle h.d1 hbc hb hc
  obtain ⟨p3, l3, u3, z3⟩ := rolle h.d1 hcd hc hd
  obtain ⟨p4, l4, -, z4⟩ := rolle h.d1 hdf hd hf
  obtain ⟨q1, -, v1, y1⟩ := rolle h.d2 (u1.trans l2) z1 z2
  obtain ⟨q2, m2, v2, y2⟩ := rolle h.d2 (u2.trans l3) z2 z3
  obtain ⟨q3, m3, -, y3⟩ := rolle h.d2 (u3.trans l4) z3 z4
  obtain ⟨r1, -, w1, x1⟩ := rolle h.d3 (v1.trans m2) y1 y2
  obtain ⟨r2, n2, -, x2⟩ := rolle h.d3 (v2.trans m3) y2 y3
  obtain ⟨x, -, -, hx⟩ := rolle h.d4 (w1.trans n2) x1 x2
  exact ⟨x, hx⟩

/-- A polynomial of degree 4. -/
theorem chain4_poly (c₀ c₁ c₂ c₃ c₄ : ℝ) : Chain4 (fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4)
    (fun x : ℝ => c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 + 4 * c₄ * x ^ 3) (fun x : ℝ => 2 * c₂ + 6 * c₃ * x + 12 * c₄ * x ^ 2)
    (fun x : ℝ => 6 * c₃ + 24 * c₄ * x) (fun _ : ℝ => 24 * c₄) := by
  have p1 : ∀ (c s : ℝ), HasDerivAt (fun x : ℝ => c * x) c s := fun c s => by simpa using (hasDerivAt_id s).const_mul c
  have p2 : ∀ (c s : ℝ), HasDerivAt (fun x : ℝ => c * x ^ 2) (c * (2 * s)) s := fun c s => by
    simpa using (hasDerivAt_pow 2 s).const_mul c
  have p3 : ∀ (c s : ℝ), HasDerivAt (fun x : ℝ => c * x ^ 3) (c * (3 * s ^ 2)) s := fun c s => by
    simpa using (hasDerivAt_pow 3 s).const_mul c
  have p4 : ∀ (c s : ℝ), HasDerivAt (fun x : ℝ => c * x ^ 4) (c * (4 * s ^ 3)) s := fun c s => by
    simpa using (hasDerivAt_pow 4 s).const_mul c
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine ((((p1 c₁ s).const_add c₀).add (p2 c₂ s)).add (p3 c₃ s) |>.add (p4 c₄ s)).congr_deriv ?_
    ring
  · refine ((((p1 (2 * c₂) s).const_add c₁).add (p2 (3 * c₃) s)).add (p3 (4 * c₄) s)).congr_deriv ?_
    ring
  · refine (((p1 (6 * c₃) s).const_add (2 * c₂)).add (p2 (12 * c₄) s)).congr_deriv ?_
    ring
  · exact (p1 (24 * c₄) s).const_add (6 * c₃)

/-- The cubic with the values `m, a, b, d` at `-1, 0, 1, 2`. -/
def cub (m a b d u : ℝ) : ℝ :=
  a + (-m / 3 - a / 2 + b - d / 6) * u + (m / 2 - a + b / 2) * u ^ 2 + (d / 6 - b / 2 + a / 2 - m / 6) * u ^ 3

/-- **The error of the cubic.** -/
theorem cubic_error {g G1 G2 G3 G4 : ℝ → ℝ} (h : Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    g u ≤ cub (g (-1)) (g 0) (g 1) (g 2) u + 3 / 128 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases h0.eq_or_lt with rfl | h0
  · rw [cub]
    linarith
  rcases h1.eq_or_lt with rfl | h1
  · rw [cub]
    linarith
  have hw : 0 < (u + 1) * u * (1 - u) * (2 - u) :=
    mul_pos (mul_pos (mul_pos (by linarith) h0) (by linarith)) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, g u - cub (g (-1)) (g 0) (g 1) (g 2) u = K * ((u + 1) * u * (1 - u) * (2 - u)) :=
    ⟨(g u - cub (g (-1)) (g 0) (g 1) (g 2) u) / ((u + 1) * u * (1 - u) * (2 - u)), (div_mul_cancel₀ _ hw.ne').symm⟩
  generalize hm : g (-1) = m at *
  generalize ha : g 0 = a at *
  generalize hb : g 1 = b at *
  generalize hd : g 2 = d at *
  have hc := h.add (chain4_poly (-a) (-(-m / 3 - a / 2 + b - d / 6) - 2 * K) (-(m / 2 - a + b / 2) + K) (-(d / 6 - b / 2 + a / 2 - m / 6) + 2 * K) (-K))
  obtain ⟨x, hx⟩ := hc.exists_zero (a := -1) (b := 0) (c := u) (d := 1) (f := 2) (by norm_num) h0 h1 (by norm_num)
    (by rw [hm]; ring) (by rw [ha]; ring) (by rw [cub] at hK; linear_combination hK) (by rw [hb]; ring) (by rw [hd]; ring)
  have h3 : K ≤ M / 24 := by
    have h4 := (le_abs_self _).trans (hM x)
    linarith
  have h5 : (u + 1) * u * (1 - u) * (2 - u) ≤ 9 / 16 := by
    have h6 : (u + 1) * u * (1 - u) * (2 - u) = 9 / 16 - (u - 1 / 2) ^ 2 * (5 / 2 - (u - 1 / 2) ^ 2) := by ring
    have h7 : (u - 1 / 2) ^ 2 ≤ 1 := by nlinarith
    rw [h6]
    nlinarith [mul_nonneg (sq_nonneg (u - 1 / 2)) (by linarith : (0 : ℝ) ≤ 5 / 2 - (u - 1 / 2) ^ 2)]
  have h8 : K * ((u + 1) * u * (1 - u) * (2 - u)) ≤ M / 24 * (9 / 16) :=
    (mul_le_mul_of_nonneg_right h3 hw.le).trans (mul_le_mul_of_nonneg_left h5 (by linarith))
  linarith

/-- A cubic in Bernstein form is at most the largest of its control values. -/
theorem bernstein_le {a₀ a₁ a₂ a₃ c t : ℝ} (h0 : a₀ ≤ c) (h1 : a₁ ≤ c) (h2 : a₂ ≤ c) (h3 : a₃ ≤ c) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) ^ 3 * a₀ + 3 * ((1 - t) ^ 2 * t) * a₁ + 3 * ((1 - t) * t ^ 2) * a₂ + t ^ 3 * a₃ ≤ c := by
  have s0 : 0 ≤ 1 - t := by linarith
  have e0 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (1 - t) ^ 3)
  have e1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * ((1 - t) ^ 2 * t))
  have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * ((1 - t) * t ^ 2))
  have e3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ t ^ 3)
  have e4 : (1 - t) ^ 3 * c + 3 * ((1 - t) ^ 2 * t) * c + 3 * ((1 - t) * t ^ 2) * c + t ^ 3 * c = c := by ring
  linarith

/-- **The six tests** bound the cubic on `[0, 1]`. -/
theorem cubic_le {m a b d c u : ℝ} (ha : a ≤ c) (hb : b ≤ c) (t1 : -2 * m + 33 * a + 6 * b - d ≤ 36 * c) (t2 : -5 * m + 54 * a + 27 * b - 4 * d ≤ 72 * c)
    (t3 : -m + 9 * a + 9 * b - d ≤ 16 * c) (t4 : -4 * m + 27 * a + 54 * b - 5 * d ≤ 72 * c) (t5 : -m + 6 * a + 33 * b - 2 * d ≤ 36 * c)
    (h0 : 0 ≤ u) (h1 : u ≤ 1) : cub m a b d u ≤ c := by
  have k3 : (-m + 9 * a + 9 * b - d) / 16 ≤ c := by linarith
  rcases le_total u (1 / 2) with h | h
  · have k := bernstein_le (t := 2 * u) ha (by linarith : (-2 * m + 33 * a + 6 * b - d) / 36 ≤ c)
      (by linarith : (-5 * m + 54 * a + 27 * b - 4 * d) / 72 ≤ c) k3 (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) k
    rw [cub]
    ring
  · have k := bernstein_le (t := 2 * u - 1) k3 (by linarith : (-4 * m + 27 * a + 54 * b - 5 * d) / 72 ≤ c)
      (by linarith : (-m + 6 * a + 33 * b - 2 * d) / 36 ≤ c) hb (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) k
    rw [cub]
    ring

/-- The variable replaced by a linear function of it. -/
theorem Chain4.comp_lin {F F1 F2 F3 F4 : ℝ → ℝ} (h : Chain4 F F1 F2 F3 F4) (c₀ c₁ : ℝ) :
    Chain4 (fun s : ℝ => F (c₀ + c₁ * s)) (fun s : ℝ => c₁ * F1 (c₀ + c₁ * s)) (fun s : ℝ => c₁ ^ 2 * F2 (c₀ + c₁ * s))
      (fun s : ℝ => c₁ ^ 3 * F3 (c₀ + c₁ * s)) (fun s : ℝ => c₁ ^ 4 * F4 (c₀ + c₁ * s)) := by
  have key : ∀ {f f' : ℝ → ℝ}, (∀ s : ℝ, HasDerivAt f (f' s) s) → ∀ s : ℝ, HasDerivAt (fun x : ℝ => f (c₀ + c₁ * x)) (c₁ * f' (c₀ + c₁ * s)) s :=
    fun hf s => (hf (c₀ + c₁ * s)).scomp s (hasDerivAt_lin c₀ c₁ s)
  refine ⟨key h.d1, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact ((key h.d2 s).const_mul c₁).congr_deriv (by ring)
  · exact ((key h.d3 s).const_mul (c₁ ^ 2)).congr_deriv (by ring)
  · exact ((key h.d4 s).const_mul (c₁ ^ 3)).congr_deriv (by ring)

/-- **From the grid of turns to every turn**, for a function with a bounded fourth derivative. -/
theorem le_of_cubicLE {f F1 F2 F3 F4 : ℝ → ℝ} (h : Chain4 f F1 F2 F3 F4) {M : ℝ} (hM : ∀ s : ℝ, |F4 s| ≤ M) (ω₀ c : ℝ) {η : ℝ} (hη : 0 < η)
    (hc : CubicLE (fun j : ℤ => f (ω₀ + η * (j : ℝ))) c) (ω : ℝ) : f ω ≤ c + 3 / 128 * η ^ 4 * M := by
  set j : ℤ := ⌊(ω - ω₀) / η⌋ with hj
  set u : ℝ := (ω - ω₀) / η - (j : ℝ) with hu
  have h0 : 0 ≤ u := by rw [hu]; linarith [Int.floor_le ((ω - ω₀) / η)]
  have h1 : u ≤ 1 := by rw [hu]; linarith [Int.lt_floor_add_one ((ω - ω₀) / η)]
  have hω : ω₀ + η * (j : ℝ) + η * u = ω := by
    rw [hu]
    field_simp
    ring
  have hg := h.comp_lin (ω₀ + η * (j : ℝ)) η
  have k := cubic_error hg (M := η ^ 4 * M) (fun s => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < η ^ 4)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)) h0 h1
  simp only [hω] at k
  have em : ω₀ + η * (j : ℝ) + η * (-1) = ω₀ + η * ((j - 1 : ℤ) : ℝ) := by push_cast; ring
  have ea : ω₀ + η * (j : ℝ) + η * 0 = ω₀ + η * (j : ℝ) := by ring
  have eb : ω₀ + η * (j : ℝ) + η * 1 = ω₀ + η * ((j + 1 : ℤ) : ℝ) := by push_cast; ring
  have ed : ω₀ + η * (j : ℝ) + η * 2 = ω₀ + η * ((j + 2 : ℤ) : ℝ) := by push_cast; ring
  rw [em, ea, eb, ed] at k
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hc j
  have k6 := cubic_le k0 (hc (j + 1)).1 k1 k2 k3 k4 k5 h0 h1
  linarith

/- ### A side that turns rigidly -/

theorem Chain4.const_mul {F F1 F2 F3 F4 : ℝ → ℝ} (h : Chain4 F F1 F2 F3 F4) (c : ℝ) : Chain4 (fun s : ℝ => c * F s) (fun s : ℝ => c * F1 s)
    (fun s : ℝ => c * F2 s) (fun s : ℝ => c * F3 s) (fun s : ℝ => c * F4 s) :=
  ⟨fun s => (h.d1 s).const_mul c, fun s => (h.d2 s).const_mul c, fun s => (h.d3 s).const_mul c, fun s => (h.d4 s).const_mul c⟩

theorem Chain4.congr {F F1 F2 F3 F4 H : ℝ → ℝ} (h : Chain4 F F1 F2 F3 F4) (e : ∀ s : ℝ, H s = F s) : Chain4 H F1 F2 F3 F4 := by
  rw [show H = F from funext e]
  exact h

/-- Every vector is `r • e φ`. -/
theorem exists_polar (v : ℝ²) : ∃ φ : ℝ, v = ‖v‖ • e φ := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp⟩
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    obtain ⟨φ, -, hφ⟩ := exists_e_eq (v := ‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    exact ⟨φ, by rw [← hφ, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩

/-- A step whose midpoint is `O + (x·e(s + θ) + y·e(s + κ))`: it turns with the radius `‖x·e θ + y·e κ‖`. -/
theorem step_rigid {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (O : ℝ²) (t₀ x θ y κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (θ - κ) ≤ ρ ^ 2) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => stepU ws (s + t₀) (O + (x • e (s + θ) + y • e (s + κ)))) F1 F2 F3 F4 ∧
      ∀ s : ℝ, |F4 s| ≤ C.d4 ρ := by
  obtain ⟨φ, hφ⟩ := exists_polar (x • e θ + y • e κ)
  have hr : ‖x • e θ + y • e κ‖ ≤ ρ := by
    refine le_of_sq_le_sq ?_ hρ
    refine le_trans (le_of_eq ?_) h
    rw [norm_add_sq_real, norm_e_mul, norm_e_mul, sq_abs, sq_abs, inner_smul_left, inner_smul_right, inner_e_e]
    simp only [conj_trivial]
    ring
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := stepU_chain hF O t₀ φ (σ := 1) (τ := 1) (by simp) (by simp) (norm_nonneg (x • e θ + y • e κ))
  refine ⟨F1, F2, F3, F4, hc.congr fun s => ?_, fun s => (hb s).trans (d4_mono hF (norm_nonneg _) hr)⟩
  have h1 : x • e (s + θ) + y • e (s + κ) = ‖x • e θ + y • e κ‖ • e (φ + 1 * s) := by
    rw [one_mul, ← rot_e s φ, ← rot_smul, ← hφ, rot_add, rot_smul, rot_smul, rot_e, rot_e, add_comm θ, add_comm κ]
  rw [h1, one_mul, add_comm s]

/-- The farther radius of the steps of a side. -/
def rho (R : ℝ) : ℝ := √(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4))

/-- The two radii: `x² + 1/4 ∓ x·sin B`, one at most `1/4`, the other at most `rho R ^ 2`. -/
theorem radii {R x B : ℝ} (hR0 : 0 < R) (hR : R ≤ 1) (hB : 0 ≤ Real.sin B) (hc : 1 / 2 ≤ Real.cos B) (hx : x ^ 2 + Real.cos B ^ 2 = R ^ 2) :
    x ^ 2 + 1 / 4 - |x| * Real.sin B ≤ (1 / 2) ^ 2 ∧ x ^ 2 + 1 / 4 + |x| * Real.sin B ≤ rho R ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq B
  have h2 : 1 / 4 ≤ Real.cos B ^ 2 := by nlinarith
  have hx0 := abs_nonneg x
  have hxx := sq_abs x
  have hR2 : R ^ 2 ≤ 1 := by nlinarith
  constructor
  · have h3 : |x| ≤ Real.sin B := abs_le_of_sq_le_sq (by linarith) hB
    nlinarith
  · have h4 : |x| ≤ √(R ^ 2 - 1 / 4) := Real.le_sqrt_of_sq_le (by linarith)
    have h5 : Real.sin B ≤ √3 / 2 := by
      have h6 : Real.sin B ≤ √(3 / 4) := Real.le_sqrt_of_sq_le (by linarith)
      rwa [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h6
    have h7 := mul_le_mul h4 h5 hB (Real.sqrt_nonneg _)
    rw [rho, Real.sq_sqrt (by positivity)]
    linarith

/-- **A side that turns rigidly about `O`.** -/
theorem side_turn {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (O : ℝ²) (θ : ℝ) {R x B : ℝ} (hR0 : 0 < R) (hR : R ≤ 1)
    (hB : 0 ≤ Real.sin B) (hc : 1 / 2 ≤ Real.cos B) (hx : x ^ 2 + Real.cos B ^ 2 = R ^ 2) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => sideVal ws (O + x • e (s + θ)) (s + θ + π / 2) B) F1 F2 F3 F4 ∧
      ∀ s : ℝ, |F4 s| ≤ C.d4 (1 / 2) + C.d4 (rho R) := by
  obtain ⟨r1, r2⟩ := radii hR0 hR hB hc hx
  have hρ : 0 ≤ rho R := Real.sqrt_nonneg _
  have c1 : Real.cos (θ - (θ + π / 2 - B)) = Real.sin B := by
    rw [show θ - (θ + π / 2 - B) = -(π / 2 - B) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have c2 : Real.cos (θ - (θ + π / 2 + B)) = -Real.sin B := by
    rw [show θ - (θ + π / 2 + B) = -(B + π / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]
  -- the four steps, with radii `P`, `Q`, `Q`, `P`
  have key : ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q → x ^ 2 + 1 / 4 - x * Real.sin B ≤ P ^ 2 → x ^ 2 + 1 / 4 + x * Real.sin B ≤ Q ^ 2 →
      ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => sideVal ws (O + x • e (s + θ)) (s + θ + π / 2) B) F1 F2 F3 F4 ∧
        ∀ s : ℝ, |F4 s| ≤ C.d4 P + C.d4 Q := by
    intro P Q hP hQ kP kQ
    obtain ⟨a1, a2, a3, a4, ha, ba⟩ := step_rigid hF O (θ + π / 2 + B) x θ (-(1 / 2)) (θ + π / 2 - B) hP (by rw [c1]; linarith)
    obtain ⟨b1, b2, b3, b4, hb, bb⟩ := step_rigid hF O (θ + π / 2 + B) x θ (1 / 2) (θ + π / 2 - B) hQ (by rw [c1]; linarith)
    obtain ⟨p1, p2, p3, p4, hp, bp⟩ := step_rigid hF O (θ + π / 2 - B) x θ (-(1 / 2)) (θ + π / 2 + B) hQ (by rw [c2]; linarith)
    obtain ⟨q1, q2, q3, q4, hq, bq⟩ := step_rigid hF O (θ + π / 2 - B) x θ (1 / 2) (θ + π / 2 + B) hP (by rw [c2]; linarith)
    refine ⟨_, _, _, _, ((((ha.add hb).add hp).add hq).const_mul (1 / 2)).congr fun s => ?_, fun s => ?_⟩
    · have e1 : s + θ + π / 2 + B = s + (θ + π / 2 + B) := by ring
      have e2 : s + θ + π / 2 - B = s + (θ + π / 2 - B) := by ring
      have m1 : ∀ v w : ℝ², O + (v + (-(1 / 2 : ℝ)) • w) = O + v - (1 / 2 : ℝ) • w := fun v w => by rw [neg_smul]; abel
      have m2 : ∀ v w : ℝ², O + (v + (1 / 2 : ℝ) • w) = O + v + (1 / 2 : ℝ) • w := fun v w => by abel
      simp only [sideVal, e1, e2, m1, m2]
      ring
    · have w1 := ba s
      have w2 := bb s
      have w3 := bp s
      have w4 := bq s
      rw [abs_le] at w1 w2 w3 w4 ⊢
      constructor <;> linarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at r1 r2
    exact key _ _ (by norm_num) hρ r1 r2
  · rw [abs_of_nonpos h] at r1 r2
    obtain ⟨F1, F2, F3, F4, hF', hb⟩ := key _ _ hρ (by norm_num) (by linarith : x ^ 2 + 1 / 4 - x * Real.sin B ≤ rho R ^ 2)
      (by linarith : x ^ 2 + 1 / 4 + x * Real.sin B ≤ (1 / 2) ^ 2)
    exact ⟨F1, F2, F3, F4, hF', fun s => (hb s).trans (add_comm _ _).le⟩

/-- **The sum round a triangle that turns rigidly.** -/
theorem circSum_turn {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (O : ℝ²) {α A₁ A₂ A₃ : ℝ} (hs : AngleShape α A₁ A₂ A₃) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun ω : ℝ => circSum (tablePhi ws) O ω α A₁ A₃) F1 F2 F3 F4 ∧ ∀ s : ℝ, |F4 s| ≤ C.d4tot (circR α) := by
  obtain ⟨-, -, hR0, hR, -⟩ := hs.basic
  obtain ⟨s1, s2, s3⟩ := hs.side
  have side : ∀ A θ : ℝ, 1 / 2 ≤ circR α * Real.sin A ∧ circR α * Real.sin A ≤ 1 → ∃ F1 F2 F3 F4 : ℝ → ℝ,
      Chain4 (fun s : ℝ => sideVal ws (O + (circR α * Real.cos A) • e (s + θ)) (s + θ + π / 2) (Real.arccos (circR α * Real.sin A))) F1 F2 F3 F4 ∧
        ∀ s : ℝ, |F4 s| ≤ C.d4 (1 / 2) + C.d4 (rho (circR α)) := by
    intro A θ hA
    obtain ⟨h0, h1, -, hcos⟩ := arccos_side hA.1 hA.2
    refine side_turn hF O θ hR0 hR (Real.sin_nonneg_of_nonneg_of_le_pi h0 (Real.arccos_le_pi _)) (by rw [hcos]; exact hA.1) ?_
    rw [hcos]
    linear_combination circR α ^ 2 * Real.sin_sq_add_cos_sq A
  obtain ⟨-, -, b1, c1⟩ := arccos_side s1.1 s1.2
  obtain ⟨-, -, b2, c2⟩ := arccos_side s2.1 s2.2
  obtain ⟨-, -, b3, c3⟩ := arccos_side s3.1 s3.2
  obtain ⟨u1, u2, u3, u4, hu, bu⟩ := side A₃ A₃ s3
  obtain ⟨v1, v2, v3, v4, hv, bv⟩ := side A₁ (2 * A₃ + A₁) s1
  obtain ⟨w1, w2, w3, w4, hw, bw⟩ := side A₂ (2 * A₃ + 2 * A₁ + A₂) s2
  refine ⟨_, _, _, _, ((hu.add hv).add hw).congr fun ω => ?_, fun s => ?_⟩
  · rw [circSum_sides ws O ω α hs.2.2.2.2 b1 b2 b3 c1 c2 c3]
    simp only [← add_assoc]
  · have h1 := bu s
    have h2 := bv s
    have h3 := bw s
    rw [abs_le] at h1 h2 h3 ⊢
    rw [StepConst.d4tot]
    rw [rho] at h1 h2 h3
    constructor <;> linarith

end TurnH

/-- **Between the turns** (`TurnLemma`). -/
theorem turnLemma {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : TurnLemma ws C := by
  intro α A₁ A₂ ω₀ c O n hn hs hcub ω
  obtain ⟨F1, F2, F3, F4, hF, hb⟩ := TurnH.circSum_turn (StepBounds.four hC) O hs
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hη : 0 < 2 * π / (n : ℝ) := by have := Real.pi_pos; positivity
  have he : ∀ j : ℤ, ω₀ + 2 * π * (j : ℝ) / (n : ℝ) = ω₀ + 2 * π / (n : ℝ) * (j : ℝ) := fun j => by ring
  simp only [he] at hcub
  exact TurnH.le_of_cubicLE hF hb ω₀ c hη hcub ω

/-- **From the kernel's grid to the claim about the shape.** -/
theorem nclaim_of_grid {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hP : PositionLemma ws) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) :
    ∀ (a b₁ b₂ : ℕ) (m : ℝ), 3 * a + b₁ + b₂ ≤ 3 * 2 ^ 20 → GridMargin ws C a b₁ b₂ m → NClaim (tablePhi ws) a b₁ b₂ m := by
  rintro a b₁ b₂ m hab ⟨n, c, hn, ⟨ω₀, hg⟩, hm⟩ O ω
  have hpi := Real.pi_pos
  have h0 : ∀ k : ℕ, 0 ≤ ang k := fun k => by rw [ang]; positivity
  have h1 : 3 * ang a + ang b₁ + ang b₂ ≤ π / 2 := by
    have h2 : (3 * (a : ℝ) + (b₁ : ℝ) + (b₂ : ℝ)) / 2 ^ 20 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hab
    have h3 : 3 * ang a + ang b₁ + ang b₂ = π / 6 * ((3 * (a : ℝ) + (b₁ : ℝ) + (b₂ : ℝ)) / 2 ^ 20) := by
      simp only [ang]
      ring
    rw [h3]
    nlinarith
  generalize hα : π / 6 + ang a = α at *
  generalize hA₁ : α + ang b₁ = A₁ at *
  generalize hA₂ : α + ang b₂ = A₂ at *
  have ha := h0 a
  have hb1 := h0 b₁
  have hb2 := h0 b₂
  have hs : AngleShape α A₁ A₂ (π - A₁ - A₂) := ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩
  refine (hP hws α A₁ A₂ ω (excess α A₁ A₂ - m) (fun x y hx hy => ?_) O).trans le_rfl
  have hcub : CubicLE (fun j : ℤ => circSum (tablePhi (ws.map changed)) (gridPt x y) (ω₀ + 2 * π * (j : ℝ) / (n : ℝ)) α A₁ (π - A₁ - A₂))
      (c + excess α A₁ A₂) := by
    intro j
    obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hg x y hx hy j
    simp only [gridVal] at k0 k1 k2 k3 k4 k5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h4 := turnLemma hC α A₁ A₂ ω₀ _ (gridPt x y) n hn hs hcub ω
  linarith

end

end E99Hoop.Sound
