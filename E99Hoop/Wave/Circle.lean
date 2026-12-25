module

public import E99Hoop.Wave.Tables
public import E99Hoop.Interfaces.Wave

@[expose] public section

/-!
# (C) in coordinates, for the certificate (CHAIN2 sections 3.1.1, 3.2.1, 3.2.2)

* `WaveCoef.shape_two_cos`, `phi_two_cos`: formula (3.4) in the text's own letters, with `t`, `B`, `m`;
* `tablePhi_add_lat`: `Φ` has the period `latVec 0` in the position; `tablePhi_shift`: the position enters as the factors `E_k(z)` only;
* `tablePhi_unit_triangle`, `tablePhi_rhomb_triangle`: the zero shapes;
* `phi_circle`: `Φ` on a chord of a circle with centre `O` and radius `R`, seen from the arc angle `γ` (the opposite angle of the triangle);
* **`condC_iff_circle`**: (C) is an inequality for the angles `A₁, A₂, A₃ ≥ α`, `α ≥ 30°`, `R = 1/(2 sin α)`, the turn `ω` and the centre
  `O` (Lemma 3.8 and the parametrisation of all admissible triangles); `condC_of_circle_cell`: `O` in one cell of the lattice and
  `ω` in one full turn suffice when `Φ` has the period of the lattice.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/- ### Formula (3.4) -/

theorem step_two_cos (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) :
    stepL ((2 * Real.cos B) • e t) = e (t + B) ∧ stepR ((2 * Real.cos B) • e t) = e (t - B) := by
  have hc : 0 < Real.cos B := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 ≤ Real.sin B := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hn : ‖(2 * Real.cos B) • e t‖ = 2 * Real.cos B := by
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hr : √(1 - (2 * Real.cos B) ^ 2 / 4) = Real.sin B := by
    rw [show 1 - (2 * Real.cos B) ^ 2 / 4 = Real.sin B ^ 2 by rw [Real.sin_sq]; ring, Real.sqrt_sq hs]
  have h2 : (Real.sin B / (2 * Real.cos B)) * (2 * Real.cos B) = Real.sin B := div_mul_cancel₀ _ (by linarith)
  constructor
  · rw [stepL, hn, hr, J_smul, smul_smul, smul_smul, h2]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_add]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.sin_add]
      ring
  · rw [stepR, hn, hr, J_smul, smul_smul, smul_smul, h2]
    apply ext2
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_sub]
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.sin_sub]
      ring

namespace WaveCoef

variable (w : WaveCoef)

/-- The bracket of (3.4) for the segment `2cos B·e(t)`:
`w_k(t + B)·cos(π⟨k, e(t - B)⟩) + w_k(t - B)·cos(π⟨k, e(t + B)⟩)`. -/
theorem shape_two_cos (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) : w.shape ((2 * Real.cos B) • e t) =
    w.W (e (t + B)) * Real.cos (π * inner ℝ w.k (e (t - B))) + w.W (e (t - B)) * Real.cos (π * inner ℝ w.k (e (t + B))) := by
  rw [shape, (step_two_cos t h0 h1).1, (step_two_cos t h0 h1).2]

/-- **Formula (3.4)** as in the text, by the midpoint `m`. -/
theorem phi_two_cos (m : ℝ²) (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) :
    w.phi (m - Real.cos B • e t) (m + Real.cos B • e t) =
      ((w.W (e (t + B)) * Real.cos (π * inner ℝ w.k (e (t - B))) +
        w.W (e (t - B)) * Real.cos (π * inner ℝ w.k (e (t + B)))) * w.E m).re := by
  rw [← w.shape_two_cos t h0 h1, phi]
  congr 3
  · module
  · module

/-- A shift of the position multiplies the wave by `E_k(z)`. -/
theorem phi_shift (z p q : ℝ²) : w.phi (z + p) (z + q) = (w.shape (q - p) * w.E ((1 / 2 : ℝ) • (p + q)) * w.E z).re := by
  rw [phi, mul_assoc, ← E_add, add_sub_add_left_eq_sub]
  congr 3
  module

theorem phi_add_lat {v : ℝ²} (hv : v ∈ latVec 0) (p q : ℝ²) : w.phi (v + p) (v + q) = w.phi p q := by
  rw [phi_shift, E_lat w hv, mul_one, phi]

/-- One wave on the chord of the circle `O + R·e` between the angles `ψ - γ` and `ψ + γ`: direction `ψ + 90°`, half length `R sin γ = cos B`,
midpoint `O + R cos γ·e ψ`. -/
theorem phi_circle (O : ℝ²) (R ψ γ B : ℝ) (h0 : 0 ≤ B) (h1 : B < π / 2) (hB : Real.cos B = R * Real.sin γ) :
    w.phi (O + R • e (ψ - γ)) (O + R • e (ψ + γ)) =
      ((w.W (e (ψ + π / 2 + B)) * Real.cos (π * inner ℝ w.k (e (ψ + π / 2 - B))) +
        w.W (e (ψ + π / 2 - B)) * Real.cos (π * inner ℝ w.k (e (ψ + π / 2 + B)))) * w.E ((R * Real.cos γ) • e ψ) * w.E O).re := by
  have a1 : O + R • e (ψ - γ) = (O + (R * Real.cos γ) • e ψ) - Real.cos B • e (ψ + π / 2) := by
    rw [hB]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.sin_add_pi_div_two]
      ring
  have a2 : O + R • e (ψ + γ) = (O + (R * Real.cos γ) • e ψ) + Real.cos B • e (ψ + π / 2) := by
    rw [hB]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
  rw [a1, a2, w.phi_two_cos _ _ h0 h1, mul_assoc _ (w.E _) (w.E O), ← E_add, add_comm O]

end WaveCoef

theorem sum_map_add3 {ι : Type*} (l : List ι) (f g h : ι → ℝ) :
    (l.map f).sum + (l.map g).sum + (l.map h).sum = (l.map fun i => f i + g i + h i).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- `Φ` has the period of the frame lattice in the position. -/
theorem tablePhi_add_lat (ws : List WaveCoef) {v : ℝ²} (hv : v ∈ latVec 0) (p q : ℝ²) :
    tablePhi ws (v + p) (v + q) = tablePhi ws p q := by
  simp only [tablePhi, WaveCoef.phi_add_lat _ hv]

/-- The position enters through the factors `E_k(z)` only. -/
theorem tablePhi_shift (ws : List WaveCoef) (z p q : ℝ²) :
    tablePhi ws (z + p) (z + q) = (ws.map fun w => (w.shape (q - p) * w.E ((1 / 2 : ℝ) • (p + q)) * w.E z).re).sum := by
  simp only [tablePhi, WaveCoef.phi_shift]

/-- The zero shape (1, 1, 1), at every position and turn. -/
theorem tablePhi_unit_triangle (ws : List WaveCoef) (p : ℝ²) (t : ℝ) :
    tablePhi ws p (p + e t) + tablePhi ws (p + e t) (p + e (t + π / 3)) + tablePhi ws (p + e (t + π / 3)) p = 0 := by
  rw [tablePhi, tablePhi, tablePhi, sum_map_add3]
  simp [WaveCoef.phi_unit_triangle]

/-- The zero shape (1, 1, √3), at every position and turn. -/
theorem tablePhi_rhomb_triangle (ws : List WaveCoef) (p : ℝ²) (t : ℝ) :
    tablePhi ws p (p + e t) + tablePhi ws (p + e t) (p + e t + e (t + π / 3)) + tablePhi ws (p + e t + e (t + π / 3)) p = 0 := by
  rw [tablePhi, tablePhi, tablePhi, sum_map_add3]
  simp [WaveCoef.phi_rhomb_triangle]

/- ### All admissible triangles on their circles -/

/-- The doubled signed area of a triangle with its corners on a circle. -/
theorem cross_circle (O : ℝ²) (R ω a b : ℝ) :
    cross ((O + R • e (ω + 2 * a)) - (O + R • e ω)) ((O + R • e (ω + 2 * a + 2 * b)) - (O + R • e ω)) =
      4 * R ^ 2 * (Real.sin a * Real.sin b * Real.sin (a + b)) := by
  have h1 : cross ((O + R • e (ω + 2 * a)) - (O + R • e ω)) ((O + R • e (ω + 2 * a + 2 * b)) - (O + R • e ω)) =
      R ^ 2 * (Real.sin (2 * a) + Real.sin (2 * b) - Real.sin (2 * (a + b))) := by
    rw [show 2 * a = (ω + 2 * a) - ω by ring, show 2 * b = (ω + 2 * a + 2 * b) - (ω + 2 * a) by ring,
      show 2 * (a + b) = (ω + 2 * a + 2 * b) - ω by ring, show ω + (ω + 2 * a - ω) = ω + 2 * a by ring,
      show ω + 2 * a + (ω + 2 * a + 2 * b - (ω + 2 * a)) = ω + 2 * a + 2 * b by ring]
    simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, Real.sin_sub]
    ring
  rw [h1, show 2 * (a + b) = 2 * a + 2 * b by ring, Real.sin_add (2 * a), Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul,
    Real.cos_two_mul, Real.sin_add]
  linear_combination (-4 * R ^ 2 * Real.sin a * Real.cos a) * Real.sin_sq_add_cos_sq b +
    (-4 * R ^ 2 * Real.sin b * Real.cos b) * Real.sin_sq_add_cos_sq a

theorem dist_circle (O : ℝ²) {R : ℝ} (hR : 0 ≤ R) (ω : ℝ) {a : ℝ} (ha : 0 ≤ Real.sin a) :
    dist (O + R • e ω) (O + R • e (ω + 2 * a)) = 2 * R * Real.sin a := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, Real.cos_add, Real.sin_add, Real.cos_two_mul,
    Real.sin_two_mul]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq ω
  have h3 : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith
  have h4 : Real.cos ω ^ 2 = 1 - Real.sin ω ^ 2 := by linarith
  ring_nf
  simp only [show Real.cos a ^ 4 = (Real.cos a ^ 2) ^ 2 by ring, h3, h4]
  ring

/-- Points at distance `R` from `O`. -/
theorem exists_on_circle {O p : ℝ²} {R : ℝ} (hR : 0 < R) (h : dist p O = R) (ω₀ : ℝ) :
    ∃ ω, ω₀ < ω ∧ ω ≤ ω₀ + 2 * π ∧ p = O + R • e ω := by
  have h1 : ‖R⁻¹ • (p - O)‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, h, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_cancel₀ hR.ne']
  obtain ⟨φ, -, hφ⟩ := exists_e_eq h1
  have h2 := toIocMod_mem_Ioc Real.two_pi_pos ω₀ φ
  refine ⟨toIocMod Real.two_pi_pos ω₀ φ, h2.1, h2.2, ?_⟩
  have h3 : e (toIocMod Real.two_pi_pos ω₀ φ) = e φ := by
    have h4 := self_sub_toIocDiv_zsmul Real.two_pi_pos ω₀ φ
    rw [← h4, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, e_add_int_two_pi]
  rw [h3, ← hφ, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]

/-- The text's shape data (Lemma 3.8): three angles `≥ α`, with `α ≥ 30°`, and the circumradius `1/(2 sin α)`. -/
def AngleShape (α A₁ A₂ A₃ : ℝ) : Prop := π / 6 ≤ α ∧ α ≤ A₁ ∧ α ≤ A₂ ∧ α ≤ A₃ ∧ A₁ + A₂ + A₃ = π

/-- The circumradius of the shape. -/
def circR (α : ℝ) : ℝ := 1 / (2 * Real.sin α)

theorem AngleShape.basic {α A₁ A₂ A₃ : ℝ} (h : AngleShape α A₁ A₂ A₃) :
    α ≤ π / 3 ∧ 1 / 2 ≤ Real.sin α ∧ 0 < circR α ∧ circR α ≤ 1 ∧ 2 * circR α * Real.sin α = 1 ∧
      Real.sin α ≤ Real.sin A₁ ∧ Real.sin α ≤ Real.sin A₂ ∧ Real.sin α ≤ Real.sin A₃ := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := h
  have hpi := Real.pi_pos
  have a3 : α ≤ π / 3 := by linarith
  have key : ∀ A, α ≤ A → A ≤ π - α → Real.sin α ≤ Real.sin A := by
    intro A hA hA'
    rcases le_total A (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hA
    · rw [← Real.sin_pi_sub A]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin : 1 / 2 ≤ Real.sin α := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h0
  have hpos : 0 < Real.sin α := by linarith
  refine ⟨a3, hsin, by rw [circR]; positivity, ?_, ?_, key _ h1 (by linarith), key _ h2 (by linarith), key _ h3 (by linarith)⟩
  · rw [circR, div_le_one (by linarith)]
    linarith
  · rw [circR]
    field_simp

/-- **The triangle of a shape** on its circle is admissible, counterclockwise, with area `2R² sin A₁ sin A₂ sin A₃`. -/
theorem AngleShape.triangle {α A₁ A₂ A₃ : ℝ} (h : AngleShape α A₁ A₂ A₃) (O : ℝ²) (ω : ℝ) :
    Admissible (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) ∧
    Ccw (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) ∧
    ex (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) =
      2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4 := by
  obtain ⟨-, hs, hR, hR1, hRs, s1, s2, s3⟩ := h.basic
  have hA2 : Real.sin (A₃ + A₁) = Real.sin A₂ := by
    rw [show A₃ + A₁ = π - A₂ by linarith [h.2.2.2.2], Real.sin_pi_sub]
  have hside : ∀ ω' {a : ℝ}, Real.sin α ≤ Real.sin a → 1 ≤ dist (O + circR α • e ω') (O + circR α • e (ω' + 2 * a)) := by
    intro ω' a ha
    rw [dist_circle O hR.le ω' (by linarith), ← hRs]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hc : ∀ x, dist (O + circR α • e x) O = circR α := by
    intro x
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hx := cross_circle O (circR α) ω A₃ A₁
  rw [hA2] at hx
  have hccw : Ccw (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) := by
    rw [Ccw, hx]
    have p1 : 0 < Real.sin A₁ := by linarith
    have p2 : 0 < Real.sin A₂ := by linarith
    have p3 : 0 < Real.sin A₃ := by linarith
    positivity
  refine ⟨⟨hside ω s3, hside _ s1, ?_, O, circR α, hR1, hc _, hc _, hc _⟩, hccw, ?_⟩
  · have h4 := hside (ω + 2 * A₃ + 2 * A₁) s2
    rwa [show ω + 2 * A₃ + 2 * A₁ + 2 * A₂ = ω + 2 * π by linarith [h.2.2.2.2], e_add_two_pi] at h4
  · rw [ex, hccw.triArea_eq, hx]
    ring

/-- **Every admissible counterclockwise triangle is the triangle of a shape**, its first corner at any prescribed turn mod 360°. -/
theorem exists_angleShape {p q r : ℝ²} (ha : Admissible p q r) (hc : Ccw p q r) (ω₀ : ℝ) :
    ∃ (O : ℝ²) (ω α A₁ A₂ A₃ : ℝ), ω₀ < ω ∧ ω ≤ ω₀ + 2 * π ∧ AngleShape α A₁ A₂ A₃ ∧
      p = O + circR α • e ω ∧ q = O + circR α • e (ω + 2 * A₃) ∧ r = O + circR α • e (ω + 2 * A₃ + 2 * A₁) := by
  obtain ⟨h1, h2, h3, O, R, hR1, hp, hq, hr⟩ := ha
  have hpi := Real.pi_pos
  have hR2 : 1 / 2 ≤ R := by
    have := dist_triangle_right p q O
    linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨ω, w1, w2, ep⟩ := exists_on_circle hR0 hp ω₀
  obtain ⟨ω₂, u1, u2, eq⟩ := exists_on_circle hR0 hq ω
  obtain ⟨ω₃, v1, v2, er⟩ := exists_on_circle hR0 hr ω
  obtain ⟨a, ha⟩ : ∃ a, a = (ω₂ - ω) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (ω₃ - ω₂) / 2 := ⟨_, rfl⟩
  have e2 : ω₂ = ω + 2 * a := by linarith
  have e3 : ω₃ = ω + 2 * a + 2 * b := by linarith
  rw [e2] at eq
  rw [e3] at er
  have hx := cross_circle O R ω a b
  rw [← ep, ← eq, ← er] at hx
  rw [Ccw, hx] at hc
  have sa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sab : 0 ≤ Real.sin (a + b) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hprod : 0 < Real.sin a * Real.sin b * Real.sin (a + b) := (mul_pos_iff_of_pos_left (by positivity)).1 hc
  have hb0 : 0 < b := by
    by_contra hneg
    have sb : Real.sin b ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hneg) (by linarith)
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos sa sb) sab
    linarith
  have hab : a + b < π := by
    refine lt_of_le_of_ne (by linarith) fun h => ?_
    rw [h, Real.sin_pi, mul_zero] at hprod
    exact lt_irrefl _ hprod
  have ha0 : 0 < a := by linarith
  have hsb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb0.le (by linarith)
  have d1 : 1 ≤ 2 * R * Real.sin a := by
    rw [ep, eq, dist_circle O hR0.le ω sa] at h1
    exact h1
  have d2 : 1 ≤ 2 * R * Real.sin b := by
    rw [eq, er, dist_circle O hR0.le _ hsb] at h2
    exact h2
  have d3 : 1 ≤ 2 * R * Real.sin (π - (a + b)) := by
    have h4 : 0 ≤ Real.sin (π - (a + b)) := by rwa [Real.sin_pi_sub]
    have h5 := dist_circle O hR0.le (ω + 2 * a + 2 * b) h4
    rw [show ω + 2 * a + 2 * b + 2 * (π - (a + b)) = ω + 2 * π by ring, e_add_two_pi, ← ep, ← er] at h5
    rwa [← h5]
  have hq1 : 1 / (2 * R) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hq0 : 0 < 1 / (2 * R) := by positivity
  obtain ⟨α, hα⟩ : ∃ α, α = Real.arcsin (1 / (2 * R)) := ⟨_, rfl⟩
  have hsin : Real.sin α = 1 / (2 * R) := by rw [hα, Real.sin_arcsin (by linarith) hq1]
  have hα2 : α ≤ π / 2 := by rw [hα]; exact Real.arcsin_le_pi_div_two _
  have hα1 : -(π / 2) ≤ α := by rw [hα]; exact Real.neg_pi_div_two_le_arcsin _
  have key : ∀ A, 0 < A → 1 ≤ 2 * R * Real.sin A → α ≤ A := by
    intro A hA hA1
    rcases le_total A (π / 2) with h | h
    · rw [hα, Real.arcsin_le_iff_le_sin ⟨by linarith, hq1⟩ ⟨by linarith, h⟩, div_le_iff₀ (by linarith)]
      linarith
    · linarith
  have h30 : π / 6 ≤ α := by
    rw [hα, Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by linarith, hq1⟩, Real.sin_pi_div_six]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hRα : circR α = R := by
    rw [circR, hsin]
    field_simp
  refine ⟨O, ω, α, b, π - (a + b), a, w1, w2, ⟨h30, key b hb0 d2, key _ (by linarith) d3, key a ha0 d1, by ring⟩, ?_, ?_, ?_⟩
  · rw [hRα]; exact ep
  · rw [hRα]; exact eq
  · rw [hRα]; exact er

/-- The counterclockwise sum of `Φ` round the triangle of a shape. -/
def circSum (Φ : ℝ² → ℝ² → ℝ) (O : ℝ²) (ω α A₁ A₃ : ℝ) : ℝ :=
  Φ (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) +
    Φ (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) +
    Φ (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) (O + circR α • e ω)

/-- **(C) in coordinates:** three angles, the turn and the centre. -/
theorem condC_iff_circle (Φ : ℝ² → ℝ² → ℝ) : CondC Φ ↔ ∀ (O : ℝ²) (ω α A₁ A₂ A₃ : ℝ), AngleShape α A₁ A₂ A₃ →
    circSum Φ O ω α A₁ A₃ ≤ 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4 := by
  constructor
  · intro h O ω α A₁ A₂ A₃ hs
    obtain ⟨h1, h2, h3⟩ := hs.triangle O ω
    rw [← h3]
    exact h _ _ _ h1 h2
  · intro h p q r ha hc
    obtain ⟨O, ω, α, A₁, A₂, A₃, -, -, hs, rfl, rfl, rfl⟩ := exists_angleShape ha hc 0
    rw [(hs.triangle O ω).2.2]
    exact h O ω α A₁ A₂ A₃ hs

/-- Every point is a lattice vector plus a point `x·e 0 + y·e 60°` with `x, y ∈ [0, 1)`. -/
theorem exists_latVec_cell (O : ℝ²) : ∃ v ∈ latVec 0, ∃ x y : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1 ∧ O = v + (x • e 0 + y • e (π / 3)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * O 1 / √3 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = O 0 - y / 2 := ⟨_, rfl⟩
  refine ⟨(⌊x⌋ : ℝ) • e 0 + (⌊y⌋ : ℝ) • e (0 + π / 3), ⟨⌊x⌋, ⌊y⌋, rfl⟩, Int.fract x, Int.fract y, Int.fract_nonneg _, Int.fract_lt_one _,
    Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  have fx := Int.floor_add_fract x
  have fy := Int.floor_add_fract y
  apply ext2
  · simp only [zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_zero, Real.cos_pi_div_three]
    linear_combination -hx - fx - fy / 2
  · simp only [zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_zero, Real.sin_pi_div_three]
    have h4 : y * √3 = 2 * O 1 := by rw [hy]; field_simp
    linear_combination -h4 / 2 - fy * √3 / 2

/-- **What a certificate has to show:** the inequality of `condC_iff_circle` for the centre in one cell of the frame lattice and the turn in one
full turn, for a function with the period of the lattice (`tablePhi_add_lat`). -/
theorem condC_of_circle_cell {Φ : ℝ² → ℝ² → ℝ} (hper : ∀ v ∈ latVec 0, ∀ p q, Φ (v + p) (v + q) = Φ p q)
    (h : ∀ x y ω α A₁ A₂ A₃ : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 < ω → ω ≤ 2 * π → AngleShape α A₁ A₂ A₃ →
      circSum Φ (x • e 0 + y • e (π / 3)) ω α A₁ A₃ ≤ 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4) : CondC Φ := by
  intro p q r ha hc
  obtain ⟨O, ω, α, A₁, A₂, A₃, w1, w2, hs, rfl, rfl, rfl⟩ := exists_angleShape ha hc 0
  rw [zero_add] at w2
  rw [(hs.triangle O ω).2.2]
  obtain ⟨v, hv, x, y, x0, x1, y0, y1, rfl⟩ := exists_latVec_cell O
  simp only [add_assoc v, hper v hv]
  exact h x y ω α A₁ A₂ A₃ x0 x1 y0 y1 w1 w2 hs

/-- The same for the two tables. -/
theorem condC_table_of_cell (ws : List WaveCoef)
    (h : ∀ x y ω α A₁ A₂ A₃ : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 < ω → ω ≤ 2 * π → AngleShape α A₁ A₂ A₃ →
      circSum (tablePhi ws) (x • e 0 + y • e (π / 3)) ω α A₁ A₃ ≤
        2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4) : CondC (tablePhi ws) :=
  condC_of_circle_cell (fun _ hv => tablePhi_add_lat ws hv) h

end

end E99Hoop
