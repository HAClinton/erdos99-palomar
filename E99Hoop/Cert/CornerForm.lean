module

public import E99Hoop.Cert.Spec
public import E99Hoop.Sound.Sides

@[expose] public section

/-!
# The corner form of the sum over three chords (push PAIRCERT, helper E)

* `sumW ws G β z = Re Σ_k G_k(β) E_k(z)`; for `G = gw` it is one unit step from `z` in the direction `β` (`sumW_gw`), and one unit step to `z` with the
  sign turned (`sumW_gw_pi`);
* `cornerSum`: the form `Σ_k Re (E_k(O) X_k)` for any functions `g_k` as twelve values of `sumW`, half of them with the sign `-`;
* `cornerForm'`: the corner form for every shape, sides of length 2 included; `cornerForm : CornerForm`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/-- `Re Σ_k G_k(β) E_k(z)`. -/
def sumW (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (β : ℝ) (z : ℝ²) : ℝ := (ws.map fun w : WaveCoef => (G w β * w.E z).re).sum

theorem sumW_nil (G : WaveCoef → ℝ → ℂ) (β : ℝ) (z : ℝ²) : sumW [] G β z = 0 := rfl

theorem sumW_cons (w : WaveCoef) (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (β : ℝ) (z : ℝ²) :
    sumW (w :: ws) G β z = (G w β * w.E z).re + sumW ws G β z := by
  rw [sumW, List.map_cons, List.sum_cons, sumW]

/-- A unit step that leaves `z` in the direction `β`. -/
theorem sumW_gw (ws : List WaveCoef) (β : ℝ) (z : ℝ²) : sumW ws gw β z = stepU ws β (z + (1 / 2 : ℝ) • e β) := by
  rw [sumW, stepU]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  rw [gw, w.E_add, mul_assoc, mul_comm (w.E z)]

/-- A unit step in the direction `β` that ends in `z`. -/
theorem sumW_gw_pi (ws : List WaveCoef) (β : ℝ) (z : ℝ²) : -sumW ws gw (β + π) z = stepU ws β (z - (1 / 2 : ℝ) • e β) := by
  have h : ∀ w : WaveCoef, (gw w (β + π) * w.E z).re = -(w.W (e β) * w.E (z - (1 / 2 : ℝ) • e β)).re := by
    intro w
    rw [gw, e_add_pi, w.W_neg, smul_neg, sub_eq_add_neg, w.E_add, mul_assoc, mul_comm (w.E z), neg_mul, Complex.neg_re]
  induction ws with
  | nil => simp [sumW, stepU]
  | cons w ws ih =>
    rw [sumW_cons, neg_add, ih, h, neg_neg]
    simp only [stepU, List.map_cons, List.sum_cons]

theorem gw_two_pi (w : WaveCoef) (β : ℝ) : gw w (β + 2 * π) = gw w β := by rw [gw, gw, e_add_two_pi]

theorem sumW_two_pi (ws : List WaveCoef) (β : ℝ) (z : ℝ²) : sumW ws gw (β + 2 * π) z = sumW ws gw β z := by
  rw [sumW, sumW]
  simp only [gw_two_pi]

/-- The four values at a corner `z` in the direction `θ`. -/
def corner4 (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (z : ℝ²) (θ Al Bl Ac Bc : ℝ) : ℝ :=
  sumW ws G (θ + Al + π / 2 + Bl) z + sumW ws G (θ + Al + π / 2 - Bl) z - sumW ws G (θ + 3 * π / 2 - Ac + Bc) z -
    sumW ws G (θ + 3 * π / 2 - Ac - Bc) z

/-- **Twelve values.** -/
theorem cornerSum (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (O : ℝ²) (ω R A₁ A₂ A₃ B₁ B₂ B₃ : ℝ) :
    (ws.map fun w : WaveCoef => (w.E O * cornerX' w (G w) ω R A₁ A₂ A₃ B₁ B₂ B₃).re).sum =
      (corner4 ws G (O + R • e ω) ω A₃ B₃ A₂ B₂ + corner4 ws G (O + R • e (ω + 2 * A₃)) (ω + 2 * A₃) A₁ B₁ A₃ B₃ +
        corner4 ws G (O + R • e (ω + 2 * A₃ + 2 * A₁)) (ω + 2 * A₃ + 2 * A₁) A₂ B₂ A₁ B₁) / 2 := by
  induction ws with
  | nil => simp [corner4, sumW]
  | cons w ws ih =>
    have h2 : ∀ x : ℂ, (x / 2).re = x.re / 2 := fun x => by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    have h : (w.E O * cornerX' w (G w) ω R A₁ A₂ A₃ B₁ B₂ B₃).re =
        ((cornerG' (G w) ω A₃ B₃ A₂ B₂ * w.E (O + R • e ω)).re +
          (cornerG' (G w) (ω + 2 * A₃) A₁ B₁ A₃ B₃ * w.E (O + R • e (ω + 2 * A₃))).re +
          (cornerG' (G w) (ω + 2 * A₃ + 2 * A₁) A₂ B₂ A₁ B₁ * w.E (O + R • e (ω + 2 * A₃ + 2 * A₁))).re) / 2 := by
      rw [w.E_add, w.E_add, w.E_add, ← Complex.add_re, ← Complex.add_re, ← h2, cornerX']
      congr 1
      ring
    have h4 : ∀ (z : ℝ²) (θ Al Bl Ac Bc : ℝ), corner4 (w :: ws) G z θ Al Bl Ac Bc =
        (cornerG' (G w) θ Al Bl Ac Bc * w.E z).re + corner4 ws G z θ Al Bl Ac Bc := by
      intro z θ Al Bl Ac Bc
      simp only [corner4, sumW_cons, cornerG', sub_mul, add_mul, Complex.sub_re, Complex.add_re]
      ring
    rw [List.map_cons, List.sum_cons, ih, h, h4, h4, h4]
    ring

/-- **One side as four steps from its two ends.** -/
theorem sideVal_eq (ws : List WaveCoef) (O : ℝ²) (R ψ A B : ℝ) (hB : Real.cos B = R * Real.sin A) :
    Sound.sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) B =
      (sumW ws gw (ψ + π / 2 + B) (O + R • e (ψ - A)) + sumW ws gw (ψ + π / 2 - B) (O + R • e (ψ - A)) -
        sumW ws gw (ψ + π / 2 + B + π) (O + R • e (ψ + A)) - sumW ws gw (ψ + π / 2 - B + π) (O + R • e (ψ + A))) / 2 := by
  have hs : Real.cos B • e (ψ + π / 2) = (1 / 2 : ℝ) • e (ψ + π / 2 + B) + (1 / 2 : ℝ) • e (ψ + π / 2 - B) := by
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add (ψ + π / 2), Real.cos_sub (ψ + π / 2)]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add (ψ + π / 2), Real.sin_sub (ψ + π / 2)]
      ring
  have h1 : O + R • e (ψ - A) = O + (R * Real.cos A) • e ψ - Real.cos B • e (ψ + π / 2) := by
    rw [hB]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.sin_add_pi_div_two]
      ring
  have h2 : O + R • e (ψ + A) = O + (R * Real.cos A) • e ψ + Real.cos B • e (ψ + π / 2) := by
    rw [hB]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add ψ A, Real.cos_add_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add ψ A, Real.sin_add_pi_div_two]
      ring
  rw [sub_eq_add_neg _ (sumW ws gw (ψ + π / 2 - B + π) _), sub_eq_add_neg _ (sumW ws gw (ψ + π / 2 + B + π) _), sumW_gw_pi, sumW_gw_pi, sumW_gw,
    sumW_gw, h1, h2, hs, Sound.sideVal]
  generalize O + (R * Real.cos A) • e ψ = m
  generalize (1 / 2 : ℝ) • e (ψ + π / 2 + B) = u
  generalize (1 / 2 : ℝ) • e (ψ + π / 2 - B) = v
  rw [show m - (u + v) + u = m - v by abel, show m - (u + v) + v = m - u by abel, show m + (u + v) - u = m + v by abel,
    show m + (u + v) - v = m + u by abel]
  ring

/-- **The corner form** with twelve values, for every shape. -/
theorem circSum_corner4 (ws : List WaveCoef) (O : ℝ²) (ω α A₁ A₂ A₃ : ℝ) (hs : AngleShape α A₁ A₂ A₃) :
    circSum (tablePhi ws) O ω α A₁ A₃ =
      (corner4 ws gw (O + circR α • e ω) ω A₃ (Real.arccos (circR α * Real.sin A₃)) A₂ (Real.arccos (circR α * Real.sin A₂)) +
        corner4 ws gw (O + circR α • e (ω + 2 * A₃)) (ω + 2 * A₃) A₁ (Real.arccos (circR α * Real.sin A₁)) A₃ (Real.arccos (circR α * Real.sin A₃)) +
        corner4 ws gw (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) (ω + 2 * A₃ + 2 * A₁) A₂ (Real.arccos (circR α * Real.sin A₂)) A₁
          (Real.arccos (circR α * Real.sin A₁))) / 2 := by
  obtain ⟨s1, s2, s3⟩ := hs.side
  obtain ⟨-, -, b1, c1⟩ := Sound.arccos_side s1.1 s1.2
  obtain ⟨-, -, b2, c2⟩ := Sound.arccos_side s2.1 s2.2
  obtain ⟨-, -, b3, c3⟩ := Sound.arccos_side s3.1 s3.2
  have hsum : A₁ + A₂ + A₃ = π := hs.2.2.2.2
  rw [Sound.circSum_sides ws O ω α hsum b1 b2 b3 c1 c2 c3, sideVal_eq ws O _ _ _ _ c1, sideVal_eq ws O _ _ _ _ c2, sideVal_eq ws O _ _ _ _ c3]
  generalize Real.arccos (circR α * Real.sin A₁) = B₁
  generalize Real.arccos (circR α * Real.sin A₂) = B₂
  generalize Real.arccos (circR α * Real.sin A₃) = B₃
  generalize circR α = R
  have p1 : ω + A₃ - A₃ = ω := by ring
  have p2 : ω + A₃ + A₃ = ω + 2 * A₃ := by ring
  have p3 : ω + 2 * A₃ + A₁ - A₁ = ω + 2 * A₃ := by ring
  have p4 : ω + 2 * A₃ + A₁ + A₁ = ω + 2 * A₃ + 2 * A₁ := by ring
  have p5 : ω + 2 * A₃ + 2 * A₁ + A₂ - A₂ = ω + 2 * A₃ + 2 * A₁ := by ring
  have p6 : ω + 2 * A₃ + 2 * A₁ + A₂ + A₂ = ω + 2 * π := by linarith
  rw [p1, p2, p3, p4, p5, p6, e_add_two_pi]
  -- the directions of the steps that end in a corner
  have q1 : ∀ B : ℝ, ω + A₃ + π / 2 + B + π = ω + 2 * A₃ + 3 * π / 2 - A₃ + B := fun B => by ring
  have q2 : ω + A₃ + π / 2 - B₃ + π = ω + 2 * A₃ + 3 * π / 2 - A₃ - B₃ := by ring
  have q3 : ω + 2 * A₃ + A₁ + π / 2 + B₁ + π = ω + 2 * A₃ + 2 * A₁ + 3 * π / 2 - A₁ + B₁ := by ring
  have q4 : ω + 2 * A₃ + A₁ + π / 2 - B₁ + π = ω + 2 * A₃ + 2 * A₁ + 3 * π / 2 - A₁ - B₁ := by ring
  have q5 : ω + 2 * A₃ + 2 * A₁ + A₂ + π / 2 + B₂ + π = ω + 3 * π / 2 - A₂ + B₂ + 2 * π := by linarith
  have q6 : ω + 2 * A₃ + 2 * A₁ + A₂ + π / 2 - B₂ + π = ω + 3 * π / 2 - A₂ - B₂ + 2 * π := by linarith
  rw [q1, q2, q3, q4, q5, q6, sumW_two_pi, sumW_two_pi]
  simp only [corner4]
  ring

/-- The corner form without the hypotheses on the sides. -/
theorem cornerForm' (ws : List WaveCoef) (O : ℝ²) (ω α A₁ A₂ A₃ : ℝ) (hs : AngleShape α A₁ A₂ A₃) :
    circSum (tablePhi ws) O ω α A₁ A₃ = (ws.map fun w : WaveCoef => (w.E O * cornerX' w (gw w) ω (circR α) A₁ A₂ A₃ (Real.arccos (circR α * Real.sin A₁))
      (Real.arccos (circR α * Real.sin A₂)) (Real.arccos (circR α * Real.sin A₃))).re).sum := by
  rw [circSum_corner4 ws O ω α A₁ A₂ A₃ hs, cornerSum ws gw]

/-- **The corner form.** -/
theorem cornerForm : CornerForm := fun ws O ω α A₁ A₂ A₃ hs _ _ _ => cornerForm' ws O ω α A₁ A₂ A₃ hs

end

end E99Hoop.PairCert
