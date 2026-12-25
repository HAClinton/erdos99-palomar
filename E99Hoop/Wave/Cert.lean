module

public import E99Hoop.Wave.Mirror
public import E99Hoop.Wave.Exists

@[expose] public section

/-!
# The hand-over to the certificate (CHAIN2 section 3.2.2; push PAIRCERT)

* `WaveCoef.chord w α A ψ`: the part of one wave on the side opposite the angle `A` of a triangle with circumradius `1/(2 sin α)`, the centre at 0,
  the middle of the arc in the direction `ψ`. It depends on three numbers only. `chord_eq` writes it with `W` on unit vectors;
* `circSum_eq`: the sum round a triangle is `Re Σ_k (chord A₃ + chord A₁ + chord A₂)·E_k(O)`; `E_cell`: `E_k(x·e 0 + y·e 60°) =
  exp(2πi(px + qy))`;
* `norm_W_e_le`: `|w_k(t)| ≤ π|k||c_k| + Σ_j (|α_kj| + |β_kj|)` (the last sentence of Lemma 3.1);
* **`existsWave_of_sortedCert`**: `ExistsWave 0.2044` from the two inequalities `SortedCert phiR`, `SortedCert phiA`;
* `sortedCert_of_condC`: the inequality asked for is no stronger than (C).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

namespace WaveCoef

variable (w : WaveCoef)

/-- One wave on the side opposite the angle `A`: the chord of the circle of radius `R = 1/(2 sin α)` round 0 from `ψ - A` to `ψ + A`. -/
def chord (α A ψ : ℝ) : ℂ := w.shape ((2 * (circR α * Real.sin A)) • e (ψ + π / 2)) * w.E ((circR α * Real.cos A) • e ψ)

theorem phi_chord (O : ℝ²) (α ω A : ℝ) :
    w.phi (O + circR α • e ω) (O + circR α • e (ω + 2 * A)) = (w.chord α A (ω + A) * w.E O).re := by
  rw [phi_shift, chord]
  congr 4
  · apply ext2
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add_pi_div_two]
      rw [show ω + 2 * A = (ω + A) + A by ring, show Real.cos ω = Real.cos ((ω + A) - A) by ring_nf, Real.cos_add (ω + A), Real.cos_sub (ω + A)]
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two]
      rw [show ω + 2 * A = (ω + A) + A by ring, show Real.sin ω = Real.sin ((ω + A) - A) by ring_nf, Real.sin_add (ω + A), Real.sin_sub (ω + A)]
      ring
  · apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord]
      rw [show ω + 2 * A = (ω + A) + A by ring, show Real.cos ω = Real.cos ((ω + A) - A) by ring_nf, Real.cos_add (ω + A), Real.cos_sub (ω + A)]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord]
      rw [show ω + 2 * A = (ω + A) + A by ring, show Real.sin ω = Real.sin ((ω + A) - A) by ring_nf, Real.sin_add (ω + A), Real.sin_sub (ω + A)]
      ring

/-- The chord by `w_k` on unit vectors, with `cos B = R sin A` (half the side), `0 ≤ B < 90°`. -/
theorem chord_eq (α A ψ : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) (hB : Real.cos B = circR α * Real.sin A) :
    w.chord α A ψ = (w.W (e (ψ + π / 2 + B)) * Real.cos (π * inner ℝ w.k (e (ψ + π / 2 - B))) +
      w.W (e (ψ + π / 2 - B)) * Real.cos (π * inner ℝ w.k (e (ψ + π / 2 + B)))) * w.E ((circR α * Real.cos A) • e ψ) := by
  rw [chord, ← hB, w.shape_two_cos _ h0 h1]

/-- One wave round the triangle of a shape. -/
theorem circSum_phi (O : ℝ²) (ω α A₁ A₂ A₃ : ℝ) (hs : A₁ + A₂ + A₃ = π) : circSum w.phi O ω α A₁ A₃ =
    ((w.chord α A₃ (ω + A₃) + w.chord α A₁ (ω + 2 * A₃ + A₁) + w.chord α A₂ (ω + 2 * A₃ + 2 * A₁ + A₂)) * w.E O).re := by
  have h := w.phi_chord O α (ω + 2 * A₃ + 2 * A₁) A₂
  rw [show ω + 2 * A₃ + 2 * A₁ + 2 * A₂ = ω + 2 * π by linarith, e_add_two_pi] at h
  rw [circSum, w.phi_chord, w.phi_chord, h, add_mul, add_mul, Complex.add_re, Complex.add_re]

/-- The position enters by the integers `p`, `q`. -/
theorem E_cell (x y : ℝ) : w.E (x • e 0 + y • e (π / 3)) = Complex.exp ((2 * π * (w.p * x + w.q * y) : ℝ) * Complex.I) := by
  rw [E, inner_add_right, inner_smul_right, inner_smul_right, k_e_zero, k_e_sixty]
  congr 3
  ring

theorem norm_e_sub_e_le (s t : ℝ) : ‖e s - e t‖ ≤ |s - t| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sq_eq]
  simp only [PiLp.sub_apply, e_zero_coord, e_one_coord]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s - t)
  rw [Real.cos_sub] at h1
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]

/-- **Lemma 3.1, the bound:** `|w_k(t)| ≤ π|k||c_k| + Σ_j (|α_kj| + |β_kj|)` for every `t`. -/
theorem norm_W_e_le (t : ℝ) : ‖w.W (e t)‖ ≤ π * ‖w.k‖ * ‖w.c‖ + w.coefA := by
  have hpi := Real.pi_pos
  have hA := w.coefA_nonneg
  by_cases ht : Real.sin (3 * t) = 0
  · rw [W_row w ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hpi]
    have h1 := Real.abs_cos_le_one (π * inner ℝ w.k (e t))
    have h2 : |inner ℝ w.k (J (e t))| ≤ ‖w.k‖ := by
      have := abs_real_inner_le_norm w.k (J (e t))
      rwa [norm_J, norm_e, mul_one] at this
    have h3 : |Real.cos (π * inner ℝ w.k (e t))| * (π * |inner ℝ w.k (J (e t))|) ≤ 1 * (π * ‖w.k‖) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hpi.le) (by positivity) zero_le_one
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg w.c)
    linarith
  · have hd : 0 < tiltDist t 0 := by
      refine lt_of_le_of_ne (tiltDist_nonneg _ _) fun h => ht ?_
      have := (abs_sin_cos_near t).1
      rw [← h, mul_zero, Real.sin_zero] at this
      exact abs_eq_zero.1 this
    obtain ⟨n, hn⟩ := exists_near t
    have hrow : Real.sin (π * inner ℝ w.k (e (n * (π / 3)))) = 0 := by
      have h5 := sin_three_int n
      rw [zero_add] at h5
      exact sin_pi_inner_row w.k_mem h5
    -- the sine is at most `π|k|d`
    have hs : |Real.sin (π * inner ℝ w.k (e t))| ≤ π * ‖w.k‖ * tiltDist t 0 := by
      have h6 := Real.abs_sin_sub_sin_le (π * inner ℝ w.k (e t)) (π * inner ℝ w.k (e (n * (π / 3))))
      rw [hrow, sub_zero, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos hpi] at h6
      refine h6.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) hpi.le
      rw [← hn]
      exact norm_e_sub_e_le _ _
    rw [W_e w ht, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (w.norm_kappa_le' t) (abs_nonneg _)).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right hA (Real.abs_sin_le_one _))
    calc ‖w.c‖ * |cot3 t| * |Real.sin (π * inner ℝ w.k (e t))|
        ≤ ‖w.c‖ * (1 / tiltDist t 0) * (π * ‖w.k‖ * tiltDist t 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_cot3_le hd) (norm_nonneg _)) hs (abs_nonneg _) (by positivity)
      _ = π * ‖w.k‖ * ‖w.c‖ := by field_simp

end WaveCoef

/-- **The sum round the triangle of a shape for a table:** each side enters by three numbers, the centre by the factors `E_k(O)`. -/
theorem circSum_eq (ws : List WaveCoef) (O : ℝ²) (ω α A₁ A₂ A₃ : ℝ) (hs : A₁ + A₂ + A₃ = π) : circSum (tablePhi ws) O ω α A₁ A₃ =
    (ws.map fun w => ((w.chord α A₃ (ω + A₃) + w.chord α A₁ (ω + 2 * A₃ + A₁) + w.chord α A₂ (ω + 2 * A₃ + 2 * A₁ + A₂)) *
      w.E O).re).sum := by
  have h : circSum (tablePhi ws) O ω α A₁ A₃ = (ws.map fun w => circSum w.phi O ω α A₁ A₃).sum := by
    simp only [circSum, tablePhi]
    exact sum_map_add3 ws _ _ _
  rw [h]
  congr 1
  exact List.map_congr_left fun w _ => w.circSum_phi O ω α A₁ A₂ A₃ hs

/-- **`ExistsWave 0.2044` from the two certificates** in the form a kernel check would supply. -/
theorem existsWave_of_sortedCert (hR : SortedCert phiR) (hA : SortedCert phiA) : ExistsWave 0.2044 :=
  existsWave_of_condC (condC_R_of_sorted hR) (condC_A_of_sorted hA)

/-- The inequality asked for is no stronger than (C). -/
theorem sortedCert_of_condC {Φ : ℝ² → ℝ² → ℝ} (h : CondC Φ) : SortedCert Φ :=
  fun _ _ ω α A₁ A₂ A₃ _ _ _ _ _ _ hs _ _ => (condC_iff_circle Φ).1 h _ ω α A₁ A₂ A₃ hs

/-- The two zero shapes (all angles 60°, and 30°, 30°, 120°) belong to the shapes, with `α` = 60° and 30°. -/
theorem angleShape_zero : AngleShape (π / 3) (π / 3) (π / 3) (π / 3) ∧ AngleShape (π / 6) (π / 6) (π / 6) (2 * π / 3) := by
  have := Real.pi_pos
  constructor <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end

end E99Hoop
