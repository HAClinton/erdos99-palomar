module

public import E99Hoop.Sound.BoundsJet

@[expose] public section

/-!
# The derivatives of order 0 to 4 in closed form (push HSOUND, helper BOUNDS)

`sinP_forms`: `sinP` by `f = ph`, `a = ph1`; `polP_forms`: the quotient rule for `polP`, each equation with the left sides of the earlier ones put in;
`wave_forms`: the real part (and, with the imaginary parts of the coefficients, the imaginary part) of the derivatives of a line of a table.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.Bounds

noncomputable section

variable (w : WaveCoef)

/-- The `j`-th derivatives of `sinP`, `polP`. -/
def Sd (j : ℕ) (t : ℝ) : ℝ := iteratedDeriv j (sinP w) t
def Pd (j : ℕ) (t : ℝ) : ℝ := iteratedDeriv j (polP w) t

theorem sin_shift (x : ℝ) : Real.sin (x + ((0 : ℕ) : ℝ) * (π / 2)) = Real.sin x ∧ Real.sin (x + ((1 : ℕ) : ℝ) * (π / 2)) = Real.cos x ∧
    Real.sin (x + ((2 : ℕ) : ℝ) * (π / 2)) = -Real.sin x ∧ Real.sin (x + ((3 : ℕ) : ℝ) * (π / 2)) = -Real.cos x ∧
    Real.sin (x + ((4 : ℕ) : ℝ) * (π / 2)) = Real.sin x := by
  refine ⟨by simp, by simp [Real.sin_add_pi_div_two], ?_, ?_, ?_⟩
  · rw [show x + ((2 : ℕ) : ℝ) * (π / 2) = x + π by push_cast; ring, Real.sin_add_pi]
  · rw [show x + ((3 : ℕ) : ℝ) * (π / 2) = (x + π / 2) + π by push_cast; ring, Real.sin_add_pi, Real.sin_add_pi_div_two]
  · rw [show x + ((4 : ℕ) : ℝ) * (π / 2) = x + 2 * π by push_cast; ring, Real.sin_add_two_pi]

theorem cos_shift (x : ℝ) : Real.cos (x + ((0 : ℕ) : ℝ) * (π / 2)) = Real.cos x ∧ Real.cos (x + ((1 : ℕ) : ℝ) * (π / 2)) = -Real.sin x ∧
    Real.cos (x + ((2 : ℕ) : ℝ) * (π / 2)) = -Real.cos x ∧ Real.cos (x + ((3 : ℕ) : ℝ) * (π / 2)) = Real.sin x ∧
    Real.cos (x + ((4 : ℕ) : ℝ) * (π / 2)) = Real.cos x := by
  refine ⟨by simp, by simp [Real.cos_add_pi_div_two], ?_, ?_, ?_⟩
  · rw [show x + ((2 : ℕ) : ℝ) * (π / 2) = x + π by push_cast; ring, Real.cos_add_pi]
  · rw [show x + ((3 : ℕ) : ℝ) * (π / 2) = (x + π / 2) + π by push_cast; ring, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  · rw [show x + ((4 : ℕ) : ℝ) * (π / 2) = x + 2 * π by push_cast; ring, Real.cos_add_two_pi]

/-- `cos(nt)·sinP`, orders 0 to 4. -/
theorem cosN_forms (n t : ℝ) :
    iteratedDeriv 0 (fun t : ℝ => Real.cos (n * t) * sinP w t) t = Real.cos (n * t) * Sd w 0 t ∧
    iteratedDeriv 1 (fun t : ℝ => Real.cos (n * t) * sinP w t) t = Real.cos (n * t) * Sd w 1 t - n * Real.sin (n * t) * Sd w 0 t ∧
    iteratedDeriv 2 (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
      Real.cos (n * t) * Sd w 2 t - 2 * n * Real.sin (n * t) * Sd w 1 t - n ^ 2 * Real.cos (n * t) * Sd w 0 t ∧
    iteratedDeriv 3 (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
      Real.cos (n * t) * Sd w 3 t - 3 * n * Real.sin (n * t) * Sd w 2 t - 3 * n ^ 2 * Real.cos (n * t) * Sd w 1 t +
        n ^ 3 * Real.sin (n * t) * Sd w 0 t ∧
    iteratedDeriv 4 (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
      Real.cos (n * t) * Sd w 4 t - 4 * n * Real.sin (n * t) * Sd w 3 t - 6 * n ^ 2 * Real.cos (n * t) * Sd w 2 t +
        4 * n ^ 3 * Real.sin (n * t) * Sd w 1 t + n ^ 4 * Real.cos (n * t) * Sd w 0 t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cos_shift (n * t)
  have key : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (n ^ i * Real.cos (n * t + i * (π / 2))) * Sd w (j - i) t := fun j => by
    rw [iteratedDeriv_fun_mul (contDiff_cosN n).contDiffAt (contDiff_sinP w).contDiffAt]
    simp only [iter_cosN, Sd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [key] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
      Nat.reduceAdd] <;> push_cast <;> ring

/-- `sin(nt)·sinP`, orders 0 to 4. -/
theorem sinN_forms (n t : ℝ) :
    iteratedDeriv 0 (fun t : ℝ => Real.sin (n * t) * sinP w t) t = Real.sin (n * t) * Sd w 0 t ∧
    iteratedDeriv 1 (fun t : ℝ => Real.sin (n * t) * sinP w t) t = Real.sin (n * t) * Sd w 1 t + n * Real.cos (n * t) * Sd w 0 t ∧
    iteratedDeriv 2 (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
      Real.sin (n * t) * Sd w 2 t + 2 * n * Real.cos (n * t) * Sd w 1 t - n ^ 2 * Real.sin (n * t) * Sd w 0 t ∧
    iteratedDeriv 3 (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
      Real.sin (n * t) * Sd w 3 t + 3 * n * Real.cos (n * t) * Sd w 2 t - 3 * n ^ 2 * Real.sin (n * t) * Sd w 1 t -
        n ^ 3 * Real.cos (n * t) * Sd w 0 t ∧
    iteratedDeriv 4 (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
      Real.sin (n * t) * Sd w 4 t + 4 * n * Real.cos (n * t) * Sd w 3 t - 6 * n ^ 2 * Real.sin (n * t) * Sd w 2 t -
        4 * n ^ 3 * Real.cos (n * t) * Sd w 1 t + n ^ 4 * Real.sin (n * t) * Sd w 0 t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sin_shift (n * t)
  have key : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (n ^ i * Real.sin (n * t + i * (π / 2))) * Sd w (j - i) t := fun j => by
    rw [iteratedDeriv_fun_mul (contDiff_sinN n).contDiffAt (contDiff_sinP w).contDiffAt]
    simp only [iter_sinN, Sd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [key] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
      Nat.reduceAdd] <;> push_cast <;> ring

/-- `sinP`, orders 0 to 4. -/
theorem sinP_forms (t : ℝ) :
    Sd w 0 t = sinP w t ∧ Sd w 1 t = ph1 w t * cosP w t ∧ Sd w 2 t = -(ph1 w t * ph1 w t * sinP w t + ph w t * cosP w t) ∧
    Sd w 3 t = 3 * (ph1 w t * ph w t * sinP w t) - (ph1 w t * ph1 w t * ph1 w t + ph1 w t) * cosP w t ∧
    Sd w 4 t = (ph1 w t * ph1 w t * (ph1 w t * ph1 w t) + 4 * (ph1 w t * ph1 w t) - 3 * (ph w t * ph w t)) * sinP w t +
      (6 * (ph1 w t * ph1 w t * ph w t) + ph w t) * cosP w t := by
  have hf := hasDerivAt_ph w
  have ha := hasDerivAt_ph1 w
  have hs : ∀ t : ℝ, HasDerivAt (sinP w) (ph1 w t * cosP w t) t := fun t => ((hf t).sin).congr_deriv (by rw [cosP]; ring)
  have hc : ∀ t : ℝ, HasDerivAt (cosP w) (-(ph1 w t * sinP w t)) t := fun t => ((hf t).cos).congr_deriv (by rw [sinP]; ring)
  have e1 : iteratedDeriv 1 (sinP w) = fun t : ℝ => ph1 w t * cosP w t := by rw [iteratedDeriv_one, deriv_sinP]
  have e2 : iteratedDeriv 2 (sinP w) = fun t : ℝ => -(ph1 w t * ph1 w t * sinP w t + ph w t * cosP w t) := by
    rw [iteratedDeriv_succ, e1]
    funext t
    exact (((ha t).mul (hc t)).congr_deriv (by ring)).deriv
  have e3 : iteratedDeriv 3 (sinP w) = fun t : ℝ => 3 * (ph1 w t * ph w t * sinP w t) - (ph1 w t * ph1 w t * ph1 w t + ph1 w t) * cosP w t := by
    rw [iteratedDeriv_succ, e2]
    funext t
    exact ((((((ha t).mul (ha t)).mul (hs t)).add ((hf t).mul (hc t))).neg).congr_deriv (by simp only [Pi.mul_apply]; ring)).deriv
  refine ⟨by rw [Sd, iteratedDeriv_zero], by rw [Sd, e1], by rw [Sd, e2], by rw [Sd, e3], ?_⟩
  rw [Sd, iteratedDeriv_succ, e3]
  exact (((((((ha t).mul (hf t)).mul (hs t)).const_mul 3)).sub ((((((ha t).mul (ha t)).mul (ha t)).add (ha t)).mul (hc t)))).congr_deriv
    (by simp only [Pi.mul_apply, Pi.add_apply]; ring)).deriv

/-- `polP`, orders 0 to 4: `P_j·sin 3t = N_j`, with `N_i` in the place of `P_i·sin 3t`. -/
theorem polP_forms (t c s : ℝ) (hc : c = Real.cos (3 * t)) (hs : s = Real.sin (3 * t)) (N0 N1 N2 N3 N4 : ℝ)
    (h0 : N0 = 3 * (c * Sd w 0 t))
    (h1 : N1 = 3 * (c * Sd w 1 t - 3 * (s * Sd w 0 t)) - 3 * (c * Pd w 0 t))
    (h2 : N2 = 3 * (c * Sd w 2 t - 6 * (s * Sd w 1 t) - 9 * (c * Sd w 0 t)) - (6 * (c * Pd w 1 t) - 9 * N0))
    (h3 : N3 = 3 * (c * Sd w 3 t - 9 * (s * Sd w 2 t) - 27 * (c * Sd w 1 t) + 27 * (s * Sd w 0 t)) -
      (9 * (c * Pd w 2 t) - 27 * N1 - 27 * (c * Pd w 0 t)))
    (h4 : N4 = 3 * (c * Sd w 4 t - 12 * (s * Sd w 3 t) - 54 * (c * Sd w 2 t) + 108 * (s * Sd w 1 t) + 81 * (c * Sd w 0 t)) -
      (12 * (c * Pd w 3 t) - 54 * N2 - 108 * (c * Pd w 1 t) + 81 * N0)) :
    Pd w 0 t * s = N0 ∧ Pd w 1 t * s = N1 ∧ Pd w 2 t * s = N2 ∧ Pd w 3 t * s = N3 ∧ Pd w 4 t * s = N4 := by
  obtain ⟨k0, k1, k2, k3, k4⟩ := cosN_forms w 3 t
  obtain ⟨g0, g1, g2, g3, g4⟩ := sin_shift (3 * t)
  simp only [← hc, ← hs] at k0 k1 k2 k3 k4 g0 g1 g2 g3 g4
  have key : ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (3 ^ i * Real.sin (3 * t + i * (π / 2))) * Pd w (j - i) t =
      3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t := fun j => by
    rw [← polP_leibniz]
    simp only [iter_sinN, Pd]
  have q0 := key 0
  have q1 := key 1
  have q2 := key 2
  have q3 := key 3
  have q4 := key 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g0, g1, g2, g3, g4, k0, k1, k2, k3, k4, Nat.choose, Nat.sub_self, Nat.sub_zero,
    Nat.reduceSub, Nat.reduceAdd] at q0 q1 q2 q3 q4
  push_cast at q0 q1 q2 q3 q4
  have r0 : Pd w 0 t * s = N0 := by rw [h0]; linarith
  have r1 : Pd w 1 t * s = N1 := by rw [h1]; linarith
  have r2 : Pd w 2 t * s = N2 := by rw [h2, ← r0]; linarith
  have r3 : Pd w 3 t * s = N3 := by rw [h3, ← r1]; linarith
  have r4 : Pd w 4 t * s = N4 := by rw [h4, ← r2, ← r0]; linarith
  exact ⟨r0, r1, r2, r3, r4⟩

/-- `X`, `Y` of `partJ`: `a cos nt + b sin nt` and its derivative over `n`. -/
def Xr (n : ℝ) (a b : ℤ) (t : ℝ) : ℝ := a * Real.cos (n * t) + b * Real.sin (n * t)
def Yr (n : ℝ) (a b : ℤ) (t : ℝ) : ℝ := b * Real.cos (n * t) - a * Real.sin (n * t)

/-- The value that `partJ` approximates, for the coefficients `c, a₁, …, b₃`. -/
def Vr (c a1 a2 a3 b1 b2 b3 : ℤ) (t : ℝ) (j : ℕ) : ℝ :=
  let T0 : ℝ := Xr 6 a1 b1 t + Xr 12 a2 b2 t + Xr 18 a3 b3 t
  let T1 : ℝ := 6 * Yr 6 a1 b1 t + 12 * Yr 12 a2 b2 t + 18 * Yr 18 a3 b3 t
  let T2 : ℝ := -(36 * Xr 6 a1 b1 t + 144 * Xr 12 a2 b2 t + 324 * Xr 18 a3 b3 t)
  let T3 : ℝ := -(216 * Yr 6 a1 b1 t + 1728 * Yr 12 a2 b2 t + 5832 * Yr 18 a3 b3 t)
  let T4 : ℝ := 1296 * Xr 6 a1 b1 t + 20736 * Xr 12 a2 b2 t + 104976 * Xr 18 a3 b3 t
  match j with
  | 0 => c * Pd w 0 t + T0 * Sd w 0 t
  | 1 => c * Pd w 1 t + T1 * Sd w 0 t + T0 * Sd w 1 t
  | 2 => c * Pd w 2 t + T2 * Sd w 0 t + 2 * (T1 * Sd w 1 t) + T0 * Sd w 2 t
  | 3 => c * Pd w 3 t + T3 * Sd w 0 t + 3 * (T2 * Sd w 1 t) + 3 * (T1 * Sd w 2 t) + T0 * Sd w 3 t
  | _ => c * Pd w 4 t + T4 * Sd w 0 t + 4 * (T3 * Sd w 1 t) + 6 * (T2 * Sd w 2 t) + 4 * (T1 * Sd w 3 t) + T0 * Sd w 4 t

/-- The real-valued combination behind the two parts of `iteratedDeriv j (wt w)`. -/
theorem Vr_eq (c a1 a2 a3 b1 b2 b3 : ℤ) (t : ℝ) (j : ℕ) (hj : j ≤ 4) :
    Vr w c a1 a2 a3 b1 b2 b3 t j = c * iteratedDeriv j (polP w) t +
      (a1 * iteratedDeriv j (fun t : ℝ => Real.cos (6 * t) * sinP w t) t + b1 * iteratedDeriv j (fun t : ℝ => Real.sin (6 * t) * sinP w t) t +
      (a2 * iteratedDeriv j (fun t : ℝ => Real.cos (12 * t) * sinP w t) t + b2 * iteratedDeriv j (fun t : ℝ => Real.sin (12 * t) * sinP w t) t) +
      (a3 * iteratedDeriv j (fun t : ℝ => Real.cos (18 * t) * sinP w t) t + b3 * iteratedDeriv j (fun t : ℝ => Real.sin (18 * t) * sinP w t) t)) := by
  obtain ⟨u0, u1, u2, u3, u4⟩ := cosN_forms w 6 t
  obtain ⟨v0, v1, v2, v3, v4⟩ := cosN_forms w 12 t
  obtain ⟨x0, x1, x2, x3, x4⟩ := cosN_forms w 18 t
  obtain ⟨u0', u1', u2', u3', u4'⟩ := sinN_forms w 6 t
  obtain ⟨v0', v1', v2', v3', v4'⟩ := sinN_forms w 12 t
  obtain ⟨x0', x1', x2', x3', x4'⟩ := sinN_forms w 18 t
  interval_cases j
  · rw [u0, v0, x0, u0', v0', x0']
    simp only [Vr, Xr, Pd]
    ring
  · rw [u1, v1, x1, u1', v1', x1']
    simp only [Vr, Xr, Yr, Pd]
    ring
  · rw [u2, v2, x2, u2', v2', x2']
    simp only [Vr, Xr, Yr, Pd]
    ring
  · rw [u3, v3, x3, u3', v3', x3']
    simp only [Vr, Xr, Yr, Pd]
    ring
  · rw [u4, v4, x4, u4', v4', x4']
    simp only [Vr, Xr, Yr, Pd]
    ring

/-- **The two parts of a derivative of a line of a table**, times `2^20`. -/
theorem wave_forms (r : IntWave) (h3 : r.α.length = 3) (t : ℝ) (j : ℕ) (hj : j ≤ 4) :
    (iteratedDeriv j (wt r.toCoef) t).re * 1048576 = Vr r.toCoef r.c.1 (r.α.getD 0 (0, 0)).1 (r.α.getD 1 (0, 0)).1 (r.α.getD 2 (0, 0)).1
      (r.β.getD 0 (0, 0)).1 (r.β.getD 1 (0, 0)).1 (r.β.getD 2 (0, 0)).1 t j ∧
    (iteratedDeriv j (wt r.toCoef) t).im * 1048576 = Vr r.toCoef r.c.2 (r.α.getD 0 (0, 0)).2 (r.α.getD 1 (0, 0)).2 (r.α.getD 2 (0, 0)).2
      (r.β.getD 0 (0, 0)).2 (r.β.getD 1 (0, 0)).2 (r.β.getD 2 (0, 0)).2 t j := by
  have hd : r.toCoef.deg = 3 := h3
  rw [iter_W, hd, Vr_eq _ _ _ _ _ _ _ _ _ _ hj, Vr_eq _ _ _ _ _ _ _ _ _ _ hj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show ((6 * 1 : ℕ) : ℝ) = 6 by norm_num, show ((6 * (1 + 1) : ℕ) : ℝ) = 12 by norm_num, show ((6 * (2 + 1) : ℕ) : ℝ) = 18 by norm_num]
  simp only [IntWave.toCoef, coef20, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add]
  constructor <;> ring

end

end E99Hoop.Sound.Bounds
