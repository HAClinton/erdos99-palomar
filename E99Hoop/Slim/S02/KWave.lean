module

public import E99Hoop.Slim.S02.KF
public import E99Hoop.Cert.RoundCorner

@[expose] public section

/-!
# One wave at one direction

From `PWave`, by a script: the factor from the list `K`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert

variable {K : List ℕ} {s : List ℤ}

theorem w_gw {w : IntWave} (hw : WOK K s w) (β : ℝ) :
    gw (S04.chg s w.toCoef) β = lam K w * (w.toCoef.W (e β) * w.toCoef.E ((1 / 2 : ℝ) • e β)) := by
  have h1 := S04.Pos_.W_chg s w.toCoef (e β)
  have h2 : S04.kb s w.p.natAbs * S04.kb s w.q.natAbs = (lam K w)⁻¹ := by
    have a : S04.kb s w.p.natAbs = (nm s w.p.natAbs : ℝ) / (nm s 0 : ℝ) := rfl
    have b : S04.kb s w.q.natAbs = (nm s w.q.natAbs : ℝ) / (nm s 0 : ℝ) := rfl
    rw [a, b, hw.np, hw.nq, hw.n0, lam, inv_div, div_mul_div_comm]
    simp only [kk, kz, Nat.mul_eq, Nat.cast_mul, Int.cast_natCast]
  replace h1 : (S04.chg s w.toCoef).W (e β) = w.toCoef.W (e β) / ((S04.kb s w.p.natAbs * S04.kb s w.q.natAbs : ℝ) : ℂ) := h1
  rw [gw, h1, h2, show (S04.chg s w.toCoef).E ((1 / 2 : ℝ) • e β) = w.toCoef.E ((1 / 2 : ℝ) • e β) from rfl, Complex.ofReal_inv, div_inv_eq_mul]
  ring

/-- `V = exp(2πi⟨k, e β⟩)` is the square of the half step. -/
theorem w_V {w : IntWave} (hw : WOK K s w) (β : ℝ) :
    Complex.exp ((phase 1 β w.p.natAbs (wv w) : ℝ) * Complex.I) = w.toCoef.E ((1 / 2 : ℝ) • e β) ^ 2 := by
  have h := Round.E_phase w.toCoef w.p.natAbs (by have := hw.p0; show w.p = _; omega) 1 β
  refine Eq.trans h.symm ?_
  rw [sq, ← WaveCoef.E_add]
  congr 1
  module

/-- `2^20 κ`, one part. -/
noncomputable def w_S (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : ℝ :=
  ((Int.mul 3 (f w.c) : ℤ) : ℝ) * (Real.cos (3 * β) / Real.sin (3 * β)) + (f (w.α.getD 0 (0, 0)) : ℝ) * Real.cos (6 * β) + (f (w.β.getD 0 (0, 0)) : ℝ) * Real.sin (6 * β) +
    (f (w.α.getD 1 (0, 0)) : ℝ) * Real.cos (12 * β) + (f (w.β.getD 1 (0, 0)) : ℝ) * Real.sin (12 * β) + (f (w.α.getD 2 (0, 0)) : ℝ) * Real.cos (18 * β) +
      (f (w.β.getD 2 (0, 0)) : ℝ) * Real.sin (18 * β)

theorem w_gpart (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : gpart K f w β = lam K w / 2 ^ 21 * w_S f w β := by
  rw [gpart]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

theorem w_neg (w : IntWave) (β : ℝ) : w_S fN w β = -w_S Prod.fst w β := by
  have h : ∀ z, fN z = -z.1 := fun _ => rfl
  have h3 : ∀ x : ℤ, Int.mul 3 x = 3 * x := fun _ => rfl
  simp only [w_S, h, h3]
  push_cast
  ring

theorem w_c20 (z : ℤ × ℤ) : coef20 z = ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) / 2 ^ 20 := by
  have : ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) / 2 ^ 20 = (((z.1 : ℝ) / 1048576 : ℝ) : ℂ) + (((z.2 : ℝ) / 1048576 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]
  apply Complex.ext <;> simp [coef20]

theorem w_kappa {w : IntWave} (hw : WOK K s w) (β : ℝ) : w.toCoef.kappa β = ((w_S Prod.fst w β : ℂ) + (w_S Prod.snd w β : ℂ) * Complex.I) / 2 ^ 20 := by
  have h3 : ∀ x : ℤ, Int.mul 3 x = 3 * x := fun _ => rfl
  rw [WaveCoef.kappa, cot3, show w.toCoef.deg = 3 from hw.deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show ((6 * (0 + 1) : ℕ) : ℝ) = 6 by norm_num, show ((6 * (1 + 1) : ℕ) : ℝ) = 12 by norm_num, show ((6 * (2 + 1) : ℕ) : ℝ) = 18 by norm_num]
  simp only [IntWave.toCoef, w_c20, w_S, h3]
  push_cast
  ring

theorem w_alg (l P Q S C : ℂ) (hc : S ^ 2 + C ^ 2 = 1) :
    l * ((P + Q * Complex.I) / 2 ^ 20 * S * (C + S * Complex.I)) = (l / 2 ^ 21 * Q + l / 2 ^ 21 * (-P) * Complex.I) * ((C + S * Complex.I) ^ 2 - 1) := by
  have hI := Complex.I_mul_I
  linear_combination (l / 2 ^ 20 * S * (C + S * Complex.I) * P + l / 2 ^ 21 * (Q - P * Complex.I) * S ^ 2) * hI - l / 2 ^ 21 * (Q - P * Complex.I) * hc

/-- **Piece 4a.** `g_k` away from the directions `60° a`. -/
theorem gw_wave {w : IntWave} (hw : WOK K s w) {β : ℝ} (hs : Real.sin (3 * β) ≠ 0) :
    gw (S04.chg s w.toCoef) β = ((gpart K fI w β : ℂ) + (gpart K fN w β : ℂ) * Complex.I) * (Complex.exp ((phase 1 β w.p.natAbs (wv w) : ℝ) * Complex.I) - 1) := by
  rw [w_gw hw, w_V hw, WaveCoef.W_e _ hs, WaveCoef.E_half, w_kappa hw, w_gpart, w_gpart, w_neg, show w_S fI w β = w_S Prod.snd w β from rfl]
  have h := w_alg (lam K w) (w_S Prod.fst w β) (w_S Prod.snd w β) (Real.sin (π * inner ℝ w.toCoef.k (e β)) : ℝ) (Real.cos (π * inner ℝ w.toCoef.k (e β)) : ℝ)
    (by exact_mod_cast Real.sin_sq_add_cos_sq _)
  push_cast at h ⊢
  linear_combination h

theorem w_J (w : IntWave) {a : ℕ} (ha : a < 6) : inner ℝ w.toCoef.k (J (e (π / 3 * a))) = (((jas w).getD a 0 : ℤ) : ℝ) * (√3 / 3) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hd : ∀ x : ℝ, x / √3 = x * (√3 / 3) := fun x => by
    rw [div_eq_iff (by positivity)]
    linear_combination (-x / 3) * h3
  have h : inner ℝ w.toCoef.k (J (e (π / 3 * a))) = -(w.p * Real.sin (π / 3 * a)) + (2 * w.q - w.p) / √3 * Real.cos (π / 3 * a) := by
    rw [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, mul_neg]
    rfl
  have C := Real.cos_pi_div_three
  have S := Real.sin_pi_div_three
  rw [h, hd]
  interval_cases a
  · rw [show π / 3 * ((0 : ℕ) : ℝ) = 0 by simp, Real.cos_zero, Real.sin_zero, show (jas w).getD 0 0 = 2 * w.q - w.p from rfl]
    push_cast; ring
  · rw [show π / 3 * ((1 : ℕ) : ℝ) = π / 3 by simp, C, S, show (jas w).getD 1 0 = w.q - 2 * w.p from rfl]
    push_cast; ring
  · rw [show π / 3 * ((2 : ℕ) : ℝ) = π - π / 3 by push_cast; ring, Real.cos_pi_sub, Real.sin_pi_sub, C, S, show (jas w).getD 2 0 = -w.p - w.q from rfl]
    push_cast; ring
  · rw [show π / 3 * ((3 : ℕ) : ℝ) = π by push_cast; ring, Real.cos_pi, Real.sin_pi, show (jas w).getD 3 0 = w.p - 2 * w.q from rfl]
    push_cast; ring
  · rw [show π / 3 * ((4 : ℕ) : ℝ) = π / 3 + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi, C, S, show (jas w).getD 4 0 = 2 * w.p - w.q from rfl]
    push_cast; ring
  · rw [show π / 3 * ((5 : ℕ) : ℝ) = 2 * π - π / 3 by push_cast; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, C, S, show (jas w).getD 5 0 = w.p + w.q from rfl]
    push_cast; ring

theorem w_pi : π / √3 = π * √3 / 3 := by
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-π) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- **Piece 4b.** `g_k` at the directions `60° a`, where `V = 1`. -/
theorem gw_pole {w : IntWave} (hw : WOK K s w) {a : ℕ} (ha : a < 6) :
    gw (S04.chg s w.toCoef) (π / 3 * a) = (poleV K w w.c.1 a : ℂ) + (poleV K w w.c.2 a : ℂ) * Complex.I ∧ Complex.exp ((phase 1 (π / 3 * a) w.p.natAbs (wv w) : ℝ) * Complex.I) = 1 := by
  have hs : Real.sin (3 * (π / 3 * a)) = 0 := by
    rw [show 3 * (π / 3 * (a : ℝ)) = (a : ℕ) * π by ring]
    exact Real.sin_nat_mul_pi a
  have hθ : Real.sin (π * inner ℝ w.toCoef.k (e (π / 3 * a))) = 0 := sin_pi_inner_row w.toCoef.k_mem hs
  have hc := Real.sin_sq_add_cos_sq (π * inner ℝ w.toCoef.k (e (π / 3 * a)))
  rw [hθ] at hc
  have hcc : ((Real.cos (π * inner ℝ w.toCoef.k (e (π / 3 * a))) : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow]
    norm_cast
    linarith
  rw [w_gw hw, w_V hw, WaveCoef.W_row _ hs, WaveCoef.E_half, hθ, w_J w ha, show w.toCoef.c = coef20 w.c from rfl, w_c20, poleV, poleV, w_pi]
  generalize Real.cos (π * inner ℝ w.toCoef.k (e (π / 3 * a))) = X at *
  generalize (jas w).getD a 0 = j
  push_cast
  constructor
  · linear_combination (lam K w : ℂ) * (((w.c.1 : ℂ) + (w.c.2 : ℂ) * Complex.I) / 2 ^ 20) * (π * (j * ((√3 : ℝ) / 3))) * hcc
  · linear_combination hcc

end E99Hoop.Slim.S02.Kn
