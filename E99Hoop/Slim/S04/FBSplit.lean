module

public import E99Hoop.Slim.S04.FB

@[expose] public section

/-!
# One wave split in two

`RowOK` (`E99Hoop/Sound/BoundsWave.lean`) asks that no coefficient of a line is over 32768 in modulus. Where one is, the check runs over a list with that
wave split in halves (`IsSum`); `stepBounds_split` carries the constants back to the table, by the triangle inequality.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds

namespace E99Hoop.Slim.S04.FB_

/- ### One wave split in two -/

/-- `r` is the sum of `a` and `b`, waves of the same frequency with three harmonics. -/
def IsSum (r a b : IntWave) : Prop :=
  (a.p = r.p ∧ a.q = r.q ∧ b.p = r.p ∧ b.q = r.q) ∧ (r.α.length = 3 ∧ a.α.length = 3 ∧ b.α.length = 3) ∧
    (r.c.1 = a.c.1 + b.c.1 ∧ r.c.2 = a.c.2 + b.c.2) ∧
    (∀ j < 3, (r.α.getD j (0, 0)).1 = (a.α.getD j (0, 0)).1 + (b.α.getD j (0, 0)).1 ∧
      (r.α.getD j (0, 0)).2 = (a.α.getD j (0, 0)).2 + (b.α.getD j (0, 0)).2) ∧
    ∀ j < 3, (r.β.getD j (0, 0)).1 = (a.β.getD j (0, 0)).1 + (b.β.getD j (0, 0)).1 ∧
      (r.β.getD j (0, 0)).2 = (a.β.getD j (0, 0)).2 + (b.β.getD j (0, 0)).2

theorem coef20_sum {x y z : ℤ × ℤ} (h1 : x.1 = y.1 + z.1) (h2 : x.2 = y.2 + z.2) : coef20 x = coef20 y + coef20 z := by
  apply Complex.ext
  · simp only [coef20, Complex.add_re]
    rw [h1]
    push_cast
    ring
  · simp only [coef20, Complex.add_im]
    rw [h2]
    push_cast
    ring

variable {r a b : IntWave}

theorem IsSum.k_eq (h : IsSum r a b) : a.toCoef.k = r.toCoef.k ∧ b.toCoef.k = r.toCoef.k := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h
  constructor
  · simp only [WaveCoef.k, IntWave.toCoef, h1, h2]
  · simp only [WaveCoef.k, IntWave.toCoef, h3, h4]

theorem IsSum.trigU_eq (h : IsSum r a b) (u : ℝ²) : r.toCoef.trigU u = a.toCoef.trigU u + b.toCoef.trigU u := by
  obtain ⟨-, ⟨l0, l1, l2⟩, -, hα, hβ⟩ := h
  simp only [WaveCoef.trigU, IntWave.toCoef]
  rw [l0, l1, l2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [coef20_sum (hα j hj').1 (hα j hj').2, coef20_sum (hβ j hj').1 (hβ j hj').2]
  ring

theorem IsSum.wt_eq (h : IsSum r a b) (t : ℝ) : wt r.toCoef t = wt a.toCoef t + wt b.toCoef t := by
  have hc : r.toCoef.c = a.toCoef.c + b.toCoef.c := coef20_sum h.2.2.1.1 h.2.2.1.2
  simp only [wt, WaveCoef.W]
  rw [h.trigU_eq, h.k_eq.1, h.k_eq.2, hc]
  ring

theorem IsSum.iter (h : IsSum r a b) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (wt r.toCoef) t = iteratedDeriv j (wt a.toCoef) t + iteratedDeriv j (wt b.toCoef) t := by
  induction j generalizing t with
  | zero => simp only [iteratedDeriv_zero, h.wt_eq]
  | succ j ih =>
    have h1 := (hasDerivAt_wt a.toCoef j t).add (hasDerivAt_wt b.toCoef j t)
    rw [iteratedDeriv_succ, show iteratedDeriv j (wt r.toCoef) = fun x : ℝ => iteratedDeriv j (wt a.toCoef) x + iteratedDeriv j (wt b.toCoef) x from funext ih]
    exact h1.deriv

theorem derivSum_split (l l' : List IntWave) (h : IsSum r a b) (j i : ℕ) (t : ℝ) :
    derivSum ((l ++ r :: l').map IntWave.toCoef) j i t ≤ derivSum ((l ++ a :: b :: l').map IntWave.toCoef) j i t := by
  have hp := Real.pi_pos
  have h1 : (π * ‖r.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt r.toCoef) t‖ ≤ (π * ‖a.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt a.toCoef) t‖ +
      (π * ‖b.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt b.toCoef) t‖ := by
    rw [h.k_eq.1, h.k_eq.2, h.iter, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith

theorem derivSum_split_changed (l l' : List IntWave) (h : IsSum r a b) (j i : ℕ) (t : ℝ) :
    derivSum (((l ++ r :: l').map IntWave.toCoef).map changed) j i t ≤ derivSum (((l ++ a :: b :: l').map IntWave.toCoef).map changed) j i t := by
  have hp := Real.pi_pos
  have ea : kerB a.toCoef.p.natAbs * kerB a.toCoef.q.natAbs = kerB r.toCoef.p.natAbs * kerB r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.1, h.1.2.1]
  have eb : kerB b.toCoef.p.natAbs * kerB b.toCoef.q.natAbs = kerB r.toCoef.p.natAbs * kerB r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.2.2.1, h.1.2.2.2]
  have h1 : (π * ‖(changed r.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed r.toCoef)) t‖ ≤
      (π * ‖(changed a.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed a.toCoef)) t‖ +
      (π * ‖(changed b.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed b.toCoef)) t‖ := by
    rw [k_changed, k_changed, k_changed, iteratedDeriv_wt_changed, iteratedDeriv_wt_changed, iteratedDeriv_wt_changed, ea, eb, h.k_eq.1, h.k_eq.2, h.iter,
      add_div, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith

/-- The constants of the longer list serve the shorter one. -/
theorem stepBounds_split (l l' : List IntWave) (h : IsSum r a b) {C : StepConst} (hC : StepBounds ((l ++ a :: b :: l').map IntWave.toCoef) C) :
    StepBounds ((l ++ r :: l').map IntWave.toCoef) C := by
  have d := derivSum_split l l' h
  have d' := derivSum_split_changed l l' h
  exact ⟨fun t => (d _ _ t).trans (hC.h20 t), fun t => (d _ _ t).trans (hC.h10 t), fun t => (d _ _ t).trans (hC.h11 t), fun t => (d _ _ t).trans (hC.h02 t),
    fun t => (d _ _ t).trans (hC.h01 t), fun t => (d' _ _ t).trans (hC.k40 t), fun t => (d' _ _ t).trans (hC.k31 t), fun t => (d' _ _ t).trans (hC.k22 t),
    fun t => (d' _ _ t).trans (hC.k21 t), fun t => (d' _ _ t).trans (hC.k13 t), fun t => (d' _ _ t).trans (hC.k12 t), fun t => (d' _ _ t).trans (hC.k11 t),
    fun t => (d' _ _ t).trans (hC.k04 t), fun t => (d' _ _ t).trans (hC.k03 t), fun t => (d' _ _ t).trans (hC.k02 t), fun t => (d' _ _ t).trans (hC.k01 t)⟩

end E99Hoop.Slim.S04.FB_
