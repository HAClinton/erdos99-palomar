module

public import E99Hoop.Sound.Sides

@[expose] public section

/-!
# Conditions of the constants (push HSOUND)

* `Good C`: the comparison of constants behind the first bound of `longCost` (`cert/CERT_READY.md`, 6: for `B` away from 0 the direct bound lies
  below the bound that uses the evenness in `B`); `good_R`, `good_A`;
* `FourBounds ws C`: the eleven bounds `c40, …, c01` for a table `ws` itself. `StepBounds.four`: for the changed table;
  `StepBounds.four_self`: for the table, when `|p|, |q| ≤ 4`, because `0 < b_n ≤ 1` for `n ≤ 4`;
* `StepBounds.nonneg4`: the eleven constants are `≥ 0`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

/-- `3·l0 ≤ g2` and `100·g2 ≤ g4`. -/
def Good (C : StepConst) : Prop := 3 * C.l0 ≤ C.g2 ∧ 100 * C.g2 ≤ C.g4

theorem good_R : Good constR := by
  constructor <;> norm_num [StepConst.l0, StepConst.g2, StepConst.g4, StepConst.s0, StepConst.d4, constR]

theorem good_A : Good constA := by
  constructor <;> norm_num [StepConst.l0, StepConst.g2, StepConst.g4, StepConst.s0, StepConst.d4, constA]

/-- The bounds that `StepConst.d4` uses, for the table `ws`. -/
structure FourBounds (ws : List WaveCoef) (C : StepConst) : Prop where
  k40 : ∀ t : ℝ, derivSum ws 4 0 t ≤ C.c40
  k31 : ∀ t : ℝ, derivSum ws 3 1 t ≤ C.c31
  k22 : ∀ t : ℝ, derivSum ws 2 2 t ≤ C.c22
  k21 : ∀ t : ℝ, derivSum ws 2 1 t ≤ C.c21
  k13 : ∀ t : ℝ, derivSum ws 1 3 t ≤ C.c13
  k12 : ∀ t : ℝ, derivSum ws 1 2 t ≤ C.c12
  k11 : ∀ t : ℝ, derivSum ws 1 1 t ≤ C.c11
  k04 : ∀ t : ℝ, derivSum ws 0 4 t ≤ C.c04
  k03 : ∀ t : ℝ, derivSum ws 0 3 t ≤ C.c03
  k02 : ∀ t : ℝ, derivSum ws 0 2 t ≤ C.c02
  k01 : ∀ t : ℝ, derivSum ws 0 1 t ≤ C.c01

theorem StepBounds.four {ws : List WaveCoef} {C : StepConst} (h : StepBounds ws C) : FourBounds (ws.map changed) C :=
  ⟨h.k40, h.k31, h.k22, h.k21, h.k13, h.k12, h.k11, h.k04, h.k03, h.k02, h.k01⟩

theorem FourBounds.nonneg {ws : List WaveCoef} {C : StepConst} (h : FourBounds ws C) : 0 ≤ C.c40 ∧ 0 ≤ C.c31 ∧ 0 ≤ C.c22 ∧ 0 ≤ C.c21 ∧
    0 ≤ C.c13 ∧ 0 ≤ C.c12 ∧ 0 ≤ C.c11 ∧ 0 ≤ C.c04 ∧ 0 ≤ C.c03 ∧ 0 ≤ C.c02 ∧ 0 ≤ C.c01 :=
  ⟨(derivSum_nonneg ws 4 0 0).trans (h.k40 0), (derivSum_nonneg ws 3 1 0).trans (h.k31 0), (derivSum_nonneg ws 2 2 0).trans (h.k22 0),
    (derivSum_nonneg ws 2 1 0).trans (h.k21 0), (derivSum_nonneg ws 1 3 0).trans (h.k13 0), (derivSum_nonneg ws 1 2 0).trans (h.k12 0),
    (derivSum_nonneg ws 1 1 0).trans (h.k11 0), (derivSum_nonneg ws 0 4 0).trans (h.k04 0), (derivSum_nonneg ws 0 3 0).trans (h.k03 0),
    (derivSum_nonneg ws 0 2 0).trans (h.k02 0), (derivSum_nonneg ws 0 1 0).trans (h.k01 0)⟩

theorem d4_nonneg {ws : List WaveCoef} {C : StepConst} (h : FourBounds ws C) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ C.d4 r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h.nonneg
  rw [StepConst.d4]
  positivity

theorem d4_mono {ws : List WaveCoef} {C : StepConst} (h : FourBounds ws C) {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') : C.d4 r ≤ C.d4 r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h.nonneg
  rw [StepConst.d4, StepConst.d4]
  gcongr

/- ### The table itself against the changed table -/

theorem kerB_eq (n : ℕ) (a b : ℤ) (ha : ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum = a)
    (hb : ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum = b) : kerB n = (a : ℝ) / (b : ℝ) := by
  rw [kerB, ha, hb]

theorem kerB_mem {n : ℕ} (hn : n ≤ 4) : 0 < kerB n ∧ kerB n ≤ 1 := by
  have h : ∀ n ≤ 4, 0 < ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum ∧
      ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum ≤
        ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum := by decide
  obtain ⟨h1, h2⟩ := h n hn
  have h3 : (0 : ℝ) < ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum : ℤ) : ℝ) := by exact_mod_cast h1
  have h4 : ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum : ℤ) : ℝ) ≤
      ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum : ℤ) : ℝ) := by exact_mod_cast h2
  rw [kerB]
  exact ⟨div_pos h3 (h3.trans_le h4), (div_le_one (h3.trans_le h4)).2 h4⟩

theorem k_changed (w : WaveCoef) : (changed w).k = w.k := rfl

/-- The changed wave is the wave divided by a number. -/
theorem wt_changed (w : WaveCoef) (t : ℝ) : wt (changed w) t = wt w t / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
  have h1 : (changed w).trigU (e t) = w.trigU (e t) / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
    rw [WaveCoef.trigU, WaveCoef.trigU, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [changed]
    ring
  rw [wt, wt, WaveCoef.W, WaveCoef.W, h1, k_changed]
  simp only [changed]
  ring

theorem iteratedDeriv_wt_changed (w : WaveCoef) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (wt (changed w)) t = iteratedDeriv j (wt w) t / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
  induction j generalizing t with
  | zero => simp only [iteratedDeriv_zero, wt_changed]
  | succ j ih =>
    have h := (hasDerivAt_wt w j t).div_const ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ)
    rw [iteratedDeriv_succ, show iteratedDeriv j (wt (changed w)) = fun x : ℝ => iteratedDeriv j (wt w) x /
      ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) from funext ih]
    exact h.deriv

theorem derivSum_le_changed (ws : List WaveCoef) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (j i : ℕ) (t : ℝ) :
    derivSum ws j i t ≤ derivSum (ws.map changed) j i t := by
  rw [derivSum_eq, derivSum_eq, List.map_map]
  refine List.sum_le_sum fun w hw => ?_
  obtain ⟨hp0, hp1⟩ := kerB_mem (hws w hw).1
  obtain ⟨hq0, hq1⟩ := kerB_mem (hws w hw).2
  have hpq : 0 < kerB w.p.natAbs * kerB w.q.natAbs := mul_pos hp0 hq0
  have hpq1 : kerB w.p.natAbs * kerB w.q.natAbs ≤ 1 := mul_le_one₀ hp1 hq0.le hq1
  simp only [Function.comp_apply, k_changed, iteratedDeriv_wt_changed]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpq]
  have hpi := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (le_div_self (norm_nonneg _) hpq hpq1) (by positivity)

/-- For small `|p|, |q|` the eleven constants serve the table itself. -/
theorem StepBounds.four_self {ws : List WaveCoef} {C : StepConst} (h : StepBounds ws C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) :
    FourBounds ws C := by
  have k := derivSum_le_changed ws hws
  exact ⟨fun t => (k _ _ t).trans (h.k40 t), fun t => (k _ _ t).trans (h.k31 t), fun t => (k _ _ t).trans (h.k22 t),
    fun t => (k _ _ t).trans (h.k21 t), fun t => (k _ _ t).trans (h.k13 t), fun t => (k _ _ t).trans (h.k12 t),
    fun t => (k _ _ t).trans (h.k11 t), fun t => (k _ _ t).trans (h.k04 t), fun t => (k _ _ t).trans (h.k03 t),
    fun t => (k _ _ t).trans (h.k02 t), fun t => (k _ _ t).trans (h.k01 t)⟩

end

end E99Hoop.Sound
