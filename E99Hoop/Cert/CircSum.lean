module

public import E99Hoop.Cert.Groups
public import E99Hoop.Sound.BoundsR
public import E99Hoop.Sound.BoundsA

@[expose] public section

/-!
# The sum of the moduli of the changed waves (push PAIRCERT, task H)

`gsum_R`, `gsum_A`: `Σ_k |g_k(β)| ≤ 3/10` for every direction `β`, once for each table: push HSOUND's grid of directions with one more key (order 0, weight 1). So neither the field
`gsum` of `TabOK` nor the bound `CircBd` needs a computation with the digits of a table.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert.CT

noncomputable section

open Sound Sound.Bounds in
theorem wsum_le_of {T : List IntWave} {C : StepConst} (hC : StepBounds (T.map IntWave.toCoef) C) {ns : List (ℤ × ℕ)} (hns : spans ns)
    (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (κ : Key) (hok : ∀ n ∈ ns, nodeOK T [κ] n = true) (hj : κ.j = 0) (hW : κ.W = T.map (wN 0 true))
    (hM : C.c21 * (10 / 36) * 2 ^ 21 ≤ (κ.M : ℝ)) (hc : (κ.C : ℝ) ≤ 3 / 10 * 2 ^ 64) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map changed) 0 0 t ≤ 3 / 10 := by
  have hT1 : ∀ r ∈ T, RowOK r := fun r hr => (hT r hr).1
  have dn : ∀ r : IntWave, r ∈ T → Bounds.gw 0 true r ≤ 10 / 36 * Bounds.gw 1 true r := by
    intro r hr
    have h1 := norm_k_sq r.toCoef
    rw [show ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) from (nn_cast r).symm] at h1
    have h2 : 1 ≤ nn r := by
      have := (hT r hr).2
      simp only [RowN, List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    have h3 : (1 : ℝ) ≤ nn r := by exact_mod_cast h2
    have h6 := Real.pi_gt_d4
    have h9 : 1154 / 1000 ≤ ‖r.toCoef.k‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h1]
      linarith
    have h10 : 36 / 10 ≤ π * ‖r.toCoef.k‖ := by
      norm_num at h6
      nlinarith
    have h11 : Bounds.gw 1 true r = π * ‖r.toCoef.k‖ * Bounds.gw 0 true r := by simp only [Bounds.gw]; ring
    have h12 := mul_le_mul_of_nonneg_right h10 (gw_nonneg (hT1 r hr) 0 true)
    rw [h11]
    linarith
  rw [derivSum_changed_eq_wsum T hT1]
  have h := grid hns hok hT1 (fun r hr t => polSize (hT r hr).2 t) (fun r hr => gw_nonneg (hT1 r hr) 0 true) (wN 0 true)
    (fun r hr => gw_le (hT1 r hr) 0 true) (κ := κ) (by simp) (by rw [hj]; norm_num) hW hM (fun s => by
      rw [hj]
      refine (wsum_le_wsum (10 / 36) dn (0 + 2) s).trans ?_
      have := hC.k21 s
      rw [derivSum_changed_eq_wsum T hT1] at this
      linarith) t
  rw [hj] at h
  exact le_of_mul_le_mul_right (h.trans hc) (by positivity)

theorem norm_gw (w : WaveCoef) (β : ℝ) : ‖gw w β‖ = ‖w.W (e β)‖ := by
  rw [gw, norm_mul, WaveCoef.E, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem gsum_of {T : List IntWave} (hp : GroupPerm T) (h : ∀ t : ℝ, derivSum ((T.map IntWave.toCoef).map changed) 0 0 t ≤ 3 / 10) (β : ℝ) :
    ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10 := by
  simp only [norm_gw]
  rw [sum_groupsW hp (fun w : WaveCoef => ‖w.W (e β)‖) fun w => by
    have : w.conjNeg.W (e β) = (starRingEnd ℂ) (w.W (e β)) := w.W_conjNeg (e β)
    rw [this, Complex.norm_conj]]
  refine le_trans (le_of_eq ?_) (h β)
  simp only [derivSum, pow_zero, one_mul, iteratedDeriv_zero]

/-- Order 0, weight 1, the constant `3/10`. -/
def keyR : Sound.Bounds.Key := ⟨0, Sound.Bounds.R.kc40.W, 54060000, 5534023222112865484⟩
def keyA : Sound.Bounds.Key := ⟨0, Sound.Bounds.A.kc40.W, 54060000, 5534023222112865484⟩

theorem okR : ∀ n ∈ Sound.Bounds.R.nodes, Sound.Bounds.nodeOK tableR [keyR] n = true := by decide +kernel
theorem okA : ∀ n ∈ Sound.Bounds.A.nodes, Sound.Bounds.nodeOK tableA [keyA] n = true := by decide +kernel

/-- **`Σ|g_k| ≤ 3/10` for Table R.** -/
theorem gsum_R (β : ℝ) : ((groupsW tableR).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10 :=
  gsum_of groups_perm_R (wsum_le_of Sound.stepBounds_R Sound.Bounds.R.spans_nodes Sound.Bounds.R.rows keyR okR rfl (by decide +kernel)
    (by norm_num [keyR, constR]) (by norm_num [keyR])) β
/-- **`Σ|g_k| ≤ 3/10` for Table A.** -/
theorem gsum_A (β : ℝ) : ((groupsW tableA).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10 :=
  gsum_of groups_perm_A (wsum_le_of Sound.stepBounds_A Sound.Bounds.A.spans_nodes Sound.Bounds.A.rows keyA okA rfl (by decide +kernel)
    (by norm_num [keyA, constA]) (by norm_num [keyA])) β

end

end E99Hoop.PairCert.CT
