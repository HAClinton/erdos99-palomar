module

public import E99Hoop.Wave.Single

@[expose] public section

/-!
# Size and smoothness of one wave (CHAIN2 Proposition 3.3 (d))

* `exists_phi_bdd`: `|Φ(p, q)| ≤ C` for `|q - p| ≤ 2`;
* `exists_phi_lip`: `|Φ(p, q) - Φ(p', q')| ≤ C(|p - p'| + |q - q'|)` for segments with lengths in [3/4, 5/4].
No compactness of a quotient is used: the bracket of (3.4) is a smooth function of `q - p` on an annulus, and `E` is Lipschitz.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

theorem norm_smul_add_J (a b : ℝ) (v : ℝ²) : ‖a • v + b • J v‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord]
  ring

theorem step_coef {v : ℝ²} (h : ‖v‖ ≤ 2) :
    ((1 / 2 : ℝ) ^ 2 + (√(1 - ‖v‖ ^ 2 / 4) / ‖v‖) ^ 2) * ‖v‖ ^ 2 ≤ 1 := by
  have h0 := norm_nonneg v
  by_cases hv : ‖v‖ = 0
  · rw [hv]; norm_num
  · have h1 : 0 ≤ 1 - ‖v‖ ^ 2 / 4 := by nlinarith
    rw [div_pow (√(1 - ‖v‖ ^ 2 / 4)), Real.sq_sqrt h1, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hv)]
    linarith

theorem norm_stepL_le {v : ℝ²} (h : ‖v‖ ≤ 2) : ‖stepL v‖ ≤ 1 := by
  have h1 : ‖stepL v‖ ^ 2 ≤ 1 := by rw [stepL, norm_smul_add_J]; exact step_coef h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

theorem norm_stepR_le {v : ℝ²} (h : ‖v‖ ≤ 2) : ‖stepR v‖ ≤ 1 := by
  have h1 : ‖stepR v‖ ^ 2 ≤ 1 := by
    rw [stepR, sub_eq_add_neg, ← neg_smul, norm_smul_add_J, neg_sq]; exact step_coef h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

theorem contDiff_J {n : WithTop ℕ∞} : ContDiff ℝ n J := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_euclidean.1 contDiff_id 1).neg
  · exact contDiff_euclidean.1 contDiff_id 0

theorem contDiffAt_stepCoef {v : ℝ²} (h0 : v ≠ 0) (h2 : ‖v‖ < 2) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun v : ℝ² => √(1 - ‖v‖ ^ 2 / 4) / ‖v‖) v := by
  have h1 : ContDiffAt ℝ n (fun v : ℝ² => ‖v‖) v := contDiffAt_norm ℝ h0
  have h3 : ContDiffAt ℝ n (fun v : ℝ² => 1 - ‖v‖ ^ 2 / 4) v := contDiffAt_const.sub ((h1.pow 2).div_const 4)
  refine (h3.sqrt ?_).div h1 (norm_ne_zero_iff.2 h0)
  have := norm_nonneg v
  nlinarith

theorem contDiffAt_stepL {v : ℝ²} (h0 : v ≠ 0) (h2 : ‖v‖ < 2) {n : WithTop ℕ∞} : ContDiffAt ℝ n stepL v :=
  (contDiffAt_id.const_smul (1 / 2 : ℝ)).add ((contDiffAt_stepCoef h0 h2).smul contDiff_J.contDiffAt)

theorem contDiffAt_stepR {v : ℝ²} (h0 : v ≠ 0) (h2 : ‖v‖ < 2) {n : WithTop ℕ∞} : ContDiffAt ℝ n stepR v :=
  (contDiffAt_id.const_smul (1 / 2 : ℝ)).sub ((contDiffAt_stepCoef h0 h2).smul contDiff_J.contDiffAt)

theorem contDiff_ofReal_comp {n : WithTop ℕ∞} {f : ℝ² → ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun u => ((f u : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf

namespace WaveCoef

variable (w : WaveCoef)

theorem contDiff_inner_k {n : WithTop ℕ∞} : ContDiff ℝ n fun u : ℝ² => π * inner ℝ w.k u :=
  contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)

theorem contDiff_trigU {n : WithTop ℕ∞} : ContDiff ℝ n w.trigU := by
  have hz : ContDiff ℝ n fun u : ℝ² => (⟨u 0, u 1⟩ : ℂ) := by
    have h : (fun u : ℝ² => (⟨u 0, u 1⟩ : ℂ)) = fun u : ℝ² => ((u 0 : ℝ) : ℂ) + ((u 1 : ℝ) : ℂ) * Complex.I := by
      funext u
      apply Complex.ext <;> simp
    rw [h]
    exact (contDiff_ofReal_comp (contDiff_euclidean.1 contDiff_id 0)).add
      ((contDiff_ofReal_comp (contDiff_euclidean.1 contDiff_id 1)).mul contDiff_const)
  unfold trigU
  refine ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ n fun u : ℝ² => ((⟨u 0, u 1⟩ : ℂ) ^ (6 * (j + 1))).re := Complex.reCLM.contDiff.comp (hz.pow (6 * (j + 1)))
  have h2 : ContDiff ℝ n fun u : ℝ² => ((⟨u 0, u 1⟩ : ℂ) ^ (6 * (j + 1))).im := Complex.imCLM.contDiff.comp (hz.pow (6 * (j + 1)))
  exact (contDiff_const.mul (contDiff_ofReal_comp h1)).add (contDiff_const.mul (contDiff_ofReal_comp h2))

theorem contDiff_W {n : WithTop ℕ∞} : ContDiff ℝ n w.W :=
  (contDiff_const.mul (contDiff_ofReal_comp (contDiff_polK w.k))).add
    (w.contDiff_trigU.mul (contDiff_ofReal_comp (Real.contDiff_sin.comp w.contDiff_inner_k)))

theorem contDiffAt_shape {v : ℝ²} (h0 : v ≠ 0) (h2 : ‖v‖ < 2) {n : WithTop ℕ∞} : ContDiffAt ℝ n w.shape v := by
  have hc : ContDiff ℝ n fun u : ℝ² => ((Real.cos (π * inner ℝ w.k u) : ℝ) : ℂ) :=
    contDiff_ofReal_comp (Real.contDiff_cos.comp w.contDiff_inner_k)
  have hL := contDiffAt_stepL h0 h2 (n := n)
  have hR := contDiffAt_stepR h0 h2 (n := n)
  exact ((w.contDiff_W.contDiffAt.comp v hL).mul (hc.contDiffAt.comp v hR)).add
    ((w.contDiff_W.contDiffAt.comp v hR).mul (hc.contDiffAt.comp v hL))

theorem exists_W_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ², ‖u‖ ≤ 1 → ‖w.W u‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ²) 1).exists_bound_of_continuousOn (w.contDiff_W (n := 0)).continuous.continuousOn
  have h : ∀ u : ℝ², ‖u‖ ≤ 1 → ‖w.W u‖ ≤ M := fun u hu => hM u (by simpa using hu)
  exact ⟨M, (norm_nonneg _).trans (h 0 (by simp)), h⟩

theorem exists_shape_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ², ‖v‖ ≤ 2 → ‖w.shape v‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := w.exists_W_bdd
  have hc : ∀ x : ℝ, ‖((Real.cos x : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one x
  have hm : ∀ (z : ℂ) (x : ℝ), ‖z‖ ≤ M → ‖z * ((Real.cos x : ℝ) : ℂ)‖ ≤ M := fun z x hz => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hc x)).trans hz
  refine ⟨M + M, by linarith, fun v hv => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · exact hm _ _ (hM _ (norm_stepL_le hv))
  · exact hm _ _ (hM _ (norm_stepR_le hv))

/-- **Proposition 3.3 (d), size.** -/
theorem exists_phi_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p q : ℝ², dist p q ≤ 2 → |w.phi p q| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := w.exists_shape_bdd
  refine ⟨M, hM0, fun p q h => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_E, mul_one]
  exact hM _ (by rwa [← dist_eq_norm, dist_comm])

theorem norm_E_sub_le (x y : ℝ²) : ‖w.E x - w.E y‖ ≤ 2 * π * ‖w.k‖ * ‖x - y‖ := by
  have h1 : w.E x = w.E y * w.E (x - y) := by rw [← E_add]; congr 1; abel
  have h2 : w.E x - w.E y = w.E y * (w.E (x - y) - 1) := by rw [h1]; ring
  rw [h2, norm_mul, norm_E, one_mul, E, mul_comm ((_ : ℝ) : ℂ) Complex.I]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), mul_assoc (2 * π) ‖w.k‖]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)

theorem exists_shape_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ v v' : ℝ², ‖v‖ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) → ‖v'‖ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) →
    ‖w.shape v - w.shape v'‖ ≤ K * ‖v - v'‖ := by
  have hcomp : IsCompact {v : ℝ² | ‖v‖ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)} := by
    refine (isCompact_closedBall (0 : ℝ²) (5 / 4)).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) ?_
    intro v hv
    simpa using hv.2
  have hloc : LocallyLipschitzOn {v : ℝ² | ‖v‖ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)} w.shape := by
    intro v hv
    have h0 : v ≠ 0 := by
      rintro rfl
      have := hv.1
      rw [norm_zero] at this
      norm_num at this
    obtain ⟨K, t, ht, hK⟩ := (w.contDiffAt_shape h0 (hv.2.trans_lt (by norm_num)) (n := 1)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hcomp
  refine ⟨K, K.2, fun v v' hv hv' => ?_⟩
  have := hK.dist_le_mul v hv v' hv'
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- **Proposition 3.3 (d), smoothness.** -/
theorem exists_phi_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ p q p' q' : ℝ², dist p q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) →
    dist p' q' ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) → |w.phi p q - w.phi p' q'| ≤ C * (dist p p' + dist q q') := by
  obtain ⟨M, hM0, hM⟩ := w.exists_shape_bdd
  obtain ⟨K, hK0, hK⟩ := w.exists_shape_lip
  refine ⟨K + M * (2 * π * ‖w.k‖), add_nonneg hK0 (mul_nonneg hM0 (by positivity)), fun p q p' q' h h' => ?_⟩
  rw [dist_comm, dist_eq_norm] at h h'
  have h2 : ‖q' - p'‖ ≤ 2 := h'.2.trans (by norm_num)
  have e1 : w.phi p q - w.phi p' q' = ((w.shape (q - p) - w.shape (q' - p')) * w.E ((1 / 2 : ℝ) • (p + q)) +
      w.shape (q' - p') * (w.E ((1 / 2 : ℝ) • (p + q)) - w.E ((1 / 2 : ℝ) • (p' + q')))).re := by
    rw [phi, phi, ← Complex.sub_re]
    congr 1
    ring
  have d1 : ‖(q - p) - (q' - p')‖ ≤ dist p p' + dist q q' := by
    rw [dist_eq_norm, dist_eq_norm, show (q - p) - (q' - p') = (q - q') - (p - p') by abel, add_comm]
    exact norm_sub_le _ _
  have d2 : ‖(1 / 2 : ℝ) • (p + q) - (1 / 2 : ℝ) • (p' + q')‖ ≤ dist p p' + dist q q' := by
    rw [← smul_sub, norm_smul, show (p + q) - (p' + q') = (p - p') + (q - q') by abel, dist_eq_norm, dist_eq_norm]
    have h3 := norm_add_le (p - p') (q - q')
    have h4 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [h4]
    linarith [norm_nonneg (p - p'), norm_nonneg (q - q')]
  rw [e1]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_mul, norm_E, mul_one, add_mul]
  refine add_le_add ((hK _ _ h h').trans (mul_le_mul_of_nonneg_left d1 hK0)) ?_
  rw [mul_assoc]
  refine mul_le_mul (hM _ h2) ((w.norm_E_sub_le _ _).trans ?_) (norm_nonneg _) hM0
  exact mul_le_mul_of_nonneg_left d2 (by positivity)

end WaveCoef

end

end E99Hoop
