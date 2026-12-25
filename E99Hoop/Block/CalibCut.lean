module

public import E99Hoop.Block.CalibRim

@[expose] public section

/-!
# The calibration: the test function (helper C of Lean push HBLK)

With `d = ι lam`: `cut z = chi (pos z) * psi (lvl z)`, where `chi` is 1 on `[d, lam - d]` and 0 near the ends, `psi` rises from 0 to 1 between the
levels `-2 d` and `-d` (the strip), stays 1 up to the level 1/2 and is 0 from 3/4 on. It is a test function on `G'` (`cut_isTest`).

`integral_main`: `∫_G chi * psi' ≥ lam - 2 d`. `integral_ends`: `∫_G |chi'| * psi ≤ 6 d`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block.Ca

noncomputable section

/-- The cut-off along the rim. -/
def chi (d lam t : ℝ) : ℝ := up (d / 2) d t * (1 - up (lam - d) (lam - d / 2) t)

/-- The cut-off across the rim. -/
def psi (d t : ℝ) : ℝ := up (-(2 * d)) (-d) t * (1 - up (1 / 2) (3 / 4) t)

/-- The test function. -/
def cut (φ d lam : ℝ) (z : ℝ²) : ℝ := chi d lam (pos 0 φ z) * psi d (lvl 0 φ z)

variable {d lam t : ℝ}

theorem chi_contDiff (d lam : ℝ) : ContDiff ℝ 1 (chi d lam) := (up_contDiff _ _).mul (contDiff_const.sub (up_contDiff _ _))

theorem psi_contDiff (d : ℝ) : ContDiff ℝ 1 (psi d) := (up_contDiff _ _).mul (contDiff_const.sub (up_contDiff _ _))

theorem chi_nonneg (d lam t : ℝ) : 0 ≤ chi d lam t := mul_nonneg (up_nonneg _ _ _) (sub_nonneg.2 (up_le_one _ _ _))

theorem psi_nonneg (d t : ℝ) : 0 ≤ psi d t := mul_nonneg (up_nonneg _ _ _) (sub_nonneg.2 (up_le_one _ _ _))

theorem chi_le_one (d lam t : ℝ) : chi d lam t ≤ 1 :=
  mul_le_one₀ (up_le_one _ _ _) (sub_nonneg.2 (up_le_one _ _ _)) (by linarith [up_nonneg (lam - d) (lam - d / 2) t])

theorem psi_le_one (d t : ℝ) : psi d t ≤ 1 :=
  mul_le_one₀ (up_le_one _ _ _) (sub_nonneg.2 (up_le_one _ _ _)) (by linarith [up_nonneg (1 / 2) (3 / 4) t])

theorem chi_zero (hd : 0 < d) (h : t ≤ d / 2 ∨ lam - d / 2 ≤ t) : chi d lam t = 0 := by
  rcases h with h | h
  · rw [chi, up_zero (by linarith) h, zero_mul]
  · rw [chi, up_one (a := lam - d) (by linarith) h, sub_self, mul_zero]

theorem psi_zero (hd : 0 < d) (h : t ≤ -(2 * d) ∨ 3 / 4 ≤ t) : psi d t = 0 := by
  rcases h with h | h
  · rw [psi, up_zero (by linarith) h, zero_mul]
  · rw [psi, up_one (a := 1 / 2) (by norm_num) h, sub_self, mul_zero]

theorem chi_one (hd : 0 < d) (h1 : d ≤ t) (h2 : t ≤ lam - d) : chi d lam t = 1 := by
  rw [chi, up_one (by linarith) h1, up_zero (by linarith) h2, sub_zero, mul_one]

theorem deriv_psi (h : t < 0) : deriv (psi d) t = deriv (up (-(2 * d)) (-d)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [gt_mem_nhds h] with s hs
  rw [psi, up_zero (a := 1 / 2) (by norm_num) (by linarith), sub_zero, mul_one]

theorem abs_deriv_chi (hd : 0 < d) (t : ℝ) : |deriv (chi d lam) t| ≤ deriv (up (d / 2) d) t + deriv (up (lam - d) (lam - d / 2)) t := by
  have h1 := (up_diff (d / 2) d t).hasDerivAt.mul ((up_diff (lam - d) (lam - d / 2) t).hasDerivAt.const_sub 1)
  have h2 : deriv (chi d lam) t = deriv (up (d / 2) d) t * (1 - up (lam - d) (lam - d / 2) t) + up (d / 2) d t * -deriv (up (lam - d) (lam - d / 2)) t :=
    h1.deriv
  have a1 := deriv_up_nonneg (show d / 2 < d by linarith) t
  have a2 := deriv_up_nonneg (show lam - d < lam - d / 2 by linarith) t
  have b1 := up_nonneg (d / 2) d t
  have b2 := up_le_one (d / 2) d t
  have b3 := up_nonneg (lam - d) (lam - d / 2) t
  have b4 := up_le_one (lam - d) (lam - d / 2) t
  rw [h2, abs_le]
  constructor <;> nlinarith

theorem integral_abs_deriv_chi (hd : 0 < d) (hl : 2 * d ≤ lam) : ∫ t in Set.Ioo 0 lam, |deriv (chi d lam) t| ≤ 2 := by
  have h1 : Continuous (deriv (chi d lam)) := (chi_contDiff d lam).continuous_deriv le_rfl
  have c1 := deriv_up_continuous (d / 2) d
  have c2 := deriv_up_continuous (lam - d) (lam - d / 2)
  calc ∫ t in Set.Ioo 0 lam, |deriv (chi d lam) t|
      ≤ ∫ t in Set.Ioo 0 lam, (deriv (up (d / 2) d) t + deriv (up (lam - d) (lam - d / 2)) t) :=
        setIntegral_mono (integrable_Ioo h1.abs _ _) (integrable_Ioo (c1.add c2) _ _) (abs_deriv_chi hd)
    _ = 2 := by
        rw [integral_add (integrable_Ioo c1 _ _) (integrable_Ioo c2 _ _), integral_deriv (up_contDiff _ _) (by linarith),
          integral_deriv (up_contDiff _ _) (by linarith), up_one (by linarith) (by linarith), up_zero (by linarith) (by linarith),
          up_one (by linarith) (by linarith), up_zero (by linarith) (by linarith)]
        norm_num

theorem integral_chi (hd : 0 < d) (hl : 2 * d ≤ lam) : lam - 2 * d ≤ ∫ t in Set.Ioo 0 lam, chi d lam t := by
  have h1 : ∫ t in Set.Icc d (lam - d), chi d lam t = lam - 2 * d := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1 : ℝ)) fun t ht => chi_one hd ht.1 ht.2, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [← h1]
  refine setIntegral_mono_set (integrable_Ioo (chi_contDiff d lam).continuous _ _) (ae_of_all _ (chi_nonneg d lam)) ?_
  exact ae_of_all _ fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem psi_at_zero (hd : 0 < d) : psi d 0 = 1 := by
  rw [psi, up_one (a := -(2 * d)) (b := -d) (by linarith) (by linarith), up_zero (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num), sub_zero, mul_one]

theorem integral_deriv_psi (hd : 0 < d) : ∫ t in Set.Ioo (-(3 * d)) 0, deriv (psi d) t = 1 := by
  rw [integral_deriv (psi_contDiff d) (by linarith), psi_at_zero hd, psi_zero (t := -(3 * d)) hd (Or.inl (by linarith)), sub_zero]

theorem integral_psi (hd : 0 < d) : ∫ t in Set.Ioo (-(3 * d)) 0, psi d t ≤ 3 * d := by
  calc ∫ t in Set.Ioo (-(3 * d)) 0, psi d t ≤ ∫ _t in Set.Ioo (-(3 * d)) 0, (1 : ℝ) :=
        setIntegral_mono (integrable_Ioo (psi_contDiff d).continuous _ _) (integrable_Ioo continuous_const _ _) (psi_le_one d)
    _ = 3 * d := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]
        ring

/-- **The main term**: the strip sees the whole rise of `psi`. -/
theorem integral_main (φ : ℝ) (hd : 0 < d) (hl : 2 * d ≤ lam) :
    lam - 2 * d ≤ ∫ z in rect φ 0 lam (-(3 * d)) 0, chi d lam (pos 0 φ z) * deriv (psi d) (lvl 0 φ z) := by
  rw [integral_rect φ _ _ _ _ (chi_contDiff d lam).continuous ((psi_contDiff d).continuous_deriv le_rfl), integral_deriv_psi hd, mul_one]
  exact integral_chi hd hl

/-- **The ends** cost at most `6 d`. -/
theorem integral_ends (φ : ℝ) (hd : 0 < d) (hl : 2 * d ≤ lam) :
    ∫ z in rect φ 0 lam (-(3 * d)) 0, |deriv (chi d lam) (pos 0 φ z)| * psi d (lvl 0 φ z) ≤ 6 * d := by
  rw [integral_rect φ _ _ _ _ (f := fun t => |deriv (chi d lam) t|) ((chi_contDiff d lam).continuous_deriv le_rfl).abs (psi_contDiff d).continuous]
  have h1 := integral_abs_deriv_chi hd hl
  have h2 := integral_psi hd
  have h3 : 0 ≤ ∫ t in Set.Ioo (-(3 * d)) 0, psi d t := integral_nonneg (psi_nonneg d)
  nlinarith

theorem hasFDerivAt_pos (φ : ℝ) (z : ℝ²) : HasFDerivAt (pos 0 φ) (innerSL ℝ (e φ)) z := by
  have h : pos 0 φ = fun z => innerSL ℝ (e φ) z := by
    ext z
    rw [pos, sub_zero, real_inner_comm, innerSL_apply_apply]
  rw [h]
  exact (innerSL ℝ (e φ)).hasFDerivAt

theorem hasFDerivAt_lvl (φ : ℝ) (z : ℝ²) : HasFDerivAt (lvl 0 φ) (innerSL ℝ (e (φ + π / 2))) z := hasFDerivAt_pos (φ + π / 2) z

theorem contDiff_pos (φ : ℝ) : ContDiff ℝ 1 (pos 0 φ) := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

theorem cut_contDiff (φ d lam : ℝ) : ContDiff ℝ 1 (cut φ d lam) :=
  ((chi_contDiff d lam).comp (contDiff_pos φ)).mul ((psi_contDiff d).comp (contDiff_pos (φ + π / 2)))

/-- The derivative of the test function in the direction `v`. -/
theorem fderiv_cut (φ d lam : ℝ) (z v : ℝ²) : fderiv ℝ (cut φ d lam) z v =
    inner ℝ v (e φ) * (deriv (chi d lam) (pos 0 φ z) * psi d (lvl 0 φ z)) +
      inner ℝ v (e (φ + π / 2)) * (chi d lam (pos 0 φ z) * deriv (psi d) (lvl 0 φ z)) := by
  have h1 := (((chi_contDiff d lam).differentiable one_ne_zero) (pos 0 φ z)).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_pos φ z)
  have h2 := (((psi_contDiff d).differentiable one_ne_zero) (lvl 0 φ z)).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_lvl φ z)
  have h3 : fderiv ℝ (cut φ d lam) z = _ := (h1.mul h2).fderiv
  rw [h3]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply]
  rw [real_inner_comm v (e φ), real_inner_comm v (e (φ + π / 2))]
  ring

/-- **The test function.** -/
theorem cut_isTest (S : Runs) {ι : ℝ} (hι : 0 < ι) : Dens.IsTest (S.G' ι) (cut S.φ (ι * S.lam) S.lam) := by
  have hd : 0 < ι * S.lam := mul_pos hι S.lam_pos
  set d := ι * S.lam with hdd
  have h1 : tsupport (cut S.φ d S.lam) ⊆ {z | pos 0 S.φ z ∈ Set.Icc (d / 2) (S.lam - d / 2) ∧ lvl 0 S.φ z ∈ Set.Icc (-(2 * d)) (3 / 4)} := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_Icc.preimage (continuous_pos _)).inter (isClosed_Icc.preimage (continuous_lvl _)))
    rw [Function.mem_support, cut, mul_ne_zero_iff] at hz
    constructor
    · by_contra h
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      exact hz.1 (chi_zero hd (h.imp le_of_lt le_of_lt))
    · by_contra h
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      exact hz.2 (psi_zero hd (h.imp le_of_lt le_of_lt))
  have h2 : tsupport (cut S.φ d S.lam) ⊆ S.G' ι := by
    intro z hz
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h1 hz
    exact ⟨by linarith, by linarith, by rw [mul_assoc]; linarith, by linarith⟩
  exact ⟨cut_contDiff _ _ _, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((bounded_G' S ι).subset h2), h2⟩

theorem cut_nonneg (φ d lam : ℝ) (z : ℝ²) : 0 ≤ cut φ d lam z := mul_nonneg (chi_nonneg _ _ _) (psi_nonneg _ _)

theorem cut_le_one (φ d lam : ℝ) (z : ℝ²) : cut φ d lam z ≤ 1 := mul_le_one₀ (chi_le_one _ _ _) (psi_nonneg _ _) (psi_le_one _ _)

/-- The divergence of a function times a constant vector. -/
theorem divg_smul_const {f : ℝ² → ℝ} (hf : Differentiable ℝ f) (v z : ℝ²) : Dens.divg (fun z => f z • v) z = fderiv ℝ f z v := by
  have h1 : fderiv ℝ (fun z => f z • v) z = (fderiv ℝ f z).smulRight v := ((hf z).hasFDerivAt.smul_const v).fderiv
  have h2 : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext k
    fin_cases k <;> simp
  rw [Dens.divg, h1, Fin.sum_univ_two]
  conv_rhs => rw [h2]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul, map_add, map_smul]
  ring

end

end E99Hoop.Block.Ca
