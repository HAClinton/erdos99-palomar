module

public import E99Hoop.Basic
public import E99Hoop.Dens.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-!
# From smooth to Lipschitz functions in the flux inequality

* `tendsto_setIntegral_deriv`: if `Λ`-Lipschitz functions converge pointwise, the integrals of their derivatives over any measurable part of an interval converge;
  `tendsto_tsum_deriv`: so do the sums over countably many disjoint parts;
* `moll`: the mean of a function over a small disk with a smooth weight: smooth, with the same Lipschitz constants, also for differences;
* `rotGrad ψ`: the gradient of `ψ` turned by 90°, a field without divergence.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

noncomputable section

section weak

variable {Λ : NNReal} {a b : ℝ}

theorem integrableOn_deriv {f : ℝ → ℝ} (hf : LipschitzWith Λ f) (S : Set ℝ) : IntegrableOn (deriv f) (S ∩ Set.Ioc a b) :=
  (Measure.integrableOn_of_bounded (M := Λ) measure_Ioc_lt_top.ne (measurable_deriv f).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hf)).mono_set Set.inter_subset_right

theorem integral_deriv_Ioc {f : ℝ → ℝ} (hf : LipschitzWith Λ f) {c d : ℝ} (hcd : c ≤ d) : ∫ x in Set.Ioc c d, deriv f x = f d - f c := by
  rw [← intervalIntegral.integral_of_le hcd]
  exact hf.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub

theorem hasSum_len {ι : Type*} [Countable ι] {K : ι → Set ℝ} (hK : ∀ i, MeasurableSet (K i)) (hd : Pairwise (Function.onFun Disjoint K)) (a b : ℝ) :
    Summable fun i => volume.real (K i ∩ Set.Ioc a b) := by
  have h := hasSum_integral_iUnion (μ := volume) (f := fun _ : ℝ => (1 : ℝ)) (s := fun i => K i ∩ Set.Ioc a b)
    (fun i => (hK i).inter measurableSet_Ioc) (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left)
    ((integrableOn_const measure_Ioc_lt_top.ne).mono_set (Set.iUnion_subset fun i => Set.inter_subset_right))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  exact h.summable

theorem norm_integral_deriv_le {f : ℝ → ℝ} (hf : LipschitzWith Λ f) (S : Set ℝ) :
    ‖∫ x in S ∩ Set.Ioc a b, deriv f x‖ ≤ Λ * volume.real (S ∩ Set.Ioc a b) :=
  norm_setIntegral_le_of_norm_le_const ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top) fun _ _ => norm_deriv_le_of_lipschitz hf

theorem tendsto_tsum_deriv {ι : Type*} [Countable ι] {K : ι → Set ℝ} (hK : ∀ i, MeasurableSet (K i)) (hd : Pairwise (Function.onFun Disjoint K))
    {f : ι → ℕ → ℝ → ℝ} {g : ι → ℝ → ℝ} (hf : ∀ i n, LipschitzWith Λ (f i n))
    (h : ∀ i, Tendsto (fun n => ∫ x in K i ∩ Set.Ioc a b, deriv (f i n) x) atTop (𝓝 (∫ x in K i ∩ Set.Ioc a b, deriv (g i) x))) :
    Tendsto (fun n => ∑' i, ∫ x in K i ∩ Set.Ioc a b, deriv (f i n) x) atTop (𝓝 (∑' i, ∫ x in K i ∩ Set.Ioc a b, deriv (g i) x)) :=
  tendsto_tsum_of_dominated_convergence ((hasSum_len hK hd a b).mul_left (Λ : ℝ)) h
    (Eventually.of_forall fun n i => norm_integral_deriv_le (hf i n) _)

theorem tendsto_setIntegral_deriv {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, LipschitzWith Λ (f n)) (hg : LipschitzWith Λ g)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun n => ∫ x in S ∩ Set.Ioc a b, deriv (f n) x) atTop (𝓝 (∫ x in S ∩ Set.Ioc a b, deriv g x)) := by
  have hI : ∀ c d : ℝ, Tendsto (fun n => ∫ x in Set.Ioc c d, deriv (f n) x) atTop (𝓝 (∫ x in Set.Ioc c d, deriv g x)) := by
    intro c d
    rcases le_total c d with hcd | hcd
    · simp_rw [integral_deriv_Ioc (hf _) hcd, integral_deriv_Ioc hg hcd]
      exact (h d).sub (h c)
    · simp [Set.Ioc_eq_empty (not_lt.2 hcd)]
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => Tendsto (fun n => ∫ x in S ∩ Set.Ioc a b, deriv (f n) x) atTop (𝓝 (∫ x in S ∩ Set.Ioc a b, deriv g x)))
    ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ioc ℝ)) (isPiSystem_Ioc id id) ?_ ?_ ?_ ?_ S hS
  · simp
  · rintro _ ⟨l, u, -, rfl⟩
    simp only [Set.Ioc_inter_Ioc]
    exact hI _ _
  · intro T hT ih
    have key : ∀ F : ℝ → ℝ, LipschitzWith Λ F →
        ∫ x in Tᶜ ∩ Set.Ioc a b, deriv F x = (∫ x in Set.Ioc a b, deriv F x) - ∫ x in T ∩ Set.Ioc a b, deriv F x := by
      intro F hF
      have h1 := integral_inter_add_sdiff (μ := volume) (f := deriv F) (s := Set.Ioc a b) hT
        ((integrableOn_deriv hF Set.univ).mono_set (by rw [Set.univ_inter]))
      rw [Set.inter_comm, ← Set.sdiff_eq, Set.inter_comm T]
      linarith
    simp_rw [key _ (hf _), key _ hg]
    exact (hI a b).sub ih
  · intro K hd hK ih
    have key : ∀ F : ℝ → ℝ, LipschitzWith Λ F →
        ∫ x in (⋃ i, K i) ∩ Set.Ioc a b, deriv F x = ∑' i, ∫ x in K i ∩ Set.Ioc a b, deriv F x := by
      intro F hF
      rw [Set.iUnion_inter]
      refine (hasSum_integral_iUnion (fun i => (hK i).inter measurableSet_Ioc)
        (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left) ?_).tsum_eq.symm
      rw [← Set.iUnion_inter]
      exact integrableOn_deriv hF _
    simp_rw [key _ (hf _), key _ hg]
    exact tendsto_tsum_deriv hK hd (f := fun _ n => f n) (g := fun _ => g) (fun _ n => hf n) ih

end weak

section moll

/-- The bump at scale `1/(n+1)`. -/
def bump (n : ℕ) : ContDiffBump (0 : ℝ²) where
  rIn := 1 / (n + 1) / 2
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- The smooth mean of `ψ` at scale `1/(n+1)`. -/
def moll (n : ℕ) (ψ : ℝ² → ℝ) (z : ℝ²) : ℝ := ∫ x, (bump n).normed volume x * ψ (z - x)

variable {ψ ψ' : ℝ² → ℝ} (n : ℕ)

theorem integrable_moll (hψ : Continuous ψ) (z : ℝ²) : Integrable fun x => (bump n).normed volume x * ψ (z - x) :=
  Continuous.integrable_of_hasCompactSupport ((bump n).continuous_normed.mul (hψ.comp (continuous_const.sub continuous_id)))
    (((bump n).hasCompactSupport_normed (μ := volume)).mul_right)

theorem contDiff_moll (hψ : Continuous ψ) : ContDiff ℝ 2 (moll n ψ) := by
  have h := HasCompactSupport.contDiff_convolution_left (𝕜 := ℝ) (μ := (volume : Measure ℝ²)) (n := 2) (ContinuousLinearMap.lsmul ℝ ℝ)
    ((bump n).hasCompactSupport_normed (μ := volume)) ((bump n).contDiff_normed (μ := volume)) hψ.locallyIntegrable
  exact h

theorem moll_sub (hψ : Continuous ψ) (hψ' : Continuous ψ') (z : ℝ²) : moll n ψ z - moll n ψ' z = moll n (fun z => ψ z - ψ' z) z := by
  unfold moll
  rw [← integral_sub (integrable_moll n hψ z) (integrable_moll n hψ' z)]
  simp only [mul_sub]

/-- A weighted mean of numbers of size at most `c` on the disk of the bump has size at most `c`. -/
theorem abs_mean_le {f : ℝ² → ℝ} {c : ℝ} (h : ∀ x, ‖x‖ ≤ 1 / (n + 1) → |f x| ≤ c) : |∫ x, (bump n).normed volume x * f x| ≤ c := by
  have h1 : ∫ x, (bump n).normed volume x * c = c := by rw [integral_mul_const, (bump n).integral_normed, one_mul]
  rw [← h1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((bump n).integrable_normed.mul_const c) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg ((bump n).nonneg_normed x), Real.norm_eq_abs]
  by_cases hx : ‖x‖ ≤ 1 / (n + 1)
  · exact mul_le_mul_of_nonneg_left (h x hx) ((bump n).nonneg_normed x)
  · have : (bump n).normed volume x = 0 := by
      refine Function.notMem_support.1 fun h2 => hx ?_
      rw [(bump n).support_normed_eq, Metric.mem_ball, dist_zero_right] at h2
      exact h2.le
    rw [this, zero_mul, zero_mul]

theorem lipschitz_moll {Λ : NNReal} (hψ : LipschitzWith Λ ψ) : LipschitzWith Λ (moll n ψ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, moll, moll, ← integral_sub (integrable_moll n hψ.continuous x) (integrable_moll n hψ.continuous y)]
  simp only [← mul_sub]
  refine abs_mean_le n fun w _ => ?_
  have := hψ.dist_le_mul (x - w) (y - w)
  rwa [dist_sub_right, Real.dist_eq] at this

theorem abs_moll_sub_le {Λ : NNReal} (hψ : LipschitzWith Λ ψ) (z : ℝ²) : |moll n ψ z - ψ z| ≤ Λ * (1 / (n + 1)) := by
  have h1 : ψ z = ∫ x, (bump n).normed volume x * ψ z := by rw [integral_mul_const, (bump n).integral_normed, one_mul]
  have h2 : moll n ψ z - ψ z = ∫ x, (bump n).normed volume x * (ψ (z - x) - ψ z) := by
    conv_lhs => rw [h1, moll]
    rw [← integral_sub (integrable_moll n hψ.continuous z) ((bump n).integrable_normed.mul_const _)]
    simp only [mul_sub]
  rw [h2]
  refine abs_mean_le n fun w hw => ?_
  have h3 := hψ.dist_le_mul (z - w) z
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left hw Λ.2)

theorem tendsto_moll {Λ : NNReal} (hψ : LipschitzWith Λ ψ) (z : ℝ²) : Tendsto (fun n => moll n ψ z) atTop (𝓝 (ψ z)) := by
  have h : Tendsto (fun n : ℕ => (Λ : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Λ : ℝ)
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => abs_moll_sub_le n hψ z) h)

end moll

section rotGrad

/-- The gradient of `ψ`, turned by 90°. -/
def rotGrad (ψ : ℝ² → ℝ) (z : ℝ²) : ℝ² :=
  (-(fderiv ℝ ψ z (EuclideanSpace.single 1 1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (fderiv ℝ ψ z (EuclideanSpace.single 0 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

variable {ψ ψ' : ℝ² → ℝ}

theorem inner_rotGrad (ψ : ℝ² → ℝ) (z v : ℝ²) : (inner ℝ (rotGrad ψ z) v : ℝ) = -fderiv ℝ ψ z (J v) := by
  have h : J v = (-v 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    apply ext2 <;> simp
  rw [h, map_add, map_smul, map_smul, inner_eq, rotGrad]
  simp
  ring

theorem norm_rotGrad_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {z : ℝ²} (h : ‖fderiv ℝ ψ z‖ ≤ Λ) : ‖rotGrad ψ z‖ ≤ Λ := by
  have h1 := inner_rotGrad ψ z (rotGrad ψ z)
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 := (fderiv ℝ ψ z).le_opNorm (J (rotGrad ψ z))
  rw [norm_J, Real.norm_eq_abs] at h2
  have h3 : ‖rotGrad ψ z‖ ^ 2 ≤ Λ * ‖rotGrad ψ z‖ := by
    rw [h1]
    exact (neg_le_abs _).trans (h2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  rcases (norm_nonneg (rotGrad ψ z)).eq_or_lt with h0 | h0
  · rwa [← h0]
  · nlinarith

theorem contDiff_rotGrad (h : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (rotGrad ψ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := h.fderiv_right (by norm_num)
  unfold rotGrad
  exact ((h1.clm_apply contDiff_const).neg.smul contDiff_const).add ((h1.clm_apply contDiff_const).smul contDiff_const)

/-- The turned gradient has no divergence. -/
theorem divg_rotGrad (h : ContDiff ℝ 2 ψ) (z : ℝ²) : Dens.divg (rotGrad ψ) z = 0 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := h.fderiv_right (by norm_num)
  have h2 := (h1.differentiable one_ne_zero z).hasFDerivAt
  have h3 : ∀ v : ℝ², HasFDerivAt (fun y => fderiv ℝ ψ y v) ((fderiv ℝ (fderiv ℝ ψ) z).flip v) z := fun v => by
    have := h2.clm_apply (hasFDerivAt_const v z)
    simpa using this
  have h4 := (((h3 (EuclideanSpace.single 1 1)).neg.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((h3 (EuclideanSpace.single 0 1)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))))
  have h5 : fderiv ℝ (rotGrad ψ) z = _ := HasFDerivAt.fderiv h4
  have hs : IsSymmSndFDerivAt ℝ ψ z := h.contDiffAt.isSymmSndFDerivAt (by simp)
  have h6 := hs (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  rw [Dens.divg, Fin.sum_univ_two, h5]
  simp [h6]

theorem rotGrad_congr {z : ℝ²} (h : ψ =ᶠ[𝓝 z] ψ') : rotGrad ψ z = rotGrad ψ' z := by
  rw [rotGrad, rotGrad, h.fderiv_eq]

theorem rotGrad_sub {z : ℝ²} (h : DifferentiableAt ℝ ψ z) (h' : DifferentiableAt ℝ ψ' z) :
    rotGrad ψ z - rotGrad ψ' z = rotGrad (fun z => ψ z - ψ' z) z := by
  have h1 : fderiv ℝ (fun z => ψ z - ψ' z) z = fderiv ℝ ψ z - fderiv ℝ ψ' z := fderiv_fun_sub h h'
  simp only [rotGrad, h1, sub_apply]
  module

theorem tsupport_rotGrad (ψ : ℝ² → ℝ) : tsupport (rotGrad ψ) ⊆ tsupport ψ := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport ψ)
  by_contra h
  have h1 : fderiv ℝ ψ z = 0 := by
    by_contra h2
    exact h (support_fderiv_subset ℝ h2)
  exact hz (by simp [rotGrad, h1])

end rotGrad

end

end E99Hoop
