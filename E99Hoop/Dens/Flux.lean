module

public import E99Hoop.Dens.Shift
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! # P1: the flux bound

If the classes satisfy `Iso` with the constant `C`, then for finitely many vectors `v i` of length at most 1 and a test function `φ`,
`|∑ i, ∫_{E i} D φ (v i)| ≤ C₁ ∫ |φ| dm` over the points that are not thin, `C₁` depending on `C` only. A point is thin when the
mass of its disks of radius `4 / (n + 1)` is `o(1 / n)`. Proof: mollify the flux at the scale `r`, integrate by parts; as the
derivative of the bump has integral 0, only the part of the disk outside its main class counts, and `Iso` bounds it.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

/-- The points at which the mass of small disks is `o(r)` (along `r = 1 / (n + 1)`). -/
def thin (m : Measure Pl) : Set Pl :=
  {x | Tendsto (fun n : ℕ => m.real (closedBall x (4 * (1 / ((n : ℝ) + 1)))) / (1 / ((n : ℝ) + 1))) atTop (𝓝 0)}

lemma measurable_mass_real (m : Measure Pl) [IsFiniteMeasure m] (r : ℝ) : Measurable fun x => m.real (closedBall x r) :=
  (measurable_mass m r).ennreal_toReal

lemma measurableSet_thin (m : Measure Pl) [IsFiniteMeasure m] : MeasurableSet (thin m) :=
  measurableSet_tendsto (𝓝 0) fun _ => (measurable_mass_real m _).div_const _

/-- A point where the mass of small disks is `o(r)` is thin. -/
lemma mem_thin_of_tendsto {m : Measure Pl} {x : Pl}
    (h : Tendsto (fun r : ℝ => m.real (closedBall x r) / r) (𝓝[>] 0) (𝓝 0)) : x ∈ thin m := by
  have h1 : Tendsto (fun n : ℕ => 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
    · exact mem_Ioi.2 (by positivity)
  have h2 := (h.comp h1).const_mul 4
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Function.comp_apply]
  field_simp

variable {ι : Type*} {G : Set Pl} {m : Measure Pl} {E : ι → Set Pl} {C : ℝ}

/-- The indicator of `A` with real values. -/
noncomputable def ind (A : Set Pl) (x : Pl) : ℝ := A.indicator (fun _ => (1 : ℝ)) x

lemma ind_nonneg (A : Set Pl) (x : Pl) : 0 ≤ ind A x := indicator_nonneg (fun _ _ => zero_le_one) x

lemma ind_le_one (A : Set Pl) (x : Pl) : ind A x ≤ 1 := indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) x

lemma ind_of_mem {A : Set Pl} {x : Pl} (h : x ∈ A) : ind A x = 1 := indicator_of_mem h _

lemma ind_of_notMem {A : Set Pl} {x : Pl} (h : x ∉ A) : ind A x = 0 := indicator_of_notMem h _

lemma measurable_ind {A : Set Pl} (hA : MeasurableSet A) : Measurable (ind A) := measurable_const.indicator hA

/-- Disjoint sets: the indicators add up to at most 1. -/
lemma sum_ind_le_one (hE : Pairwise (Function.onFun Disjoint E)) (I : Finset ι) (x : Pl) : ∑ i ∈ I, ind (E i) x ≤ 1 := by
  classical
  by_cases h : ∃ j, x ∈ E j
  · obtain ⟨j, hj⟩ := h
    have h1 : ∀ i ∈ I, i ≠ j → ind (E i) x = 0 := fun i _ hij =>
      ind_of_notMem fun hi => (Set.disjoint_left.1 (hE hij) hi) hj
    by_cases hjI : j ∈ I
    · rw [Finset.sum_eq_single_of_mem j hjI h1]
      exact ind_le_one _ _
    · rw [Finset.sum_eq_zero fun i hi => h1 i hi fun h => hjI (h ▸ hi)]
      exact zero_le_one
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => ind_of_notMem (h i)]
    exact zero_le_one

/-- The derivative of the bump against the class `A`, seen from `y` at the scale `r`. -/
noncomputable def ker (ρ : Pl → ℝ) (A : Set Pl) (r : ℝ) (v y : Pl) : ℝ :=
  ∫ w, fderiv ℝ ρ w v * ind A (y - r • w)

lemma measurable_sub_smul (y : Pl) (r : ℝ) : Measurable fun w : Pl => y - r • w :=
  (continuous_const.sub (continuous_const_smul r)).measurable

lemma ker_integrable {ρ : Pl → ℝ} (hρ : IsTest univ ρ) {A : Set Pl} (hA : MeasurableSet A) (r : ℝ) (v y : Pl) :
    Integrable fun w => fderiv ℝ ρ w v * ind A (y - r • w) :=
  (hρ.integrable_fderiv_apply v).mul_bdd (c := 1)
    ((measurable_ind hA).comp (measurable_sub_smul y r)).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _)

lemma volume_scaled (S : Set Pl) (y : Pl) {r : ℝ} (hr : 0 < r) (hS : MeasurableSet S) :
    volume.real {w : Pl | y - r • w ∈ S} = volume.real S / r ^ 2 := by
  have h1 : {w : Pl | y - r • w ∈ S} = (r • ·) ⁻¹' ((fun z => y - z) ⁻¹' S) := rfl
  rw [measureReal_def, h1, Measure.addHaar_preimage_smul _ hr.ne',
    (Measure.measurePreserving_sub_left (volume : Measure Pl) y).measure_preimage hS.nullMeasurableSet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), measureReal_def]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [abs_of_nonneg (by positivity)]
  ring

/-- At a place where one class fills the disk, the kernels of all classes add up to little. -/
lemma sum_ker_le [IsFiniteMeasure m] (hE : IsPartition G E) (hiso : Iso G m E C) (hC : 0 ≤ C) {ρ : Pl → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hρ : IsTest univ ρ) (hρL : ∀ w v : Pl, |fderiv ℝ ρ w v| ≤ (ball (0 : Pl) 1).indicator (fun _ => L) w * ‖v‖)
    (I : Finset ι) (v : ι → Pl) (hv : ∀ i, ‖v i‖ ≤ 1) {y : Pl} {r : ℝ} (hr : 0 < r) (hy : closedBall y (2 * r) ⊆ G) :
    |∑ i ∈ I, ker ρ (E i) r (v i) y| ≤ 2 * L * (Real.pi + C) *
      (m.real (closedBall y (2 * r)) / r * min 1 (m.real (closedBall y (2 * r)) / r)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hiso y r hr hy
  set b := m.real (closedBall y (2 * r)) / r with hb
  have hb0 : 0 ≤ b := by positivity
  set N : Set Pl := {w | y - r • w ∈ ball y r \ E i₀} with hN
  have hSm : MeasurableSet (ball y r \ E i₀) := isOpen_ball.measurableSet.diff (hE.meas i₀)
  have hNm : MeasurableSet N := measurable_sub_smul y r hSm
  have hNv : volume.real N = volume.real (ball y r \ E i₀) / r ^ 2 := volume_scaled _ y hr hSm
  have hNsub : N ⊆ ball (0 : Pl) 1 := by
    intro w hw
    have h1 := hw.1
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr.le] at h1
    rw [mem_ball, dist_zero_right]
    nlinarith
  have hNb : volume.real N ≤ (Real.pi + C) * (b * min 1 b) := by
    have hpi := Real.pi_pos
    rcases le_total 1 b with h1 | h1
    · rw [min_eq_left h1, mul_one]
      have h2 : volume.real N ≤ Real.pi := by
        have := measureReal_mono hNsub (measure_ball_lt_top (μ := (volume : Measure Pl))).ne
        rwa [volume_real_ball _ zero_le_one, one_pow, mul_one] at this
      nlinarith
    · rw [min_eq_right h1, hNv, div_le_iff₀ (by positivity)]
      refine hi₀.trans ?_
      have h2 : m.real (closedBall y (2 * r)) = b * r := by rw [hb]; field_simp
      rw [h2]
      have h3 : 0 ≤ (b * r) ^ 2 := sq_nonneg _
      nlinarith
  let δ : ι → ℝ := fun i => if i = i₀ then 1 else 0
  have hsum : ∑ i ∈ I, ker ρ (E i) r (v i) y =
      ∫ w, ∑ i ∈ I, fderiv ℝ ρ w (v i) * (ind (E i) (y - r • w) - δ i) := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [mul_sub]
      rw [integral_sub (ker_integrable hρ (hE.meas i) r (v i) y) ((hρ.integrable_fderiv_apply _).mul_const _), integral_mul_const,
        integral_fderiv_eq_zero hρ, zero_mul, sub_zero]
      rfl
    · intro i _
      simp_rw [mul_sub]
      exact (ker_integrable hρ (hE.meas i) r (v i) y).sub ((hρ.integrable_fderiv_apply _).mul_const _)
  have hpt : ∀ w, ‖∑ i ∈ I, fderiv ℝ ρ w (v i) * (ind (E i) (y - r • w) - δ i)‖ ≤ N.indicator (fun _ => 2 * L) w := by
    intro w
    by_cases hw : w ∈ ball (0 : Pl) 1
    · have hyw : y - r • w ∈ ball y r := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr.le]
        rw [mem_ball, dist_zero_right] at hw
        nlinarith
      by_cases hwE : y - r • w ∈ E i₀
      · have : ∑ i ∈ I, fderiv ℝ ρ w (v i) * (ind (E i) (y - r • w) - δ i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i = i₀
          · subst hi
            simp [δ, ind_of_mem hwE]
          · have : y - r • w ∉ E i := fun h => (Set.disjoint_left.1 (hE.disj hi) h) hwE
            simp [δ, hi, ind_of_notMem this]
        rw [this, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
      · rw [indicator_of_mem (show w ∈ N from ⟨hyw, hwE⟩)]
        have hf : ∀ i, |fderiv ℝ ρ w (v i)| ≤ L := by
          intro i
          have := hρL w (v i)
          rw [indicator_of_mem hw] at this
          nlinarith [hv i, norm_nonneg (v i)]
        calc ‖∑ i ∈ I, fderiv ℝ ρ w (v i) * (ind (E i) (y - r • w) - δ i)‖
            ≤ ∑ i ∈ I, ‖fderiv ℝ ρ w (v i) * (ind (E i) (y - r • w) - δ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ I, L * (ind (E i) (y - r • w) + δ i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              refine mul_le_mul (hf i) ?_ (abs_nonneg _) hL
              have h1 := ind_nonneg (E i) (y - r • w)
              have h2 : 0 ≤ δ i := by dsimp only [δ]; split_ifs <;> norm_num
              rw [abs_le]
              constructor <;> linarith
          _ = L * (∑ i ∈ I, ind (E i) (y - r • w) + ∑ i ∈ I, δ i) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ L * (1 + 1) := by
              refine mul_le_mul_of_nonneg_left (add_le_add (sum_ind_le_one hE.disj I _) ?_) hL
              dsimp only [δ]
              rw [Finset.sum_ite_eq']
              split_ifs <;> norm_num
          _ = 2 * L := by ring
    · have : ∀ i, fderiv ℝ ρ w (v i) = 0 := by
        intro i
        have := hρL w (v i)
        rw [indicator_of_notMem hw, zero_mul] at this
        exact abs_nonpos_iff.1 this
      simp only [this, zero_mul, Finset.sum_const_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hNfin : volume N ≠ ⊤ := ((measure_mono hNsub).trans_lt measure_ball_lt_top).ne
  rw [hsum, ← Real.norm_eq_abs]
  calc ‖∫ w, ∑ i ∈ I, fderiv ℝ ρ w (v i) * (ind (E i) (y - r • w) - δ i)‖
      ≤ ∫ w, N.indicator (fun _ => 2 * L) w :=
        norm_integral_le_of_norm_le ((integrable_indicator_iff hNm).2 (integrableOn_const hNfin)) (ae_of_all _ hpt)
    _ = volume.real N * (2 * L) := by rw [integral_indicator hNm, setIntegral_const, smul_eq_mul]
    _ ≤ (Real.pi + C) * (b * min 1 b) * (2 * L) := mul_le_mul_of_nonneg_right hNb (by positivity)
    _ = _ := by ring

/-- The mollified flux as an integral of the test function against the kernel. -/
lemma mollified_eq_ker {A : Set Pl} (hA : MeasurableSet A) {φ ρ : Pl → ℝ} (hφ : IsTest G φ) (hρ : IsTest univ ρ) (v : Pl) (r : ℝ) :
    Integrable (fun y => ker ρ A r v y * φ y) ∧
    r * ∫ w, ρ w * shiftInt A (fun z => fderiv ℝ φ z v) (r • w) = - ∫ y, ker ρ A r v y * φ y := by
  have hm : Measurable fun p : Pl × Pl => p.2 - r • p.1 :=
    (continuous_snd.sub (continuous_fst.const_smul r)).measurable
  have hint : Integrable (Function.uncurry fun w y : Pl => fderiv ℝ ρ w v * ind A (y - r • w) * φ y) (volume.prod volume) := by
    have h1 := (hρ.integrable_fderiv_apply v).mul_prod (hφ.integrable (volume : Measure Pl))
    have h2 := h1.mul_bdd (g := fun p : Pl × Pl => ind A (p.2 - r • p.1)) (c := 1)
      ((measurable_ind hA).comp hm).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _)
    refine h2.congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    ring
  have hk : ∀ y, ∫ w, fderiv ℝ ρ w v * ind A (y - r • w) * φ y = ker ρ A r v y * φ y := fun y => integral_mul_const _ _
  constructor
  · refine hint.integral_prod_right.congr (ae_of_all _ fun y => ?_)
    exact hk y
  · rw [mollified_flux A hφ hρ v r]
    congr 1
    calc ∫ w, fderiv ℝ ρ w v * shiftInt A φ (r • w) = ∫ w, ∫ y, fderiv ℝ ρ w v * ind A (y - r • w) * φ y := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only [mul_assoc]
          rw [integral_const_mul, shiftInt_eq_integral_indicator hA]
          rfl
      _ = ∫ y, ∫ w, fderiv ℝ ρ w v * ind A (y - r • w) * φ y := integral_integral_swap hint
      _ = _ := integral_congr_ae (ae_of_all _ hk)

/-- Fubini against `m`: a function weighted by the mass of the disk round each point. -/
lemma integral_mass_mul_le [IsFiniteMeasure m] {φ : Pl → ℝ} (hφ : IsTest G φ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ x y, |φ y| ≤ |φ x| + Λ * dist y x) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => |φ y| * (m.real (closedBall y (2 * r)) / r * min 1 (m.real (closedBall y (2 * r)) / r))) ∧
    ∫ y, |φ y| * (m.real (closedBall y (2 * r)) / r * min 1 (m.real (closedBall y (2 * r)) / r)) ≤
      4 * Real.pi * r * ∫ x, min 1 (m.real (closedBall x (4 * r)) / r) * (|φ x| + 2 * Λ * r) ∂m := by
  set q : Pl → ℝ := fun y => min 1 (m.real (closedBall y (2 * r)) / r) with hq
  have hq0 : ∀ y, 0 ≤ q y := fun y => le_min zero_le_one (by positivity)
  have hq1 : ∀ y, q y ≤ 1 := fun y => min_le_left _ _
  have hqm : Measurable q := measurable_const.min ((measurable_mass_real m _).div_const _)
  set θ : Pl → ℝ := fun x => min 1 (m.real (closedBall x (4 * r)) / r) with hθ
  have hθ0 : ∀ y, 0 ≤ θ y := fun y => le_min zero_le_one (by positivity)
  have hθ1 : ∀ y, θ y ≤ 1 := fun y => min_le_left _ _
  have hθm : Measurable θ := measurable_const.min ((measurable_mass_real m _).div_const _)
  let D : Set (Pl × Pl) := {p | dist p.2 p.1 ≤ 2 * r}
  have hD : MeasurableSet D := (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  let f : Pl → Pl → ℝ := fun y x => |φ y| * q y * D.indicator (fun _ => (1 : ℝ)) (y, x)
  have hfint : Integrable (Function.uncurry f) (volume.prod m) := by
    have h1 : Integrable (fun p : Pl × Pl => |φ p.1| * (1 : ℝ)) (volume.prod m) :=
      (hφ.integrable (volume : Measure Pl)).abs.mul_prod (integrable_const (μ := m) (1 : ℝ))
    have h2 := h1.mul_bdd (g := fun p : Pl × Pl => q p.1 * D.indicator (fun _ => (1 : ℝ)) p) (c := 1)
      ((hqm.comp measurable_fst).mul (measurable_const.indicator hD)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        have h3 : 0 ≤ D.indicator (fun _ => (1 : ℝ)) p := indicator_nonneg (fun _ _ => zero_le_one) _
        have h4 : D.indicator (fun _ => (1 : ℝ)) p ≤ 1 := indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) _
        rw [Real.norm_of_nonneg (mul_nonneg (hq0 _) h3)]
        exact mul_le_one₀ (hq1 _) h3 h4)
    refine h2.congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, f]
    ring
  have hinner : ∀ y, ∫ x, f y x ∂m = |φ y| * q y * m.real (closedBall y (2 * r)) := by
    intro y
    simp only [f]
    rw [integral_const_mul]
    congr 1
    have : (fun x => D.indicator (fun _ => (1 : ℝ)) (y, x)) = (closedBall y (2 * r)).indicator fun _ => (1 : ℝ) := by
      ext x
      rfl
    rw [this, integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  have hform : ∀ y, |φ y| * (m.real (closedBall y (2 * r)) / r * min 1 (m.real (closedBall y (2 * r)) / r)) =
      r⁻¹ * ∫ x, f y x ∂m := by
    intro y
    rw [hinner]
    simp only [hq]
    ring
  have hL : Integrable (fun y => ∫ x, f y x ∂m) := hfint.integral_prod_left
  refine ⟨by simp_rw [hform]; exact hL.const_mul _, ?_⟩
  simp_rw [hform]
  rw [integral_const_mul, integral_integral_swap hfint]
  have hbd : ∀ x, ∫ y, f y x ≤ 4 * Real.pi * r ^ 2 * (θ x * (|φ x| + 2 * Λ * r)) := by
    intro x
    have h1 : ∀ y, f y x ≤ (closedBall x (2 * r)).indicator (fun _ => θ x * (|φ x| + 2 * Λ * r)) y := by
      intro y
      by_cases hy : dist x y ≤ 2 * r
      · have hy' : y ∈ closedBall x (2 * r) := by rwa [mem_closedBall, dist_comm]
        have hyD : (y, x) ∈ D := hy
        simp only [f]
        rw [indicator_of_mem hy', indicator_of_mem hyD, mul_one, mul_comm]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (hθ0 x)
        · refine min_le_min le_rfl ?_
          gcongr
          · exact measure_ne_top _ _
          · refine closedBall_subset_closedBall' ?_
            rw [dist_comm]
            linarith
        · refine (hlip x y).trans ?_
          rw [dist_comm] at hy
          nlinarith
      · have hyD : (y, x) ∉ D := hy
        simp only [f]
        rw [indicator_of_notMem hyD, mul_zero]
        exact indicator_nonneg (fun _ _ => mul_nonneg (hθ0 x) (by positivity)) _
    calc ∫ y, f y x ≤ ∫ y, (closedBall x (2 * r)).indicator (fun _ => θ x * (|φ x| + 2 * Λ * r)) y := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) ?_ (ae_of_all _ h1)
          · exact mul_nonneg (mul_nonneg (abs_nonneg _) (hq0 _)) (indicator_nonneg (fun _ _ => zero_le_one) _)
          · exact (integrable_indicator_iff isClosed_closedBall.measurableSet).2 (integrableOn_const measure_closedBall_lt_top.ne)
      _ = _ := by
          rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
            volume_real_closedBall _ (by linarith)]
          ring
  have hR : Integrable (fun x => θ x * (|φ x| + 2 * Λ * r)) m :=
    ((hφ.integrable m).abs.add (integrable_const _)).bdd_mul (c := 1) hθm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hθ0 x)]; exact hθ1 x)
  calc r⁻¹ * ∫ x, (∫ y, f y x) ∂m ≤ r⁻¹ * ∫ x, 4 * Real.pi * r ^ 2 * (θ x * (|φ x| + 2 * Λ * r)) ∂m := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact integral_mono hfint.integral_prod_right (hR.const_mul _) hbd
    _ = _ := by
        rw [integral_const_mul]
        change _ = 4 * Real.pi * r * ∫ x, θ x * (|φ x| + 2 * Λ * r) ∂m
        field_simp

universe u

/-- **P1, the flux bound.** The constant depends on the constant of `Iso` only. -/
theorem flux_bound (C : ℝ) (hC : 0 ≤ C) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ι : Type u} {G : Set Pl} {m : Measure Pl} [IsFiniteMeasure m]
    {E : ι → Set Pl}, IsOpen G → IsPartition G E → Iso G m E C → ∀ (I : Finset ι) (v : ι → Pl), (∀ i, ‖v i‖ ≤ 1) →
    ∀ φ : Pl → ℝ, IsTest G φ → |∑ i ∈ I, ∫ z in E i, fderiv ℝ φ z (v i)| ≤ C₁ * ∫ x in (thin m)ᶜ, |φ x| ∂m := by
  obtain ⟨ρ, L, hL, hρ, -, hρ1, hρL⟩ := exists_bump
  have hpi := Real.pi_pos
  refine ⟨2 * L * (Real.pi + C) * (4 * Real.pi), by positivity, ?_⟩
  intro ι G m _ E hG hE hiso I v hv φ hφ
  set C₃ := 2 * L * (Real.pi + C) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  obtain ⟨Λ, hΛ⟩ := hφ.smooth.lipschitzWith_of_hasCompactSupport hφ.compact one_ne_zero
  have hlip : ∀ x y, |φ y| ≤ |φ x| + (Λ : ℝ) * dist y x := by
    intro x y
    have h1 := hΛ.dist_le_mul y x
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (φ y) (φ x)
    linarith
  obtain ⟨δ, hδ, hδG⟩ := hφ.compact.isCompact.exists_cthickening_subset_open hG hφ.supp
  let S : ℝ → ℝ := fun r => ∑ i ∈ I, ∫ w, ρ w * shiftInt (E i) (fun z => fderiv ℝ φ z (v i)) (r • w)
  have hS : ∀ r, 0 < r → 2 * r ≤ δ → |S r| ≤ C₃ * (4 * Real.pi) *
      ∫ x, min 1 (m.real (closedBall x (4 * r)) / r) * (|φ x| + 2 * Λ * r) ∂m := by
    intro r hr hrδ
    have h1 : r * S r = - ∫ y, (∑ i ∈ I, ker ρ (E i) r (v i) y) * φ y := by
      simp only [S, Finset.mul_sum, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => (mollified_eq_ker (hE.meas i) hφ hρ (v i) r).1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => (mollified_eq_ker (hE.meas i) hφ hρ (v i) r).2
    obtain ⟨h2, h3⟩ := integral_mass_mul_le (m := m) hφ Λ.2 hlip hr
    have h4 : |r * S r| ≤ C₃ * (4 * Real.pi * r * ∫ x, min 1 (m.real (closedBall x (4 * r)) / r) * (|φ x| + 2 * Λ * r) ∂m) := by
      rw [h1, abs_neg, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (h2.const_mul C₃) (ae_of_all _ fun y => ?_)).trans ?_
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hy : y ∈ tsupport φ
        · have hyG : closedBall y (2 * r) ⊆ G := fun z hz =>
            hδG (mem_cthickening_of_dist_le z y δ _ hy ((mem_closedBall.1 hz).trans hrδ))
          have := sum_ker_le hE hiso hC hL hρ hρL I v hv hr hyG
          calc _ ≤ _ := mul_le_mul_of_nonneg_right this (abs_nonneg _)
            _ = _ := by ring
        · rw [image_eq_zero_of_notMem_tsupport hy]
          simp
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h3 hC₃0
    rw [abs_mul, abs_of_pos hr] at h4
    refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) hr
    ring
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have hrt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimS : Tendsto (fun n => |S (r n)|) atTop (𝓝 |∑ i ∈ I, ∫ z in E i, fderiv ℝ φ z (v i)|) :=
    (tendsto_finsetSum _ fun i _ =>
      tendsto_mollified (E i) (hφ.cont_fderiv_apply (v i)) (hφ.compact_fderiv_apply (v i)) hρ hρ1 hrt).abs
  have hThm := measurableSet_thin m
  let B : ℕ → Pl → ℝ := fun n x =>
    min 1 (m.real (closedBall x (4 * r n)) / r n) * (|φ x| + 2 * Λ * r n)
  classical
  let B' : ℕ → Pl → ℝ := fun n x => if x ∈ thin m then B n x else |φ x| + 2 * Λ * r n
  have hθ0 : ∀ n x, 0 ≤ min 1 (m.real (closedBall x (4 * r n)) / r n) := fun n x =>
    le_min zero_le_one (div_nonneg measureReal_nonneg (hr0 n).le)
  have hBm : ∀ n, Measurable (B n) := fun n =>
    (measurable_const.min ((measurable_mass_real m _).div_const _)).mul (hφ.cont.abs.measurable.add_const _)
  have hB'm : ∀ n, Measurable (B' n) := fun n => Measurable.ite hThm (hBm n) (hφ.cont.abs.measurable.add_const _)
  have hr1 : ∀ n, r n ≤ 1 := fun n => by
    simp only [r]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hpos : ∀ n x, 0 ≤ |φ x| + 2 * Λ * r n := fun n x => by have := hr0 n; positivity
  have hBB : ∀ n x, B n x ≤ |φ x| + 2 * Λ * r n := fun n x =>
    mul_le_of_le_one_left (hpos n x) (min_le_left _ _)
  have hB0 : ∀ n x, 0 ≤ B n x := fun n x => mul_nonneg (hθ0 n x) (hpos n x)
  have hBB' : ∀ n x, B n x ≤ B' n x := by
    intro n x
    simp only [B']
    split_ifs
    · exact le_rfl
    · exact hBB n x
  have hdom : ∀ n x, ‖B' n x‖ ≤ |φ x| + 2 * Λ := by
    intro n x
    have h1 : |φ x| + 2 * Λ * r n ≤ |φ x| + 2 * Λ := by
      have h2 : (0 : ℝ) ≤ 2 * Λ := by positivity
      nlinarith [hr1 n]
    rw [Real.norm_of_nonneg ((hB0 n x).trans (hBB' n x))]
    simp only [B']
    split_ifs
    · exact (hBB n x).trans h1
    · exact h1
  have hdomi : Integrable (fun x => |φ x| + 2 * (Λ : ℝ)) m := (hφ.integrable m).abs.add (integrable_const _)
  have hB'i : ∀ n, Integrable (B' n) m := fun n => hdomi.mono' (hB'm n).aestronglyMeasurable (ae_of_all _ (hdom n))
  have hlimB : Tendsto (fun n => ∫ x, B' n x ∂m) atTop (𝓝 (∫ x in (thin m)ᶜ, |φ x| ∂m)) := by
    rw [← integral_indicator hThm.compl]
    refine tendsto_integral_of_dominated_convergence (fun x => |φ x| + 2 * (Λ : ℝ))
      (fun n => (hB'm n).aestronglyMeasurable) hdomi (fun n => ae_of_all _ (hdom n)) (ae_of_all _ fun x => ?_)
    have h1 : Tendsto (fun n => |φ x| + 2 * Λ * r n) atTop (𝓝 |φ x|) := by
      simpa using (hrt.const_mul (2 * (Λ : ℝ))).const_add |φ x|
    by_cases hx : x ∈ thin m
    · rw [indicator_of_notMem (show x ∉ (thin m)ᶜ from fun h => h hx)]
      simp only [B', if_pos hx, B]
      have h2 : Tendsto (fun n => min 1 (m.real (closedBall x (4 * r n)) / r n)) atTop (𝓝 (min 1 0)) :=
        tendsto_const_nhds.min hx
      rw [min_eq_right zero_le_one] at h2
      simpa using h2.mul h1
    · rw [indicator_of_mem (show x ∈ (thin m)ᶜ from hx)]
      simp only [B', if_neg hx]
      exact h1
  refine le_of_tendsto_of_tendsto hlimS (hlimB.const_mul (C₃ * (4 * Real.pi))) ?_
  have hev : ∀ᶠ n in atTop, 2 * r n ≤ δ := by
    have := (hrt.const_mul 2).eventually_le_const (u := δ) (by simpa using hδ)
    exact this
  filter_upwards [hev] with n hn
  refine (hS (r n) (hr0 n) hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact integral_mono_of_nonneg (ae_of_all _ (hB0 n)) (hB'i n) (ae_of_all _ (hBB' n))

end E99Hoop.Dens
