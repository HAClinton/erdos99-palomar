module

public import E99Hoop.Dens.Flux
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-! # P2: the vector densities of the classes with respect to `m`

There are `g i ∈ L²(m; ℝ²)` with `∫_{E i} D φ v = ∫ φ ⟨v, g i⟩ dm` for all test functions `φ` and vectors `v`; almost everywhere
`∑ ‖g i‖ ≤ C₁`, all `g i` vanish at thin points, and `∑ g i = 0`. Proof: the flux bound, a Hahn-Banach extension to `L²(m)`, the
Riesz representation, then disks and Lebesgue points.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

variable {G : Set Pl} {m : Measure Pl}

lemma IsTest.memLp {φ : Pl → ℝ} (h : IsTest G φ) (p : ENNReal) [IsFiniteMeasure m] : MemLp φ p m :=
  h.cont.memLp_of_hasCompactSupport h.compact

lemma IsTest.zero : IsTest G (fun _ => 0) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

lemma IsTest.add {φ ψ : Pl → ℝ} (h : IsTest G φ) (h' : IsTest G ψ) : IsTest G (φ + ψ) :=
  ⟨h.smooth.add h'.smooth, h.compact.add h'.compact, (tsupport_add φ ψ).trans (union_subset h.supp h'.supp)⟩

lemma IsTest.smul {φ : Pl → ℝ} (c : ℝ) (h : IsTest G φ) : IsTest G (c • φ) :=
  ⟨h.smooth.const_smul c, h.compact.smul_left, (closure_mono (Function.support_const_smul_subset c φ)).trans h.supp⟩

/-- The space of test functions. -/
def testSpace (G : Set Pl) : Submodule ℝ (Pl → ℝ) where
  carrier := {φ | IsTest G φ}
  add_mem' := IsTest.add
  zero_mem' := IsTest.zero
  smul_mem' := fun c _ h => IsTest.smul c h

/-- Riesz: a linear functional on the test functions bounded by the `L¹(m)` norm has an `L²(m)` density. -/
lemma exists_density [IsFiniteMeasure m] (T : testSpace G →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ φ : testSpace G, |T φ| ≤ K * ∫ x, |φ.1 x| ∂m) :
    ∃ g : Pl → ℝ, Measurable g ∧ MemLp g 2 m ∧ ∀ φ : testSpace G, T φ = ∫ x, φ.1 x * g x ∂m := by
  let J : testSpace G →ₗ[ℝ] Lp ℝ 2 m :=
    { toFun := fun φ => (φ.2.memLp 2).toLp φ.1
      map_add' := fun φ ψ => MemLp.toLp_add (φ.2.memLp 2) (ψ.2.memLp 2)
      map_smul' := fun c φ => MemLp.toLp_const_smul c (φ.2.memLp 2) }
  have hJ : ∀ φ : testSpace G, J φ = (φ.2.memLp 2).toLp φ.1 := fun _ => rfl
  let one : Lp ℝ 2 m := (memLp_const (1 : ℝ)).toLp fun _ => (1 : ℝ)
  have hbound : ∀ φ : testSpace G, |T φ| ≤ K * (‖one‖ * ‖J φ‖) := by
    intro φ
    refine (hT φ).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have ha : MemLp (fun x => |φ.1 x|) 2 m := (φ.2.memLp 2).norm
    have h1 : inner ℝ one (ha.toLp _) = ∫ x, |φ.1 x| ∂m := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (p := 2) (μ := m), ha.coeFn_toLp] with x h2 h3
      rw [h2, h3]
      simp
    have h2 : ‖ha.toLp _‖ = ‖J φ‖ := by
      rw [hJ, Lp.norm_toLp, Lp.norm_toLp]
      congr 1
      exact eLpNorm_norm φ.1 (φ.2.memLp (m := m) 2).aestronglyMeasurable
    rw [← h1, ← h2]
    exact real_inner_le_norm _ _
  have hker : LinearMap.ker J ≤ LinearMap.ker T := by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have := hbound φ
    rw [hφ, norm_zero, mul_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  let f : LinearMap.range J →ₗ[ℝ] ℝ := ((LinearMap.ker J).liftQ T hker).comp J.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ φ, f ⟨J φ, LinearMap.mem_range_self J φ⟩ = T φ := by
    intro φ
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let q : Seminorm ℝ (Lp ℝ 2 m) := (K * ‖one‖).toNNReal • normSeminorm ℝ (Lp ℝ 2 m)
  have hq : ∀ x, q x = K * ‖one‖ * ‖x‖ := fun x => by
    change ((K * ‖one‖).toNNReal : ℝ) * ‖x‖ = _
    rw [Real.coe_toNNReal _ (by positivity)]
  have hqc : Continuous q := by
    have : (q : Lp ℝ 2 m → ℝ) = fun x => K * ‖one‖ * ‖x‖ := funext hq
    rw [this]
    exact continuous_const.mul continuous_norm
  obtain ⟨F, hF, -⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm (LinearMap.range J) f hqc (by
    rintro ⟨_, φ, rfl⟩
    rw [hf, hq, Real.norm_eq_abs, mul_assoc]
    exact hbound φ)
  let g₀ : Lp ℝ 2 m := (InnerProductSpace.toDual ℝ _).symm F
  have hg₀ : MemLp g₀ 2 m := Lp.memLp g₀
  have hg₁ := hg₀.aestronglyMeasurable
  refine ⟨hg₁.mk _, hg₁.stronglyMeasurable_mk.measurable, hg₀.ae_eq hg₁.ae_eq_mk, fun φ => ?_⟩
  have h1 : F (J φ) = T φ := (hF ⟨J φ, LinearMap.mem_range_self J φ⟩).trans (hf φ)
  have h2 : inner ℝ g₀ (J φ) = F (J φ) := InnerProductSpace.toDual_symm_apply
  rw [← h1, ← h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(φ.2.memLp (m := m) 2).coeFn_toLp, hg₁.ae_eq_mk] with x h3 h4
  rw [hJ, h3, ← h4]
  simp

/-- Bumps that decrease to the indicator of a closed disk inside `G`. -/
lemma exists_bumps (hG : IsOpen G) {x : Pl} {r : ℝ} (hr : 0 < r) (h : closedBall x r ⊆ G) :
    ∃ φ : ℕ → Pl → ℝ, (∀ n, IsTest G (φ n)) ∧ (∀ n z, 0 ≤ φ n z) ∧ (∀ n z, φ n z ≤ 1) ∧
      ∀ z, Tendsto (fun n => φ n z) atTop (𝓝 (ind (closedBall x r) z)) := by
  obtain ⟨δ, hδ, hδG⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open hG h
  have hd : ∀ n : ℕ, 0 < δ / ((n : ℝ) + 1) := fun n => by positivity
  let b : ℕ → ContDiffBump x := fun n => ⟨r, r + δ / ((n : ℝ) + 1), hr, by have := hd n; linarith⟩
  refine ⟨fun n => b n, fun n => ⟨(b n).contDiff, (b n).hasCompactSupport, ?_⟩, fun n z => (b n).nonneg, fun n z => (b n).le_one,
    fun z => ?_⟩
  · rw [(b n).tsupport_eq]
    refine Subset.trans ?_ hδG
    intro z hz
    have h1 : δ / ((n : ℝ) + 1) ≤ δ := div_le_self hδ.le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                                                             linarith)
    have h2 : dist z x ≤ r + δ / ((n : ℝ) + 1) := mem_closedBall.1 hz
    rw [cthickening_closedBall hδ.le hr.le]
    exact mem_closedBall.2 (by linarith)
  · by_cases hz : z ∈ closedBall x r
    · rw [ind_of_mem hz]
      exact tendsto_const_nhds.congr fun n => ((b n).one_of_mem_closedBall hz).symm
    · rw [ind_of_notMem hz]
      have h1 : r < dist z x := by simpa using hz
      have h2 : Tendsto (fun n : ℕ => r + δ / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) := by
        refine Tendsto.const_add _ ?_
        have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
        rw [mul_zero] at h3
        exact h3.congr fun n => (div_eq_mul_one_div _ _).symm
      rw [add_zero] at h2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h2.eventually_lt_const h1] with n hn
      exact ((b n).zero_of_le_dist hn.le).symm

/-- Integrals against the bumps tend to the integral over the disk. -/
lemma tendsto_bumps {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Pl} {r : ℝ} {φ : ℕ → Pl → ℝ}
    (h1 : ∀ n, IsTest G (φ n)) (h2 : ∀ n z, 0 ≤ φ n z) (h3 : ∀ n z, φ n z ≤ 1)
    (h4 : ∀ z, Tendsto (fun n => φ n z) atTop (𝓝 (ind (closedBall x r) z))) {f : Pl → F} {μ : Measure Pl} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ z, φ n z • f z ∂μ) atTop (𝓝 (∫ z in closedBall x r, f z ∂μ)) := by
  rw [← integral_indicator isClosed_closedBall.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖) (fun n => (h1 n).cont.aestronglyMeasurable.smul hf.1)
    hf.norm (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [norm_smul, Real.norm_of_nonneg (h2 n z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h3 n z)
  · have h5 : (closedBall x r).indicator f z = ind (closedBall x r) z • f z := by
      by_cases hz : z ∈ closedBall x r
      · rw [indicator_of_mem hz, ind_of_mem hz, one_smul]
      · rw [indicator_of_notMem hz, ind_of_notMem hz, zero_smul]
    rw [h5]
    exact (h4 z).smul_const _

universe u

/-- The densities of the classes: what P2 gives. -/
structure IsDensity {ι : Type u} (G : Set Pl) (m : Measure Pl) (E : ι → Set Pl) (C₁ : ℝ) (g : ι → Pl → Pl) : Prop where
  meas : ∀ i, Measurable (g i)
  int : ∀ i, Integrable (g i) m
  flux : ∀ i φ v, IsTest G φ → ∫ z in E i, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (g i z) ∂m
  bound : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ * ind (thin m)ᶜ x
  sum_zero : ∀ᵐ x ∂m, HasSum (fun i => g i x) 0

/-- One class: a vector density for the flux through its boundary. -/
lemma exists_vector_density [IsFiniteMeasure m] {A : Set Pl} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : Pl, ‖v‖ ≤ 1 → ∀ φ, IsTest G φ → |∫ z in A, fderiv ℝ φ z v| ≤ K * ∫ x, |φ x| ∂m) :
    ∃ g : Pl → Pl, Measurable g ∧ Integrable g m ∧
      ∀ φ v, IsTest G φ → ∫ z in A, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (g z) ∂m := by
  let T : Pl → testSpace G →ₗ[ℝ] ℝ := fun v =>
    { toFun := fun φ => ∫ z in A, fderiv ℝ φ.1 z v
      map_add' := fun φ ψ => by
        rw [← integral_add (φ.2.integrable_fderiv_apply v).integrableOn (ψ.2.integrable_fderiv_apply v).integrableOn]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change fderiv ℝ (φ.1 + ψ.1) z v = _
        rw [fderiv_add (φ.2.diff z) (ψ.2.diff z)]
        rfl
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change fderiv ℝ (c • φ.1) z v = _
        rw [fderiv_const_smul (φ.2.diff z)]
        rfl }
  have hex : ∀ k : Fin 2, ∃ g : Pl → ℝ, Measurable g ∧ MemLp g 2 m ∧
      ∀ φ : testSpace G, T (EuclideanSpace.single k 1) φ = ∫ x, φ.1 x * g x ∂m := fun k =>
    exists_density _ hK fun φ => h _ (by simp) φ.1 φ.2
  choose g hgm hg2 hg using hex
  have hgi : ∀ k, Integrable (g k) m := fun k => (hg2 k).integrable (by norm_num)
  refine ⟨fun x => WithLp.toLp 2 fun k => g k x, ?_, ?_, ?_⟩
  · exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 hgm)
  · have : (fun x => (WithLp.toLp 2 fun k => g k x : Pl)) =
        fun x => g 0 x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + g 1 x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext x k
      fin_cases k <;> simp
    rw [this]
    exact ((hgi 0).smul_const _).add ((hgi 1).smul_const _)
  · intro φ v hφ
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext k
      fin_cases k <;> simp
    have h0 := hg 0 ⟨φ, hφ⟩
    have h1 := hg 1 ⟨φ, hφ⟩
    have hi : ∀ k, Integrable (fun x => φ x * g k x) m := fun k => (hφ.memLp 2).integrable_mul (hg2 k)
    calc ∫ z in A, fderiv ℝ φ z v
        = ∫ z in A, (v 0 * fderiv ℝ φ z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
            v 1 * fderiv ℝ φ z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          conv_lhs => rw [hv]
          simp only [map_add, map_smul, smul_eq_mul]
      _ = v 0 * ∫ x, φ x * g 0 x ∂m + v 1 * ∫ x, φ x * g 1 x ∂m := by
          rw [integral_add ((hφ.integrable_fderiv_apply _).const_mul _).integrableOn
            ((hφ.integrable_fderiv_apply _).const_mul _).integrableOn, integral_const_mul, integral_const_mul]
          exact congrArg₂ _ (congrArg _ h0) (congrArg _ h1)
      _ = ∫ z, φ z * inner ℝ v (WithLp.toLp 2 fun k => g k z : Pl) ∂m := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi 0).const_mul _) ((hi 1).const_mul _)]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only [PiLp.inner_apply, Fin.sum_univ_two]
          simp
          ring

/-- **P2, the densities.** The constant depends on the constant of `Iso` only. -/
theorem exists_densities (C : ℝ) (hC : 0 ≤ C) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ι : Type u} [Countable ι] {G : Set Pl} {m : Measure Pl}
    [IsFiniteMeasure m] {E : ι → Set Pl}, IsOpen G → IsPartition G E → Iso G m E C →
    ∃ g : ι → Pl → Pl, IsDensity G m E C₁ g := by
  obtain ⟨C₁, hC₁, hflux⟩ := flux_bound.{u} C hC
  refine ⟨C₁, hC₁, ?_⟩
  intro ι _ G m _ E hG hE hiso
  have hflux' := hflux hG hE hiso
  have hthin := measurableSet_thin m
  have hone : ∀ i, ∀ v : Pl, ‖v‖ ≤ 1 → ∀ φ, IsTest G φ → |∫ z in E i, fderiv ℝ φ z v| ≤ C₁ * ∫ x, |φ x| ∂m := by
    intro i v hv φ hφ
    have h1 := hflux' {i} (fun _ => v) (fun _ => hv) φ hφ
    rw [Finset.sum_singleton] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral (hφ.integrable m).abs (ae_of_all _ fun _ => abs_nonneg _)) hC₁)
  choose g₀ hg₀m hg₀i hg₀ using fun i => exists_vector_density hC₁ (hone i)
  -- cut off outside `G`
  let g : ι → Pl → Pl := fun i => G.indicator (g₀ i)
  have hgm : ∀ i, Measurable (g i) := fun i => (hg₀m i).indicator hG.measurableSet
  have hgi : ∀ i, Integrable (g i) m := fun i => (hg₀i i).indicator hG.measurableSet
  have hg : ∀ i φ v, IsTest G φ → ∫ z in E i, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (g i z) ∂m := by
    intro i φ v hφ
    rw [hg₀ i φ v hφ]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ G
    · simp only [g, indicator_of_mem hz]
    · simp only [hφ.eq_zero hz, zero_mul]
  have hii : ∀ i (v : Pl), Integrable (fun z => inner ℝ v (g i z)) m := fun i v => (hgi i).const_inner v
  -- disks
  have hdisk : ∀ (I : Finset ι) (v : ι → Pl), (∀ i, ‖v i‖ ≤ 1) → ∀ x r, 0 < r → closedBall x r ⊆ G →
      ∑ i ∈ I, inner ℝ (v i) (∫ z in closedBall x r, g i z ∂m) ≤ C₁ * ∫ z in closedBall x r, ind (thin m)ᶜ z ∂m := by
    intro I v hv x r hr hxr
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_bumps hG hr hxr
    have hindi : Integrable (ind (thin m)ᶜ) m :=
      (integrable_const (1 : ℝ)).mono' (measurable_ind hthin.compl).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _)
    have hL : Tendsto (fun n => ∑ i ∈ I, ∫ z, φ n z • inner ℝ (v i) (g i z) ∂m) atTop
        (𝓝 (∑ i ∈ I, ∫ z in closedBall x r, inner ℝ (v i) (g i z) ∂m)) :=
      tendsto_finsetSum _ fun i _ => tendsto_bumps h1 h2 h3 h4 (hii i (v i))
    have hR := (tendsto_bumps h1 h2 h3 h4 hindi).const_mul C₁
    have hsum : ∑ i ∈ I, inner ℝ (v i) (∫ z in closedBall x r, g i z ∂m) =
        ∑ i ∈ I, ∫ z in closedBall x r, inner ℝ (v i) (g i z) ∂m :=
      Finset.sum_congr rfl fun i _ => (integral_inner (hgi i).integrableOn (v i)).symm
    rw [hsum]
    refine le_of_tendsto_of_tendsto' hL hR fun n => ?_
    have h5 := (le_abs_self _).trans (hflux' I v hv (φ n) (h1 n))
    have h6 : ∑ i ∈ I, ∫ z, φ n z • inner ℝ (v i) (g i z) ∂m = ∑ i ∈ I, ∫ z in E i, fderiv ℝ (φ n) z (v i) :=
      Finset.sum_congr rfl fun i _ => (hg i (φ n) (v i) (h1 n)).symm
    rw [h6]
    refine h5.trans (le_of_eq ?_)
    rw [← integral_indicator hthin.compl]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ (thin m)ᶜ
    · simp only [indicator_of_mem hz, ind_of_mem hz, abs_of_nonneg (h2 n z), smul_eq_mul, mul_one]
    · simp only [indicator_of_notMem hz, ind_of_notMem hz, smul_zero]
  have hbound : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ * ind (thin m)ᶜ x := by
    have hindi : Integrable (ind (thin m)ᶜ) m :=
      (integrable_const (1 : ℝ)).mono' (measurable_ind hthin.compl).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _)
    have hL1 : ∀ᵐ x ∂m, ∀ i, Tendsto (fun a => ⨍ y in a, g i y ∂m) ((Besicovitch.vitaliFamily m).filterAt x) (𝓝 (g i x)) :=
      ae_all_iff.2 fun i => (Besicovitch.vitaliFamily m).ae_tendsto_average (hgi i).locallyIntegrable
    have hL2 := (Besicovitch.vitaliFamily m).ae_tendsto_average hindi.locallyIntegrable
    filter_upwards [hL1, hL2] with x hx1 hx2 I
    by_cases hxG : x ∈ G
    · obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG x hxG
      have hB := Besicovitch.tendsto_filterAt m x
      let v : ι → Pl := fun i => ‖g i x‖⁻¹ • g i x
      have hv : ∀ i, ‖v i‖ ≤ 1 := fun i => by
        simp only [v, norm_smul, norm_inv, norm_norm]
        exact inv_mul_le_one
      have hvg : ∀ i, inner ℝ (v i) (g i x) = ‖g i x‖ := fun i => by
        simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
        by_cases h0 : ‖g i x‖ = 0
        · simp [h0]
        · field_simp
      have h1 : Tendsto (fun r => ∑ i ∈ I, inner ℝ (v i) (⨍ y in closedBall x r, g i y ∂m)) (𝓝[>] 0)
          (𝓝 (∑ i ∈ I, inner ℝ (v i) (g i x))) :=
        tendsto_finsetSum _ fun i _ => tendsto_const_nhds.inner ((hx1 i).comp hB)
      have h2 : Tendsto (fun r => C₁ * ⨍ y in closedBall x r, ind (thin m)ᶜ y ∂m) (𝓝[>] 0) (𝓝 (C₁ * ind (thin m)ᶜ x)) :=
        (hx2.comp hB).const_mul C₁
      have h3 : ∑ i ∈ I, ‖g i x‖ = ∑ i ∈ I, inner ℝ (v i) (g i x) := Finset.sum_congr rfl fun i _ => (hvg i).symm
      rw [h3]
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr
      have h4 := hdisk I v hv x r hr.1 ((closedBall_subset_ball hr.2).trans hεG)
      simp only [setAverage_eq, inner_smul_right, smul_eq_mul]
      rw [← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    · have h0 : ∀ i, g i x = 0 := fun i => indicator_of_notMem hxG _
      simp only [h0, norm_zero, Finset.sum_const_zero]
      exact mul_nonneg hC₁ (ind_nonneg _ _)
  have hbound1 : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ := by
    filter_upwards [hbound] with x hx I
    exact (hx I).trans (mul_le_of_le_one_right hC₁ (ind_le_one _ _))
  have hsummable : ∀ᵐ x ∂m, Summable fun i => g i x := by
    filter_upwards [hbound1] with x hx
    exact (summable_of_sum_le (fun i => norm_nonneg _) hx).of_norm
  -- the sum
  let h : Pl → Pl := fun x => ∑' i, g i x
  have hpart : ∀ᵐ x ∂m, Tendsto (fun I : Finset ι => ∑ i ∈ I, g i x) atTop (𝓝 (h x)) := by
    filter_upwards [hsummable] with x hx
    exact hx.hasSum
  have hnorm : ∀ᵐ x ∂m, ∀ I : Finset ι, ‖∑ i ∈ I, g i x‖ ≤ C₁ := by
    filter_upwards [hbound1] with x hx I
    exact (norm_sum_le _ _).trans (hx I)
  have hhm : AEStronglyMeasurable h m :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun I : Finset ι => (Finset.measurable_sum I fun i _ => hgm i).aestronglyMeasurable) hpart
  have hhi : Integrable h m := by
    refine (integrable_const C₁).mono' hhm ?_
    filter_upwards [hpart, hnorm] with x h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2)
  have hzero : ∀ᵐ x ∂m, h x = 0 := by
    have h1 : ∀ φ : Pl → ℝ, IsTest G φ → ∀ v : Pl, ∫ z, φ z * inner ℝ v (h z) ∂m = 0 := by
      intro φ hφ v
      have h2 : Tendsto (fun I : Finset ι => ∫ z, φ z * inner ℝ v (∑ i ∈ I, g i z) ∂m) atTop
          (𝓝 (∫ z, φ z * inner ℝ v (h z) ∂m)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun z => |φ z| * (‖v‖ * C₁)) ?_ ?_ ?_ ?_
        · exact Eventually.of_forall fun I => hφ.cont.aestronglyMeasurable.mul
            ((continuous_const.inner continuous_id).measurable.comp
              (Finset.measurable_sum I fun i _ => hgm i)).aestronglyMeasurable
        · refine Eventually.of_forall fun I => ?_
          filter_upwards [hnorm] with z hz
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hz I) (norm_nonneg _))) (abs_nonneg _)
        · exact (hφ.integrable m).abs.mul_const _
        · filter_upwards [hpart] with z hz
          exact (tendsto_const_nhds.inner hz).const_mul _
      have h3 : ∀ I : Finset ι, ∫ z, φ z * inner ℝ v (∑ i ∈ I, g i z) ∂m = ∑ i ∈ I, ∫ z in E i, fderiv ℝ φ z v := by
        intro I
        simp only [inner_sum, Finset.mul_sum]
        rw [integral_finsetSum]
        · exact Finset.sum_congr rfl fun i _ => (hg i φ v hφ).symm
        · intro i _
          obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.cont
          exact (hii i v).bdd_mul hφ.cont.aestronglyMeasurable (ae_of_all _ hM)
      have h4 : HasSum (fun i => ∫ z in E i, fderiv ℝ φ z v) (∫ z in ⋃ i, E i, fderiv ℝ φ z v) :=
        hasSum_integral_iUnion hE.meas hE.disj (hφ.integrable_fderiv_apply v).integrableOn
      have h5 : ∫ z in ⋃ i, E i, fderiv ℝ φ z v = 0 := by
        rw [← integral_fderiv_eq_zero hφ v, ← integral_indicator (MeasurableSet.iUnion hE.meas)]
        refine integral_congr_ae ?_
        have h6 : ∀ᵐ z ∂(volume : Measure Pl), z ∉ G \ ⋃ i, E i := measure_eq_zero_iff_ae_notMem.1 hE.cover
        filter_upwards [h6] with z hz
        by_cases hzE : z ∈ ⋃ i, E i
        · rw [indicator_of_mem hzE]
        · rw [indicator_of_notMem hzE, hφ.fderiv_eq_zero fun hzG => hz ⟨hzG, hzE⟩]
          rfl
      simp_rw [h3] at h2
      rw [h5] at h4
      exact tendsto_nhds_unique h2 h4
    have h7 : ∀ᵐ x ∂m, x ∈ G → h x = 0 := by
      refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG (hhi.locallyIntegrable.locallyIntegrableOn _) ?_
      intro φ hφs hφc hφG
      have hφ : IsTest G φ := ⟨hφs.of_le (by exact_mod_cast le_top), hφc, hφG⟩
      obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.cont
      have hi : Integrable (fun z => φ z • h z) m := hhi.bdd_smul M hφ.cont.aestronglyMeasurable (ae_of_all _ hM)
      refine ext_inner_left ℝ fun v => ?_
      rw [inner_zero_right, ← integral_inner hi v, ← h1 φ hφ v]
      exact integral_congr_ae (ae_of_all _ fun z => real_inner_smul_right _ _ _)
    filter_upwards [h7] with x hx
    by_cases hxG : x ∈ G
    · exact hx hxG
    · have h0 : ∀ i, g i x = 0 := fun i => indicator_of_notMem hxG _
      simp only [h, h0, tsum_zero]
  refine ⟨g, hgm, hgi, hg, hbound, ?_⟩
  filter_upwards [hsummable, hzero] with x h1 h2
  rw [← h2]
  exact h1.hasSum

end E99Hoop.Dens
