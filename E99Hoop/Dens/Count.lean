module

public import E99Hoop.Dens.Pair

@[expose] public section

/-! # P4: the count

`V i` fields bounded uniformly in `i`, `φ ≥ 0`. If at almost every place where two classes `i`, `j` meet `⟨V i - V j, g i⟩ ≤ q`, then
`∑ i, ∫ φ ⟨V i, g i⟩ dm ≤ q ∫ φ dm`; by the flux identity the left side is `∑ i, ∫_{E i} div (φ V i)` for test functions `φ`.
With `‖V i - V j‖ ≤ κ` and the price `‖g i‖ ≤ 1 / b` one has `q = κ / b`. The first form gives the table of 6.6 (a price for each
pair and direction), the second Section 8.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

universe u

variable {ι : Type u} {G : Set Pl} {m : Measure Pl} {E : ι → Set Pl} {g : ι → Pl → Pl} {C₁ : ℝ}

/-- At a place where two classes meet the sum of `⟨V i, g i⟩` has two terms. -/
lemma PairAt.hasSum_inner {x : Pl} {i j : ι} (h : PairAt m E g x i j) (V : ι → Pl) :
    HasSum (fun l => inner ℝ (V l) (g l x)) (inner ℝ (V i - V j) (g i x)) := by
  classical
  have h1 : ∑ l ∈ ({i, j} : Finset ι), inner ℝ (V l) (g l x) = inner ℝ (V i - V j) (g i x) := by
    rw [Finset.sum_pair h.ne, h.opp, inner_neg_right, inner_sub_left]
    ring
  rw [← h1]
  refine hasSum_sum_of_ne_finset_zero fun l hl => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  rw [h.other l hl.1 hl.2, inner_zero_right]

/-- **P4, the density form.** -/
theorem count_density [Countable ι] [IsFiniteMeasure m] (hgm : ∀ i, Measurable (g i))
    (hb : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁)
    (hp : ∀ᵐ x ∂m, (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j)
    {V : ι → Pl → Pl} (hV : ∀ i, Continuous (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ᵐ x ∂m, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : Integrable φ m) (h0 : ∀ x, 0 ≤ φ x) {q : ℝ} (hq : 0 ≤ q)
    (hVq : ∀ᵐ x ∂m, ∀ i j, PairAt m E g x i j → inner ℝ (V i x - V j x) (g i x) ≤ q) :
    ∃ S, HasSum (fun i => ∫ x, φ x * inner ℝ (V i x) (g i x) ∂m) S ∧ S ≤ q * ∫ x, φ x ∂m := by
  have hΛ' : ∀ᵐ x ∂m, ∀ i, ‖V i x‖ ≤ Λ := ae_all_iff.2 hΛ
  let F : ι → Pl → ℝ := fun i x => φ x * inner ℝ (V i x) (g i x)
  have hFm : ∀ i, AEStronglyMeasurable (F i) m := fun i =>
    hφ.1.mul ((hV i).aestronglyMeasurable.inner (hgm i).aestronglyMeasurable)
  have hpt : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖F i x‖ ≤ Λ * C₁ * φ x := by
    filter_upwards [hb, hΛ'] with x h1 h2 I
    have h3 : ∀ i ∈ I, ‖F i x‖ ≤ φ x * Λ * ‖g i x‖ := by
      intro i _
      simp only [F]
      rw [norm_mul, Real.norm_of_nonneg (h0 x), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (h0 x)
      exact mul_le_mul_of_nonneg_right (h2 i) (norm_nonneg _)
    calc ∑ i ∈ I, ‖F i x‖ ≤ ∑ i ∈ I, φ x * Λ * ‖g i x‖ := Finset.sum_le_sum h3
      _ = φ x * Λ * ∑ i ∈ I, ‖g i x‖ := by rw [Finset.mul_sum]
      _ ≤ φ x * Λ * C₁ := mul_le_mul_of_nonneg_left (h1 I) (mul_nonneg (h0 x) hΛ0)
      _ = _ := by ring
  have hFi : ∀ i, Integrable (F i) m := fun i => by
    refine (hφ.const_mul (Λ * C₁)).mono' (hFm i) ?_
    filter_upwards [hpt] with x hx
    simpa using hx {i}
  have hsum : Summable fun i => ∫ x, ‖F i x‖ ∂m := by
    refine summable_of_sum_le (c := Λ * C₁ * ∫ x, φ x ∂m) (fun i => integral_nonneg fun x => norm_nonneg _) fun I => ?_
    rw [← integral_finsetSum I fun i _ => (hFi i).norm, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum I fun i _ => (hFi i).norm) (hφ.const_mul _) ?_
    filter_upwards [hpt] with x hx using hx I
  refine ⟨_, hasSum_integral_of_summable_integral_norm hFi hsum, ?_⟩
  rw [← integral_const_mul]
  have hle : ∀ᵐ x ∂m, ∑' i, F i x ≤ q * φ x := by
    filter_upwards [hp, hVq] with x h1 h2
    rcases h1 with h1 | ⟨i, j, h1⟩
    · have : ∀ i, F i x = 0 := fun i => by simp only [F, h1 i, inner_zero_right, mul_zero]
      simp only [this, tsum_zero]
      exact mul_nonneg hq (h0 x)
    · rw [((h1.hasSum_inner fun i => V i x).mul_left (φ x)).tsum_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (h2 i j h1) (h0 x)
  by_cases hi : Integrable (fun x => ∑' i, F i x) m
  · exact integral_mono_ae hi (hφ.const_mul q) hle
  · rw [integral_undef hi]
    exact integral_nonneg fun x => mul_nonneg hq (h0 x)

/-- **P4 with a common bound:** `‖V i - V j‖ ≤ κ` and `‖g i‖ ≤ 1 / b`; both signs. -/
theorem count_density_abs [Countable ι] [IsFiniteMeasure m] (hgm : ∀ i, Measurable (g i))
    (hb : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁)
    (hp : ∀ᵐ x ∂m, (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j)
    {V : ι → Pl → Pl} (hV : ∀ i, Continuous (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ᵐ x ∂m, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : Integrable φ m) (h0 : ∀ x, 0 ≤ φ x) {κ b : ℝ} (hκ : 0 ≤ κ) (hb0 : 0 < b)
    (hVκ : ∀ᵐ x ∂m, ∀ i j, ‖V i x - V j x‖ ≤ κ) (hgb : ∀ᵐ x ∂m, ∀ i, ‖g i x‖ ≤ 1 / b) :
    ∃ S, HasSum (fun i => ∫ x, φ x * inner ℝ (V i x) (g i x) ∂m) S ∧ |S| ≤ κ / b * ∫ x, φ x ∂m := by
  have hq : 0 ≤ κ / b := by positivity
  have hin : ∀ᵐ x ∂m, ∀ i j, |inner ℝ (V i x - V j x) (g i x)| ≤ κ / b := by
    filter_upwards [hVκ, hgb] with x h1 h2 i j
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (h1 i j) (h2 i) (norm_nonneg _) hκ).trans (le_of_eq ?_))
    ring
  obtain ⟨S, h1, h2⟩ := count_density hgm hb hp hV hΛ0 hΛ hφ h0 hq
    (by filter_upwards [hin] with x h i j _ using (le_abs_self _).trans (h i j))
  obtain ⟨S', h3, h4⟩ := count_density (V := fun i x => -V i x) hgm hb hp (fun i => (hV i).neg) hΛ0
    (fun i => by simpa using hΛ i) hφ h0 hq
    (by
      filter_upwards [hin] with x h i j _
      rw [show -V i x - -V j x = -(V i x - V j x) by abel, inner_neg_left]
      exact (neg_le_abs _).trans (h i j))
  have h5 : S' = -S := by
    refine h3.unique ?_
    refine h1.neg.congr_fun fun i => ?_
    simp only [inner_neg_left, mul_neg]
    exact integral_neg _
  exact ⟨S, h1, abs_le.2 ⟨by linarith, h2⟩⟩

/-- **P4.** The sum of the fluxes of `φ V i` out of the classes. Here `m` lives on `G`. -/
theorem count [Countable ι] [IsFiniteMeasure m] (hC₁ : 0 ≤ C₁) (hg : IsDensity G m E C₁ g) (hmG : ∀ᵐ x ∂m, x ∈ G)
    (hp : ∀ᵐ x ∂m, x ∈ G → (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j)
    {V : ι → Pl → Pl} (hV : ∀ i, ContDiff ℝ 1 (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ x ∈ G, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : IsTest G φ) (h0 : ∀ x, 0 ≤ φ x) {κ b : ℝ} (hκ : 0 ≤ κ) (hb0 : 0 < b)
    (hVκ : ∀ i j, ∀ x ∈ G, ‖V i x - V j x‖ ≤ κ) (hgb : ∀ᵐ x ∂m, ∀ i, ‖g i x‖ ≤ 1 / b) :
    ∃ S, HasSum (fun i => ∫ z in E i, divg (fun z => φ z • V i z) z) S ∧ |S| ≤ κ / b * ∫ x, φ x ∂m := by
  have hbd : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ := by
    filter_upwards [hg.bound] with x hx I
    exact (hx I).trans (mul_le_of_le_one_right hC₁ (ind_le_one _ _))
  obtain ⟨S, h1, h2⟩ := count_density_abs hg.meas hbd (by filter_upwards [hp, hmG] with x h h' using h h')
    (fun i => (hV i).continuous) hΛ0 (fun i => by filter_upwards [hmG] with x h using hΛ i x h) (hφ.integrable m) h0 hκ hb0
    (by filter_upwards [hmG] with x h i j using hVκ i j x h) hgb
  refine ⟨S, h1.congr_fun fun i => ?_, h2⟩
  have hs : tsupport (fun z => φ z • V i z) ⊆ G := (tsupport_smul_subset_left φ (V i)).trans hφ.supp
  refine (flux_field (P := fun z => φ z • V i z) (hg.int i) (hg.flux i) (hφ.smooth.smul (hV i)) hφ.compact.smul_right hs).trans ?_
  exact integral_congr_ae (ae_of_all _ fun z => real_inner_smul_left _ _ _)

end E99Hoop.Dens
