module

public import E99Hoop.Exchange.WindowJoin
public import E99Hoop.Poly.RoundOpt

@[expose] public section

/-!
# The exchange: the centres of a limit object (Lean push HEXCH, helper J)

**`recenter : Recenter`**: in a limit object of hoops the centres may be replaced by those of `RoundAt`; the measure, the classes and their directions stay.
Two centres of nearly round hulls differ by `o(R)` (`recenter_dist`), so the weak limit is the same (`recenter_weak`: a test function is uniformly continuous and the
scaled excess near its support is bounded), and a disk round the new centre lies in the disk of twice the radius round the old one (the clause `fits`).

Used: `Hoop.exists_roundAt_opt` (`Poly/RoundOpt.lean`), `LimData` and `HoopSeq.limData` (`Limit/Local.lean`).
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.Exchange

noncomputable section

/-- If a disk lies in another one, the distance of the centres is at most the difference of the radii. -/
theorem recenter_dist_le {p q : ℝ²} {r s : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall p r ⊆ Metric.closedBall q s) : dist p q ≤ s - r := by
  obtain ⟨u, hu, hy⟩ : ∃ u : ℝ², ‖u‖ = 1 ∧ p - q = ‖p - q‖ • u := by
    by_cases h0 : p - q = 0
    · exact ⟨e 0, norm_e 0, by simp [h0]⟩
    · have h1 : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.2 h0
      exact ⟨‖p - q‖⁻¹ • (p - q), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1], by rw [smul_inv_smul₀ h1]⟩
  have h1 : p + r • u ∈ Metric.closedBall p r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr]
  have h2 := h h1
  have h3 : p + r • u - q = (‖p - q‖ + r) • u := by
    rw [add_smul, ← hy]
    abel
  rw [Metric.mem_closedBall, dist_eq_norm, h3, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)] at h2
  rw [dist_eq_norm]
  linarith

/-- The error of `RoundAt` is small against the radius. -/
theorem recenter_sqrt {A : ℕ → Finset ℝ²} (hA : HoopSeq A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 11 / 10 * √(Metric.diam (A n : Set ℝ²)) ≤ ε * radius (A n) := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp hA.diam).eventually_ge_atTop (3 / ε)] with n hn
  simp only [Function.comp_apply] at hn
  rw [div_le_iff₀ hε] at hn
  have h1 : √(Metric.diam (A n : Set ℝ²)) * √(Metric.diam (A n : Set ℝ²)) = Metric.diam (A n : Set ℝ²) := Real.mul_self_sqrt Metric.diam_nonneg
  have h2 := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (Metric.diam (A n : Set ℝ²)))
  rw [radius]
  nlinarith [Real.sqrt_nonneg (Metric.diam (A n : Set ℝ²))]

/-- The two centres of a hoop differ by `o(R)`. -/
theorem recenter_dist {A : ℕ → Finset ℝ²} (hA : HoopSeq A) (L : HoopLimit A) {o : ℕ → ℝ²} (ho : ∀ᶠ n in atTop, RoundAt (A n) (o n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, dist (o n) (L.o n) ≤ ε * radius (A n) := by
  have hm : 0 < min ε 1 / 2 := by positivity
  filter_upwards [ho, recenter_sqrt hA hm, L.round _ hm, hA.radius_top.eventually_gt_atTop 0] with n h1 h2 h3 hR
  have h4 : min ε 1 / 2 * radius (A n) ≤ radius (A n) := by nlinarith [min_le_right ε 1]
  have h5 := recenter_dist_le (by change 0 ≤ radius (A n) - _; linarith) (h1.inside.trans h3.2)
  change _ ≤ _ - (radius (A n) - _) at h5
  have h6 : min ε 1 * radius (A n) ≤ ε * radius (A n) := mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le
  linarith

/-- The hulls tend to the disk round the new centres too. -/
theorem recenter_round {A : ℕ → Finset ℝ²} (hA : HoopSeq A) {o : ℕ → ℝ²} (ho : ∀ᶠ n in atTop, RoundAt (A n) (o n)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Metric.closedBall (o n) ((1 - ε) * radius (A n)) ⊆ convexHull ℝ (A n : Set ℝ²) ∧
      convexHull ℝ (A n : Set ℝ²) ⊆ Metric.closedBall (o n) ((1 + ε) * radius (A n)) := by
  filter_upwards [ho, recenter_sqrt hA hε] with n h1 h2
  constructor
  · refine Set.Subset.trans (Metric.closedBall_subset_closedBall ?_) h1.inside
    change _ ≤ radius (A n) - _
    linarith
  · intro x hx
    have h3 := h1.outer x hx
    change _ ≤ radius (A n) + _ at h3
    rw [Metric.mem_closedBall]
    linarith

/-- The weak limit doesn't change when the centres move by `o(R)`. -/
theorem recenter_weak {A : ℕ → Finset ℝ²} {o o' : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} (h : Limit.LimData A o tri μ)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, dist (o' n) (o n) ≤ ε * radius (A n)) (f : ℝ² → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun n => (radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o' n))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨M, hM⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : ℝ²)
  have hf0 : ∀ x : ℝ², M < ‖x‖ → f x = 0 := by
    intro x hx
    by_contra h0
    have := hM (subset_tsupport f h0)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  -- a function that is 1 near the support of `f`
  let g : ℝ² → ℝ := fun x => max 0 (min 1 (M + 2 - ‖x‖))
  have hg : Continuous g := by
    change Continuous fun x : ℝ² => max 0 (min 1 (M + 2 - ‖x‖))
    fun_prop
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
  have hg1 : ∀ x : ℝ², ‖x‖ ≤ M + 1 → g x = 1 := by
    intro x hx
    change max 0 (min 1 (M + 2 - ‖x‖)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ²) (M + 2)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hI : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  refine (h.weak f hf hfc).congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε₁ := ε / (2 * ((∫ x, g x ∂μ) + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (hfc.uniformContinuous_of_continuous hf) ε₁ hε₁0
  filter_upwards [hd (min δ 1 / 2) (by positivity), h.top.eventually_gt_atTop 0, (h.weak g hg hgc).eventually_lt_const (lt_add_one _)] with n h1 hR h2
  have key : ∀ z z' : ℝ², dist z' z ≤ min δ 1 / 2 → |f z - f z'| ≤ ε₁ * g z := by
    intro z z' hz
    have hz1 : dist z' z < δ := by linarith [min_le_left δ 1]
    have hz2 : dist z' z < 1 := by linarith [min_le_right δ 1]
    by_cases hzM : ‖z‖ ≤ M + 1
    · rw [hg1 z hzM, mul_one, abs_sub_comm, ← Real.dist_eq]
      exact (hu hz1).le
    · have h3 : ‖z‖ ≤ ‖z'‖ + dist z' z := by
        rw [dist_comm, dist_eq_norm]
        have := norm_add_le z' (z - z')
        rwa [add_sub_cancel] at this
      rw [hf0 z (by linarith), hf0 z' (by linarith), sub_zero, abs_zero]
      exact mul_nonneg hε₁0.le (hg0 z)
  have h3 : |(radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o n)) -
      (radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o' n))| ≤
      ε₁ * ((radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * g ((radius (A n))⁻¹ • (centroid T - o n))) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hR), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hR).le
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    have hex := (h.adm n T hT).exF_nonneg
    rw [← mul_sub, abs_mul, abs_of_nonneg hex, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (key _ _ ?_) hex
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, ← dist_eq_norm, dist_comm,
      inv_mul_le_iff₀ hR, mul_comm]
    exact h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
  refine lt_of_le_of_lt h3 ?_
  have h4 : ε₁ * ((∫ x, g x ∂μ) + 1) = ε / 2 := by
    rw [hε₁]
    field_simp
  have h5 := mul_lt_mul_of_pos_left h2 hε₁0
  linarith

/-- **The centres of a limit object** may be taken as those of `RoundAt`; the mass, the density, the classes and their directions stay. -/
theorem recenter : Recenter := by
  classical
  intro A hA L
  have hex : ∀ᶠ n in atTop, ∃ o, RoundAt (A n) o := by
    filter_upwards [hA.diam.eventually_ge_atTop 400] with n hn
    obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
    exact h.exists_roundAt_opt (hA.opt n).1 hn
  let o' : ℕ → ℝ² := fun n => if h : ∃ o, RoundAt (A n) o then h.choose else L.o n
  have ho : ∀ᶠ n in atTop, RoundAt (A n) (o' n) := by
    filter_upwards [hex] with n hn
    change RoundAt (A n) (if h : ∃ o, RoundAt (A n) o then h.choose else L.o n)
    rw [dif_pos hn]
    exact hn.choose_spec
  have hd : ∀ ε > 0, ∀ᶠ n in atTop, dist (o' n) (L.o n) ≤ ε * radius (A n) := fun ε hε => recenter_dist hA L ho hε
  have hfits : ∀ i, ∀ᵐ x, x ∈ L.E i → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ (y : ℝ²) (s : ℝ), 0 < s → s ≤ s₀ → dist x y ≤ s / 4 →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (θL : ℝ) (oL : ℝ²),
        Fits (unitLattice θL oL) (A n : Set ℝ²) (Metric.closedBall (o' n + radius (A n) • y) (radius (A n) * s)) σ (ε * (radius (A n) * s) ^ 2) ∧
        radius (A n) * tiltDist θL (L.dir i n) ≤ C := by
    intro i
    filter_upwards [L.fits i] with x hx hxE σ hσ ε hε
    obtain ⟨s₀, hs₀, H⟩ := hx hxE σ hσ (ε / 4) (by positivity)
    refine ⟨s₀ / 2, by positivity, fun y s hs hss hxy => ?_⟩
    obtain ⟨C, hC⟩ := H y (2 * s) (by positivity) (by linarith) (by linarith)
    refine ⟨C, ?_⟩
    filter_upwards [hC, hd s hs] with n hn h1
    obtain ⟨θL, oL, h2, h3⟩ := hn
    refine ⟨θL, oL, h2.mono (Metric.closedBall_subset_closedBall' ?_) le_rfl (le_of_eq (by ring)), h3⟩
    rw [dist_add_right]
    linarith
  exact ⟨{ L with
      o := o'
      round := recenter_round hA ho
      weak := recenter_weak (hA.limData L) hd
      fits := hfits }, ho, rfl, rfl, id, fun _ => ⟨rfl, rfl⟩⟩

end

end E99Hoop.Exchange
