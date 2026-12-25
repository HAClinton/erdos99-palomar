module

public import E99Hoop.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

/-!
# Section 2.1, 2.5: weak limits of weighted points (Lean push HLIM)

`exists_weak_limit`: finitely many points with nonnegative weights for each `n`, of bounded total weight and, for large `n`, in one disk, have a
subsequence that converges weakly to a finite measure on the plane.

Route: fill the weight up to a constant `K` at a far point `q`, divide by `K`, take a convergent subsequence of these probability measures
(Prokhorov, with the Lévy–Prokhorov metric), and cut `q` off again.
-/

open scoped EuclideanGeometry Topology
open Filter MeasureTheory

namespace E99Hoop.Limit

noncomputable section

/-- The cut-off: 1 on the disk of radius 3, 0 off the disk of radius 4. -/
def cut (x : ℝ²) : ℝ := max 0 (min 1 (4 - ‖x‖))

theorem continuous_cut : Continuous cut := by
  unfold cut
  fun_prop

theorem cut_nonneg (x : ℝ²) : 0 ≤ cut x := le_max_left _ _
theorem cut_le_one (x : ℝ²) : cut x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem cut_eq_one {x : ℝ²} (h : ‖x‖ ≤ 3) : cut x = 1 := by
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]
theorem cut_eq_zero {x : ℝ²} (h : 4 ≤ ‖x‖) : cut x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The far point. -/
def farPt : ℝ² := (10 : ℝ) • e 0

theorem cut_farPt : cut farPt = 0 := cut_eq_zero (by rw [farPt, norm_smul, norm_e]; norm_num)

/-- The points with their weights, filled up at the far point to the total weight `K`, divided by `K`. -/
def filled {β : Type*} (s : Finset β) (c : β → ℝ) (p : β → ℝ²) (K : ℝ) : Measure ℝ² :=
  ∑ t ∈ s, ENNReal.ofReal (c t / K) • Measure.dirac (p t) + ENNReal.ofReal (1 - (∑ t ∈ s, c t) / K) • Measure.dirac farPt

theorem filled_univ {β : Type*} {s : Finset β} {c : β → ℝ} {p : β → ℝ²} {K : ℝ} (hK : 0 < K) (hc : ∀ t ∈ s, 0 ≤ c t)
    (hs : ∑ t ∈ s, c t ≤ K) : filled s c p K Set.univ = 1 := by
  have h1 : ∀ t ∈ s, 0 ≤ c t / K := fun t ht => div_nonneg (hc t ht) hK.le
  have h2 : (∑ t ∈ s, c t) / K ≤ 1 := (div_le_one hK).2 hs
  simp only [filled, Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg h1, ← Finset.sum_div, ← ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg hc) hK.le) (by linarith)]
  simp

theorem integral_filled {β : Type*} {s : Finset β} {c : β → ℝ} {p : β → ℝ²} {K : ℝ} (hK : 0 < K) (hc : ∀ t ∈ s, 0 ≤ c t)
    {g : ℝ² → ℝ} (hg : g farPt = 0) : ∫ x, g x ∂(filled s c p K) = K⁻¹ * ∑ t ∈ s, c t * g (p t) := by
  have hi : ∀ (a : ℝ) (y : ℝ²), Integrable g (ENNReal.ofReal a • Measure.dirac y) := fun a y =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [filled, integral_add_measure (integrable_finsetSum_measure.2 fun t _ => hi _ _) (hi _ _),
    integral_finsetSum_measure fun t _ => hi _ _]
  simp only [integral_smul_measure, integral_dirac, hg, mul_zero, add_zero, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (hc t ht) hK.le)]
  ring

/-- **Weak limits.** -/
theorem exists_weak_limit {β : Type*} (s : ℕ → Finset β) (c : ℕ → β → ℝ) (p : ℕ → β → ℝ²) {K : ℝ} (hc : ∀ n, ∀ t ∈ s n, 0 ≤ c n t)
    (hs : ∀ n, ∑ t ∈ s n, c n t ≤ K) (hp : ∀ᶠ n in atTop, ∀ t ∈ s n, ‖p n t‖ ≤ 3) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure ℝ², IsFiniteMeasure μ ∧ ∀ f : ℝ² → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∑ t ∈ s (φ n), c (φ n) t * f (p (φ n) t)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  -- a positive bound
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ n, ∑ t ∈ s n, c n t ≤ M :=
    ⟨max K 1, lt_max_of_lt_right one_pos, fun n => (hs n).trans (le_max_left _ _)⟩
  let P : ℕ → ProbabilityMeasure ℝ² := fun n => ⟨filled (s n) (c n) (p n) M, ⟨filled_univ hM0 (hc n) (hM n)⟩⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hp
  let B : Set ℝ² := Metric.closedBall 0 10
  have hB : IsCompact B := isCompact_closedBall _ _
  let T : Set (ProbabilityMeasure ℝ²) := {ν | ∀ _ : ℕ, ν Bᶜ ≤ (0 : NNReal)}
  have hT : IsCompact T := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := fun _ => 0) (K := fun _ => B)
    tendsto_const_nhds (fun _ => hB) (Or.inr monotone_const)
  have hPT : ∀ n, P (n + n₀) ∈ T := by
    intro n _
    have hBm : MeasurableSet Bᶜ := Metric.isClosed_closedBall.measurableSet.compl
    have h0 : (P (n + n₀) : Measure ℝ²) Bᶜ = 0 := by
      change filled (s (n + n₀)) (c (n + n₀)) (p (n + n₀)) M Bᶜ = 0
      have h1 : farPt ∉ Bᶜ := by
        rw [Set.notMem_compl_iff, Metric.mem_closedBall, dist_zero_right, farPt, norm_smul, norm_e]
        norm_num
      simp only [filled, Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ hBm, Set.indicator_of_notMem h1, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun t ht => ?_
      have h2 : p (n + n₀) t ∉ Bᶜ := by
        rw [Set.notMem_compl_iff, Metric.mem_closedBall, dist_zero_right]
        linarith [hn₀ (n + n₀) (Nat.le_add_left _ _) t ht]
      rw [Measure.dirac_apply' _ hBm, Set.indicator_of_notMem h2, mul_zero]
    have h3 : P (n + n₀) Bᶜ = 0 := by
      change ((P (n + n₀) : Measure ℝ²) Bᶜ).toNNReal = 0
      rw [h0]
      rfl
    exact h3.le
  obtain ⟨Q, -, ψ, hψ, hlim⟩ := hT.isSeqCompact hPT
  have hlim' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
  let χ : ℝ² → NNReal := fun x => ⟨cut x, cut_nonneg x⟩
  have hχ : Measurable χ := by
    have h : χ = fun x => (cut x).toNNReal := funext fun x => (Real.toNNReal_of_nonneg (cut_nonneg x)).symm
    rw [h]
    exact continuous_cut.measurable.real_toNNReal
  have hχ1 : ∀ x, (χ x : ENNReal) ≤ 1 := fun x => by exact_mod_cast (show χ x ≤ 1 from cut_le_one x)
  have hfin : IsFiniteMeasure ((Q : Measure ℝ²).withDensity fun x => (χ x : ENNReal)) :=
    isFiniteMeasure_withDensity ((lintegral_mono hχ1).trans_lt (by simp)).ne
  refine ⟨fun n => ψ n + n₀, fun a b h => Nat.add_lt_add_right (hψ h) _, ENNReal.ofReal M • (Q : Measure ℝ²).withDensity fun x => (χ x : ENNReal),
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩, fun f hf hfc => ?_⟩
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf
  let g : BoundedContinuousFunction ℝ² ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => cut x * f x) (continuous_cut.mul hf) C
    (fun x => by
      rw [norm_mul, Real.norm_of_nonneg (cut_nonneg x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cut_le_one x)).trans (hC x))
  have h1 := (hlim' g).const_mul M
  have h2 : M * ∫ x, g x ∂(Q : Measure ℝ²) = ∫ x, f x ∂(ENNReal.ofReal M • (Q : Measure ℝ²).withDensity fun x => (χ x : ENNReal)) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hM0.le, integral_withDensity_eq_integral_smul hχ, smul_eq_mul]
    rfl
  rw [← h2]
  refine h1.congr fun n => ?_
  change M * ∫ x, cut x * f x ∂(filled (s (ψ n + n₀)) (c (ψ n + n₀)) (p (ψ n + n₀)) M) = _
  rw [integral_filled (g := fun x => cut x * f x) hM0 (hc _) (by simp [cut_farPt]), mul_inv_cancel_left₀ hM0.ne']
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [cut_eq_one (hn₀ _ (Nat.le_add_left _ _) t ht), one_mul]

end

end E99Hoop.Limit
