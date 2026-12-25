module

public import E99Hoop.Interfaces.Smooth
public import E99Hoop.Interfaces.RimFacts
public import E99Hoop.Dens.DiskRim
public import E99Hoop.Dens.Count

@[expose] public section

/-!
# Traces and flux on the unit disk, from the density calculus

`trace_and_flux`: classes in the unit disk with `Iso` and with the price `b` for every place where two of them meet have a trace at almost every angle, and
the flux inequality holds for Lipschitz functions. The density calculus itself (`rim_structure`, `isRim_disk`, `count_density_abs`) is by Lean push HDENS.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

noncomputable section

/-- Near a point of the circle the disk has a fixed share of the area. -/
theorem area_near (α : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (r / 2) ^ 2 * π ≤ volume.real (Metric.ball (0 : ℝ²) 1 ∩ Metric.ball (e α) r) := by
  have hsub : Metric.ball ((1 - r / 2) • e α) (r / 2) ⊆ Metric.ball (0 : ℝ²) 1 ∩ Metric.ball (e α) r := by
    intro z hz
    rw [Metric.mem_ball] at hz
    have h1 : dist ((1 - r / 2) • e α) (0 : ℝ²) = 1 - r / 2 := by
      rw [dist_zero_right, norm_smul, norm_e, mul_one, Real.norm_of_nonneg (by linarith)]
    have h2 : dist ((1 - r / 2) • e α) (e α) = r / 2 := by
      rw [dist_eq_norm, show (1 - r / 2) • e α - e α = (-(r / 2)) • e α by module, norm_smul, norm_e, mul_one, norm_neg, Real.norm_of_nonneg (by linarith)]
    constructor
    · have := dist_triangle z ((1 - r / 2) • e α) 0
      rw [Metric.mem_ball]
      linarith
    · have := dist_triangle z ((1 - r / 2) • e α) (e α)
      rw [Metric.mem_ball]
      linarith
  have hv : volume.real (Metric.ball ((1 - r / 2) • e α) (r / 2)) = (r / 2) ^ 2 * π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    simp [Real.pi_pos.le]
  rw [← hv]
  exact measureReal_mono hsub ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne

/-- Two disjoint classes don't have the trace at one point. -/
theorem not_two_traces {E E' : Set ℝ²} (hd : Disjoint E E') (α : ℝ) (h : HasTrace E α) (h' : HasTrace E' α) : False := by
  have h1 := h.add h'
  rw [add_zero] at h1
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, volume.real ((Metric.ball 0 1 ∩ Metric.ball (e α) r) \ E) / r ^ 2 +
      volume.real ((Metric.ball 0 1 ∩ Metric.ball (e α) r) \ E') / r ^ 2 < 1 / 2 := h1.eventually_lt_const (by norm_num)
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨r, hr2, hr3, hr0⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
  have hr0 : 0 < r := hr0
  set D := Metric.ball (0 : ℝ²) 1 ∩ Metric.ball (e α) r with hD
  have hfin : volume D ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have h4 : D ⊆ (D \ E) ∪ (D \ E') := by
    intro z hz
    by_cases h5 : z ∈ E
    · exact Or.inr ⟨hz, fun h6 => Set.disjoint_left.1 hd h5 h6⟩
    · exact Or.inl ⟨hz, h5⟩
  have h5 : volume.real D ≤ volume.real (D \ E) + volume.real (D \ E') :=
    (measureReal_mono h4 (ne_top_of_le_ne_top hfin (measure_mono (Set.union_subset Set.sdiff_subset Set.sdiff_subset)))).trans (measureReal_union_le _ _)
  have h6 := area_near α hr0 hr3.le
  rw [← add_div, div_lt_iff₀ (by positivity)] at hr2
  nlinarith [Real.pi_gt_three, sq_nonneg r, mul_pos hr0 hr0]

theorem hasTrace_add_two_pi (E : Set ℝ²) (α : ℝ) : HasTrace E (α + 2 * π) ↔ HasTrace E α := by
  unfold HasTrace
  rw [e_add_two_pi]

/-- What holds at almost every angle of one turn holds at almost every angle. -/
theorem ae_of_ae_turn {p : ℝ → Prop} (hp : ∀ x, p (x + 2 * π) ↔ p x) (h : ∀ᵐ α, α ∈ Set.Ioc (-π) π → p α) : ∀ᵐ α, p α := by
  have hper : Function.Periodic p (2 * π) := fun x => propext (hp x)
  have h1 : ∀ᵐ α : ℝ, ∀ k : ℤ, α + -(k • (2 * π)) ∈ Set.Ioc (-π) π → p (α + -(k • (2 * π))) :=
    ae_all_iff.2 fun k => (measurePreserving_add_right volume (-(k • (2 * π)))).quasiMeasurePreserving.ae h
  filter_upwards [h1] with α hα
  have h2 := toIocMod_mem_Ioc Real.two_pi_pos (-π) α
  rw [toIocMod, sub_eq_add_neg, show -π + 2 * π = π by ring] at h2
  have h3 := hα _ h2
  rwa [← sub_eq_add_neg, hper.sub_zsmul_eq] at h3

/-- Integrals over the part of one turn in a periodic set don't depend on where the turn starts. -/
theorem setIntegral_turn {S : Set ℝ} (hS : MeasurableSet S) (hp : ∀ x, x + 2 * π ∈ S ↔ x ∈ S) {F : ℝ → ℝ} (hF : Function.Periodic F (2 * π)) :
    ∫ x in S ∩ Set.Ioc (-π) π, F x = ∫ x in S ∩ turn, F x := by
  have hπ := Real.pi_pos
  have hper : Function.Periodic (S.indicator F) (2 * π) := by
    intro x
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hp x).2 h), hF x]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hp x).1 h')]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add, intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by positivity),
    setIntegral_indicator hS, setIntegral_indicator hS] at h
  rwa [Set.inter_comm S, Set.inter_comm S]

theorem lipschitz_e : LipschitzWith 1 e := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := abs_sin_le_self ((x - y) / 2)
  rw [abs_div, abs_two] at h
  rw [dist_e_e, NNReal.coe_one, one_mul, Real.dist_eq]
  linarith

theorem lipschitz_on_circle {Λ : NNReal} {f : ℝ² → ℝ} (h : LipschitzWith Λ f) : LipschitzWith Λ fun t => f (e t) := by
  have h1 := h.comp lipschitz_e
  rwa [mul_one] at h1

/-- The cutoff: 1 on the disk of radius 5/4, 0 off the disk of radius 3/2. -/
def cut : ContDiffBump (0 : ℝ²) where
  rIn := 5 / 4
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem cut_mul_eq (ψ : ℝ² → ℝ) {z : ℝ²} (hz : ‖z‖ ≤ 1) : (fun z => cut z * ψ z) =ᶠ[𝓝 z] ψ := by
  have h : Metric.ball (0 : ℝ²) (5 / 4) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  filter_upwards [h] with y hy
  rw [cut.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

/-- The field of `ψ`: near the closed unit disk the turned gradient, with compact support. -/
def field (ψ : ℝ² → ℝ) : ℝ² → ℝ² := rotGrad fun z => cut z * ψ z

theorem field_eq (ψ : ℝ² → ℝ) {z : ℝ²} (hz : ‖z‖ ≤ 1) : field ψ z = rotGrad ψ z := rotGrad_congr (cut_mul_eq ψ hz)

theorem tsupport_field (ψ : ℝ² → ℝ) : tsupport (field ψ) ⊆ Metric.closedBall 0 (3 / 2) := by
  refine (tsupport_rotGrad _).trans ((tsupport_mul_subset_left (f := cut) (g := ψ)).trans ?_)
  rw [cut.tsupport_eq]
  exact le_rfl

theorem arc_eq : Dens.arcMeasure 0 1 (Metric.ball 0 2) = (volume.restrict (Set.Ioc (-π) π)).map e := by
  have h1 : Dens.circ 0 1 = e := funext fun α => by simp [Dens.circ]
  rw [Dens.arcMeasure, h1, ENNReal.ofReal_one, one_smul]
  refine Measure.restrict_eq_self_of_ae_mem ((ae_map_iff continuous_e.measurable.aemeasurable Metric.isOpen_ball.measurableSet).2 ?_)
  refine Eventually.of_forall fun α => ?_
  change dist (e α) 0 < 2
  rw [dist_zero_right, norm_e]
  norm_num

/-- What is asked of the places where two classes meet: the mass there is at least `b` per unit of length. -/
def Priced (b : ℝ) {ι : Type} (m : Measure ℝ²) (E : ι → Set ℝ²) : Prop :=
  ∀ᵐ x ∂m, ∀ (i j : ι) (c : ℝ²), i ≠ j → c ≠ 0 → Dens.FlatAt m x c → Dens.FillsHalf (E i) x (-c) → Dens.FillsHalf (E j) x c → ‖c‖ ≤ 1 / b

/-- **Traces, and the flux inequality for Lipschitz functions.** -/
theorem trace_and_flux {ι : Type} [Countable ι] {μ : Measure ℝ²} [IsFiniteMeasure μ] {E : ι → Set ℝ²} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hE : Dens.IsPartition (Metric.ball (0 : ℝ²) 1) E) (hiso : Dens.Iso (Metric.ball (0 : ℝ²) 1) μ E C)
    (hprice : Priced b (μ.restrict (Metric.ball 0 1)) E) :
    (∀ᵐ α, ∃ i, HasTrace (E i) α) ∧
      ∀ (ψ : ι → ℝ² → ℝ) (Λ κ : NNReal), (∀ i, LipschitzWith Λ (ψ i)) → (∀ i j, LipschitzWith κ (fun z => ψ i z - ψ j z)) →
        ∑' i, ∫ α in {α | HasTrace (E i) α} ∩ turn, deriv (fun t => ψ i (e t)) α ≤ κ * (μ.real (Metric.ball 0 1) / b) := by
  have hR := Dens.isRim_disk (0 : ℝ²) one_pos (G' := Metric.ball 0 2) Metric.isOpen_ball (by rw [mul_one])
  have hG : Metric.ball (0 : ℝ²) 1 ∩ Metric.ball 0 2 = Metric.ball 0 1 := Set.inter_eq_left.2 (Metric.ball_subset_ball (by norm_num))
  rw [hG, arc_eq] at hR
  have hfin : IsFiniteMeasure ((volume.restrict (Set.Ioc (-π) π)).map e) := by infer_instance
  obtain ⟨C₁, -, hrs⟩ := Dens.rim_structure.{0} C hC one_pos
  obtain ⟨g, hg⟩ := hrs hR hE hiso
  have hn : ∀ α, (1 : ℝ)⁻¹ • (e α - 0) = e α := fun α => by simp
  -- the rim point by point
  have hT : ∀ᵐ α, α ∈ Set.Ioc (-π) π → ∃ i, g i (e α) = e α ∧ (∀ l, l ≠ i → g l (e α) = 0) ∧ HasTrace (E i) α := by
    have h1 := ae_of_ae_map continuous_e.measurable.aemeasurable hg.trace
    refine (ae_restrict_iff' measurableSet_Ioc).1 ?_
    filter_upwards [h1] with α hα
    obtain ⟨i, hi⟩ := hα
    exact ⟨i, by rw [hi.dens, hn], hi.other, hi.fills⟩
  refine ⟨ae_of_ae_turn (fun x => exists_congr fun i => hasTrace_add_two_pi (E i) x) ?_, ?_⟩
  · filter_upwards [hT] with α hα h
    obtain ⟨i, -, -, hi⟩ := hα h
    exact ⟨i, hi⟩
  have hKm : ∀ i, MeasurableSet {α | HasTrace (E i) α} := fun i => measurableSet_trace (hE.meas i)
  have hKp : ∀ i x, x + 2 * π ∈ {α | HasTrace (E i) α} ↔ x ∈ {α | HasTrace (E i) α} := fun i x => hasTrace_add_two_pi (E i) x
  have hKd : Pairwise (Function.onFun Disjoint fun i => {α | HasTrace (E i) α}) := fun i j hij =>
    Set.disjoint_left.2 fun α h1 h2 => not_two_traces (hE.disj hij) α h1 h2
  -- one class, one smooth function
  have key : ∀ (i : ι) (ψ : ℝ² → ℝ), ContDiff ℝ 2 ψ →
      ∫ α in {α | HasTrace (E i) α} ∩ turn, deriv (fun t => ψ (e t)) α = ∫ z, (inner ℝ (field ψ z) (g i z) : ℝ) ∂(μ.restrict (Metric.ball 0 1)) := by
    intro i ψ hψ
    have hc : ContDiff ℝ 2 fun z => cut z * ψ z := cut.contDiff.mul hψ
    have hP : ContDiff ℝ 1 (field ψ) := contDiff_rotGrad hc
    have h1 := hg.flux i (field ψ) hP ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_field ψ))
      ((tsupport_field ψ).trans (Metric.closedBall_subset_ball (by norm_num)))
    have h2 : ∀ z, Dens.divg (field ψ) z = 0 := divg_rotGrad hc
    simp only [h2, integral_zero] at h1
    have hnm : Measurable fun z : ℝ² => (1 : ℝ)⁻¹ • (z - 0) := by fun_prop
    have hA : MeasurableSet {z | g i z = (1 : ℝ)⁻¹ • (z - 0)} := measurableSet_eq_fun (hg.meas i) hnm
    have hcont : Continuous fun z : ℝ² => (inner ℝ (field ψ z) ((1 : ℝ)⁻¹ • (z - 0)) : ℝ) :=
      hP.continuous.inner (by fun_prop)
    rw [setIntegral_map hA hcont.aestronglyMeasurable continuous_e.measurable.aemeasurable,
      Measure.restrict_restrict (continuous_e.measurable hA)] at h1
    have h3 : (e ⁻¹' {z | g i z = (1 : ℝ)⁻¹ • (z - 0)} ∩ Set.Ioc (-π) π : Set ℝ) =ᵐ[volume] ({α | HasTrace (E i) α} ∩ Set.Ioc (-π) π : Set ℝ) := by
      filter_upwards [hT] with α hα
      change (g i (e α) = (1 : ℝ)⁻¹ • (e α - 0) ∧ α ∈ Set.Ioc (-π) π) ↔ (HasTrace (E i) α ∧ α ∈ Set.Ioc (-π) π)
      rw [hn]
      refine and_congr_left fun h => ?_
      obtain ⟨k, hk1, hk2, hk3⟩ := hα h
      constructor
      · intro h4
        by_cases hik : i = k
        · rwa [hik]
        · have h5 := norm_e α
          rw [← h4, hk2 i hik, norm_zero] at h5
          exact absurd h5 zero_ne_one
      · intro h4
        by_cases hik : i = k
        · rwa [hik]
        · exact (not_two_traces (hE.disj hik) α h4 hk3).elim
    rw [setIntegral_congr_set h3] at h1
    have h4 : ∀ α, (inner ℝ (field ψ (e α)) ((1 : ℝ)⁻¹ • (e α - 0)) : ℝ) = -deriv (fun t => ψ (e t)) α := by
      intro α
      have h5 : HasDerivAt (fun t => ψ (e t)) (fderiv ℝ ψ (e α) (J (e α))) α :=
        HasFDerivAt.comp_hasDerivAt (f := e) α (hψ.differentiable two_ne_zero _).hasFDerivAt (Dens.hasDerivAt_e α)
      rw [hn, field_eq ψ (norm_e α).le, inner_rotGrad, h5.deriv]
    simp only [h4, integral_neg] at h1
    rw [setIntegral_turn (hKm i) (hKp i) (fun x => by
      have h6 : (fun t => ψ (e t)) = fun t => ψ (e (t + 2 * π)) := funext fun t => by rw [e_add_two_pi]
      conv_rhs => rw [h6]
      exact (deriv_comp_add_const (fun t => ψ (e t)) (2 * π) x).symm)] at h1
    linarith
  -- the sum for smooth functions
  have hball : ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : ℝ²) 1)), ‖x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le
  have hgb : ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : ℝ²) 1)), ∀ i, ‖g i x‖ ≤ 1 / b := by
    have hb0 : 0 ≤ 1 / b := by positivity
    filter_upwards [hg.pair, hprice] with x h1 h2 l
    rcases h1 with h1 | ⟨i, j, h1⟩
    · rwa [h1 l, norm_zero]
    · have h3 := h2 i j (g i x) h1.ne h1.ne_zero h1.flat h1.fills_left h1.fills_right
      by_cases hl : l = i
      · rwa [hl]
      · by_cases hl' : l = j
        · rwa [hl', h1.opp, norm_neg]
        · rwa [h1.other l hl hl', norm_zero]
  have smooth : ∀ (ψ : ι → ℝ² → ℝ) (Λ κ : NNReal), (∀ i, ContDiff ℝ 2 (ψ i)) → (∀ i, LipschitzWith Λ (ψ i)) →
      (∀ i j, LipschitzWith κ (fun z => ψ i z - ψ j z)) →
      ∑' i, ∫ α in {α | HasTrace (E i) α} ∩ turn, deriv (fun t => ψ i (e t)) α ≤ κ * (μ.real (Metric.ball 0 1) / b) := by
    intro ψ Λ κ hs h1 h2
    obtain ⟨S, hS1, hS2⟩ := Dens.count_density_abs (m := μ.restrict (Metric.ball (0 : ℝ²) 1)) hg.meas (ae_add_measure_iff.1 hg.bound).1 hg.pair
      (V := fun i => field (ψ i)) (fun i => (contDiff_rotGrad (cut.contDiff.mul (hs i))).continuous) (Λ := Λ) Λ.2
      (fun i => by
        filter_upwards [hball] with x hx
        rw [field_eq _ hx]
        exact norm_rotGrad_le Λ.2 (norm_fderiv_le_of_lipschitz ℝ (h1 i)))
      (φ := fun _ => 1) (integrable_const _) (fun _ => zero_le_one) (κ := κ) κ.2 hb
      (by
        filter_upwards [hball] with x hx i j
        rw [field_eq _ hx, field_eq _ hx, rotGrad_sub ((hs i).differentiable two_ne_zero x) ((hs j).differentiable two_ne_zero x)]
        exact norm_rotGrad_le κ.2 (norm_fderiv_le_of_lipschitz ℝ (h2 i j)))
      hgb
    simp only [one_mul] at hS1
    simp_rw [fun i => key i (ψ i) (hs i)]
    rw [hS1.tsum_eq]
    refine (le_abs_self S).trans (hS2.trans (le_of_eq ?_))
    simp
    ring
  -- the limit
  intro ψ Λ κ h1 h2
  have hlim := tendsto_tsum_deriv (Λ := Λ) (a := 0) (b := 2 * π) hKm hKd (f := fun i n t => moll n (ψ i) (e t)) (g := fun i t => ψ i (e t))
    (fun i n => lipschitz_on_circle (lipschitz_moll n (h1 i)))
    (fun i => tendsto_setIntegral_deriv (Λ := Λ) (fun n => lipschitz_on_circle (lipschitz_moll n (h1 i)))
      (lipschitz_on_circle (h1 i)) (fun x => tendsto_moll (h1 i) (e x)) (hKm i))
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  refine smooth (fun i => moll n (ψ i)) Λ κ (fun i => contDiff_moll n (h1 i).continuous) (fun i => lipschitz_moll n (h1 i)) fun i j => ?_
  have h3 : (fun z => moll n (ψ i) z - moll n (ψ j) z) = moll n fun z => ψ i z - ψ j z :=
    funext fun z => moll_sub n (h1 i).continuous (h1 j).continuous z
  rw [h3]
  exact lipschitz_moll n (h2 i j)

end

end E99Hoop
