module

public import E99Hoop.Dens.Translate
public import E99Hoop.Dens.Coord

@[expose] public section

/-! # P3 at one point, first half: the mass of small disks is comparable to `r`, and both sides are fat

`PointData`: a set `A` whose flux has the density `g` with respect to `m`, a Lebesgue point `x` of `g` with value `c ≠ 0`, `Iso` near `x`,
and `m(B̄(x, r)) / r` doesn't tend to 0. Then `m(B̄(x, r))` lies between two multiples of `r`, and `A` and its complement both
fill a fixed share of every small disk round `x`.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

/-- The function `ψ` moved to `x` and scaled by `r`. -/
noncomputable def scal (ψ : Pl → ℝ) (x : Pl) (r : ℝ) (z : Pl) : ℝ := ψ (r⁻¹ • (z - x))

lemma hasFDerivAt_scal {G : Set Pl} {ψ : Pl → ℝ} (hψ : IsTest G ψ) (x : Pl) (r : ℝ) (z : Pl) :
    HasFDerivAt (scal ψ x r) ((fderiv ℝ ψ (r⁻¹ • (z - x))).comp (r⁻¹ • ContinuousLinearMap.id ℝ Pl)) z := by
  have h1 : HasFDerivAt (fun z : Pl => r⁻¹ • (z - x)) (r⁻¹ • ContinuousLinearMap.id ℝ Pl) z :=
    ((hasFDerivAt_id z).sub_const x).const_smul r⁻¹
  exact HasFDerivAt.comp z (hψ.diff _).hasFDerivAt h1

lemma fderiv_scal {G : Set Pl} {ψ : Pl → ℝ} (hψ : IsTest G ψ) (x : Pl) (r : ℝ) (z v : Pl) :
    fderiv ℝ (scal ψ x r) z v = r⁻¹ * fderiv ℝ ψ (r⁻¹ • (z - x)) v := by
  rw [(hasFDerivAt_scal hψ x r z).fderiv]
  simp

lemma scal_test {ψ : Pl → ℝ} (hψ : IsTest (ball 0 2) ψ) (x : Pl) {r : ℝ} (hr : 0 < r) : IsTest (ball x (2 * r)) (scal ψ x r) := by
  have hh : IsCompact ((fun w : Pl => x + r • w) '' tsupport ψ) :=
    hψ.compact.isCompact.image (continuous_const.add (continuous_const_smul r))
  have hsub : tsupport (scal ψ x r) ⊆ (fun w : Pl => x + r • w) '' tsupport ψ := by
    refine closure_minimal (fun z hz => ⟨r⁻¹ • (z - x), subset_tsupport _ hz, ?_⟩) hh.isClosed
    simp only
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  refine ⟨hψ.smooth.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹),
    hh.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have h1 := hψ.supp hw
  rw [mem_ball, dist_zero_right] at h1
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith

lemma exists_fderiv_bound {G : Set Pl} {ψ : Pl → ℝ} (hψ : IsTest G ψ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ w v : Pl, |fderiv ℝ ψ w v| ≤ L * ‖v‖ := by
  obtain ⟨L, hL⟩ := hψ.compact_fderiv.exists_bound_of_continuous hψ.cont_fderiv
  refine ⟨max L 1, le_max_right _ _, fun w v => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ ψ w).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hL w).trans (le_max_left _ _)) (norm_nonneg _))

/-- The derivative of the scaled function: at most `L / r`, and 0 off the disk. -/
lemma fderiv_scal_le {ψ : Pl → ℝ} (hψ : IsTest (ball 0 2) ψ) {L : ℝ} (hL : ∀ w v : Pl, |fderiv ℝ ψ w v| ≤ L * ‖v‖) (x : Pl) {r : ℝ}
    (hr : 0 < r) {ν : Pl} (hν : ‖ν‖ = 1) (z : Pl) :
    |fderiv ℝ (scal ψ x r) z ν| ≤ (ball x (2 * r)).indicator (fun _ => L / r) z := by
  by_cases hz : z ∈ ball x (2 * r)
  · rw [indicator_of_mem hz, fderiv_scal hψ, abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div]
    have := hL (r⁻¹ • (z - x)) ν
    rw [hν, mul_one] at this
    gcongr
  · rw [indicator_of_notMem hz, (scal_test hψ x hr).fderiv_eq_zero hz]
    simp

lemma setIntegral_scal_le {ψ : Pl → ℝ} (hψ : IsTest (ball 0 2) ψ) {L : ℝ} (hL : ∀ w v : Pl, |fderiv ℝ ψ w v| ≤ L * ‖v‖) (x : Pl)
    {r : ℝ} (hr : 0 < r) {ν : Pl} (hν : ‖ν‖ = 1) (B : Set Pl) :
    |∫ z in B, fderiv ℝ (scal ψ x r) z ν| ≤ L / r * volume.real (ball x (2 * r) ∩ B) := by
  have hi : Integrable ((ball x (2 * r)).indicator fun _ => L / r) (volume.restrict B) :=
    ((integrable_indicator_iff isOpen_ball.measurableSet).2 (integrableOn_const measure_ball_lt_top.ne)).integrableOn
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun z => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    exact fderiv_scal_le hψ hL x hr hν z
  · rw [integral_indicator isOpen_ball.measurableSet, Measure.restrict_restrict isOpen_ball.measurableSet, setIntegral_const,
      smul_eq_mul, mul_comm]

/-- Eventually for small positive `r` means: up to some `r₀`. -/
lemma ev_iff {p : ℝ → Prop} : (∀ᶠ r in 𝓝[>] (0 : ℝ), p r) ↔ ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → p r := by
  constructor
  · intro h
    obtain ⟨u, hu, h⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 h
    exact ⟨u, hu, fun r h1 h2 => h ⟨h1, h2⟩⟩
  · rintro ⟨r₀, h0, h⟩
    filter_upwards [Ioc_mem_nhdsGT h0] with r hr using h r hr.1 hr.2

lemma ev_scale {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), p r) {a : ℝ} (ha : 0 < a) : ∀ᶠ r in 𝓝[>] (0 : ℝ), p (a * r) := by
  obtain ⟨r₀, h0, h⟩ := ev_iff.1 h
  exact ev_iff.2 ⟨r₀ / a, by positivity, fun r h1 h2 => h _ (by positivity) (by rwa [le_div_iff₀ ha, mul_comm] at h2)⟩

/-- What is known at a Lebesgue point of the density of the class `A`. -/
structure PointData (G : Set Pl) (m : Measure Pl) (A : Set Pl) (g : Pl → Pl) (x c : Pl) : Prop where
  isOpen : IsOpen G
  mem : x ∈ G
  meas : MeasurableSet A
  int : Integrable g m
  flux : HasFlux G m A g
  leb : Tendsto (fun r : ℝ => (∫ z in closedBall x r, ‖g z - c‖ ∂m) / m.real (closedBall x r)) (𝓝[>] 0) (𝓝 0)
  ne : c ≠ 0
  iso : ∃ K, 0 ≤ K ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), volume.real (ball x r ∩ A) ≤ K * m.real (closedBall x (2 * r)) ^ 2 ∨
    volume.real (ball x r \ A) ≤ K * m.real (closedBall x (2 * r)) ^ 2
  thick : ¬ Tendsto (fun r : ℝ => m.real (closedBall x r) / r) (𝓝[>] 0) (𝓝 0)

namespace PointData

variable {G : Set Pl} {m : Measure Pl} {A : Set Pl} {g : Pl → Pl} {x c : Pl}

lemma norm_pos (h : PointData G m A g x c) : 0 < ‖c‖ := norm_pos_iff.2 h.ne

lemma norm_dir (h : PointData G m A g x c) : ‖‖c‖⁻¹ • c‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.norm_pos.ne']

lemma inner_dir (h : PointData G m A g x c) : inner ℝ (‖c‖⁻¹ • c) c = ‖c‖ := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have := h.norm_pos.ne'
  field_simp

lemma ev_subset (h : PointData G m A g x c) : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ G := by
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 h.isOpen x h.mem
  exact ev_iff.2 ⟨ε / 2, by positivity, fun r _ h2 => (closedBall_subset_ball (by linarith)).trans hεG⟩

variable [IsFiniteMeasure m]

lemma int_sub (h : PointData G m A g x c) : Integrable (fun z => ‖g z - c‖) m := (h.int.sub (integrable_const c)).norm

lemma osc_mono (h : PointData G m A g x c) {B B' : Set Pl} (hB : B ⊆ B') :
    ∫ z in B, ‖g z - c‖ ∂m ≤ ∫ z in B', ‖g z - c‖ ∂m :=
  setIntegral_mono_set h.int_sub.integrableOn (ae_of_all _ fun _ => norm_nonneg _) hB.eventuallySubset

lemma osc_le (h : PointData G m A g x c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ z in closedBall x r, ‖g z - c‖ ∂m ≤ ε * m.real (closedBall x r) := by
  filter_upwards [h.leb.eventually_lt_const hε] with r hr
  rcases (measureReal_nonneg (μ := m) (s := closedBall x r)).eq_or_lt with h0 | h0
  · have h1 : m (closedBall x r) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm
    rw [Measure.restrict_eq_zero.2 h1, integral_zero_measure, ← h0, mul_zero]
  · exact ((div_lt_iff₀ h0).1 hr).le

/-- The flux of a scaled test function through the boundary of `A`. -/
lemma flux_scal (h : PointData G m A g x c) {ψ : Pl → ℝ} (hψ : IsTest (ball 0 2) ψ) (h1 : ∀ z, |ψ z| ≤ 1) {r : ℝ} (hr : 0 < r)
    (hG : closedBall x (2 * r) ⊆ G) :
    |(∫ z in A, fderiv ℝ (scal ψ x r) z (‖c‖⁻¹ • c)) - ‖c‖ * ∫ z, scal ψ x r z ∂m| ≤ ∫ z in closedBall x (2 * r), ‖g z - c‖ ∂m := by
  have ht := scal_test hψ x hr
  have hi1 : Integrable (fun z => scal ψ x r z * inner ℝ (‖c‖⁻¹ • c) (g z)) m := by
    obtain ⟨M, hM⟩ := ht.compact.exists_bound_of_continuous ht.cont
    exact (h.int.const_inner _).bdd_mul ht.cont.aestronglyMeasurable (ae_of_all _ hM)
  rw [h.flux _ _ (ht.mono (ball_subset_closedBall.trans hG)), ← integral_const_mul,
    ← integral_sub hi1 ((ht.integrable m).const_mul _), ← integral_indicator isClosed_closedBall.measurableSet, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h.int_sub.indicator isClosed_closedBall.measurableSet) (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ closedBall x (2 * r)
  · rw [indicator_of_mem hz]
    have e1 : scal ψ x r z * inner ℝ (‖c‖⁻¹ • c) (g z) - ‖c‖ * scal ψ x r z =
        scal ψ x r z * inner ℝ (‖c‖⁻¹ • c) (g z - c) := by
      rw [inner_sub_right, h.inner_dir]
      ring
    rw [e1, norm_mul, Real.norm_eq_abs]
    have e2 : ‖inner ℝ (‖c‖⁻¹ • c) (g z - c)‖ ≤ ‖g z - c‖ := by
      have := norm_inner_le_norm (𝕜 := ℝ) (‖c‖⁻¹ • c) (g z - c)
      rwa [h.norm_dir, one_mul] at this
    calc _ ≤ 1 * ‖g z - c‖ := mul_le_mul (h1 _) e2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [indicator_of_notMem hz, ht.eq_zero fun h' => hz (ball_subset_closedBall h')]
    simp

/-- The mass of a disk is bounded by the area of `A`, and by the area of its complement, in the double disk. -/
lemma mass_le (h : PointData G m A g x c) : ∃ L : ℝ, 1 ≤ L ∧ ∀ r, 0 < r → closedBall x (2 * r) ⊆ G →
    ‖c‖ * m.real (closedBall x r) ≤ L / r * volume.real (ball x (2 * r) ∩ A) + ∫ z in closedBall x (2 * r), ‖g z - c‖ ∂m ∧
    ‖c‖ * m.real (closedBall x r) ≤ L / r * volume.real (ball x (2 * r) \ A) + ∫ z in closedBall x (2 * r), ‖g z - c‖ ∂m := by
  obtain ⟨χ, hχ, h0, h1, hK⟩ := exists_test_one (isCompact_closedBall (0 : Pl) 1) (isOpen_ball (x := (0 : Pl)) (ε := 2))
    (closedBall_subset_ball (by norm_num))
  obtain ⟨L, hL1, hL⟩ := exists_fderiv_bound hχ
  refine ⟨L, hL1, fun r hr hG => ?_⟩
  have ht := scal_test hχ x hr
  have hf := abs_le.1 (h.flux_scal hχ (fun z => by rw [abs_of_nonneg (h0 z)]; exact h1 z) hr hG)
  have hm : m.real (closedBall x r) ≤ ∫ z, scal χ x r z ∂m := by
    have e1 : m.real (closedBall x r) = ∫ z, (closedBall x r).indicator (fun _ => (1 : ℝ)) z ∂m := by
      rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    rw [e1]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator isClosed_closedBall.measurableSet) (ht.integrable m) fun z => ?_
    by_cases hz : z ∈ closedBall x r
    · simp only [indicator_of_mem hz]
      refine (hK _ ?_).ge
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, div_le_one hr]
      exact hz
    · simp only [indicator_of_notMem hz]
      exact h0 _
  have hm' := mul_le_mul_of_nonneg_left hm h.norm_pos.le
  have hA := abs_le.1 (setIntegral_scal_le hχ hL x hr h.norm_dir A)
  have hAc := abs_le.1 (setIntegral_scal_le hχ hL x hr h.norm_dir Aᶜ)
  have hsum := integral_add_compl h.meas (ht.integrable_fderiv_apply (‖c‖⁻¹ • c))
  rw [integral_fderiv_eq_zero ht] at hsum
  rw [← Set.sdiff_eq] at hAc
  constructor <;> linarith [hf.1, hf.2, hA.1, hA.2, hAc.1, hAc.2]

/-- **Upper bound:** the mass of small disks is at most a multiple of the radius. -/
lemma upper (h : PointData G m A g x c) : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), m.real (closedBall x r) ≤ K₁ * r := by
  have hc := h.norm_pos
  have hpi := Real.pi_pos
  obtain ⟨L, hL1, hL⟩ := h.mass_le
  obtain ⟨r₀, hr₀, hr⟩ := ev_iff.1 ((ev_scale h.ev_subset two_pos).and (ev_scale (h.osc_le (ε := ‖c‖ / 4) (by positivity)) two_pos))
  set K := 4 * Real.pi * L / ‖c‖ with hK
  have hK0 : 0 < K := by positivity
  set K₁ := 2 * K + m.real univ / r₀ with hK₁
  have hu : 0 ≤ m.real univ / r₀ := by positivity
  have hstep : ∀ r, 0 < r → r ≤ r₀ → m.real (closedBall x r) ≤ K * r + m.real (closedBall x (2 * r)) / 4 := by
    intro r h1 h2
    have h3 := (hL r h1 (hr r h1 h2).1).1
    have h4 := (hr r h1 h2).2
    have h5 : volume.real (ball x (2 * r) ∩ A) ≤ Real.pi * (2 * r) ^ 2 := by
      rw [← volume_real_ball x (by linarith)]
      exact measureReal_mono inter_subset_left measure_ball_lt_top.ne
    have h6 : L / r * volume.real (ball x (2 * r) ∩ A) ≤ ‖c‖ * (K * r) := by
      calc _ ≤ L / r * (Real.pi * (2 * r) ^ 2) := by gcongr
        _ = ‖c‖ * (K * r) := by rw [hK]; field_simp; ring
    refine le_of_mul_le_mul_left ?_ hc
    linarith
  have key : ∀ n : ℕ, ∀ r, r₀ / 2 ^ n ≤ r → m.real (closedBall x r) ≤ K₁ * r := by
    intro n
    induction n with
    | zero =>
      intro r h1
      rw [pow_zero, div_one] at h1
      have h2 : m.real (closedBall x r) ≤ m.real univ := measureReal_mono (subset_univ _)
      have h3 : m.real univ = m.real univ / r₀ * r₀ := by field_simp
      have h4 : m.real univ / r₀ * r₀ ≤ K₁ * r := mul_le_mul (by linarith) h1 hr₀.le (by linarith)
      linarith
    | succ n ih =>
      intro r h1
      by_cases h2 : r₀ / 2 ^ n ≤ r
      · exact ih r h2
      push Not at h2
      have h0 : 0 < r := lt_of_lt_of_le (by positivity) h1
      have h3 : r ≤ r₀ := h2.le.trans (div_le_self hr₀.le (one_le_pow₀ (by norm_num)))
      have h4 : r₀ / 2 ^ n ≤ 2 * r := by
        have : r₀ / 2 ^ (n + 1) = r₀ / 2 ^ n / 2 := by rw [pow_succ]; field_simp
        linarith
      have h5 := hstep r h0 h3
      have h6 := ih (2 * r) h4
      nlinarith
  refine ⟨K₁, by linarith, ev_iff.2 ⟨r₀, hr₀, fun r h1 _ => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (r₀ / r)
  refine key n r ?_
  have h2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  rw [div_le_iff₀ (by positivity)]
  have h3 := (div_lt_iff₀ h1).1 (hn.trans h2)
  linarith [mul_comm r ((2 : ℝ) ^ n)]

/-- **Lower bound:** the mass of small disks is at least a multiple of the radius. -/
lemma lower (h : PointData G m A g x c) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ε₀ * r ≤ m.real (closedBall x r) := by
  have hc := h.norm_pos
  obtain ⟨L, hL1, hL⟩ := h.mass_le
  obtain ⟨K, hK0, hK⟩ := h.iso
  obtain ⟨r₀, hr₀, hr⟩ := ev_iff.1 ((h.ev_subset).and ((h.osc_le (ε := ‖c‖ / 32) (by positivity)).and (ev_scale hK (a := 1 / 2) (by norm_num))))
  set ε₁ := ‖c‖ / (128 * (L * K + 1)) with hε₁
  have hLK : 0 ≤ L * K := by positivity
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁' : L * K * 4 * ε₁ ≤ ‖c‖ / 32 := by
    have : ε₁ * (128 * (L * K + 1)) = ‖c‖ := by rw [hε₁]; field_simp
    nlinarith
  -- one step
  have hstep : ∀ r η, 0 < r → 4 * r ≤ r₀ → η ≤ ε₁ → m.real (closedBall x (4 * r)) ≤ η * (4 * r) →
      m.real (closedBall x r) ≤ η / 4 * r := by
    intro r η h1 h2 h3 h4
    have h5 := hL r h1 ((closedBall_subset_closedBall (by linarith)).trans (hr (4 * r) (by linarith) h2).1)
    have h6 := (hr (4 * r) (by linarith) h2).2.1
    have h7 := (hr (4 * r) (by linarith) h2).2.2
    rw [show 1 / 2 * (4 * r) = 2 * r by ring, show 2 * (2 * r) = 4 * r by ring] at h7
    have h8 := h.osc_mono (closedBall_subset_closedBall (x := x) (show 2 * r ≤ 4 * r by linarith))
    set M4 := m.real (closedBall x (4 * r)) with hM4
    have hM0 : 0 ≤ M4 := measureReal_nonneg
    have h9 : ‖c‖ * m.real (closedBall x r) ≤ L / r * (K * M4 ^ 2) + ‖c‖ / 32 * M4 := by
      have hLr : 0 ≤ L / r := by positivity
      rcases h7 with h7 | h7
      · linarith [h5.1, mul_le_mul_of_nonneg_left h7 hLr]
      · linarith [h5.2, mul_le_mul_of_nonneg_left h7 hLr]
    have h10 : L / r * (K * M4 ^ 2) ≤ ‖c‖ / 32 * M4 := by
      calc L / r * (K * M4 ^ 2) = L * K * (M4 / r) * M4 := by field_simp
        _ ≤ L * K * (4 * ε₁) * M4 := by
            have : M4 / r ≤ 4 * ε₁ := by
              rw [div_le_iff₀ h1]
              nlinarith
            gcongr
        _ ≤ ‖c‖ / 32 * M4 := by
            refine mul_le_mul_of_nonneg_right ?_ hM0
            linarith
    refine le_of_mul_le_mul_left ?_ hc
    nlinarith
  refine ⟨ε₁ / 4, by positivity, ?_⟩
  by_contra hcon
  have : ∃ r₁, 0 < r₁ ∧ r₁ ≤ r₀ ∧ m.real (closedBall x r₁) < ε₁ / 4 * r₁ := by
    by_contra! h'
    exact hcon (ev_iff.2 ⟨r₀, hr₀, h'⟩)
  obtain ⟨r₁, hr₁, hr₁₀, hr₁m⟩ := this
  have key0 : ∀ k : ℕ, ∀ r, r₁ / 4 ^ (k + 1) ≤ r → r ≤ r₁ → m.real (closedBall x r) ≤ ε₁ * r := by
    intro k
    induction k with
    | zero =>
      intro r h1 h2
      have h3 : m.real (closedBall x r) ≤ m.real (closedBall x r₁) := measureReal_mono (closedBall_subset_closedBall h2)
      have h4 : r₁ ≤ 4 * r := by
        rw [zero_add, pow_one] at h1
        linarith
      nlinarith
    | succ k ih =>
      intro r h1 h2
      by_cases h3 : r₁ / 4 ^ (k + 1) ≤ r
      · exact ih r h3 h2
      push Not at h3
      have h0 : 0 < r := lt_of_lt_of_le (by positivity) h1
      have h4 : r₁ / 4 ^ (k + 1) ≤ 4 * r := by
        have : r₁ / 4 ^ (k + 1 + 1) = r₁ / 4 ^ (k + 1) / 4 := by rw [pow_succ _ (k + 1)]; field_simp
        linarith
      have h5 : 4 * r ≤ r₁ := by
        have h6 : r₁ / 4 ^ (k + 1) ≤ r₁ / 4 := by
          refine div_le_div_of_nonneg_left hr₁.le (by norm_num) ?_
          exact le_self_pow₀ (by norm_num) (by omega)
        linarith
      have h6 := hstep r ε₁ h0 (h5.trans hr₁₀) le_rfl (ih _ h4 h5)
      nlinarith
  have key1 : ∀ r, 0 < r → r ≤ r₁ → m.real (closedBall x r) ≤ ε₁ * r := by
    intro r h1 h2
    obtain ⟨n, hn⟩ := exists_nat_gt (r₁ / r)
    refine key0 n r ?_ h2
    have h3 : (n : ℝ) < 4 ^ (n + 1) := by
      have h4 : n < 4 ^ (n + 1) := (Nat.lt_succ_self n).trans (Nat.lt_pow_self (by norm_num))
      exact_mod_cast h4
    rw [div_le_iff₀ (by positivity)]
    have h4 := (div_lt_iff₀ h1).1 (hn.trans h3)
    linarith [mul_comm r ((4 : ℝ) ^ (n + 1))]
  have key : ∀ n : ℕ, ∀ r, 0 < r → r ≤ r₁ / 4 ^ n → m.real (closedBall x r) ≤ ε₁ / 4 ^ n * r := by
    intro n
    induction n with
    | zero =>
      intro r h1 h2
      simpa using key1 r h1 (by simpa using h2)
    | succ n ih =>
      intro r h1 h2
      have e1 : r₁ / 4 ^ (n + 1) = r₁ / 4 ^ n / 4 := by rw [pow_succ]; field_simp
      have e2 : ε₁ / 4 ^ (n + 1) = ε₁ / 4 ^ n / 4 := by rw [pow_succ]; field_simp
      have h3 : 4 * r ≤ r₁ / 4 ^ n := by linarith
      have h4 : r₁ / 4 ^ n ≤ r₁ := div_le_self hr₁.le (one_le_pow₀ (by norm_num))
      rw [e2]
      exact hstep r _ h1 (by linarith) (div_le_self hε₁0.le (one_le_pow₀ (by norm_num))) (ih _ (by linarith) h3)
  refine h.thick ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (ε₁ / ε)
  have h3 : ε₁ / 4 ^ n < ε := by
    have h4 : (n : ℝ) < 4 ^ n := by exact_mod_cast Nat.lt_pow_self (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    have h5 := (div_lt_iff₀ hε).1 (hn.trans h4)
    linarith [mul_comm ε ((4 : ℝ) ^ n)]
  refine ev_iff.2 ⟨r₁ / 4 ^ n, by positivity, fun r h1 h2 => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ h3
  rw [div_le_iff₀ h1]
  exact key n r h1 h2

/-- **Both sides are fat.** -/
lemma fat (h : PointData G m A g x c) : ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    c₃ * r ^ 2 ≤ volume.real (ball x r ∩ A) ∧ c₃ * r ^ 2 ≤ volume.real (ball x r \ A) := by
  have hc := h.norm_pos
  obtain ⟨L, hL1, hL⟩ := h.mass_le
  obtain ⟨K₁, hK₁, hup⟩ := h.upper
  obtain ⟨ε₀, hε₀, hlo⟩ := h.lower
  have hL0 : 0 < L := by linarith
  refine ⟨‖c‖ * ε₀ / (8 * L), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h.ev_subset, hup, ev_scale hlo (a := 1 / 2) (by norm_num),
    h.osc_le (ε := ‖c‖ * ε₀ / (4 * K₁)) (by positivity)] with r hr hG h1 h2 h3
  have hr : 0 < r := hr
  have h4 := hL (1 / 2 * r) (by positivity) (by rwa [show 2 * (1 / 2 * r) = r by ring])
  rw [show 2 * (1 / 2 * r) = r by ring] at h4
  have h5 : ∫ z in closedBall x r, ‖g z - c‖ ∂m ≤ ‖c‖ * ε₀ / 4 * r := by
    calc _ ≤ ‖c‖ * ε₀ / (4 * K₁) * (K₁ * r) := h3.trans (by gcongr)
      _ = _ := by field_simp
  have h6 := mul_le_mul_of_nonneg_left h2 hc.le
  have key : ∀ V : ℝ, ‖c‖ * m.real (closedBall x (1 / 2 * r)) ≤ L / (1 / 2 * r) * V + ∫ z in closedBall x r, ‖g z - c‖ ∂m →
      ‖c‖ * ε₀ / (8 * L) * r ^ 2 ≤ V := by
    intro V hV
    have h7 : ‖c‖ * ε₀ / 4 * r ≤ L / (1 / 2 * r) * V := by linarith
    have h8 : L / (1 / 2 * r) * V = 2 * L * V / r := by field_simp
    rw [h8, le_div_iff₀ hr] at h7
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨key _ h4.1, key _ h4.2⟩

end PointData

end E99Hoop.Dens
