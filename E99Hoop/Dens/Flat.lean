module

public import E99Hoop.Dens.Point

@[expose] public section

/-! # P3 at one point, second half: `A` fills a half disk, and `m` is length on the line

From the translation estimate and the double count: `A` fills the half disk `{⟨z - x, c⟩ < 0}` up to `o(r²)` and has area
`o(r²)` in the other one. Then a scaled test function `ψ` has `(1/r) ∫ ψ((z - x)/r) dm → (1/‖c‖) ∫ ψ(t τ) dt`, and `FlatAt` follows.
No blow-up, no subsequence, no limit measure.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

namespace PointData

variable {G : Set Pl} {m : Measure Pl} [IsFiniteMeasure m] {A : Set Pl} {g : Pl → Pl} {x c : Pl}

omit [IsFiniteMeasure m] in
lemma inner_le_of_dir (h : PointData G m A g x c) {v : Pl} (hv : inner ℝ v (‖c‖⁻¹ • c) ≤ 0) : inner ℝ v c ≤ 0 := by
  rw [real_inner_smul_right] at hv
  exact nonpos_of_mul_nonpos_right hv (inv_pos.2 h.norm_pos)

lemma measurable_level (x ν : Pl) : Measurable fun z : Pl => inner ℝ (z - x) ν :=
  ((continuous_id.sub continuous_const).inner continuous_const).measurable

/-- Off a strip of width `κ r` the wrong points on either side have small area. -/
lemma half_off (h : PointData G m A g x c) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {η : ℝ} (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume.real ({z | z ∈ ball x r ∧ inner ℝ (z - x) (‖c‖⁻¹ • c) < -(κ * r)} \ A) ≤ η * r ^ 2 ∧
    volume.real ({z | z ∈ ball x r ∧ κ * r < inner ℝ (z - x) (‖c‖⁻¹ • c)} ∩ A) ≤ η * r ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨c₃, hc₃, hfat⟩ := h.fat
  obtain ⟨K₁, hK₁, hup⟩ := h.upper
  set ν := ‖c‖⁻¹ • c with hν
  set ε := η * (c₃ * κ ^ 2) / (8 * Real.pi * K₁) with hε
  filter_upwards [self_mem_nhdsWithin, h.ev_subset, hup, ev_scale hfat hκ, h.osc_le (ε := ε) (by positivity)] with r hr hG h1 h2 h3
  have hr : 0 < r := hr
  have hκr : κ * r ≤ r := mul_le_of_le_one_left hr.le hκ1
  have hκr0 : 0 < κ * r := by positivity
  set D := ∫ z in closedBall x r, ‖g z - c‖ ∂m with hD
  have hD0 : 0 ≤ D := setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => norm_nonneg _
  have hDle : D ≤ ε * (K₁ * r) := h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hWb : Bornology.IsBounded (ball x r) := isBounded_ball
  -- the common step
  have key : ∀ S T : Set Pl, MeasurableSet S → MeasurableSet T → S ⊆ ball x r → T ⊆ ball x r → S ⊆ A → (∀ z ∈ T, z ∉ A) →
      (∀ a ∈ S, ∀ z ∈ T, inner ℝ (z - x) ν ≤ inner ℝ (a - x) ν) →
      volume.real S * volume.real T ≤ 2 * r * D * (Real.pi * (2 * r) ^ 2) := by
    intro S T hS hT hSW hTW hSA hTA hle
    have hlong : ∀ v a, a ∈ S → a + v ∈ T → ‖v‖ ≤ 2 * r := by
      intro v a ha hav
      have e1 := mem_ball.1 (hSW ha)
      have e2 := mem_ball.1 (hTW hav)
      have e3 := dist_triangle_right (a + v) a x
      rw [dist_eq_norm, add_sub_cancel_left] at e3
      linarith
    refine double_count hS hT ((measure_mono hSW).trans_lt measure_ball_lt_top).ne (by linarith) hlong fun v hv => ?_
    by_cases hne : ∃ a, a ∈ S ∧ a + v ∈ T
    · obtain ⟨a, ha, hav⟩ := hne
      have e1 : inner ℝ v ν ≤ 0 := by
        have e2 := hle a ha _ hav
        rw [show a + v - x = (a - x) + v by abel, inner_add_left] at e2
        linarith
      have e3 := translate_le h.meas h.int h.flux isOpen_ball (convex_ball x r) hWb (ball_subset_closedBall.trans hG)
        (h.inner_le_of_dir e1)
      have e4 : volume.real {a | a ∈ S ∧ a + v ∈ T} ≤ volume.real {z | (z ∈ ball x r ∧ z + v ∈ ball x r) ∧ z ∈ A ∧ z + v ∉ A} :=
        measureReal_mono (fun b hb => ⟨⟨hSW hb.1, hTW hb.2⟩, hSA hb.1, hTA _ hb.2⟩)
          ((measure_mono (show {z | (z ∈ ball x r ∧ z + v ∈ ball x r) ∧ z ∈ A ∧ z + v ∉ A} ⊆ ball x r from fun b hb => hb.1.1)).trans_lt (measure_ball_lt_top (x := x) (r := r))).ne
      calc _ ≤ _ := e4
        _ ≤ _ := e3
        _ ≤ 2 * r * D := mul_le_mul hv (h.osc_mono ball_subset_closedBall)
            (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ => norm_nonneg _) (by linarith)
    · have : {a | a ∈ S ∧ a + v ∈ T} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun ha => hne ⟨a, ha⟩
      rw [this, measureReal_empty]
      positivity
  have hfin : ∀ F V : ℝ, 0 ≤ F → c₃ * (κ * r) ^ 2 ≤ V → V * F ≤ 2 * r * D * (Real.pi * (2 * r) ^ 2) → F ≤ η * r ^ 2 := by
    intro F V hF hV hVF
    have e1 : c₃ * (κ * r) ^ 2 * F ≤ c₃ * (κ * r) ^ 2 * (η * r ^ 2) := by
      calc _ ≤ V * F := mul_le_mul_of_nonneg_right hV hF
        _ ≤ 2 * r * D * (Real.pi * (2 * r) ^ 2) := hVF
        _ ≤ 2 * r * (ε * (K₁ * r)) * (Real.pi * (2 * r) ^ 2) := by gcongr
        _ = _ := by rw [hε]; field_simp; ring
    exact le_of_mul_le_mul_left e1 (by positivity)
  have hlev := measurable_level x ν
  have habs : ∀ z ∈ ball x (κ * r), |inner ℝ (z - x) ν| ≤ κ * r := by
    intro z hz
    have e1 := abs_real_inner_le_norm (z - x) ν
    rw [hν, h.norm_dir, mul_one, ← dist_eq_norm] at e1
    exact e1.trans (mem_ball.1 hz).le
  have hF1 : MeasurableSet {z | z ∈ ball x r ∧ inner ℝ (z - x) ν < -(κ * r)} :=
    isOpen_ball.measurableSet.inter (measurableSet_lt hlev measurable_const)
  have hF2 : MeasurableSet {z | z ∈ ball x r ∧ κ * r < inner ℝ (z - x) ν} :=
    isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const hlev)
  constructor
  · refine hfin _ _ measureReal_nonneg h2.1 (key _ _ (isOpen_ball.measurableSet.inter h.meas) (hF1.diff h.meas) ?_ ?_ ?_ ?_ ?_)
    · exact inter_subset_left.trans (ball_subset_ball hκr)
    · exact fun z hz => hz.1.1
    · exact inter_subset_right
    · exact fun z hz => hz.2
    · intro a ha z hz
      have e1 := (abs_le.1 (habs a ha.1)).1
      exact hz.1.2.le.trans e1
  · refine hfin _ _ measureReal_nonneg h2.2 ?_
    rw [mul_comm]
    refine key _ _ (hF2.inter h.meas) (isOpen_ball.measurableSet.diff h.meas) ?_ ?_ ?_ ?_ ?_
    · exact fun z hz => hz.1.1
    · exact sdiff_subset.trans (ball_subset_ball hκr)
    · exact inter_subset_right
    · exact fun z hz => hz.2
    · intro a ha z hz
      have e1 := (abs_le.1 (habs z hz.1)).2
      exact e1.trans ha.1.2.le

/-- **`A` fills the half disk behind `c`,** and has area `o(r²)` in the other one. -/
lemma halves (h : PointData G m A g x c) {η : ℝ} (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume.real ({z | z ∈ ball x r ∧ inner ℝ (z - x) (‖c‖⁻¹ • c) < 0} \ A) ≤ η * r ^ 2 ∧
    volume.real ({z | z ∈ ball x r ∧ 0 ≤ inner ℝ (z - x) (‖c‖⁻¹ • c)} ∩ A) ≤ η * r ^ 2 := by
  obtain ⟨τ, hτ⟩ := exists_frame h.norm_dir
  have hκ : 0 < min 1 (η / 8) := lt_min one_pos (by positivity)
  filter_upwards [self_mem_nhdsWithin, h.half_off hκ (min_le_left _ _) (η := η / 2) (by positivity)] with r hr h1
  have hr : 0 < r := hr
  set κ := min 1 (η / 8) with hκd
  have hstrip := hτ.strip_le x hr.le (k := κ * r) (by positivity)
  have hs : 4 * r * (κ * r) ≤ η / 2 * r ^ 2 := by
    have : κ ≤ η / 8 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg r)]
  have hbfin : ∀ S : Set Pl, S ⊆ ball x r → volume S ≠ ⊤ := fun S hS => ((measure_mono hS).trans_lt measure_ball_lt_top).ne
  constructor
  · have hsub : {z | z ∈ ball x r ∧ inner ℝ (z - x) (‖c‖⁻¹ • c) < 0} \ A ⊆
        ({z | z ∈ ball x r ∧ inner ℝ (z - x) (‖c‖⁻¹ • c) < -(κ * r)} \ A) ∪
          {z | z ∈ ball x r ∧ |inner ℝ (z - x) (‖c‖⁻¹ • c)| ≤ κ * r} := by
      rintro z ⟨⟨hz1, hz2⟩, hz3⟩
      by_cases h2 : inner ℝ (z - x) (‖c‖⁻¹ • c) < -(κ * r)
      · exact Or.inl ⟨⟨hz1, h2⟩, hz3⟩
      · push Not at h2
        exact Or.inr ⟨hz1, abs_le.2 ⟨h2, hz2.le.trans (by positivity)⟩⟩
    have h3 := (measureReal_mono hsub (hbfin _ (union_subset (fun z hz => hz.1.1) fun z hz => hz.1))).trans (measureReal_union_le _ _)
    linarith [h1.1]
  · have hsub : {z | z ∈ ball x r ∧ 0 ≤ inner ℝ (z - x) (‖c‖⁻¹ • c)} ∩ A ⊆
        ({z | z ∈ ball x r ∧ κ * r < inner ℝ (z - x) (‖c‖⁻¹ • c)} ∩ A) ∪
          {z | z ∈ ball x r ∧ |inner ℝ (z - x) (‖c‖⁻¹ • c)| ≤ κ * r} := by
      rintro z ⟨⟨hz1, hz2⟩, hz3⟩
      by_cases h2 : κ * r < inner ℝ (z - x) (‖c‖⁻¹ • c)
      · exact Or.inl ⟨⟨hz1, h2⟩, hz3⟩
      · push Not at h2
        have : 0 ≤ κ * r := by positivity
        exact Or.inr ⟨hz1, abs_le.2 ⟨by linarith, h2⟩⟩
    have h3 := (measureReal_mono hsub (hbfin _ (union_subset (fun z hz => hz.1.1) fun z hz => hz.1))).trans (measureReal_union_le _ _)
    linarith [h1.2]

/-- **The scaled limit:** `m` near `x` is length on the line, divided by `‖c‖`. -/
lemma blow (h : PointData G m A g x c) {τ : Pl} (hτ : IsFrame τ (‖c‖⁻¹ • c)) {ψ : Pl → ℝ} (hψ : IsTest (ball 0 2) ψ)
    (h1 : ∀ z, |ψ z| ≤ 1) {η : ℝ} (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |‖c‖ * (∫ z, scal ψ x r z ∂m) - r * ∫ t : ℝ, ψ (t • τ)| ≤ η * r := by
  obtain ⟨L, hL1, hL⟩ := exists_fderiv_bound hψ
  obtain ⟨K₁, hK₁, hup⟩ := h.upper
  have hL0 : 0 < L := by linarith
  filter_upwards [self_mem_nhdsWithin, ev_scale h.ev_subset two_pos, ev_scale hup two_pos,
    ev_scale (h.osc_le (ε := η / (4 * K₁)) (by positivity)) two_pos,
    ev_scale (h.halves (η := η / (16 * L)) (by positivity)) two_pos] with r hr hG h2 h3 h4
  have hr : 0 < r := hr
  set ν := ‖c‖⁻¹ • c with hν
  have ht := scal_test hψ x hr
  have e1 := h.flux_scal hψ h1 hr hG
  have e2 : ∫ z in closedBall x (2 * r), ‖g z - c‖ ∂m ≤ η / 2 * r := by
    calc _ ≤ η / (4 * K₁) * (K₁ * (2 * r)) := h3.trans (by gcongr)
      _ = _ := by field_simp; ring
  set H : Set Pl := {z | inner ℝ (z - x) ν < 0} with hH
  have hHm : MeasurableSet H := measurableSet_lt (measurable_level x ν) measurable_const
  -- the half plane
  have e3 : ∫ z in H, fderiv ℝ (scal ψ x r) z ν = r * ∫ t : ℝ, ψ (t • τ) := by
    rw [hτ.flux_half ht x]
    have e4 : ∀ t : ℝ, scal ψ x r (x + t • τ) = (fun s : ℝ => ψ (s • τ)) (r⁻¹ * t) := fun t => by
      simp only [scal]
      rw [add_sub_cancel_left, smul_smul]
    simp_rw [e4]
    rw [Measure.integral_comp_inv_mul_left (fun s : ℝ => ψ (s • τ)) r, abs_of_pos hr, smul_eq_mul]
  have hi := ht.integrable_fderiv_apply ν
  have e5 := integral_inter_add_sdiff (s := A) hHm hi.integrableOn
  have e6 := integral_inter_add_sdiff (s := H) h.meas hi.integrableOn
  rw [inter_comm] at e6
  have f1 := setIntegral_scal_le hψ hL x hr h.norm_dir (A \ H)
  have f2 := setIntegral_scal_le hψ hL x hr h.norm_dir (H \ A)
  have hbfin : ∀ S : Set Pl, S ⊆ ball x (2 * r) → volume S ≠ ⊤ := fun S hS => ((measure_mono hS).trans_lt measure_ball_lt_top).ne
  have g1 : volume.real (ball x (2 * r) ∩ (A \ H)) ≤ η / (16 * L) * (2 * r) ^ 2 := by
    refine le_trans (measureReal_mono ?_ ?_) h4.2
    swap
    · exact hbfin _ fun z hz => hz.1.1
    rintro z ⟨hz1, hz2, hz3⟩
    exact ⟨⟨hz1, not_lt.1 hz3⟩, hz2⟩
  have g2 : volume.real (ball x (2 * r) ∩ (H \ A)) ≤ η / (16 * L) * (2 * r) ^ 2 := by
    refine le_trans (measureReal_mono ?_ ?_) h4.1
    swap
    · exact hbfin _ fun z hz => hz.1.1
    rintro z ⟨hz1, hz2, hz3⟩
    exact ⟨⟨hz1, hz2⟩, hz3⟩
  have hLr : 0 ≤ L / r := by positivity
  have g3 : L / r * (η / (16 * L) * (2 * r) ^ 2) = η / 4 * r := by field_simp; ring
  have g1' := (f1.trans (mul_le_mul_of_nonneg_left g1 hLr)).trans g3.le
  have g2' := (f2.trans (mul_le_mul_of_nonneg_left g2 hLr)).trans g3.le
  rw [e3] at e6
  rw [← hν] at e1 g1' g2'
  rw [abs_le] at e1 g1' g2' ⊢
  constructor <;> linarith [e1.1, e1.2, g1'.1, g1'.2, g2'.1, g2'.2]

/-- **`m` is flat at `x`.** -/
theorem flatAt (h : PointData G m A g x c) : FlatAt m x c := by
  have hc := h.norm_pos
  obtain ⟨τ, hτ⟩ := exists_frame h.norm_dir
  have hline : ∀ ψ : Pl → ℝ, Continuous ψ → HasCompactSupport ψ → Integrable fun t : ℝ => ψ (t • τ) := by
    intro ψ hψ hψc
    refine (hψ.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport ?_
    obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
    refine image_eq_zero_of_notMem_tsupport (f := ψ) fun hmem => ht ?_
    have := hR hmem
    rw [mem_closedBall, dist_zero_right] at this
    change ‖t • τ‖ ≤ R at this
    rw [norm_smul, hτ.norm_left, mul_one] at this
    exact abs_le.1 this
  have hnt : ∀ t : ℝ, ‖t • τ‖ = |t| := fun t => by rw [norm_smul, hτ.norm_left, mul_one, Real.norm_eq_abs]
  have hmass : ∀ r, 0 < r → ∀ ψ : Pl → ℝ, IsTest (ball 0 2) ψ → ∀ S T : Set Pl, MeasurableSet S → MeasurableSet T →
      (∀ z, S.indicator (fun _ => (1 : ℝ)) z ≤ scal ψ x r z) → (∀ z, scal ψ x r z ≤ T.indicator (fun _ => (1 : ℝ)) z) →
      m.real S ≤ ∫ z, scal ψ x r z ∂m ∧ ∫ z, scal ψ x r z ∂m ≤ m.real T := by
    intro r hr ψ hψ S T hS hT h1 h2
    have e : ∀ B : Set Pl, MeasurableSet B → ∫ z, B.indicator (fun _ => (1 : ℝ)) z ∂m = m.real B := fun B hB => by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    have hi := (scal_test hψ x hr).integrable m
    rw [← e S hS, ← e T hT]
    exact ⟨integral_mono ((integrable_const (1 : ℝ)).indicator hS) hi h1, integral_mono hi ((integrable_const (1 : ℝ)).indicator hT) h2⟩
  have hsc : ∀ r, 0 < r → ∀ z : Pl, ‖r⁻¹ • (z - x)‖ = dist z x / r := fun r hr z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, dist_eq_norm]
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := min (1 / 2) (‖c‖ * ε / 4) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ ≤ ‖c‖ * ε / 4 := min_le_right _ _
    obtain ⟨ψ, hψ, p0, p1, pK⟩ := exists_test_one (isCompact_closedBall (0 : Pl) 1) (isOpen_ball (x := (0 : Pl)) (ε := 1 + δ))
      (closedBall_subset_ball (by linarith))
    obtain ⟨χ, hχ, q0, q1, qK⟩ := exists_test_one (isCompact_closedBall (0 : Pl) (1 - δ)) (isOpen_ball (x := (0 : Pl)) (ε := 1))
      (closedBall_subset_ball (by linarith))
    have hψ2 : IsTest (ball 0 2) ψ := hψ.mono (ball_subset_ball (by linarith))
    have hχ2 : IsTest (ball 0 2) χ := hχ.mono (ball_subset_ball (by norm_num))
    have hIψ : ∫ t : ℝ, ψ (t • τ) ≤ 2 * (1 + δ) := by
      calc ∫ t : ℝ, ψ (t • τ) ≤ ∫ t : ℝ, (Icc (-(1 + δ)) (1 + δ)).indicator (fun _ => (1 : ℝ)) t := by
            refine integral_mono (hline ψ hψ.cont hψ.compact)
              ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) fun t => ?_
            by_cases ht : t ∈ Icc (-(1 + δ)) (1 + δ)
            · simp only [indicator_of_mem ht]
              exact p1 _
            · simp only [indicator_of_notMem ht]
              refine (hψ.eq_zero fun hmem => ht ?_).le
              rw [mem_ball, dist_zero_right, hnt] at hmem
              exact abs_le.1 hmem.le
        _ = 2 * (1 + δ) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
    have hIχ : 2 * (1 - δ) ≤ ∫ t : ℝ, χ (t • τ) := by
      calc 2 * (1 - δ) = ∫ t : ℝ, (Icc (-(1 - δ)) (1 - δ)).indicator (fun _ => (1 : ℝ)) t := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
        _ ≤ ∫ t : ℝ, χ (t • τ) := by
            refine integral_mono ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)))
              (hline χ hχ.cont hχ.compact) fun t => ?_
            by_cases ht : t ∈ Icc (-(1 - δ)) (1 - δ)
            · simp only [indicator_of_mem ht]
              refine (qK _ ?_).ge
              rw [mem_closedBall, dist_zero_right, hnt]
              exact abs_le.2 ht
            · simp only [indicator_of_notMem ht]
              exact q0 _
    filter_upwards [self_mem_nhdsWithin, h.blow hτ hψ2 (fun z => by rw [abs_of_nonneg (p0 z)]; exact p1 z) (η := δ) hδ0,
      h.blow hτ hχ2 (fun z => by rw [abs_of_nonneg (q0 z)]; exact q1 z) (η := δ) hδ0] with r hr b1 b2
    have hr : 0 < r := hr
    have m1 := (hmass r hr ψ hψ2 (closedBall x r) univ isClosed_closedBall.measurableSet MeasurableSet.univ (fun z => by
      by_cases hz : z ∈ closedBall x r
      · rw [indicator_of_mem hz]
        refine (pK _ ?_).ge
        rw [mem_closedBall, dist_zero_right, hsc r hr, div_le_one hr]
        exact hz
      · rw [indicator_of_notMem hz]
        exact p0 _) (fun z => by rw [indicator_of_mem (mem_univ z)]; exact p1 _)).1
    have m2 := (hmass r hr χ hχ2 ∅ (closedBall x r) MeasurableSet.empty isClosed_closedBall.measurableSet
      (fun z => by rw [indicator_of_notMem (notMem_empty z)]; exact q0 _) (fun z => by
      by_cases hz : z ∈ closedBall x r
      · rw [indicator_of_mem hz]
        exact q1 _
      · rw [indicator_of_notMem hz]
        refine (hχ.eq_zero fun hmem => hz ?_).le
        rw [mem_ball, dist_zero_right, hsc r hr, div_lt_one hr] at hmem
        exact hmem.le)).2
    have n1 := mul_le_mul_of_nonneg_left m1 hc.le
    have n2 := mul_le_mul_of_nonneg_left m2 hc.le
    have n3 := mul_le_mul_of_nonneg_left hIψ hr.le
    have n4 := mul_le_mul_of_nonneg_left hIχ hr.le
    rw [abs_le] at b1 b2
    set M := m.real (closedBall x r) with hM
    have u1 : ‖c‖ * M ≤ (2 + 3 * δ) * r := by linarith [b1.2]
    have u2 : (2 - 3 * δ) * r ≤ ‖c‖ * M := by linarith [b2.1]
    have e1 : M / (2 * r) - 1 / ‖c‖ = (‖c‖ * M - 2 * r) / (2 * r * ‖c‖) := by field_simp
    rw [Real.dist_eq, e1, abs_div, abs_of_pos (show 0 < 2 * r * ‖c‖ by positivity), div_lt_iff₀ (by positivity)]
    have u3 : |‖c‖ * M - 2 * r| ≤ 3 * δ * r := abs_le.2 ⟨by linarith, by linarith⟩
    refine lt_of_le_of_lt u3 ?_
    have u4 := mul_le_mul_of_nonneg_right hδ2 hr.le
    have u5 : 0 < ‖c‖ * ε * r := by positivity
    linarith
  · intro k hk
    set ν := ‖c‖⁻¹ • c with hν
    have hcont : Continuous fun z : Pl => |inner ℝ z ν| := (continuous_id.inner continuous_const).abs
    have hKc : IsCompact (closedBall (0 : Pl) 1 ∩ {z | k ≤ |inner ℝ z ν|}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hcont)
    have hUo : IsOpen (ball (0 : Pl) 2 ∩ {z | 0 < |inner ℝ z ν|}) := isOpen_ball.inter (isOpen_lt continuous_const hcont)
    obtain ⟨ψ, hψ, p0, p1, pK⟩ := exists_test_one hKc hUo fun z hz => ⟨closedBall_subset_ball (by norm_num) hz.1, hk.trans_le hz.2⟩
    have hψ2 : IsTest (ball 0 2) ψ := hψ.mono inter_subset_left
    have hI : ∫ t : ℝ, ψ (t • τ) = 0 := by
      have : ∀ t : ℝ, ψ (t • τ) = 0 := fun t => hψ.eq_zero fun hmem => by
        have h3 : 0 < |inner ℝ (t • τ) ν| := hmem.2
        rw [real_inner_smul_left, hτ.orth, mul_zero, abs_zero] at h3
        exact lt_irrefl _ h3
      simp [this]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      h.blow hτ hψ2 (fun z => by rw [abs_of_nonneg (p0 z)]; exact p1 z) (η := ‖c‖ * ε / 2) (by positivity)] with r hr b1
    have hr : 0 < r := hr
    have hSm1 : MeasurableSet {z : Pl | k * r ≤ |inner ℝ (z - x) ν|} :=
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const).abs).measurableSet
    have hSm : MeasurableSet {z | z ∈ closedBall x r ∧ k * r ≤ |inner ℝ (z - x) ν|} :=
      isClosed_closedBall.measurableSet.inter hSm1
    have m1 := (hmass r hr ψ hψ2 _ univ hSm MeasurableSet.univ (fun z => by
      by_cases hz : z ∈ {z | z ∈ closedBall x r ∧ k * r ≤ |inner ℝ (z - x) ν|}
      · rw [indicator_of_mem hz]
        refine (pK _ ⟨?_, ?_⟩).ge
        · rw [mem_closedBall, dist_zero_right, hsc r hr, div_le_one hr]
          exact hz.1
        · change k ≤ |inner ℝ (r⁻¹ • (z - x)) ν|
          rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div, le_div_iff₀ hr]
          exact hz.2
      · rw [indicator_of_notMem hz]
        exact p0 _) (fun z => by rw [indicator_of_mem (mem_univ z)]; exact p1 _)).1
    rw [hI, mul_zero, sub_zero, abs_le] at b1
    have n1 := mul_le_mul_of_nonneg_left m1 hc.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hr]
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt (n1.trans b1.2) ?_) hc.le
    have : 0 < ‖c‖ * ε * r := by positivity
    linarith

end PointData

end E99Hoop.Dens
