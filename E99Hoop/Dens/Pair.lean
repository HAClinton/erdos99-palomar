module

public import E99Hoop.Dens.Labels
public import E99Hoop.Dens.Densities
public import E99Hoop.Dens.Flat

@[expose] public section

/-! # P3: at almost every place of `m` nothing, or exactly two classes along a straight line; `pair_structure`

`pair_structure` is the interface 7.2 of data/erdos-99/hoop/leanplan/h2/RESULT.md with the repairs of referee sk294 (the
classes by concentric disks, clean disks inside `G` with positive radius, the sum of the `‖g i‖` bounded, labels on all disks;
`RealLabels.lean` makes these from labels on rational disks). `pair_of_iso` is the same from `Iso` alone.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

universe u

variable {ι : Type u} {G : Set Pl} {m : Measure Pl} {E : ι → Set Pl} {g : ι → Pl → Pl} {C C₁ : ℝ}

/-- At `x` exactly the classes `i` and `j` meet, along the line normal to `g i x`; `i` lies behind `g i x`, `j` in front. -/
structure PairAt (m : Measure Pl) (E : ι → Set Pl) (g : ι → Pl → Pl) (x : Pl) (i j : ι) : Prop where
  ne : i ≠ j
  ne_zero : g i x ≠ 0
  opp : g j x = -g i x
  other : ∀ l, l ≠ i → l ≠ j → g l x = 0
  flat : FlatAt m x (g i x)
  fills_left : FillsHalf (E i) x (-g i x)
  fills_right : FillsHalf (E j) x (g i x)

/-- The coordinates of a field: test functions, with the coordinates of its derivative. -/
lemma field_coord {P : Pl → Pl} (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport P) (hG : tsupport P ⊆ G) (k : Fin 2) :
    IsTest G (fun z => P z k) ∧ ∀ z v, fderiv ℝ (fun z => P z k) z v = (fderiv ℝ P z v) k := by
  refine ⟨⟨(contDiff_euclidean.1 hP k), hc.comp_left (g := fun w : Pl => w k) rfl, ?_⟩, fun z v => ?_⟩
  · refine (closure_mono fun z hz => ?_).trans hG
    intro h
    exact hz (by simp [h])
  · have h1 := (hP.differentiable one_ne_zero z).hasFDerivAt
    have h2 : HasFDerivAt (fun z => P z k) ((EuclideanSpace.proj k : Pl →L[ℝ] ℝ).comp (fderiv ℝ P z)) z :=
      HasFDerivAt.comp z (EuclideanSpace.proj k : Pl →L[ℝ] ℝ).hasFDerivAt h1
    rw [h2.fderiv]
    rfl

lemma inner_eq_sum (v w : Pl) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The flux identity for fields. -/
lemma flux_field [IsFiniteMeasure m] {A : Set Pl} {g₀ : Pl → Pl} (hgi : Integrable g₀ m) (hg : HasFlux G m A g₀) {P : Pl → Pl}
    (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport P) (hG : tsupport P ⊆ G) :
    ∫ z in A, divg P z = ∫ z, inner ℝ (P z) (g₀ z) ∂m := by
  have h := field_coord hP hc hG
  have h1 : ∀ k : Fin 2, ∫ z in A, fderiv ℝ (fun z => P z k) z (EuclideanSpace.single k 1) = ∫ z, P z k * g₀ z k ∂m := by
    intro k
    rw [hg _ _ (h k).1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [EuclideanSpace.inner_single_left]
  have hi : ∀ k : Fin 2, Integrable (fun z => P z k * g₀ z k) m := by
    intro k
    obtain ⟨M, hM⟩ := (h k).1.compact.exists_bound_of_continuous (h k).1.cont
    have h2 : Integrable (fun z => g₀ z k) m := by
      have := (hgi.const_inner (𝕜 := ℝ) (EuclideanSpace.single k (1 : ℝ)))
      simpa [EuclideanSpace.inner_single_left] using this
    exact h2.bdd_mul (h k).1.cont.aestronglyMeasurable (ae_of_all _ hM)
  have e1 : ∀ z, divg P z = fderiv ℝ (fun z => P z 0) z (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun z => P z 1) z (EuclideanSpace.single 1 1) := by
    intro z
    rw [divg, Fin.sum_univ_two, (h 0).2, (h 1).2]
  simp_rw [e1, inner_eq_sum]
  rw [integral_add ((h 0).1.integrable_fderiv_apply _).integrableOn ((h 1).1.integrable_fderiv_apply _).integrableOn, h1, h1,
    integral_add (hi 0) (hi 1)]

lemma fillsHalf_iff {A : Set Pl} {x v : Pl} : FillsHalf A x v ↔
    ∀ η > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), volume.real ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) v} \ A) ≤ η * r ^ 2 := by
  constructor
  · intro h η hη
    filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const hη] with r hr h1
    have hr : 0 < r := hr
    exact ((div_lt_iff₀ (by positivity)).1 h1).le
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin, h (ε / 2) (by positivity)] with r hr h1
    have hr : 0 < r := hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    refine lt_of_le_of_lt h1 ?_
    have : 0 < ε * r ^ 2 := by positivity
    linarith

lemma PointData.fillsHalf [IsFiniteMeasure m] {A : Set Pl} {g₀ : Pl → Pl} {x c : Pl} (h : PointData G m A g₀ x c) :
    FillsHalf A x (-c) := by
  refine fillsHalf_iff.2 fun η hη => ?_
  filter_upwards [h.halves hη] with r h1
  refine le_trans (le_of_eq ?_) h1.1
  congr 2
  ext z
  have h2 : 0 < inner ℝ (z - x) (-c) ↔ inner ℝ (z - x) (‖c‖⁻¹ • c) < 0 := by
    rw [inner_neg_right, real_inner_smul_right]
    have := inv_pos.2 h.norm_pos
    constructor
    · intro h3
      exact mul_neg_of_pos_of_neg this (by linarith)
    · intro h3
      have := neg_of_mul_neg_right h3 this.le
      linarith
  simp only [mem_ofPred_eq, h2]

/-- Two disjoint sets can't fill two half disks that overlap. -/
lemma opposite_of_fills {A B : Set Pl} (hAB : Disjoint A B) {x ν ν' : Pl} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1)
    (hA : FillsHalf A x ν) (hB : FillsHalf B x ν') : ν' = -ν := by
  by_contra hne
  have h0 : ν + ν' ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
  have h1 : 0 < ‖ν + ν'‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
  rw [norm_add_sq_real, hν, hν'] at h1
  set a := inner ℝ ν ν' with ha
  have ha1 : a ≤ 1 := by
    have := real_inner_le_norm ν ν'
    rwa [hν, hν', mul_one] at this
  set q := (1 + a) / 8 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q ≤ 1 / 4 := by rw [hq]; linarith
  have hpi := Real.pi_pos
  obtain ⟨r, h2, h3, hr⟩ := (((fillsHalf_iff.1 hA (Real.pi * q ^ 2 / 4) (by positivity)).and
    ((fillsHalf_iff.1 hB (Real.pi * q ^ 2 / 4) (by positivity)).and self_mem_nhdsWithin))).exists
  have hr : 0 < r := hr
  set w : Pl := x + (r / 4) • (ν + ν') with hw
  have hnw : ‖ν + ν'‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hν, hν']; norm_num)
  have hin : ∀ z ∈ ball w (q * r), z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν ∧ 0 < inner ℝ (z - x) ν' := by
    intro z hz
    have e0 : ‖z - w‖ < q * r := by rwa [mem_ball, dist_eq_norm] at hz
    have e1 : z - x = (z - w) + (r / 4) • (ν + ν') := by rw [hw]; abel
    have e2 : ‖(r / 4) • (ν + ν')‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    have f1 : ∀ n : Pl, ‖n‖ = 1 → -(q * r) < inner ℝ (z - w) n := fun n hn => by
      have := abs_real_inner_le_norm (z - w) n
      rw [hn, mul_one] at this
      linarith [(abs_le.1 this).1]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, e1]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      nlinarith
    · rw [e1, inner_add_left, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hν, real_inner_comm ν ν', ← ha]
      have := f1 ν hν
      have e3 : r / 4 * (1 ^ 2 + a) = 2 * (q * r) := by rw [hq]; ring
      rw [e3]
      nlinarith [mul_pos hq0 hr]
    · rw [e1, inner_add_left, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hν', ← ha]
      have := f1 ν' hν'
      have e3 : r / 4 * (a + 1 ^ 2) = 2 * (q * r) := by rw [hq]; ring
      rw [e3]
      nlinarith [mul_pos hq0 hr]
  have hsub : ball w (q * r) ⊆ ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν} \ A) ∪ ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν'} \ B) := by
    intro z hz
    obtain ⟨f1, f2, f3⟩ := hin z hz
    by_cases hzA : z ∈ A
    · exact Or.inr ⟨⟨f1, f3⟩, fun hzB => Set.disjoint_left.1 hAB hzA hzB⟩
    · exact Or.inl ⟨⟨f1, f2⟩, hzA⟩
  have h4 := (measureReal_mono hsub ((measure_mono (show ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν} \ A) ∪ ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν'} \ B) ⊆ ball x r from
      union_subset (fun z hz => hz.1.1) fun z hz => hz.1.1)).trans_lt
    (measure_ball_lt_top (μ := (volume : Measure Pl)) (x := x) (r := r))).ne).trans (measureReal_union_le _ _)
  rw [volume_real_ball _ (by positivity)] at h4
  have h5 : 0 < Real.pi * q ^ 2 * r ^ 2 := by positivity
  nlinarith

/-- At almost every point where the density of the class `i` isn't 0 the analysis at a point applies. -/
lemma ae_pointData [Countable ι] [IsFiniteMeasure m] (hG : IsOpen G) (hE : IsPartition G E) (hC : 0 ≤ C) (hiso : Iso G m E C)
    (hg : IsDensity G m E C₁ g) : ∀ᵐ x ∂m, x ∈ G → ∀ i, g i x ≠ 0 → PointData G m (E i) (g i) x (g i x) := by
  have hL : ∀ᵐ x ∂m, ∀ i, Tendsto (fun a => ⨍ y in a, ‖g i y - g i x‖ ∂m) ((Besicovitch.vitaliFamily m).filterAt x) (𝓝 0) :=
    ae_all_iff.2 fun i => (Besicovitch.vitaliFamily m).ae_tendsto_average_norm_sub (hg.int i).locallyIntegrable
  filter_upwards [hL, hg.bound] with x h1 h2 hx i hi
  refine ⟨hG, hx, hE.meas i, hg.int i, hg.flux i, ?_, hi, ⟨C, hC, ?_⟩, ?_⟩
  · refine ((h1 i).comp (Besicovitch.tendsto_filterAt m x)).congr fun r => ?_
    simp only [Function.comp_apply]
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
  · obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG x hx
    refine ev_iff.2 ⟨ε / 4, by positivity, fun r hr hrε => ?_⟩
    obtain ⟨j, hj⟩ := hiso x r hr ((closedBall_subset_ball (by linarith)).trans hεG)
    by_cases hij : j = i
    · exact Or.inr (hij ▸ hj)
    · refine Or.inl ((measureReal_mono ?_ ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne).trans hj)
      exact fun z hz => ⟨hz.1, fun hzj => Set.disjoint_left.1 (hE.disj hij) hzj hz.2⟩
  · intro hthin
    have h3 := h2 {i}
    rw [Finset.sum_singleton, ind_of_notMem (show x ∉ (thin m)ᶜ from fun h => h (mem_thin_of_tendsto hthin)), mul_zero] at h3
    exact hi (norm_le_zero_iff.1 h3)

/-- **P3.** At almost every point of `G` for `m`: all densities vanish, or exactly two classes meet, along a straight line. -/
theorem pair_ae [Countable ι] [IsFiniteMeasure m] (hG : IsOpen G) (hE : IsPartition G E) (hC : 0 ≤ C) (hiso : Iso G m E C)
    (hg : IsDensity G m E C₁ g) : ∀ᵐ x ∂m, x ∈ G → (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j := by
  filter_upwards [ae_pointData hG hE hC hiso hg, hg.sum_zero] with x h1 h2 hx
  by_cases h0 : ∀ i, g i x = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  have hopp : ∀ k l, k ≠ l → g k x ≠ 0 → g l x ≠ 0 → g l x = -g k x := by
    intro k l hkl hk hl
    have pk := h1 hx k hk
    have pl := h1 hx l hl
    have e1 : ‖g k x‖ = ‖g l x‖ := by
      have := tendsto_nhds_unique pk.flatAt.dens pl.flatAt.dens
      rw [one_div, one_div] at this
      exact inv_injective this
    have scale : ∀ {A : Set Pl} {c : Pl}, c ≠ 0 → FillsHalf A x (-c) → FillsHalf A x (-(‖c‖⁻¹ • c)) := by
      intro A c hc hf
      refine fillsHalf_iff.2 fun η hη => ?_
      filter_upwards [fillsHalf_iff.1 hf η hη] with r hr
      refine le_trans (le_of_eq ?_) hr
      congr 2
      ext z
      have h3 : 0 < inner ℝ (z - x) (-(‖c‖⁻¹ • c)) ↔ 0 < inner ℝ (z - x) (-c) := by
        rw [← smul_neg, real_inner_smul_right]
        exact mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hc))
      simp only [mem_ofPred_eq, h3]
    have e2 := opposite_of_fills (hE.disj hkl) (by rw [norm_neg, pk.norm_dir]) (by rw [norm_neg, pl.norm_dir])
      (scale hk pk.fillsHalf) (scale hl pl.fillsHalf)
    rw [neg_inj, ← e1] at e2
    have e3 := congrArg (fun v => ‖g k x‖ • v) e2
    simp only [smul_neg] at e3
    rwa [smul_inv_smul₀ pk.norm_pos.ne', smul_inv_smul₀ pk.norm_pos.ne'] at e3
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ g j x ≠ 0 := by
    by_contra! hcon
    have h3 : HasSum (fun l => g l x) (g i x) := hasSum_single i hcon
    exact hi (h3.unique h2)
  have hjo := hopp i j hji.symm hi hj
  refine ⟨i, j, hji.symm, hi, hjo, fun l hli hlj => ?_, (h1 hx i hi).flatAt, (h1 hx i hi).fillsHalf, ?_⟩
  · by_contra hl
    have e1 := hopp i l hli.symm hi hl
    have e2 := hopp j l hlj.symm hj hl
    rw [hjo, neg_neg, e1] at e2
    have e3 : (2 : ℝ) • g i x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← e2]
      exact neg_add_cancel _
    exact hi ((smul_eq_zero.1 e3).resolve_left two_ne_zero)
  · have := (h1 hx j hj).fillsHalf
    rwa [hjo, neg_neg] at this

/-- **The density calculus from `Iso`.** -/
theorem pair_of_iso (C : ℝ) (hC : 0 ≤ C) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ι : Type u} [Countable ι] {G : Set Pl} {m : Measure Pl}
    [IsFiniteMeasure m] {E : ι → Set Pl}, IsOpen G → IsPartition G E → Iso G m E C →
    ∃ g : ι → Pl → Pl, IsDensity G m E C₁ g ∧
      (∀ i, ∀ P : Pl → Pl, ContDiff ℝ 1 P → HasCompactSupport P → tsupport P ⊆ G →
        ∫ z in E i, divg P z = ∫ z, inner ℝ (P z) (g i z) ∂m) ∧
      ∀ᵐ x ∂m, x ∈ G → (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j := by
  obtain ⟨C₁, hC₁, h⟩ := exists_densities.{u} C hC
  refine ⟨C₁, hC₁, ?_⟩
  intro ι _ G m _ E hG hE hiso
  obtain ⟨g, hg⟩ := h hG hE hiso
  exact ⟨g, hg, fun i P h1 h2 h3 => flux_field (hg.int i) (hg.flux i) h1 h2 h3, pair_ae hG hE hC hiso hg⟩

/-- **`pair_structure`**, the interface 7.2: from a compatible labelling of the clean disks, the classes, their densities, and
the picture at almost every point. The constant depends on `ϑ` only. -/
theorem pair_structure {ϑ : ℝ} (hϑ : 0 < ϑ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ι : Type u} [Countable ι] {G : Set Pl} {m : Measure Pl}
    [IsFiniteMeasure m] {lab : Pl → ℝ → ι}, IsOpen G → Compat G m ϑ lab →
    IsPartition G (classOf G m ϑ lab) ∧
    ∃ g : ι → Pl → Pl, IsDensity G m (classOf G m ϑ lab) C₁ g ∧
      (∀ i, ∀ P : Pl → Pl, ContDiff ℝ 1 P → HasCompactSupport P → tsupport P ⊆ G →
        ∫ z in classOf G m ϑ lab i, divg P z = ∫ z, inner ℝ (P z) (g i z) ∂m) ∧
      ∀ᵐ x ∂m, x ∈ G → (∀ i, g i x = 0) ∨ ∃ i j, PairAt m (classOf G m ϑ lab) g x i j := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, hC₁, h⟩ := pair_of_iso.{u} (1600 * Real.pi / ϑ ^ 2) (by positivity)
  refine ⟨C₁, hC₁, ?_⟩
  intro ι _ G m _ lab hG hc
  have hE := classOf_isPartition (m := m) hG hϑ hc
  exact ⟨hE, h hG hE (iso_of_labels hϑ hc)⟩

/-- **P3 (c).** Where the price of the boundary is at least `b`, the density is at most `1 / b`. -/
lemma FlatAt.norm_le {x c : Pl} (h : FlatAt m x c) (hc : c ≠ 0) {b : ℝ} (hb : 0 < b)
    (hp : ∃ᶠ r in 𝓝[>] (0 : ℝ), b * (2 * r) ≤ m.real (closedBall x r)) : ‖c‖ ≤ 1 / b := by
  have h0 := norm_pos_iff.2 hc
  have h1 : b ≤ 1 / ‖c‖ := by
    refine ge_of_tendsto_of_frequently h.dens ?_
    refine (hp.and_eventually self_mem_nhdsWithin).mono fun r hr => ?_
    have hr0 : 0 < r := hr.2
    rw [le_div_iff₀ (by positivity)]
    exact hr.1
  rw [le_div_iff₀ h0] at h1
  rw [le_div_iff₀ hb]
  linarith

end E99Hoop.Dens
