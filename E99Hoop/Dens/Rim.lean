module

public import E99Hoop.Dens.Count
public import E99Hoop.Dens.IsoRatio

@[expose] public section

/-! # P5: the rim

`G ⊆ G'` open, `σ` the length measure on the rim `G' ∩ ∂G`, `n` the outer normal. What is asked of them (`IsRim`): the rim has area 0,
a disk of radius `ρ` round a rim point has `σ`-mass at least `c₀ ρ`, and the Gauss–Green formula holds for `G` in `G'`. Then add the
outside `G' \ closure G` as one more class and `σ` to the measure: `Iso` holds on `G'`, so P1 to P3 hold up to the rim. At
`σ`-almost every rim point the outside has the density `-n`, so exactly one class `i` meets it, with the density `n`. This gives at
once: one class fills `G` near almost every rim point (`trace`), and the flux formula with the rim term (`flux`).

`HalfRim.lean` and `DiskRim.lean` prove `IsRim` for a straight rim and for circles and arcs.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

universe u

/-- `σ` is length on the rim `G' ∩ ∂G`, `n` the outer normal of `G`. -/
structure IsRim (G G' : Set Pl) (σ : Measure Pl) (n : Pl → Pl) (c₀ : ℝ) : Prop where
  isOpen : IsOpen G
  isOpen' : IsOpen G'
  sub : G ⊆ G'
  null : volume (G' ∩ frontier G) = 0
  conc : σ (G' ∩ frontier G)ᶜ = 0
  meas : Measurable n
  norm : ∀ᵐ x ∂σ, ‖n x‖ = 1
  low : ∀ p ∈ G' ∩ frontier G, ∀ ρ, 0 < ρ → closedBall p ρ ⊆ G' → c₀ * ρ ≤ σ.real (closedBall p ρ)
  green : ∀ φ v, IsTest G' φ → ∫ z in G, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (n z) ∂σ

/-- The classes together with the outside. -/
def withOut {ι : Type u} (G G' : Set Pl) (E : ι → Set Pl) : Option ι → Set Pl
  | none => G' \ closure G
  | some i => E i

/-- A field with vanishing integrals against all test functions vanishes almost everywhere. -/
lemma ae_eq_zero_of_tests {G : Set Pl} {μ : Measure Pl} [IsFiniteMeasure μ] (hG : IsOpen G) {h : Pl → Pl} (hh : Integrable h μ)
    (h1 : ∀ φ : Pl → ℝ, IsTest G φ → ∀ v : Pl, ∫ z, φ z * inner ℝ v (h z) ∂μ = 0) : ∀ᵐ x ∂μ, x ∈ G → h x = 0 := by
  refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG (hh.locallyIntegrable.locallyIntegrableOn _) ?_
  intro φ hφs hφc hφG
  have hφ : IsTest G φ := ⟨hφs.of_le (by exact_mod_cast le_top), hφc, hφG⟩
  obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.cont
  have hi : Integrable (fun z => φ z • h z) μ := hh.bdd_smul M hφ.cont.aestronglyMeasurable (ae_of_all _ hM)
  refine ext_inner_left ℝ fun v => ?_
  rw [inner_zero_right, ← integral_inner hi v, ← h1 φ hφ v]
  exact integral_congr_ae (ae_of_all _ fun z => real_inner_smul_right _ _ _)

section

variable {ι : Type u} {G G' : Set Pl} {m σ : Measure Pl} {E : ι → Set Pl} {n : Pl → Pl} {c₀ C : ℝ}

lemma frontier_eq (hG : IsOpen G) : frontier G = closure G \ G := hG.frontier_eq

lemma withOut_isPartition (hR : IsRim G G' σ n c₀) (hE : IsPartition G E) : IsPartition G' (withOut G G' E) where
  meas := by
    rintro (_ | i)
    · exact hR.isOpen'.measurableSet.diff isClosed_closure.measurableSet
    · exact hE.meas i
  disj := by
    have h1 : ∀ i, Disjoint (G' \ closure G) (E i) := fun i =>
      Set.disjoint_left.2 fun z hz hzi => hz.2 (subset_closure (hE.sub i hzi))
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact h1 j
    · exact (h1 i).symm
    · exact hE.disj fun h => hij (h ▸ rfl)
  sub := by
    rintro (_ | i)
    · exact sdiff_subset
    · exact (hE.sub i).trans hR.sub
  cover := by
    refine measure_mono_null ?_ (measure_union_null hE.cover hR.null)
    rintro z ⟨hz, hz2⟩
    simp only [mem_iUnion, not_exists] at hz2
    by_cases hzG : z ∈ G
    · refine Or.inl ⟨hzG, fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hz2 (some i) hi
    · refine Or.inr ⟨hz, ?_⟩
      rw [frontier_eq hR.isOpen]
      exact ⟨by_contra fun h => hz2 none ⟨hz, h⟩, hzG⟩

lemma withOut_isoFour [IsFiniteMeasure m] [IsFiniteMeasure σ] (hc₀ : 0 < c₀) (hR : IsRim G G' σ n c₀) (hiso : Iso G m E C)
    (hC : 0 ≤ C) : IsoFour G' (m.restrict G + σ) (withOut G G' E) (C + Real.pi / c₀ ^ 2) := by
  have hpi := Real.pi_pos
  intro x r hr hG'
  set M := (m.restrict G + σ).real (closedBall x (4 * r)) with hM
  have hMadd : M = (m.restrict G).real (closedBall x (4 * r)) + σ.real (closedBall x (4 * r)) := measureReal_add_apply
  have hm0 : 0 ≤ (m.restrict G).real (closedBall x (4 * r)) := measureReal_nonneg
  have hs0 : 0 ≤ σ.real (closedBall x (4 * r)) := measureReal_nonneg
  have hsub : closedBall x (2 * r) ⊆ closedBall x (4 * r) := closedBall_subset_closedBall (by linarith)
  have hk : 0 ≤ Real.pi / c₀ ^ 2 := by positivity
  by_cases hmeet : (closedBall x (2 * r) ∩ frontier G).Nonempty
  · obtain ⟨p, hp, hpf⟩ := hmeet
    refine ⟨none, ?_⟩
    have h1 : closedBall p (2 * r) ⊆ closedBall x (4 * r) :=
      closedBall_subset_closedBall' (by have := mem_closedBall.1 hp; linarith)
    have h2 := (hR.low p ⟨hG' (hsub hp), hpf⟩ (2 * r) (by linarith) (h1.trans hG')).trans (measureReal_mono h1)
    have h3 : c₀ * r ≤ M := by nlinarith [mul_pos hc₀ hr]
    have h4 : volume.real (ball x r \ withOut G G' E none) ≤ Real.pi * r ^ 2 := by
      rw [← volume_real_ball x hr.le]
      exact measureReal_mono sdiff_subset measure_ball_lt_top.ne
    refine h4.trans ?_
    have h5 : (c₀ * r) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h6 : Real.pi * r ^ 2 = Real.pi / c₀ ^ 2 * (c₀ * r) ^ 2 := by field_simp
    rw [h6, add_mul]
    have := mul_le_mul_of_nonneg_left h5 hk
    have h7 : 0 ≤ C * M ^ 2 := by positivity
    linarith
  · have hdis : ∀ z ∈ closedBall x (2 * r), z ∉ frontier G := fun z hz hzf => hmeet ⟨z, hz, hzf⟩
    have hconn : IsPreconnected (closedBall x (2 * r)) := (convex_closedBall x _).isPreconnected
    by_cases hin : (closedBall x (2 * r) ∩ G).Nonempty
    · have hsubG : closedBall x (2 * r) ⊆ G := by
        by_contra hnot
        obtain ⟨z, hz, hzG⟩ := Set.not_subset.1 hnot
        have hcov : closedBall x (2 * r) ⊆ G ∪ (closure G)ᶜ := by
          intro w hw
          by_contra h1
          simp only [mem_union, not_or, mem_compl_iff, not_not] at h1
          refine hdis w hw ?_
          rw [frontier_eq hR.isOpen]
          exact ⟨h1.2, h1.1⟩
        obtain ⟨w, -, hw1, hw2⟩ := hconn G (closure G)ᶜ hR.isOpen isClosed_closure.isOpen_compl hcov hin
          ⟨z, hz, (hcov hz).resolve_left hzG⟩
        exact hw2 (subset_closure hw1)
      obtain ⟨i, hi⟩ := hiso x r hr hsubG
      refine ⟨some i, hi.trans ?_⟩
      have h1 : m.real (closedBall x (2 * r)) ≤ M := by
        have h2 : m.real (closedBall x (2 * r)) = (m.restrict G).real (closedBall x (2 * r)) := by
          rw [measureReal_restrict_apply isClosed_closedBall.measurableSet, inter_eq_self_of_subset_left hsubG]
        rw [h2, hMadd]
        have := measureReal_mono (μ := m.restrict G) hsub
        linarith
      have h3 := pow_le_pow_left₀ measureReal_nonneg h1 2
      have h4 : 0 ≤ Real.pi / c₀ ^ 2 * M ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 hC]
    · refine ⟨none, ?_⟩
      have h1 : ball x r \ withOut G G' E none = ∅ := by
        refine sdiff_eq_empty.2 fun z hz => ?_
        have hz2 : z ∈ closedBall x (2 * r) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz
        refine ⟨hG' (hsub hz2), fun hcl => hdis z hz2 ?_⟩
        rw [frontier_eq hR.isOpen]
        exact ⟨hcl, fun hzG => hin ⟨z, hz2, hzG⟩⟩
      rw [h1, measureReal_empty]
      positivity

end

/-- The picture at a rim point with outer normal `ν`: one class `i` meets the rim, and fills `G` near the point. -/
structure TraceAt {ι : Type u} (G : Set Pl) (μ : Measure Pl) (E : ι → Set Pl) (g : ι → Pl → Pl) (x ν : Pl) (i : ι) : Prop where
  dens : g i x = ν
  other : ∀ l, l ≠ i → g l x = 0
  flat : FlatAt μ x ν
  half : FillsHalf (E i) x (-ν)
  fills : Tendsto (fun r : ℝ => volume.real ((G ∩ ball x r) \ E i) / r ^ 2) (𝓝[>] 0) (𝓝 0)

/-- What the calculus gives up to the rim. -/
structure RimStructure {ι : Type u} (G G' : Set Pl) (m σ : Measure Pl) (n : Pl → Pl) (E : ι → Set Pl) (C₁ : ℝ) (g : ι → Pl → Pl) :
    Prop where
  meas : ∀ i, Measurable (g i)
  int : ∀ i, Integrable (g i) (m.restrict G + σ)
  bound : ∀ᵐ x ∂(m.restrict G + σ), ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁
  /-- inside: nothing, or exactly two classes along a straight line -/
  pair : ∀ᵐ x ∂(m.restrict G), (∀ i, g i x = 0) ∨ ∃ i j, PairAt (m.restrict G) E g x i j
  /-- at the rim: one class -/
  trace : ∀ᵐ x ∂σ, ∃ i, TraceAt G (m.restrict G + σ) E g x (n x) i
  /-- the flux formula with the rim term -/
  flux : ∀ i, ∀ P : Pl → Pl, ContDiff ℝ 1 P → HasCompactSupport P → tsupport P ⊆ G' →
    ∫ z in E i, divg P z = ∫ z, inner ℝ (P z) (g i z) ∂(m.restrict G) + ∫ z in {z | g i z = n z}, inner ℝ (P z) (n z) ∂σ

/-- **P5.** The constant depends on the constant of `Iso` and on `c₀` only. -/
theorem rim_structure (C : ℝ) (hC : 0 ≤ C) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {ι : Type u} [Countable ι] {G G' : Set Pl} {m σ : Measure Pl} [IsFiniteMeasure m] [IsFiniteMeasure σ] {n : Pl → Pl}
      {E : ι → Set Pl}, IsRim G G' σ n c₀ → IsPartition G E → Iso G m E C →
      ∃ g : ι → Pl → Pl, RimStructure G G' m σ n E C₁ g := by
  obtain ⟨C₂, hC₂, h2⟩ := iso_of_isoFour.{u} (C + Real.pi / c₀ ^ 2) (by have := Real.pi_pos; positivity)
  obtain ⟨C₁, hC₁, h3⟩ := pair_of_iso.{u} C₂ hC₂
  refine ⟨C₁, hC₁, ?_⟩
  intro ι _ G G' m σ _ _ n E hR hE hiso
  have hE' := withOut_isPartition hR hE
  obtain ⟨g', hg', hfl, hpair⟩ := h3 hR.isOpen' hE' (h2 hE' (withOut_isoFour hc₀ hR hiso hC))
  set μ := m.restrict G + σ with hμ
  have hGm := hR.isOpen.measurableSet
  have hfm : MeasurableSet (frontier G) := isClosed_frontier.measurableSet
  have hGf : ∀ z ∈ G, z ∉ frontier G := fun z hz h => by
    rw [frontier_eq hR.isOpen] at h
    exact h.2 hz
  have hσR : ∀ᵐ z ∂σ, z ∈ G' ∩ frontier G := by
    have := measure_eq_zero_iff_ae_notMem.1 hR.conc
    filter_upwards [this] with z hz using not_not.1 hz
  have hmG : ∀ᵐ z ∂(m.restrict G), z ∈ G := ae_restrict_mem hGm
  have hae : ∀ {p : Pl → Prop}, (∀ᵐ x ∂μ, p x) → (∀ᵐ x ∂(m.restrict G), p x) ∧ ∀ᵐ x ∂σ, p x := fun h => ae_add_measure_iff.1 h
  -- the density of the outside
  let N : Pl → Pl := (frontier G).indicator fun z => -n z
  have hNm : Measurable N := hR.meas.neg.indicator hfm
  have hNi : Integrable N μ := by
    refine (integrable_const (1 : ℝ)).mono' hNm.aestronglyMeasurable (ae_add_measure_iff.2 ⟨?_, ?_⟩)
    · filter_upwards [hmG] with z hz
      simp only [N, indicator_of_notMem (hGf z hz), norm_zero, zero_le_one]
    · filter_upwards [hσR, hR.norm] with z hz h1
      simp only [N, indicator_of_mem hz.2, norm_neg, h1, le_refl]
  have hout : ∀ᵐ x ∂μ, x ∈ G' → g' none x = N x := by
    have key : ∀ᵐ x ∂μ, x ∈ G' → g' none x - N x = 0 := by
      refine ae_eq_zero_of_tests hR.isOpen' ((hg'.int none).sub hNi) fun φ hφ v => ?_
      obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.cont
      have hi1 : ∀ {f : Pl → Pl}, Integrable f μ → Integrable (fun z => φ z * inner ℝ v (f z)) μ := fun hf =>
        (hf.const_inner v).bdd_mul hφ.cont.aestronglyMeasurable (ae_of_all _ hM)
      simp only [inner_sub_right, mul_sub]
      rw [integral_sub (hi1 (hg'.int none)) (hi1 hNi), ← hg'.flux none φ v hφ]
      have e1 : ∫ z, φ z * inner ℝ v (N z) ∂μ = - ∫ z, φ z * inner ℝ v (n z) ∂σ := by
        have hi2 := hi1 hNi
        rw [hμ] at hi2 ⊢
        rw [integral_add_measure hi2.left_of_add_measure hi2.right_of_add_measure, ← integral_neg]
        have e2 : ∫ z, φ z * inner ℝ v (N z) ∂(m.restrict G) = 0 := by
          refine (integral_congr_ae ?_).trans (integral_zero _ _)
          filter_upwards [hmG] with z hz
          simp only [N, indicator_of_notMem (hGf z hz), inner_zero_right, mul_zero]
        rw [e2, zero_add]
        refine integral_congr_ae ?_
        filter_upwards [hσR] with z hz
        simp only [N, indicator_of_mem hz.2, inner_neg_right, mul_neg]
      have e3 : ∫ z in withOut G G' E none, fderiv ℝ φ z v = - ∫ z in G, fderiv ℝ φ z v := by
        have hi := hφ.integrable_fderiv_apply v
        have e4 := integral_add_compl hGm hi
        rw [integral_fderiv_eq_zero hφ v] at e4
        have e5 : ∫ z in Gᶜ, fderiv ℝ φ z v = ∫ z in withOut G G' E none, fderiv ℝ φ z v := by
          rw [← integral_indicator hGm.compl, ← integral_indicator (hE'.meas none)]
          refine integral_congr_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hR.null] with z hz
          by_cases h5 : z ∈ G' \ closure G
          · rw [indicator_of_mem (show z ∈ Gᶜ from fun h => h5.2 (subset_closure h)), indicator_of_mem (show z ∈ withOut G G' E none from h5)]
          · rw [indicator_of_notMem (show z ∉ withOut G G' E none from h5)]
            by_cases h6 : z ∈ G'
            · have h7 : z ∈ G := by
                by_contra h8
                refine hz ⟨h6, ?_⟩
                rw [frontier_eq hR.isOpen]
                exact ⟨by_contra fun h9 => h5 ⟨h6, h9⟩, h8⟩
              rw [indicator_of_notMem (show z ∉ Gᶜ from fun h => h h7)]
            · rw [indicator_of_mem (show z ∈ Gᶜ from fun h => h6 (hR.sub h)), hφ.fderiv_eq_zero h6]
              rfl
        rw [e5] at e4
        linarith
      rw [e1, e3, hR.green φ v hφ]
      ring
    filter_upwards [key] with x hx hxG using sub_eq_zero.1 (hx hxG)
  let g : ι → Pl → Pl := fun i => g' (some i)
  -- the bound
  have hbound : ∀ᵐ x ∂μ, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ := by
    filter_upwards [hg'.bound] with x hx I
    have h1 := hx (I.map Function.Embedding.some)
    rw [Finset.sum_map] at h1
    exact h1.trans (mul_le_of_le_one_right hC₁ (ind_le_one _ _))
  -- inside
  have hin : ∀ᵐ x ∂(m.restrict G), (∀ i, g i x = 0) ∨ ∃ i j, PairAt (m.restrict G) E g x i j := by
    filter_upwards [hmG, (hae hpair).1, (hae hout).1] with x hx h1 h2
    have h3 : g' none x = 0 := by
      rw [h2 (hR.sub hx)]
      exact indicator_of_notMem (hGf x hx) _
    rcases h1 (hR.sub hx) with h4 | ⟨k, l, h4⟩
    · exact Or.inl fun i => h4 (some i)
    right
    have hl0 : g' l x ≠ 0 := by
      rw [h4.opp]
      exact neg_ne_zero.2 h4.ne_zero
    obtain ⟨i, rfl⟩ : ∃ i, k = some i := by
      cases k with
      | none => exact absurd h3 h4.ne_zero
      | some i => exact ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, l = some j := by
      cases l with
      | none => exact absurd h3 hl0
      | some j => exact ⟨j, rfl⟩
    obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hR.isOpen x hx
    have hσ0 : ∀ S ⊆ ball x ε, σ S = 0 := fun S hS =>
      measure_mono_null (fun z hz => show z ∈ (G' ∩ frontier G)ᶜ from fun h => hGf z (hεG (hS hz)) h.2) hR.conc
    have hsame : ∀ S ⊆ ball x ε, μ.real S = (m.restrict G).real S := fun S hS => by
      rw [hμ, measureReal_def, Measure.add_apply, hσ0 S hS, add_zero, measureReal_def]
    have hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ ball x ε :=
      ev_iff.2 ⟨ε / 2, by positivity, fun r _ h => closedBall_subset_ball (by linarith)⟩
    refine ⟨i, j, fun h => h4.ne (h ▸ rfl), h4.ne_zero, h4.opp, fun a h5 h6 => h4.other _ (fun h => h5 (Option.some.inj h))
      (fun h => h6 (Option.some.inj h)), ⟨?_, fun h hh => ?_⟩, h4.fills_left, h4.fills_right⟩
    · refine h4.flat.dens.congr' ?_
      filter_upwards [hball] with r hr
      rw [hsame _ hr]
    · refine (h4.flat.off h hh).congr' ?_
      filter_upwards [hball] with r hr
      rw [hsame _ ((sep_subset _ _).trans hr)]
  -- at the rim
  have hrim : ∀ᵐ x ∂σ, ∃ i, TraceAt G μ E g x (n x) i := by
    filter_upwards [hσR, hR.norm, (hae hpair).2, (hae hout).2] with x hx hn h1 h2
    have h3 : g' none x = -n x := by
      rw [h2 hx.1]
      exact indicator_of_mem hx.2 _
    have hn0 : n x ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
    have h30 : g' none x ≠ 0 := by
      rw [h3]
      exact neg_ne_zero.2 hn0
    -- the pair with the outside in the second place
    have hpr : ∃ i : ι, g' (some i) x = n x ∧ (∀ l : ι, l ≠ i → g' (some l) x = 0) ∧ FlatAt μ x (n x) ∧ FillsHalf (E i) x (-n x) ∧
        FillsHalf (G' \ closure G) x (n x) := by
      have hflat : FlatAt μ x (-n x) → FlatAt μ x (n x) := by
        intro h
        refine ⟨by simpa using h.dens, fun k hk => ?_⟩
        have := h.off k hk
        simpa only [norm_neg, smul_neg, inner_neg_right, abs_neg] using this
      rcases h1 hx.1 with h4 | ⟨k, l, h4⟩
      · exact absurd (h4 none) h30
      cases k with
      | none =>
        cases l with
        | none => exact absurd rfl h4.ne
        | some i =>
          have h5 := h4.opp
          rw [h3, neg_neg] at h5
          have h6 := h4.fills_left
          have h7 := h4.fills_right
          have h8 := h4.flat
          rw [h3] at h7 h8
          rw [h3, neg_neg] at h6
          exact ⟨i, h5, fun a ha => h4.other _ (by simp) (fun h => ha (Option.some.inj h)), hflat h8, h7, h6⟩
      | some i =>
        cases l with
        | none =>
          have h5 : g' (some i) x = n x := by
            have := h4.opp
            rw [h3] at this
            exact (neg_injective this).symm
          have h6 := h4.fills_left
          have h7 := h4.fills_right
          have h8 := h4.flat
          rw [h5] at h6 h7 h8
          exact ⟨i, h5, fun a ha => h4.other _ (fun h => ha (Option.some.inj h)) (by simp), h8, h6, h7⟩
        | some j => exact absurd (h4.other none (by simp) (by simp)) h30
    obtain ⟨i, a1, a2, a3, a4, a5⟩ := hpr
    refine ⟨i, a1, a2, a3, a4, ?_⟩
    obtain ⟨τ, hτ⟩ := exists_frame hn
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin, fillsHalf_iff.1 a4 (ε / 4) (by positivity), fillsHalf_iff.1 a5 (ε / 4) (by positivity)]
      with r hr b1 b2
    have hr : 0 < r := hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    have hsub : (G ∩ ball x r) \ E i ⊆ (({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i) ∪
        ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G))) ∪
        {z | z ∈ ball x r ∧ |inner ℝ (z - x) (n x)| ≤ 0} := by
      rintro z ⟨⟨hzG, hzb⟩, hzE⟩
      rcases lt_trichotomy (inner ℝ (z - x) (n x)) 0 with h | h | h
      · exact Or.inl (Or.inl ⟨⟨hzb, by rw [inner_neg_right]; linarith⟩, hzE⟩)
      · exact Or.inr ⟨hzb, by rw [h, abs_zero]⟩
      · exact Or.inl (Or.inr ⟨⟨hzb, h⟩, fun h' => h'.2 (subset_closure hzG)⟩)
    have hfin : volume ((({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i) ∪
        ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G))) ∪
        {z | z ∈ ball x r ∧ |inner ℝ (z - x) (n x)| ≤ 0}) ≠ ⊤ :=
      ((measure_mono (show ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i) ∪
        ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G)) ∪
        {z | z ∈ ball x r ∧ |inner ℝ (z - x) (n x)| ≤ 0} ⊆ ball x r from
        union_subset (union_subset (fun z hz => hz.1.1) fun z hz => hz.1.1) fun z hz => hz.1)).trans_lt
        (measure_ball_lt_top (x := x) (r := r))).ne
    have c1 := measureReal_mono hsub hfin
    have c2 := measureReal_union_le (μ := (volume : Measure Pl)) (({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i) ∪
        ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G))) {z | z ∈ ball x r ∧ |inner ℝ (z - x) (n x)| ≤ 0}
    have c3 := measureReal_union_le (μ := (volume : Measure Pl)) ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i)
        ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G))
    have c4 := hτ.strip_le x hr.le le_rfl
    rw [mul_zero] at c4
    have : 0 < ε * r ^ 2 := by positivity
    linarith
  refine ⟨g, fun i => hg'.meas _, fun i => hg'.int _, hbound, hin, hrim, fun i P hP hPc hPG => ?_⟩
  have hKm : MeasurableSet {z | g i z = n z} := measurableSet_eq_fun (hg'.meas _) hR.meas
  have hPi : Integrable (fun z => inner ℝ (P z) (g i z)) μ := by
    obtain ⟨M, hM⟩ := hPc.exists_bound_of_continuous hP.continuous
    refine ((hg'.int (some i)).norm.const_mul M).mono'
      (hP.continuous.aestronglyMeasurable.inner (hg'.meas (some i)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
  have e1 := hfl (some i) P hP hPc hPG
  rw [hμ] at hPi
  have e2 : ∫ z, inner ℝ (P z) (g i z) ∂(m.restrict G + σ) =
      ∫ z, inner ℝ (P z) (g i z) ∂(m.restrict G) + ∫ z, inner ℝ (P z) (g i z) ∂σ :=
    integral_add_measure hPi.left_of_add_measure hPi.right_of_add_measure
  refine e1.trans (e2.trans ?_)
  congr 1
  rw [← integral_indicator hKm]
  refine integral_congr_ae ?_
  filter_upwards [hrim, hR.norm] with z hz hn
  obtain ⟨j, hj⟩ := hz
  by_cases hij : i = j
  · subst hij
    rw [indicator_of_mem (show z ∈ {z | g i z = n z} from hj.dens), hj.dens]
  · have h0 := hj.other i hij
    have hn0 : n z ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
    rw [indicator_of_notMem (show z ∉ {z | g i z = n z} from fun h => hn0 ((show g i z = n z from h).symm.trans h0)), h0,
      inner_zero_right]

end E99Hoop.Dens
