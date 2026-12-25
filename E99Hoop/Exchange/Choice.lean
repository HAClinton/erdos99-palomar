module

public import E99Hoop.Exchange.WindowSetup
public import E99Hoop.Price.ToLimit

@[expose] public section

/-!
# The exchange: the choice of the windows (helper F of Lean push HEXCH)

**`windowChoice : WindowChoice`** (5.2 (3) of the text). At almost every `x ∈ S` all small windows are good (`Good`, `good_eventually`): the mass near `e x` is at most
`(a x + δ) · 2 lam ρ`, and `a x · ρ` is at most the integral of `a` over `S` in the window, up to `δρ` (Lebesgue's differentiation theorem for `a · 1_S`). Besicovitch's covering
theorem on the line (`Besicovitch.exists_disjoint_closedBall_covering_ae`) gives disjoint good windows that cover almost all of `S`, finitely many of them all but `ε` (`exists_finite`);
then add up.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.Exchange

noncomputable section

namespace Choice

/-- What a window `[x - ρ/2, x + ρ/2]` has to fulfil. -/
structure Good (μ : Measure ℝ²) (a f : ℝ → ℝ) (P : ℝ → ℝ → Prop) (lam ε δ x ρ : ℝ) : Prop where
  P : P x ρ
  le : ρ ≤ ε
  lo : 0 < x - ρ / 2
  hi : x + ρ / 2 < 2 * π
  mass : μ.real (Metric.closedBall (e x) (lam * ρ)) ≤ (a x + δ) * (2 * (lam * ρ))
  int : a x * ρ ≤ (∫ y in Metric.closedBall x (ρ / 2), f y) + δ * ρ

theorem tendsto_mul_right {k : ℝ} (hk : 0 < k) : Tendsto (fun ρ : ℝ => k * ρ) (𝓝[>] 0) (𝓝[>] 0) := Price.tendsto_mul_nhdsGT hk

/-- Almost every point of `S` has only good windows, from some width on. -/
theorem good_eventually {μ : Measure ℝ²} {a : ℝ → ℝ}
    (ha : ∀ᵐ x : ℝ, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e x) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a x))) {S : Set ℝ} (hS : S ⊆ turn)
    (hf : Integrable (S.indicator a)) {P : ℝ → ℝ → Prop} (hP : ∀ᵐ x : ℝ, x ∈ S → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P x ρ) {lam ε δ : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hδ : 0 < δ) : ∀ᵐ x : ℝ, x ∈ S → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Good μ a (S.indicator a) P lam ε δ x ρ := by
  have hne : ∀ᵐ x : ℝ, x ≠ 2 * π := by
    rw [ae_iff]
    simp
  filter_upwards [ha, hP, hne, (Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average hf.locallyIntegrable] with x h1 h2 h3 h4 hx
  have h5 : 0 < x := (hS hx).1
  have h6 : x < 2 * π := lt_of_le_of_ne (hS hx).2 h3
  have e1 := (h1.comp (tendsto_mul_right hlam)).eventually_lt_const (show a x < a x + δ by linarith)
  have e2 := ((h4.comp (Besicovitch.tendsto_filterAt volume x)).comp (tendsto_mul_right (k := 1 / 2) (by norm_num))).eventually_const_lt
    (show S.indicator a x - δ < S.indicator a x by linarith)
  have e3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min ε (min x (2 * π - x)) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min hε (lt_min h5 (by linarith))))
  filter_upwards [h2 hx, e1, e2, e3, self_mem_nhdsWithin] with ρ g1 g2 g3 g4 hρ
  have hρ : 0 < ρ := hρ
  obtain ⟨g5, g6⟩ := lt_min_iff.1 g4
  obtain ⟨g6, g7⟩ := lt_min_iff.1 g6
  refine ⟨g1, g5.le, by linarith, by linarith, ?_, ?_⟩
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at g2
    exact g2.le
  · simp only [Function.comp_apply] at g3
    rw [show 1 / 2 * ρ = ρ / 2 by ring, setAverage_eq, Real.volume_real_closedBall (by positivity), Set.indicator_of_mem hx, smul_eq_mul,
      show 2 * (ρ / 2) = ρ by ring, inv_mul_eq_div, lt_div_iff₀ hρ] at g3
    linarith

/-- Finitely many of countably many closed balls cover as much as one likes. -/
theorem exists_finite {S t : Set ℝ} (hS : MeasurableSet S) (hS1 : volume S ≠ ⊤) (ht : t.Countable) (r : ℝ → ℝ)
    (h0 : volume (S \ ⋃ x ∈ t, Metric.closedBall x (r x)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset t, volume (S \ ⋃ x ∈ F, Metric.closedBall (x : ℝ) (r x)) ≤ ENNReal.ofReal ε := by
  have := ht.to_subtype
  let U : Finset t → Set ℝ := fun F => S \ ⋃ x ∈ F, Metric.closedBall (x : ℝ) (r x)
  have hU : ∀ F, MeasurableSet (U F) := fun F => hS.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall)
  have hanti : Antitone U := fun F G hFG => Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left hFG)
  have hlim := tendsto_measure_iInter_atTop (μ := volume) (fun F => (hU F).nullMeasurableSet) hanti
    ⟨∅, ne_top_of_le_ne_top hS1 (measure_mono Set.sdiff_subset)⟩
  have h1 : volume (⋂ F, U F) = 0 := by
    refine measure_mono_null (fun z hz => ?_) h0
    rw [Set.mem_iInter] at hz
    refine ⟨(hz ∅).1, fun hzt => ?_⟩
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hzt
    exact (hz {⟨x, hx⟩}).2 (Set.mem_iUnion₂.2 ⟨⟨x, hx⟩, Finset.mem_singleton_self _, hzx⟩)
  rw [h1] at hlim
  obtain ⟨F, hF⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  exact ⟨F, hF.le⟩

end Choice

open Choice

/-- **The choice of the windows** (5.2 (3)): finitely many disjoint small windows cover `S` up to `ε`, and the masses near them add up to at most
`2 lam ∫_S a + ε`. -/
theorem windowChoice : WindowChoice := by
  intro μ _ a ha hint S hSm hS P hP lam hlam ε hε
  have hpi := Real.pi_pos
  set f := S.indicator a with hfd
  have hf : Integrable f := (hint.mono_set hS).integrable_indicator hSm
  have hf0 : 0 ≤ᵐ[volume] f := by
    filter_upwards [ha] with x hx
    have h1 : 0 ≤ a x := ge_of_tendsto hx (eventually_mem_nhdsWithin.mono fun r hr => by
      have hr : 0 < r := hr
      positivity)
    rw [hfd, Pi.zero_apply]
    by_cases hx : x ∈ S
    · rwa [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = ε / (8 * π * lam) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hgood := good_eventually ha hS hf hP hlam hε hδ
  set s : Set ℝ := {x | x ∈ S ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Good μ a f P lam ε δ x ρ} with hs
  have hsS : volume (S \ s) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hgood)
    exact fun h => hx.2 ⟨hx.1, h hx.1⟩
  obtain ⟨t, r, htc, hts, hr, hcov, hdisj⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae (volume : Measure ℝ)
    (fun x => {r | Good μ a f P lam ε δ x (2 * r)}) s (fun x hx η hη => by
      have h1 := (tendsto_mul_right (k := 2) two_pos).eventually hx.2
      obtain ⟨r, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT hη)).exists
      exact ⟨r, h2, h3⟩) (fun _ => 1) (fun _ _ => one_pos)
  have hSt : volume (S \ ⋃ x ∈ t, Metric.closedBall x (r x)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hsS hcov)
    by_cases h : x ∈ s
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  have hStop : volume S ≠ ⊤ := ne_top_of_le_ne_top (by rw [turn, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono hS)
  obtain ⟨F, hF⟩ := exists_finite hSm hStop htc r hSt hε
  let E := F.equivFin.symm
  let y : Fin F.card → ℝ := fun l => ((E l : t) : ℝ)
  have hy : ∀ l, y l ∈ t := fun l => (E l : t).2
  have hyi : Function.Injective y := Subtype.val_injective.comp (Subtype.val_injective.comp E.injective)
  have hI : ∀ l, Set.Icc (y l - 2 * r (y l) / 2) (y l + 2 * r (y l) / 2) = Metric.closedBall (y l) (r (y l)) := fun l => by
    rw [Real.closedBall_eq_Icc, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  have hG : ∀ l, Good μ a f P lam ε δ (y l) (2 * r (y l)) := fun l => (hr _ (hy l)).1
  have hr0 : ∀ l, 0 < r (y l) := fun l => (hr _ (hy l)).2.1
  have hpd : Pairwise fun l l' => Disjoint (Metric.closedBall (y l) (r (y l))) (Metric.closedBall (y l') (r (y l'))) :=
    fun l l' hl => hdisj (hy l) (hy l') (hyi.ne hl)
  refine ⟨F.card, y, fun l => 2 * r (y l), fun l => ⟨by linarith [hr0 l], (hG l).le, (hG l).P, (hG l).lo, (hG l).hi⟩, ?_, ?_, ?_⟩
  · intro l l' hl
    simp only [hI]
    exact hpd hl
  · simp only [hI]
    refine (measure_mono (Set.sdiff_subset_sdiff_right ?_)).trans hF
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
    refine Set.mem_iUnion.2 ⟨F.equivFin ⟨x, hx⟩, ?_⟩
    simpa [y, E] using hzx
  · -- the sum of the masses
    have h1 : ∑ l, ∫ z in Metric.closedBall (y l) (r (y l)), f z ≤ ∫ z in S, a z := by
      rw [← integral_iUnion_fintype (fun _ => measurableSet_closedBall) hpd fun _ => hf.integrableOn, ← integral_indicator hSm]
      exact setIntegral_le_integral hf hf0
    have h2 : ∑ l, 2 * r (y l) ≤ 2 * π := by
      have h3 := sum_measureReal_le_measureReal_univ (μ := (volume : Measure ℝ).restrict turn) (s := Finset.univ)
        (t := fun l => Metric.closedBall (y l) (r (y l))) (fun _ _ => measurableSet_closedBall) fun l _ l' _ hl => hpd hl
      have h4 : ((volume : Measure ℝ).restrict turn).real Set.univ = 2 * π := by
        rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity), sub_zero]
      rw [h4] at h3
      refine le_trans (Finset.sum_le_sum fun l _ => ?_) h3
      rw [measureReal_restrict_apply measurableSet_closedBall, Set.inter_eq_left.2, Real.volume_real_closedBall (hr0 l).le]
      rw [← hI l]
      exact fun z hz => ⟨(hG l).lo.trans_le hz.1, hz.2.trans (hG l).hi.le⟩
    calc ∑ l, μ.real (Metric.closedBall (e (y l)) (lam * (2 * r (y l))))
        ≤ ∑ l, (2 * lam * (∫ z in Metric.closedBall (y l) (r (y l)), f z) + 4 * lam * δ * (2 * r (y l))) := by
          refine Finset.sum_le_sum fun l _ => (hG l).mass.trans ?_
          have h3 := (hG l).int
          rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h3
          have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * lam by positivity)
          linarith
      _ = 2 * lam * (∑ l, ∫ z in Metric.closedBall (y l) (r (y l)), f z) + 4 * lam * δ * ∑ l, 2 * r (y l) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * lam * (∫ z in S, a z) + 4 * lam * δ * (2 * π) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 2 * lam * (∫ z in S, a z) + ε := by
          rw [hδd]
          field_simp
          ring

end

end E99Hoop.Exchange
