module

public import E99Hoop.ShortRun.Parts
public import E99Hoop.Box.PairFloor
public import E99Hoop.Box.Classes
public import E99Hoop.Limit.Weak

@[expose] public section

/-!
# The limit of finite sets on a bounded open set at any scale (helper A of Lean push HRIM)

**`blockFlux : 0 < b → WindowPrice b → BlockFlux b`** (Section 2.1 and Proposition 3.10 of the text, for one direction `d n`). Along a subsequence the scaled excess of the triangles
with centroid in the scaled copies of `G` converges weakly to a measure `μ`, and Proposition 2.1 gives classes. After one more subsequence the direction of every class either stays
within `O(1/S)` of `d` or leaves it at any multiple of `1/S`; at most one class does the first, and it is `E`.

* `Bk.exists_lim`: the weak limit, in the setting `Box.Lim` (after push HBOX's `Box/BoxLimit.lean`, `Cl.exists_pre`);
* `Bk.lower`: the limit measure of an open set is at most the scaled excess in it, up to any `δ`;
* `Bk.flux_class`: the flux inequality for one class;
* `Bk.of_lim`: the conclusions of `BlockFlux` for a sequence with a limit and classes.

Uses push HBOX's `Box.classesExist`, `Box.pairFloor_of`, `Box.sideFits`, push HLIM's `Limit.exists_weak_limit`, `Limit.exists_extraction`, and push HDENS's `Dens.pair_of_iso`.
Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.ShortRun

noncomputable section

namespace Bk

open Box

variable {G : Set ℝ²} {S : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²}

/-- A disk of the limit inside `G` is, scaled up, a part of the scaled copy of `G`. -/
theorem disk_subset {R : ℝ} (hR : 0 < R) {y : ℝ²} {s : ℝ} (h : Metric.closedBall y s ⊆ G) : disk R 0 y s ⊆ scaled R G := fun z hz => by
  have h1 := h ((mem_disk hR).1 hz)
  rwa [sub_zero] at h1

/-- **The weak limit.** -/
theorem exists_lim {B : ℝ} (hG : IsOpen G) (hb : Bornology.IsBounded G) (hsep : ∀ n, Sep (Y n : Set ℝ²)) (hdel : ∀ n, IsDelaunay (Y n) (tri n))
    (hadm : ∀ n, ∀ T ∈ tri n, AdmissibleF T) (hS : ∀ n, 0 < S n) (htop : Tendsto S atTop atTop) (hhull : ∀ n, scaled (S n) G ⊆ hull (Y n))
    (hex : ∀ n, exIn (tri n) (scaled (S n) G) ≤ B * S n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure ℝ², IsFiniteMeasure μ ∧ Lim G (S ∘ φ) (Y ∘ φ) (fun _ => 0) (tri ∘ φ) μ := by
  classical
  obtain ⟨M₀, hM₀⟩ := hb.subset_closedBall (0 : ℝ²)
  obtain ⟨M, hM, hGM⟩ : ∃ M : ℝ, 0 < M ∧ G ⊆ Metric.closedBall 0 M :=
    ⟨max M₀ 1, lt_max_of_lt_right one_pos, hM₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨ψ, hψ, ν, hν, hlim⟩ := Limit.exists_weak_limit (fun n => (tri n).filter fun T => centroid T ∈ scaled (S n) G)
    (fun n T => (S n)⁻¹ * exF T) (fun n T => M⁻¹ • (S n)⁻¹ • centroid T) (K := B)
    (fun n T hT => mul_nonneg (inv_pos.2 (hS n)).le (hadm n T (Finset.mem_filter.1 hT).1).exF_nonneg)
    (fun n => by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (hS n), mul_comm]
      exact hex n)
    (Eventually.of_forall fun n T hT => by
      have h1 := hGM (Finset.mem_filter.1 hT).2
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hM).le, inv_mul_le_iff₀ hM]
      linarith)
  have hc : Continuous fun z : ℝ² => M • z := continuous_const_smul _
  refine ⟨ψ, hψ, ν.map fun z => M • z, inferInstance, ?_⟩
  refine ⟨hG, fun n => hsep _, fun n => hdel _, htop.comp hψ.tendsto_atTop, fun y s _ hy => Eventually.of_forall fun n => ?_, fun f hf hfc hfG => ?_⟩
  · refine ⟨fun T hT _ => hadm _ T hT, ?_⟩
    have h1 := (disk_subset (hS (ψ n)) hy).trans (hhull (ψ n))
    rw [hull, ← (hdel (ψ n)).cover] at h1
    exact h1
  · rw [integral_map hc.aemeasurable hf.aestronglyMeasurable]
    refine (hlim (fun z => f (M • z)) (hf.comp hc) (hfc.comp_smul hM.ne')).congr fun n => ?_
    simp only [Function.comp_apply, smul_inv_smul₀ hM.ne', sub_zero, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hT' => ?_
    have h1 : (S (ψ n))⁻¹ • centroid T ∉ tsupport f := fun hcon => hT' (Finset.mem_filter.2 ⟨hT, hfG hcon⟩)
    rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]

/-- **Lower semicontinuity on open sets.** -/
theorem lower [IsFiniteMeasure μ] (h : Lim G S Y (fun _ => 0) tri μ) (hadm : ∀ n, ∀ T ∈ tri n, AdmissibleF T) {U : Set ℝ²} (hU : IsOpen U) (hUG : U ⊆ G)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, (μ.real U - δ) * S n ≤ exIn (tri n) (scaled (S n) U) := by
  classical
  obtain ⟨K, hKU, hK, hK1⟩ := hU.measurableSet.exists_isCompact_lt_add (measure_ne_top μ U) (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_continuous_one_zero_of_isCompact hK hV.isClosed_compl (Set.disjoint_left.2 fun x hx hx' => hx' (hKV hx))
  have hts : tsupport f ⊆ U := (closure_mono fun x hx => by
    by_contra hcon
    exact hx (f2 hcon)).trans hVU
  have h1 : μ.real U < μ.real K + δ := by
    have h2 := (ENNReal.toReal_lt_toReal (measure_ne_top μ U) (ENNReal.add_ne_top.2 ⟨measure_ne_top μ K, ENNReal.ofReal_ne_top⟩)).2 hK1
    rwa [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at h2
  have h2 : μ.real K ≤ ∫ x, f x ∂μ := by
    rw [← MeasureTheory.integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) (f.continuous.integrable_of_hasCompactSupport f3) fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, f1 hx]
    · rw [Set.indicator_of_notMem hx]
      exact (f4 x).1
  filter_upwards [(h.weak f f.continuous f3 (hts.trans hUG)).eventually_const_lt (show μ.real U - δ < ∫ x, f x ∂μ by linarith), h.pos] with n h3 hR
  rw [lt_inv_mul_iff₀ hR, mul_comm] at h3
  refine h3.le.trans ?_
  rw [exIn, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  rw [sub_zero]
  split_ifs with hc
  · exact mul_le_of_le_one_right (hadm n T hT).exF_nonneg (f4 _).2
  · rw [image_eq_zero_of_notMem_tsupport fun hcon => hc (hts hcon), mul_zero]

/-- **The flux inequality for one class**, from Proposition 3.10 at almost every point. -/
theorem flux_class {b : ℝ} (hb : 0 < b) (hfl : PairFloor b) [IsFiniteMeasure μ] {o : ℕ → ℝ²} (h : Lim G S Y o tri μ) (K : Classes G S Y o μ) (i : K.ι) :
    FluxLe b G μ (K.E i) := by
  obtain ⟨C, hC, hiso⟩ := K.iso
  obtain ⟨C₁, -, hpair⟩ := Dens.pair_of_iso.{0} C hC
  obtain ⟨g, hg, -, hp⟩ := hpair h.isOpen K.part hiso
  have hgb : ∀ᵐ x ∂μ, x ∈ G → ‖g i x‖ ≤ 1 / b := by
    have hb0 : 0 ≤ 1 / b := by positivity
    filter_upwards [hp] with x hx hxG
    rcases hx hxG with h1 | ⟨j, k, h1⟩
    · rwa [h1 i, norm_zero]
    · have h3 : ‖g j x‖ ≤ 1 / b := by
        rw [le_div_iff₀ hb, mul_comm]
        exact hfl h K j k x (g j x) hxG h1.ne h1.ne_zero h1.flat h1.fills_left h1.fills_right
      by_cases hj : i = j
      · rwa [hj]
      · by_cases hk : i = k
        · rwa [hk, h1.opp, norm_neg]
        · rwa [h1.other i hj hk, norm_zero]
  intro f hf hf0 v hv
  rw [hg.flux i f v hf, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hf.integrable μ).const_mul _) ?_
  filter_upwards [hgb] with x hx
  by_cases hxG : x ∈ G
  · have h1 : |(inner ℝ v (g i x) : ℝ)| ≤ 1 / b :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (hx hxG))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x), mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (hf0 x)
  · rw [hf.eq_zero hxG]
    simp

/-- The conclusions of `BlockFlux` for a sequence that has its limit. -/
def Concl (b : ℝ) (G : Set ℝ²) (S d : ℕ → ℝ) (Y : ℕ → Finset ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (μ : Measure ℝ²) (E : Set ℝ²) : Prop :=
  MeasurableSet E ∧ E ⊆ G ∧ FluxLe b G μ E ∧
    (∀ U : Set ℝ², IsOpen U → U ⊆ G → ∀ δ > 0, ∀ᶠ n in atTop, (μ.real U - δ) * S n ≤ exIn (tri n) (scaled (S n) U)) ∧
    (∀ᵐ x, x ∈ E → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : ℝ²),
      Fits (unitLattice θ o) (Y n : Set ℝ²) (Metric.closedBall (S n • x) (S n * s)) σ (ε * (S n * s) ^ 2) ∧ S n * tiltDist θ (d n) ≤ C) ∧
    (∀ᵐ x, x ∈ G \ E → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∀ C : ℝ, ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : ℝ²),
      Fits (unitLattice θ o) (Y n : Set ℝ²) (Metric.closedBall (S n • x) (S n * s)) σ (ε * (S n * s) ^ 2) ∧ C ≤ S n * tiltDist θ (d n))

theorem fluxLe_empty (b : ℝ) (hb : 0 < b) (G : Set ℝ²) (μ : Measure ℝ²) : FluxLe b G μ ∅ := fun f _ hf0 v _ => by
  rw [setIntegral_empty, abs_zero]
  exact mul_nonneg (by positivity) (integral_nonneg hf0)

/-- **The conclusions**, once every class is near the directions `d n` or far from them. -/
theorem of_lim {b : ℝ} (hb : 0 < b) (hfl : PairFloor b) [IsFiniteMeasure μ] (h : Lim G S Y (fun _ => 0) tri μ) (hadm : ∀ n, ∀ T ∈ tri n, AdmissibleF T)
    (K : Classes G S Y (fun _ => 0) μ) {d : ℕ → ℝ}
    (hd : ∀ i, Limit.Near S (K.dir i) d ∨ Tendsto (fun n => S n * tiltDist (K.dir i n) (d n)) atTop atTop) : ∃ E, Concl b G S d Y tri μ E := by
  have hR0 : ∀ᶠ n in atTop, 0 ≤ S n := h.top.eventually_ge_atTop 0
  have hdisk : ∀ (n : ℕ) (x : ℝ²) (s : ℝ), disk (S n) 0 x s = Metric.closedBall (S n • x) (S n * s) := fun n x s => by rw [disk, zero_add]
  refine ⟨⋃ i, ⋃ _ : Limit.Near S (K.dir i) d, K.E i, ?_, ?_, ?_, fun U hU hUG δ hδ => lower h hadm hU hUG hδ, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => K.part.meas i
  · exact Set.iUnion_subset fun i => Set.iUnion_subset fun _ => K.part.sub i
  · by_cases hn : ∃ i, Limit.Near S (K.dir i) d
    · obtain ⟨i, hi⟩ := hn
      have h1 : (⋃ i, ⋃ _ : Limit.Near S (K.dir i) d, K.E i) = K.E i := by
        refine Set.Subset.antisymm (Set.iUnion₂_subset fun j hj => ?_) (Set.subset_iUnion₂ (s := fun i (_ : Limit.Near S (K.dir i) d) => K.E i) i hi)
        have h2 : j = i := by
          by_contra hji
          exact (hj.trans hR0 hi.symm).not_tendsto (K.far j i hji)
        rw [h2]
      rw [h1]
      exact flux_class hb hfl h K i
    · have h1 : (⋃ i, ⋃ _ : Limit.Near S (K.dir i) d, K.E i) = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 hx
          exact hn ⟨i, hi⟩
      rw [h1]
      exact fluxLe_empty b hb G μ
  · filter_upwards [K.fits] with x hx hxE σ hσ ε hε
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hxE
    obtain ⟨s₀, hs₀, h1⟩ := hx i hxi σ hσ ε hε
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    obtain ⟨d', h2, h3⟩ := h1 s hs hss
    obtain ⟨C, h4⟩ := h3.trans hR0 hi
    refine ⟨C, ?_⟩
    filter_upwards [h2, h4] with n ⟨oL, h5⟩ h6
    rw [hdisk] at h5
    exact ⟨d' n, oL, h5, h6⟩
  · have hcov : ∀ᵐ x, x ∈ G → ∃ i, x ∈ K.E i := by
      have h1 := measure_eq_zero_iff_ae_notMem.1 K.part.cover
      filter_upwards [h1] with x hx hxG
      by_contra hcon
      exact hx ⟨hxG, fun h2 => hcon (Set.mem_iUnion.1 h2)⟩
    filter_upwards [K.fits, hcov] with x hx hxc hxE σ hσ ε hε
    obtain ⟨i, hxi⟩ := hxc hxE.1
    have hfar := (hd i).resolve_left fun hi => hxE.2 (Set.mem_iUnion₂.2 ⟨i, hi, hxi⟩)
    obtain ⟨s₀, hs₀, h1⟩ := hx i hxi σ hσ ε hε
    refine ⟨s₀, hs₀, fun s hs hss C => ?_⟩
    obtain ⟨d', h2, C', h3⟩ := h1 s hs hss
    filter_upwards [h2, h3, hfar.eventually_ge_atTop (C + C'), hR0] with n ⟨oL, h5⟩ h6 h7 h8
    rw [hdisk] at h5
    refine ⟨d' n, oL, h5, ?_⟩
    have h9 := mul_le_mul_of_nonneg_left (tiltDist_triangle (K.dir i n) (d' n) (d n)) h8
    rw [tiltDist_comm (d' n)] at h6
    linarith

end Bk

/-- **The limit at the scale `S`**, for one direction: from Proposition 3.10 in its finite form. -/
theorem blockFlux {b : ℝ} (hb : 0 < b) (hwin : WindowPrice b) : BlockFlux b := by
  intro Y tri S d G B hG hGb hsep hdel hadm htop hhull hex
  have hfl : Box.PairFloor b := Box.pairFloor_of Box.sideFits hwin
  -- it is enough to find a subsequence with the conclusions
  suffices hmain : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure ℝ², IsFiniteMeasure μ ∧ ∃ E, Bk.Concl b G (S ∘ φ) (d ∘ φ) (Y ∘ φ) (tri ∘ φ) μ E by
    obtain ⟨φ, hφ, μ, hμ, E, h1, h2, h3, h4, h5, h6⟩ := hmain
    exact ⟨φ, hφ, μ, hμ, E, h1, h2, h3, h4, h5, h6⟩
  rcases G.eq_empty_or_nonempty with rfl | hne
  · refine ⟨id, strictMono_id, 0, inferInstance, ∅, MeasurableSet.empty, subset_rfl, Bk.fluxLe_empty b hb _ _, fun U _ hU δ hδ => ?_,
      Eventually.of_forall fun x hx => hx.elim, Eventually.of_forall fun x hx => hx.1.elim⟩
    filter_upwards [htop.eventually_ge_atTop 0] with n hn
    rw [Set.subset_empty_iff.1 hU, measureReal_empty, zero_sub]
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn) ?_
    unfold exIn
    classical
    exact Finset.sum_nonneg fun T hT => (hadm _ T (Finset.mem_filter.1 hT).1).exF_nonneg
  -- a tail with positive scales
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (htop.eventually_gt_atTop 0)
  have t0 : StrictMono fun n : ℕ => n + n₀ := fun _ _ hab => Nat.add_lt_add_right hab _
  obtain ⟨φ₁, t1, μ, hμ, hL⟩ := Bk.exists_lim (S := fun n => S (n + n₀)) (Y := fun n => Y (n + n₀)) (tri := fun n => tri (n + n₀)) hG hGb (fun n => hsep _)
    (fun n => hdel _) (fun n => hadm _) (fun n => hn₀ _ (Nat.le_add_left _ _)) (htop.comp t0.tendsto_atTop) (fun n => hhull _) (fun n => hex _)
  obtain ⟨φ₂, t2, ⟨K⟩⟩ := Box.classesExist hne hL
  have hL2 := hL.comp t2
  -- every class is near d or far from it
  let D : Option K.ι → ℕ → ℝ := fun q => q.elim (fun n => d (φ₁ (φ₂ n) + n₀)) K.dir
  obtain ⟨φ₃, t3, -, hdich⟩ := Limit.exists_extraction (fun n => S (φ₁ (φ₂ n) + n₀)) D
  have hL3 := hL2.comp t3
  refine ⟨fun n => φ₁ (φ₂ (φ₃ n)) + n₀, t0.comp (t1.comp (t2.comp t3)), μ, hμ, ?_⟩
  exact Bk.of_lim hb hfl hL3 (fun n => hadm _) (Box.Cl.classesComp K t3) fun i => hdich (some i) none

end

end E99Hoop.ShortRun
