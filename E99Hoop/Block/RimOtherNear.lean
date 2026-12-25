module

public import E99Hoop.Block.CalibRim
public import E99Hoop.Box.Local
public import E99Hoop.Price.ToLimit

@[expose] public section

/-!
# Small disks and collars at a rim point of the block (Lean push HBLK, helper E)

The three lemmas that `HELPERS2.md` plans as `Nr.exIn_lt`, `Nr.ball_sub`, `Nr.collar_small` in `Block/Near.lean`, with the same statements (`collar_small` without
its hypothesis `0 < ι`, which isn't needed), here in the sub-namespace `Ro`.

* `Ro.exIn_lt`: the excess counted by centroids in sets inside a scaled disk, which may cross the rim. After `Box.Lim.exMeet_lt` (push HBOX, `Box/Local.lean`); all triangles
  of the hoops are admissible, so no cleanness is asked.
* `Ro.ball_sub`: small disks round a rim point lie in `G'`.
* `Ro.collar_small`: the collars under a rim point are light, lie in the block, and are half filled by the class that has the trace. After `Box.Co.side_small`.

Rows proposed (the registry holds the reviewed verdict): none of its own.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Ro

open Price

variable {S : Runs} {ι : ℝ}

/-- **The excess in a scaled disk that may cross the rim.** -/
theorem exIn_lt {θ : ℕ → ℝ} (B : Blk S ι θ) {y : ℝ²} {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hG : Metric.closedBall y s ⊆ S.G' ι) {U : ℕ → Set ℝ²}
    (hU : ∀ᶠ n in atTop, U n ⊆ Box.disk (S.R n) (S.o n) y s) : ∀ᶠ n in atTop, exIn (S.tri n) (U n) < (B.μ.real (Metric.closedBall y s) + η) * S.R n := by
  classical
  obtain ⟨δ, hδ, hδ2, hδG⟩ : ∃ δ > 0, B.μ.real (Metric.closedBall y (s + 2 * δ)) < B.μ.real (Metric.closedBall y s) + η ∧ Metric.closedBall y (s + 2 * δ) ⊆ S.G' ι := by
    have h1 : Tendsto (fun r => B.μ (Metric.cthickening r (Metric.closedBall y s))) (𝓝 0) (𝓝 (B.μ (Metric.closedBall y s))) :=
      tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ Metric.isClosed_closedBall
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top B.μ _)).comp h1
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, (B.μ (Metric.cthickening r (Metric.closedBall y s))).toReal < B.μ.real (Metric.closedBall y s) + η :=
      h2.eventually_lt_const (by rw [measureReal_def]; linarith)
    obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    obtain ⟨ρ', hρ', h6⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open (Ca.isOpen_G' S ι) hG
    have hm : 0 < min ρ ρ' := lt_min hρ hρ'
    have h7 := min_le_left ρ ρ'
    have h8 := min_le_right ρ ρ'
    have h9 : Metric.cthickening (2 * (min ρ ρ' / 4)) (Metric.closedBall y s) = Metric.closedBall y (s + 2 * (min ρ ρ' / 4)) := by
      rw [cthickening_closedBall (by positivity) hs, add_comm]
    refine ⟨min ρ ρ' / 4, by positivity, ?_, ?_⟩
    · have h5 := h4 (y := 2 * (min ρ ρ' / 4)) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
      rwa [h9] at h5
    · rw [← h9]
      exact (Metric.cthickening_mono (by linarith) _).trans h6
  let f : ℝ² → ℝ := fun x => max 0 (min 1 ((s + 2 * δ - ‖x - y‖) / δ))
  have hf : Continuous f := by
    change Continuous fun x : ℝ² => max 0 (min 1 ((s + 2 * δ - ‖x - y‖) / δ))
    fun_prop
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf1 : ∀ x, f x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hf2 : ∀ x ∉ Metric.closedBall y (s + 2 * δ), f x = 0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
  have hf3 : ∀ x ∈ Metric.closedBall y s, f x = 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h1 : 1 ≤ (s + 2 * δ - ‖x - y‖) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    change max 0 (min 1 _) = (1 : ℝ)
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hfc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall y (s + 2 * δ)) hf2
  have hfG : tsupport f ⊆ S.G' ι := (closure_minimal (fun x hx => by
    by_contra hcon
    exact hx (hf2 x hcon)) Metric.isClosed_closedBall).trans hδG
  have hint : ∫ x, f x ∂B.μ < B.μ.real (Metric.closedBall y s) + η := by
    refine lt_of_le_of_lt ?_ hδ2
    rw [← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine integral_mono (hf.integrable_of_hasCompactSupport hfc)
      ((integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall y (s + 2 * δ)
    · rw [Set.indicator_of_mem hx]
      exact hf1 x
    · rw [Set.indicator_of_notMem hx, hf2 x hx]
  have hR : Tendsto S.R atTop atTop := B.lim.top
  filter_upwards [hU, (B.weak f hf hfc hfG).eventually_lt_const hint, hR.eventually_gt_atTop 0] with n h1 h2 hR
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h2
  refine lt_of_le_of_lt ?_ h2
  rw [exIn, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  have h3 : 0 ≤ exF T := ((S.H n).adm T hT).exF_nonneg
  split_ifs with hm
  · rw [hf3 _ ((Box.mem_disk hR).1 (h1 hm)), mul_one]
  · exact mul_nonneg h3 (hf0 _)

variable {m : Measure ℝ²} {E : Set ℝ²} {x : ℝ²}

/-- Small disks round a rim point lie in `G'`. -/
theorem ball_sub (hx : RimPoint S ι m E x) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x ρ ⊆ S.G' ι := by
  obtain ⟨s, hs, hsG⟩ := Metric.isOpen_iff.1 (Ca.isOpen_G' S ι) x hx.mem
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hs)] with ρ hρ
  exact (Metric.closedBall_subset_ball hρ).trans hsG

/-- **The collars under a rim point** are light at all small sizes, lie in the block, and are half filled by the class that has the trace. -/
theorem collar_small [IsFiniteMeasure m] (hx : RimPoint S ι m E x) {l a c ϑ : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : a < c) (hϑ : 0 < ϑ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ S.G ι ∧
      (m.restrict (S.G ι)).real (slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x S.φ (l * ρ) (-c * ρ) (-a * ρ) \ E) ≤ l * (-a - -c) * ρ ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, k = l + c + a := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; linarith
  have hca : 0 < c - a := by linarith
  have h2 := tendsto_mul_nhdsGT (k := k) hk0
  have e1 := (hx.thin.comp h2).eventually_lt_const (show 0 < ϑ / (2 * k) by positivity)
  have e2 := (hx.fills.comp h2).eventually_lt_const (show 0 < l * (c - a) / k ^ 2 by positivity)
  have hlvl : ∀ z, lvl 0 S.φ z = lvl x S.φ z := by
    intro z
    have h3 := hx.rim
    rw [lvl_eq] at h3 ⊢
    rw [lvl_eq]
    linear_combination h3
  filter_upwards [e1, e2, h2.eventually (ball_sub hx), self_mem_nhdsWithin] with ρ h3 h4 h5 hρ
  have hρ : 0 < ρ := hρ
  have haρ : 0 < a * ρ := mul_pos ha hρ
  have hcρ : 0 < c * ρ := mul_pos (by linarith) hρ
  have hkρ : k * ρ = l * ρ + c * ρ + a * ρ := by rw [hk]; ring
  have hkpos : 0 < k * ρ := mul_pos hk0 hρ
  have hsub : slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ Metric.closedBall x (k * ρ) := fun z hz =>
    mem_ball_of_slab hz (k := (c + a / 2) * ρ) (by linarith) (by linarith) (by linarith)
  have hG : ∀ z ∈ Metric.closedBall x (k * ρ), lvl x S.φ z < 0 → z ∈ S.G ι := fun z hz hz1 =>
    ⟨(Ca.mem_half S z).2 (by rw [hlvl]; exact hz1), h5 hz⟩
  refine ⟨fun z hz => hG z (hsub hz) (lt_of_le_of_lt (mem_slab.1 hz).2.2 (by linarith)), ?_, ?_⟩
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h3
    exact lt_of_le_of_lt (measureReal_mono hsub) (h3.trans_le (le_of_eq (by field_simp)))
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h4
    suffices h6 : slab x S.φ (l * ρ) (-c * ρ) (-a * ρ) ⊆ S.G ι ∩ Metric.ball x (k * ρ) from
      (measureReal_mono (Set.sdiff_subset_sdiff_left h6)
        ((measure_mono (Set.sdiff_subset.trans (show S.G ι ∩ Metric.ball x (k * ρ) ⊆ Metric.ball x (k * ρ) from fun z hz => hz.2))).trans_lt (measure_ball_lt_top (x := x) (r := k * ρ))).ne).trans
          (h4.le.trans (le_of_eq (by field_simp; ring)))
    intro z hz
    have h7 : z ∈ Metric.closedBall x (l * ρ + c * ρ) := mem_ball_of_slab hz (k := c * ρ) (by linarith) (by linarith) le_rfl
    exact ⟨hG z (Metric.closedBall_subset_closedBall (by linarith) h7) (lt_of_le_of_lt (mem_slab.1 hz).2.2 (by linarith)),
      Metric.closedBall_subset_ball (by linarith) h7⟩

end Ro

end

end E99Hoop.Block
