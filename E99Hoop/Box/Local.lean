module

public import E99Hoop.Box.Defs
public import E99Hoop.Delaunay.Adm
public import E99Hoop.Price.Coords

@[expose] public section

/-!
# Boxes: small disks of the general limit (Lean push HBOX)

The facts of Section 2.2 for `Lim`, after push HLIM's `Limit/Local.lean` (the hoops): `mem_disk`, `Lim.exMeet_lt` (2.2), `Lim.exIn_lt` (the excess counted by centroids in a set
inside a scaled disk), `exists_near` (D5: the directions on two disks with a large common disk), `exists_near_small` (the same with a small constant: `Rρ·tiltDist ≤ η`).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

theorem mem_disk {R : ℝ} (hR : 0 < R) {o y z : ℝ²} {s : ℝ} : z ∈ disk R o y s ↔ R⁻¹ • (z - o) ∈ Metric.closedBall y s := by
  have h1 : z - (o + R • y) = R • (R⁻¹ • (z - o) - y) := by
    rw [smul_sub, smul_inv_smul₀ hR.ne']
    abel
  rw [disk, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_iff_right₀ hR

theorem disk_mono {R : ℝ} (hR : 0 < R) {o y y' : ℝ²} {s s' : ℝ} (h : Metric.closedBall y s ⊆ Metric.closedBall y' s') : disk R o y s ⊆ disk R o y' s' :=
  fun _ hz => (mem_disk hR).2 (h ((mem_disk hR).1 hz))

theorem cleanOn_mono {𝒯 : Finset (Finset ℝ²)} {U V : Set ℝ²} (h : CleanOn 𝒯 V) (hUV : U ⊆ V) : CleanOn 𝒯 U :=
  ⟨fun T hT ⟨z, h1, h2⟩ => h.1 T hT ⟨z, h1, hUV h2⟩, hUV.trans h.2⟩

theorem FitsAt.weaken {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {σ ε σ' ε' : ℝ} {d : ℕ → ℝ} {y : ℝ²} {s : ℝ} (h : FitsAt R Y o σ ε d y s) (hσ : σ ≤ σ')
    (hε : ε ≤ ε') : FitsAt R Y o σ' ε' d y s :=
  h.mono fun _ ⟨oL, hn⟩ => ⟨oL, hn.mono subset_rfl hσ (mul_le_mul_of_nonneg_right hε (sq_nonneg _))⟩

theorem FitsAt.comp {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {σ ε : ℝ} {d : ℕ → ℝ} {y : ℝ²} {s : ℝ} (h : FitsAt R Y o σ ε d y s) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : FitsAt (R ∘ φ) (Y ∘ φ) (o ∘ φ) σ ε (d ∘ φ) y s := hφ.tendsto_atTop.eventually h

namespace Lim

variable {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²}

theorem comp (h : Lim G R Y o tri μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Lim G (R ∘ φ) (Y ∘ φ) (o ∘ φ) (tri ∘ φ) μ where
  isOpen := h.isOpen
  sep := fun n => h.sep (φ n)
  del := fun n => h.del (φ n)
  top := h.top.comp hφ.tendsto_atTop
  clean := fun y s hs hG => hφ.tendsto_atTop.eventually (h.clean y s hs hG)
  weak := fun f h1 h2 h3 => (h.weak f h1 h2 h3).comp hφ.tendsto_atTop

theorem pos (h : Lim G R Y o tri μ) : ∀ᶠ n in atTop, 0 < R n := h.top.eventually_gt_atTop 0

/-- **(2.2).** -/
theorem exMeet_lt [IsFiniteMeasure μ] (h : Lim G R Y o tri μ) {y : ℝ²} {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hG : Metric.closedBall y s ⊆ G) :
    ∀ᶠ n in atTop, exMeet (tri n) (disk (R n) (o n) y s) < (μ.real (Metric.closedBall y s) + η) * R n := by
  classical
  obtain ⟨δ, hδ, hδ2, hδG⟩ : ∃ δ > 0, μ.real (Metric.closedBall y (s + 2 * δ)) < μ.real (Metric.closedBall y s) + η ∧ Metric.closedBall y (s + 2 * δ) ⊆ G := by
    have h1 : Tendsto (fun r => μ (Metric.cthickening r (Metric.closedBall y s))) (𝓝 0) (𝓝 (μ (Metric.closedBall y s))) :=
      tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ Metric.isClosed_closedBall
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, (μ (Metric.cthickening r (Metric.closedBall y s))).toReal < μ.real (Metric.closedBall y s) + η :=
      h2.eventually_lt_const (by rw [measureReal_def]; linarith)
    obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    obtain ⟨ρ', hρ', h6⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open h.isOpen hG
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
  have hf3 : ∀ x ∈ Metric.closedBall y (s + δ), f x = 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have : 1 ≤ (s + 2 * δ - ‖x - y‖) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    change max 0 (min 1 ((s + 2 * δ - ‖x - y‖) / δ)) = 1
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hfc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall y (s + 2 * δ)) hf2
  have hfG : tsupport f ⊆ G := (closure_minimal (fun x hx => by
    by_contra hcon
    exact hx (hf2 x hcon)) Metric.isClosed_closedBall).trans hδG
  have hint : ∫ x, f x ∂μ < μ.real (Metric.closedBall y s) + η := by
    refine lt_of_le_of_lt ?_ hδ2
    rw [← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine integral_mono (hf.integrable_of_hasCompactSupport hfc)
      ((integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall y (s + 2 * δ)
    · rw [Set.indicator_of_mem hx]
      exact hf1 x
    · rw [Set.indicator_of_notMem hx, hf2 x hx]
  filter_upwards [(h.weak f hf hfc hfG).eventually_lt_const hint, h.top.eventually_ge_atTop (2 / δ), h.pos, h.clean y (s + 2 * δ) (by linarith) hδG] with n h1 h2 hR hcl
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h1
  refine lt_of_le_of_lt ?_ h1
  have hcen : ∀ T ∈ tri n, centroid T ∈ hull T := fun T hT => Price.centroid_mem_hull ((h.del n).triple T hT).2.1
  rw [exMeet, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  split_ifs with hm
  · obtain ⟨z, hz1, hz2⟩ := hm
    have had : AdmissibleF T := hcl.1 T hT ⟨z, hz1, disk_mono hR (Metric.closedBall_subset_closedBall (by linarith)) hz2⟩
    have h3 := had.dist_le_two_of_mem (hcen T hT) hz1
    have h4 : (R n)⁻¹ • (centroid T - o n) ∈ Metric.closedBall y (s + δ) := by
      rw [← mem_disk hR]
      rw [disk, Metric.mem_closedBall] at hz2 ⊢
      rw [div_le_iff₀ hδ] at h2
      have := dist_triangle (centroid T) z (o n + R n • y)
      linarith
    rw [hf3 _ h4, mul_one]
  · by_cases h5 : (R n)⁻¹ • (centroid T - o n) ∈ Metric.closedBall y (s + 2 * δ)
    · exact mul_nonneg (hcl.1 T hT ⟨_, hcen T hT, (mem_disk hR).2 h5⟩).exF_nonneg (hf0 _)
    · rw [hf2 _ h5, mul_zero]

/-- The excess counted by centroids in sets inside a scaled disk. -/
theorem exIn_lt [IsFiniteMeasure μ] (h : Lim G R Y o tri μ) {y : ℝ²} {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hG : Metric.closedBall y s ⊆ G) {U : ℕ → Set ℝ²}
    (hU : ∀ᶠ n in atTop, U n ⊆ disk (R n) (o n) y s) : ∀ᶠ n in atTop, exIn (tri n) (U n) < (μ.real (Metric.closedBall y s) + η) * R n := by
  classical
  filter_upwards [hU, h.exMeet_lt hs hη hG, h.clean y s hs hG] with n h1 h2 h3
  refine lt_of_le_of_lt ?_ h2
  unfold exIn exMeet
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => ?_
  · obtain ⟨hT, h4⟩ := Finset.mem_filter.1 hT
    exact Finset.mem_filter.2 ⟨hT, _, Price.centroid_mem_hull ((h.del n).triple T hT).2.1, h1 h4⟩
  · obtain ⟨hT, h4⟩ := Finset.mem_filter.1 hT
    exact (h3.1 T hT h4).exF_nonneg

end Lim

/-- **The directions on overlapping disks**, from Theorem D5, with the constant. -/
theorem exists_near_const (D5 : LatticeUnique) : ∃ σa > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²}, Tendsto R atTop atTop →
    (∀ n, Sep (Y n : Set ℝ²)) → ∀ {σ ε ε' : ℝ} {d d' : ℕ → ℝ} {y y' w : ℝ²} {s s' t : ℝ}, 0 ≤ σ → σ ≤ σa → FitsAt R Y o σ ε d y s → FitsAt R Y o σ ε' d' y' s' →
      0 < t → Metric.closedBall w t ⊆ Metric.closedBall y s → Metric.closedBall w t ⊆ Metric.closedBall y' s' →
      ε * s ^ 2 ≤ t ^ 2 / 100 → ε' * s' ^ 2 ≤ t ^ 2 / 100 → ∀ᶠ n in atTop, R n * tiltDist (d n) (d' n) ≤ C * σ / t := by
  obtain ⟨σa, hσa, Ha, C, hD⟩ := D5
  refine ⟨σa, hσa, |C|, abs_nonneg C, fun {R Y o} hR hsep {σ ε ε' d d' y y' w s s' t} hσ0 hσ h1 h2 ht hw hw' hε hε' => ?_⟩
  filter_upwards [h1, h2, hR.eventually_ge_atTop (Ha / t), hR.eventually_gt_atTop 0] with n h1 h2 h3 hR
  obtain ⟨oL, h1⟩ := h1
  obtain ⟨oL', h2⟩ := h2
  have hsc : ∀ {a u : ℝ}, a * u ^ 2 ≤ t ^ 2 / 100 → a * (R n * u) ^ 2 ≤ (R n * t) ^ 2 / 100 := by
    intro a u hau
    have := mul_le_mul_of_nonneg_left hau (sq_nonneg (R n))
    calc a * (R n * u) ^ 2 = R n ^ 2 * (a * u ^ 2) := by ring
      _ ≤ R n ^ 2 * (t ^ 2 / 100) := this
      _ = _ := by ring
  have h4 := hD (Y n) (o n + R n • w) (R n * t) σ (d n) (d' n) oL oL' ((div_le_iff₀ ht).1 h3) (by positivity) hσ0 hσ
    (hsep n) (h1.mono (disk_mono hR hw) le_rfl (hsc hε)) (h2.mono (disk_mono hR hw') le_rfl (hsc hε'))
  have h5 : C * σ / (R n * t) ≤ |C| * σ / (R n * t) := by
    have := le_abs_self C
    gcongr
  calc R n * tiltDist (d n) (d' n) ≤ R n * (|C| * σ / (R n * t)) := mul_le_mul_of_nonneg_left (h4.trans h5) hR.le
    _ = |C| * σ / t := by field_simp

/-- The form with `Near`. -/
theorem exists_near (D5 : LatticeUnique) : ∃ σa > 0, ∀ {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²}, Tendsto R atTop atTop →
    (∀ n, Sep (Y n : Set ℝ²)) → ∀ {ε ε' : ℝ} {d d' : ℕ → ℝ} {y y' w : ℝ²} {s s' t : ℝ}, FitsAt R Y o σa ε d y s → FitsAt R Y o σa ε' d' y' s' →
      0 < t → Metric.closedBall w t ⊆ Metric.closedBall y s → Metric.closedBall w t ⊆ Metric.closedBall y' s' →
      ε * s ^ 2 ≤ t ^ 2 / 100 → ε' * s' ^ 2 ≤ t ^ 2 / 100 → Limit.Near R d d' := by
  obtain ⟨σa, hσa, C, -, h⟩ := exists_near_const D5
  exact ⟨σa, hσa, fun {R Y o} hR hsep {ε ε' d d' y y' w s s' t} h1 h2 ht hw hw' hε hε' => ⟨C * σa / t, h hR hsep hσa.le le_rfl h1 h2 ht hw hw' hε hε'⟩⟩

end

end E99Hoop.Box
