module

public import E99Hoop.Interfaces.HoopLimit
public import E99Hoop.Interfaces.OneLattice
public import E99Hoop.Poly.Seq
public import E99Hoop.Limit.Extract
public import E99Hoop.Lattice.Statements

@[expose] public section

/-!
# Section 2.1, 2.2: lattices on small disks of the limit (Lean push HLIM)

`LimData A o tri μ`: what Section 2 uses of the hoops: 1-separated sets, Delaunay triangulations with admissible triangles, hulls that tend to
the unit disk, radii → ∞, and the weak limit `μ` of the scaled excess.

* `LimData.cleanOn`: a closed disk inside the open unit disk is, scaled up, clean for large `n`.
* `LimData.exMeet_lt`: (2.2), the excess of the triangles that meet it is less than `(μ(disk) + η) R` for large `n`.
* `LimData.exists_fitsAt`: from Theorem D2 (for all large disks: `Lat.OneLatticeDiskLarge`), a disk with `μ(disk) < ϑ s` carries lattices for large `n` (`FitsAt`).
* `exists_near`: from Theorem D5, lattices on two disks with a large common disk have directions within `O(1/R)` (`Near`).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Limit

noncomputable section

/-- What Section 2 uses of the hoops. -/
structure LimData (A : ℕ → Finset ℝ²) (o : ℕ → ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (μ : Measure ℝ²) : Prop where
  sep : ∀ n, Sep (A n : Set ℝ²)
  del : ∀ n, IsDelaunay (A n) (tri n)
  adm : ∀ n, ∀ T ∈ tri n, AdmissibleF T
  round : ∀ ε > 0, ∀ᶠ n in atTop, Metric.closedBall (o n) ((1 - ε) * radius (A n)) ⊆ convexHull ℝ (A n : Set ℝ²) ∧
    convexHull ℝ (A n : Set ℝ²) ⊆ Metric.closedBall (o n) ((1 + ε) * radius (A n))
  top : Tendsto (fun n => radius (A n)) atTop atTop
  weak : ∀ f : ℝ² → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o n))) atTop (𝓝 (∫ x, f x ∂μ))

theorem _root_.E99Hoop.HoopSeq.radius_top {A : ℕ → Finset ℝ²} (hA : HoopSeq A) : Tendsto (fun n => radius (A n)) atTop atTop :=
  hA.diam.atTop_div_const two_pos

theorem _root_.E99Hoop.HoopSeq.limData {A : ℕ → Finset ℝ²} (hA : HoopSeq A) (L : HoopLimit A) : LimData A L.o L.tri L.μ where
  sep := fun n => (hA.bare n).1
  del := L.del
  adm := fun n => by
    obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
    exact (h.admissible (hA.opt n) (L.del n)).1
  round := L.round
  top := hA.radius_top
  weak := L.weak

/-- The disk `B̄(y, s)` of the limit, scaled up to the `n`-th hoop. -/
def bigDisk (A : ℕ → Finset ℝ²) (o : ℕ → ℝ²) (n : ℕ) (y : ℝ²) (s : ℝ) : Set ℝ² :=
  Metric.closedBall (o n + radius (A n) • y) (radius (A n) * s)

theorem mem_bigDisk {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {n : ℕ} (hR : 0 < radius (A n)) {y z : ℝ²} {s : ℝ} :
    z ∈ bigDisk A o n y s ↔ (radius (A n))⁻¹ • (z - o n) ∈ Metric.closedBall y s := by
  have h1 : z - (o n + radius (A n) • y) = radius (A n) • ((radius (A n))⁻¹ • (z - o n) - y) := by
    rw [smul_sub, smul_inv_smul₀ hR.ne']
    abel
  rw [bigDisk, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_iff_right₀ hR

theorem bigDisk_mono {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {n : ℕ} (hR : 0 < radius (A n)) {y y' : ℝ²} {s s' : ℝ}
    (h : Metric.closedBall y s ⊆ Metric.closedBall y' s') : bigDisk A o n y s ⊆ bigDisk A o n y' s' := fun _ hz =>
  (mem_bigDisk hR).2 (h ((mem_bigDisk hR).1 hz))

theorem norm_add_lt_one {y : ℝ²} {s : ℝ} (hs : 0 ≤ s) (h : Metric.closedBall y s ⊆ Metric.ball 0 1) : ‖y‖ + s < 1 := by
  obtain ⟨u, hu, hy⟩ : ∃ u : ℝ², ‖u‖ = 1 ∧ y = ‖y‖ • u := by
    by_cases h0 : y = 0
    · exact ⟨e 0, norm_e 0, by simp [h0]⟩
    · have h1 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 h0
      exact ⟨‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1], by rw [smul_inv_smul₀ h1]⟩
  have h1 : y + s • u ∈ Metric.closedBall y s := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hs]
  have h2 := h h1
  have h3 : y + s • u = (‖y‖ + s) • u := by
    rw [add_smul, ← hy]
  rwa [Metric.mem_ball, dist_zero_right, h3, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)] at h2

/-- The centroid lies in the triangle. -/
theorem centroid_mem {T : Finset ℝ²} (h : T.card = 3) : centroid T ∈ convexHull ℝ (T : Set ℝ²) := by
  rw [centroid, Finset.smul_sum]
  refine (convex_convexHull ℝ (T : Set ℝ²)).sum_mem (fun _ _ => by norm_num) ?_ fun t ht => subset_convexHull ℝ _ ht
  rw [Finset.sum_const, h]
  norm_num

/-- Lattices with the directions `d n` fit the hoops on the disk `B̄(y, s)`, for large `n`. -/
def FitsAt (A : ℕ → Finset ℝ²) (o : ℕ → ℝ²) (σ ε : ℝ) (d : ℕ → ℝ) (y : ℝ²) (s : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ oL : ℝ², Fits (unitLattice (d n) oL) (A n : Set ℝ²) (bigDisk A o n y s) σ (ε * (radius (A n) * s) ^ 2)

theorem FitsAt.weaken {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {σ ε σ' ε' : ℝ} {d : ℕ → ℝ} {y : ℝ²} {s : ℝ} (h : FitsAt A o σ ε d y s) (hσ : σ ≤ σ')
    (hε : ε ≤ ε') : FitsAt A o σ' ε' d y s :=
  h.mono fun _ ⟨oL, hn⟩ => ⟨oL, hn.mono subset_rfl hσ (mul_le_mul_of_nonneg_right hε (sq_nonneg _))⟩

namespace LimData

variable {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²}

/-- (2.1): the triangles that meet the scaled disk are admissible and cover it. -/
theorem cleanOn (h : LimData A o tri μ) {y : ℝ²} {s : ℝ} (hs : 0 ≤ s) (hG : Metric.closedBall y s ⊆ Metric.ball 0 1) :
    ∀ᶠ n in atTop, CleanOn (tri n) (bigDisk A o n y s) := by
  have h1 := norm_add_lt_one hs hG
  filter_upwards [h.round (1 - (‖y‖ + s)) (by linarith), h.top.eventually_gt_atTop 0] with n hn hR
  refine ⟨fun T hT _ => h.adm n T hT, ?_⟩
  rw [(h.del n).cover]
  refine Set.Subset.trans ?_ hn.1
  refine Metric.closedBall_subset_closedBall' ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
  linarith

/-- **(2.2).** -/
theorem exMeet_lt [IsFiniteMeasure μ] (h : LimData A o tri μ) {y : ℝ²} {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    ∀ᶠ n in atTop, exMeet (tri n) (bigDisk A o n y s) < (μ.real (Metric.closedBall y s) + η) * radius (A n) := by
  classical
  obtain ⟨δ, hδ, hδ2⟩ : ∃ δ > 0, μ.real (Metric.closedBall y (s + 2 * δ)) < μ.real (Metric.closedBall y s) + η := by
    have h1 : Tendsto (fun r => μ (Metric.cthickening r (Metric.closedBall y s))) (𝓝 0) (𝓝 (μ (Metric.closedBall y s))) :=
      tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ Metric.isClosed_closedBall
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, (μ (Metric.cthickening r (Metric.closedBall y s))).toReal < μ.real (Metric.closedBall y s) + η :=
      h2.eventually_lt_const (by rw [measureReal_def]; linarith)
    obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨ρ / 4, by positivity, ?_⟩
    have h5 := h4 (y := 2 * (ρ / 4)) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    rw [cthickening_closedBall (by positivity) hs, add_comm] at h5
    exact h5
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
  have hint : ∫ x, f x ∂μ < μ.real (Metric.closedBall y s) + η := by
    refine lt_of_le_of_lt ?_ hδ2
    rw [← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine integral_mono (hf.integrable_of_hasCompactSupport hfc)
      ((integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall y (s + 2 * δ)
    · rw [Set.indicator_of_mem hx]
      exact hf1 x
    · rw [Set.indicator_of_notMem hx, hf2 x hx]
  filter_upwards [(h.weak f hf hfc).eventually_lt_const hint, h.top.eventually_ge_atTop (2 / δ), h.top.eventually_gt_atTop 0] with n h1 h2 hR
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h1
  refine lt_of_le_of_lt ?_ h1
  rw [exMeet, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  have hex := (h.adm n T hT).exF_nonneg
  split_ifs with hm
  · obtain ⟨z, hz1, hz2⟩ := hm
    have h3 := (h.adm n T hT).dist_le_two_of_mem (centroid_mem ((h.del n).triple T hT).2.1) hz1
    have h4 : (radius (A n))⁻¹ • (centroid T - o n) ∈ Metric.closedBall y (s + δ) := by
      rw [← mem_bigDisk hR]
      rw [bigDisk, Metric.mem_closedBall] at hz2 ⊢
      rw [div_le_iff₀ hδ] at h2
      have := dist_triangle (centroid T) z (o n + radius (A n) • y)
      linarith
    rw [hf3 _ h4, mul_one]
  · exact mul_nonneg hex (hf0 _)

/-- **Lattices on clean disks**, from Theorem D2. -/
theorem exists_fitsAt [IsFiniteMeasure μ] (h : LimData A o tri μ) (D2 : Lat.OneLatticeDiskLarge) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ ϑ > 0, ∀ (y : ℝ²) (s : ℝ), 0 < s → Metric.closedBall y s ⊆ Metric.ball 0 1 → μ.real (Metric.closedBall y s) < ϑ * s →
      ∃ d : ℕ → ℝ, FitsAt A o σ ε d y s := by
  obtain ⟨ϑ, hϑ, H₀, hD⟩ := D2 σ hσ ε hε
  refine ⟨ϑ, hϑ, fun y s hs hG hm => ?_⟩
  have key : ∀ᶠ n in atTop, ∃ (θ : ℝ) (oL : ℝ²),
      Fits (unitLattice θ oL) (A n : Set ℝ²) (bigDisk A o n y s) σ (ε * (radius (A n) * s) ^ 2) := by
    filter_upwards [h.cleanOn hs.le hG, h.exMeet_lt (y := y) hs.le (sub_pos.2 hm), h.top.eventually_ge_atTop (H₀ / s)] with n h1 h2 h3
    refine hD (A n) (tri n) _ _ ((div_le_iff₀ hs).1 h3) (h.sep n) (h.del n) h1 (h2.le.trans (le_of_eq ?_))
    ring
  classical
  refine ⟨fun n => if hn : ∃ (θ : ℝ) (oL : ℝ²), Fits (unitLattice θ oL) (A n : Set ℝ²) (bigDisk A o n y s) σ (ε * (radius (A n) * s) ^ 2)
    then hn.choose else 0, key.mono fun n hn => ?_⟩
  simp only [dif_pos hn]
  exact hn.choose_spec

end LimData

/-- **The directions on overlapping disks**, from Theorem D5. -/
theorem exists_near (D5 : LatticeUnique) : ∃ σa > 0, ∀ {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²},
    LimData A o tri μ → ∀ {ε ε' : ℝ} {d d' : ℕ → ℝ} {y y' w : ℝ²} {s s' t : ℝ}, FitsAt A o σa ε d y s → FitsAt A o σa ε' d' y' s' → 0 < t →
      Metric.closedBall w t ⊆ Metric.closedBall y s → Metric.closedBall w t ⊆ Metric.closedBall y' s' →
      ε * s ^ 2 ≤ t ^ 2 / 100 → ε' * s' ^ 2 ≤ t ^ 2 / 100 → Near (fun n => radius (A n)) d d' := by
  obtain ⟨σa, hσa, Ha, C, hD⟩ := D5
  refine ⟨σa, hσa, fun {A o tri μ} h {ε ε' d d' y y' w s s' t} h1 h2 ht hw hw' hε hε' => ⟨C * σa / t, ?_⟩⟩
  filter_upwards [h1, h2, h.top.eventually_ge_atTop (Ha / t), h.top.eventually_gt_atTop 0] with n h1 h2 h3 hR
  obtain ⟨oL, h1⟩ := h1
  obtain ⟨oL', h2⟩ := h2
  have hsc : ∀ {a u : ℝ}, a * u ^ 2 ≤ t ^ 2 / 100 → a * (radius (A n) * u) ^ 2 ≤ (radius (A n) * t) ^ 2 / 100 := by
    intro a u hau
    have := mul_le_mul_of_nonneg_left hau (sq_nonneg (radius (A n)))
    calc a * (radius (A n) * u) ^ 2 = radius (A n) ^ 2 * (a * u ^ 2) := by ring
      _ ≤ radius (A n) ^ 2 * (t ^ 2 / 100) := this
      _ = _ := by ring
  have h4 := hD (A n) (o n + radius (A n) • w) (radius (A n) * t) σa (d n) (d' n) oL oL' ((div_le_iff₀ ht).1 h3) (by positivity) hσa.le le_rfl
    (h.sep n) (h1.mono (bigDisk_mono hR hw) le_rfl (hsc hε)) (h2.mono (bigDisk_mono hR hw') le_rfl (hsc hε'))
  calc radius (A n) * tiltDist (d n) (d' n) ≤ radius (A n) * (C * σa / (radius (A n) * t)) := mul_le_mul_of_nonneg_left h4 hR.le
    _ = C * σa / t := by field_simp

end

end E99Hoop.Limit
