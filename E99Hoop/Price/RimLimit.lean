module

public import E99Hoop.Price.ToLimit
public import E99Hoop.Price.Collar
public import E99Hoop.Price.RimTilt

@[expose] public section

/-!
# Corollary 3.12: the rim of a hoop costs at least `b` per unit of length (Lean push HPRICE)

`rimFloor_of : Collar → RimWindowPrice b → TraceCover → RimFloor b`. At almost every angle `α` some class has the trace, its rows aren't parallel to the rim there,
the open disk has density 0 and `a α` is the density of `μ`. At the scale `ρ` the collar at the depths `hρ/2` to `3hρ` carries one lattice (`Collar`) with directions near those of
the class, the sides near `e α` have directions near `α + 90°` (`side_tilt`), and the finite price gives `μ(B̄(e α, (1/2 + 3h)ρ)) ≥ (b - 3|C|h) ρ`.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Price

noncomputable section

/-- Coordinates at a point of the circle: the disk of radius `r` round 0. -/
theorem norm_sq_rim (α : ℝ) (z : ℝ²) : ‖z‖ ^ 2 = pos (e α) (α - π / 2) z ^ 2 + (1 + lvl (e α) (α - π / 2) z) ^ 2 := by
  rw [← dist_zero_right, dist_sq_pos_lvl (e α) (α - π / 2)]
  have h1 : pos (e α) (α - π / 2) 0 = 0 := by
    rw [pos, zero_sub, inner_neg_left, inner_e_e, sub_sub_cancel, Real.cos_pi_div_two, neg_zero]
  have h2 : lvl (e α) (α - π / 2) 0 = -1 := by
    rw [lvl, zero_sub, inner_neg_left, sub_add_cancel, inner_e_e, sub_self, Real.cos_zero]
  rw [h1, h2]
  ring

/-- A slab at depths between `u` and 1 with `l² ≤ u` lies in the disk of radius `1 - u/4`. -/
theorem slab_in_disk {α l a c u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 2) (hl : 0 ≤ l) (hlu : l ^ 2 ≤ u) (ha : -1 ≤ a) (hc : c ≤ -u) :
    slab (e α) (α - π / 2) l a c ⊆ Metric.closedBall 0 (1 - u / 4) := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
  rw [Metric.mem_closedBall, dist_zero_right]
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  rw [norm_sq_rim α]
  have h4 : pos (e α) (α - π / 2) z ^ 2 ≤ l ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h5 : (1 + lvl (e α) (α - π / 2) z) ^ 2 ≤ (1 - u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [mul_nonneg hu.le (sub_nonneg.2 hu1)]

/-- The mass and the class in the collar at a point of the rim. -/
theorem rim_collar_small {m : Measure ℝ²} [IsFiniteMeasure m] {E : Set ℝ²} {α h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hm : Tendsto (fun r : ℝ => m.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 0)) (hE : HasTrace E α) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab (e α) (α - π / 2) ((3 / 5 + h / 4) * ρ) ((-(3 * h) - h / 4) * ρ) ((-(h / 2) + h / 4) * ρ) ⊆ Metric.ball 0 1 ∧
      m.real (slab (e α) (α - π / 2) ((3 / 5 + h / 4) * ρ) ((-(3 * h) - h / 4) * ρ) ((-(h / 2) + h / 4) * ρ)) < ϑ * ρ ∧
      volume.real (slab (e α) (α - π / 2) (3 / 5 * ρ) (-(3 * h) * ρ) (-(h / 2) * ρ) \ E) ≤ 3 / 5 * (-(h / 2) - -(3 * h)) * ρ ^ 2 := by
  have h2 := tendsto_mul_nhdsGT (k := 2) two_pos
  have e1 := (hm.comp h2).eventually_lt_const (show 0 < ϑ / 4 by positivity)
  have e2 := (Tendsto.comp hE h2).eventually_lt_const (show 0 < 3 / 5 * (5 / 2 * h) / 4 by positivity)
  have e3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < h / 4 := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with ρ h3 h4 h6 hρ
  have hρ : 0 < ρ := hρ
  have hhρ : 0 < h * ρ := mul_pos hh hρ
  have hhρ8 : h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hρρ : ρ * ρ ≤ h / 4 * ρ := mul_le_mul_of_nonneg_right h6.le hρ.le
  have hdisk : ∀ l, 0 ≤ l → l ≤ 7 / 10 → slab (e α) (α - π / 2) (l * ρ) ((-(3 * h) - h / 4) * ρ) ((-(h / 2) + h / 4) * ρ) ⊆ Metric.ball 0 1 := by
    intro l hl hl1
    refine (slab_in_disk (u := h * ρ / 4) (by positivity) (by linarith) (by positivity) ?_ (by linarith) (by linarith)).trans
      (Metric.closedBall_subset_ball (by linarith))
    have h7 : l ^ 2 ≤ (7 / 10) ^ 2 := pow_le_pow_left₀ hl hl1 2
    calc (l * ρ) ^ 2 = l ^ 2 * (ρ * ρ) := by ring
      _ ≤ (7 / 10) ^ 2 * (h / 4 * ρ) := mul_le_mul h7 hρρ (by positivity) (by positivity)
      _ ≤ _ := by linarith
  refine ⟨hdisk _ (by positivity) (by linarith), ?_, ?_⟩
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h3
    exact lt_of_le_of_lt (measureReal_mono fun z hz => mem_ball_of_slab hz (k := 13 / 4 * (h * ρ)) (by linarith) (by linarith) (by linarith))
      (h3.trans_le (le_of_eq (by ring)))
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h4
    suffices h5 : slab (e α) (α - π / 2) (3 / 5 * ρ) (-(3 * h) * ρ) (-(h / 2) * ρ) ⊆ Metric.ball 0 1 ∩ Metric.ball (e α) (2 * ρ) from
      (measureReal_mono (Set.sdiff_subset_sdiff_left h5)
        ((measure_mono (Set.sdiff_subset.trans Set.inter_subset_left)).trans_lt measure_ball_lt_top).ne).trans (h4.le.trans (le_of_eq (by ring)))
    intro z hz
    refine ⟨hdisk (3 / 5) (by norm_num) (by norm_num) (slab_mono le_rfl (by linarith) (by linarith) hz), ?_⟩
    exact Metric.closedBall_subset_ball (show 3 / 2 * ρ < 2 * ρ by linarith)
      (mem_ball_of_slab hz (k := 3 * (h * ρ)) (by linarith) (by linarith) (by linarith))

/-- **Proposition 3.11 at one scale.** -/
theorem rim_scale (hcol : Collar) {b σ₀ C : ℝ} (hσ₀ : 0 < σ₀)
    (hW : ∀ (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      ∀ (z₀ : ℝ²) (φ ℓ h σ m ζ θ : ℝ) (o : ℝ²), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < ζ →
        slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ) - 10) (-(h * ℓ / 8)) ⊆ hull A →
        (∀ z ∈ hull A, |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ ℓ / 2 + 10 → (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ h * ℓ / 8) →
        Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ)) (-(h * ℓ / 2))) σ m →
        (∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → segment ℝ p (p + e β) ⊆ frontier (hull A) →
          p ∈ slab z₀ φ (ℓ / 2 + 10) (-(h * ℓ / 8)) (h * ℓ / 8) → ζ ≤ tiltDist β θ) →
        b * ℓ - C * (1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * h * ℓ)) (h * ℓ / 8)))
    {A : ℕ → Finset ℝ²} (hA : HoopSeq A) (L : HoopLimit A) {α : ℝ} {i : L.ι} (hi : HasTrace (L.E i) α)
    (hm : Tendsto (fun r : ℝ => (L.μ.restrict (Metric.ball 0 1)).real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 0))
    (hτ : 0 < tiltDist (α + π / 2) (L.θ i)) {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (b - 3 * |C| * h) * ρ ≤ L.μ.real (Metric.closedBall (e α) ((1 / 2 + 3 * h) * ρ)) := by
  have hR := hA.radius_top
  have hD := hA.limData L
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min σ₀ h := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact lt_min hσ₀ hh
  have hσ1 : σ ≤ σ₀ := by rw [hσ]; exact min_le_left _ _
  have hσ2 : σ ≤ h := by rw [hσ]; exact min_le_right _ _
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = tiltDist (α + π / 2) (L.θ i) := ⟨_, rfl⟩
  rw [← hτd] at hτ
  obtain ⟨ϑ, hϑ, hc⟩ := hcol (3 / 5) (-(3 * h)) (-(h / 2)) (h / 4) (by norm_num) (by linarith) (by positivity) σ hσ0 (h ^ 2) (by positivity)
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min (h / 4) ((τ / 4) ^ 2 / 10) := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [rim_collar_small hh hh8 hm hi hϑ, s3, self_mem_nhdsWithin] with ρ s1 s3 hρ
  have hρ : 0 < ρ := hρ
  have hρh : ρ < h / 4 := s3.trans_le (min_le_left _ _)
  have hρτ : ρ < (τ / 4) ^ 2 / 10 := s3.trans_le (min_le_right _ _)
  have hhρ : 0 < h * ρ := mul_pos hh hρ
  have hhρ8 : h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hρρ : ρ * ρ ≤ h / 4 * ρ := mul_le_mul_of_nonneg_right hρh.le hρ.le
  obtain ⟨d, ⟨C', n1⟩, f1⟩ := hc A hA L i (e α) (α - π / 2) ρ hρ s1.1
    (by rw [measureReal_def, ← Measure.restrict_eq_self _ s1.1, ← measureReal_def]; exact s1.2.1) s1.2.2
  refine mass_ge hR hh hρ hσ0.le hσ2 fun η hη => ?_
  have hex := exIn_lt hD (x := e α) (φ := α - π / 2) (s := (1 / 2 + 3 * h) * ρ) (by positivity) (l := fun n => radius (A n) * ρ / 2)
    (a := fun n => -(3 * h * (radius (A n) * ρ))) (c := fun n => h * (radius (A n) * ρ) / 8) hη
    (hR.eventually_gt_atTop 0 |>.mono fun n hn => scaled_subset (k := 3 * h * (radius (A n) * ρ)) le_rfl
      (by have : 0 < h * (radius (A n) * ρ) := by positivity
          linarith) (le_of_eq (by ring)))
  -- the disk inside, and the rim
  obtain ⟨ε, hε⟩ : ∃ ε, ε = h * ρ / 32 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  filter_upwards [f1, n1, hex, L.round ε hε0, (L.dir_lim i).eventually_lt_const (show 0 < τ / 4 by positivity), hR.eventually_gt_atTop 0,
    hR.eventually_ge_atTop (100 / (h * ρ)), hR.eventually_ge_atTop (C' / (τ / 4)), hR.eventually_ge_atTop (1 / (τ / 4) / η)] with
    n f1 n1 g3 g4 g7 g5 g6 g8 g9
  obtain ⟨o₁, f1⟩ := f1
  rw [div_le_iff₀ (by positivity)] at g6 g8
  rw [div_le_iff₀ hη] at g9
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = radius (A n) * ρ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hhℓ : 100 ≤ h * ℓ := by rw [hℓ]; linarith
  have hh8ℓ : h * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hh8 hℓ0.le
  have r1 : radius (A n) * (3 / 5 * ρ) = 3 / 5 * ℓ := by rw [hℓ]; ring
  have r2 : radius (A n) * (-(3 * h) * ρ) = -(3 * h * ℓ) := by rw [hℓ]; ring
  have r3 : radius (A n) * (-(h / 2) * ρ) = -(h * ℓ / 2) := by rw [hℓ]; ring
  rw [r1, r2, r3, ← hℓ] at f1
  rw [← hℓ] at g3 ⊢
  obtain ⟨k, v, hv⟩ := isBareHoop_iff.1 (hA.bare n)
  have hRn : radius (A n) ≠ 0 := g5.ne'
  refine ⟨1 / (τ / 4), by positivity, by linarith, ?_⟩
  refine (hW (A n) (L.tri n) (hA.bare n) (hD.del n) (hD.adm n) (L.o n + radius (A n) • e α) (α - π / 2) ℓ h σ (h ^ 2 * ℓ ^ 2) (τ / 4) (d n) o₁
    (by linarith) hh hh8 hhℓ hσ0.le hσ1 (by positivity) (by positivity) ?_ ?_ (f1.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl) ?_).trans g3
  · -- the deep slab
    intro z hz
    apply g4.1
    rw [mem_slab, pos_scale hRn, lvl_scale hRn, abs_mul, abs_of_pos g5] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    set y := (radius (A n))⁻¹ • (z - L.o n) with hy
    have b1 : |pos (e α) (α - π / 2) y| ≤ 3 / 5 * ρ := by
      refine le_of_mul_le_mul_left (h1.trans ?_) g5
      rw [r1]
      linarith
    have b2 : -1 ≤ lvl (e α) (α - π / 2) y := by
      refine le_of_mul_le_mul_left (le_trans ?_ h2) g5
      have h4 : ℓ ≤ radius (A n) * (1 / 32) := by rw [hℓ]; exact mul_le_mul_of_nonneg_left (by linarith) g5.le
      linarith
    have b3 : lvl (e α) (α - π / 2) y ≤ -(h * ρ / 8) := by
      refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) g5
      rw [hℓ]
      ring
    have h4 : y ∈ Metric.closedBall (0 : ℝ²) (1 - h * ρ / 8 / 4) := by
      refine slab_in_disk (α := α) (l := 3 / 5 * ρ) (a := -1) (c := -(h * ρ / 8)) (by positivity) (by linarith) (by positivity) ?_ le_rfl le_rfl (mem_slab.2 ⟨b1, b2, b3⟩)
      calc (3 / 5 * ρ) ^ 2 = 9 / 25 * (ρ * ρ) := by ring
        _ ≤ 9 / 25 * (h / 4 * ρ) := mul_le_mul_of_nonneg_left hρρ (by norm_num)
        _ ≤ _ := by linarith
    rw [Metric.mem_closedBall, dist_zero_right] at h4
    have h5 : z - L.o n = radius (A n) • y := by rw [hy, smul_inv_smul₀ hRn]
    rw [Metric.mem_closedBall, dist_eq_norm, h5, norm_smul, Real.norm_of_nonneg g5.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (h4.trans (le_of_eq (by rw [hε]; ring))) g5.le
  · -- the rim
    intro z hz _
    have h1 := g4.2 hz
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    have h2 := real_inner_le_norm (z - L.o n) (e α)
    rw [norm_e, mul_one] at h2
    rw [sub_add_cancel, ← sub_sub, inner_sub_left, inner_smul_left, inner_e_e, sub_self, Real.cos_zero]
    have h3 : h * ℓ / 8 = 4 * ε * radius (A n) := by rw [hε, hℓ]; ring
    rw [h3]
    have h4 : 0 < ε * radius (A n) := by positivity
    simp only [conj_trivial, mul_one]
    linarith
  · -- the directions of the sides
    intro p hp β hβ _ hslab
    have h1 : dist p (L.o n + radius (A n) • e α) ≤ ρ * radius (A n) := by
      have h2 := mem_ball_of_slab hslab (k := h * ℓ / 8) (s := ℓ) (by linarith) le_rfl (by linarith)
      rw [Metric.mem_closedBall, hℓ, mul_comm] at h2
      exact h2
    have h2 : ε + ρ ≤ (τ / 4) ^ 2 / 5 := by linarith
    have h3 := side_tilt hv g5 (by linarith) g4.1 hp hβ h1 (show 0 ≤ τ / 4 by positivity) h2
    have h4 : tiltDist (d n) (L.dir i n) ≤ τ / 4 := le_of_mul_le_mul_left (by linarith) g5
    have t1 := tiltDist_triangle (α + π / 2) β (L.θ i)
    have t2 := tiltDist_triangle β (d n) (L.θ i)
    have t3 := tiltDist_triangle (d n) (L.dir i n) (L.θ i)
    rw [← hτd, tiltDist_comm (α + π / 2) β] at t1
    linarith

/-- **Corollary 3.12 for the rim.** -/
theorem _root_.E99Hoop.rimFloor_of (hcol : Collar) {b : ℝ} (hrim : RimWindowPrice b) (hT : TraceCover) : RimFloor b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := hrim
  intro A hA L
  have : Countable L.ι := L.countable
  filter_upwards [L.a_lim, hT A hA L, inner_mass_zero L.μ, ae_tilt_ne L.θ] with α h1 h2 h3 h4
  obtain ⟨i, hi⟩ := h2
  exact density_ge (by norm_num) h1 fun h hh hh8 => rim_scale hcol hσ₀ hW hA L hi h3 (h4 i) hh hh8

end

end E99Hoop.Price
