module

public import E99Hoop.ShortRun.FirstGeom
public import E99Hoop.Lattice.Main

@[expose] public section

/-!
# The first run (Lean push HRIM, helper D)

**`firstRun : FirstRun`.** At almost every angle `α` the density `a α` of `μ` on the circle exists and the open disk has density 0 (`inner_mass_zero`). Take the run that spans the arc of
length `s = 3ρ/2` round `α` (`exists_nearRun`).
* *Clean:* its band at the depths `ιN/2` to `3ιN` lies, scaled, in a compact part of the open disk within `(1/2 + 4ι)s` of `e α`, where `μ` has mass `o(s)`.
* *Cost:* its band at the depths up to `3ιN` lies in `B̄(e α, (1/2 + 4ι)s)`, whose mass is `(1 + 8ι)s (a α + o(1))`.
* *Direction:* `Collar` gives lattices near the direction of the class on a rectangle under the arc; on a disk of radius `ιs/10` (scaled) in it both this lattice and the one of the run fit,
  so Theorem D5 compares them.

Used: `collar_of`, `rim_collar_small`, `inner_mass_zero` (push HPRICE), `oneLatticeChain`, `latticeUnique` (push HD2), `ShortRun/FirstGeom.lean`.

Rows proposed (the registry holds the reviewed verdict): none of its own.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

namespace ShortRun

namespace Fr

open Rim Price

noncomputable section

/-- Tilts of two sides against two lattices. -/
theorem tiltDist_sub_le (x y x' y' : ℝ) : tiltDist (x - y) (x' - y') ≤ |x - x'| + tiltDist y y' := by
  have h1 := tiltDist_triangle (x - y) (x' - y) (x' - y')
  have h2 := tiltDist_le_abs (x - y) (x' - y)
  rw [sub_sub_sub_cancel_right] at h2
  have h3 : tiltDist (x' - y) (x' - y') = tiltDist y' y := by
    rw [tiltDist, tiltDist, sub_sub_sub_cancel_left]
  rw [h3, tiltDist_comm y' y] at h1
  linarith

/-- The scaled disk under `e α` lies in the rectangle of `Collar`. -/
theorem disk_slab {α ι s : ℝ} (hι : 0 < ι) (hι1 : ι ≤ 1 / 100) (hs : 0 < s) {y : ℝ²} (hy : dist y ((1 - 3 / 2 * ι * s) • e α) ≤ ι * s / 10) :
    y ∈ slab (e α) (α - π / 2) (3 / 5 * s) (-(3 * ι) * s) (-(ι / 2) * s) := by
  have hιs : 0 < ι * s := mul_pos hι hs
  have hιs1 : ι * s ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right hι1 hs.le
  have p0 : pos (e α) (α - π / 2) ((1 - 3 / 2 * ι * s) • e α) = 0 := by
    rw [pos, show (1 - 3 / 2 * ι * s) • e α - e α = (-(3 / 2 * ι * s)) • e α by module, real_inner_smul_left, inner_e_e, sub_sub_cancel,
      Real.cos_pi_div_two, mul_zero]
  have l0 : lvl (e α) (α - π / 2) ((1 - 3 / 2 * ι * s) • e α) = -(3 / 2 * ι * s) := by
    rw [lvl, show (1 - 3 / 2 * ι * s) • e α - e α = (-(3 / 2 * ι * s)) • e α by module, real_inner_smul_left, sub_add_cancel, inner_e_e, sub_self,
      Real.cos_zero, mul_one]
  have h1 := (abs_pos_sub_le (e α) (α - π / 2) y ((1 - 3 / 2 * ι * s) • e α)).trans hy
  have h2 := abs_le.1 ((abs_lvl_sub_le (e α) (α - π / 2) y ((1 - 3 / 2 * ι * s) • e α)).trans hy)
  rw [p0, sub_zero] at h1
  rw [l0] at h2
  rw [mem_slab]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The rectangle of `Collar`, scaled. -/
theorem mem_scaled_slab {R : ℝ} (hR : 0 < R) {o x z : ℝ²} {φ l a c : ℝ} (h : R⁻¹ • (z - o) ∈ slab x φ l a c) :
    z ∈ slab (o + R • x) φ (R * l) (R * a) (R * c) := by
  rw [mem_slab] at h ⊢
  rw [pos_scale hR.ne', lvl_scale hR.ne', abs_mul, abs_of_pos hR]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hR.le, mul_le_mul_of_nonneg_left h.2.1 hR.le, mul_le_mul_of_nonneg_left h.2.2 hR.le⟩

/-- **The arcs of small length `s`**: the run over the arc of length `s` round `α`, for almost every `α`. -/
theorem run_over_arc : ∃ σ₀ > 0, ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i →
    ∀ ι σ ϑ N₀ : ℝ, 0 < ι → ι ≤ 1 / 100 → 0 < σ → σ ≤ σ₀ → 0 < ϑ →
      (∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 → H.Clean ι ϑ a N → ∃ (θ : ℝ) (p : ℝ²), H.FitsStrip ι σ a N θ p) →
      ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∃ (H : RimData (A n)) (a : ℤ) (N : ℕ) (θr : ℝ) (p : ℝ²),
        NearRun H (L.o n) α s (ι * s / 100) a N ∧ H.Clean ι ϑ a N ∧ H.FitsStrip ι σ a N θr p ∧ H.cost ι a N ≤ (L.a α * (1 + 10 * ι) + ε) * N ∧
        tiltDist θr (L.θ i) ≤ s / 10 := by
  obtain ⟨σa, hσa, Ha, C, hD5⟩ := latticeUnique
  have hcol := collar_of oneLatticeChain latticeUnique
  refine ⟨min σa (1 / 40000), by positivity, fun A hA L i => ?_⟩
  filter_upwards [L.a_lim, inner_mass_zero L.μ] with α ha hm hi ι σ ϑ N₀ hι hι1 hσ hσ0 hϑ hlat ε hε
  have hσ1 : σ ≤ σa := hσ0.trans (min_le_left _ _)
  have hσ2 : σ ≤ 1 / 40000 := hσ0.trans (min_le_right _ _)
  have hR := hA.radius_top
  have hLD := hA.limData L
  have ha0 : 0 ≤ L.a α := by
    refine ge_of_tendsto ha ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    positivity
  obtain ⟨ϑ', hϑ', hc⟩ := hcol (3 / 5) (-(3 * ι)) (-(ι / 2)) (ι / 4) (by norm_num) (by linarith) (by positivity) σa hσa (ι ^ 2 / 10000) (by positivity)
  obtain ⟨k, hk⟩ : ∃ k, k = 1 / 2 + 4 * ι := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k ≤ 1 := by rw [hk]; linarith
  have e1 := (hm.comp (tendsto_mul_nhdsGT hk0)).eventually_lt_const (show 0 < ϑ / 8 by positivity)
  have e2 := (ha.comp (tendsto_mul_nhdsGT hk0)).eventually_lt_const (show L.a α < L.a α + ε / 4 by linarith)
  have e3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 / 1000 := nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [rim_collar_small hι (by linarith) hm hi hϑ', e1, e2, e3, self_mem_nhdsWithin] with s s1 e1 e2 e3 hs
  have hs : 0 < s := hs
  rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at e1 e2
  have hιs : 0 < ι * s := mul_pos hι hs
  have hιs1 : ι * s ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right hι1 hs.le
  have hks : k * s ≤ s := mul_le_of_le_one_left hs.le hk1
  obtain ⟨d, ⟨C', n1⟩, f1⟩ := hc A hA L i (e α) (α - π / 2) s hs s1.1
    (by rw [measureReal_def, ← Measure.restrict_eq_self _ s1.1, ← measureReal_def]; exact s1.2.1) s1.2.2
  -- the two compact sets
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = Metric.closedBall (e α) (k * s) ∩ Metric.closedBall (0 : ℝ²) (1 - ι * s / 4) := ⟨_, rfl⟩
  have hK₁c : IsCompact K₁ := by rw [hK₁]; exact (isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall
  have hK₁m : L.μ.real K₁ ≤ ϑ * s / 4 := by
    have h1 : K₁ ⊆ Metric.ball 0 1 := by
      rw [hK₁]
      exact Set.inter_subset_right.trans (Metric.closedBall_subset_ball (by linarith))
    have h2 : L.μ.real K₁ = (L.μ.restrict (Metric.ball 0 1)).real K₁ := by
      rw [measureReal_def, measureReal_def, Measure.restrict_eq_self _ h1]
    rw [h2]
    have h3 : (L.μ.restrict (Metric.ball 0 1)).real K₁ ≤ (L.μ.restrict (Metric.ball 0 1)).real (Metric.closedBall (e α) (k * s)) :=
      measureReal_mono (by rw [hK₁]; exact Set.inter_subset_left)
    have h4 : ϑ / 8 * (2 * (k * s)) ≤ ϑ / 8 * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hθ0 : ∀ᶠ n in atTop, C * σa / (ι * s / 10 * radius (A n)) ≤ s / 30 := by
    filter_upwards [hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (C * σa / (s / 30) / (ι * s / 10))] with n h1 h2
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [exists_nearRun hA L α hs (show 0 < ι * s / 100 by positivity), exIn_compact hLD hK₁c (show 0 < ϑ * s / 4 by positivity),
    exIn_compact hLD (isCompact_closedBall (e α) (k * s)) (show 0 < ε * s / 4 by positivity), f1, n1,
    (L.dir_lim i).eventually_lt_const (show 0 < s / 30 by positivity), hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (2 * N₀ / s),
    hR.eventually_ge_atTop (320 / s), hR.eventually_ge_atTop (Ha / (ι * s / 10)), hR.eventually_ge_atTop (C' / (s / 30)), hθ0]
    with n g1 g2 g3 f1 n1 n2 r0 r1 r2 r3 r4 r5
  obtain ⟨H, hH, a, N, hN⟩ := g1
  rw [div_le_iff₀ (by positivity)] at r1 r2 r3 r4
  obtain ⟨R, hRe⟩ : ∃ R, R = radius (A n) := ⟨_, rfl⟩
  have hδ : 0 < ι * s / 100 := by positivity
  have hsR : 0 < s * R := by rw [hRe]; positivity
  have hιR : 0 < ι * s * R := by rw [hRe]; positivity
  have hιR1 : ι * s * R ≤ 1 / 100 * (s * R) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hι1 hsR.le
  have len := abs_le.1 hN.len
  rw [← hRe] at len r0 r1 r2 r3 r4 r5 n1 f1 g2 g3
  have len1 : s * R - ι * s * R / 100 ≤ N := by linarith
  have len2 : (N : ℝ) ≤ s * R + ι * s * R / 100 := by linarith
  have ιN1 := mul_le_mul_of_nonneg_left len1 hι.le
  have ιN2 := mul_le_mul_of_nonneg_left len2 hι.le
  have ιιR : ι * (ι * s * R) ≤ 1 / 100 * (ι * s * R) := mul_le_mul_of_nonneg_right hι1 hιR.le
  have hDR : H.D = 2 * R := by rw [hRe, ← D_half H]; ring
  -- clean
  have hclean : H.Clean ι ϑ a N := by
    refine le_trans (b := (ϑ * s / 4 + ϑ * s / 4) * R) ?_ ?_
    · rw [hH]
      refine (g2 _ fun z hz => ?_).trans (mul_le_mul_of_nonneg_right (by linarith) r0.le)
      have h1 := hN.scaled (l₂ := ι * s * (2 / 5)) (h₂ := ι * s * (301 / 100) + ι * s * (1 / 50)) (by positivity) (by rw [← hRe]; linarith) (by rw [← hRe]; linarith) hz
      rw [← hRe] at h1
      rw [hK₁, hk]
      exact ⟨Metric.mem_closedBall.2 (h1.1.trans (by linarith)), by rw [Metric.mem_closedBall, dist_zero_right]; exact h1.2.trans (by linarith)⟩
    · have : ϑ * (s * R / 2) ≤ ϑ * N := mul_le_mul_of_nonneg_left (by linarith) hϑ.le
      linarith
  obtain ⟨θr, p, hfit⟩ := hlat (A n) H a N (by linarith) (by rw [hDR]; linarith [mul_le_mul_of_nonneg_right e3.le r0.le]) hclean
  refine ⟨H, a, N, θr, p, hN, hclean, hfit, ?_, ?_⟩
  · -- the cost
    refine le_trans (b := (L.μ.real (Metric.closedBall (e α) (k * s)) + ε * s / 4) * R) ?_ ?_
    · rw [RimData.cost, hH]
      refine g3 _ fun z hz => ?_
      have h1 := hN.scaled (l₂ := 0) (h₂ := ι * s * (301 / 100) + ι * s * (1 / 50)) (by positivity) (by rw [zero_mul]) (by rw [← hRe]; linarith) hz
      rw [← hRe] at h1
      rw [hk]
      exact Metric.mem_closedBall.2 (h1.1.trans (by linarith))
    · have h1 : (L.μ.real (Metric.closedBall (e α) (k * s)) + ε * s / 4) * R ≤ ((L.a α + ε / 4) * (2 * (k * s)) + ε * s / 4) * R :=
        mul_le_mul_of_nonneg_right (by linarith) r0.le
      have h2 : (L.a α * (1 + 10 * ι) + ε) * (s * R - ι * s * R / 100) ≤ (L.a α * (1 + 10 * ι) + ε) * N := mul_le_mul_of_nonneg_left len1 (by positivity)
      refine h1.trans (le_trans ?_ h2)
      have h3 : 0 ≤ L.a α * (ι * s * R) := by positivity
      have h4 : L.a α * (ι * (ι * s * R)) ≤ L.a α * (1 / 100 * (ι * s * R)) := mul_le_mul_of_nonneg_left ιιR ha0
      have h5 : ε * (ι * s * R) ≤ ε * (1 / 100 * (s * R)) := mul_le_mul_of_nonneg_left hιR1 hε.le
      have h6 : 0 < ε * (s * R) := by positivity
      have e4 : ((L.a α + ε / 4) * (2 * (k * s)) + ε * s / 4) * R =
          L.a α * (s * R) + 8 * (L.a α * (ι * s * R)) + 1 / 2 * (ε * (s * R)) + 2 * (ε * (ι * s * R)) := by rw [hk]; ring
      have e5 : (L.a α * (1 + 10 * ι) + ε) * (s * R - ι * s * R / 100) =
          L.a α * (s * R) + (10 - 1 / 100) * (L.a α * (ι * s * R)) - 1 / 10 * (L.a α * (ι * (ι * s * R))) + ε * (s * R) - 1 / 100 * (ε * (ι * s * R)) := by ring
      rw [e4, e5]
      linarith
  · -- the direction
    obtain ⟨oL, f1⟩ := f1
    have hH0 : 0 < ι * s / 10 * R := by positivity
    have t1 : tiltDist θr (d n) ≤ C * σa / (ι * s / 10 * R) := by
      refine hD5 (A n) (L.o n + R • ((1 - 3 / 2 * ι * s) • e α)) (ι * s / 10 * R) σa θr (d n) p oL (by linarith) hH0 hσa.le le_rfl (hLD.sep n) ?_ ?_
      · refine Fits.mono hfit (fun z hz => ?_) hσ1 ?_
        · have h1 : z ∈ Limit.bigDisk A L.o n ((1 - 3 / 2 * ι * s) • e α) (ι * s / 10) := by
            rw [Limit.bigDisk, ← hRe, mul_comm R]
            exact hz
          rw [Limit.mem_bigDisk (by rw [← hRe]; exact r0), Metric.mem_closedBall] at h1
          refine hN.disk (by linarith) (by linarith) (u := 3 / 2 * ι * s) (t := ι * s / 10) (by positivity) (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ h1
          · rw [← hRe]; linarith
          · rw [← hRe]; linarith
          · rw [← hRe]; linarith
        · have h1 : (N : ℝ) ≤ 2 * (s * R) := by linarith
          have h2 : (N : ℝ) ^ 2 ≤ (2 * (s * R)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          have h3 : σ * ι ^ 2 * (N : ℝ) ^ 2 ≤ 1 / 40000 * ι ^ 2 * (2 * (s * R)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hσ2 (sq_nonneg _)) h2 (by positivity) (by positivity)
          exact h3.trans (le_of_eq (by ring))
      · refine Fits.mono f1 (fun z hz => ?_) le_rfl (le_of_eq (by ring))
        have h1 : z ∈ Limit.bigDisk A L.o n ((1 - 3 / 2 * ι * s) • e α) (ι * s / 10) := by
          rw [Limit.bigDisk, ← hRe, mul_comm R]
          exact hz
        rw [Limit.mem_bigDisk (by rw [← hRe]; exact r0), Metric.mem_closedBall, ← hRe] at h1
        exact mem_scaled_slab r0 (disk_slab hι hι1 hs h1)
    have t2 : tiltDist (d n) (L.dir i n) ≤ s / 30 := le_of_mul_le_mul_left (by linarith) r0
    have t3 := tiltDist_triangle θr (d n) (L.θ i)
    have t4 := tiltDist_triangle (d n) (L.dir i n) (L.θ i)
    linarith

/-- **The first run.** -/
theorem _root_.E99Hoop.ShortRun.firstRun : FirstRun := by
  obtain ⟨σ₀, hσ₀, h⟩ := run_over_arc
  refine ⟨σ₀, hσ₀, fun A hA L i => ?_⟩
  filter_upwards [h A hA L i] with α h hi ι σ ϑ N₀ hι hι1 hσ hσ1 hϑ hlat ε hε
  obtain ⟨s₁, hs₁, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h hi ι σ ϑ N₀ hι hι1 hσ hσ1 hϑ hlat ε hε)
  have hs₁ : 0 < s₁ := hs₁
  refine ⟨2 / 3 * s₁, by positivity, fun ρ hρ hρ1 => ?_⟩
  have h2 : ∀ᶠ n in atTop, _ := h1 (show 3 / 2 * ρ ∈ Set.Ioc 0 s₁ from ⟨by positivity, by linarith⟩)
  filter_upwards [h2] with n ⟨H, a, N, θr, p, hN, h3, h4, h5, h6⟩
  have hR := radius_pos H
  have hRρ : 0 < ρ * radius (A n) := by positivity
  have hιρ : ι * ρ ≤ 1 / 100 * ρ := mul_le_mul_of_nonneg_right hι1 hρ.le
  have hιR : ι * ρ * radius (A n) ≤ 1 / 100 * (ρ * radius (A n)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hι1 hRρ.le
  have len := abs_le.1 hN.len
  have hDR : H.D = 2 * radius (A n) := by rw [← D_half H]; ring
  refine ⟨H, a, N, θr, p, by rw [hDR]; linarith, by rw [hDR]; linarith, h3, h4, h5, fun j hj1 hj2 => ?_⟩
  have h7 := hN.side_dir hj1 hj2
  have h8 := tiltDist_sub_le (H.α j) θr (α + π / 2) (L.θ i)
  rw [HoopLimit.tilt]
  linarith

end

end Fr

end ShortRun

end E99Hoop
