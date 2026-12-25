module

public import E99Hoop.ShortRun.Statement
public import E99Hoop.Rim.Hull
public import E99Hoop.Price.RimLimit
public import E99Hoop.Poly.RoundOpt

@[expose] public section

/-!
# The first run: geometry of a run that spans a given arc (Lean push HRIM, helper D)

* `depth_ge`, `depth_le'`: the depth of the point `o + r e(ψ)` of a round hoop is `D/2 - r`, up to `1.1 √D`.
* `NearRun H o α s δ a N`: the run `(a, N)` of `H` spans the arc `[α - s/2, α + s/2]` seen from a point `o` near the centre, all errors at most `δ` (at the scale of the radius `R`).
* `exists_nearRun`: along a sequence of hoops there is such a run for every arc and every `δ > 0`, for large `n`, with the triangulation of the limit object.
* `NearRun.scaled`: a point of a band of the run, scaled to the unit disk, lies near `e α`; `NearRun.disk`: a scaled disk under `e α` lies in a band, away from the end radii.
* `exIn_compact`: the excess over a compact set of the limit is at most `(μ(K) + η) R` for large `n`.

Used: `Rim/Hull.lean` (push HFLAT), `Poly/Polar.lean`, `Poly/RoundOpt.lean` (push HPOLY), `Limit/Local.lean` (push HLIM; `exIn_compact` follows `LimData.exMeet_lt`), `Price/Coords.lean`
(push HPRICE).

Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

namespace ShortRun

namespace Fr

open Rim Price

noncomputable section

section Geometry

variable {A : Finset ℝ²} (H : RimData A)

theorem norm_smul_e {r : ℝ} (hr : 0 ≤ r) (ψ : ℝ) : ‖r • e ψ‖ = r := by
  rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg hr]

/-- The depth from below: the disk inside the hull. -/
theorem depth_ge (z : ℝ²) : H.D / 2 - 11 / 10 * √H.D - ‖z - H.o‖ ≤ depth A z := by
  refine le_depth H.frontier_nonempty ?_
  refine Set.Subset.trans ?_ H.round.inside
  refine (Metric.ball_subset_ball' ?_).trans Metric.ball_subset_closedBall
  rw [dist_eq_norm]
  exact le_of_eq (sub_add_cancel _ _)

/-- The depth from above: a point outside the hull on the same ray. -/
theorem depth_le' {z : ℝ²} (hz : z ∈ hull A) {r ψ : ℝ} (hr : 0 ≤ r) (h : z = H.o + r • e ψ) : depth A z ≤ H.D / 2 + 11 / 10 * √H.D - r := by
  have h0 : r ≤ H.D / 2 + 11 / 10 * √H.D := by
    have h1 := H.round.outer z hz
    rwa [h, dist_eq_norm, add_sub_cancel_left, norm_smul_e hr] at h1
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hr1 : 0 ≤ H.D / 2 + 11 / 10 * √H.D + η := by linarith
  have hw : H.o + (H.D / 2 + 11 / 10 * √H.D + η) • e ψ ∉ hull A := fun hw => by
    have h1 := H.round.outer _ hw
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul_e hr1] at h1
    change _ ≤ H.D / 2 + 11 / 10 * √H.D at h1
    linarith
  refine (depth_le hz hw).trans ?_
  rw [h, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- The run `(a, N)` spans the arc of length `s` round `α`, seen from `o`, up to `δ`. -/
structure NearRun (H : RimData A) (o : ℝ²) (α s δ : ℝ) (a : ℤ) (N : ℕ) : Prop where
  first : |H.φ a - (α - s / 2)| ≤ δ
  last : |H.φ (a + N) - (α + s / 2)| ≤ δ
  len : |(N : ℝ) - s * radius A| ≤ δ * radius A
  rad : 11 / 10 * √H.D ≤ δ * radius A
  dir : 33 / 10 / √√H.D ≤ δ
  cen : ‖H.o - o‖ ≤ δ * radius A

variable {H} {o : ℝ²} {α s δ : ℝ} {a : ℤ} {N : ℕ}

theorem radius_pos (H : RimData A) : 0 < radius A := by
  have := H.big
  rw [radius]
  linarith

theorem D_half (H : RimData A) : H.D / 2 = radius A := rfl

/-- **A point of a band, scaled to the unit disk.** -/
theorem NearRun.scaled (h : NearRun H o α s δ a N) {lo hi l₂ h₂ : ℝ} (h0 : 0 ≤ h₂) (hlo : l₂ * radius A ≤ lo) (hhi : hi ≤ h₂ * radius A) {z : ℝ²}
    (hz : z ∈ H.band a N lo hi) : dist ((radius A)⁻¹ • (z - o)) (e α) ≤ s / 2 + h₂ + 4 * δ ∧ ‖(radius A)⁻¹ • (z - o)‖ ≤ 1 + 2 * δ - l₂ := by
  have hR := radius_pos H
  obtain ⟨hzA, ⟨r, hr, ψ, hψ1, hψ2, hzr⟩, hd1, hd2⟩ := hz
  have k1 := depth_ge H z
  have k2 := depth_le' H hzA hr.le hzr
  rw [D_half] at k1 k2
  have k3 : ‖z - H.o‖ = r := by rw [hzr, add_sub_cancel_left, norm_smul_e hr.le]
  rw [k3] at k1
  have k4 := h.rad
  have f1 := abs_le.1 h.first
  have f2 := abs_le.1 h.last
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h.first
  obtain ⟨q, hq⟩ : ∃ q, q = (radius A)⁻¹ * r := ⟨_, rfl⟩
  have hqr : r = radius A * q := by rw [hq, mul_inv_cancel_left₀ hR.ne']
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q ≤ 1 + δ - l₂ := by
    refine le_of_mul_le_mul_left ?_ hR
    rw [← hqr]
    linarith
  have q2 : 1 - δ - h₂ ≤ q := by
    refine le_of_mul_le_mul_left ?_ hR
    rw [← hqr]
    linarith
  have q3 : q ≤ 1 + δ := by
    refine le_of_mul_le_mul_left ?_ hR
    rw [← hqr]
    linarith [depth_nonneg (A := A) z]
  have hc : ‖(radius A)⁻¹ • (H.o - o)‖ ≤ δ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_comm]
    exact h.cen
  have hy : (radius A)⁻¹ • (z - o) = (radius A)⁻¹ • (H.o - o) + q • e ψ := by
    rw [hzr, hq, mul_smul, ← smul_add]
    congr 1
    abel
  constructor
  · have e1 : (radius A)⁻¹ • (z - o) - e α = (radius A)⁻¹ • (H.o - o) + ((q - 1) • e ψ + (e ψ - e α)) := by
      rw [hy]
      module
    rw [dist_eq_norm, e1]
    have t1 := norm_add_le ((radius A)⁻¹ • (H.o - o)) ((q - 1) • e ψ + (e ψ - e α))
    have t2 := norm_add_le ((q - 1) • e ψ) (e ψ - e α)
    have t3 : ‖(q - 1) • e ψ‖ ≤ δ + h₂ := by
      rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have t4 : ‖e ψ - e α‖ ≤ s / 2 + δ := (dist_e_le ψ α).trans (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  · rw [hy]
    have t1 := norm_add_le ((radius A)⁻¹ • (H.o - o)) (q • e ψ)
    rw [norm_smul_e q0] at t1
    linarith

/-- The two end radii of a run, seen from a point under the middle of its arc. -/
theorem sin_low {x s δ u t : ℝ} (hs : s ≤ 1) (hδ : δ ≤ s / 100) (ht0 : 0 ≤ t) (ht : t ≤ s / 100) (hu : u ≤ 1 / 2) (h1 : s / 2 - δ ≤ x) (h2 : x ≤ s / 2 + δ) :
    s / 32 ≤ (1 - u) * Real.sin x - (t + δ) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hs0 : 0 ≤ s := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h3 := Real.mul_le_sin hx0 (by linarith)
  have h4 : 1 / 2 * x ≤ 2 / π * x := by
    refine mul_le_mul_of_nonneg_right ?_ hx0
    rw [le_div_iff₀ Real.pi_pos]
    linarith
  have h5 : 0 ≤ Real.sin x := by linarith
  have h6 : 1 / 2 * Real.sin x ≤ (1 - u) * Real.sin x := mul_le_mul_of_nonneg_right (by linarith) h5
  linarith

/-- **A disk under the middle of the arc lies in the strip of the run.** -/
theorem NearRun.disk (h : NearRun H o α s δ a N) (hs : s ≤ 1) (hδ : δ ≤ s / 100) {u t lo hi : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ s / 100) (hu : u ≤ 1 / 2)
    (hut : t + 2 * δ ≤ u) (hlo : lo ≤ (u - t - 2 * δ) * radius A) (hhi : (u + t + 2 * δ) * radius A ≤ hi) (hR10 : 10 ≤ s / 32 * radius A) {z : ℝ²}
    (hz : dist ((radius A)⁻¹ • (z - o)) ((1 - u) • e α) ≤ t) : z ∈ H.band a N lo hi ∩ H.ends a N := by
  have hR := radius_pos H
  have hpi := Real.pi_gt_three
  have f1 := abs_le.1 h.first
  have f2 := abs_le.1 h.last
  have k4 := h.rad
  -- `z - H.o = R ((1 - u) e α + w)`, `‖w‖ ≤ t + δ`
  obtain ⟨w, hw⟩ : ∃ w, w = ((radius A)⁻¹ • (z - o) - (1 - u) • e α) + (radius A)⁻¹ • (o - H.o) := ⟨_, rfl⟩
  have hwn : ‖w‖ ≤ t + δ := by
    rw [hw]
    refine (norm_add_le _ _).trans (add_le_add (by rwa [← dist_eq_norm]) ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_comm, norm_sub_rev]
    exact h.cen
  have hzw : z - H.o = radius A • ((1 - u) • e α + w) := by
    have e1 : (1 - u) • e α + w = (radius A)⁻¹ • (z - H.o) := by
      rw [hw, show z - H.o = (z - o) + (o - H.o) by abel, smul_add]
      abel
    rw [e1, smul_inv_smul₀ hR.ne']
  have hcr : ∀ v : ℝ², ‖v‖ = 1 → |cross v w| ≤ t + δ := fun v hv => by
    have := abs_cross_le v w
    rw [hv, one_mul] at this
    exact this.trans hwn
  -- the two radii
  have c1 : 10 ≤ cross (e (H.φ a)) (z - H.o) := by
    rw [hzw, cross_smul_right, cross_add_right, cross_smul_right, cross_e_e]
    have s1 := sin_low (x := α - H.φ a) hs hδ ht0 ht hu (by linarith) (by linarith)
    have s2 := (abs_le.1 (hcr _ (norm_e (H.φ a)))).1
    refine hR10.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hR.le
  have c2 : 10 ≤ cross (z - H.o) (e (H.φ (a + N))) := by
    rw [hzw, cross_smul_left, cross_add_left, cross_smul_left, cross_e_e]
    have s1 := sin_low (x := H.φ (a + N) - α) hs hδ ht0 ht hu (by linarith) (by linarith)
    have s2 := (abs_le.1 (hcr _ (norm_e (H.φ (a + N))))).2
    rw [cross_swap] at s2
    refine hR10.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hR.le
  have hs0 : 0 ≤ s := by linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h.first
  have hs1 : 0 < s := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0] at hR10
      norm_num at hR10
    · exact h0
  have hsec : z ∈ sector H.o (H.φ a) (H.φ (a + N)) := mem_sector (by linarith) (by linarith) (by linarith) (by linarith)
  -- the radius
  have n1 : ‖z - H.o‖ ≤ radius A * (1 - u + t + δ) := by
    rw [hzw, norm_smul, Real.norm_of_nonneg hR.le]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    have := norm_add_le ((1 - u) • e α) w
    rw [norm_smul_e (by linarith)] at this
    linarith
  have n2 : radius A * (1 - u - t - δ) ≤ ‖z - H.o‖ := by
    rw [hzw, norm_smul, Real.norm_of_nonneg hR.le]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    have := norm_sub_le ((1 - u) • e α + w) w
    rw [add_sub_cancel_right, norm_smul_e (by linarith)] at this
    linarith
  have hzA : z ∈ hull A := by
    refine H.round.inside ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    change _ ≤ H.D / 2 - 11 / 10 * √H.D
    rw [D_half]
    have := mul_nonneg hR.le (show 0 ≤ u - t - 2 * δ by linarith)
    linarith
  obtain ⟨r, hr, ψ, -, -, hzr⟩ := id hsec
  have k1 := depth_ge H z
  have k2 := depth_le' H hzA hr.le hzr
  have k3 : ‖z - H.o‖ = r := by rw [hzr, add_sub_cancel_left, norm_smul_e hr.le]
  rw [← k3] at k2
  rw [D_half] at k1 k2
  exact ⟨⟨hzA, hsec, by linarith, by linarith⟩, le_infDist_ray (H.c_polar a) (c1.trans (le_abs_self _)),
    le_infDist_ray (H.c_polar (a + N)) (by rw [cross_swap, abs_neg]; exact c2.trans (le_abs_self _))⟩

/-- The directions of the sides of the run. -/
theorem NearRun.side_dir (h : NearRun H o α s δ a N) {j : ℤ} (h1 : a ≤ j) (h2 : j < a + N) : |H.α j - (α + π / 2)| ≤ s / 2 + 2 * δ := by
  have f1 := abs_le.1 h.first
  have f2 := abs_le.1 h.last
  have f3 := h.dir
  have m1 := H.φ_mono.monotone h1
  have m2 := H.φ_mono.monotone h2.le
  have n1 := abs_le.1 (H.polar.near j)
  change -(33 / 10 / √√H.D) ≤ _ ∧ _ ≤ 33 / 10 / √√H.D at n1
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Geometry

/-- Two disks, one in the other: their centres are close. -/
theorem centre_dist {x y : ℝ²} {r r' : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall x r ⊆ Metric.closedBall y r') : ‖y - x‖ ≤ r' - r := by
  obtain ⟨u, hu, hxy⟩ : ∃ u : ℝ², ‖u‖ = 1 ∧ x - y = ‖x - y‖ • u := by
    by_cases h0 : x - y = 0
    · exact ⟨e 0, norm_e 0, by simp [h0]⟩
    · have h1 : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 h0
      exact ⟨‖x - y‖⁻¹ • (x - y), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1], by rw [smul_inv_smul₀ h1]⟩
  have h1 : x + r • u ∈ Metric.closedBall y r' := h (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr])
  have h2 : x + r • u - y = (‖x - y‖ + r) • u := by
    rw [add_smul, ← hxy]
    abel
  rw [Metric.mem_closedBall, dist_eq_norm, h2, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)] at h1
  rw [norm_sub_rev]
  linarith

/-- **There is a run over every arc**, in the hoops of a sequence, for large `n`. -/
theorem exists_nearRun {A : ℕ → Finset ℝ²} (hA : HoopSeq A) (L : HoopLimit A) (α : ℝ) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ H : RimData (A n), H.tri = L.tri n ∧ ∃ (a : ℤ) (N : ℕ), NearRun H (L.o n) α s δ a N := by
  have hsq := Real.tendsto_sqrt_atTop.comp hA.diam
  have hsq2 := Real.tendsto_sqrt_atTop.comp hsq
  have hδ1 : 0 < min (δ / 2) 1 := by positivity
  filter_upwards [hA.diam.eventually_ge_atTop 400, L.round _ hδ1, hsq.eventually_ge_atTop (22 / 5 / δ), hsq.eventually_ge_atTop (36 * s / δ),
    hsq2.eventually_ge_atTop (33 / 10 / δ), hA.diam.eventually_ge_atTop (16 / δ)] with n h1 h2 h3 h4 h5 h6
  obtain ⟨k, v, hv⟩ := isBareHoop_iff.1 (hA.bare n)
  obtain ⟨β, hβ⟩ := hv.exists_angles
  obtain ⟨c, hc⟩ := hv.exists_roundAt_opt (hA.opt n).1 h1
  obtain ⟨φ, hφ⟩ := hc.exists_polar hv hβ h1
  let H : RimData (A n) := ⟨k, v, β, c, φ, L.tri n, hv, hβ, hc, hφ, h1, L.del n, (hA.limData L).adm n⟩
  refine ⟨H, rfl, ?_⟩
  simp only [Function.comp_apply] at h3 h4 h5
  change 22 / 5 / δ ≤ √H.D at h3
  change 36 * s / δ ≤ √H.D at h4
  change 33 / 10 / δ ≤ √√H.D at h5
  change 16 / δ ≤ H.D at h6
  have hD : 400 ≤ H.D := h1
  obtain ⟨q1, q2⟩ := sqrt_facts hD
  have hD0 : 0 < H.D := by linarith
  have hq0 : 0 < √H.D := by linarith
  have hqq : 0 < √√H.D := Real.sqrt_pos.2 hq0
  have hR : 0 < radius (A n) := radius_pos H
  have hRD : H.D = 2 * radius (A n) := by rw [← D_half H]; ring
  rw [div_le_iff₀ hδ] at h3 h4 h5 h6
  -- the first corner and the number of sides
  obtain ⟨a, ha1, ha2⟩ := exists_first H.φ_mono H.polar.period (α - s / 2)
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊s * radius (A n)⌋₊ := ⟨_, rfl⟩
  have N1 : (N : ℝ) ≤ s * radius (A n) := by rw [hN]; exact Nat.floor_le (by positivity)
  have N2 : s * radius (A n) < N + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  have rad : 11 / 10 * √H.D ≤ δ / 2 * radius (A n) := by
    have := mul_le_mul_of_nonneg_right h3 hq0.le
    have e1 : √H.D * δ * √H.D = δ * H.D := by rw [mul_right_comm, ← sq, q2, mul_comm]
    have e3 : δ * H.D = 2 * (δ * radius (A n)) := by rw [hRD]; ring
    linarith
  -- one step
  have st := (abs_le.1 (H.φ_sub_le (a - 1) 1)).2
  rw [Nat.cast_one, Nat.cast_one, sub_add_cancel, mul_one] at st
  have h9 : 9 / √H.D ≤ 1 := (div_le_one hq0).2 (by linarith)
  have h8 : 2 / H.D ≤ δ / 8 := by
    rw [div_le_iff₀ hD0]
    linarith
  have st2 : 2 / H.D * (9 / √H.D) ≤ δ / 8 * 1 := mul_le_mul h8 h9 (by positivity) (by positivity)
  -- `N` steps
  have sN := abs_le.1 (H.φ_sub_le a N)
  have e2 : 2 * (N : ℝ) / H.D ≤ s := by
    rw [div_le_iff₀ hD0, hRD]
    linarith
  have e3 : s - δ / 8 ≤ 2 * (N : ℝ) / H.D := by
    have e4 : s ≤ 2 * (N : ℝ) / H.D + 2 / H.D := by
      rw [← add_div, le_div_iff₀ hD0, hRD]
      linarith
    linarith
  have e5 : 2 * (N : ℝ) / H.D * (9 / √H.D) ≤ δ / 4 := by
    refine (mul_le_mul_of_nonneg_right e2 (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hq0]
    linarith
  refine ⟨a, N, ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [sN.1], by linarith [sN.2]⟩, abs_le.2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [hRD] at h6
    have : 1 ≤ δ * radius (A n) := by linarith
    linarith
  · have : 0 ≤ δ * radius (A n) := by positivity
    linarith
  · have : 0 ≤ δ * radius (A n) := by positivity
    linarith
  · rw [div_le_iff₀ hqq]
    linarith
  · have h7 : Metric.closedBall (L.o n) ((1 - min (δ / 2) 1) * radius (A n)) ⊆ Metric.closedBall H.o (radius (A n) + 11 / 10 * √H.D) := fun x hx =>
      Metric.mem_closedBall.2 (H.round.outer x (h2.1 hx))
    have h10 := centre_dist (mul_nonneg (sub_nonneg.2 (min_le_right _ _)) hR.le) h7
    have h11 := mul_le_mul_of_nonneg_right (min_le_left (δ / 2) 1) hR.le
    linarith

/-- **The excess over a compact set of the limit.** -/
theorem exIn_compact {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ] (h : Limit.LimData A o tri μ)
    {K : Set ℝ²} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ U : Set ℝ², (∀ z ∈ U, (radius (A n))⁻¹ • (z - o n) ∈ K) → exIn (tri n) U ≤ (μ.real K + η) * radius (A n) := by
  classical
  obtain ⟨V, hKV, hVo, hV⟩ := hK.exists_isOpen_lt_add (μ := μ) (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨f, f1, f0, fc, f01⟩ := exists_continuous_one_zero_of_isCompact hK hVo.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hKV)
  have hV2 : μ.real V < μ.real K + η := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hη.le, ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).2 hV
  have hint : ∫ x, f x ∂μ < μ.real K + η := by
    refine lt_of_le_of_lt ?_ hV2
    rw [← integral_indicator_one hVo.measurableSet]
    refine integral_mono (f.continuous.integrable_of_hasCompactSupport fc) ((integrable_const (1 : ℝ)).indicator hVo.measurableSet) fun x => ?_
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      exact (f01 x).2
    · rw [Set.indicator_of_notMem hx, f0 hx]
      rfl
  filter_upwards [(h.weak f f.continuous fc).eventually_lt_const hint, h.top.eventually_gt_atTop 0] with n h1 hR U hU
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h1
  refine le_trans ?_ h1.le
  rw [exIn, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  have hex := (h.adm n T hT).exF_nonneg
  split_ifs with hm
  · rw [f1 (hU _ hm), Pi.one_apply, mul_one]
  · exact mul_nonneg hex (f01 _).1

end

end Fr

end ShortRun

end E99Hoop
