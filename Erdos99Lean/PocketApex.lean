module

public import Erdos99Lean.PocketTriangle

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC2: `BAYS:B3(d)` without type B's bound (the two diametral chords meet at the apex)

Workspace file `data/erdos-99/lean/Erdos99Lean/PocketApex.lean` (Lean push LC2, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The meeting of two diameters is H. Hopf and E. Pannwitz's classical fact (1934); the proof here is ours, by coordinates
along one diameter: the other diameter's ends project into it (a point within `D` of both ends of a segment of length
`D`), and two points strictly on one side of it, both within `D` of its ends, are less than `D` apart. The write-up
(`g3/BAYS.md` §B3, proof of (d)) proves it by convex position instead. The nearest Lean we hold is the Factory's
`no_separated_diameters` (`SkeletonChain/SkeletonEHyp.lean`, line 927, OUTSIDE): two diametral pairs are not strictly
separated by a line, the same hypotheses as `segments_meet`, a weaker conclusion (disjoint segments would be strictly
separated); their log E-27 lists the segment form, their Lemma 3.1, as not formalised. It is not used here. This file
uses the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0, vendored unchanged in
`data/erdos-99/lean/vendor/factory/`) for `Erdos99.dist_sq_coord` (the squared distance in coordinates),
`Erdos99.det2` and `E99.Skeleton.inner_eq_coord`, and through the earlier files it imports; this push's
`IsLexMinimalOptimum.b3a` (`PocketTriangle.lean`, `BAYS:B3(a)`). What is ours: the statements below and the proofs. The
pocket slice is also the Factory's E-30 (OUTSIDE; credited in `BAYS.md`).

## Rows proposed (the registry holds the reviewed verdict)

* `BAYS:B3(d)`, all but type B's bound: `IsLexMinimalOptimum.b3d`. In the setting of `BAYS:B3(a)`, the segments
  `[t_i, w⁻]` and `[t_{i+1}, w⁺]` meet at a point `z`, the only common point of the lines `L⁻` and `L⁺` (the apex of `Δ_i`;
  the lines are not parallel); type A (`w⁻ = w⁺`): `z = w⁻`; type B (`w⁻ ≠ w⁺`): `z` is interior to both segments.
  **Not stated: type B's bound `|z_i − o| ≤ ρ/sin(ψ_i*/2)`**, which needs the centre `o` and `ρ` (`BAYS:B3(b)`,
  `FAMILIES:S0`); it is left to Lean push LC3, which brings `o` and `R*` (the brief's second option).
* `segments_meet`: two diameters of a planar set meet, for any four points `a, b, c, d` with `|ab| = |cd| = L` and the
  four cross distances at most `L` (the write-up's classical step; the registry's `CAPS:Hopf–Pannwitz` is NOT REVIEWED,
  so no status is proposed for that row).

## Words

* `D = diam A`; the setting and `θ^±`, `w^±`, `H^±` are `PocketTriangle.lean`'s. A line through `p` in the direction
  `u ≠ 0` is the set `{y : det2(u, y − p) = 0}`.

Exists: the common point `z` of the two segments: `segments_meet` (Hopf and Pannwitz).
Exists: the partners `w⁻`, `w⁺`: hypotheses (the first clause of `IsLargestPartnerAngle`, as in `PocketTriangle.lean`).

Named hypotheses (`lean/WORKING_RULES.md` rule 14): none; every input is in Lean.

## Theorems, in plain words

* `same_side_aux`, `same_side_false`: in coordinates along a segment of length `M` from `(0, 0)` to `(M, 0)`, two points
  within `M` of both ends, strictly on one side of it, are not `M` apart.
* `coord_bounds`: a point within `M` of both `(0, 0)` and `(M, 0)` has its first coordinate in `[0, M]`.
* `exists_root_of_mul_nonpos`: if `s t ≤ 0`, some `l ∈ [0, 1]` has `(1 − l) s + l t = 0`.
* `det2_eq_zero_of_mem_segment`: a point of the segment `[x, y]` lies on the line through `x` and `y`.
* `dist_lt_of_mem_openSegment`: a point strictly between two distinct points within `D` of `p` is less than `D` from `p`.
* `segments_meet`: **two diameters meet** (Hopf and Pannwitz).
* `IsLexMinimalOptimum.b3d`: **`BAYS:B3(d)`, all but type B's bound.**

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Two points on one side of a diameter -/

/-- Two points `(x₁, y₁)`, `(x₂, y₂)` with `x₁ ≤ x₂`, `y₁, y₂ > 0`, the first within `M` of `(M, 0)` and the second within
`M` of `(0, 0)`, are not `M` apart. -/
theorem same_side_aux {x1 y1 x2 y2 M : ℝ} (hM : 0 < M) (h2 : (x1 - M) ^ 2 + y1 ^ 2 ≤ M ^ 2)
    (h3 : x2 ^ 2 + y2 ^ 2 ≤ M ^ 2) (hcd : (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = M ^ 2)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hx : x1 ≤ x2) : False := by
  have hx1 : 0 ≤ x1 := by
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hM h, sq_nonneg x1, sq_nonneg y1]
  have hx2 : x2 ≤ M := by
    by_contra h
    push Not at h
    nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < x2 + M), sq_nonneg y2]
  rcases le_total y1 y2 with h | h
  · nlinarith [mul_pos hy1 (by linarith : 0 < 2 * y2 - y1), mul_nonneg hx1 (by linarith : 0 ≤ 2 * x2 - x1)]
  · nlinarith [mul_pos hy2 (by linarith : 0 < 2 * y1 - y2),
      mul_nonneg (by linarith : 0 ≤ M - x2) (by linarith : 0 ≤ x2 - x1 + (M - x1))]

/-- Two points within `M` of both `(0, 0)` and `(M, 0)`, strictly on one side of the line through them (`y₁ y₂ > 0`), are
not `M` apart. -/
theorem same_side_false {x1 y1 x2 y2 M : ℝ} (hM : 0 < M)
    (h1 : x1 ^ 2 + y1 ^ 2 ≤ M ^ 2) (h2 : (x1 - M) ^ 2 + y1 ^ 2 ≤ M ^ 2)
    (h3 : x2 ^ 2 + y2 ^ 2 ≤ M ^ 2) (h4 : (x2 - M) ^ 2 + y2 ^ 2 ≤ M ^ 2)
    (hcd : (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = M ^ 2) (hy : 0 < y1 * y2) : False := by
  have key : ∀ u1 u2 : ℝ, x1 ^ 2 + u1 ^ 2 ≤ M ^ 2 → (x1 - M) ^ 2 + u1 ^ 2 ≤ M ^ 2 →
      x2 ^ 2 + u2 ^ 2 ≤ M ^ 2 → (x2 - M) ^ 2 + u2 ^ 2 ≤ M ^ 2 →
      (x2 - x1) ^ 2 + (u2 - u1) ^ 2 = M ^ 2 → 0 < u1 → 0 < u2 → False := by
    intro u1 u2 k1 k2 k3 k4 kcd hu1 hu2
    rcases le_total x1 x2 with hx | hx
    · exact same_side_aux hM k2 k3 kcd hu1 hu2 hx
    · exact same_side_aux hM k4 k1 (by rw [← kcd]; ring) hu2 hu1 hx
  rcases lt_trichotomy y1 0 with h | h | h
  · have hy2 : y2 < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonpos_iff.2 (Or.inr ⟨h.le, hc⟩)]
    exact key (-y1) (-y2) (by rw [neg_sq]; exact h1) (by rw [neg_sq]; exact h2) (by rw [neg_sq]; exact h3)
      (by rw [neg_sq]; exact h4) (by rw [← hcd]; ring) (by linarith) (by linarith)
  · rw [h, zero_mul] at hy
    exact lt_irrefl 0 hy
  · have hy2 : 0 < y2 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonpos_iff.2 (Or.inl ⟨h.le, hc⟩)]
    exact key y1 y2 h1 h2 h3 h4 hcd h hy2

/-- A point within `M` of both `(0, 0)` and `(M, 0)` has its first coordinate in `[0, M]`. -/
theorem coord_bounds {x y M : ℝ} (hM : 0 < M) (h1 : x ^ 2 + y ^ 2 ≤ M ^ 2) (h2 : (x - M) ^ 2 + y ^ 2 ≤ M ^ 2) :
    0 ≤ x ∧ x ≤ M := by
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hM h, sq_nonneg x, sq_nonneg y]
  · by_contra h
    push Not at h
    nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < x + M), sq_nonneg y]

/-- If `s t ≤ 0`, some `l ∈ [0, 1]` has `(1 − l) s + l t = 0`. -/
theorem exists_root_of_mul_nonpos {s t : ℝ} (h : s * t ≤ 0) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ (1 - l) * s + l * t = 0 := by
  by_cases hst : s = t
  · subst hst
    have hs : s = 0 := by nlinarith [sq_nonneg s]
    exact ⟨0, le_refl 0, zero_le_one, by rw [hs]; ring⟩
  · have hne : s - t ≠ 0 := sub_ne_zero.2 hst
    have hpos : 0 < (s - t) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have hl : (s * s - s * t) / (s - t) ^ 2 * (s - t) ^ 2 = s * s - s * t := div_mul_cancel₀ _ hpos.ne'
    refine ⟨(s * s - s * t) / (s - t) ^ 2, div_nonneg (by nlinarith) hpos.le, (div_le_one hpos).2 (by nlinarith), ?_⟩
    have h0 : ((1 - (s * s - s * t) / (s - t) ^ 2) * s + (s * s - s * t) / (s - t) ^ 2 * t) * (s - t) ^ 2 = 0 := by
      linear_combination (t - s) * hl
    exact (mul_eq_zero.1 h0).resolve_right hpos.ne'

/-- A point of the segment `[x, y]` lies on the line through `x` and `y`. -/
theorem det2_eq_zero_of_mem_segment {x y z : ℝ²} (hz : z ∈ segment ℝ x y) :
    Erdos99.det2 (y - x) (z - x) = 0 := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hz
  obtain rfl : s = 1 - t := by linarith
  simp only [det2_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A point strictly between two distinct points within `D` of `p` is less than `D` from `p`. -/
theorem dist_lt_of_mem_openSegment {p x y q : ℝ²} {D : ℝ} (hx : dist p x ≤ D) (hy : dist p y ≤ D)
    (hxy : x ≠ y) (hq : q ∈ openSegment ℝ x y) : dist p q < D := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  obtain rfl : t = 1 - s := by linarith
  have hD : 0 ≤ D := le_trans dist_nonneg hx
  have key : dist p (s • x + (1 - s) • y) ^ 2 =
      s * dist p x ^ 2 + (1 - s) * dist p y ^ 2 - s * (1 - s) * dist x y ^ 2 := by
    rw [Erdos99.dist_sq_coord, Erdos99.dist_sq_coord, Erdos99.dist_sq_coord, Erdos99.dist_sq_coord]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hx2 : dist p x ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
  have hy2 : dist p y ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hy 2
  have hxy2 : 0 < dist x y ^ 2 := pow_pos (dist_pos.2 hxy) 2
  have h1 := mul_le_mul_of_nonneg_left hx2 hs.le
  have h2 := mul_le_mul_of_nonneg_left hy2 ht.le
  have h3 := mul_pos (mul_pos hs ht) hxy2
  have hlt : dist p (s • x + (1 - s) • y) ^ 2 < D ^ 2 := by
    rw [key]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hD hlt

/- ### Hopf and Pannwitz: two diameters meet -/

/-- **Two diameters meet** (H. Hopf and E. Pannwitz). If `|ab| = |cd| = L > 0` and the four distances `|ac|`, `|ad|`,
`|bc|`, `|bd|` are at most `L`, the segments `[a, b]` and `[c, d]` have a common point. -/
theorem segments_meet {a b c d : ℝ²} {L : ℝ} (hL : 0 < L) (hab : dist a b = L) (hcd : dist c d = L)
    (hac : dist a c ≤ L) (had : dist a d ≤ L) (hbc : dist b c ≤ L) (hbd : dist b d ≤ L) :
    ∃ z, z ∈ segment ℝ a b ∧ z ∈ segment ℝ c d := by
  -- coordinates along `e = b − a`, scaled by `L`
  obtain ⟨X, hX⟩ : ∃ X : ℝ² → ℝ, ∀ x, X x = Erdos99.det2 (x - a) (rot90 (b - a)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ² → ℝ, ∀ x, Y x = Erdos99.det2 (b - a) (x - a) := ⟨_, fun _ => rfl⟩
  have hLL : L ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    rw [← hab, Erdos99.dist_sq_coord]
  have I1 : ∀ x, X x ^ 2 + Y x ^ 2 = L ^ 2 * dist a x ^ 2 := by
    intro x
    rw [hX, hY, hLL, Erdos99.dist_sq_coord]
    simp only [det2_eq, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]
    ring
  have I2 : ∀ x, (X x - L ^ 2) ^ 2 + Y x ^ 2 = L ^ 2 * dist b x ^ 2 := by
    intro x
    rw [hX, hY, hLL, Erdos99.dist_sq_coord]
    simp only [det2_eq, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]
    ring
  have I3 : (X d - X c) ^ 2 + (Y d - Y c) ^ 2 = L ^ 2 * dist c d ^ 2 := by
    rw [hX, hX, hY, hY, hLL, Erdos99.dist_sq_coord]
    simp only [det2_eq, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]
    ring
  have hle : ∀ p q : ℝ², dist p q ≤ L → L ^ 2 * dist p q ^ 2 ≤ (L ^ 2) ^ 2 := by
    intro p q hpq
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hpq 2) (sq_nonneg L)
    rw [show (L ^ 2) ^ 2 = L ^ 2 * L ^ 2 by ring]
    exact h
  have hM : 0 < L ^ 2 := pow_pos hL 2
  have c1 : X c ^ 2 + Y c ^ 2 ≤ (L ^ 2) ^ 2 := by rw [I1]; exact hle a c hac
  have c2 : (X c - L ^ 2) ^ 2 + Y c ^ 2 ≤ (L ^ 2) ^ 2 := by rw [I2]; exact hle b c hbc
  have d1 : X d ^ 2 + Y d ^ 2 ≤ (L ^ 2) ^ 2 := by rw [I1]; exact hle a d had
  have d2 : (X d - L ^ 2) ^ 2 + Y d ^ 2 ≤ (L ^ 2) ^ 2 := by rw [I2]; exact hle b d hbd
  have cd : (X d - X c) ^ 2 + (Y d - Y c) ^ 2 = (L ^ 2) ^ 2 := by rw [I3, hcd]; ring
  rcases le_or_gt (Y c * Y d) 0 with hsign | hsign
  · -- the segment `[c, d]` crosses the line `a b`, at a point of `[a, b]`
    obtain ⟨l, hl0, hl1, hl⟩ := exists_root_of_mul_nonpos hsign
    obtain ⟨hXc0, hXc1⟩ := coord_bounds hM c1 c2
    obtain ⟨hXd0, hXd1⟩ := coord_bounds hM d1 d2
    obtain ⟨z, hz⟩ : ∃ z : ℝ², z = (1 - l) • c + l • d := ⟨_, rfl⟩
    have hYz : Y z = (1 - l) * Y c + l * Y d := by
      rw [hY, hY, hY, hz]
      simp only [det2_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hXz : X z = (1 - l) * X c + l * X d := by
      rw [hX, hX, hX, hz]
      simp only [det2_eq, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have hXz0 : 0 ≤ X z := by
      rw [hXz]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hl1) hXc0) (mul_nonneg hl0 hXd0)
    have hXz1 : X z ≤ L ^ 2 := by
      rw [hXz]
      have k1 := mul_le_mul_of_nonneg_left hXc1 (sub_nonneg.2 hl1)
      have k2 := mul_le_mul_of_nonneg_left hXd1 hl0
      have k3 : (1 - l) * L ^ 2 + l * L ^ 2 = L ^ 2 := by ring
      linarith
    -- `L² (z − a) = X z (b − a)` (Cramer, as `Y z = 0`)
    have hJ : Erdos99.det2 (b - a) (rot90 (b - a)) = L ^ 2 := by
      rw [hLL, det2_eq, rot90_apply_zero, rot90_apply_one]
      simp only [PiLp.sub_apply]
      ring
    have hcr := det2_cramer (b - a) (rot90 (b - a)) (z - a)
    have hXz' : Erdos99.det2 (z - a) (rot90 (b - a)) = X z := (hX z).symm
    have hYz' : Erdos99.det2 (b - a) (z - a) = Y z := (hY z).symm
    rw [hJ, hXz', hYz', hYz, hl, zero_smul, add_zero] at hcr
    have hza : z - a = (X z / L ^ 2) • (b - a) := by
      rw [← inv_smul_smul₀ hM.ne' (z - a), hcr, smul_smul, div_eq_inv_mul]
    refine ⟨z, ⟨1 - X z / L ^ 2, X z / L ^ 2, ?_, div_nonneg hXz0 hM.le, by ring, ?_⟩,
      ⟨1 - l, l, by linarith, hl0, by ring, hz.symm⟩⟩
    · rw [sub_nonneg, div_le_one hM]
      exact hXz1
    · have e3 : (1 - X z / L ^ 2) • a + (X z / L ^ 2) • b = a + (X z / L ^ 2) • (b - a) := by module
      rw [e3, ← hza]
      abel
  · -- `c`, `d` strictly on one side of the line `a b`: impossible
    exact (same_side_false hM c1 c2 d1 d2 cd hsign).elim

/- ### `BAYS:B3(d)` -/

/-- **`BAYS:B3(d)`, all but type B's bound.** In the setting of `BAYS:B3(a)` (`IsLexMinimalOptimum.b3a`): the segments
`[v, w⁻]` and `[w, w⁺]` meet at a point `z`; `z` is the only common point of the lines `L⁻ = line(v, w⁻)` and
`L⁺ = line(w, w⁺)` (the apex of `Δ`), which are not parallel; if `w⁻ = w⁺` (type A) then `z = w⁻`; if `w⁻ ≠ w⁺`
(type B), `z` is interior to both segments. -/
theorem IsLexMinimalOptimum.b3d {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : ℝ²} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set ℝ²)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set ℝ²)) (hθwp : ∠ v w wp = θp) :
    ∃ z, z ∈ segment ℝ v wm ∧ z ∈ segment ℝ w wp ∧
      Erdos99.det2 (wm - v) (wp - w) ≠ 0 ∧
      (∀ y, Erdos99.det2 (wm - v) (y - v) = 0 → Erdos99.det2 (wp - w) (y - w) = 0 → y = z) ∧
      (wm = wp → z = wm) ∧
      (wm ≠ wp → z ∈ openSegment ℝ v wm ∧ z ∈ openSegment ℝ w wp) := by
  obtain ⟨⟨hθm0, hθm1⟩, ⟨hθp0, hθp1⟩, -, hHm, hHp, -⟩ :=
    h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hmin : IsMinimalOptimum n A := h.1
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le zero_lt_one (one_le_diam A hmin.1.2.1)
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hdl : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ Metric.diam (A : Set ℝ²) := fun p hp q hq => dist_le_diam A p q hp hq
  obtain ⟨z, hz1, hz2⟩ := segments_meet hD hvwm hwwp (hdl v hvA w hwA) (hdl v hvA wp hwp) (hdl wm hwm w hwA)
    (hdl wm hwm wp hwp)
  -- the lines are not parallel
  have hang : ∀ a b x : ℝ², ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro a b x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have hsC := (h.isCcwHullSide_core_iff_edgeT v w).2 hs
  have hwmC : wm ∈ core A :=
    diamPoints_subset_core n A h ((mem_diamPoints A wm).2 ⟨hwm, v, hvA, by rw [dist_comm]; exact hvwm⟩)
  have hwpC : wp ∈ core A :=
    diamPoints_subset_core n A h ((mem_diamPoints A wp).2 ⟨hwp, w, hwA, by rw [dist_comm]; exact hwwp⟩)
  have hwm_side : 0 ≤ 1 * Erdos99.det2 (w - v) (wm - v) := by
    rw [one_mul]
    exact hsC.2.2.2 wm hwmC
  have hwp_side : 0 ≤ -1 * Erdos99.det2 (v - w) (wp - w) := by
    have e : -1 * Erdos99.det2 (v - w) (wp - w) = Erdos99.det2 (w - v) (wp - v) := by
      simp only [det2_eq, PiLp.sub_apply]
      ring
    rw [e]
    exact hsC.2.2.2 wp hwpC
  have hcm := (cos_sin_of_det2 (Or.inl rfl) hwm_side).1
  have hcp := (cos_sin_of_det2 (Or.inr rfl) hwp_side).1
  rw [← hang, hθwm] at hcm
  rw [← hang, hθwp] at hcp
  have hcosm : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθm1⟩
  have hcosp : 0 < Real.cos θp := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθp1⟩
  have hwmv : wm ≠ v := by
    intro e
    rw [e, dist_self] at hvwm
    linarith
  have hwpw : wp ≠ w := by
    intro e
    rw [e, dist_self] at hwwp
    linarith
  have hvw : v ≠ w := hs.2.2.1
  have hue : 0 < inner ℝ (wm - v) (w - v) := by
    rw [hcm]
    exact mul_pos (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hwmv)) (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hvw))))
      hcosm
  have hpe : inner ℝ (wp - w) (w - v) < 0 := by
    have e : inner ℝ (wp - w) (w - v) = -inner ℝ (wp - w) (v - w) := by
      rw [← inner_neg_right, neg_sub]
    rw [e, hcp]
    have := mul_pos (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hwpw)) (norm_pos_iff.2 (sub_ne_zero.2 hvw))) hcosp
    linarith
  have hnp : Erdos99.det2 (wm - v) (wp - w) ≠ 0 := by
    intro h0
    have key : Erdos99.det2 (wm - v) (w - v) * inner ℝ (wp - w) (w - v) -
        Erdos99.det2 (wp - w) (w - v) * inner ℝ (wm - v) (w - v) =
        Erdos99.det2 (wm - v) (wp - w) * inner ℝ (w - v) (w - v) := by
      simp only [det2_eq, E99.Skeleton.inner_eq_coord]
      ring
    rw [h0, zero_mul] at key
    have e : Erdos99.det2 (wp - w) (w - v) = -Erdos99.det2 (wp - w) (v - w) := by
      simp only [det2_eq, PiLp.sub_apply]
      ring
    rw [e] at key
    have k1 := mul_pos_of_neg_of_neg hHm hpe
    have k2 := mul_pos hHp hue
    nlinarith [k1, k2]
  -- `z` is the only common point of the two lines
  have hzm := det2_eq_zero_of_mem_segment hz1
  have hzp := det2_eq_zero_of_mem_segment hz2
  have huniq : ∀ y, Erdos99.det2 (wm - v) (y - v) = 0 → Erdos99.det2 (wp - w) (y - w) = 0 → y = z := by
    intro y hy1 hy2
    have e1 : Erdos99.det2 (wm - v) (y - z) = 0 := by
      have : Erdos99.det2 (wm - v) (y - z) = Erdos99.det2 (wm - v) (y - v) - Erdos99.det2 (wm - v) (z - v) := by
        simp only [det2_eq, PiLp.sub_apply]
        ring
      rw [this, hy1, hzm, sub_zero]
    have e2 : Erdos99.det2 (y - z) (wp - w) = 0 := by
      have : Erdos99.det2 (y - z) (wp - w) =
          -(Erdos99.det2 (wp - w) (y - w) - Erdos99.det2 (wp - w) (z - w)) := by
        simp only [det2_eq, PiLp.sub_apply]
        ring
      rw [this, hy2, hzp, sub_zero, neg_zero]
    have hcr := det2_cramer (wm - v) (wp - w) (y - z)
    rw [e1, e2, zero_smul, zero_smul, add_zero] at hcr
    exact sub_eq_zero.1 ((smul_eq_zero.1 hcr).resolve_left hnp)
  refine ⟨z, hz1, hz2, hnp, huniq, ?_, ?_⟩
  · -- type A
    intro hmp
    refine (huniq wm ?_ ?_).symm
    · simp only [det2_eq, PiLp.sub_apply]
      ring
    · rw [← hmp]
      simp only [det2_eq, PiLp.sub_apply]
      ring
  · -- type B
    intro hmp
    have hzv : z ≠ v := by
      intro e
      rw [e] at hzp
      linarith
    have hzw : z ≠ w := by
      intro e
      rw [e] at hzm
      linarith
    have hzwm : z ≠ wm := by
      intro e
      rw [e] at hz2
      have hwmw : wm ≠ w := fun e' => hzw (e.trans e')
      have ho := mem_openSegment_of_ne_left_right (Ne.symm hwmw) hmp.symm hz2
      have := dist_lt_of_mem_openSegment (hdl v hvA w hwA) (hdl v hvA wp hwp) (Ne.symm hwpw) ho
      linarith
    have hzwp : z ≠ wp := by
      intro e
      rw [e] at hz1
      have hwpv : wp ≠ v := fun e' => hzv (e.trans e')
      have ho := mem_openSegment_of_ne_left_right (Ne.symm hwpv) (Ne.symm hmp).symm hz1
      have := dist_lt_of_mem_openSegment (by rw [dist_comm]; exact hdl v hvA w hwA) (hdl w hwA wm hwm)
        hwmv.symm ho
      linarith
    exact ⟨mem_openSegment_of_ne_left_right (Ne.symm hzv) (Ne.symm hzwm) hz1,
      mem_openSegment_of_ne_left_right (Ne.symm hzw) (Ne.symm hzwp) hz2⟩

end Erdos99Lean
