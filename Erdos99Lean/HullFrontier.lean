module

public import Erdos99Lean.Collars

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC10 (part one): a convex polygon is cut out by its sides; the collar of its
# boundary

Workspace file `data/erdos-99/lean/Erdos99Lean/HullFrontier.lean` (Lean push LC10, 2026-12-14).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `WALLS2:Z4(a)`, the third collar bound of its proof (`data/erdos-99/g3/WALLS2.md`, the proof of Z4 (a)): the
  two-sided collar of ∂conv A has area at most 2w·πD + πw². In Lean (`planeArea_hullCollar_le`): the points within `w`
  of the frontier of a convex polygon `conv X` have area at most `2w·per + πw²`; with `barbierBound`
  (`PolyPerimeter.lean`) `per ≤ π·diam`, so at most `2w·π·diam + πw²` (`planeArea_hullCollar_le_diam`).
* The step of the same proof that the nearest point lies on a side, for a convex polygon: its frontier is the union of its
  sides (`frontier_subset_sides`), so the inner collar of `Collars.lean` holds every point of `conv X` within `w` of the
  frontier (`frontierCollar_subset_innerCollar`). Classical; no new result.

## Credit

Our `Collars.lean`, `Tube.lean`, `PolyPerimeter.lean` and FaceWalk's successor map; from the Factory chain (vendored,
Apache-2.0, commit `6ac62e9`): `Erdos99.det2`, `Erdos99.rot`, `Erdos99.inner_coord`, `Erdos99.plane_ext_iff`.

## Theorems, in plain words (`X` in convex position with at least 3 points, `σ = polySucc X`)

* `mem_segment_of_depth`: a point on the line of the side at `b`, on the inner side of every side, lies on the segment
  `[b, σb]`.
* `mem_convexHull_of_depth_nonneg`: **the polygon is the intersection of its side half-planes**: a point on the inner
  side (or on the line) of every side lies in `conv X`.
* `abs_depth_sub_le`: the depth below a side is 1-Lipschitz.
* `corner_alg`: the algebra at a corner (a vector on the inner side of both sides there, at an obtuse angle with both,
  is zero).
* `frontier_subset_sides`: every frontier point of `conv X` lies on a side `[a, σa]`.
* `frontierCollar_subset_innerCollar`: a point of `conv X` within `w` of the frontier is in the inner `w`-collar.
* `hullWalk`, `walkLength_hullWalk`: the closed walk `σ^i x₀`, `i ≤ |X|`, around the polygon has length
  `cornerPerimeter X`.
* `sides_subset_walk`: every side `[a, σa]` is a segment of that walk.
* **`planeArea_hullCollar_le`**: for `w ≥ 0`, the points within `w` of the frontier of `conv X` have area at most
  `2w·per + πw²`.
* **`planeArea_hullCollar_le_diam`**: hence at most `2w·π·diam X + πw²`.

Exists: the first corner of the walk: `x₀`, any point of `X` (a hypothesis `x₀ ∈ X`).

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- The algebra at a corner: a vector `w` on the inner side of both sides at a corner, and making an obtuse angle with
both, is zero (`g`, `f` the incoming and outgoing directions, `g` a unit vector, `det2 g f > 0`). -/
theorem corner_alg {g0 g1 f0 f1 w0 w1 : ℝ} (hg : g0 ^ 2 + g1 ^ 2 = 1) (hA1 : 0 ≤ g0 * w0 + g1 * w1)
    (hA3 : w0 * f0 + w1 * f1 ≤ 0) (hA2 : 0 ≤ g0 * w1 - g1 * w0) (hA4 : 0 ≤ f0 * w1 - f1 * w0)
    (hA5 : 0 < g0 * f1 - g1 * f0) : g0 * w0 + g1 * w1 = 0 ∧ g0 * w1 - g1 * w0 = 0 := by
  obtain ⟨α, hα⟩ : ∃ α, α = g0 * w0 + g1 * w1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = g0 * w1 - g1 * w0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = g0 * f0 + g1 * f1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = g0 * f1 - g1 * f0 := ⟨_, rfl⟩
  have i1 : w0 * f0 + w1 * f1 = α * c + β * s := by
    rw [hα, hβ, hc, hs]; linear_combination (-(w0 * f0 + w1 * f1)) * hg
  have i2 : f0 * w1 - f1 * w0 = c * β - s * α := by
    rw [hα, hβ, hc, hs]; linear_combination (-(f0 * w1 - f1 * w0)) * hg
  rw [i1] at hA3
  rw [i2] at hA4
  rw [← hα] at hA1 ⊢
  rw [← hβ] at hA2 ⊢
  rw [← hs] at hA5
  have k1 : β * (α * c + β * s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA2 hA3
  have k2 : 0 ≤ α * (c * β - s * α) := mul_nonneg hA1 hA4
  have e : (α ^ 2 + β ^ 2) * s = β * (α * c + β * s) - α * (c * β - s * α) := by ring
  have k3 : (α ^ 2 + β ^ 2) * s ≤ 0 := by rw [e]; linarith
  have k4 : α ^ 2 + β ^ 2 ≤ 0 := by
    rcases le_or_gt (α ^ 2 + β ^ 2) 0 with h | h
    · exact h
    · have := mul_pos h hA5
      linarith
  have ha2 : α ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg β]) (sq_nonneg α)
  have hb2 : β ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg α]) (sq_nonneg β)
  exact ⟨(pow_eq_zero_iff two_ne_zero).1 ha2, (pow_eq_zero_iff two_ne_zero).1 hb2⟩

section Depth

variable {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
include hX h3

theorem mem_segment_of_depth {z b : ℝ²} (hb : b ∈ X)
    (hall : ∀ c ∈ X, 0 ≤ inner ℝ (Erdos99.rot (edgeDir X c)) (z - c))
    (h0 : inner ℝ (Erdos99.rot (edgeDir X b)) (z - b) = 0) : z ∈ segment ℝ b (polySucc X b) := by
  set e := edgeDir X b with he
  set ℓ := edgeLen X b with hℓ
  have hl : 0 < ℓ := edgeLen_pos hX h3 hb
  have heu : ‖e‖ = 1 := norm_edgeDir hX h3 hb
  set x := inner ℝ e (z - b) with hx
  have hq0 : z - b = x • e := by
    have h := frame_decomp heu (z - b)
    rw [h0, zero_smul, zero_add] at h
    exact h
  have hxℓ : x ≤ ℓ := by
    by_contra hgt
    push_neg at hgt
    set c := polySucc X b with hc
    have hcX : c ∈ X := polySucc_mem hX h3 hb
    have hcb : c - b = ℓ • e := polySucc_sub_eq hX h3 hb
    have e1 : z - c = (x - ℓ) • e := by
      have : z - c = (z - b) - (c - b) := by abel
      rw [this, hq0, hcb, sub_smul]
    have h1 := hall c hcX
    rw [e1, inner_smul_right, inner_rot_eq_det2] at h1
    have h2 : 0 < Erdos99.det2 e (edgeDir X c) := det2_edgeDir_pos hX h3 hb
    have h3' : Erdos99.det2 (edgeDir X c) e = -Erdos99.det2 e (edgeDir X c) := by
      unfold Erdos99.det2; ring
    rw [h3'] at h1
    nlinarith
  have hx0 : 0 ≤ x := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨a', ha', hab⟩ := exists_pred hX h3 hb
    have hba : b - a' = edgeLen X a' • edgeDir X a' := by
      rw [← hab]; exact polySucc_sub_eq hX h3 ha'
    have e1 : z - a' = x • e + edgeLen X a' • edgeDir X a' := by
      have : z - a' = (z - b) + (b - a') := by abel
      rw [this, hq0, hba]
    have h1 := hall a' ha'
    rw [e1, inner_add_right, inner_smul_right, inner_smul_right, inner_rot_self, inner_rot_eq_det2] at h1
    have h2 : 0 < Erdos99.det2 (edgeDir X a') e := by
      have h2' := det2_edgeDir_pos hX h3 ha'
      rw [hab] at h2'
      exact h2'
    nlinarith
  rw [segment_eq_image']
  refine ⟨x / ℓ, ⟨div_nonneg hx0 hl.le, (div_le_one hl).2 hxℓ⟩, ?_⟩
  show b + (x / ℓ) • (polySucc X b - b) = z
  rw [polySucc_sub_eq hX h3 hb, ← hℓ, ← he, smul_smul, div_mul_cancel₀ _ hl.ne', ← hq0]
  abel

/-- **A convex polygon is the intersection of its side half-planes.** -/
theorem mem_convexHull_of_depth_nonneg {z : ℝ²}
    (hall : ∀ c ∈ X, 0 ≤ inner ℝ (Erdos99.rot (edgeDir X c)) (z - c)) :
    z ∈ convexHull ℝ (X : Set ℝ²) := by
  by_contra hzK
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨q, hq, -, hvar⟩ := exists_nearest hne z
  set w := z - q with hwdef
  have hw0 : w ≠ 0 := by
    intro h; apply hzK; rw [sub_eq_zero.1 h]; exact hq
  have hmax : ∀ x ∈ X, inner ℝ w x ≤ inner ℝ w q := by
    intro x hx
    have := hvar x (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
    rw [inner_sub_right] at this
    linarith
  rcases face_of_max hX h3 hw0 hq hmax with hqX | ⟨a, ha, θ, ⟨hθ0, hθ1⟩, hqa, hperp⟩
  · -- the nearest point is a corner `q`
    obtain ⟨p', hp', hpv⟩ := exists_pred hX h3 hqX
    have hgu : ‖edgeDir X p'‖ = 1 := norm_edgeDir hX h3 hp'
    have hA3 : inner ℝ w (edgeDir X q) ≤ 0 := by
      have h1 := hvar (polySucc X q) (subset_convexHull ℝ _ (Finset.mem_coe.2 (polySucc_mem hX h3 hqX)))
      rw [polySucc_sub_eq hX h3 hqX, inner_smul_right] at h1
      have hlf := edgeLen_pos hX h3 hqX
      nlinarith
    have hA1 : 0 ≤ inner ℝ (edgeDir X p') w := by
      have h1 := hvar p' (subset_convexHull ℝ _ (Finset.mem_coe.2 hp'))
      have e1 : p' - q = -(edgeLen X p' • edgeDir X p') := by
        rw [← polySucc_sub_eq hX h3 hp', hpv, neg_sub]
      rw [e1, inner_neg_right, inner_smul_right, real_inner_comm] at h1
      have hlg := edgeLen_pos hX h3 hp'
      nlinarith
    have hA4 : 0 ≤ Erdos99.det2 (edgeDir X q) w := by
      have h1 := hall q hqX
      rw [inner_rot_eq_det2] at h1
      exact h1
    have hA2 : 0 ≤ Erdos99.det2 (edgeDir X p') w := by
      have h1 := hall p' hp'
      have e1 : z - p' = w + edgeLen X p' • edgeDir X p' := by
        rw [← polySucc_sub_eq hX h3 hp', hpv, hwdef]; abel
      rw [e1, inner_add_right, inner_smul_right, inner_rot_self, mul_zero, add_zero,
        inner_rot_eq_det2] at h1
      exact h1
    have hA5 : 0 < Erdos99.det2 (edgeDir X p') (edgeDir X q) := by
      have h2' := det2_edgeDir_pos hX h3 hp'
      rw [hpv] at h2'
      exact h2'
    have hg2 := unit_coord hgu
    rw [Erdos99.inner_coord] at hA1 hA3
    unfold Erdos99.det2 at hA2 hA4 hA5
    obtain ⟨hαz, hβz⟩ := corner_alg hg2 hA1 hA3 hA2 hA4 hA5
    apply hw0
    have hdec := frame_decomp hgu w
    have hr : inner ℝ (Erdos99.rot (edgeDir X p')) w = 0 := by
      rw [inner_rot_eq_det2]; unfold Erdos99.det2; exact hβz
    have hl : inner ℝ (edgeDir X p') w = 0 := by rw [Erdos99.inner_coord]; exact hαz
    rw [hdec, hr, hl, zero_smul, zero_smul, add_zero]
  · -- the nearest point is on the side at `a`
    set e := edgeDir X a with he
    have heu : ‖e‖ = 1 := norm_edgeDir hX h3 ha
    have hl := edgeLen_pos hX h3 ha
    have hd : polySucc X a - a = edgeLen X a • e := polySucc_sub_eq hX h3 ha
    have hwe : inner ℝ e w = 0 := by
      rw [hd, inner_smul_right] at hperp
      rw [real_inner_comm]
      exact (mul_eq_zero.1 hperp).resolve_left hl.ne'
    obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ polySucc X a := by
      by_contra hno
      push_neg at hno
      have hsub : X ⊆ {a, polySucc X a} := by
        intro c hc
        by_cases h : c = a
        · rw [h]; simp
        · rw [hno c hc h]; simp
      have := Finset.card_le_card hsub
      have := Finset.card_le_two (a := a) (b := polySucc X a)
      omega
    have hpos := det2_edgeDir_pos_of_mem hX h3 ha hc hca hcb
    have hwc : inner ℝ w (c - a) ≤ 0 := by
      have h1 := hvar c (subset_convexHull ℝ _ (Finset.mem_coe.2 hc))
      have h2 : c - a = (c - q) + θ • (polySucc X a - a) := by rw [hqa]; abel
      rw [h2, inner_add_right, inner_smul_right, hperp, mul_zero, add_zero]
      exact h1
    have hdecw : w = inner ℝ (Erdos99.rot e) w • Erdos99.rot e := by
      have := frame_decomp heu w
      rw [hwe, zero_smul, add_zero] at this
      exact this
    have hsign : inner ℝ (Erdos99.rot e) w < 0 := by
      have h1 : inner ℝ w (c - a) = inner ℝ (Erdos99.rot e) w * Erdos99.det2 e (c - a) := by
        conv_lhs => rw [hdecw]
        rw [real_inner_smul_left, inner_rot_eq_det2 e (c - a)]
      rw [h1] at hwc
      rcases lt_trichotomy (inner ℝ (Erdos99.rot e) w) 0 with hlt | heq | hgt
      · exact hlt
      · exfalso; apply hw0; rw [hdecw, heq, zero_smul]
      · have := mul_pos hgt hpos; linarith
    have hz : inner ℝ (Erdos99.rot e) (z - a) = inner ℝ (Erdos99.rot e) w := by
      have e1 : z - a = w + (θ * edgeLen X a) • e := by
        rw [hwdef, hqa, hd, smul_smul]; abel
      rw [e1, inner_add_right, inner_smul_right, inner_rot_self, mul_zero, add_zero]
    have := hall a ha
    rw [hz] at this
    linarith

theorem abs_depth_sub_le {b : ℝ²} (hb : b ∈ X) (y z : ℝ²) :
    |inner ℝ (Erdos99.rot (edgeDir X b)) (y - b) - inner ℝ (Erdos99.rot (edgeDir X b)) (z - b)| ≤
      dist y z := by
  rw [← inner_sub_right, show y - b - (z - b) = y - z by abel]
  have h := abs_real_inner_le_norm (Erdos99.rot (edgeDir X b)) (y - z)
  rw [norm_rot, norm_edgeDir hX h3 hb, one_mul, ← dist_eq_norm] at h
  exact h

/-- **The frontier of a convex polygon is the union of its sides.** -/
theorem frontier_subset_sides {z : ℝ²} (hz : z ∈ frontier (convexHull ℝ (X : Set ℝ²))) :
    ∃ a ∈ X, z ∈ segment ℝ a (polySucc X a) := by
  have hcl : IsClosed (convexHull ℝ (X : Set ℝ²)) :=
    (X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hzK : z ∈ convexHull ℝ (X : Set ℝ²) := hcl.frontier_subset hz
  have hall : ∀ c ∈ X, 0 ≤ inner ℝ (Erdos99.rot (edgeDir X c)) (z - c) := fun c hc =>
    depth_nonneg hX h3 hc hzK
  by_cases hex : ∃ b ∈ X, inner ℝ (Erdos99.rot (edgeDir X b)) (z - b) = 0
  · obtain ⟨b, hb, h0⟩ := hex
    exact ⟨b, hb, mem_segment_of_depth hX h3 hb hall h0⟩
  · exfalso
    push_neg at hex
    have hpos : ∀ c ∈ X, 0 < inner ℝ (Erdos99.rot (edgeDir X c)) (z - c) := fun c hc =>
      lt_of_le_of_ne (hall c hc) (Ne.symm (hex c hc))
    have hne : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image X
      (fun c => inner ℝ (Erdos99.rot (edgeDir X c)) (z - c)) hne
    set δ := inner ℝ (Erdos99.rot (edgeDir X b)) (z - b) with hδ
    have hδ0 : 0 < δ := hpos b hb
    have hball : Metric.ball z δ ⊆ convexHull ℝ (X : Set ℝ²) := by
      intro y hy
      apply mem_convexHull_of_depth_nonneg hX h3
      intro c hc
      have h1 := abs_depth_sub_le hX h3 hc y z
      have h2 : δ ≤ inner ℝ (Erdos99.rot (edgeDir X c)) (z - c) := hbmin c hc
      rw [Metric.mem_ball] at hy
      have h3' := neg_abs_le (inner ℝ (Erdos99.rot (edgeDir X c)) (y - c) -
        inner ℝ (Erdos99.rot (edgeDir X c)) (z - c))
      linarith
    have hint : z ∈ interior (convexHull ℝ (X : Set ℝ²)) :=
      interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hδ0)
    exact hz.2 hint

theorem frontierCollar_subset_innerCollar {w : ℝ} :
    {p | p ∈ convexHull ℝ (X : Set ℝ²) ∧ ∃ q ∈ frontier (convexHull ℝ (X : Set ℝ²)), dist p q ≤ w} ⊆
      innerCollar X w := by
  rintro p ⟨hpK, q, hq, hpq⟩
  obtain ⟨a, ha, hqa⟩ := frontier_subset_sides hX h3 hq
  exact ⟨hpK, a, ha, q, hqa, hpq⟩

end Depth

/- ### The boundary walk and the two-sided collar -/

/-- The closed walk around the polygon from the corner `x₀`. -/
noncomputable def hullWalk (X : Finset ℝ²) (x₀ : ℝ²) : ℕ → ℝ² := fun i => (polySucc X)^[i] x₀

theorem walkLength_hullWalk {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {x₀ : ℝ²}
    (hx₀ : x₀ ∈ X) : walkLength (hullWalk X x₀) X.card = cornerPerimeter X := by
  unfold walkLength cornerPerimeter hullWalk
  rw [sum_eq_sum_range_iterate hX h3 hx₀ (fun a => ‖polySucc X a - a‖)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Function.iterate_succ_apply', dist_eq_norm, norm_sub_rev]

theorem sides_subset_walk {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {x₀ : ℝ²}
    (hx₀ : x₀ ∈ X) {a : ℝ²} (ha : a ∈ X) :
    ∃ i < X.card, hullWalk X x₀ i = a ∧ hullWalk X x₀ (i + 1) = polySucc X a := by
  obtain ⟨himg, -⟩ := image_range_iterate hX h3 hx₀
  rw [← himg] at ha
  obtain ⟨i, hi, hia⟩ := Finset.mem_image.1 ha
  refine ⟨i, Finset.mem_range.1 hi, hia, ?_⟩
  unfold hullWalk
  rw [Function.iterate_succ_apply']
  exact congrArg (polySucc X) hia

/-- **The two-sided collar of the boundary of a convex polygon:** for `w ≥ 0`, the points within `w` of the frontier of
`conv X` have area at most `2w·per + πw²`. -/
theorem planeArea_hullCollar_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {w : ℝ}
    (hw : 0 ≤ w) :
    planeArea {p | ∃ q ∈ frontier (convexHull ℝ (X : Set ℝ²)), dist p q ≤ w} ≤
      2 * w * cornerPerimeter X + Real.pi * w ^ 2 := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x₀, hx₀⟩ := hne
  have hsub : {p | ∃ q ∈ frontier (convexHull ℝ (X : Set ℝ²)), dist p q ≤ w} ⊆
      walkTube (hullWalk X x₀) X.card w := by
    rintro p ⟨q, hq, hpq⟩
    obtain ⟨a, ha, hqa⟩ := frontier_subset_sides hX h3 hq
    obtain ⟨i, hi, h1, h2⟩ := sides_subset_walk hX h3 hx₀ ha
    exact ⟨i, hi, q, by rw [h1, h2]; exact hqa, hpq⟩
  have hp : 0 ≤ cornerPerimeter X := Finset.sum_nonneg fun a _ => norm_nonneg _
  have h := (MeasureTheory.measure_mono hsub).trans (volume_walkTube_le (hullWalk X x₀) hw X.card)
  rw [walkLength_hullWalk hX h3 hx₀] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

theorem planeArea_hullCollar_le_diam {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {w : ℝ}
    (hw : 0 ≤ w) :
    planeArea {p | ∃ q ∈ frontier (convexHull ℝ (X : Set ℝ²)), dist p q ≤ w} ≤
      2 * w * (Real.pi * Metric.diam (X : Set ℝ²)) + Real.pi * w ^ 2 := by
  have h1 := planeArea_hullCollar_le hX h3 hw
  have h2 := cornerPerimeter_le_pi_mul_diam hX h3
  nlinarith

end Erdos99Lean
