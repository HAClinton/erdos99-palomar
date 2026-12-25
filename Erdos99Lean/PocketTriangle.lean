module

public import Erdos99Lean.PocketSlice
public import Erdos99Lean.FaceWalk

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC2: `BAYS:B3(a)` (every pocket lies in the triangle of its two largest partner angles)

Workspace file `data/erdos-99/lean/Erdos99Lean/PocketTriangle.lean` (Lean push LC2, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0, vendored
unchanged in `data/erdos-99/lean/vendor/factory/`) through the earlier files it imports and directly: the definitions
`Erdos99.det2`, `Erdos99.toC`, `Erdos99.cSides`, `Erdos99.cVerts`, `E99.Skeleton.inner_eq_coord`,
`Erdos99.three_le_card_of_interior` (a polygon with interior has three corners), `Erdos99.mem_hullVertices_of_isHV`,
`Erdos99.cVerts_image_symm`, `Erdos99.mem_edgeSeg_toC` and the plane-graph structure of push 6's
`IsNormalForm.primeEdges_isPlaneGraph` (`Pockets.lean`); push 9's `IsLexMinimalOptimum.pocket_spec_T` (`PocketEdges.lean`,
`BAYS:B1` for a pocket: a convex polygon whose sides are its boundary edges, free of unit segments);
push 8's `toC_mem_interior_of_four` (`PocketSides.lean`); the corner walk of `FaceWalk.lean` (`exists_two_sides_at`,
`det2_pos_of_isSide`, `det2_cramer`); and this push's `IsLexMinimalOptimum.b2_prime` (`PocketSlice.lean`, `BAYS:B2′`).
What is ours: the statements below and the proofs. The route is the write-up's (`g3/BAYS.md` §B3, proof of (a)): the pocket
lies in its angle at `t_i`, which is at most the least unit-neighbour angle (a unit segment cannot enter the pocket), so at
most `θ_i⁻` by B2′; likewise at `t_{i+1}`. The pocket slice is also the Factory's E-30 (OUTSIDE; credited in `BAYS.md`):
their Lemma 9(b) states `μ ≤ t⁻` and B3(c); we checked nothing of theirs beyond that reading.

## Rows proposed (the registry holds the reviewed verdict)

* `BAYS:B3(a)`: `IsLexMinimalOptimum.b3a`. For a lex-minimal optimum and an edge `v → w` of `conv T` longer than 1, with
  `w⁻` a partner of `v` at its largest partner angle `θ⁻` and `w⁺` a partner of `w` at its largest partner angle `θ⁺`:
  `0 < θ^± < π/2`, `ψ = π − θ⁻ − θ⁺ > 0`, and the pocket lies in `Δ = (closed inner side of v w) ∩ H⁻ ∩ H⁺`, where
  `H⁻ = {x : det2(w⁻ − v, x − v) ≤ 0}` and `H⁺ = {x : det2(w⁺ − w, x − w) ≥ 0}`; the theorem also shows `w` strictly
  inside `H⁻` and `v` strictly inside `H⁺`, so these are the closed half-planes bounded by `L^±` that contain `e_i`. Not
  stated: that `Δ` equals the triangle `conv {v, w, z_i}` (it follows from the angles; the apex `z_i` is `B3(d)`'s).

## Words

* `D = diam A`; `T` the diametral points; an edge `v → w` of `conv T` (`IsEdgeT`, counter-clockwise, the core on its
  closed left); its pocket `pocket A v w` (a set in `ℂ`, `Pockets.lean`). Points of `ℂ` are read in `ℝ²` through
  `Erdos99.toC.symm`.
* Angles at `v` are measured from `w − v`, at `w` from `v − w` (`PocketSlice.lean`).
* `σ = ±1` picks a side of a line: `0 ≤ σ det2(e, x)` says `x` is on the closed left of `e` (`σ = 1`) or right (`σ = −1`).

Exists: the pocket: `pocket A v w` is defined for every `v w`; its polygon `S`: `IsLexMinimalOptimum.pocket_spec_T`.
Exists: the partner `w⁻` at the largest partner angle: the first clause of `IsLargestPartnerAngle` (given by
`exists_largestPartnerAngle`, `PocketSlice.lean`); the same for `w⁺`.
Exists: the corners of the pocket before `v` and after `w`: `exists_two_sides_at` (`FaceWalk.lean`) on the pocket
polygon, which has at least three corners (`Erdos99.three_le_card_of_interior`).

Named hypotheses (`lean/WORKING_RULES.md` rule 14): none; every input is in Lean (`BAYS:B1` for the pocket is push 9's
`pocket_spec_T`, `BAYS:B3′`'s free pocket push 6's `pocket_free`, `BAYS:B2′` this push's `b2_prime`).

## Theorems, in plain words

* `det2_eq_sin_sub`: for `x`, `y` on the closed `σ`-side of `e ≠ 0`: `σ det2(x, y) = |x||y| sin(φ_y − φ_x)`, the `φ` the
  unoriented angles from `e`.
* `det2_cone_nonpos`: if `s` lies in the closed cone at a corner between `e` and `c` (`σ det2(e, c) > 0`), and a vector `W`
  has `e` and `c` on its closed non-positive side, then so does `s` (Plücker's identity).
* `exists_segment_interior`: if `a`, `b`, `c` are corners of a polygon `S ⊆ ℂ` with interior, not collinear, and
  `u₀ − a = α(b − a) + β(c − a)` with `α, β > 0`, some point of the segment `[a, u₀]` is interior to `conv S`.
* `convexHull_det2_nonneg`: a closed half-plane holding the corners of `S` holds `conv S`.
* `vertex_le_unit`: **the pocket's angle at a corner is at most every unit-neighbour angle there**: at a corner `a` with
  neighbouring corners `b`, `c`, if no unit segment from `a` enters the open polygon and no unit neighbour of `a` lies on
  the segment `[a, b]`, every unit neighbour `u₀` on the polygon's side of `a b` has `∠ b a c ≤ ∠ b a u₀`.
* `vertex_bound`: hence the angle at the corner is positive and at most the largest partner angle `θ` there (given the
  least unit-neighbour angle is at most `θ`), and the corner `c` is on the closed side of `a W` facing `b`.
* `IsLexMinimalOptimum.b3a`: **`BAYS:B3(a)`.**

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Plane algebra -/

/-- For `x`, `y` on the closed `σ`-side of `e ≠ 0`: `σ det2(x, y) = |x||y| sin(φ_y − φ_x)`. -/
theorem det2_eq_sin_sub {e x y : ℝ²} (he : e ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : 0 ≤ σ * Erdos99.det2 e x) (hy : 0 ≤ σ * Erdos99.det2 e y) :
    σ * Erdos99.det2 x y = ‖x‖ * ‖y‖ *
      Real.sin (InnerProductGeometry.angle e y - InnerProductGeometry.angle e x) := by
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  obtain ⟨cx, sx⟩ := cos_sin_of_det2 hσ hx
  obtain ⟨cy, sy⟩ := cos_sin_of_det2 hσ hy
  have hid : ‖e‖ ^ 2 * (σ * Erdos99.det2 x y) =
      inner ℝ x e * (σ * Erdos99.det2 e y) - (σ * Erdos99.det2 e x) * inner ℝ y e := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [E99.Skeleton.inner_eq_coord, det2_eq]
    ring
  have h2 : ‖e‖ ^ 2 * (σ * Erdos99.det2 x y) = ‖e‖ ^ 2 * (‖x‖ * ‖y‖ *
      Real.sin (InnerProductGeometry.angle e y - InnerProductGeometry.angle e x)) := by
    rw [hid, cx, cy, sx, sy, Real.sin_sub]
    ring
  exact mul_left_cancel₀ (pow_ne_zero 2 he'.ne') h2

/-- A point of the closed cone between `e` and `c` (`σ det2(e, c) > 0`) is on the closed non-positive side of `W` when
`e` and `c` are. -/
theorem det2_cone_nonpos {e c s W : ℝ²} {σ : ℝ} (hpos : 0 < σ * Erdos99.det2 e c)
    (hs1 : 0 ≤ σ * Erdos99.det2 e s) (hs2 : σ * Erdos99.det2 c s ≤ 0)
    (hW1 : σ * Erdos99.det2 W e ≤ 0) (hW2 : σ * Erdos99.det2 W c ≤ 0) :
    σ * Erdos99.det2 W s ≤ 0 := by
  have key : (σ * Erdos99.det2 e c) * (σ * Erdos99.det2 W s) =
      (-(σ * Erdos99.det2 c s)) * (σ * Erdos99.det2 W e) +
        (σ * Erdos99.det2 e s) * (σ * Erdos99.det2 W c) := by
    simp only [det2_eq]
    ring
  have h1 : (-(σ * Erdos99.det2 c s)) * (σ * Erdos99.det2 W e) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hW1
  have h2 : (σ * Erdos99.det2 e s) * (σ * Erdos99.det2 W c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs1 hW2
  by_contra hcon
  push Not at hcon
  have h3 := mul_pos hpos hcon
  linarith

/-- If `a`, `b`, `c` are corners of a polygon `S ⊆ ℂ` with interior, not collinear, and
`D (u₀ − a) = α (b − a) + β (c − a)` with `D, α, β > 0`, some point of the segment `[a, u₀]` is interior to `conv S`. -/
theorem exists_segment_interior {S : Finset ℂ} (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    {a b c u₀ : ℝ²} (haS : Erdos99.toC a ∈ S) (hbS : Erdos99.toC b ∈ S) (hcS : Erdos99.toC c ∈ S)
    (hdet : Erdos99.det2 (b - a) (c - a) ≠ 0) {D α β : ℝ} (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    (hcr : D • (u₀ - a) = α • (b - a) + β • (c - a)) :
    ∃ x ∈ segment ℝ a u₀, Erdos99.toC x ∈ interior (convexHull ℝ (S : Set ℂ)) := by
  have hK : 0 < α + β := by linarith
  have hK' : α + β ≠ 0 := hK.ne'
  have hs0 : 0 < β / (α + β) := div_pos hβ hK
  have hs1 : β / (α + β) < 1 := (div_lt_one hK).2 (by linarith)
  have hdet' : Erdos99.det2 (b - a) ((1 / 2 : ℝ) • (a + c) - a) ≠ 0 := by
    have e : Erdos99.det2 (b - a) ((1 / 2 : ℝ) • (a + c) - a) = (1 / 2) * Erdos99.det2 (b - a) (c - a) := by
      simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) hdet
  have hP := toC_mem_interior_of_four hint haS hbS haS hcS hdet' hs0 hs1
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ², P = (1 - β / (α + β)) • ((1 / 2 : ℝ) • (a + b)) +
      (β / (α + β)) • ((1 / 2 : ℝ) • (a + c)) := ⟨_, rfl⟩
  rw [← hPdef] at hP
  have hKinv : (α + β) * (α + β)⁻¹ = 1 := mul_inv_cancel₀ hK'
  have hsa : (α + β) * (1 - β / (α + β)) = α := by
    rw [div_eq_mul_inv]
    linear_combination (-β) * hKinv
  have hsb : (α + β) * (β / (α + β)) = β := by
    rw [div_eq_mul_inv]
    linear_combination β * hKinv
  have e1 : (α + β) • (P - a) = (1 / 2 : ℝ) • (((α + β) * (1 - β / (α + β))) • (b - a) +
      ((α + β) * (β / (α + β))) • (c - a)) := by
    rw [hPdef]
    module
  rw [hsa, hsb, ← hcr] at e1
  set τ : ℝ := (α + β)⁻¹ * (1 / 2) * D with hτ
  have hτ0 : 0 < τ := mul_pos (mul_pos (inv_pos.2 hK) (by norm_num)) hD
  have e2 : P - a = τ • (u₀ - a) := by
    rw [← inv_smul_smul₀ hK' (P - a), e1, hτ]
    module
  have hPa : P = a + τ • (u₀ - a) := by
    rw [← e2]
    abel
  have hc0 : 0 < 1 / (1 + τ) := one_div_pos.2 (by linarith)
  have hc1 : 1 / (1 + τ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hcτ : 1 / (1 + τ) * τ ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  refine ⟨(1 / (1 + τ)) • P + (1 - 1 / (1 + τ)) • a, ?_, ?_⟩
  · refine ⟨1 - 1 / (1 + τ) * τ, 1 / (1 + τ) * τ, by linarith, mul_nonneg hc0.le hτ0.le, by ring, ?_⟩
    rw [hPa]
    module
  · have hacl : Erdos99.toC a ∈ closure (convexHull ℝ (S : Set ℂ)) :=
      subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.2 haS))
    apply (convex_convexHull ℝ (S : Set ℂ)).openSegment_interior_closure_subset_interior hP hacl
    rw [mem_openSegment_toC, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨1 / (1 + τ), 1 - 1 / (1 + τ), hc0, by linarith, by ring, rfl⟩

/-- A closed half-plane holding the corners of `S` holds `conv S`. -/
theorem convexHull_det2_nonneg {S : Finset ℂ} {W p : ℝ²}
    (hS : ∀ z ∈ S, 0 ≤ Erdos99.det2 W (Erdos99.toC.symm z - p)) {z : ℂ}
    (hz : z ∈ convexHull ℝ (S : Set ℂ)) : 0 ≤ Erdos99.det2 W (Erdos99.toC.symm z - p) := by
  have hconv : Convex ℝ {z : ℂ | 0 ≤ Erdos99.det2 W (Erdos99.toC.symm z - p)} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul]
    have e : Erdos99.det2 W (s • Erdos99.toC.symm x + t • Erdos99.toC.symm y - p) =
        s * Erdos99.det2 W (Erdos99.toC.symm x - p) + t * Erdos99.det2 W (Erdos99.toC.symm y - p) := by
      simp only [det2_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (W 0 * p 1 - W 1 * p 0) * hst
    rw [e]
    have h1 := mul_nonneg hs hx
    have h2 := mul_nonneg ht hy
    linarith
  exact convexHull_min (fun z hz => hS z (Finset.mem_coe.1 hz)) hconv hz

/- ### The pocket's angle at a corner -/

/-- **The pocket's angle at a corner is at most every unit-neighbour angle there.** Let `a`, `b`, `c` be corners of a
polygon `S ⊆ ℂ` with interior `Q`, with `c` strictly on the `σ`-side of `a b` and `|ab| ≥ 1`; let no unit segment from a
point of `A` meet `Q`, and no unit neighbour of `a` lie on the segment `[a, b]`. Then every unit neighbour `u₀` of `a` on
the closed `σ`-side of `a b` has `∠ b a c ≤ ∠ b a u₀`. -/
theorem vertex_le_unit {A : Finset ℝ²} {S : Finset ℂ} {Q : Set ℂ}
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) (hQ : Q = interior (convexHull ℝ (S : Set ℂ)))
    (hfree : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ Q)
    {a b c : ℝ²} (haA : a ∈ A) (haS : Erdos99.toC a ∈ S) (hbS : Erdos99.toC b ∈ S) (hcS : Erdos99.toC c ∈ S)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < σ * Erdos99.det2 (b - a) (c - a)) (hab : 1 ≤ dist a b)
    (hedge : ∀ y ∈ A, dist a y = 1 → y ∈ segment ℝ a b → False)
    {u₀ : ℝ²} (hu₀ : u₀ ∈ A) (hau₀ : dist a u₀ = 1) (hside : 0 ≤ σ * Erdos99.det2 (b - a) (u₀ - a)) :
    ∠ b a c ≤ ∠ b a u₀ := by
  have hang : ∀ x : ℝ², ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  rw [hang, hang]
  by_contra hlt
  push Not at hlt
  have he : b - a ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp [det2_eq] at hpos
  have hc : c - a ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp [det2_eq] at hpos
  have hx₀ : ‖u₀ - a‖ = 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact hau₀
  have hφπ := InnerProductGeometry.angle_le_pi (b - a) (c - a)
  rcases (InnerProductGeometry.angle_nonneg (b - a) (u₀ - a)).lt_or_eq with hφ | hφ
  · -- the unit segment from `a` to `u₀` enters the polygon
    have h1 := det2_eq_sin_sub he hσ hside hpos.le
    have h2 := (cos_sin_of_det2 hσ hside).2
    have hα : 0 < σ * Erdos99.det2 (u₀ - a) (c - a) := by
      rw [h1, hx₀, one_mul]
      exact mul_pos (norm_pos_iff.2 hc) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hβ : 0 < σ * Erdos99.det2 (b - a) (u₀ - a) := by
      rw [h2, hx₀, one_mul]
      exact mul_pos (norm_pos_iff.2 he) (Real.sin_pos_of_pos_of_lt_pi hφ (by linarith))
    have hcr : (σ * Erdos99.det2 (b - a) (c - a)) • (u₀ - a) =
        (σ * Erdos99.det2 (u₀ - a) (c - a)) • (b - a) + (σ * Erdos99.det2 (b - a) (u₀ - a)) • (c - a) := by
      calc (σ * Erdos99.det2 (b - a) (c - a)) • (u₀ - a)
          = σ • (Erdos99.det2 (b - a) (c - a) • (u₀ - a)) := mul_smul _ _ _
        _ = σ • (Erdos99.det2 (u₀ - a) (c - a) • (b - a) + Erdos99.det2 (b - a) (u₀ - a) • (c - a)) := by
            rw [det2_cramer (b - a) (c - a) (u₀ - a)]
        _ = _ := by module
    have hdet : Erdos99.det2 (b - a) (c - a) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x, hx, hxQ⟩ := exists_segment_interior hint haS hbS hcS hdet hpos hα hβ hcr
    exact hfree a haA u₀ hu₀ hau₀ x hx (by rw [hQ]; exact hxQ)
  · -- `u₀` on the ray from `a` through `b`, so on the segment `[a, b]`
    obtain ⟨-, r, hr, hx⟩ := InnerProductGeometry.angle_eq_zero_iff.1 hφ.symm
    have hnorm : r * dist a b = 1 := by
      have e := congrArg norm hx
      rw [norm_smul, Real.norm_of_nonneg hr.le, hx₀] at e
      rw [dist_comm, dist_eq_norm]
      linarith
    have hr1 : r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hab hr.le]
    apply hedge u₀ hu₀ hau₀
    refine ⟨1 - r, r, by linarith, hr.le, by ring, ?_⟩
    have hu : u₀ = a + r • (b - a) := by
      rw [← hx]
      abel
    rw [hu]
    module

/-- At a corner `a` of the pocket polygon (neighbouring corners `b`, `c`): the angle `∠ b a c` is positive and at most
`θ` (when the least unit-neighbour angle `μ` at `a` is at most `θ`), and `c` is on the closed side of the line `a W`
facing `b`, for `W` at angle `θ` on the polygon's side of `a b`. -/
theorem vertex_bound {A : Finset ℝ²} {S : Finset ℂ} {Q : Set ℂ}
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) (hQ : Q = interior (convexHull ℝ (S : Set ℂ)))
    (hfree : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ Q)
    {a b c : ℝ²} (haA : a ∈ A) (haS : Erdos99.toC a ∈ S) (hbS : Erdos99.toC b ∈ S) (hcS : Erdos99.toC c ∈ S)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < σ * Erdos99.det2 (b - a) (c - a)) (hab : 1 ≤ dist a b)
    (hedge : ∀ y ∈ A, dist a y = 1 → y ∈ segment ℝ a b → False)
    (hunit : ∀ u ∈ A, dist a u = 1 → 0 ≤ σ * Erdos99.det2 (b - a) (u - a))
    {μ θ : ℝ} (hμ : IsLeastUnitAngle A a b μ) (hμθ : μ ≤ θ) {W : ℝ²}
    (hW : 0 ≤ σ * Erdos99.det2 (b - a) (W - a)) (hθW : ∠ b a W = θ) :
    0 < ∠ b a c ∧ ∠ b a c ≤ θ ∧ σ * Erdos99.det2 (W - a) (c - a) ≤ 0 := by
  have hang : ∀ x : ℝ², ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have he : b - a ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp [det2_eq] at hpos
  obtain ⟨⟨u₀, hu₀, hau₀, hμu₀⟩, -⟩ := hμ
  have hle : ∠ b a c ≤ θ := by
    have h1 := vertex_le_unit hint hQ hfree haA haS hbS hcS hσ hpos hab hedge hu₀ hau₀ (hunit u₀ hu₀ hau₀)
    linarith
  have h2 := (cos_sin_of_det2 hσ hpos.le).2
  have hpos' : 0 < ∠ b a c := by
    rw [hang]
    rcases (InnerProductGeometry.angle_nonneg (b - a) (c - a)).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.sin_zero, mul_zero] at h2
      linarith
  refine ⟨hpos', hle, ?_⟩
  have h1 := det2_eq_sin_sub he hσ hpos.le hW
  have hswap : σ * Erdos99.det2 (W - a) (c - a) = -(σ * Erdos99.det2 (c - a) (W - a)) := by
    simp only [det2_eq]
    ring
  rw [hswap, h1, ← hang, ← hang, hθW]
  have hθπ : θ ≤ Real.pi := by
    rw [← hθW]
    exact EuclideanGeometry.angle_le_pi _ _ _
  have hsin : 0 ≤ Real.sin (θ - ∠ b a c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 := mul_nonneg (mul_nonneg (norm_nonneg (c - a)) (norm_nonneg (W - a))) hsin
  linarith

/- ### `BAYS:B3(a)` -/

/-- **`BAYS:B3(a)`.** In a lex-minimal optimum, let `v → w` be an edge of `conv T` longer than 1, `w⁻` a partner of `v` at
its largest partner angle `θ⁻` (from `w − v`), and `w⁺` a partner of `w` at its largest partner angle `θ⁺` (from
`v − w`). Then `0 < θ^± < π/2` and `ψ = π − θ⁻ − θ⁺ > 0`; `w` lies strictly inside `H⁻ = {x : det2(w⁻ − v, x − v) ≤ 0}`
and `v` strictly inside `H⁺ = {x : det2(w⁺ − w, x − w) ≥ 0}`; and every point of the pocket lies on the closed inner
side of `v w`, in `H⁻` and in `H⁺`. -/
theorem IsLexMinimalOptimum.b3a {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : ℝ²} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set ℝ²)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set ℝ²)) (hθwp : ∠ v w wp = θp) :
    (0 < θm ∧ θm < Real.pi / 2) ∧ (0 < θp ∧ θp < Real.pi / 2) ∧ 0 < Real.pi - θm - θp ∧
    Erdos99.det2 (wm - v) (w - v) < 0 ∧ 0 < Erdos99.det2 (wp - w) (v - w) ∧
    ∀ z ∈ pocket A v w,
      0 ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm z - v) ∧
      Erdos99.det2 (wm - v) (Erdos99.toC.symm z - v) ≤ 0 ∧
      0 ≤ Erdos99.det2 (wp - w) (Erdos99.toC.symm z - w) := by
  have hmin : IsMinimalOptimum n A := h.1
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := h.1.1.2.1.1
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le zero_lt_one (one_le_diam A hmin.1.2.1)
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hvw : v ≠ w := hs.2.2.1
  have hsC := (h.isCcwHullSide_core_iff_edgeT v w).2 hs
  have hleft : ∀ x ∈ core A, 0 ≤ Erdos99.det2 (w - v) (x - v) := hsC.2.2.2
  have hcore : ∀ a ∈ A, ∀ x ∈ A, (dist a x = Metric.diam (A : Set ℝ²) ∨ dist a x = 1) → x ∈ core A := by
    intro a ha x hx hax
    rcases hax with hax | hax
    · exact diamPoints_subset_core n A h ((mem_diamPoints A x).2 ⟨hx, a, ha, by rw [dist_comm]; exact hax⟩)
    · exact (mem_core A x).2 ⟨hx, a, ha, by rw [dist_comm]; exact hax⟩
  have hflip : ∀ y : ℝ², -1 * Erdos99.det2 (v - w) (y - w) = Erdos99.det2 (w - v) (y - v) := by
    intro y
    simp only [det2_eq, PiLp.sub_apply]
    ring
  -- `BAYS:B2′`
  obtain ⟨-, ⟨μm, hμm⟩, -, ⟨μp, hμp⟩⟩ := h.exists_angles hs
  obtain ⟨hμθm, hθm2, hμθp, hθp2⟩ := h.b2_prime hs hθm hμm hθp hμp
  -- the pocket polygon and its corners
  obtain ⟨hPf, -, -, -, -, hfree, S, hSsub, hext, hFS, -, hside, -⟩ := h.pocket_spec_T hs hlong
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨x, hx, hxP⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    refine ⟨x, ?_⟩
    rw [← hFS, hxP]
    exact mem_connectedComponentIn hx
  have hX : InConvexPosition (cornersR S) := by
    intro x hx
    have hc : Erdos99.cVerts (cornersR S) = S := Erdos99.cVerts_image_symm S
    have h' := Erdos99.mem_hullVertices_of_isHV hx (by rw [hc]; exact hext _ ((mem_cornersR S x).1 hx))
    exact (Finset.mem_filter.1 h').2
  have h3 : 3 ≤ (cornersR S).card := by
    rw [card_cornersR]
    exact Erdos99.three_le_card_of_interior hint
  have hXcore : ∀ x ∈ cornersR S, x ∈ core A := by
    intro x hx
    have h' := hSsub ((mem_cornersR S x).1 hx)
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply] at h'
    exact h'
  obtain ⟨hvS, hwS⟩ := mem_of_mem_cSides hside
  have hvX : v ∈ cornersR S := (mem_cornersR S v).2 hvS
  have hwX : w ∈ cornersR S := (mem_cornersR S w).2 hwS
  have hsideX : IsSide (cornersR S) v w := ⟨hvX, hwX, hvw, fun c hc => hleft c (hXcore c hc)⟩
  obtain ⟨a', u, hva', huv, ha'u⟩ := exists_two_sides_at hX h3 hvX
  obtain ⟨x, _b, hwx, -⟩ := exists_two_sides_at hX h3 hwX
  have huX : u ∈ cornersR S := huv.1
  have hxX : x ∈ cornersR S := hwx.2.1
  have huw : u ≠ w := fun e => ha'u ((IsSide.succ_unique hX hva' hsideX).trans e.symm)
  have hxw : x ≠ w := Ne.symm hwx.2.2.1
  have hxv : x ≠ v := by
    intro e
    rw [e] at hwx
    exact not_isSide_both hX h3 hsideX hwx
  have hu_pos : 0 < Erdos99.det2 (w - v) (u - v) := det2_pos_of_isSide hX hsideX huX huv.2.2.1 huw
  have hx_pos : 0 < Erdos99.det2 (w - v) (x - v) := det2_pos_of_isSide hX hsideX hxX hxv hxw
  have huS : Erdos99.toC u ∈ S := (mem_cornersR S u).1 huX
  have hxS : Erdos99.toC x ∈ S := (mem_cornersR S x).1 hxX
  -- the hull side carries no core point but its ends (`G′` is a plane graph)
  have hon : ∀ y ∈ core A, y ∈ segment ℝ v w → y = v ∨ y = w := by
    intro y hyC hyseg
    have hG := (h.isNormalForm.primeEdges_isPlaneGraph hsep).vertex_mem _ (hullSide_mem_primeEdges hsC)
      (Erdos99.toC y) (by rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]; exact hyC)
      (by rw [Erdos99.mem_edgeSeg_toC, LinearIsometryEquiv.symm_apply_apply]; exact hyseg)
    rcases Sym2.mem_iff.1 hG with e | e
    · exact Or.inl (Erdos99.toC.injective e)
    · exact Or.inr (Erdos99.toC.injective e)
  have hedge_v : ∀ y ∈ A, dist v y = 1 → y ∈ segment ℝ v w → False := by
    intro y hy hvy hyseg
    rcases hon y (hcore v hvA y hy (Or.inr hvy)) hyseg with e | e
    · rw [e, dist_self] at hvy
      exact zero_ne_one hvy
    · rw [e] at hvy
      linarith
  have hedge_w : ∀ y ∈ A, dist w y = 1 → y ∈ segment ℝ w v → False := by
    intro y hy hwy hyseg
    rw [segment_symm] at hyseg
    rcases hon y (hcore w hwA y hy (Or.inr hwy)) hyseg with e | e
    · rw [e, dist_comm] at hwy
      linarith
    · rw [e, dist_self] at hwy
      exact zero_ne_one hwy
  have hunit_v : ∀ u₀ ∈ A, dist v u₀ = 1 → 0 ≤ 1 * Erdos99.det2 (w - v) (u₀ - v) := by
    intro u₀ hu₀ h1
    rw [one_mul]
    exact hleft u₀ (hcore v hvA u₀ hu₀ (Or.inr h1))
  have hunit_w : ∀ u₀ ∈ A, dist w u₀ = 1 → 0 ≤ -1 * Erdos99.det2 (v - w) (u₀ - w) := by
    intro u₀ hu₀ h1
    rw [hflip]
    exact hleft u₀ (hcore w hwA u₀ hu₀ (Or.inr h1))
  have hwm_side : 0 ≤ 1 * Erdos99.det2 (w - v) (wm - v) := by
    rw [one_mul]
    exact hleft wm (hcore v hvA wm hwm (Or.inl hvwm))
  have hwp_side : 0 ≤ -1 * Erdos99.det2 (v - w) (wp - w) := by
    rw [hflip]
    exact hleft wp (hcore w hwA wp hwp (Or.inl hwwp))
  have hposw : 0 < -1 * Erdos99.det2 (v - w) (x - w) := by
    rw [hflip]
    exact hx_pos
  -- the two corners of the pocket on `v w`
  obtain ⟨hVv0, hVv1, hVv2⟩ := vertex_bound hint hFS hfree hvA hvS hwS huS (Or.inl rfl)
    (by rw [one_mul]; exact hu_pos) hlong.le hedge_v hunit_v hμm hμθm hwm_side hθwm
  obtain ⟨hVw0, hVw1, hVw2⟩ := vertex_bound hint hFS hfree hwA hwS hvS hxS (Or.inr rfl)
    hposw (by rw [dist_comm]; exact hlong.le) hedge_w hunit_w hμp hμθp hwp_side hθwp
  -- the angles
  have harc : 0 < Real.arcsin (dist v w / (2 * Metric.diam (A : Set ℝ²))) :=
    Real.arcsin_pos.2 (div_pos (by linarith) (by linarith))
  have hθm0 : 0 < θm := lt_of_lt_of_le hVv0 hVv1
  have hθp0 : 0 < θp := lt_of_lt_of_le hVw0 hVw1
  have hθm1 : θm < Real.pi / 2 := by linarith
  have hθp1 : θp < Real.pi / 2 := by linarith
  -- `w` strictly inside `H⁻`, `v` strictly inside `H⁺`
  have hang : ∀ a b x : ℝ², ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro a b x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have hwmv : wm - v ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0, dist_self] at hvwm
    linarith
  have hwpw : wp - w ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0, dist_self] at hwwp
    linarith
  have hwv : w - v ≠ 0 := sub_ne_zero.2 (Ne.symm hvw)
  have hvw' : v - w ≠ 0 := sub_ne_zero.2 hvw
  have hsm := (cos_sin_of_det2 (Or.inl rfl) hwm_side).2
  have hsp := (cos_sin_of_det2 (Or.inr rfl) hwp_side).2
  rw [← hang, hθwm] at hsm
  rw [← hang, hθwp] at hsp
  have hsinm : 0 < Real.sin θm := Real.sin_pos_of_pos_of_lt_pi hθm0 (by linarith)
  have hsinp : 0 < Real.sin θp := Real.sin_pos_of_pos_of_lt_pi hθp0 (by linarith)
  have hHm : Erdos99.det2 (wm - v) (w - v) < 0 := by
    have e : Erdos99.det2 (wm - v) (w - v) = -(1 * Erdos99.det2 (w - v) (wm - v)) := by
      simp only [det2_eq]
      ring
    rw [e, hsm]
    have := mul_pos (mul_pos (norm_pos_iff.2 hwmv) (norm_pos_iff.2 hwv)) hsinm
    linarith
  have hHp : 0 < Erdos99.det2 (wp - w) (v - w) := by
    have e : Erdos99.det2 (wp - w) (v - w) = -1 * Erdos99.det2 (v - w) (wp - w) := by
      simp only [det2_eq]
      ring
    rw [e, hsp]
    exact mul_pos (mul_pos (norm_pos_iff.2 hwpw) (norm_pos_iff.2 hvw')) hsinp
  refine ⟨⟨hθm0, hθm1⟩, ⟨hθp0, hθp1⟩, by linarith, hHm, hHp, ?_⟩
  -- every corner of the pocket lies in `Δ`
  have hcorner : ∀ s ∈ cornersR S, 0 ≤ Erdos99.det2 (w - v) (s - v) ∧
      Erdos99.det2 (wm - v) (s - v) ≤ 0 ∧ 0 ≤ Erdos99.det2 (wp - w) (s - w) := by
    intro s hs
    have c1 : 0 ≤ Erdos99.det2 (w - v) (s - v) := hsideX.2.2.2 s hs
    refine ⟨c1, ?_, ?_⟩
    · have hs2 : 1 * Erdos99.det2 (u - v) (s - v) ≤ 0 := by
        have e : 1 * Erdos99.det2 (u - v) (s - v) = -Erdos99.det2 (v - u) (s - u) := by
          simp only [det2_eq, PiLp.sub_apply]
          ring
        rw [e]
        linarith [huv.2.2.2 s hs]
      have := det2_cone_nonpos (e := w - v) (c := u - v) (s := s - v) (W := wm - v) (σ := 1)
        (by rw [one_mul]; exact hu_pos) (by rw [one_mul]; exact c1) hs2 (by rw [one_mul]; exact hHm.le) hVv2
      linarith
    · have hs1 : 0 ≤ -1 * Erdos99.det2 (v - w) (s - w) := by
        rw [hflip]
        exact c1
      have hs2 : -1 * Erdos99.det2 (x - w) (s - w) ≤ 0 := by
        linarith [hwx.2.2.2 s hs]
      have hW1 : -1 * Erdos99.det2 (wp - w) (v - w) ≤ 0 := by linarith
      have := det2_cone_nonpos hposw hs1 hs2 hW1 hVw2
      linarith
  have hS : ∀ z ∈ S, Erdos99.toC.symm z ∈ cornersR S := by
    intro z hz
    rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
    exact hz
  intro z hz
  rw [hFS] at hz
  have hz' := interior_subset hz
  refine ⟨convexHull_det2_nonneg (fun s hs => (hcorner _ (hS s hs)).1) hz', ?_,
    convexHull_det2_nonneg (fun s hs => (hcorner _ (hS s hs)).2.2) hz'⟩
  have hneg : ∀ y : ℝ², Erdos99.det2 (v - wm) y = -Erdos99.det2 (wm - v) y := by
    intro y
    simp only [det2_eq, PiLp.sub_apply]
    ring
  have := convexHull_det2_nonneg (W := v - wm) (p := v)
    (fun s hs => by rw [hneg]; linarith [(hcorner _ (hS s hs)).2.1]) hz'
  rw [hneg] at this
  linarith

end Erdos99Lean
