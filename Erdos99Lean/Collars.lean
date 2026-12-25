module

public import Erdos99Lean.Tube

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC8: Steiner's bound and the inner collar of a convex polygon

Workspace file `data/erdos-99/lean/Erdos99Lean/Collars.lean` (Lean push LC8, 2026-12-14).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `WALLS2:Z4(a)`, the first collar bound of its proof (`data/erdos-99/g3/WALLS2.md`, the proof of Z4 (a)): the collar
  of a bounded (convex) face has area at most w·len. In Lean: the points of a convex polygon within distance `w` of one
  of its sides have area at most `w` times its perimeter (`volume_innerCollar_le`).
* `WALLS2:Z5` (i), its Steiner step: area(K ⊕ B(r)) ≤ area(K) + per(K)·r + πr², here for `K` a convex polygon (the hull
  of a finite set in convex position with at least 3 points) (`volume_minkBall_le`, `planeArea_minkBall_le`).
Both classical; no new result.

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0),
vendored unchanged: `Erdos99.det2`, `Erdos99.rot`, `Erdos99.inner_coord`, `Erdos99.norm_sq_coord`,
`Erdos99.plane_ext_iff`, `Erdos99.hullVertices_not_collinear`. From our files: FaceWalk's `polySucc`, `IsSide` and its
lemmas; `Tube.lean`'s frame; `PolyPerimeter.lean`'s `cornerPerimeter`. From Mathlib: the variational inequality of a
nearest point (`norm_eq_iInf_iff_real_inner_le_zero`), the null measure of a line (`addHaar_submodule`).

## Words (`X` a finite set of `ℝ²`, `σ = polySucc X`)

* `edgeLen X a = ‖σa − a‖`, `edgeDir X a = (σa − a)/‖σa − a‖`: the side at `a`, its length and unit direction.
* `innerRect X a w`, `outerRect X a r`: the rectangles of width `w` (`r`) on the side `[a, σa]`, inside (left of
  `a → σa`) and outside.
* `vertexWedge X v r`: the points `z` with `|z − v| ≤ r` and `⟨z − v, x − v⟩ ≤ 0` for every `x ∈ X`.
* `innerCollar X w`: the points of `conv X` within distance `w` of a point of some side `[a, σa]`, `a ∈ X`.
* `minkBall K r`: the points within distance `r` of a point of `K` (the Minkowski sum `K ⊕ B(r)`).

## Theorems, in plain words (`X` in convex position with at least 3 points, unless said otherwise)

* `inner_rot_eq_det2`: `⟨rot e, z⟩ = det2 e z`. `norm_rot`: `‖rot e‖ = ‖e‖`. `frame_decomp`: for a unit `e`,
  `v = ⟨rot e, v⟩ rot e + ⟨e, v⟩ e`. `det2_smul_left`, `det2_self`: `det2` is linear on the left, `det2 d d = 0`.
* `det2_eq_zero_of_perp`: two vectors orthogonal to the same non-zero `w` have `det2 = 0`.
* `edgeLen_pos`, `norm_edgeDir`, `polySucc_sub_eq`: a side has positive length; its direction is a unit vector;
  `σa − a = edgeLen • edgeDir`.
* `polySucc_polySucc_ne`: `σ(σb) ≠ b`. `exists_pred`: every corner has a predecessor.
* `det2_edgeDir_pos`: consecutive sides turn left: `0 < det2 (edgeDir b) (edgeDir (σb))`.
* `det2_edgeDir_pos_of_mem`: a corner other than `a`, `σa` lies strictly left of the side at `a`.
* `le_inner_of_mem_convexHullR`, `inner_le_of_mem_convexHullR`: a linear bound on `X` holds on `conv X`.
* `depth_nonneg`: a point of `conv X` lies left of (or on) every side.
* `innerCollar_subset`: the inner collar lies in the union of the inner rectangles.
* **`volume_innerCollar_le`**: for `w ≥ 0`, the inner `w`-collar has area at most `w·per` (`per = cornerPerimeter X`).
* `face_of_max`: (`w ≠ 0`) a point `q` of `conv X` at which `⟨w, ·⟩` is at least its value at every corner is a
  corner, or lies on a side `[a, σa]` orthogonal to `w`.
* `exists_nearest`: a point of `ℝ²` has a nearest point `q` in `conv X`, with `⟨p − q, z − q⟩ ≤ 0` on `conv X`.
* `minkBall_subset`: `conv X ⊕ B(r)` lies in `conv X`, the outer rectangles and the vertex wedges.
* `measurableSet_wedgeCone`: the cone `wedgeCone X v = {u | ⟨u, x − v⟩ ≤ 0 for every x ∈ X}` is measurable.
* `volume_vertexWedge`, `volume_wedges_le`: the wedges have total area at most `πr²` (their directions overlap only on
  lines).
* **`volume_minkBall_le`**: for `r ≥ 0`, `area(conv X ⊕ B(r)) ≤ area(conv X) + r·per + πr²` (in `ℝ≥0∞`).
* **`planeArea_minkBall_le`**: the same as real numbers.
* `planeArea_innerCollar_le`: the inner collar bound as real numbers.

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Words -/

/-- The length of the side at `a`. -/
noncomputable def edgeLen (X : Finset ℝ²) (a : ℝ²) : ℝ := ‖polySucc X a - a‖

/-- The unit direction of the side at `a`. -/
noncomputable def edgeDir (X : Finset ℝ²) (a : ℝ²) : ℝ² := (edgeLen X a)⁻¹ • (polySucc X a - a)

/-- The rectangle of width `w` inside the side at `a`. -/
noncomputable def innerRect (X : Finset ℝ²) (a : ℝ²) (w : ℝ) : Set ℝ² :=
  frame a (edgeDir X a) ⁻¹' (Set.Icc 0 w ×ˢ Set.Icc 0 (edgeLen X a))

/-- The rectangle of width `r` outside the side at `a`. -/
noncomputable def outerRect (X : Finset ℝ²) (a : ℝ²) (r : ℝ) : Set ℝ² :=
  frame a (edgeDir X a) ⁻¹' (Set.Icc (-r) 0 ×ˢ Set.Icc 0 (edgeLen X a))

/-- The wedge of radius `r` at the corner `v`. -/
noncomputable def vertexWedge (X : Finset ℝ²) (v : ℝ²) (r : ℝ) : Set ℝ² :=
  {z | dist z v ≤ r ∧ ∀ x ∈ X, inner ℝ (z - v) (x - v) ≤ 0}

/-- The inner `w`-collar: the points of `conv X` within `w` of a side. -/
noncomputable def innerCollar (X : Finset ℝ²) (w : ℝ) : Set ℝ² :=
  {p | p ∈ convexHull ℝ (X : Set ℝ²) ∧ ∃ a ∈ X, ∃ q ∈ segment ℝ a (polySucc X a), dist p q ≤ w}

/-- `K ⊕ B(r)`: the points within `r` of a point of `K`. -/
noncomputable def minkBall (K : Set ℝ²) (r : ℝ) : Set ℝ² :=
  {p | ∃ k ∈ K, dist p k ≤ r}

/- ### Plane algebra -/

theorem inner_rot_eq_det2 (e z : ℝ²) : inner ℝ (Erdos99.rot e) z = Erdos99.det2 e z := by
  rw [Erdos99.inner_coord, rot_zero, rot_one]
  unfold Erdos99.det2
  ring

theorem norm_rot (e : ℝ²) : ‖Erdos99.rot e‖ = ‖e‖ := by
  have h1 := Erdos99.norm_sq_coord (Erdos99.rot e)
  have h2 := Erdos99.norm_sq_coord e
  rw [rot_zero, rot_one] at h1
  have h3 : ‖Erdos99.rot e‖ ^ 2 = ‖e‖ ^ 2 := by rw [h1, h2]; ring
  rw [← Real.sqrt_sq (norm_nonneg (Erdos99.rot e)), h3, Real.sqrt_sq (norm_nonneg e)]

theorem frame_decomp {e : ℝ²} (he : ‖e‖ = 1) (v : ℝ²) :
    v = inner ℝ (Erdos99.rot e) v • Erdos99.rot e + inner ℝ e v • e := by
  have h := unit_coord he
  rw [Erdos99.plane_ext_iff]
  constructor
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Erdos99.inner_coord, rot_zero, rot_one]
    linear_combination (-(v 0)) * h
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Erdos99.inner_coord, rot_zero, rot_one]
    linear_combination (-(v 1)) * h

theorem det2_smul_left (c : ℝ) (u v : ℝ²) : Erdos99.det2 (c • u) v = c * Erdos99.det2 u v := by
  simp only [Erdos99.det2, PiLp.smul_apply, smul_eq_mul]; ring

theorem det2_self (d : ℝ²) : Erdos99.det2 d d = 0 := by
  unfold Erdos99.det2; ring

theorem det2_eq_zero_of_perp {w a b : ℝ²} (hw : w ≠ 0) (h1 : inner ℝ w a = 0) (h2 : inner ℝ w b = 0) :
    Erdos99.det2 a b = 0 := by
  rw [Erdos99.inner_coord] at h1 h2
  have e0 : w 0 * Erdos99.det2 a b = 0 := by
    unfold Erdos99.det2; linear_combination (b 1) * h1 - (a 1) * h2
  have e1 : w 1 * Erdos99.det2 a b = 0 := by
    unfold Erdos99.det2; linear_combination (a 0) * h2 - (b 0) * h1
  by_contra hne
  apply hw
  rw [Erdos99.plane_ext_iff]
  refine ⟨?_, ?_⟩
  · have := (mul_eq_zero.1 e0).resolve_right hne
    simpa using this
  · have := (mul_eq_zero.1 e1).resolve_right hne
    simpa using this

/- ### Sides -/

section Sides

variable {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
include hX h3

theorem edgeLen_pos {a : ℝ²} (ha : a ∈ X) : 0 < edgeLen X a := by
  unfold edgeLen
  have hs := isSide_polySucc hX h3 ha
  exact norm_pos_iff.2 (sub_ne_zero.2 (fun h => hs.2.2.1 h.symm))

theorem norm_edgeDir {a : ℝ²} (ha : a ∈ X) : ‖edgeDir X a‖ = 1 := by
  have hl := edgeLen_pos hX h3 ha
  unfold edgeDir
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hl]
  unfold edgeLen at hl ⊢
  exact inv_mul_cancel₀ hl.ne'

theorem polySucc_sub_eq {a : ℝ²} (ha : a ∈ X) : polySucc X a - a = edgeLen X a • edgeDir X a := by
  have hl := edgeLen_pos hX h3 ha
  unfold edgeDir
  rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

theorem polySucc_polySucc_ne {b : ℝ²} (hb : b ∈ X) : polySucc X (polySucc X b) ≠ b := by
  intro h
  have h1 := isSide_polySucc hX h3 hb
  have h2 := isSide_polySucc hX h3 (polySucc_mem hX h3 hb)
  rw [h] at h2
  exact not_isSide_both hX h3 h1 h2

theorem exists_pred {b : ℝ²} (hb : b ∈ X) : ∃ a ∈ X, polySucc X a = b := by
  obtain ⟨a, ha, hab⟩ := Finset.surj_on_of_inj_on_of_card_le (s := X) (t := X)
    (fun a _ => polySucc X a) (fun a ha => polySucc_mem hX h3 ha)
    (fun a₁ a₂ ha₁ ha₂ h => polySucc_injOn hX h3 ha₁ ha₂ h) le_rfl b hb
  exact ⟨a, ha, hab.symm⟩

theorem det2_edgeDir_pos_of_mem {a c : ℝ²} (ha : a ∈ X) (hc : c ∈ X) (hca : c ≠ a)
    (hcb : c ≠ polySucc X a) : 0 < Erdos99.det2 (edgeDir X a) (c - a) := by
  have hl := edgeLen_pos hX h3 ha
  have hp := det2_pos_of_isSide hX (isSide_polySucc hX h3 ha) hc hca hcb
  unfold edgeDir
  rw [det2_smul_left]
  exact mul_pos (inv_pos.2 hl) hp

theorem det2_edgeDir_pos {b : ℝ²} (hb : b ∈ X) :
    0 < Erdos99.det2 (edgeDir X b) (edgeDir X (polySucc X b)) := by
  set c := polySucc X b with hc
  have hcX : c ∈ X := polySucc_mem hX h3 hb
  have hlc := edgeLen_pos hX h3 hcX
  have hs := isSide_polySucc hX h3 hb
  have hne1 : polySucc X c ≠ b := polySucc_polySucc_ne hX h3 hb
  have hs2 := isSide_polySucc hX h3 hcX
  have hne2 : polySucc X c ≠ c := fun h => hs2.2.2.1 h.symm
  have hp := det2_edgeDir_pos_of_mem hX h3 hb (polySucc_mem hX h3 hcX) hne1 hne2
  have e1 : edgeDir X c = (edgeLen X c)⁻¹ • ((polySucc X c - b) - (c - b)) := by
    unfold edgeDir; congr 1; abel
  have hcb : c - b = edgeLen X b • edgeDir X b := polySucc_sub_eq hX h3 hb
  rw [e1, Erdos99.det2_smul_right, Erdos99.det2_sub_right, hcb, Erdos99.det2_smul_right, det2_self]
  have := inv_pos.2 hlc
  nlinarith

end Sides

/- ### Linear bounds on `conv X` -/

theorem le_inner_of_mem_convexHullR {X : Finset ℝ²} {u : ℝ²} {c : ℝ} (h : ∀ x ∈ X, c ≤ inner ℝ u x)
    {z : ℝ²} (hz : z ∈ convexHull ℝ (X : Set ℝ²)) : c ≤ inner ℝ u z := by
  have hlin : IsLinearMap ℝ (fun w : ℝ² => inner ℝ u w) :=
    ⟨fun x y => inner_add_right u x y, fun r x => by rw [real_inner_smul_right, smul_eq_mul]⟩
  exact convexHull_min (fun w hw => h w hw) (convex_halfSpace_ge hlin c) hz

theorem inner_le_of_mem_convexHullR {X : Finset ℝ²} {u : ℝ²} {c : ℝ} (h : ∀ x ∈ X, inner ℝ u x ≤ c)
    {z : ℝ²} (hz : z ∈ convexHull ℝ (X : Set ℝ²)) : inner ℝ u z ≤ c := by
  have hlin : IsLinearMap ℝ (fun w : ℝ² => inner ℝ u w) :=
    ⟨fun x y => inner_add_right u x y, fun r x => by rw [real_inner_smul_right, smul_eq_mul]⟩
  exact convexHull_min (fun w hw => h w hw) (convex_halfSpace_le hlin c) hz

theorem depth_nonneg {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {b : ℝ²} (hb : b ∈ X)
    {p : ℝ²} (hp : p ∈ convexHull ℝ (X : Set ℝ²)) : 0 ≤ inner ℝ (Erdos99.rot (edgeDir X b)) (p - b) := by
  have hl := edgeLen_pos hX h3 hb
  have hx : ∀ x ∈ X, inner ℝ (Erdos99.rot (edgeDir X b)) b ≤ inner ℝ (Erdos99.rot (edgeDir X b)) x := by
    intro x hxX
    have h1 : 0 ≤ inner ℝ (Erdos99.rot (edgeDir X b)) (x - b) := by
      rw [inner_rot_eq_det2]
      unfold edgeDir
      rw [det2_smul_left]
      exact mul_nonneg (inv_nonneg.2 hl.le) ((isSide_polySucc hX h3 hb).2.2.2 x hxX)
    rw [inner_sub_right] at h1
    linarith
  have := le_inner_of_mem_convexHullR hx hp
  rw [inner_sub_right]
  linarith

/- ### The inner collar -/

theorem innerCollar_subset {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (w : ℝ) :
    innerCollar X w ⊆ ⋃ a ∈ X, innerRect X a w := by
  rintro p ⟨hpK, a, ha, q, hq, hpq⟩
  set D : ℝ² → ℝ := fun b => inner ℝ (Erdos99.rot (edgeDir X b)) (p - b) with hD
  have hD0 : ∀ b ∈ X, 0 ≤ D b := fun b hb => depth_nonneg hX h3 hb hpK
  have hDa : D a ≤ w := by
    rw [segment_eq_image'] at hq
    obtain ⟨θ, -, rfl⟩ := hq
    have e1 : p - a = (p - (a + θ • (polySucc X a - a))) + θ • (edgeLen X a • edgeDir X a) := by
      rw [← polySucc_sub_eq hX h3 ha]; abel
    have e2 : D a = inner ℝ (Erdos99.rot (edgeDir X a)) (p - (a + θ • (polySucc X a - a))) := by
      simp only [hD]
      rw [e1, inner_add_right, inner_smul_right, inner_smul_right, inner_rot_self]
      ring
    rw [e2]
    have h1 := real_inner_le_norm (Erdos99.rot (edgeDir X a)) (p - (a + θ • (polySucc X a - a)))
    rw [norm_rot, norm_edgeDir hX h3 ha, one_mul, ← dist_eq_norm] at h1
    linarith
  have hne : X.Nonempty := ⟨a, ha⟩
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image X D hne
  set e := edgeDir X b with he
  set ℓ := edgeLen X b with hℓ
  have heu : ‖e‖ = 1 := norm_edgeDir hX h3 hb
  set t := D b with ht
  set x := inner ℝ e (p - b) with hx
  have ht0 : 0 ≤ t := hD0 b hb
  have htw : t ≤ w := (hbmin a ha).trans hDa
  have hdec : p - b = t • Erdos99.rot e + x • e := frame_decomp heu (p - b)
  -- the foot `q* = p - t • rot e` satisfies every side's inequality
  have hfoot : ∀ c ∈ X, 0 ≤ inner ℝ (Erdos99.rot (edgeDir X c)) ((p - t • Erdos99.rot e) - c) := by
    intro c hc
    have h1 : (p - t • Erdos99.rot e) - c = (p - c) - t • Erdos99.rot e := by abel
    rw [h1, inner_sub_right, inner_smul_right]
    have h2 := real_inner_le_norm (Erdos99.rot (edgeDir X c)) (Erdos99.rot e)
    rw [norm_rot, norm_rot, norm_edgeDir hX h3 hc, heu, one_mul] at h2
    have h3' : t ≤ D c := hbmin c hc
    have h4 : D c = inner ℝ (Erdos99.rot (edgeDir X c)) (p - c) := rfl
    nlinarith
  have hq0 : (p - t • Erdos99.rot e) - b = x • e := by
    rw [sub_right_comm, hdec]; abel
  have hxℓ : x ≤ ℓ := by
    by_contra hgt
    push_neg at hgt
    set c := polySucc X b with hc
    have hcX : c ∈ X := polySucc_mem hX h3 hb
    have hcb : c - b = ℓ • e := polySucc_sub_eq hX h3 hb
    have e1 : (p - t • Erdos99.rot e) - c = (x - ℓ) • e := by
      have : (p - t • Erdos99.rot e) - c = ((p - t • Erdos99.rot e) - b) - (c - b) := by abel
      rw [this, hq0, hcb, sub_smul]
    have h1 := hfoot c hcX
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
    have e1 : (p - t • Erdos99.rot e) - a' = x • e + edgeLen X a' • edgeDir X a' := by
      have : (p - t • Erdos99.rot e) - a' = ((p - t • Erdos99.rot e) - b) + (b - a') := by abel
      rw [this, hq0, hba]
    have h1 := hfoot a' ha'
    rw [e1, inner_add_right, inner_smul_right, inner_smul_right, inner_rot_self, inner_rot_eq_det2] at h1
    have h2 : 0 < Erdos99.det2 (edgeDir X a') e := by
      have h2' := det2_edgeDir_pos hX h3 ha'
      rw [hab] at h2'
      exact h2'
    nlinarith
  refine Set.mem_biUnion hb ?_
  show frame b e p ∈ Set.Icc 0 w ×ˢ Set.Icc 0 ℓ
  exact ⟨⟨ht0, htw⟩, ⟨hx0, hxℓ⟩⟩

theorem volume_innerCollar_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {w : ℝ}
    (hw : 0 ≤ w) :
    MeasureTheory.volume (innerCollar X w) ≤ ENNReal.ofReal (w * cornerPerimeter X) := by
  calc MeasureTheory.volume (innerCollar X w) ≤ MeasureTheory.volume (⋃ a ∈ X, innerRect X a w) :=
        MeasureTheory.measure_mono (innerCollar_subset hX h3 w)
    _ ≤ ∑ a ∈ X, MeasureTheory.volume (innerRect X a w) := MeasureTheory.measure_biUnion_finset_le _ _
    _ = ∑ a ∈ X, ENNReal.ofReal (w * edgeLen X a) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        unfold innerRect
        rw [volume_frame_rect (norm_edgeDir hX h3 ha) a hw (edgeLen_pos hX h3 ha).le]
        congr 1; ring
    _ = ENNReal.ofReal (w * cornerPerimeter X) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a ha => mul_nonneg hw (edgeLen_pos hX h3 ha).le),
          ← Finset.mul_sum]
        rfl

theorem planeArea_innerCollar_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {w : ℝ}
    (hw : 0 ≤ w) : planeArea (innerCollar X w) ≤ w * cornerPerimeter X := by
  have hp : 0 ≤ cornerPerimeter X := Finset.sum_nonneg fun a _ => norm_nonneg _
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hw hp) (volume_innerCollar_le hX h3 hw)

/- ### Steiner's bound -/

theorem face_of_max {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {w q : ℝ²} (hw : w ≠ 0)
    (hq : q ∈ convexHull ℝ (X : Set ℝ²)) (hmax : ∀ x ∈ X, inner ℝ w x ≤ inner ℝ w q) :
    q ∈ X ∨ ∃ a ∈ X, ∃ θ ∈ Set.Icc (0 : ℝ) 1, q = a + θ • (polySucc X a - a) ∧
      inner ℝ w (polySucc X a - a) = 0 := by
  obtain ⟨wt, hwt0, hwt1, hwtq⟩ := Finset.mem_convexHull'.1 hq
  set m := inner ℝ w q with hm
  have hsum0 : ∑ y ∈ X, wt y * (m - inner ℝ w y) = 0 := by
    have h1 : ∑ y ∈ X, wt y * inner ℝ w y = m := by
      rw [hm, ← hwtq, inner_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [inner_smul_right]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt1, one_mul, h1, sub_self]
  have hz : ∀ y ∈ X, wt y * (m - inner ℝ w y) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => mul_nonneg (hwt0 y hy)
      (sub_nonneg.2 (hmax y hy)))).1 hsum0
  set M := X.filter (fun y => inner ℝ w y = m) with hM
  have hout : ∀ y ∈ X, y ∉ M → wt y = 0 := by
    intro y hy hyM
    have hne : m - inner ℝ w y ≠ 0 := by
      intro h; apply hyM; rw [hM, Finset.mem_filter]; exact ⟨hy, by linarith⟩
    exact (mul_eq_zero.1 (hz y hy)).resolve_right hne
  have hqM : ∑ y ∈ M, wt y • y = q := by
    rw [hM, Finset.sum_filter_of_ne (fun y hy h => ?_), hwtq]
    by_contra hne
    exact h (by rw [hout y hy (by rw [hM, Finset.mem_filter]; exact fun h' => hne h'.2), zero_smul])
  have hwtM : ∑ y ∈ M, wt y = 1 := by
    rw [hM, Finset.sum_filter_of_ne (fun y hy h => ?_), hwt1]
    by_contra hne
    exact h (hout y hy (by rw [hM, Finset.mem_filter]; exact fun h' => hne h'.2))
  have hMX : M ⊆ X := Finset.filter_subset _ _
  have hMm : ∀ y ∈ M, inner ℝ w y = m := fun y hy => (Finset.mem_filter.1 hy).2
  have hMne : M.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hwtM
    exact zero_ne_one hwtM
  obtain ⟨v, hv⟩ := hMne
  by_cases hsing : ∀ y ∈ M, y = v
  · left
    have hMs : M = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, hsing⟩
    rw [hMs, Finset.sum_singleton] at hwtM hqM
    rw [← hqM, hwtM, one_smul]
    exact hMX hv
  · right
    push_neg at hsing
    obtain ⟨v', hv', hvv'⟩ := hsing
    have hhv := hullVertices_eq hX
    -- no third point
    have hthird : ∀ y ∈ M, y = v ∨ y = v' := by
      intro y hy
      by_contra hno
      push_neg at hno
      have hdet : Erdos99.det2 (v' - v) (y - v) = 0 := by
        apply det2_eq_zero_of_perp hw
        · rw [inner_sub_right, hMm v' hv', hMm v hv, sub_self]
        · rw [inner_sub_right, hMm y hy, hMm v hv, sub_self]
      exact Erdos99.hullVertices_not_collinear (X := X) (by rw [hhv]; exact hMX hv) (by rw [hhv]; exact hMX hv')
        (by rw [hhv]; exact hMX hy) hvv'.symm (Ne.symm hno.1) (fun h => hno.2 h.symm) hdet
    have hMpair : M = {v, v'} := by
      ext y
      constructor
      · intro hy
        rcases hthird y hy with rfl | rfl <;> simp
      · intro hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact hv
        · rw [Finset.mem_singleton.1 hy']; exact hv'
    have hvne : v ≠ v' := hvv'.symm
    rw [hMpair, Finset.sum_pair hvne] at hwtM hqM
    have hperp : inner ℝ w (v' - v) = 0 := by rw [inner_sub_right, hMm v' hv', hMm v hv, sub_self]
    -- the side orientation
    have hall : ∀ c ∈ X, inner ℝ w (c - v) ≤ 0 := by
      intro c hc; rw [inner_sub_right, hMm v hv]; have := hmax c hc; linarith
    have hall' : ∀ c ∈ X, inner ℝ w (c - v') ≤ 0 := by
      intro c hc; rw [inner_sub_right, hMm v' hv']; have := hmax c hc; linarith
    have key : ∀ t z : ℝ², inner ℝ w t = 0 →
        Erdos99.det2 t z * (w 0 ^ 2 + w 1 ^ 2) = -(Erdos99.det2 w t * inner ℝ w z) := by
      intro t z ht
      rw [Erdos99.inner_coord] at ht ⊢
      unfold Erdos99.det2
      linear_combination (w 0 * z 1 - w 1 * z 0) * ht
    have hw2 : 0 < w 0 ^ 2 + w 1 ^ 2 := by
      by_contra hle
      push_neg at hle
      have a0 : w 0 ^ 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have a1 : w 1 ^ 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have b0 : w 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 a0
      have b1 : w 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 a1
      exact hw (Erdos99.plane_ext_iff.2 ⟨by simpa using b0, by simpa using b1⟩)
    have hs : Erdos99.det2 w (v' - v) ≠ 0 := by
      intro hs0
      have hp := hperp
      rw [Erdos99.inner_coord] at hp
      unfold Erdos99.det2 at hs0
      have ht0 : (w 0 ^ 2 + w 1 ^ 2) * (v' - v) 0 = 0 := by
        linear_combination (w 0) * hp - (w 1) * hs0
      have ht1 : (w 0 ^ 2 + w 1 ^ 2) * (v' - v) 1 = 0 := by
        linear_combination (w 1) * hp + (w 0) * hs0
      have e0 := (mul_eq_zero.1 ht0).resolve_left hw2.ne'
      have e1 := (mul_eq_zero.1 ht1).resolve_left hw2.ne'
      apply hvne
      have : v' - v = 0 := Erdos99.plane_ext_iff.2 ⟨by simpa using e0, by simpa using e1⟩
      exact (sub_eq_zero.1 this).symm
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · -- the side runs from v' to v
      have hside : IsSide X v' v := by
        refine ⟨hMX hv', hMX hv, hvv', fun c hc => ?_⟩
        have hperp' : inner ℝ w (v - v') = 0 := by
          rw [inner_sub_right, hMm v' hv', hMm v hv, sub_self]
        have h1 := key (v - v') (c - v') hperp'
        have h2 : Erdos99.det2 w (v - v') = -Erdos99.det2 w (v' - v) := by
          simp only [Erdos99.det2, PiLp.sub_apply]; ring
        have h3' := hall' c hc
        nlinarith
      have hsucc : polySucc X v' = v :=
        IsSide.succ_unique hX (isSide_polySucc hX h3 (hMX hv')) hside
      refine ⟨v', hMX hv', wt v, ⟨hwt0 v (hMX hv), ?_⟩, ?_, ?_⟩
      · have := hwt0 v' (hMX hv'); linarith
      · rw [hsucc, ← hqM]
        have : wt v' = 1 - wt v := by linarith
        rw [this]; module
      · rw [hsucc, inner_sub_right, hMm v' hv', hMm v hv, sub_self]
    · have hside : IsSide X v v' := by
        refine ⟨hMX hv, hMX hv', hvne, fun c hc => ?_⟩
        have h1 := key (v' - v) (c - v) hperp
        have h3' := hall c hc
        nlinarith
      have hsucc : polySucc X v = v' :=
        IsSide.succ_unique hX (isSide_polySucc hX h3 (hMX hv)) hside
      refine ⟨v, hMX hv, wt v', ⟨hwt0 v' (hMX hv'), ?_⟩, ?_, ?_⟩
      · have := hwt0 v (hMX hv); linarith
      · rw [hsucc, ← hqM]
        have : wt v = 1 - wt v' := by linarith
        rw [this]; module
      · rw [hsucc]; exact hperp

theorem exists_nearest {X : Finset ℝ²} (hne : X.Nonempty) (p : ℝ²) :
    ∃ q ∈ convexHull ℝ (X : Set ℝ²), (∀ z ∈ convexHull ℝ (X : Set ℝ²), ‖p - q‖ ≤ ‖p - z‖) ∧
      ∀ z ∈ convexHull ℝ (X : Set ℝ²), inner ℝ (p - q) (z - q) ≤ 0 := by
  set K := convexHull ℝ (X : Set ℝ²)
  have hK : IsCompact K := X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKne : K.Nonempty := (hne.to_set).convexHull
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hKne (continuous_const.sub continuous_id).norm.continuousOn
  have hmin' : ∀ z ∈ K, ‖p - q‖ ≤ ‖p - z‖ := fun z hz => hmin hz
  refine ⟨q, hq, hmin', ?_⟩
  have hinf : ‖p - q‖ = ⨅ z : K, ‖p - z‖ := by
    have : Nonempty K := ⟨⟨q, hq⟩⟩
    apply le_antisymm
    · exact le_ciInf fun z => hmin' z.1 z.2
    · have hbdd : BddBelow (Set.range fun z : K => ‖p - (z : ℝ²)‖) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact norm_nonneg _
      exact ciInf_le hbdd ⟨q, hq⟩
  exact (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hq).1 hinf

theorem minkBall_subset {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {r : ℝ} :
    minkBall (convexHull ℝ (X : Set ℝ²)) r ⊆
      convexHull ℝ (X : Set ℝ²) ∪ (⋃ a ∈ X, outerRect X a r) ∪ (⋃ v ∈ X, vertexWedge X v r) := by
  rintro p ⟨k, hk, hpk⟩
  by_cases hpK : p ∈ convexHull ℝ (X : Set ℝ²)
  · exact Or.inl (Or.inl hpK)
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨q, hq, hmin, hvar⟩ := exists_nearest hne p
  set w := p - q with hwdef
  have hw0 : w ≠ 0 := by
    intro h; apply hpK; rw [sub_eq_zero.1 h]; exact hq
  have hwr : ‖w‖ ≤ r := (hmin k hk).trans (by rw [← dist_eq_norm]; exact hpk)
  have hmax : ∀ x ∈ X, inner ℝ w x ≤ inner ℝ w q := by
    intro x hx
    have := hvar x (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
    rw [inner_sub_right] at this
    linarith
  rcases face_of_max hX h3 hw0 hq hmax with hqX | ⟨a, ha, θ, ⟨hθ0, hθ1⟩, hqa, hperp⟩
  · right
    refine Set.mem_biUnion hqX ⟨?_, fun x hx => hvar x (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))⟩
    rw [dist_eq_norm]; exact hwr
  · left; right
    refine Set.mem_biUnion ha ?_
    set e := edgeDir X a with he
    have heu : ‖e‖ = 1 := norm_edgeDir hX h3 ha
    have hl := edgeLen_pos hX h3 ha
    have hd : polySucc X a - a = edgeLen X a • e := polySucc_sub_eq hX h3 ha
    have hwe : inner ℝ e w = 0 := by
      rw [hd, inner_smul_right] at hperp
      rw [real_inner_comm]
      exact (mul_eq_zero.1 hperp).resolve_left hl.ne'
    have hpa : p - a = w + (θ * edgeLen X a) • e := by
      rw [hwdef, hqa, hd, smul_smul]; abel
    show frame a e p ∈ Set.Icc (-r) 0 ×ˢ Set.Icc 0 (edgeLen X a)
    have c1 : inner ℝ (Erdos99.rot e) (p - a) = inner ℝ (Erdos99.rot e) w := by
      rw [hpa, inner_add_right, inner_smul_right, inner_rot_self, mul_zero, add_zero]
    have c2 : inner ℝ e (p - a) = θ * edgeLen X a := by
      rw [hpa, inner_add_right, inner_smul_right, hwe, real_inner_self_eq_norm_sq, heu]; ring
    -- the sign of the normal component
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
    have hsign : inner ℝ (Erdos99.rot e) w ≤ 0 := by
      have h1 : inner ℝ w (c - a) = inner ℝ (Erdos99.rot e) w * Erdos99.det2 e (c - a) := by
        conv_lhs => rw [hdecw]
        rw [real_inner_smul_left, inner_rot_eq_det2 e (c - a)]
      rw [h1] at hwc
      by_contra hgt
      push_neg at hgt
      have := mul_pos hgt hpos
      linarith
    have hlow : -r ≤ inner ℝ (Erdos99.rot e) w := by
      have h1 := real_inner_le_norm (Erdos99.rot e) (-w)
      rw [inner_neg_right, norm_rot, heu, one_mul, norm_neg] at h1
      linarith
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show -r ≤ inner ℝ (Erdos99.rot e) (p - a)
      rw [c1]; exact hlow
    · show inner ℝ (Erdos99.rot e) (p - a) ≤ 0
      rw [c1]; exact hsign
    · show 0 ≤ inner ℝ e (p - a)
      rw [c2]; exact mul_nonneg hθ0 hl.le
    · show inner ℝ e (p - a) ≤ edgeLen X a
      rw [c2]; nlinarith

/-- The cone of the wedge at `v`. -/
noncomputable def wedgeCone (X : Finset ℝ²) (v : ℝ²) : Set ℝ² := {u | ∀ x ∈ X, inner ℝ u (x - v) ≤ 0}

theorem measurableSet_wedgeCone (X : Finset ℝ²) (v : ℝ²) : MeasurableSet (wedgeCone X v) := by
  have : wedgeCone X v = ⋂ x ∈ X, {u : ℝ² | inner ℝ u (x - v) ≤ 0} := by
    ext u; simp [wedgeCone]
  rw [this]
  refine Finset.measurableSet_biInter X fun x _ => ?_
  exact (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet

theorem volume_vertexWedge (X : Finset ℝ²) (v : ℝ²) (r : ℝ) :
    MeasureTheory.volume (vertexWedge X v r) =
      MeasureTheory.volume (Metric.closedBall (0 : ℝ²) r ∩ wedgeCone X v) := by
  have : vertexWedge X v r = (fun z => z - v) ⁻¹' (Metric.closedBall (0 : ℝ²) r ∩ wedgeCone X v) := by
    ext z
    simp only [vertexWedge, wedgeCone, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff,
      mem_closedBall_zero_iff, dist_eq_norm]
  rw [this]
  exact (MeasureTheory.measurePreserving_sub_right _ v).measure_preimage
    (Metric.isClosed_closedBall.measurableSet.inter (measurableSet_wedgeCone X v)).nullMeasurableSet

theorem volume_wedges_le (X : Finset ℝ²) {r : ℝ} (hr : 0 ≤ r) :
    ∑ v ∈ X, MeasureTheory.volume (vertexWedge X v r) ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  simp_rw [volume_vertexWedge]
  have hd : (X : Set ℝ²).Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume)
      fun v => Metric.closedBall (0 : ℝ²) r ∩ wedgeCone X v) := by
    intro v hv v' hv' hvv'
    show MeasureTheory.volume ((Metric.closedBall (0 : ℝ²) r ∩ wedgeCone X v) ∩
      (Metric.closedBall (0 : ℝ²) r ∩ wedgeCone X v')) = 0
    set S : Submodule ℝ ℝ² := (Submodule.span ℝ {v' - v})ᗮ
    have hS : S ≠ ⊤ := by
      intro h
      have hmem : v' - v ∈ S := by rw [h]; exact Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at hmem
      have : v' - v = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hmem)
      exact hvv' (sub_eq_zero.1 this).symm
    apply MeasureTheory.measure_mono_null _ (MeasureTheory.Measure.addHaar_submodule _ S hS)
    rintro u ⟨⟨-, hu1⟩, ⟨-, hu2⟩⟩
    show u ∈ S
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    have a1 := hu1 v' hv'
    have a2 := hu2 v hv
    have a3 : inner ℝ u (v - v') = -inner ℝ u (v' - v) := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hm : ∀ v ∈ X, MeasureTheory.NullMeasurableSet (Metric.closedBall (0 : ℝ²) r ∩ wedgeCone X v)
      MeasureTheory.volume := fun v _ =>
    (Metric.isClosed_closedBall.measurableSet.inter (measurableSet_wedgeCone X v)).nullMeasurableSet
  rw [← MeasureTheory.measure_biUnion_finset₀ hd hm]
  calc MeasureTheory.volume (⋃ v ∈ X, Metric.closedBall (0 : ℝ²) r ∩ wedgeCone X v)
      ≤ MeasureTheory.volume (Metric.closedBall (0 : ℝ²) r) :=
        MeasureTheory.measure_mono (Set.iUnion₂_subset fun v _ => Set.inter_subset_left)
    _ = ENNReal.ofReal (Real.pi * r ^ 2) := by
        rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr,
          ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- **Steiner's bound for a convex polygon:** for `r ≥ 0`,
`area(conv X ⊕ B(r)) ≤ area(conv X) + r·per + πr²`. -/
theorem volume_minkBall_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume (minkBall (convexHull ℝ (X : Set ℝ²)) r) ≤
      MeasureTheory.volume (convexHull ℝ (X : Set ℝ²)) +
        ENNReal.ofReal (r * cornerPerimeter X + Real.pi * r ^ 2) := by
  have hR : MeasureTheory.volume (⋃ a ∈ X, outerRect X a r) ≤ ENNReal.ofReal (r * cornerPerimeter X) := by
    calc MeasureTheory.volume (⋃ a ∈ X, outerRect X a r) ≤ ∑ a ∈ X, MeasureTheory.volume (outerRect X a r) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ a ∈ X, ENNReal.ofReal (r * edgeLen X a) := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          unfold outerRect
          rw [volume_frame_rect (norm_edgeDir hX h3 ha) a (by linarith) (edgeLen_pos hX h3 ha).le]
          congr 1; ring
      _ = ENNReal.ofReal (r * cornerPerimeter X) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun a ha => mul_nonneg hr (edgeLen_pos hX h3 ha).le),
            ← Finset.mul_sum]
          rfl
  have hW : MeasureTheory.volume (⋃ v ∈ X, vertexWedge X v r) ≤ ENNReal.ofReal (Real.pi * r ^ 2) :=
    (MeasureTheory.measure_biUnion_finset_le _ _).trans (volume_wedges_le X hr)
  have hp : 0 ≤ cornerPerimeter X := Finset.sum_nonneg fun a _ => norm_nonneg _
  calc MeasureTheory.volume (minkBall (convexHull ℝ (X : Set ℝ²)) r)
      ≤ MeasureTheory.volume (convexHull ℝ (X : Set ℝ²) ∪ (⋃ a ∈ X, outerRect X a r) ∪
          (⋃ v ∈ X, vertexWedge X v r)) := MeasureTheory.measure_mono (minkBall_subset hX h3)
    _ ≤ MeasureTheory.volume (convexHull ℝ (X : Set ℝ²)) + MeasureTheory.volume (⋃ a ∈ X, outerRect X a r) +
          MeasureTheory.volume (⋃ v ∈ X, vertexWedge X v r) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ MeasureTheory.volume (convexHull ℝ (X : Set ℝ²)) + ENNReal.ofReal (r * cornerPerimeter X) +
          ENNReal.ofReal (Real.pi * r ^ 2) := add_le_add (add_le_add le_rfl hR) hW
    _ = MeasureTheory.volume (convexHull ℝ (X : Set ℝ²)) +
          ENNReal.ofReal (r * cornerPerimeter X + Real.pi * r ^ 2) := by
        rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg hr hp) (by positivity)]

theorem planeArea_minkBall_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {r : ℝ}
    (hr : 0 ≤ r) :
    planeArea (minkBall (convexHull ℝ (X : Set ℝ²)) r) ≤
      planeArea (convexHull ℝ (X : Set ℝ²)) + r * cornerPerimeter X + Real.pi * r ^ 2 := by
  have hp : 0 ≤ cornerPerimeter X := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hfin : MeasureTheory.volume (convexHull ℝ (X : Set ℝ²)) ≠ ⊤ :=
    ((X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top).ne
  have h := volume_minkBall_le hX h3 hr
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)] at h
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  unfold planeArea
  linarith

end Erdos99Lean
