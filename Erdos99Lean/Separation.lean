module

public import Erdos99Lean.DiscLaw

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the separation law `WALLS2:Z3` and the rim width `WALLS2:Z5′`

Workspace file `data/erdos-99/lean/Erdos99Lean/Separation.lean` (stage 3, fourth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: `EstablishedExternalResults.drawing`, `faces`, `edgeSeg`,
`isClosed_drawing`, `isOpen_face`, `mem_faces_iff`, `edgeSeg_mk`, and `Erdos99.exists_side_of_frontier`,
`Erdos99.side_pos`, `Erdos99.wc_im_of_mem_segment`, `Erdos99.three_le_card_of_interior`,
`Erdos99.face_subset_compl`, `Erdos99.face_eq_component`, `Erdos99.subset_face`,
`Erdos99.boundedFace_subset_hull`, `Erdos99.cUnitEdges_isPlaneGraph`, `Erdos99.cVerts_image_symm`,
`Erdos99.mem_cVerts`. None is stated with `Core01`'s redefined `Erdos99.IsOptimal`, and none is one of
the 30 trap declarations of `Core03`. Push 1's `mem_diamPoints_iff_extremePoint` (itself from the
Factory's `mem_hullVertices_skeleton_iff`) gives `SCOPE_G3o:L3` for lex-minimal optima; push 1's
`IsNormalForm.not_in_closed_half_plane` and the Factory's `E99.Skeleton.exists_support_of_mem_frontier`
give it for every set in normal form.

## Setting and words

`A` is a pinned finite set (`IsPinned`, implied by normal form) with minimum distance at least 1 and
no unit triangle; `C = core A`, `T = diamPoints A`, `u = |unitEdges A|`, `ρ₀ = √(2u + 1/4)` (Z2′).
`G` is the unit graph on `C`, drawn in `ℂ` through `Erdos99.toC`; a face is a member of
`coreFaces A`; `P` is the corner set of a bounded face `F` (`IsFacePolygon A F P`).

* `coreDrawingR A`: the drawing of `G` in `ℝ²`: the core points and the closed unit segments between
  core points (`mem_coreDrawingR`).
* `IsFirstHit D z₁ z₂ y`: `y` is the first point of the segment `[z₁, z₂]`, from `z₁`, in the set
  `D`: `y ∈ [z₁, z₂]`, `y ∈ D`, and no other point of `[z₁, y]` is in `D`.
* Open discs are `Metric.ball z ρ`. The disc misses `G` is `∀ x ∈ ball z ρ, x ∉ coreDrawingR A`.
* `Q = conv T` (the prose's `P` in Z5′) and the depth of `z` is `infDist z (frontier Q)`.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z3` (separation law) when the face holding the first disc's centre is bounded
  (`IsPinned.separation_law`, `IsPinned.separation_bound`, normal-form versions), and its
  corollary (a) for two bounded faces (`IsPinned.two_fat_faces`, `IsPinned.two_fat_faces_lt`) and
  for a bounded face and a disc of `conv A` off it (`IsPinned.fat_face_and_disc_lt`). The case where
  both centres lie in the outer face, and corollary (b), are not covered.
* `WALLS2:Z5′` (rim width in case (H)) (`IsPinned.rim_width`, `IsNormalForm.rim_width`, and
  `IsNormalForm.rim_width_core`, `IsLexMinimalOptimum.rim_width` for every core point).
* `SCOPE_G3o:L3` (C ⊆ conv T) for every set in normal form
  (`IsNormalForm.core_subset_convexHull_diamPoints`), and for lex-minimal optima by a second route
  (`IsLexMinimalOptimum.core_subset_convexHull_diamPoints`).
* T0 (`WALLS2` Z0.3): no diametral point lies in the interior of `conv A`, for every finite `A`
  (`diamPoint_not_mem_interior_convexHull`).

## Theorems, in plain words

Transport and frontiers:
* `toC_mem_segment_iff`, `toC_mem_convexHull_iff`, `toC_mem_convexHull_cornersR`: `toC` maps
  segments to segments and convex hulls to convex hulls.
* `IsFacePolygon.closure_eq`: the closure of a face with a face polygon is `conv P`.
* `IsFacePolygon.frontier_eq_hull_diff`: its frontier is `conv P` minus its interior.
* `IsFacePolygon.frontier_eq_sides`: **its frontier is the union of its sides** (closed segments
  between `a` and `b` with `IsCSide P a b`).
* `IsFacePolygon.mem_frontier_iff`, `IsFacePolygon.onSide_of_mem_frontier`: in `ℝ²` words,
  `toC y ∈ frontier F ↔ OnSide P y`.
* `meets_frontier_of_isPreconnected`: a preconnected set meeting `t` and its complement meets the
  frontier of `t`.
The drawing and the faces:
* `mem_coreDrawingR`, `isClosed_coreDrawingR`: membership; the drawing is closed.
* `not_mem_coreDrawingR_of_mem_face`: a face misses the drawing.
* `exists_mem_coreFace`, `coreFace_eq`, `existsUnique_coreFace`: a point off the drawing lies in
  exactly one face.
* `subset_coreFace`: a preconnected set missing the drawing and meeting a face lies in that face.
The first point of a segment on the drawing:
* `exists_isFirstHit`: if `[z₁, z₂]` meets a closed set, it has a first point there.
* `IsFirstHit.mem_frontier`: if `z₁` lies in a face `F`, the first point of `[z₁, z₂]` on the
  drawing lies on the frontier of `F`.
T0 and discs:
* `diamPoint_not_mem_interior_convexHull`: T0.
* `ball_subset_of_mem_segment`: a disc centred on `[z₁, z₂]` lies in every convex set holding the two
  discs of the same radius at the ends (the stadium).
* `two_mul_le_diam_of_ball_subset`, `IsFacePolygon.four_mul_le_card`: a face holding an open disc of
  radius `ρ` has two corners `2ρ` apart, so `|P| ≥ 4ρ`.
`WALLS2:Z3`:
* `IsPinned.separation_law`: stated below; `IsNormalForm.separation_law`.
* `IsPinned.separation_bound`, `IsNormalForm.separation_bound`: `ρ² ≤ 4|C| - 31/4`.
* `IsPinned.two_fat_faces`, `IsPinned.two_fat_faces_lt`, `IsNormalForm.two_fat_faces_lt`:
  corollary (a), first clause (two different bounded faces).
* `IsPinned.fat_face_and_disc_lt`, `IsNormalForm.fat_face_and_disc_lt`: corollary (a), second clause
  (a bounded face and a disc of `conv A` centred off it, e.g. a bay or a cap).
* `mem_convexHull_of_mem_boundedFace`: a point of a bounded face lies in `conv C` (from the
  Factory lemma `boundedFace_subset_hull`).
Depth and `WALLS2:Z5′`:
* `ball_subset_of_le_infDist_frontier`, `le_infDist_frontier_of_ball_subset`: depth at least `r` in
  `Q` means the open disc of radius `r` lies in `Q`.
* `le_infDist_frontier_of_mem_segment`: in a convex `Q`, depth on a segment is at least the smaller
  depth of its ends (the superlevel sets of depth are convex).
* `diamPoints_subset_frontier`: `T` lies on the frontier of `Q = conv T` (from T0).
* `diamPoints_nonempty`: a non-empty set has a diametral point.
* `rho0_lt`: `ρ₀ < 2√|C|`.
* `IsPinned.rim_width`, `IsNormalForm.rim_width`, `IsLexMinimalOptimum.rim_width`: `WALLS2:Z5′`.
* `IsLexMinimalOptimum.core_subset_convexHull_diamPoints`: `SCOPE_G3o:L3` for lex-minimal optima.
* `IsNormalForm.diamPoint_of_extremePoint_core`: in normal form, a core point extreme in `conv C` is
  diametral.
* `IsNormalForm.core_subset_convexHull_diamPoints`: `SCOPE_G3o:L3` for every set in normal form.
* `IsNormalForm.rim_width_core`: `WALLS2:Z5′` for every set in normal form, every core point
  included, with `ρ₀ < 2√|C|`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Transport `ℝ² → ℂ` of segments and convex hulls -/

theorem toC_mem_segment_iff (a b y : ℝ²) :
    Erdos99.toC y ∈ segment ℝ (Erdos99.toC a) (Erdos99.toC b) ↔ y ∈ segment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, h⟩
    refine ⟨s, t, hs, ht, hst, Erdos99.toC.injective ?_⟩
    rw [map_add, map_smul, map_smul]
    exact h
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s, t, hs, ht, hst, by rw [map_add, map_smul, map_smul]⟩

theorem toC_mem_convexHull_iff (X : Finset ℝ²) (x : ℝ²) :
    Erdos99.toC x ∈ convexHull ℝ (Erdos99.cVerts X : Set ℂ) ↔ x ∈ convexHull ℝ (X : Set ℝ²) := by
  have h := LinearMap.image_convexHull (Erdos99.toC.toLinearEquiv.toLinearMap) (X : Set ℝ²)
  have himg : (Erdos99.cVerts X : Set ℂ) =
      Erdos99.toC.toLinearEquiv.toLinearMap '' (X : Set ℝ²) := by
    unfold Erdos99.cVerts
    rw [Finset.coe_image]
    rfl
  rw [himg, ← h]
  constructor
  · rintro ⟨w, hw, hwx⟩
    have hwx' : Erdos99.toC w = Erdos99.toC x := hwx
    rw [Erdos99.toC.injective hwx'] at hw
    exact hw
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem toC_mem_convexHull_cornersR (P : Finset ℂ) (x : ℝ²) :
    Erdos99.toC x ∈ convexHull ℝ (P : Set ℂ) ↔ x ∈ convexHull ℝ (cornersR P : Set ℝ²) := by
  have h := toC_mem_convexHull_iff (cornersR P) x
  have hc : Erdos99.cVerts (cornersR P) = P := Erdos99.cVerts_image_symm P
  rwa [hc] at h

/- ### The frontier of a bounded face is the union of its sides -/

/-- The closure of a face with a face polygon `P` is the convex hull of `P`. -/
theorem IsFacePolygon.closure_eq {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    closure F = convexHull ℝ (P : Set ℂ) := by
  rw [hP.2.2.1, (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    (hP.nonempty_interior hF), (P.finite_toSet.isClosed_convexHull ℝ).closure_eq]

theorem IsFacePolygon.frontier_eq_hull_diff {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    frontier F = convexHull ℝ (P : Set ℂ) \ interior (convexHull ℝ (P : Set ℂ)) := by
  rw [← closure_sdiff_interior, hP.closure_eq hF, hP.2.2.1, interior_interior]

/-- **The frontier of a face with a face polygon is the union of its sides**: the points of the
closed segments `[a, b]` with `IsCSide P a b`. -/
theorem IsFacePolygon.frontier_eq_sides {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    frontier F = {z : ℂ | ∃ a b : ℂ, Erdos99.IsCSide P a b ∧ z ∈ segment ℝ a b} := by
  rw [hP.frontier_eq_hull_diff hF]
  have hint := hP.nonempty_interior hF
  ext z
  constructor
  · rintro ⟨hzK, hzi⟩
    by_cases hzP : z ∈ P
    · have h3 : 3 ≤ (cornersR P).card := by
        rw [card_cornersR]
        exact Erdos99.three_le_card_of_interior hint
      have hzX : Erdos99.toC.symm z ∈ cornersR P := by
        rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
        exact hzP
      obtain ⟨w, hw⟩ := exists_isSide hP.inConvexPosition h3 _ hzX
      have hs := (isSide_iff_isCSide P _ _).1 hw
      rw [LinearIsometryEquiv.apply_symm_apply] at hs
      exact ⟨z, Erdos99.toC w, hs, left_mem_segment ℝ _ _⟩
    · obtain ⟨a, b, hs, hm⟩ := Erdos99.exists_side_of_frontier hint hzK hzi hzP
      exact ⟨a, b, hs, openSegment_subset_segment ℝ a b hm⟩
  · rintro ⟨a, b, hs, hz⟩
    refine ⟨(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hs.1))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hs.2.1)) hz, fun hzi => ?_⟩
    have h1 := Erdos99.side_pos hs hzi
    have h2 := Erdos99.wc_im_of_mem_segment hz
    linarith

/-- **In `ℝ²` words:** a point is on the frontier of the face iff it lies on a side (`OnSide`). -/
theorem IsFacePolygon.mem_frontier_iff {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) (y : ℝ²) :
    Erdos99.toC y ∈ frontier F ↔ OnSide P y := by
  rw [hP.frontier_eq_sides hF, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, hs, hy⟩
    have ha : Erdos99.toC (Erdos99.toC.symm a) = a := LinearIsometryEquiv.apply_symm_apply _ a
    have hb : Erdos99.toC (Erdos99.toC.symm b) = b := LinearIsometryEquiv.apply_symm_apply _ b
    refine ⟨Erdos99.toC.symm a, Erdos99.toC.symm b, ?_, ?_⟩
    · rw [isSide_iff_isCSide, ha, hb]
      exact hs
    · rw [← toC_mem_segment_iff, ha, hb]
      exact hy
  · rintro ⟨a, b, hs, hy⟩
    exact ⟨Erdos99.toC a, Erdos99.toC b, (isSide_iff_isCSide P a b).1 hs,
      (toC_mem_segment_iff a b y).2 hy⟩

/-- Every point of the frontier of a bounded face lies on a side. -/
theorem IsFacePolygon.onSide_of_mem_frontier {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) {y : ℝ²}
    (hy : Erdos99.toC y ∈ frontier F) : OnSide P y :=
  (hP.mem_frontier_iff hF y).1 hy

/-- A preconnected set that meets `t` and its complement meets the frontier of `t`. -/
theorem meets_frontier_of_isPreconnected {X : Type*} [TopologicalSpace X] {S t : Set X}
    (hS : IsPreconnected S) {a b : X} (ha : a ∈ S) (hat : a ∈ t) (hb : b ∈ S) (hbt : b ∉ t) :
    (S ∩ frontier t).Nonempty := by
  by_contra hno
  have hcover : S ⊆ interior t ∪ (closure t)ᶜ := by
    intro x hx
    by_cases hxi : x ∈ interior t
    · exact Or.inl hxi
    · refine Or.inr fun hxc => hno ⟨x, hx, ?_⟩
      rw [← closure_sdiff_interior]
      exact ⟨hxc, hxi⟩
  have hai : a ∈ interior t := by
    rcases hcover ha with h | h
    · exact h
    · exact absurd (subset_closure hat) h
  have hbc : b ∈ (closure t)ᶜ := by
    rcases hcover hb with h | h
    · exact absurd (interior_subset h) hbt
    · exact h
  obtain ⟨x, -, hx1, hx2⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl hcover
    ⟨a, ha, hai⟩ ⟨b, hb, hbc⟩
  exact hx2 (interior_subset_closure hx1)

/- ### The drawing of `G` and its faces -/

/-- The drawing of `G` in `ℝ²`: the core points and the closed unit segments between core points
(the Factory's `drawing`, pulled back through `toC`). -/
noncomputable def coreDrawingR (A : Finset ℝ²) : Set ℝ² :=
  Erdos99.toC ⁻¹' EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
    (Erdos99.cUnitEdges (core A))

theorem mem_coreDrawingR (A : Finset ℝ²) (x : ℝ²) :
    x ∈ coreDrawingR A ↔ x ∈ core A ∨
      ∃ p ∈ core A, ∃ q ∈ core A, dist p q = 1 ∧ x ∈ segment ℝ p q := by
  unfold coreDrawingR EstablishedExternalResults.drawing
  rw [Set.mem_preimage, Set.mem_union, Finset.mem_coe, Erdos99.mem_cVerts,
    LinearIsometryEquiv.symm_apply_apply, Set.mem_iUnion₂]
  apply or_congr_right
  constructor
  · rintro ⟨e, he, hx⟩
    induction e using Sym2.ind with
    | mk a b =>
      obtain ⟨p, rfl⟩ : ∃ p, Erdos99.toC p = a := ⟨_, LinearIsometryEquiv.apply_symm_apply _ a⟩
      obtain ⟨q, rfl⟩ : ∃ q, Erdos99.toC q = b := ⟨_, LinearIsometryEquiv.apply_symm_apply _ b⟩
      rw [EstablishedExternalResults.edgeSeg_mk, toC_mem_segment_iff] at hx
      obtain ⟨hp, hq, hpq⟩ := (mk_mem_cUnitEdges (core A) p q).1 he
      exact ⟨p, hp, q, hq, hpq, hx⟩
  · rintro ⟨p, hp, q, hq, hpq, hx⟩
    refine ⟨s(Erdos99.toC p, Erdos99.toC q), (mk_mem_cUnitEdges (core A) p q).2 ⟨hp, hq, hpq⟩, ?_⟩
    rw [EstablishedExternalResults.edgeSeg_mk, toC_mem_segment_iff]
    exact hx

theorem isClosed_coreDrawingR (A : Finset ℝ²) : IsClosed (coreDrawingR A) :=
  (EstablishedExternalResults.isClosed_drawing _ _).preimage Erdos99.toC.continuous

/-- A face misses the drawing. -/
theorem not_mem_coreDrawingR_of_mem_face {A : Finset ℝ²} {F : Set ℂ} (hF : F ∈ coreFaces A)
    {x : ℝ²} (hx : Erdos99.toC x ∈ F) : x ∉ coreDrawingR A :=
  Erdos99.face_subset_compl hF hx

/-- A point off the drawing lies in a face. -/
theorem exists_mem_coreFace {A : Finset ℝ²} {x : ℝ²} (hx : x ∉ coreDrawingR A) :
    ∃ F ∈ coreFaces A, Erdos99.toC x ∈ F :=
  ⟨_, EstablishedExternalResults.mem_faces_iff.2 ⟨Erdos99.toC x, hx, rfl⟩,
    mem_connectedComponentIn hx⟩

/-- Two faces with a common point are equal. -/
theorem coreFace_eq {A : Finset ℝ²} {F F' : Set ℂ} (hF : F ∈ coreFaces A)
    (hF' : F' ∈ coreFaces A) {z : ℂ} (hz : z ∈ F) (hz' : z ∈ F') : F = F' := by
  rw [Erdos99.face_eq_component hF hz, Erdos99.face_eq_component hF' hz']

/-- **A point off the drawing lies in exactly one face.** -/
theorem existsUnique_coreFace {A : Finset ℝ²} {x : ℝ²} (hx : x ∉ coreDrawingR A) :
    ∃! F, F ∈ coreFaces A ∧ Erdos99.toC x ∈ F := by
  obtain ⟨F, hF, hxF⟩ := exists_mem_coreFace hx
  exact ⟨F, ⟨hF, hxF⟩, fun F' hF' => coreFace_eq hF'.1 hF hF'.2 hxF⟩

/-- **A preconnected set missing the drawing lies in one face:** in the face of any of its points. -/
theorem subset_coreFace {A : Finset ℝ²} {F : Set ℂ} (hF : F ∈ coreFaces A) {S : Set ℝ²}
    (hS : IsPreconnected S) (hSD : ∀ w ∈ S, w ∉ coreDrawingR A) {x : ℝ²} (hxS : x ∈ S)
    (hxF : Erdos99.toC x ∈ F) : ∀ w ∈ S, Erdos99.toC w ∈ F := by
  have h := Erdos99.subset_face hF (hS.image _ Erdos99.toC.continuous.continuousOn)
    (by
      rintro _ ⟨w, hw, rfl⟩
      exact hSD w hw)
    (Set.mem_image_of_mem _ hxS) hxF
  exact fun w hw => h (Set.mem_image_of_mem _ hw)

/- ### The first point of a segment on a closed set -/

/-- `y` is the first point of the segment `[z₁, z₂]`, from `z₁`, in the set `D`. -/
def IsFirstHit (D : Set ℝ²) (z₁ z₂ y : ℝ²) : Prop :=
  y ∈ segment ℝ z₁ z₂ ∧ y ∈ D ∧ ∀ w ∈ segment ℝ z₁ y, w ≠ y → w ∉ D

/-- If the segment `[z₁, z₂]` meets a closed set `D`, it has a first point in `D`. -/
theorem exists_isFirstHit {D : Set ℝ²} (hD : IsClosed D) {z₁ z₂ : ℝ²}
    (h : (segment ℝ z₁ z₂ ∩ D).Nonempty) : ∃ y, IsFirstHit D z₁ z₂ y := by
  have hfc : Continuous (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) := by fun_prop
  have hsc : IsClosed (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D) :=
    isClosed_Icc.inter (hD.preimage hfc)
  have hsne : (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D).Nonempty := by
    obtain ⟨w, hw, hwD⟩ := h
    rw [segment_eq_image ℝ z₁ z₂] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    exact ⟨θ, hθ, hwD⟩
  have hsb : BddBelow (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D) :=
    ⟨0, fun θ hθ => hθ.1.1⟩
  have hτ := hsc.csInf_mem hsne hsb
  obtain ⟨⟨hτ0, hτ1⟩, hτD⟩ := hτ
  refine ⟨(1 - sInf (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D)) • z₁ +
    sInf (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D) • z₂, ?_, hτD, ?_⟩
  · rw [segment_eq_image ℝ z₁ z₂]
    exact ⟨_, ⟨hτ0, hτ1⟩, rfl⟩
  · intro w hw hwy hwD
    rw [segment_eq_image ℝ z₁ _] at hw
    obtain ⟨σ, hσ, rfl⟩ := hw
    set τ := sInf (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D) with hτdef
    have e : (1 - σ) • z₁ + σ • ((1 - τ) • z₁ + τ • z₂) = (1 - σ * τ) • z₁ + (σ * τ) • z₂ := by
      module
    simp only [e] at hwy hwD
    have hσ1 : σ < 1 := by
      rcases hσ.2.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hwy
        rw [h1, one_mul]
    have hτpos : 0 < τ := by
      rcases hτ0.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hwy
        rw [← h1]
        simp
    have hlt : σ * τ < τ := by nlinarith [hσ.1]
    have hmem : σ * τ ∈ Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D :=
      ⟨⟨mul_nonneg hσ.1 hτ0, by nlinarith [hσ.1]⟩, hwD⟩
    exact notMem_of_lt_csInf hlt hsb hmem

/-- **The first point of a segment on the drawing lies on the frontier of the face of its start.**
If `z₁` lies in a face `F` and `y` is the first point of `[z₁, z₂]` on the drawing, then `y` is a
point of the frontier of `F`. -/
theorem IsFirstHit.mem_frontier {A : Finset ℝ²} {z₁ z₂ y : ℝ²}
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hz₁ : Erdos99.toC z₁ ∈ F) : Erdos99.toC y ∈ frontier F := by
  have hz₁D : z₁ ∉ coreDrawingR A := not_mem_coreDrawingR_of_mem_face hF hz₁
  have hne : z₁ ≠ y := fun h => hz₁D (h ▸ hy.2.1)
  have hgc : Continuous (fun θ : ℝ => (1 - θ) • z₁ + θ • y) := by fun_prop
  have hgy : ∀ θ ∈ Set.Ico (0 : ℝ) 1, (1 - θ) • z₁ + θ • y ∉ coreDrawingR A := by
    intro θ hθ
    apply hy.2.2
    · rw [segment_eq_image ℝ z₁ y]
      exact ⟨θ, Set.Ico_subset_Icc_self hθ, rfl⟩
    · intro h
      have h1 : (1 - θ) • (z₁ - y) = 0 := by
        have e : (1 - θ) • z₁ + θ • y - y = (1 - θ) • (z₁ - y) := by module
        rw [← e, h, sub_self]
      rcases smul_eq_zero.1 h1 with h2 | h2
      · linarith [hθ.2]
      · exact hne (sub_eq_zero.1 h2)
  have hS : IsPreconnected ((fun θ : ℝ => (1 - θ) • z₁ + θ • y) '' Set.Ico 0 1) :=
    isPreconnected_Ico.image _ hgc.continuousOn
  have h0 : (fun θ : ℝ => (1 - θ) • z₁ + θ • y) 0 = z₁ := by
    simp only [sub_zero, one_smul, zero_smul, add_zero]
  have hsub := subset_coreFace hF hS (by
      rintro _ ⟨θ, hθ, rfl⟩
      exact hgy θ hθ)
    ⟨0, ⟨le_refl 0, zero_lt_one⟩, h0⟩ hz₁
  have hcl : Erdos99.toC y ∈ closure F := by
    have h1 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_refl 1⟩
    have h2 := map_mem_closure (Erdos99.toC.continuous.comp hgc) h1
      (fun θ hθ => hsub _ ⟨θ, hθ, rfl⟩)
    have e : (Erdos99.toC ∘ fun θ : ℝ => (1 - θ) • z₁ + θ • y) 1 = Erdos99.toC y := by
      simp only [Function.comp_apply, sub_self, zero_smul, one_smul, zero_add]
    rwa [e] at h2
  have hyF : Erdos99.toC y ∉ F := fun h => not_mem_coreDrawingR_of_mem_face hF h hy.2.1
  rw [← closure_sdiff_interior, (EstablishedExternalResults.isOpen_face hF).interior_eq]
  exact ⟨hcl, hyF⟩

/- ### T0, the stadium, and the length of a face holding a disc -/

/-- **T0.** No diametral point of a finite set `A` lies in the interior of `conv A`. -/
theorem diamPoint_not_mem_interior_convexHull (A : Finset ℝ²) {t : ℝ²} (ht : t ∈ diamPoints A) :
    t ∉ interior (convexHull ℝ (A : Set ℝ²)) := by
  obtain ⟨-, w, hw, htw⟩ := (mem_diamPoints A t).1 ht
  have hsub : convexHull ℝ (A : Set ℝ²) ⊆ Metric.closedBall w (Metric.diam (A : Set ℝ²)) :=
    convexHull_min (fun x hx => Metric.mem_closedBall.2 (dist_le_diam A x w hx hw))
      (convex_closedBall w _)
  intro hti
  have h := interior_mono hsub hti
  rw [interior_closedBall', Metric.mem_ball] at h
  linarith

/-- A disc centred on `[z₁, z₂]` lies in every convex set that holds the discs of the same radius
centred at `z₁` and `z₂` (the stadium). -/
theorem ball_subset_of_mem_segment {K : Set ℝ²} (hK : Convex ℝ K) {z₁ z₂ y : ℝ²} {ρ : ℝ}
    (h₁ : Metric.ball z₁ ρ ⊆ K) (h₂ : Metric.ball z₂ ρ ⊆ K) (hy : y ∈ segment ℝ z₁ z₂) :
    Metric.ball y ρ ⊆ K := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hx1 : x - (s • z₁ + t • z₂) + z₁ ∈ Metric.ball z₁ ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hx
  have hx2 : x - (s • z₁ + t • z₂) + z₂ ∈ Metric.ball z₂ ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hx
  have hmem := hK (h₁ hx1) (h₂ hx2) hs ht hst
  obtain rfl : t = 1 - s := by linarith
  convert hmem using 1
  module

theorem two_mul_le_diam_of_ball_subset {X : Finset ℝ²} {z : ℝ²} {ρ : ℝ} (hρ : 0 < ρ)
    (h : Metric.ball z ρ ⊆ convexHull ℝ (X : Set ℝ²)) : 2 * ρ ≤ Metric.diam (X : Set ℝ²) := by
  have hbd : Bornology.IsBounded (convexHull ℝ (X : Set ℝ²)) :=
    (X.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hun : ‖(EuclideanSpace.single 0 1 : ℝ²)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have key : ∀ s : ℝ, 0 ≤ s → s < ρ → 2 * s ≤ Metric.diam (X : Set ℝ²) := by
    intro s hs0 hs
    have h1 : z + s • (EuclideanSpace.single 0 1 : ℝ²) ∈ Metric.ball z ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hun, mul_one,
        Real.norm_of_nonneg hs0]
      exact hs
    have h2 : z - s • (EuclideanSpace.single 0 1 : ℝ²) ∈ Metric.ball z ρ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hun, mul_one,
        Real.norm_of_nonneg hs0]
      exact hs
    have h3 := Metric.dist_le_diam_of_mem hbd (h h1) (h h2)
    rw [convexHull_diam] at h3
    have h4 : dist (z + s • (EuclideanSpace.single 0 1 : ℝ²))
        (z - s • (EuclideanSpace.single 0 1 : ℝ²)) = 2 * s := by
      rw [dist_eq_norm]
      have e : z + s • (EuclideanSpace.single 0 1 : ℝ²) - (z - s • (EuclideanSpace.single 0 1 : ℝ²)) =
          (2 * s) • (EuclideanSpace.single 0 1 : ℝ²) := by module
      rw [e, norm_smul, hun, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  by_contra hcon
  have hlt := not_le.1 hcon
  have hd0 : 0 ≤ Metric.diam (X : Set ℝ²) := Metric.diam_nonneg
  have := key ((Metric.diam (X : Set ℝ²) / 2 + ρ) / 2) (by linarith) (by linarith)
  linarith

/-- **A bounded face holding an open disc of radius `ρ` has at least `4ρ` corners:** two corners are
`2ρ` apart, and every two corners are within `|P|/2` of each other. -/
theorem IsFacePolygon.four_mul_le_card {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {z : ℝ²} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ∀ x ∈ Metric.ball z ρ, Erdos99.toC x ∈ F) : 4 * ρ ≤ P.card := by
  have hsub : Metric.ball z ρ ⊆ convexHull ℝ (cornersR P : Set ℝ²) := by
    intro x hx
    have h1 : Erdos99.toC x ∈ convexHull ℝ (P : Set ℂ) := by
      have h2 : Erdos99.toC x ∈ interior (convexHull ℝ (P : Set ℂ)) := by
        rw [← hP.2.2.1]
        exact h x hx
      exact interior_subset h2
    exact (toC_mem_convexHull_cornersR P x).1 h1
  have hd := two_mul_le_diam_of_ball_subset hρ hsub
  have h3 := hP.three_le_card hsep htf hF hb
  have hne : (cornersR P).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, b, hb', hab⟩ := exists_dist_eq_diam (cornersR P) hne
  have h2 := hP.two_mul_dist_le_card hsep htf hF hb ((mem_cornersR P a).1 ha)
    ((mem_cornersR P b).1 hb')
  rw [dist_comm, hab] at h2
  linarith

/- ### `WALLS2:Z3` (separation law) from a bounded face -/

/-- **`WALLS2:Z3` from a bounded face.** Let `ρ > 1/2` and let the open discs `B(z₁, ρ)` and
`B(z₂, ρ)` lie in `conv A`; let `B(z₁, ρ)` miss the drawing of `G`, with `z₁` in a bounded face `F`
(corner set `P`); let `y` be the first point of `[z₁, z₂]` on the drawing. Then `y` lies on a side
of `F`, `|P| ≥ 4ρ`, `B(y, ρ)` holds no diametral point, `E_ρ(y) ≥ ρ²/2 - 1/8`,
`|C ∩ B(y, ρ + 1)| ≥ ρ²/4 + 31/16`, and `ρ² ≤ 4|C| - 31/4`. (The prose also assumes that
`B(z₂, ρ)` misses the drawing; this proof does not use it.) -/
theorem IsPinned.separation_law {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    OnSide P y ∧ 4 * ρ ≤ P.card ∧ (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hρ0 : 0 < ρ := by linarith
  have hyS : OnSide P y := hP.onSide_of_mem_frontier hF (hy.mem_frontier hF hz₁)
  have hdisc : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F :=
    subset_coreFace hF (convex_ball z₁ ρ).isPreconnected hG₁ (Metric.mem_ball_self hρ0) hz₁
  have hlen : 4 * ρ ≤ P.card := hP.four_mul_le_card hsep htf hF hb hρ0 hdisc
  have hball : Metric.ball y ρ ⊆ interior (convexHull ℝ (A : Set ℝ²)) :=
    interior_maximal (ball_subset_of_mem_segment (convex_convexHull ℝ _) hB₁ hB₂ hy.1)
      Metric.isOpen_ball
  have ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t := by
    intro t ht
    by_contra hlt
    apply diamPoint_not_mem_interior_convexHull A ht
    apply hball
    rw [Metric.mem_ball, dist_comm]
    exact not_le.1 hlt
  obtain ⟨h1, h2⟩ := hA.disc_law hsep htf hF hb hP hyS ρ hρ ha (by linarith)
  have hC : ((coreDisc A y (ρ + 1)).card : ℝ) ≤ ((core A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨hyS, hlen, ha, h1, h2, by linarith⟩

theorem IsNormalForm.separation_law {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    Erdos99.toC y ∈ frontier F ∧ (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  obtain ⟨-, -, h3, -, h5, h6⟩ :=
    hA.isPinned.separation_law hsep htf hF hb hP ρ hρ hB₁ hB₂ hG₁ hz₁ hy
  exact ⟨hy.mem_frontier hF hz₁, h3, h5, h6⟩

/-- **`WALLS2:Z3`, the bound, from a bounded face.** If `[z₁, z₂]` meets the drawing (no first
point named): `ρ² ≤ 4|C| - 31/4`. -/
theorem IsPinned.separation_bound {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  obtain ⟨y, hy⟩ := exists_isFirstHit (isClosed_coreDrawingR A) hmeet
  exact (hA.separation_law hsep htf hF hb hP ρ hρ hB₁ hB₂ hG₁ hz₁ hy).2.2.2.2.2

/-- **`WALLS2:Z3`, the bound, from either end** (normal form): if `[z₁, z₂]` meets the drawing and
the centre of one of the two discs lies in a bounded face whose disc misses the drawing, then
`ρ² ≤ 4|C| - 31/4`. -/
theorem IsNormalForm.separation_bound {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty)
    (hend : (∃ F ∈ coreFaces A, Bornology.IsBounded F ∧ Erdos99.toC z₁ ∈ F ∧
        ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) ∨
      (∃ F ∈ coreFaces A, Bornology.IsBounded F ∧ Erdos99.toC z₂ ∈ F ∧
        ∀ x ∈ Metric.ball z₂ ρ, x ∉ coreDrawingR A)) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  rcases hend with ⟨F, hF, hb, hz, hG⟩ | ⟨F, hF, hb, hz, hG⟩
  · obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
    exact hA.isPinned.separation_bound hsep htf hF hb hP ρ hρ hB₁ hB₂ hG hz hmeet
  · obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
    rw [segment_symm] at hmeet
    exact hA.isPinned.separation_bound hsep htf hF hb hP ρ hρ hB₂ hB₁ hG hz hmeet

/-- A point of a bounded face lies in `conv A`. -/
theorem mem_convexHull_of_mem_boundedFace {A : Finset ℝ²}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hb : Bornology.IsBounded F) {x : ℝ²} (hx : Erdos99.toC x ∈ F) :
    x ∈ convexHull ℝ (A : Set ℝ²) := by
  have hplane := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have h1 := Erdos99.boundedFace_subset_hull hplane hF hb hx
  rw [toC_mem_convexHull_iff] at h1
  exact convexHull_mono (Finset.coe_subset.2 (core_subset A)) h1

/-- **`WALLS2:Z3` corollary (a), two fat faces.** If two different bounded faces `F₁`, `F₂` contain
open discs `B(z₁, ρ)`, `B(z₂, ρ)` with `ρ > 1/2`, then `ρ² ≤ 4|C| - 31/4`. -/
theorem IsPinned.two_fat_faces {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F₁ F₂ : Set ℂ} (hF₁ : F₁ ∈ coreFaces A) (hb₁ : Bornology.IsBounded F₁) {P₁ : Finset ℂ}
    (hP₁ : IsFacePolygon A F₁ P₁) (hF₂ : F₂ ∈ coreFaces A) (hb₂ : Bornology.IsBounded F₂)
    (hne : F₁ ≠ F₂) (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : ℝ²}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F₁)
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ F₂) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hρ0 : 0 < ρ := by linarith
  have hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²) :=
    fun x hx => mem_convexHull_of_mem_boundedFace hsep hF₁ hb₁ (hd₁ x hx)
  have hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²) :=
    fun x hx => mem_convexHull_of_mem_boundedFace hsep hF₂ hb₂ (hd₂ x hx)
  have hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A :=
    fun x hx => not_mem_coreDrawingR_of_mem_face hF₁ (hd₁ x hx)
  have hz₁ := hd₁ z₁ (Metric.mem_ball_self hρ0)
  have hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty := by
    by_contra hno
    have hsub := subset_coreFace hF₁ (convex_segment z₁ z₂).isPreconnected
      (fun w hw hwD => hno ⟨w, hw, hwD⟩) (left_mem_segment ℝ z₁ z₂) hz₁
    exact hne (coreFace_eq hF₁ hF₂ (hsub z₂ (right_mem_segment ℝ z₁ z₂))
      (hd₂ z₂ (Metric.mem_ball_self hρ0)))
  exact hA.separation_bound hsep htf hF₁ hb₁ hP₁ ρ hρ hB₁ hB₂ hG₁ hz₁ hmeet

/-- **`WALLS2:Z3` corollary (a) in the registry's words:** two different bounded faces cannot both
contain an open disc of radius `ρ ≥ 2√|C|`; that is, `ρ < 2√|C|` (for every `ρ`). -/
theorem IsPinned.two_fat_faces_lt {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F₁ F₂ : Set ℂ} (hF₁ : F₁ ∈ coreFaces A) (hb₁ : Bornology.IsBounded F₁) {P₁ : Finset ℂ}
    (hP₁ : IsFacePolygon A F₁ P₁) (hF₂ : F₂ ∈ coreFaces A) (hb₂ : Bornology.IsBounded F₂)
    (hne : F₁ ≠ F₂) (ρ : ℝ) {z₁ z₂ : ℝ²}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F₁)
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ F₂) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hC4 : (4 : ℝ) ≤ ((core A).card : ℝ) := by
    have h1 := Finset.card_le_card hP₁.1
    rw [cVerts_card] at h1
    have h2 := hP₁.four_le_card hsep htf hF₁ hb₁
    exact_mod_cast h2.trans h1
  have hs2 : 2 ≤ Real.sqrt ((core A).card : ℝ) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  rcases le_or_gt ρ (1 / 2) with hρ | hρ
  · linarith
  · have h := hA.two_fat_faces hsep htf hF₁ hb₁ hP₁ hF₂ hb₂ hne ρ hρ hd₁ hd₂
    have hkey : (ρ / 2) ^ 2 < ((core A).card : ℝ) := by nlinarith
    have hsq : Real.sqrt ((ρ / 2) ^ 2) < Real.sqrt ((core A).card : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) hkey
    rw [Real.sqrt_sq (by linarith)] at hsq
    linarith

theorem IsNormalForm.two_fat_faces_lt {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F₁ F₂ : Set ℂ} (hF₁ : F₁ ∈ coreFaces A) (hb₁ : Bornology.IsBounded F₁)
    (hF₂ : F₂ ∈ coreFaces A) (hb₂ : Bornology.IsBounded F₂)
    (hne : F₁ ≠ F₂) (ρ : ℝ) {z₁ z₂ : ℝ²}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F₁)
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ F₂) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨P₁, hP₁⟩ := hA.exists_facePolygon hsep hF₁ hb₁
  exact hA.isPinned.two_fat_faces_lt hsep htf hF₁ hb₁ hP₁ hF₂ hb₂ hne ρ hd₁ hd₂

/-- **`WALLS2:Z3` corollary (a), second clause: a fat bounded face and a disc of `conv A` off it.**
If a bounded face `F` contains an open disc `B(z₁, ρ)`, and an open disc `B(z₂, ρ) ⊆ conv A` has its
centre outside `F` (in the outer face, as for a bay or a cap, or anywhere else off `F`), then
`ρ < 2√|C|` (for every `ρ`). -/
theorem IsPinned.fat_face_and_disc_lt {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (ρ : ℝ) {z₁ z₂ : ℝ²}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F)
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²)) (hz₂ : Erdos99.toC z₂ ∉ F) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hC4 : (4 : ℝ) ≤ ((core A).card : ℝ) := by
    have h1 := Finset.card_le_card hP.1
    rw [cVerts_card] at h1
    have h2 := hP.four_le_card hsep htf hF hb
    exact_mod_cast h2.trans h1
  have hs2 : 2 ≤ Real.sqrt ((core A).card : ℝ) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  rcases le_or_gt ρ (1 / 2) with hρ | hρ
  · linarith
  · have hρ0 : 0 < ρ := by linarith
    have hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²) :=
      fun x hx => mem_convexHull_of_mem_boundedFace hsep hF hb (hd₁ x hx)
    have hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A :=
      fun x hx => not_mem_coreDrawingR_of_mem_face hF (hd₁ x hx)
    have hz₁ := hd₁ z₁ (Metric.mem_ball_self hρ0)
    have hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty := by
      by_contra hno
      have hsub := subset_coreFace hF (convex_segment z₁ z₂).isPreconnected
        (fun w hw hwD => hno ⟨w, hw, hwD⟩) (left_mem_segment ℝ z₁ z₂) hz₁
      exact hz₂ (hsub z₂ (right_mem_segment ℝ z₁ z₂))
    have h := hA.separation_bound hsep htf hF hb hP ρ hρ hB₁ hB₂ hG₁ hz₁ hmeet
    have hkey : (ρ / 2) ^ 2 < ((core A).card : ℝ) := by nlinarith
    have hsq : Real.sqrt ((ρ / 2) ^ 2) < Real.sqrt ((core A).card : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) hkey
    rw [Real.sqrt_sq (by linarith)] at hsq
    linarith

theorem IsNormalForm.fat_face_and_disc_lt {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) (ρ : ℝ) {z₁ z₂ : ℝ²}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F)
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²)) (hz₂ : Erdos99.toC z₂ ∉ F) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  exact hA.isPinned.fat_face_and_disc_lt hsep htf hF hb hP ρ hd₁ hB₂ hz₂

/- ### Depth in a convex set -/

/-- Depth at least `r` (distance to the frontier of `Q`) at a point of `Q` puts the open disc of
radius `r` inside `Q`. -/
theorem ball_subset_of_le_infDist_frontier {Q : Set ℝ²} {z : ℝ²} (hz : z ∈ Q) {r : ℝ}
    (hr : r ≤ Metric.infDist z (frontier Q)) : Metric.ball z r ⊆ Q := by
  intro w hw
  by_contra hwQ
  obtain ⟨p, hpS, hpF⟩ := meets_frontier_of_isPreconnected (convex_segment z w).isPreconnected
    (left_mem_segment ℝ z w) hz (right_mem_segment ℝ z w) hwQ
  have h1 := dist_add_dist_of_mem_segment hpS
  have h2 : Metric.infDist z (frontier Q) ≤ dist z p := Metric.infDist_le_dist_of_mem hpF
  have h3 := dist_nonneg (x := p) (y := w)
  rw [Metric.mem_ball, dist_comm] at hw
  linarith

/-- If the open disc of radius `r` lies in `Q` (and `Q` has a frontier point), the depth is at
least `r`. -/
theorem le_infDist_frontier_of_ball_subset {Q : Set ℝ²} (hne : (frontier Q).Nonempty) {z : ℝ²}
    {r : ℝ} (h : Metric.ball z r ⊆ Q) : r ≤ Metric.infDist z (frontier Q) := by
  rw [Metric.le_infDist hne]
  intro q hq
  by_contra hlt
  have hqb : q ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_comm]
    exact not_le.1 hlt
  have hqi : q ∈ interior Q := interior_maximal h Metric.isOpen_ball hqb
  rw [← closure_sdiff_interior] at hq
  exact hq.2 hqi

/-- **Depth along a segment** (convex `Q`): at every point of `[x, w]` the depth is at least any
common lower bound of the depths of `x` and `w`; the superlevel sets of depth in `Q` are convex. -/
theorem le_infDist_frontier_of_mem_segment {Q : Set ℝ²} (hQ : Convex ℝ Q)
    (hne : (frontier Q).Nonempty) {x w p : ℝ²} (hx : x ∈ Q) (hw : w ∈ Q) (hp : p ∈ segment ℝ x w)
    {r : ℝ} (hrx : r ≤ Metric.infDist x (frontier Q)) (hrw : r ≤ Metric.infDist w (frontier Q)) :
    r ≤ Metric.infDist p (frontier Q) :=
  le_infDist_frontier_of_ball_subset hne (ball_subset_of_mem_segment hQ
    (ball_subset_of_le_infDist_frontier hx hrx) (ball_subset_of_le_infDist_frontier hw hrw) hp)

/-- `T` lies on the frontier of `conv T` (from T0). -/
theorem diamPoints_subset_frontier (A : Finset ℝ²) :
    (diamPoints A : Set ℝ²) ⊆ frontier (convexHull ℝ (diamPoints A : Set ℝ²)) := by
  intro t ht
  rw [← closure_sdiff_interior]
  refine ⟨subset_closure (subset_convexHull ℝ _ ht), fun hti => ?_⟩
  have hsub : interior (convexHull ℝ (diamPoints A : Set ℝ²)) ⊆
      interior (convexHull ℝ (A : Set ℝ²)) :=
    interior_mono (convexHull_mono (Finset.coe_subset.2 (diamPoints_subset A)))
  exact diamPoint_not_mem_interior_convexHull A (Finset.mem_coe.1 ht) (hsub hti)

theorem diamPoints_nonempty {A : Finset ℝ²} (hA : A.Nonempty) : (diamPoints A).Nonempty := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_dist_eq_diam A hA
  exact ⟨p, (mem_diamPoints A p).2 ⟨hp, q, hq, hpq⟩⟩

/-- `ρ₀ = √(2u + 1/4) < 2√|C|` (at least 3 core points). -/
theorem rho0_lt {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hC : 3 ≤ (core A).card) :
    Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) := by
  have h := card_unitEdges_add_four_le A hsep htf hC
  have h' : ((unitEdges A).card : ℝ) + 4 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast h
  have e : (2 * Real.sqrt ((core A).card : ℝ)) ^ 2 = 4 * ((core A).card : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  calc Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)
      < Real.sqrt ((2 * Real.sqrt ((core A).card : ℝ)) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by rw [e]; linarith)
    _ = 2 * Real.sqrt ((core A).card : ℝ) := Real.sqrt_sq (by positivity)

/- ### `WALLS2:Z5′` (rim width in case (H)) -/

/-- **`WALLS2:Z5′` for a pinned set.** Let `Q = conv T`, depth `= infDist (·) (frontier Q)`,
`ρ₀ = √(2u + 1/4)`. If a bounded face `F` (corner set `P`) has `|P| > 2ρ₀` and contains a point
`c ∈ Q` of depth `> ρ₀`, then the closure of `F` holds every point of `Q` of depth `> ρ₀`, and every
core point in `Q` has depth `≤ ρ₀`. -/
theorem IsPinned.rim_width {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < P.card)
    {c : ℝ²} (hcQ : c ∈ convexHull ℝ (diamPoints A : Set ℝ²)) (hcF : Erdos99.toC c ∈ F)
    (hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist c (frontier (convexHull ℝ (diamPoints A : Set ℝ²)))) :
    (∀ z ∈ convexHull ℝ (diamPoints A : Set ℝ²),
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
          Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) →
        Erdos99.toC z ∈ closure F) ∧
      ∀ v ∈ core A, v ∈ convexHull ℝ (diamPoints A : Set ℝ²) →
        Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) ≤
          Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
  have hAne : A.Nonempty := by
    have h3 := hP.three_le_card hsep htf hF hb
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (cornersR P).card by omega)
    exact ⟨x, core_subset A (hP.cornersR_subset_core hx)⟩
  have hTne := diamPoints_nonempty hAne
  have hTQ := diamPoints_subset_frontier A
  have hfne : (frontier (convexHull ℝ (diamPoints A : Set ℝ²))).Nonempty := by
    obtain ⟨t, ht⟩ := hTne
    exact ⟨t, hTQ (Finset.mem_coe.2 ht)⟩
  have hside : ∀ p : ℝ², OnSide P p →
      Metric.infDist p (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) ≤
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
    intro p hp
    have h1 : Metric.infDist p (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) ≤
        Metric.infDist p (diamPoints A : Set ℝ²) :=
      Metric.infDist_le_infDist_of_subset hTQ (Finset.coe_nonempty.2 hTne)
    have h2 := hA.depth_bound hsep htf hF hb hP hp hlen
    linarith
  have hdeep : ∀ z ∈ convexHull ℝ (diamPoints A : Set ℝ²),
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
        Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) →
      Erdos99.toC z ∈ closure F := by
    intro z hzQ hz
    by_contra hzF
    have hS : IsPreconnected (Erdos99.toC '' segment ℝ c z) :=
      (convex_segment c z).isPreconnected.image _ Erdos99.toC.continuous.continuousOn
    obtain ⟨q, ⟨p, hp, rfl⟩, hq⟩ := meets_frontier_of_isPreconnected hS
      ⟨c, left_mem_segment ℝ c z, rfl⟩ (subset_closure hcF) ⟨z, right_mem_segment ℝ c z, rfl⟩ hzF
    have hpF : Erdos99.toC p ∈ frontier F := frontier_closure_subset hq
    have hpS : OnSide P p := hP.onSide_of_mem_frontier hF hpF
    have hpd := le_infDist_frontier_of_mem_segment (convex_convexHull ℝ _) hfne hcQ hzQ hp
      (min_le_left _ _) (min_le_right _ _)
    have h1 := hside p hpS
    have h2 := lt_min hc hz
    linarith
  refine ⟨hdeep, fun v hv hvQ => ?_⟩
  by_contra hcon
  have hvcl := hdeep v hvQ (not_le.1 hcon)
  have hvD : v ∈ coreDrawingR A := (mem_coreDrawingR A v).2 (Or.inl hv)
  have hvF : Erdos99.toC v ∉ F := fun h => not_mem_coreDrawingR_of_mem_face hF h hvD
  have hfr : Erdos99.toC v ∈ frontier F := by
    rw [← closure_sdiff_interior, (EstablishedExternalResults.isOpen_face hF).interior_eq]
    exact ⟨hvcl, hvF⟩
  have h1 := hside v (hP.onSide_of_mem_frontier hF hfr)
  linarith

/-- **`WALLS2:Z5′` for a set in normal form** (`len F` = the number of boundary edges of `F`). -/
theorem IsNormalForm.rim_width {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < faceLen (core A) F)
    {c : ℝ²} (hcQ : c ∈ convexHull ℝ (diamPoints A : Set ℝ²)) (hcF : Erdos99.toC c ∈ F)
    (hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist c (frontier (convexHull ℝ (diamPoints A : Set ℝ²)))) :
    (∀ z ∈ convexHull ℝ (diamPoints A : Set ℝ²),
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
          Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) →
        Erdos99.toC z ∈ closure F) ∧
      ∀ v ∈ core A, v ∈ convexHull ℝ (diamPoints A : Set ℝ²) →
        Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) ≤
          Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  have hc' : faceLen (core A) F = P.card := hP.card_bdryEdges hF
  rw [hc'] at hlen
  exact hA.isPinned.rim_width hsep htf hF hb hP hlen hcQ hcF hc

/-- **`SCOPE_G3o:L3`** for lex-minimal optima: every core point lies in `conv T`. -/
theorem IsLexMinimalOptimum.core_subset_convexHull_diamPoints {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) :
    (core A : Set ℝ²) ⊆ convexHull ℝ (diamPoints A : Set ℝ²) := by
  have hKc : IsCompact (convexHull ℝ (core A : Set ℝ²)) :=
    (core A).finite_toSet.isCompact_convexHull ℝ
  have hext : Set.extremePoints ℝ (convexHull ℝ (core A : Set ℝ²)) ⊆ (diamPoints A : Set ℝ²) := by
    intro x hx
    have hxC : x ∈ core A := extremePoints_convexHull_subset hx
    exact (mem_diamPoints_iff_extremePoint h x hxC).2 hx
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (core A : Set ℝ²))).Finite :=
    (core A).finite_toSet.subset extremePoints_convexHull_subset
  have hKM := closure_convexHull_extremePoints hKc (convex_convexHull ℝ _)
  rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hKM
  intro v hv
  have hvK : v ∈ convexHull ℝ (core A : Set ℝ²) := subset_convexHull ℝ _ hv
  rw [← hKM] at hvK
  exact convexHull_mono hext hvK

/-- **`WALLS2:Z5′` for lex-minimal optima** (case (H)): if a bounded face `F` has more than `2ρ₀`
boundary edges and contains a point of `conv T` at depth `> ρ₀`, then the closure of `F` holds every
point of `conv T` of depth `> ρ₀`, **every core point has depth `≤ ρ₀`**, and `ρ₀ < 2√|C|`. -/
theorem IsLexMinimalOptimum.rim_width {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < faceLen (core A) F)
    {c : ℝ²} (hcQ : c ∈ convexHull ℝ (diamPoints A : Set ℝ²)) (hcF : Erdos99.toC c ∈ F)
    (hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist c (frontier (convexHull ℝ (diamPoints A : Set ℝ²)))) :
    (∀ z ∈ convexHull ℝ (diamPoints A : Set ℝ²),
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
          Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) →
        Erdos99.toC z ∈ closure F) ∧
      (∀ v ∈ core A,
        Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) ≤
          Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)) ∧
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hm := h.isMinimalOptimum
  have hNF := hm.isNormalForm
  have hsep := hm.isOptimal.sep
  have htf := hm.triangleFree
  obtain ⟨P, hP⟩ := hNF.exists_facePolygon hsep hF hb
  obtain ⟨h1, h2⟩ := hNF.rim_width hsep htf hF hb hlen hcQ hcF hc
  have hC3 : 3 ≤ (core A).card := by
    have h3 := hP.three_le_card hsep htf hF hb
    have h4 := Finset.card_le_card hP.cornersR_subset_core
    omega
  exact ⟨h1, fun v hv => h2 v hv (h.core_subset_convexHull_diamPoints (Finset.mem_coe.2 hv)),
    rho0_lt hsep htf hC3⟩

/- ### `SCOPE_G3o:L3` and `WALLS2:Z5′` in the registry's class (normal form) -/

/-- In a set in normal form, a core point that is an extreme point of `conv C` is diametral
(push 1's half-plane property `IsNormalForm.not_in_closed_half_plane`, as in
`IsNormalForm.diamPoint_of_extremePoint_component`, with the whole core in place of a component). -/
theorem IsNormalForm.diamPoint_of_extremePoint_core {A : Finset ℝ²} (hA : IsNormalForm A)
    {t : ℝ²} (htC : t ∈ core A)
    (hext : t ∈ Set.extremePoints ℝ (convexHull ℝ (core A : Set ℝ²))) : t ∈ diamPoints A := by
  by_contra htd
  have hfr : t ∈ frontier (convexHull ℝ (core A : Set ℝ²)) :=
    ⟨subset_closure hext.1, fun hi =>
      Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hext⟩
  obtain ⟨w, hw, hsupp⟩ := E99.Skeleton.exists_support_of_mem_frontier hfr
  obtain ⟨q, hq, htq, hpos⟩ := hA.not_in_closed_half_plane t htC htd w hw
  have hqC : q ∈ core A :=
    (mem_core A q).2 ⟨hq, t, core_subset A htC, by rw [dist_comm]; exact htq⟩
  exact absurd (hsupp q hqC) (not_le.mpr hpos)

/-- **`SCOPE_G3o:L3` for every set in normal form:** every core point lies in `conv T`. -/
theorem IsNormalForm.core_subset_convexHull_diamPoints {A : Finset ℝ²} (hA : IsNormalForm A) :
    (core A : Set ℝ²) ⊆ convexHull ℝ (diamPoints A : Set ℝ²) := by
  have hKc : IsCompact (convexHull ℝ (core A : Set ℝ²)) :=
    (core A).finite_toSet.isCompact_convexHull ℝ
  have hext : Set.extremePoints ℝ (convexHull ℝ (core A : Set ℝ²)) ⊆ (diamPoints A : Set ℝ²) := by
    intro x hx
    have hxC : x ∈ core A := extremePoints_convexHull_subset hx
    exact hA.diamPoint_of_extremePoint_core hxC hx
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (core A : Set ℝ²))).Finite :=
    (core A).finite_toSet.subset extremePoints_convexHull_subset
  have hKM := closure_convexHull_extremePoints hKc (convex_convexHull ℝ _)
  rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hKM
  intro v hv
  have hvK : v ∈ convexHull ℝ (core A : Set ℝ²) := subset_convexHull ℝ _ hv
  rw [← hKM] at hvK
  exact convexHull_mono hext hvK

/-- **`WALLS2:Z5′` for every set in normal form, in full** (the registry's class): if a bounded
face `F` has more than `2ρ₀` boundary edges and contains a point of `conv T` at depth `> ρ₀`, then
the closure of `F` holds every point of `conv T` of depth `> ρ₀`, **every core point has depth
`≤ ρ₀`**, and `ρ₀ < 2√|C|`. -/
theorem IsNormalForm.rim_width_core {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < faceLen (core A) F)
    {c : ℝ²} (hcQ : c ∈ convexHull ℝ (diamPoints A : Set ℝ²)) (hcF : Erdos99.toC c ∈ F)
    (hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist c (frontier (convexHull ℝ (diamPoints A : Set ℝ²)))) :
    (∀ z ∈ convexHull ℝ (diamPoints A : Set ℝ²),
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
          Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) →
        Erdos99.toC z ∈ closure F) ∧
      (∀ v ∈ core A,
        Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) ≤
          Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)) ∧
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  obtain ⟨h1, h2⟩ := hA.rim_width hsep htf hF hb hlen hcQ hcF hc
  have hC3 : 3 ≤ (core A).card := by
    have h3 := hP.three_le_card hsep htf hF hb
    have h4 := Finset.card_le_card hP.cornersR_subset_core
    omega
  exact ⟨h1, fun v hv => h2 v hv (hA.core_subset_convexHull_diamPoints (Finset.mem_coe.2 hv)),
    rho0_lt hsep htf hC3⟩

end Erdos99Lean
