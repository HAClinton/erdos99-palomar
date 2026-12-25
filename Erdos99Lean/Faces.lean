module

public import Erdos99Lean.KCount
public import Reduction.Core03

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: bounded faces of the core graph are convex polygons

Workspace file `data/erdos-99/lean/Erdos99Lean/Faces.lean` (stage 3, third push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The plane-graph layer and the polygon theorem are the Factory Droid chain's
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0; their `NOTICE` credits
N. Stewart's Erdos-99-Partial, Apache-2.0, for the copied parts), vendored unchanged in
`data/erdos-99/lean/vendor/factory/` (`Reduction/Core02.lean`, `Reduction/Core03.lean`, `VENDOR.md`).
Used here, none stated with `Core01`'s redefined `Erdos99.IsOptimal`: `Erdos99.FanCondition`,
`Erdos99.boundedFace_polygon` (needs only `IsPlaneGraph` and `FanCondition`), `Erdos99.cSides`,
`Erdos99.IsCSide`, `Erdos99.card_cSides`, `Erdos99.side_pos`, `Erdos99.isHV_toC`,
`Erdos99.div_im_pos_iff`, `Erdos99.inner_I_mul_eq`, `Erdos99.cUnitEdges_isPlaneGraph`,
`Erdos99.mem_cVerts`, `Erdos99.cVerts_sep`, `Erdos99.cVerts_tri`,
`EstablishedExternalResults.mem_faces_iff`, `EstablishedExternalResults.mem_unitPairs`, and push 1's
`E99.Skeleton.mem_extremePoints_of_dist_eq_diam`. The Factory proves the fan condition for the unit
graph only under its redefined `IsOptimal` (`cUnitEdges_fan`, one of the 30 declarations we never
use); `IsNormalForm.fanCondition` below is ours.

## Setting and words

`A` is a finite set of points, `C = core A`, `T = diamPoints A`, `G` the unit graph on `C`, drawn
in the complex plane through `Erdos99.toC` (push 2's transport). A face of `G` is a member of
`coreFaces A` (a connected component of the complement of the drawing). For a finite set `P` of
complex numbers, `Erdos99.IsCSide P a b` says: `a, b ∈ P`, `a ≠ b`, and every point of `P` lies on
the left of the line from `a` to `b` or on it (`0 ≤ Im ((c - a)/(b - a))`); `Erdos99.cSides P` is
the set of these pairs `s(a, b)`, the sides of the convex polygon with corner set `P`.

* `IsFacePolygon A F P`: `F` is the interior of the convex hull of `P`, `P` is a set of points of
  the drawn core (`P ⊆ toC '' C`), every point of `P` is an extreme point of its convex hull (a
  corner), and the boundary edges of `F` (the Factory's `bdryEdges`: edges whose open segment meets
  the closure of `F`) are exactly the sides of `P`.
* `sidesIn P S`: the sides of `P` whose two ends lie in `S ⊆ ℝ²` (pulled back by `toC`).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `SCOPE:§2.4` (with §2.3's angle `< π`), for the core of every set in normal form with minimum
  distance at least 1 and no unit triangle: every bounded face of `G` is the interior of a convex
  polygon whose corners are core points and whose sides are its boundary edges
  (`IsNormalForm.exists_facePolygon`); every side is a unit pair, no corner lies in the convex hull of
  the others, the face has as many boundary edges as corners, and at least 4
  (`IsFacePolygon.side_unit`, `IsFacePolygon.corner_not_mem_convexHull`, `IsFacePolygon.card_bdryEdges`,
  `IsFacePolygon.four_le_card`). Reinhardt's side bound is not covered.
* `WALLS2:Z0`, one-face form, for bounded faces with `a_F` read as sides (`a′ = a`, push 2's gap):
  each boundary edge has the face on one side only (`IsFacePolygon.one_side`), so its edge-side count
  is its count of distinct edges, and `∂(S) ≥ 3 + a_F/2` (`IsPinned.cut_ineq_polygon`), which implies
  the registry's `∂(S) ≥ a_F/2 + 1` (`IsPinned.cut_ineq_polygon_registry`).
* `KCOUNT:K2′`, count form, on a bounded face with `a(I, F)` read as sides:
  `IsPinned.kcount_polygon`.

## Theorems, in plain words

* `diamPoint_extreme_core`: a diametral core point is an extreme point of the convex hull of the
  core (any finite set).
* `toC_extreme_core`: an extreme point of the convex hull of the core is, drawn in `ℂ`, an extreme
  point of the convex hull of the drawn core.
* `IsNormalForm.fanCondition`: for every set in normal form, the drawn core graph has the fan
  property: at every drawn core point that is not an extreme point of the convex hull of the drawn
  core, and for every direction `ν ≠ 0`, some unit neighbour lies strictly on the positive side
  (`Im ((y' - y)/ν) > 0`).
* `IsNormalForm.exists_facePolygon`: (normal form, minimum distance at least 1) every bounded face
  `F` of `G` has a corner set `P` with `IsFacePolygon A F P`.
* `IsFacePolygon.nonempty_interior`: the convex hull of `P` has interior points.
* `IsFacePolygon.card_bdryEdges`: `F` has exactly `|P|` boundary edges.
* `IsFacePolygon.side_unit`: every side of `P` joins two corners at distance 1 (a unit pair of `G`).
* `IsFacePolygon.corner_not_mem_convexHull`: no corner lies in the convex hull of the other
  corners (strict convexity: the angle at every corner is `< π`).
* `IsFacePolygon.four_le_card`: (minimum distance at least 1, no unit triangle, `F` bounded) the
  polygon has at least 4 corners.
* `IsFacePolygon.one_side`: every boundary edge of `F` is a side `s(a, b)` with all of `F` strictly
  on its left (`Im ((z - a)/(b - a)) > 0` for `z ∈ F`): `F` meets each boundary edge from one side.
* `faceLenIn_eq_sidesIn`: for such `F`, push 2's `a′_F = faceLenIn A S F` is the number of sides of
  `P` with both ends in `S`.
* `IsPinned.cut_ineq_polygon`: (pinned, minimum distance at least 1, no unit triangle; `S` a
  non-empty set of non-diametral core points) `2 ∂(S) ≥ 6 + #(sides of P in S)`.
* `IsPinned.cut_ineq_polygon_registry`: the registry's shape `2 ∂(S) ≥ #(sides of P in S) + 2`.
* `IsNormalForm.cut_ineq_polygon`: the same for every set in normal form.
* `IsPinned.kcount_polygon`: `KCOUNT:K2′`'s count form on a bounded face, `a(I, F)` read as sides:
  `(6 + #(sides of P in I)) · d ≤ 2 · #U`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Words -/

/-- `F` is the interior of the convex polygon with corner set `P`, a set of drawn core points in
convex position, and the boundary edges of `F` are the sides of `P`. -/
def IsFacePolygon (A : Finset ℝ²) (F : Set ℂ) (P : Finset ℂ) : Prop :=
  P ⊆ Erdos99.cVerts (core A) ∧
    (∀ s ∈ P, s ∈ Set.extremePoints ℝ (convexHull ℝ (P : Set ℂ))) ∧
    F = interior (convexHull ℝ (P : Set ℂ)) ∧
    EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F = Erdos99.cSides P

/-- The sides of `P` whose two ends lie in `S` (pulled back to `ℝ²`). -/
noncomputable def sidesIn (P : Finset ℂ) (S : Finset ℝ²) : Finset (Sym2 ℂ) :=
  (Erdos99.cSides P).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S)

/- ### The fan condition for the core of a set in normal form -/

theorem diamPoint_extreme_core (A : Finset ℝ²) (t : ℝ²) (htC : t ∈ core A)
    (htd : t ∈ diamPoints A) :
    t ∈ Set.extremePoints ℝ (convexHull ℝ (core A : Set ℝ²)) := by
  obtain ⟨htA, q, hq, htq⟩ := (mem_core A t).1 htC
  obtain ⟨-, b, hb, htb⟩ := (mem_diamPoints A t).1 htd
  have hne : t ≠ b := by
    intro h
    have h1 := dist_le_diam A t q htA hq
    rw [h, dist_self] at htb
    rw [htq, ← htb] at h1
    exact absurd h1 (by norm_num)
  have hextA : t ∈ Set.extremePoints ℝ (convexHull ℝ (A : Set ℝ²)) :=
    E99.Skeleton.mem_extremePoints_of_dist_eq_diam htA hb htb hne
  have hsub : convexHull ℝ (core A : Set ℝ²) ⊆ convexHull ℝ (A : Set ℝ²) :=
    convexHull_mono (fun y hy => core_subset A (Finset.mem_coe.1 hy))
  exact inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 htC), hextA⟩

theorem toC_extreme_core {A : Finset ℝ²} {t : ℝ²} (htC : t ∈ core A)
    (hext : t ∈ Set.extremePoints ℝ (convexHull ℝ (core A : Set ℝ²))) :
    Erdos99.toC t ∈ Set.extremePoints ℝ (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
  Erdos99.isHV_toC (X := core A) (Finset.mem_filter.2 ⟨htC, hext⟩)

/-- **The fan condition** of the Factory's `boundedFace_polygon`, for the drawn core graph of every
set in normal form (`P:Proposition 5(b)`, and a diametral point is extreme). -/
theorem IsNormalForm.fanCondition {A : Finset ℝ²} (hA : IsNormalForm A) :
    Erdos99.FanCondition (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) := by
  intro y hy hext ν hν
  have hpC : Erdos99.toC.symm y ∈ core A := Erdos99.mem_cVerts.1 hy
  have hyp : Erdos99.toC (Erdos99.toC.symm y) = y := Erdos99.toC.apply_symm_apply y
  have hpd : Erdos99.toC.symm y ∉ diamPoints A := by
    intro hpT
    apply hext
    rw [← hyp]
    exact toC_extreme_core hpC (diamPoint_extreme_core A _ hpC hpT)
  have hw : Erdos99.toC.symm (Complex.I * ν) ≠ 0 := by
    rw [ne_eq, LinearIsometryEquiv.map_eq_zero_iff]
    exact mul_ne_zero Complex.I_ne_zero hν
  obtain ⟨q, hqA, hpq, hpos⟩ := hA.not_in_closed_half_plane _ hpC hpd _ hw
  have hqC : q ∈ core A :=
    (mem_core A q).2 ⟨hqA, _, core_subset A hpC, by rw [dist_comm]; exact hpq⟩
  refine ⟨Erdos99.toC q, ?_, ?_⟩
  · have h := (mk_mem_cUnitEdges (core A) (Erdos99.toC.symm y) q).2 ⟨hpC, hqC, hpq⟩
    rwa [hyp] at h
  · rw [Erdos99.div_im_pos_iff hν, ← Erdos99.inner_I_mul_eq]
    have h3 : inner ℝ (q - Erdos99.toC.symm y) (Erdos99.toC.symm (Complex.I * ν)) =
        inner ℝ (Erdos99.toC q - y) (Complex.I * ν) := by
      rw [← Erdos99.toC.inner_map_map, map_sub, hyp, LinearIsometryEquiv.apply_symm_apply]
    rw [← h3]
    exact hpos

/- ### Bounded faces are convex polygons -/

/-- **`SCOPE:§2.4`** for the core of a set in normal form: every bounded face of `G` is the interior
of a convex polygon whose corners are core points and whose sides are its boundary edges. -/
theorem IsNormalForm.exists_facePolygon {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) :
    ∃ P : Finset ℂ, IsFacePolygon A F P :=
  Erdos99.boundedFace_polygon
    (Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A)))
    hA.fanCondition hF hb

theorem IsFacePolygon.nonempty_interior {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    (interior (convexHull ℝ (P : Set ℂ))).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hF
  rw [← hP.2.2.1]
  exact ⟨x, mem_connectedComponentIn hx⟩

theorem IsFacePolygon.card_bdryEdges {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).card = P.card := by
  rw [hP.2.2.2]
  exact Erdos99.card_cSides hP.2.1 (hP.nonempty_interior hF)

theorem IsFacePolygon.side_unit {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (a b : ℂ) (h : s(a, b) ∈ Erdos99.cSides P) :
    a ∈ P ∧ b ∈ P ∧ s(a, b) ∈ Erdos99.cUnitEdges (core A) ∧ dist a b = 1 := by
  have hE : s(a, b) ∈ Erdos99.cUnitEdges (core A) := by
    rw [← hP.2.2.2] at h
    exact bdryEdges_subset _ F h
  obtain ⟨⟨a', b'⟩, hab, he⟩ := Finset.mem_image.1 h
  have hs : Erdos99.IsCSide P a' b' := (Finset.mem_filter.1 hab).2
  have hmem : a ∈ P ∧ b ∈ P := by
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ hs.1, e2 ▸ hs.2.1⟩
    · exact ⟨e2 ▸ hs.2.1, e1 ▸ hs.1⟩
  have hE' := hE
  unfold Erdos99.cUnitEdges at hE'
  rw [EstablishedExternalResults.mem_unitPairs] at hE'
  exact ⟨hmem.1, hmem.2, hE, hE'.2.2⟩

theorem IsFacePolygon.corner_not_mem_convexHull {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (s : ℂ) (hs : s ∈ P) :
    s ∉ convexHull ℝ ((P.erase s : Finset ℂ) : Set ℂ) := by
  intro hmem
  have hsub : convexHull ℝ ((P.erase s : Finset ℂ) : Set ℂ) ⊆ convexHull ℝ (P : Set ℂ) :=
    convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset s P))
  have hext : s ∈ Set.extremePoints ℝ (convexHull ℝ ((P.erase s : Finset ℂ) : Set ℂ)) :=
    inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hmem, hP.2.1 s hs⟩
  have h2 := extremePoints_convexHull_subset hext
  exact (Finset.mem_erase.1 (Finset.mem_coe.1 h2)).1 rfl

theorem IsFacePolygon.four_le_card {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) :
    4 ≤ P.card := by
  have hCA : core A ⊆ A := core_subset A
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  obtain ⟨f0, hf0, hf0b⟩ := exists_unbounded_unitFace (core A) hS
  have hne : F ≠ f0 := fun h => hf0b (h ▸ hb)
  have h4 := four_le_bdryEdges_of_ne (Erdos99.cVerts (core A)) (Erdos99.cVerts_sep hS)
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hCA)) hf0 hF hne
  have hc : (EstablishedExternalResults.bdryEdges
      (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))) F).card = P.card :=
    hP.card_bdryEdges hF
  omega

/-- **`a′ = a` on bounded faces.** Every boundary edge of `F` is a side `s(a, b)` of `P` with all of
`F` strictly on its left: `F` meets each boundary edge from one side only. -/
theorem IsFacePolygon.one_side {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (e : Sym2 ℂ)
    (he : e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F) :
    ∃ a b : ℂ, e = s(a, b) ∧ Erdos99.IsCSide P a b ∧
      ∀ z ∈ F, 0 < (EstablishedExternalResults.wc a b z).im := by
  rw [hP.2.2.2] at he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he
  have hs : Erdos99.IsCSide P a b := (Finset.mem_filter.1 hab).2
  refine ⟨a, b, rfl, hs, fun z hz => ?_⟩
  rw [hP.2.2.1] at hz
  exact Erdos99.side_pos hs hz

theorem faceLenIn_eq_sidesIn {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (S : Finset ℝ²) :
    faceLenIn A S F = (sidesIn P S).card := by
  unfold faceLenIn sidesIn
  rw [hP.2.2.2]

/- ### `WALLS2:Z0` (one-face form) and `KCOUNT:K2′` (count form) on a bounded face, in sides -/

/-- **`WALLS2:Z0`, one-face form, on a bounded face** (`a_F` = sides of `P` with both ends in `S`):
`2 ∂(S) ≥ 6 + a_F`. -/
theorem IsPinned.cut_ineq_polygon {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    6 + ((sidesIn P S).card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  rw [← faceLenIn_eq_sidesIn hP S]
  exact hA.cut_ineq_one_face hsep htf S hne hSC hST F hF

/-- The registry's shape: `∂(S) ≥ a_F/2 + 1`. -/
theorem IsPinned.cut_ineq_polygon_registry {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    (sidesIn P S).card + 2 ≤ 2 * (edgesLeaving A S).card := by
  have h := hA.cut_ineq_polygon hsep htf S hne hSC hST hF hP
  omega

theorem IsNormalForm.cut_ineq_polygon {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    6 + ((sidesIn P S).card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_polygon hsep htf S hne hSC hST hF hP

/-- **`KCOUNT:K2′`, count form, on a bounded face** (`a(I, F)` = sides of `P` with both ends in `I`):
`(6 + a(I, F)) · d ≤ 2 · #U`. -/
theorem IsPinned.kcount_polygon {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (I : Finset ℝ²) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set ℝ²))
    {F : Set ℂ} (hF : F ∈ coreFaces A) {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    (6 + ((sidesIn P I).card : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set ℝ²)) 0 d).card : ℝ) := by
  rw [← faceLenIn_eq_sidesIn hP I]
  exact hA.kcount_dist hsep htf I hI hIC d hd hD F hF

end Erdos99Lean
