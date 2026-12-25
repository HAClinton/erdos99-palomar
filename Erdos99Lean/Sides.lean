module

public import Erdos99Lean.Faces

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: edge-side face lengths, Euler with components, `WALLS2:Z0`

Workspace file `data/erdos-99/lean/Erdos99Lean/Sides.lean` (stage 3, fifth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: the plane-graph layer of `Reduction.Core01`
(`EstablishedExternalResults.IsPlaneGraph`, `drawing`, `faces`, `bdryEdges`, `wc`, `leftHalf`,
`unitPairs`, `GraphConnected`, `IsForestE`) and its theorems `side_face`, `exists_ball_local`,
`convex_leftHalf`, `wc_swap`, `mem_openSegment_iff_wc`, `exists_mem_openSegment`,
`openSegment_not_mem_drawing`, `drawing_insert_edge`, `IsPlaneGraph.mono`, `encard_faces_insert_cycle`,
`encard_faces_forest`, `encard_faces_empty`, `IsForestE.mono`, `reach_symm`, `faces_finite`,
`mem_faces_iff`, `isClosed_drawing`, `edgeSeg_mk`, `edgeOpenSeg_mk`, `mem_unitPairs`,
`isPlaneGraph_unitPairs`; and `Erdos99.cVerts`, `Erdos99.cUnitEdges`, `Erdos99.toC`,
`Erdos99.mem_cVerts`, `Erdos99.cVerts_sep`, `Erdos99.cVerts_tri`, `Erdos99.cUnitEdges_isPlaneGraph`,
`Erdos99.isCompact_drawing`, `Erdos99.wc_im_of_mem_segment` (`Reduction.Core03`). None is stated with
`Core01`'s redefined `Erdos99.IsOptimal`, and none is one of the 30 trap declarations of `Core03`.
The Euler induction follows the Factory's `euler_ineq` (cycle edge, then forest); push 1's
`sub_patch_count_of_isPinned` (`MANTLE:M1` (a)) is applied to each component.

## Setting and words

A plane graph is `(V, E)` with `EstablishedExternalResults.IsPlaneGraph V E` (vertices in `ℂ`, edges
straight segments meeting only at shared ends); its faces are the components of the complement of
its drawing. `A` is a pinned finite set (`IsPinned`, implied by normal form) with minimum distance at
least 1 and no unit triangle; `C = core A`, `T = diamPoints A`; `G` is the unit graph on `C` and
`G[S]` the unit graph on `S ⊆ C` (both drawn in `ℂ` through `Erdos99.toC`); `∂(S)` is the number of
unit pairs of `A` with exactly one end in `S` (`edgesLeaving A S`).

* `IsLeftFace V E a b f`: `f` is a face and, near some point of the open edge `(a, b)`, every point
  strictly to the left of the directed line `a → b` (`Im((y - a)/(b - a)) > 0`) lies in `f`.
* `leftFace V E a b`: that face (unique for an edge of a plane graph; chosen by `Classical.epsilon`).
* `edgeSides V E e f`: the number (0, 1 or 2) of the two directions of the edge `e` whose left face
  is `f`, i.e. the number of sides of `e` on which `f` lies.
* `sideLen V E f`: the **edge-side length** of `f`, `Σ_{e ∈ E} edgeSides V E e f`: a bridge (or
  pendant edge) with `f` on both sides counts twice. This is the length of the boundary walk(s) of
  `f`, the reading of `WALLS2` Z0.3. Push 2's `faceLen′` (`faceLen`, distinct boundary edges) counts
  such an edge once.
* `compOf V E v`, `compsOf V E`, `numComps V E`: the component of `v` (vertices reachable from `v`
  along `E`), the set of components, their number `c`. `coarsen` maps a component of a smaller edge
  set to the component holding it.
* `unitComp S p`, `unitComps S`, `numUnitComps S`: the components of `G[S]` in `ℝ²` words, and `c(S)`.
* `unitSideLen S f`: `sideLen` of a face `f` of `G[S]`.
* `sideLenIn A S F`: `a_F(S)`, the number of edge-sides of a face `F` of `G` whose edge has both ends
  in `S`.
* `outerFace S`, `boundedFaces S`, `ellOut S`, `excessB S`: the unbounded face of `G[S]` (unique),
  the bounded faces, `ℓ_out = sideLen (outerFace S)` and `B = Σ_{bounded} (ℓ - 4)`.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z0` (cut inequality), in edge-sides and with components, for every pinned set: the
  per-component form `∂(S) ≥ 3c + (ℓ_out + B)/2` (`IsPinned.cut_ineq_ellOut`, and
  `IsPinned.cut_ineq_sides` with any face as `f0`), the literal form `∂(S) ≥ 2c + 1 + (ℓ_out + B)/2`
  for non-empty `S` (`IsPinned.cut_ineq_ellOut_registry`, `IsPinned.cut_ineq_registry`), and the
  second part over a set `𝓕` of faces of `G`: `2∂(S) ≥ 6 + Σ_{F ∈ 𝓕} a_F(S) - 4|𝓕|`
  (`IsPinned.cut_ineq_faces`), with the one-face form `2∂(S) ≥ 6 + a_F(S)`
  (`IsPinned.cut_ineq_one_face_sides`). `S` may be disconnected. Versions for normal form, minimal
  and lex-minimal optima follow.
* `MANTLE:M1` (a) per component: `e(S) + ∂(S) ≥ 2|S| + c(S)` (`IsPinned.comps_count`).
* Euler with components for every plane graph: `|E| + 1 + c ≤ F + |V|` (`euler_ineq_comps`).

## Theorems, in plain words

Points beside an edge:
* `wc_shift`, `dist_shift`: moving `z` by `(b - a) w` adds `w` to its coordinate `wc a b`, and moves
  it by `‖b - a‖ ‖w‖`.
* `exists_side_points`, `exists_left_point`: near a point of the open edge there are points on both
  sides of the line, and on the left.
* `face_subset_compl'`, `face_eq_of_mem`, `face_nonempty`: a face misses the drawing; two faces
  sharing a point are equal; a face is non-empty.
* `mem_drawing_of_mem_segment`, `drawing_eq_erase_union`: an edge's segment is in the drawing; the
  drawing is the drawing without the edge plus its segment.
* `ne_of_mem_edges`, `swap_mem_edges`: an edge has two different ends; `s(b, a) = s(a, b)`.
* `exists_face_left`: near a point of the open edge, the points on the left lie in one face (from
  the Factory's `exists_ball_local` and `side_face`).
The face on the left of a directed edge:
* `exists_isLeftFace`, `IsLeftFace.local`, `IsLeftFace.unique`: a left face exists; near every
  point of the open edge, the left points lie in it; it is unique.
* `isLeftFace_leftFace`, `leftFace_eq_iff`, `leftFace_mem_faces`: `leftFace` is the left face.
* `leftFace_local`, `leftFace_local_swap`: near each point of the open edge, the points on the left
  of `a → b` lie in `leftFace a b`, those on the right in `leftFace b a`.
* `mem_bdryEdges_iff`: **an edge borders `f` (is in `bdryEdges E f`) iff `f` is its left face in one
  of its two directions**.
Edge-sides:
* `edgeSides_mk`, `edgeSides_le_two`, `sum_edgeSides`, `one_le_edgeSides_iff`: the formula; at most
  2; the sum over a set of faces; at least 1 iff the edge borders `f`.
* `sideLen_eq_sum_bdryEdges`, `card_bdryEdges_le_sideLen`, `sideLen_le_two_mul_card_bdryEdges`,
  `sideLen_eq_card_add_card_both`: `faceLen′ ≤ sideLen ≤ 2 faceLen′`, and `sideLen = faceLen′ +` the
  number of boundary edges with `f` on both sides.
* `sideLen_eq_sum_weights`: `sideLen f = Σ_{e borders f} w(e)` with `w(e) = 2` if `f` is the only face
  `e` borders, else 1.
* `sum_sideLen_le`, `sum_sideLen_faces`: over any set of faces at most `2|E|`; over all faces exactly
  `2|E|`.
* `edgeSides_le_one_of_convex`, `sideLen_eq_card_bdryEdges_of_convex`: on a convex face each edge has
  at most one side, so `sideLen = faceLen′`.
* `leftFace_subset`, `leftFace_eq_of_subset`: for a subgraph, the left face in the larger graph lies
  in the left face in the smaller one, so the smaller graph's face holding it is that left face.
Components:
* `mem_compOf`, `self_mem_compOf`, `compOf_eq_iff`, `compsOf_eq_of_mem`, `exists_mem_compsOf`,
  `mem_compOf_of_edge`: membership; components are classes of reachability and partition `V`; an
  edge lies in one component.
* `compOf_empty`, `numComps_empty`: with no edges each vertex is its own component, `c = |V|`.
* `coarsen_compOf`, `compsOf_eq_image_coarsen`, `numComps_le_of_subset`: adding edges merges
  components, so `c` never grows.
* `numComps_add_one_le_erase`: removing a bridge raises `c` by at least 1.
* `numComps_erase_of_reach`, `numComps_erase_leaf`: removing an edge whose ends stay joined without
  it, or a leaf together with its edge, leaves `c` unchanged.
* `card_add_numComps_le_of_forest`: a forest has `|E| + c ≤ |V|`.
Euler with components:
* `ncard_faces_erase_cycle`: removing an edge on a cycle removes exactly one face (the Factory's
  `encard_faces_insert_cycle`).
* `euler_ineq_comps`: **`|E| + 1 + c ≤ F + |V|` for every plane graph**.
* `euler_ineq_of_numComps_eq_one`, `numComps_eq_one_of_connected`: the connected case
  `|E| + 2 ≤ F + |V|`; a connected graph has `c = 1`.
* `four_le_sideLen_of_ne`: in a 1-separated unit graph with no unit triangle, a face other than a
  given face `f0` has `sideLen ≥ 4`.
* `plane_unit_count_sides`: for such a graph on `X`, with `e` edges and `c` components:
  `2e + 4c + ℓ(f0) + Σ_{Fs} (ℓ - 4) ≤ 4|X|` for any face `f0` and set `Fs` of other faces.
Components of `G[S]`:
* `reach_toC_iff`, `mem_unitComp`, `mem_unitComp_iff`, `unitComp_subset`, `self_mem_unitComp`,
  `unitComp_eq_of_mem`, `mem_unitComp_of_dist`, `unitComp_eq_of_mem_both`, `compOf_toC`: the
  components of `G[S]` read in `ℝ²` (chains of unit steps inside `S`).
* `card_unitComps`, `numUnitComps_pos`, `biUnion_unitComps`, `unitComps_pairwiseDisjoint`: there are
  `c(S)` of them (`≥ 1` if `S ≠ ∅`), disjoint, covering `S`.
* `edgesWithin_pairwiseDisjoint`, `edgesLeaving_pairwiseDisjoint`, `biUnion_edgesWithin_subset`,
  `biUnion_edgesLeaving_subset`: the inner pairs and the leaving pairs of different components are
  different pairs, and are inner and leaving pairs of `S`.
* `IsPinned.comps_count`: `MANTLE:M1` (a) per component, `2|S| + c(S) ≤ e(S) + ∂(S)`.
`WALLS2:Z0`:
* `IsPinned.cut_ineq_sides`: **`6c + ℓ(f0) + Σ_{Fs} (ℓ - 4) ≤ 2∂(S)`** for any face `f0` of `G[S]` and
  set `Fs` of other faces (no hypothesis `S ≠ ∅`).
* `four_le_unitSideLen`: faces of `G[S]` other than `f0` have `ℓ ≥ 4`.
* `IsPinned.cut_ineq_outer_sides`, `IsPinned.cut_ineq_registry`: with `f0` unbounded and `Fs` the
  bounded faces: `6c + ℓ_out + B ≤ 2∂(S)`; for `S ≠ ∅`, `4c + 2 + ℓ_out + B ≤ 2∂(S)`.
Several faces of `G`:
* `filter_cUnitEdges_core`, `sideLenIn_eq`, `sideLenIn_mono`, `sideLenIn_core`: the edges of `G`
  with both ends in `S` are those of `G[S]`; `a_F(S)` grows with `S`; `a_F(C) = ℓ(F)`.
* `sum_sideLenIn_le`: if every `F ∈ 𝓕` lies in some face of `G[S]` in `Φs`, then
  `Σ_{𝓕} a_F(S) ≤ Σ_{Φs} ℓ(Φ)` (edge by edge, by `leftFace_eq_of_subset`).
* `card_superFaces_le`: there are at most `|𝓕|` faces of `G[S]` holding a face of `𝓕`.
* `IsPinned.cut_ineq_faces`: **`6 + Σ_{F ∈ 𝓕} a_F(S) - 4|𝓕| ≤ 2∂(S)`** for non-empty `S` and any
  finite set `𝓕` of faces of `G` (bounded or not).
* `IsPinned.cut_ineq_one_face_sides`, `IsPinned.cut_ineq_one_face_sides_registry`: one face,
  `6 + a_F(S) ≤ 2∂(S)` and the registry's `a_F(S) + 2 ≤ 2∂(S)`.
Convex faces and face polygons:
* `sideLenIn_eq_faceLenIn_of_convex`: on a convex face `a_F(S)` equals push 2's `a′_F(S)`.
* `IsFacePolygon.convex`, `IsFacePolygon.sideLen_eq`, `IsFacePolygon.sideLenIn_eq`: a face with a
  face polygon `P` is convex, `ℓ(F) = |P|`, and `a_F(S)` is push 3's `|sidesIn P S|`.
The outer face of `G[S]`:
* `isPreconnected_norm_gt`: outside a closed disc about 0 the plane is preconnected.
* `unbounded_face_unique`, `existsUnique_unbounded_unitFace`: a plane graph has at most one
  unbounded face; `G[S]` has exactly one.
* `outerFace_spec`, `eq_outerFace`, `mem_boundedFaces`: `outerFace S` is it; the members of
  `boundedFaces S` are the bounded faces.
* `excessB_nonneg`: `B ≥ 0`.
* `IsPinned.cut_ineq_ellOut`, `IsPinned.cut_ineq_ellOut_registry`: **`WALLS2:Z0` with `ℓ_out` and `B`
  as defined**: `6c + ℓ_out + B ≤ 2∂(S)`; for `S ≠ ∅`, `4c + 2 + ℓ_out + B ≤ 2∂(S)`.
The classes:
* `IsNormalForm.cut_ineq_sides`, `IsNormalForm.cut_ineq_ellOut`, `IsNormalForm.cut_ineq_ellOut_registry`,
  `IsNormalForm.cut_ineq_faces`, `IsNormalForm.cut_ineq_one_face_sides`,
  `IsMinimalOptimum.cut_ineq_ellOut`, `IsMinimalOptimum.cut_ineq_faces`,
  `IsLexMinimalOptimum.cut_ineq_ellOut`, `IsLexMinimalOptimum.cut_ineq_faces`: the same for every set
  in normal form and for minimal and lex-minimal optima.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Points just left of an edge -/

theorem wc_shift {a b : ℂ} (hab : a ≠ b) (z w : ℂ) :
    EstablishedExternalResults.wc a b (z + (b - a) * w) = EstablishedExternalResults.wc a b z + w := by
  have h : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  unfold EstablishedExternalResults.wc
  field_simp
  ring

theorem dist_shift (z d w : ℂ) : dist (z + d * w) z = ‖d‖ * ‖w‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul]

/-- Near a point of the open edge `(a, b)` there are points on both sides: `z + (b - a)(± s i)`
for every small `s > 0`. -/
theorem exists_side_points {a b z : ℂ} (hab : a ≠ b) (hz : z ∈ openSegment ℝ a b) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ s : ℝ, 0 < s ∧ z + (b - a) * ((s : ℂ) * Complex.I) ∈ Metric.ball z ρ ∧
      z + (b - a) * (-((s : ℂ) * Complex.I)) ∈ Metric.ball z ρ ∧
      (EstablishedExternalResults.wc a b (z + (b - a) * ((s : ℂ) * Complex.I))).im = s ∧
      (EstablishedExternalResults.wc a b (z + (b - a) * (-((s : ℂ) * Complex.I)))).im = -s := by
  have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hz' := (EstablishedExternalResults.mem_openSegment_iff_wc hab z).1 hz
  set s : ℝ := ρ / (2 * ‖b - a‖) with hs
  have hspos : 0 < s := by positivity
  have hnorm : ‖b - a‖ * ‖(s : ℂ) * Complex.I‖ < ρ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hspos.le, hs]
    field_simp
    linarith
  refine ⟨s, hspos, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_shift]
    exact hnorm
  · rw [Metric.mem_ball, dist_shift, norm_neg]
    exact hnorm
  · rw [wc_shift hab, Complex.add_im, hz'.1]
    simp
  · rw [wc_shift hab, Complex.add_im, hz'.1]
    simp

theorem exists_left_point {a b z : ℂ} (hab : a ≠ b) (hz : z ∈ openSegment ℝ a b) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ y ∈ Metric.ball z ρ, 0 < (EstablishedExternalResults.wc a b y).im := by
  obtain ⟨s, hs, h1, -, h3, -⟩ := exists_side_points hab hz hρ
  exact ⟨_, h1, by rw [h3]; exact hs⟩

theorem face_subset_compl' {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    f ⊆ (EstablishedExternalResults.drawing V E)ᶜ := by
  obtain ⟨x, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
  exact connectedComponentIn_subset _ _

theorem face_eq_of_mem {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f g : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hg : g ∈ EstablishedExternalResults.faces V E)
    {y : ℂ} (hyf : y ∈ f) (hyg : y ∈ g) : f = g := by
  obtain ⟨x, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
  obtain ⟨x', -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hg
  rw [connectedComponentIn_eq hyf, connectedComponentIn_eq hyg]

theorem face_nonempty {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) : f.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
  exact ⟨x, mem_connectedComponentIn hx⟩

theorem mem_drawing_of_mem_segment {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ}
    (he : s(a, b) ∈ E) {z : ℂ} (hz : z ∈ segment ℝ a b) :
    z ∈ EstablishedExternalResults.drawing V E := by
  refine Or.inr (Set.mem_iUnion₂.2 ⟨s(a, b), he, ?_⟩)
  rw [EstablishedExternalResults.edgeSeg_mk]
  exact hz

theorem drawing_eq_erase_union {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ} (he : s(a, b) ∈ E) :
    EstablishedExternalResults.drawing V E =
      EstablishedExternalResults.drawing V (E.erase s(a, b)) ∪ segment ℝ a b := by
  rw [← EstablishedExternalResults.edgeSeg_mk, ← EstablishedExternalResults.drawing_insert_edge,
    Finset.insert_erase he]

theorem ne_of_mem_edges {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) : a ≠ b :=
  fun h => hP.not_diag _ he (by simp [h])

theorem swap_mem_edges {E : Finset (Sym2 ℂ)} {a b : ℂ} (he : s(a, b) ∈ E) : s(b, a) ∈ E := by
  rwa [Sym2.eq_swap]

/-- Near any point `z` of an edge, the points just left of the edge lie in one face. -/
theorem exists_face_left {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {z : ℂ}
    (hz : z ∈ openSegment ℝ a b) :
    ∃ ρ > 0, ∃ f ∈ EstablishedExternalResults.faces V E,
      ∀ y ∈ Metric.ball z ρ, 0 < (EstablishedExternalResults.wc a b y).im → y ∈ f := by
  have hab := ne_of_mem_edges hP he
  have hseg : ∀ w ∈ openSegment ℝ a b,
      w ∉ EstablishedExternalResults.drawing V (E.erase s(a, b)) :=
    EstablishedExternalResults.openSegment_not_mem_drawing hP he subset_rfl subset_rfl
  obtain ⟨ρ, hρ, hρH, -⟩ := EstablishedExternalResults.exists_ball_local hab
    (EstablishedExternalResults.isClosed_drawing V (E.erase s(a, b))) hz (hseg z hz)
  set B := Metric.ball z ρ ∩ EstablishedExternalResults.leftHalf a b with hB
  have hBc : B ⊆ (EstablishedExternalResults.drawing V E)ᶜ := by
    rintro y ⟨hy1, hy2⟩ hyd
    rw [drawing_eq_erase_union he] at hyd
    rcases hyd with h | h
    · exact hρH hy1 h
    · have h0 := Erdos99.wc_im_of_mem_segment h
      have h2 : 0 < (EstablishedExternalResults.wc a b y).im := hy2
      linarith
  obtain ⟨y0, hy0, hy0l⟩ := exists_left_point hab hz hρ
  have hy0B : y0 ∈ B := ⟨hy0, hy0l⟩
  refine ⟨ρ, hρ, connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y0,
    EstablishedExternalResults.mem_faces_iff.2 ⟨y0, hBc hy0B, rfl⟩, fun y hy hyl => ?_⟩
  have hconv : Convex ℝ B :=
    (convex_ball z ρ).inter (EstablishedExternalResults.convex_leftHalf (a := a) (b := b))
  exact hconv.isPreconnected.subset_connectedComponentIn hy0B hBc ⟨hy, hyl⟩

/- ### The face on the left of a directed edge -/

/-- `f` is the face on the left of the directed edge from `a` to `b`: `f` is a face, and for some
point `z` of the open edge and some `ρ > 0`, every point `y` within `ρ` of `z` that lies strictly
left of the line from `a` to `b` (`Im ((y - a)/(b - a)) > 0`) is in `f`. -/
def IsLeftFace (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (a b : ℂ) (f : Set ℂ) : Prop :=
  f ∈ EstablishedExternalResults.faces V E ∧
    ∃ z ∈ openSegment ℝ a b, ∃ ρ > 0, ∀ y ∈ Metric.ball z ρ, 0 < ((y - a) / (b - a)).im → y ∈ f

/-- The face on the left of the directed edge from `a` to `b` (unique for an edge of a plane
graph: `leftFace_eq_iff`). -/
noncomputable def leftFace (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (a b : ℂ) : Set ℂ :=
  Classical.epsilon (IsLeftFace V E a b)

theorem exists_isLeftFace {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) :
    ∃ f, IsLeftFace V E a b f := by
  obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment (ne_of_mem_edges hP he)
  obtain ⟨ρ, hρ, f, hf, hsub⟩ := exists_face_left hP he hz
  exact ⟨f, hf, z, hz, ρ, hρ, hsub⟩

/-- A left face meets the Factory's `side_face`: near every point of the edge, every face with a
point just left of the edge is that left face. -/
theorem IsLeftFace.local {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f : Set ℂ}
    (hf : IsLeftFace V E a b f) :
    ∀ z ∈ openSegment ℝ a b, ∃ ρ > 0, ∀ g ∈ EstablishedExternalResults.faces V E,
      ∀ y ∈ Metric.ball z ρ, y ∈ g → 0 < (EstablishedExternalResults.wc a b y).im → g = f := by
  have hab := ne_of_mem_edges hP he
  obtain ⟨F, hF⟩ := EstablishedExternalResults.side_face hP he
  obtain ⟨hff, z0, hz0, ρ0, hρ0, hsub⟩ := hf
  have hfF : f = F := by
    obtain ⟨ρ1, hρ1, h1⟩ := hF z0 hz0
    obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz0 (lt_min hρ0 hρ1)
    exact h1 f hff y ⟨Metric.ball_subset_ball (min_le_right _ _) hy,
      hsub y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl⟩ hyl
  rw [hfF]
  intro z hz
  obtain ⟨ρ, hρ, h⟩ := hF z hz
  exact ⟨ρ, hρ, fun g hg y hy hyg hyl => h g hg y ⟨hy, hyg⟩ hyl⟩

theorem IsLeftFace.unique {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f g : Set ℂ}
    (hf : IsLeftFace V E a b f) (hg : IsLeftFace V E a b g) : g = f := by
  have hab := ne_of_mem_edges hP he
  obtain ⟨hgF, z, hz, ρ, hρ, hsub⟩ := hg
  obtain ⟨ρ1, hρ1, h1⟩ := hf.local hP he z hz
  obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz (lt_min hρ hρ1)
  exact h1 g hgF y (Metric.ball_subset_ball (min_le_right _ _) hy)
    (hsub y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl) hyl

theorem isLeftFace_leftFace {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) :
    IsLeftFace V E a b (leftFace V E a b) :=
  Classical.epsilon_spec (exists_isLeftFace hP he)

/-- For an edge of a plane graph, `leftFace V E a b` is the one face on the left of `a → b`. -/
theorem leftFace_eq_iff {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f : Set ℂ} :
    leftFace V E a b = f ↔ IsLeftFace V E a b f :=
  ⟨fun h => h ▸ isLeftFace_leftFace hP he,
    fun h => h.unique hP he (isLeftFace_leftFace hP he)⟩

theorem leftFace_mem_faces {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) :
    leftFace V E a b ∈ EstablishedExternalResults.faces V E :=
  (isLeftFace_leftFace hP he).1

/-- Near **every** point `z` of the edge, the points just left of `a → b` lie in the left face. -/
theorem leftFace_local {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {z : ℂ}
    (hz : z ∈ openSegment ℝ a b) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball z ρ, 0 < (EstablishedExternalResults.wc a b y).im →
      y ∈ leftFace V E a b := by
  obtain ⟨ρ, hρ, f, hf, hsub⟩ := exists_face_left hP he hz
  have hL : leftFace V E a b = f := (leftFace_eq_iff hP he).2 ⟨hf, z, hz, ρ, hρ, hsub⟩
  rw [hL]
  exact ⟨ρ, hρ, hsub⟩

theorem leftFace_local_swap {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {z : ℂ}
    (hz : z ∈ openSegment ℝ a b) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball z ρ, (EstablishedExternalResults.wc a b y).im < 0 →
      y ∈ leftFace V E b a := by
  have hab := ne_of_mem_edges hP he
  obtain ⟨ρ, hρ, h⟩ := leftFace_local hP (swap_mem_edges he) (by rwa [openSegment_symm] at hz)
  refine ⟨ρ, hρ, fun y hy hyl => h y hy ?_⟩
  rw [EstablishedExternalResults.wc_swap hab, Complex.sub_im, Complex.one_im]
  linarith

/-- **Boundary edges are the edges with the face on a side.** For an edge `s(a, b)` and a face
`f`: `f` is a boundary face of the edge (the Factory's `bdryEdges`) iff `f` is the left face of
`a → b` or of `b → a`. -/
theorem mem_bdryEdges_iff {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    s(a, b) ∈ EstablishedExternalResults.bdryEdges E f ↔
      leftFace V E a b = f ∨ leftFace V E b a = f := by
  have hab := ne_of_mem_edges hP he
  have he' := swap_mem_edges he
  constructor
  · intro hb
    obtain ⟨-, z, hz, hzc⟩ := Finset.mem_filter.1 hb
    rw [EstablishedExternalResults.edgeOpenSeg_mk] at hz
    obtain ⟨ρ, hρ, -, hline⟩ := EstablishedExternalResults.exists_ball_local hab
      (EstablishedExternalResults.isClosed_drawing V (E.erase s(a, b))) hz
      (EstablishedExternalResults.openSegment_not_mem_drawing hP he subset_rfl subset_rfl z hz)
    obtain ⟨ρ1, hρ1, h1⟩ := (isLeftFace_leftFace hP he).local hP he z hz
    obtain ⟨ρ2, hρ2, h2⟩ := (isLeftFace_leftFace hP he').local hP he' z
      (by rwa [openSegment_symm] at hz)
    obtain ⟨y, hyb, hyf⟩ := mem_closure_iff.1 hzc _ Metric.isOpen_ball
      (Metric.mem_ball_self (lt_min hρ (lt_min hρ1 hρ2)))
    have hy0 : y ∈ Metric.ball z ρ := Metric.ball_subset_ball (min_le_left _ _) hyb
    have hy1 : y ∈ Metric.ball z ρ1 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hyb
    have hy2 : y ∈ Metric.ball z ρ2 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hyb
    have hne : (EstablishedExternalResults.wc a b y).im ≠ 0 := by
      intro him
      exact face_subset_compl' hf hyf
        (mem_drawing_of_mem_segment he (openSegment_subset_segment ℝ a b (hline y hy0 him)))
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right
      refine (h2 f hf y hy2 hyf ?_).symm
      rw [EstablishedExternalResults.wc_swap hab, Complex.sub_im, Complex.one_im]
      linarith
    · left
      exact (h1 f hf y hy1 hyf hpos).symm
  · intro h
    obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
    refine Finset.mem_filter.2 ⟨he, z, by rw [EstablishedExternalResults.edgeOpenSeg_mk]; exact hz, ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases h with h | h
    · obtain ⟨ρ, hρ, hsub⟩ := leftFace_local hP he hz
      obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz (lt_min hρ hε)
      refine ⟨y, h ▸ hsub y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl, ?_⟩
      rw [dist_comm]
      exact lt_of_lt_of_le hy (min_le_right _ _)
    · obtain ⟨ρ, hρ, hsub⟩ := leftFace_local_swap hP he hz
      obtain ⟨s, hs, -, h2, -, h4⟩ := exists_side_points hab hz (lt_min hρ hε)
      refine ⟨_, h ▸ hsub _ (Metric.ball_subset_ball (min_le_left _ _) h2) (by rw [h4]; linarith), ?_⟩
      rw [dist_comm]
      exact lt_of_lt_of_le h2 (min_le_right _ _)

/- ### Edge-sides and the edge-side length of a face -/

/-- The number of sides of the edge `e` that border `f`: of the two orientations `a → b` and
`b → a` of `e = s(a, b)`, the number whose left face is `f` (0, 1 or 2). -/
noncomputable def edgeSides (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (e : Sym2 ℂ) (f : Set ℂ) : ℕ :=
  Sym2.lift ⟨fun a b => (if leftFace V E a b = f then 1 else 0) +
    (if leftFace V E b a = f then 1 else 0), fun _ _ => add_comm _ _⟩ e

/-- **Edge-side length** of a face `f`: the number of edge-sides bordering `f`, i.e. the number
of directed edges whose left face is `f` (a bridge with `f` on both sides counts twice). -/
noncomputable def sideLen (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (f : Set ℂ) : ℕ :=
  ∑ e ∈ E, edgeSides V E e f

theorem edgeSides_mk (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (a b : ℂ) (f : Set ℂ) :
    edgeSides V E s(a, b) f =
      (if leftFace V E a b = f then 1 else 0) + (if leftFace V E b a = f then 1 else 0) :=
  rfl

theorem edgeSides_le_two (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (e : Sym2 ℂ) (f : Set ℂ) :
    edgeSides V E e f ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [edgeSides_mk]
    split_ifs <;> omega

/-- Summed over any finite set of faces, an edge has at most its two sides. -/
theorem sum_edgeSides (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (Fs : Finset (Set ℂ)) (a b : ℂ) :
    ∑ f ∈ Fs, edgeSides V E s(a, b) f =
      (if leftFace V E a b ∈ Fs then 1 else 0) + (if leftFace V E b a ∈ Fs then 1 else 0) := by
  simp only [edgeSides_mk, Finset.sum_add_distrib, Finset.sum_ite_eq]

/-- An edge borders `f` (is a boundary edge of `f`) iff at least one of its sides does. -/
theorem one_le_edgeSides_iff {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {e : Sym2 ℂ} (he : e ∈ E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    1 ≤ edgeSides V E e f ↔ e ∈ EstablishedExternalResults.bdryEdges E f := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_bdryEdges_iff hP he hf, edgeSides_mk]
    split_ifs with h1 h2 h2 <;> simp_all

theorem sideLen_eq_sum_bdryEdges {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    sideLen V E f = ∑ e ∈ EstablishedExternalResults.bdryEdges E f, edgeSides V E e f := by
  unfold sideLen
  symm
  apply Finset.sum_subset (bdryEdges_subset E f)
  intro e heE hnb
  have h := (one_le_edgeSides_iff hP heE hf).not.2 hnb
  omega

/-- **Distinct edges against edge-sides:** `faceLen′ ≤ sideLen ≤ 2 faceLen′`. -/
theorem card_bdryEdges_le_sideLen {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    (EstablishedExternalResults.bdryEdges E f).card ≤ sideLen V E f := by
  rw [sideLen_eq_sum_bdryEdges hP hf, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun e he =>
    (one_le_edgeSides_iff hP (bdryEdges_subset E f he) hf).2 he

theorem sideLen_le_two_mul_card_bdryEdges {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    sideLen V E f ≤ 2 * (EstablishedExternalResults.bdryEdges E f).card := by
  rw [sideLen_eq_sum_bdryEdges hP hf, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun e _ => edgeSides_le_two V E e f

/-- `sideLen f = faceLen′ f + (number of boundary edges with `f` on both sides)`. -/
theorem sideLen_eq_card_add_card_both {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    sideLen V E f = (EstablishedExternalResults.bdryEdges E f).card +
      ((EstablishedExternalResults.bdryEdges E f).filter (fun e => edgeSides V E e f = 2)).card := by
  rw [sideLen_eq_sum_bdryEdges hP hf, Finset.card_filter, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 := (one_le_edgeSides_iff hP (bdryEdges_subset E f he) hf).2 he
  have h2 := edgeSides_le_two V E e f
  split_ifs <;> omega

/-- **The weights reading.** `sideLen f` is the sum over the boundary edges of `f` of 2 if `f` is
the only face the edge borders, and 1 otherwise. -/
theorem sideLen_eq_sum_weights {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    sideLen V E f = ∑ e ∈ EstablishedExternalResults.bdryEdges E f,
      (if ∀ g ∈ EstablishedExternalResults.faces V E,
        e ∈ EstablishedExternalResults.bdryEdges E g → g = f then 2 else 1) := by
  rw [sideLen_eq_sum_bdryEdges hP hf]
  refine Finset.sum_congr rfl fun e he => ?_
  have heE := bdryEdges_subset E f he
  induction e using Sym2.ind with
  | _ a b =>
    have hb := (mem_bdryEdges_iff hP heE hf).1 he
    have hL1 := leftFace_mem_faces hP heE
    have hL2 := leftFace_mem_faces hP (swap_mem_edges heE)
    have hb1 : s(a, b) ∈ EstablishedExternalResults.bdryEdges E (leftFace V E a b) :=
      (mem_bdryEdges_iff hP heE hL1).2 (Or.inl rfl)
    have hb2 : s(a, b) ∈ EstablishedExternalResults.bdryEdges E (leftFace V E b a) :=
      (mem_bdryEdges_iff hP heE hL2).2 (Or.inr rfl)
    rw [edgeSides_mk]
    by_cases hall : ∀ g ∈ EstablishedExternalResults.faces V E,
        s(a, b) ∈ EstablishedExternalResults.bdryEdges E g → g = f
    · rw [if_pos hall, if_pos (hall _ hL1 hb1), if_pos (hall _ hL2 hb2)]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨g, hg, hgb, hgf⟩ := hall
      rcases (mem_bdryEdges_iff hP heE hg).1 hgb with h | h
      · have : leftFace V E a b ≠ f := by rw [h]; exact hgf
        rcases hb with h' | h'
        · exact absurd h' this
        · rw [if_neg this, if_pos h']
      · have : leftFace V E b a ≠ f := by rw [h]; exact hgf
        rcases hb with h' | h'
        · rw [if_pos h', if_neg this]
        · exact absurd h' this

/-- **The sum of the edge-side lengths** of any finite set of faces is at most `2|E|`. -/
theorem sum_sideLen_le (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (Fs : Finset (Set ℂ)) :
    ∑ f ∈ Fs, sideLen V E f ≤ 2 * E.card := by
  unfold sideLen
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [sum_edgeSides]
    split_ifs <;> omega

/-- **Over all faces, the edge-side lengths sum to exactly `2|E|`.** -/
theorem sum_sideLen_faces {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) :
    ∑ f ∈ (EstablishedExternalResults.faces_finite hP).toFinset, sideLen V E f = 2 * E.card := by
  unfold sideLen
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [sum_edgeSides, if_pos ((EstablishedExternalResults.faces_finite hP).mem_toFinset.2
        (leftFace_mem_faces hP he)),
      if_pos ((EstablishedExternalResults.faces_finite hP).mem_toFinset.2
        (leftFace_mem_faces hP (swap_mem_edges he)))]

/-- **A convex face has no edge on both sides**, so its edge-side length is its number of
boundary edges. -/
theorem edgeSides_le_one_of_convex {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hc : Convex ℝ f) :
    edgeSides V E s(a, b) f ≤ 1 := by
  have hab := ne_of_mem_edges hP he
  rw [edgeSides_mk]
  split_ifs with h1 h2 <;> try omega
  exfalso
  obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
  obtain ⟨ρ1, hρ1, hs1⟩ := leftFace_local hP he hz
  obtain ⟨ρ2, hρ2, hs2⟩ := leftFace_local_swap hP he hz
  obtain ⟨s, hs, hy1, hy2, him1, him2⟩ := exists_side_points hab hz (lt_min hρ1 hρ2)
  have hf1 : z + (b - a) * ((s : ℂ) * Complex.I) ∈ f :=
    h1 ▸ hs1 _ (Metric.ball_subset_ball (min_le_left _ _) hy1) (by rw [him1]; exact hs)
  have hf2 : z + (b - a) * (-((s : ℂ) * Complex.I)) ∈ f :=
    h2 ▸ hs2 _ (Metric.ball_subset_ball (min_le_right _ _) hy2) (by rw [him2]; linarith)
  have hmid := hc hf1 hf2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have heq : (1 / 2 : ℝ) • (z + (b - a) * ((s : ℂ) * Complex.I)) +
      (1 / 2 : ℝ) • (z + (b - a) * (-((s : ℂ) * Complex.I))) = z := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [heq] at hmid
  exact face_subset_compl' hf hmid
    (mem_drawing_of_mem_segment he (openSegment_subset_segment ℝ a b hz))

theorem sideLen_eq_card_bdryEdges_of_convex {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hc : Convex ℝ f) :
    sideLen V E f = (EstablishedExternalResults.bdryEdges E f).card := by
  refine le_antisymm ?_ (card_bdryEdges_le_sideLen hP hf)
  rw [sideLen_eq_sum_bdryEdges hP hf, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun e he => ?_
  have heE := bdryEdges_subset E f he
  induction e using Sym2.ind with
  | _ a b => exact edgeSides_le_one_of_convex hP heE hf hc

/- ### Subgraphs: the left face only grows -/

/-- **Monotonicity.** For a plane subgraph `(V', E')` of `(V, E)` and an edge `s(a, b)` of the
subgraph, the left face of `a → b` in the graph lies in the left face of `a → b` in the subgraph. -/
theorem leftFace_subset {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hP' : EstablishedExternalResults.IsPlaneGraph V' E') (hV : V' ⊆ V) (hE : E' ⊆ E) {a b : ℂ}
    (he : s(a, b) ∈ E') : leftFace V E a b ⊆ leftFace V' E' a b := by
  have heE := hE he
  have hab := ne_of_mem_edges hP heE
  obtain ⟨hLf, z, hz, ρ, hρ, hsub⟩ := isLeftFace_leftFace hP heE
  obtain ⟨ρ', hρ', h'⟩ := leftFace_local hP' he hz
  obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz (lt_min hρ hρ')
  have hyL : y ∈ leftFace V E a b := hsub y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl
  have hyL' : y ∈ leftFace V' E' a b := h' y (Metric.ball_subset_ball (min_le_right _ _) hy) hyl
  have hdsub := drawing_subset hV hE
  obtain ⟨x, -, hxeq⟩ := EstablishedExternalResults.mem_faces_iff.1 hLf
  have hpre : IsPreconnected (leftFace V E a b) := by
    rw [hxeq]
    exact isPreconnected_connectedComponentIn
  have hc : leftFace V E a b ⊆ (EstablishedExternalResults.drawing V' E')ᶜ :=
    fun w hw hwd => face_subset_compl' hLf hw (hdsub hwd)
  obtain ⟨x', -, hx'eq⟩ := EstablishedExternalResults.mem_faces_iff.1 (leftFace_mem_faces hP' he)
  rw [hx'eq, connectedComponentIn_eq (hx'eq ▸ hyL')]
  exact hpre.subset_connectedComponentIn hyL hc

/-- If the left face of `a → b` in the graph lies in a face `Φ` of the subgraph, then `Φ` is the
left face of `a → b` in the subgraph. -/
theorem leftFace_eq_of_subset {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hP' : EstablishedExternalResults.IsPlaneGraph V' E') (hV : V' ⊆ V) (hE : E' ⊆ E) {a b : ℂ}
    (he : s(a, b) ∈ E') {Φ : Set ℂ} (hΦ : Φ ∈ EstablishedExternalResults.faces V' E')
    (hsub : leftFace V E a b ⊆ Φ) : leftFace V' E' a b = Φ := by
  obtain ⟨y, hy⟩ := face_nonempty (leftFace_mem_faces hP (hE he))
  exact face_eq_of_mem (leftFace_mem_faces hP' he) hΦ (leftFace_subset hP hP' hV hE he hy) (hsub hy)

/- ### Components -/

/-- The component of `v`: the points of `V` reachable from `v` along the edges `E`. -/
noncomputable def compOf (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (v : ℂ) : Finset ℂ :=
  V.filter (fun w => Relation.ReflTransGen (fun x y => s(x, y) ∈ E) v w)

/-- The components of the graph `(V, E)`, as finite sets of vertices. -/
noncomputable def compsOf (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Finset (Finset ℂ) :=
  V.image (compOf V E)

/-- `c`: the number of components of the graph `(V, E)`. -/
noncomputable def numComps (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : ℕ := (compsOf V E).card

theorem mem_compOf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v w : ℂ} :
    w ∈ compOf V E v ↔ w ∈ V ∧ Relation.ReflTransGen (fun x y => s(x, y) ∈ E) v w := by
  unfold compOf
  rw [Finset.mem_filter]

theorem self_mem_compOf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v : ℂ} (hv : v ∈ V) :
    v ∈ compOf V E v :=
  mem_compOf.2 ⟨hv, Relation.ReflTransGen.refl⟩

theorem compOf_eq_iff {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v w : ℂ} (hw : w ∈ V) :
    compOf V E v = compOf V E w ↔ Relation.ReflTransGen (fun x y => s(x, y) ∈ E) v w := by
  constructor
  · intro h
    have hw' : w ∈ compOf V E w := self_mem_compOf hw
    rw [← h] at hw'
    exact (mem_compOf.1 hw').2
  · intro h
    ext u
    rw [mem_compOf, mem_compOf]
    constructor
    · rintro ⟨hu, hvu⟩
      exact ⟨hu, (EstablishedExternalResults.reach_symm h).trans hvu⟩
    · rintro ⟨hu, hwu⟩
      exact ⟨hu, h.trans hwu⟩

/-- The components partition `V`: two components that share a point are equal. -/
theorem compsOf_eq_of_mem {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {K K' : Finset ℂ}
    (hK : K ∈ compsOf V E) (hK' : K' ∈ compsOf V E) {u : ℂ} (hu : u ∈ K) (hu' : u ∈ K') :
    K = K' := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hK
  obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 hK'
  obtain ⟨huV, hvu⟩ := mem_compOf.1 hu
  obtain ⟨-, hv'u⟩ := mem_compOf.1 hu'
  rw [(compOf_eq_iff huV).2 hvu, (compOf_eq_iff huV).2 hv'u]

/-- Every point of `V` lies in a component. -/
theorem exists_mem_compsOf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v : ℂ} (hv : v ∈ V) :
    ∃ K ∈ compsOf V E, v ∈ K :=
  ⟨compOf V E v, Finset.mem_image_of_mem _ hv, self_mem_compOf hv⟩

/-- Every edge lies inside one component. -/
theorem mem_compOf_of_edge {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v x y : ℂ}
    (hx : x ∈ compOf V E v) (he : s(x, y) ∈ E) (hy : y ∈ V) : y ∈ compOf V E v :=
  mem_compOf.2 ⟨hy, (mem_compOf.1 hx).2.tail he⟩

theorem compOf_empty {V : Finset ℂ} {v : ℂ} (hv : v ∈ V) : compOf V ∅ v = {v} := by
  ext w
  rw [mem_compOf, Finset.mem_singleton,
    Relation.reflTransGen_iff_eq (fun b h => Finset.notMem_empty _ h)]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨hv, rfl⟩

/-- With no edges, every point is its own component: `c = |V|`. -/
theorem numComps_empty (V : Finset ℂ) : numComps V ∅ = V.card := by
  unfold numComps compsOf
  refine Finset.card_image_of_injOn fun v hv w hw h => ?_
  have h' : ({v} : Finset ℂ) = {w} := (compOf_empty hv).symm.trans (h.trans (compOf_empty hw))
  exact Finset.singleton_injective h'

/-- The component map of a smaller edge set, pushed to the larger one. -/
noncomputable def coarsen (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (K : Finset ℂ) : Finset ℂ :=
  V.filter (fun w => ∃ x ∈ K, Relation.ReflTransGen (fun x y => s(x, y) ∈ E) x w)

theorem coarsen_compOf {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : E' ⊆ E) {v : ℂ} (hv : v ∈ V) :
    coarsen V E (compOf V E' v) = compOf V E v := by
  ext w
  unfold coarsen
  rw [Finset.mem_filter, mem_compOf]
  constructor
  · rintro ⟨hw, x, hx, hxw⟩
    have hvx := (mem_compOf.1 hx).2
    exact ⟨hw, (Relation.ReflTransGen.mono (fun a b hab => h hab) _ _ hvx).trans hxw⟩
  · rintro ⟨hw, hvw⟩
    exact ⟨hw, v, self_mem_compOf hv, hvw⟩

theorem compsOf_eq_image_coarsen {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : E' ⊆ E) :
    compsOf V E = (compsOf V E').image (coarsen V E) := by
  unfold compsOf
  rw [Finset.image_image]
  exact Finset.image_congr fun v hv => (coarsen_compOf h (Finset.mem_coe.1 hv)).symm

/-- Removing edges never lowers the number of components. -/
theorem numComps_le_of_subset {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : E' ⊆ E) :
    numComps V E ≤ numComps V E' := by
  unfold numComps
  rw [compsOf_eq_image_coarsen h]
  exact Finset.card_image_le

/-- Removing a bridge (an edge whose ends are not joined without it) raises the number of
components. -/
theorem numComps_add_one_le_erase {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ} (ha : a ∈ V)
    (hb : b ∈ V) (he : s(a, b) ∈ E)
    (hr : ¬ Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b) :
    numComps V E + 1 ≤ numComps V (E.erase s(a, b)) := by
  unfold numComps
  have hsub : E.erase s(a, b) ⊆ E := Finset.erase_subset _ _
  rw [compsOf_eq_image_coarsen hsub]
  have hle := Finset.card_image_le (s := compsOf V (E.erase s(a, b))) (f := coarsen V E)
  have hne : ((compsOf V (E.erase s(a, b))).image (coarsen V E)).card ≠
      (compsOf V (E.erase s(a, b))).card := by
    intro hc
    have hinj := Finset.card_image_iff.1 hc
    have hKa : compOf V (E.erase s(a, b)) a ∈ compsOf V (E.erase s(a, b)) :=
      Finset.mem_image_of_mem _ ha
    have hKb : compOf V (E.erase s(a, b)) b ∈ compsOf V (E.erase s(a, b)) :=
      Finset.mem_image_of_mem _ hb
    have hab : compOf V E a = compOf V E b := (compOf_eq_iff hb).2 (Relation.ReflTransGen.single he)
    have := hinj hKa hKb (by rw [coarsen_compOf hsub ha, coarsen_compOf hsub hb, hab])
    exact hr ((compOf_eq_iff hb).1 this)
  omega

/-- A forest has `|E| + c = |V|`; here the direction used: `|E| + c ≤ |V|`. -/
theorem card_add_numComps_le_of_forest : ∀ (k : ℕ) {V : Finset ℂ} {E : Finset (Sym2 ℂ)},
    E.card = k → (∀ e ∈ E, ∀ v ∈ e, v ∈ V) → EstablishedExternalResults.IsForestE E →
    E.card + numComps V E ≤ V.card := by
  intro k
  induction k with
  | zero =>
    intro V E hk _ _
    rw [Finset.card_eq_zero.1 hk, numComps_empty, Finset.card_empty, zero_add]
  | succ k ih =>
    intro V E hk hEV hF
    obtain ⟨e, he⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
    induction e using Sym2.ind with
    | _ a b =>
      have hr := hF a b he
      have h1 := ih (E := E.erase s(a, b)) (by rw [Finset.card_erase_of_mem he, hk]; rfl)
        (fun e' he' v hv => hEV e' (Finset.mem_erase.1 he').2 v hv)
        (hF.mono (Finset.erase_subset _ _))
      have h2 := numComps_add_one_le_erase (hEV _ he a (Sym2.mem_mk_left a b))
        (hEV _ he b (Sym2.mem_mk_right a b)) he hr
      rw [Finset.card_erase_of_mem he] at h1
      omega

/-- Removing an edge whose ends are joined without it leaves the components, so their number,
unchanged. -/
theorem numComps_erase_of_reach {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ}
    (hr : Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b) :
    numComps V (E.erase s(a, b)) = numComps V E := by
  have hstep : ∀ x y, s(x, y) ∈ E →
      Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) x y := by
    intro x y hxy
    by_cases h : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr
      · exact EstablishedExternalResults.reach_symm hr
    · exact Relation.ReflTransGen.single (Finset.mem_erase.2 ⟨h, hxy⟩)
  have hlift : ∀ v w, Relation.ReflTransGen (fun x y => s(x, y) ∈ E) v w →
      Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) v w := by
    intro v w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hyz ih => exact ih.trans (hstep _ _ hyz)
  have hcomp : compOf V (E.erase s(a, b)) = compOf V E := by
    funext v
    ext w
    rw [mem_compOf, mem_compOf]
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨hw, Relation.ReflTransGen.mono (fun x y hxy => Finset.mem_of_mem_erase hxy) _ _ h⟩
    · rintro ⟨hw, h⟩
      exact ⟨hw, hlift v w h⟩
  unfold numComps compsOf
  rw [hcomp]

/-- Removing a leaf `v` (whose only edge is `s(v, w)`, `w ≠ v`) together with its edge leaves the
number of components unchanged. -/
theorem numComps_erase_leaf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v w : ℂ}
    (hV : ∀ e ∈ E, ∀ x ∈ e, x ∈ V) (hvw : v ≠ w) (he : s(v, w) ∈ E)
    (hleaf : ∀ e ∈ E, v ∈ e → e = s(v, w)) :
    numComps (V.erase v) (E.erase s(v, w)) = numComps V E := by
  have hw : w ∈ V := hV _ he w (Sym2.mem_mk_right v w)
  have hwV' : w ∈ V.erase v := Finset.mem_erase.2 ⟨hvw.symm, hw⟩
  have hkey : ∀ u, u ≠ v → ∀ x, Relation.ReflTransGen (fun x y => s(x, y) ∈ E) u x →
      (x ≠ v → Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(v, w)) u x) ∧
      (x = v → Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(v, w)) u w) := by
    intro u hu x h
    induction h with
    | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd h hu⟩
    | @tail b c _ hbc ih =>
      constructor
      · intro hc
        by_cases hb : b = v
        · rw [hb] at hbc
          rcases Sym2.eq_iff.1 (hleaf _ hbc (Sym2.mem_mk_left v c)) with ⟨-, h1⟩ | ⟨h1, -⟩
          · rw [h1]
            exact ih.2 hb
          · exact absurd h1 hvw
        · have hne : s(b, c) ≠ s(v, w) := by
            intro h
            have hvm : v ∈ s(b, c) := by rw [h]; exact Sym2.mem_mk_left v w
            rcases Sym2.mem_iff.1 hvm with h' | h'
            · exact hb h'.symm
            · exact hc h'.symm
          exact (ih.1 hb).tail (Finset.mem_erase.2 ⟨hne, hbc⟩)
      · intro hc
        rw [hc] at hbc
        rcases Sym2.eq_iff.1 (hleaf _ hbc (Sym2.mem_mk_right b v)) with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact absurd h1 hvw
        · have hbv : b ≠ v := by rw [h1]; exact hvw.symm
          have h2 := ih.1 hbv
          rw [h1] at h2
          exact h2
  have hcomp : ∀ u ∈ V.erase v, compOf (V.erase v) (E.erase s(v, w)) u = (compOf V E u).erase v := by
    intro u hu
    have hu' := Finset.mem_erase.1 hu
    ext x
    rw [mem_compOf, Finset.mem_erase, Finset.mem_erase, mem_compOf]
    constructor
    · rintro ⟨⟨hxv, hxV⟩, h⟩
      exact ⟨hxv, hxV, Relation.ReflTransGen.mono (fun a b hab => Finset.mem_of_mem_erase hab) _ _ h⟩
    · rintro ⟨hxv, hxV, h⟩
      exact ⟨⟨hxv, hxV⟩, (hkey u hu'.1 x h).1 hxv⟩
  have hvw_comp : compOf V E v = compOf V E w :=
    (compOf_eq_iff hw).2 (Relation.ReflTransGen.single he)
  have himg : compsOf V E = (V.erase v).image (compOf V E) := by
    unfold compsOf
    ext K
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases huv : u = v
      · exact ⟨w, hwV', by rw [huv, hvw_comp]⟩
      · exact ⟨u, Finset.mem_erase.2 ⟨huv, hu⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_of_mem_erase hu, rfl⟩
  have himg2 : (V.erase v).image (compOf (V.erase v) (E.erase s(v, w))) =
      ((V.erase v).image (compOf V E)).image (fun K => K.erase v) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun u hu => hcomp u hu
  unfold numComps
  rw [himg]
  unfold compsOf
  rw [himg2]
  apply Finset.card_image_of_injOn
  rintro K1 hK1 K2 hK2 h12
  rw [Finset.mem_coe, Finset.mem_image] at hK1 hK2
  obtain ⟨u1, hu1, rfl⟩ := hK1
  obtain ⟨u2, hu2, rfl⟩ := hK2
  have hu1' := Finset.mem_erase.1 hu1
  have hu2' := Finset.mem_erase.1 hu2
  have h1 : u1 ∈ (compOf V E u1).erase v := Finset.mem_erase.2 ⟨hu1'.1, self_mem_compOf hu1'.2⟩
  have h12' : (compOf V E u1).erase v = (compOf V E u2).erase v := h12
  rw [h12'] at h1
  exact compsOf_eq_of_mem (Finset.mem_image_of_mem _ hu1'.2) (Finset.mem_image_of_mem _ hu2'.2)
    (self_mem_compOf hu1'.2) (Finset.mem_of_mem_erase h1)

/- ### Euler's inequality with components -/

theorem ncard_faces_erase_cycle {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (hab : s(a, b) ∈ E)
    (hr : Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b) :
    (EstablishedExternalResults.faces V E).ncard =
      (EstablishedExternalResults.faces V (E.erase s(a, b))).ncard + 1 := by
  have hEeq : E = insert s(a, b) (E.erase s(a, b)) := (Finset.insert_erase hab).symm
  have hP' : EstablishedExternalResults.IsPlaneGraph V (insert s(a, b) (E.erase s(a, b))) := by
    rw [← hEeq]
    exact hP
  have h := EstablishedExternalResults.encard_faces_insert_cycle hP' (Finset.notMem_erase _ _)
    (EstablishedExternalResults.reach_symm hr) (hP.mem_V _ hab a (Sym2.mem_mk_left _ _))
  rw [← hEeq] at h
  have hP0 : EstablishedExternalResults.IsPlaneGraph V (E.erase s(a, b)) :=
    hP.mono subset_rfl (Finset.erase_subset _ _) (fun e he => hP.mem_V e (Finset.mem_erase.1 he).2)
  rw [← (EstablishedExternalResults.faces_finite hP).cast_ncard_eq,
    ← (EstablishedExternalResults.faces_finite hP0).cast_ncard_eq] at h
  exact_mod_cast h

/-- **Euler's inequality with components:** a plane graph with `c` components has
`|E| + 1 + c ≤ F + |V|` (`F` the number of faces, the outer one included). -/
theorem euler_ineq_comps : ∀ (k : ℕ) {V : Finset ℂ} {E : Finset (Sym2 ℂ)}, E.card = k →
    EstablishedExternalResults.IsPlaneGraph V E →
    E.card + 1 + numComps V E ≤ (EstablishedExternalResults.faces V E).ncard + V.card := by
  intro k
  induction k with
  | zero =>
    intro V E hk hP
    obtain rfl := Finset.card_eq_zero.1 hk
    have h := EstablishedExternalResults.encard_faces_empty (V := V)
    rw [← (EstablishedExternalResults.faces_finite hP).cast_ncard_eq] at h
    have h1 : (EstablishedExternalResults.faces V ∅).ncard = 1 := by exact_mod_cast h
    rw [numComps_empty, h1, Finset.card_empty]
  | succ k ih =>
    intro V E hk hP
    by_cases hcyc : ∃ a b, s(a, b) ∈ E ∧
        Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b
    · obtain ⟨a, b, hab, hr⟩ := hcyc
      have hP0 : EstablishedExternalResults.IsPlaneGraph V (E.erase s(a, b)) :=
        hP.mono subset_rfl (Finset.erase_subset _ _)
          (fun e he => hP.mem_V e (Finset.mem_erase.1 he).2)
      have ih0 := ih (by rw [Finset.card_erase_of_mem hab, hk]; rfl) hP0
      have hF := ncard_faces_erase_cycle hP hab hr
      have hc := numComps_le_of_subset (V := V) (Finset.erase_subset s(a, b) E)
      have hcard := Finset.card_erase_add_one hab
      omega
    · push Not at hcyc
      have hF : EstablishedExternalResults.IsForestE E := fun a b hab => hcyc a b hab
      have h1 : (EstablishedExternalResults.faces V E).ncard = 1 := by
        have h := EstablishedExternalResults.encard_faces_forest _ rfl hP hF
        rw [← (EstablishedExternalResults.faces_finite hP).cast_ncard_eq] at h
        exact_mod_cast h
      have h2 := card_add_numComps_le_of_forest _ rfl hP.mem_V hF
      omega

/-- **Sanity:** with `c = 1` this is the Factory's `euler_ineq` (`|E| + 2 ≤ F + |V|`). -/
theorem euler_ineq_of_numComps_eq_one {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) (hc : numComps V E = 1) :
    E.card + 2 ≤ (EstablishedExternalResults.faces V E).ncard + V.card := by
  have h := euler_ineq_comps _ rfl hP
  omega

/-- A connected graph (the Factory's `GraphConnected`) has one component. -/
theorem numComps_eq_one_of_connected {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hC : EstablishedExternalResults.GraphConnected V E) : numComps V E = 1 := by
  obtain ⟨⟨v, hv⟩, hall⟩ := hC
  unfold numComps
  rw [Finset.card_eq_one]
  refine ⟨compOf V E v, ?_⟩
  ext K
  rw [Finset.mem_singleton]
  constructor
  · intro hK
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (show K ∈ V.image (compOf V E) from hK)
    exact ((compOf_eq_iff hv).2 (hall w hw v hv))
  · rintro rfl
    exact Finset.mem_image_of_mem _ hv

/- ### Euler with edge-side face lengths and components, for a triangle-free unit graph -/

theorem four_le_sideLen_of_ne (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    {f0 f : Set ℂ}
    (hf0 : f0 ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (hf : f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (hne : f ≠ f0) : 4 ≤ sideLen X (EstablishedExternalResults.unitPairs X) f :=
  (four_le_bdryEdges_of_ne X hX htri hf0 hf hne).trans
    (card_bdryEdges_le_sideLen (EstablishedExternalResults.isPlaneGraph_unitPairs hX) hf)

/-- **Euler's inequality with edge-side face lengths and components:** for a triangle-free unit
graph on a 1-separated set `X` of `v` points with `e` edges and `c` components, any face `f0` and
any finite set `Fs` of other faces, `2e + 4c + ℓ(f0) + Σ_{f ∈ Fs} (ℓ(f) - 4) ≤ 4v`, lengths in
edge-sides. -/
theorem plane_unit_count_sides (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    (f0 : Set ℂ)
    (hf0 : f0 ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs,
      f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X) ∧ f ≠ f0) :
    2 * ((EstablishedExternalResults.unitPairs X).card : ℤ) +
        4 * (numComps X (EstablishedExternalResults.unitPairs X) : ℤ) +
        (sideLen X (EstablishedExternalResults.unitPairs X) f0 : ℤ) +
        ∑ f ∈ Fs, ((sideLen X (EstablishedExternalResults.unitPairs X) f : ℤ) - 4) ≤
      4 * (X.card : ℤ) := by
  have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
  have hfin := EstablishedExternalResults.faces_finite hP
  have heul := euler_ineq_comps _ rfl hP
  rw [Set.ncard_eq_toFinset_card _ hfin] at heul
  have hsum := sum_sideLen_le X (EstablishedExternalResults.unitPairs X) hfin.toFinset
  have hf0F : f0 ∈ hfin.toFinset := hfin.mem_toFinset.2 hf0
  have hFsub : Fs ⊆ hfin.toFinset.erase f0 := by
    intro f hf
    exact Finset.mem_erase.2 ⟨(hFs f hf).2, hfin.mem_toFinset.2 (hFs f hf).1⟩
  have hsplit1 := Finset.add_sum_erase hfin.toFinset
    (sideLen X (EstablishedExternalResults.unitPairs X)) hf0F
  have hsplit2 := Finset.sum_sdiff hFsub (f := sideLen X (EstablishedExternalResults.unitPairs X))
  have hR4 : 4 * (hfin.toFinset.erase f0 \ Fs).card ≤
      ∑ f ∈ hfin.toFinset.erase f0 \ Fs, sideLen X (EstablishedExternalResults.unitPairs X) f := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    have hf' := Finset.mem_sdiff.1 hf
    have hf'' := Finset.mem_erase.1 hf'.1
    exact four_le_sideLen_of_ne X hX htri hf0 (hfin.mem_toFinset.1 hf''.2) hf''.1
  have hRc : (hfin.toFinset.erase f0 \ Fs).card + Fs.card = (hfin.toFinset.erase f0).card :=
    Finset.card_sdiff_add_card_eq_card hFsub
  have hEc : (hfin.toFinset.erase f0).card + 1 = hfin.toFinset.card :=
    Finset.card_erase_add_one hf0F
  have hsumZ : ∑ f ∈ Fs, ((sideLen X (EstablishedExternalResults.unitPairs X) f : ℤ) - 4) =
      ((∑ f ∈ Fs, sideLen X (EstablishedExternalResults.unitPairs X) f : ℕ) : ℤ) -
        4 * (Fs.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  rw [hsumZ]
  omega

/- ### Components of `G[S]` -/

/-- The component of `p` in `G[S]`: the points `q` of `S` reachable from `p` along unit pairs of
`S` (in the drawing in `ℂ`; `reach_toC_iff` gives the reading in `ℝ²`). -/
noncomputable def unitComp (S : Finset ℝ²) (p : ℝ²) : Finset ℝ² :=
  S.filter (fun q => Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S)
    (Erdos99.toC p) (Erdos99.toC q))

/-- The components of `G[S]`, as finite sets of points of `S`. -/
noncomputable def unitComps (S : Finset ℝ²) : Finset (Finset ℝ²) := S.image (unitComp S)

/-- `c(S)`: the number of components of `G[S]`. -/
noncomputable def numUnitComps (S : Finset ℝ²) : ℕ :=
  numComps (Erdos99.cVerts S) (Erdos99.cUnitEdges S)

/-- A path of unit pairs in the drawing is a path of unit pairs of `S` in `ℝ²`. -/
theorem reach_toC_iff (S : Finset ℝ²) (p q : ℝ²) :
    Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S)
        (Erdos99.toC p) (Erdos99.toC q) ↔
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q := by
  constructor
  · intro h
    suffices H : ∀ w, Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S)
        (Erdos99.toC p) w →
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p (Erdos99.toC.symm w) by
      have := H _ h
      rwa [LinearIsometryEquiv.symm_apply_apply] at this
    intro w hw
    induction hw with
    | refl => rw [LinearIsometryEquiv.symm_apply_apply]
    | @tail b c _ hbc ih =>
      refine ih.tail ((mk_mem_cUnitEdges S _ _).1 ?_)
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      exact hbc
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact ih.tail ((mk_mem_cUnitEdges S b c).2 hbc)

theorem mem_unitComp {S : Finset ℝ²} {p q : ℝ²} :
    q ∈ unitComp S p ↔ q ∈ S ∧ Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S)
      (Erdos99.toC p) (Erdos99.toC q) := by
  unfold unitComp
  rw [Finset.mem_filter]

/-- In `ℝ²` words: `q` is in the component of `p` iff `q ∈ S` and a chain of unit steps inside `S`
leads from `p` to `q`. -/
theorem mem_unitComp_iff {S : Finset ℝ²} {p q : ℝ²} :
    q ∈ unitComp S p ↔ q ∈ S ∧ Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q := by
  rw [mem_unitComp, reach_toC_iff]

theorem unitComp_subset {S : Finset ℝ²} {p : ℝ²} : unitComp S p ⊆ S := Finset.filter_subset _ _

theorem self_mem_unitComp {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S) : p ∈ unitComp S p :=
  mem_unitComp.2 ⟨hp, Relation.ReflTransGen.refl⟩

theorem unitComp_eq_of_mem {S : Finset ℝ²} {p q : ℝ²} (hq : q ∈ unitComp S p) :
    unitComp S q = unitComp S p := by
  obtain ⟨-, hpq⟩ := mem_unitComp.1 hq
  ext u
  rw [mem_unitComp, mem_unitComp]
  constructor
  · rintro ⟨hu, hqu⟩
    exact ⟨hu, hpq.trans hqu⟩
  · rintro ⟨hu, hpu⟩
    exact ⟨hu, (EstablishedExternalResults.reach_symm hpq).trans hpu⟩

/-- A unit neighbour in `S` of a point of a component is in that component. -/
theorem mem_unitComp_of_dist {S : Finset ℝ²} {p x y : ℝ²} (hx : x ∈ unitComp S p) (hy : y ∈ S)
    (hxy : dist x y = 1) : y ∈ unitComp S p := by
  obtain ⟨hxS, hpx⟩ := mem_unitComp.1 hx
  exact mem_unitComp.2 ⟨hy, hpx.tail ((mk_mem_cUnitEdges S x y).2 ⟨hxS, hy, hxy⟩)⟩

theorem unitComp_eq_of_mem_both {S : Finset ℝ²} {p p' u : ℝ²} (hu : u ∈ unitComp S p)
    (hu' : u ∈ unitComp S p') : unitComp S p = unitComp S p' :=
  (unitComp_eq_of_mem hu).symm.trans (unitComp_eq_of_mem hu')

theorem compOf_toC (S : Finset ℝ²) (p : ℝ²) :
    compOf (Erdos99.cVerts S) (Erdos99.cUnitEdges S) (Erdos99.toC p) =
      (unitComp S p).image Erdos99.toC := by
  ext w
  rw [mem_compOf, Finset.mem_image]
  constructor
  · rintro ⟨hw, hpw⟩
    refine ⟨Erdos99.toC.symm w, mem_unitComp.2 ⟨Erdos99.mem_cVerts.1 hw, ?_⟩,
      LinearIsometryEquiv.apply_symm_apply _ _⟩
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hpw
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hqS, hpq⟩ := mem_unitComp.1 hq
    exact ⟨Finset.mem_image_of_mem _ hqS, hpq⟩

/-- `c(S)` is the number of components of `G[S]` as sets of points of `S`. -/
theorem card_unitComps (S : Finset ℝ²) : (unitComps S).card = numUnitComps S := by
  unfold numUnitComps numComps compsOf unitComps Erdos99.cVerts
  rw [Finset.image_image]
  have h : (compOf (S.image Erdos99.toC) (Erdos99.cUnitEdges S)) ∘ Erdos99.toC =
      (fun K => K.image Erdos99.toC) ∘ unitComp S := by
    funext p
    exact compOf_toC S p
  rw [h, ← Finset.image_image, Finset.card_image_of_injective _
    (Finset.image_injective Erdos99.toC.injective)]

theorem numUnitComps_pos {S : Finset ℝ²} (hne : S.Nonempty) : 0 < numUnitComps S := by
  rw [← card_unitComps]
  exact Finset.card_pos.2 (hne.image _)

theorem biUnion_unitComps (S : Finset ℝ²) : (unitComps S).biUnion id = S := by
  ext q
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨K, hK, hqK⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hK
    exact unitComp_subset hqK
  · intro hq
    exact ⟨unitComp S q, Finset.mem_image_of_mem _ hq, self_mem_unitComp hq⟩

theorem unitComps_pairwiseDisjoint (S : Finset ℝ²) :
    (unitComps S : Set (Finset ℝ²)).PairwiseDisjoint id := by
  intro K hK K' hK' hne
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK)
  obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK')
  show Disjoint (unitComp S p) (unitComp S p')
  rw [Finset.disjoint_left]
  intro u hu hu'
  exact hne (unitComp_eq_of_mem_both hu hu')

theorem edgesWithin_pairwiseDisjoint (A S : Finset ℝ²) :
    (unitComps S : Set (Finset ℝ²)).PairwiseDisjoint (fun K => edgesWithin A K) := by
  intro K hK K' hK' hne
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK)
  obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK')
  show Disjoint (edgesWithin A (unitComp S p)) (edgesWithin A (unitComp S p'))
  rw [Finset.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | _ x y =>
    rw [mk_mem_edgesWithin] at he he'
    exact hne (unitComp_eq_of_mem_both he.2.1 he'.2.1)

theorem edgesLeaving_pairwiseDisjoint (A S : Finset ℝ²) :
    (unitComps S : Set (Finset ℝ²)).PairwiseDisjoint (fun K => edgesLeaving A K) := by
  intro K hK K' hK' hne
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK)
  obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK')
  show Disjoint (edgesLeaving A (unitComp S p)) (edgesLeaving A (unitComp S p'))
  rw [Finset.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | _ x y =>
    rw [mk_mem_edgesLeaving] at he he'
    obtain ⟨⟨-, -, hxy⟩, h1⟩ := he
    obtain ⟨-, h2⟩ := he'
    have hyx : dist y x = 1 := by rw [dist_comm]; exact hxy
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases h2 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · exact hne (unitComp_eq_of_mem_both hx hx')
    · exact hy (mem_unitComp_of_dist hx (unitComp_subset hy') hxy)
    · exact hx (mem_unitComp_of_dist hy (unitComp_subset hx') hyx)
    · exact hne (unitComp_eq_of_mem_both hy hy')

theorem biUnion_edgesWithin_subset (A S : Finset ℝ²) :
    (unitComps S).biUnion (fun K => edgesWithin A K) ⊆ edgesWithin A S := by
  refine Finset.biUnion_subset.2 fun K hK => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hK
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mk_mem_edgesWithin] at he ⊢
    exact ⟨he.1, unitComp_subset he.2.1, unitComp_subset he.2.2⟩

theorem biUnion_edgesLeaving_subset (A S : Finset ℝ²) :
    (unitComps S).biUnion (fun K => edgesLeaving A K) ⊆ edgesLeaving A S := by
  refine Finset.biUnion_subset.2 fun K hK => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hK
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mk_mem_edgesLeaving] at he ⊢
    obtain ⟨hu, h1⟩ := he
    refine ⟨hu, ?_⟩
    have hyx : dist y x = 1 := by rw [dist_comm]; exact hu.2.2
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨unitComp_subset hx, fun hyS => hy (mem_unitComp_of_dist hx hyS hu.2.2)⟩
    · exact Or.inr ⟨fun hxS => hx (mem_unitComp_of_dist hy hxS hyx), unitComp_subset hy⟩

/-- **`MANTLE:M1` (a), summed over the components** of `G[S]`: for a pinned set and a set `S` of
non-diametral core points, `e(S) + ∂(S) ≥ 2|S| + c(S)`. -/
theorem IsPinned.comps_count {A : Finset ℝ²} (hA : IsPinned A) (S : Finset ℝ²)
    (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + numUnitComps S ≤ (edgesWithin A S).card + (edgesLeaving A S).card := by
  have hK : ∀ K ∈ unitComps S,
      2 * K.card + 1 ≤ (edgesWithin A K).card + (edgesLeaving A K).card := by
    intro K hK
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hK
    exact sub_patch_count_of_isPinned hA _ ⟨p, self_mem_unitComp hp⟩
      (unitComp_subset.trans hSC) (fun q hq => hST q (unitComp_subset hq))
  have hsum := Finset.sum_le_sum hK
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul, mul_one] at hsum
  have hS : ∑ K ∈ unitComps S, K.card = S.card := by
    have h := Finset.card_biUnion (unitComps_pairwiseDisjoint S)
    rw [biUnion_unitComps] at h
    exact h.symm
  have hW : ∑ K ∈ unitComps S, (edgesWithin A K).card ≤ (edgesWithin A S).card := by
    rw [← Finset.card_biUnion (edgesWithin_pairwiseDisjoint A S)]
    exact Finset.card_le_card (biUnion_edgesWithin_subset A S)
  have hL : ∑ K ∈ unitComps S, (edgesLeaving A K).card ≤ (edgesLeaving A S).card := by
    rw [← Finset.card_biUnion (edgesLeaving_pairwiseDisjoint A S)]
    exact Finset.card_le_card (biUnion_edgesLeaving_subset A S)
  rw [← card_unitComps]
  omega

/- ### `WALLS2:Z0` in edge-sides, with components -/

/-- `ℓ(f)`: the edge-side length of `f` as a face of `G[S]`. -/
noncomputable def unitSideLen (S : Finset ℝ²) (f : Set ℂ) : ℕ :=
  sideLen (Erdos99.cVerts S) (Erdos99.cUnitEdges S) f

/-- **`WALLS2:Z0`, main form (edge-sides, components).** For a pinned set `A` with minimum
distance at least 1 and no unit triangle, a set `S` of non-diametral core points, any face `f0` of
`G[S]` and any finite set `Fs` of other faces of `G[S]`:
`2 ∂(S) ≥ 6 c(S) + ℓ(f0) + Σ_{f ∈ Fs} (ℓ(f) - 4)`, lengths in edge-sides. -/
theorem IsPinned.cut_ineq_sides {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 * (numUnitComps S : ℤ) + (unitSideLen S f0 : ℤ) + ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  have hSA : S ⊆ A := fun p hp => core_subset A (hSC hp)
  have hM := hA.comps_count S hSC hST
  have h := plane_unit_count_sides (Erdos99.cVerts S)
    (Erdos99.cVerts_sep (isSeparated_of_subset hsep hSA))
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hSA)) f0 hf0 Fs hFs
  have hE : ((EstablishedExternalResults.unitPairs (Erdos99.cVerts S)).card : ℤ) =
      (edgesWithin A S).card := by
    exact_mod_cast card_cUnitEdges_eq_edgesWithin A S hSA
  have hV : ((Erdos99.cVerts S).card : ℤ) = S.card := by exact_mod_cast cVerts_card S
  rw [hE, hV] at h
  have h' : 2 * ((edgesWithin A S).card : ℤ) + 4 * (numUnitComps S : ℤ) + (unitSideLen S f0 : ℤ) +
      ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤ 4 * (S.card : ℤ) := h
  have hM' : 2 * (S.card : ℤ) + numUnitComps S ≤ (edgesWithin A S).card + (edgesLeaving A S).card := by
    exact_mod_cast hM
  linarith

/-- In `G[S]`, every face other than a given face `f0` has edge-side length at least 4. -/
theorem four_le_unitSideLen {A S : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hSA : S ⊆ A) {f0 f : Set ℂ} (hf0 : f0 ∈ unitFaces S)
    (hf : f ∈ unitFaces S) (hne : f ≠ f0) : 4 ≤ unitSideLen S f :=
  four_le_sideLen_of_ne _ (Erdos99.cVerts_sep (isSeparated_of_subset hsep hSA))
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hSA)) hf0 hf hne

/-- **`WALLS2:Z0`, per-component form:** with `f0` an unbounded face (`ℓ_out`) and `Fs` exactly the
bounded faces (`B = Σ (ℓ - 4)`): `2 ∂(S) ≥ 6c + ℓ_out + B`, i.e. `∂(S) ≥ 3c + (ℓ_out + B)/2`. -/
theorem IsPinned.cut_ineq_outer_sides {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (hf0b : ¬ Bornology.IsBounded f0)
    (Fs : Finset (Set ℂ)) (hFs : ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f) :
    6 * (numUnitComps S : ℤ) + (unitSideLen S f0 : ℤ) + ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  refine hA.cut_ineq_sides hsep htf S hSC hST f0 hf0 Fs (fun f hf => ?_)
  have h := (hFs f).1 hf
  refine ⟨h.1, fun hff => hf0b ?_⟩
  rw [← hff]
  exact h.2

/-- **`WALLS2:Z0`, the registry's literal form** for non-empty `S`:
`∂(S) ≥ 2c + 1 + (ℓ_out + B)/2`, as `4c + 2 + ℓ_out + B ≤ 2 ∂(S)`. -/
theorem IsPinned.cut_ineq_registry {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (hf0b : ¬ Bornology.IsBounded f0)
    (Fs : Finset (Set ℂ)) (hFs : ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f) :
    4 * (numUnitComps S : ℤ) + 2 + (unitSideLen S f0 : ℤ) + ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  have h := hA.cut_ineq_outer_sides hsep htf S hSC hST f0 hf0 hf0b Fs hFs
  have hc : (1 : ℤ) ≤ numUnitComps S := by exact_mod_cast numUnitComps_pos hne
  linarith

/- ### Several faces of `G` -/

/-- `a_F(S)`: the number of edge-sides of `F` (a face of the unit graph `G` on the core) whose edge
has both ends in `S`. -/
noncomputable def sideLenIn (A S : Finset ℝ²) (F : Set ℂ) : ℕ :=
  ∑ e ∈ (Erdos99.cUnitEdges (core A)).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S),
    edgeSides (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) e F

/-- The edges of `G` with both ends in `S ⊆ C` are the edges of `G[S]`. -/
theorem filter_cUnitEdges_core {A S : Finset ℝ²} (hSC : S ⊆ core A) :
    (Erdos99.cUnitEdges (core A)).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S) =
      Erdos99.cUnitEdges S := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_filter]
    unfold Erdos99.cUnitEdges
    rw [EstablishedExternalResults.mem_unitPairs, EstablishedExternalResults.mem_unitPairs,
      Erdos99.mem_cVerts, Erdos99.mem_cVerts, Erdos99.mem_cVerts, Erdos99.mem_cVerts]
    constructor
    · rintro ⟨⟨-, -, h⟩, hS⟩
      exact ⟨hS a (Sym2.mem_mk_left a b), hS b (Sym2.mem_mk_right a b), h⟩
    · rintro ⟨ha, hb, h⟩
      refine ⟨⟨hSC ha, hSC hb, h⟩, fun z hz => ?_⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact ha
      · exact hb

theorem sideLenIn_eq {A S : Finset ℝ²} (hSC : S ⊆ core A) (F : Set ℂ) :
    sideLenIn A S F = ∑ e ∈ Erdos99.cUnitEdges S,
      edgeSides (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) e F := by
  unfold sideLenIn
  rw [filter_cUnitEdges_core hSC]

theorem sideLenIn_mono (A : Finset ℝ²) {S S' : Finset ℝ²} (h : S ⊆ S') (F : Set ℂ) :
    sideLenIn A S F ≤ sideLenIn A S' F := by
  unfold sideLenIn
  refine Finset.sum_le_sum_of_subset fun e he => ?_
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun z hz => h (he.2 z hz)⟩

/-- `a_F(C)` is the whole edge-side length of `F` in `G`. -/
theorem sideLenIn_core (A : Finset ℝ²) (F : Set ℂ) :
    sideLenIn A (core A) F = sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) F := by
  rw [sideLenIn_eq (subset_refl _)]
  rfl

/-- **Edge-sides of faces of `G` inside faces of `G[S]`** (`WALLS2:Z0`'s second part, the step T55
names). For `S ⊆ C`, a finite set `𝓕` of faces of `G` and a finite set `Φs` of faces of `G[S]`
such that every `F ∈ 𝓕` lies in some `Φ ∈ Φs`: `Σ_{F ∈ 𝓕} a_F(S) ≤ Σ_{Φ ∈ Φs} ℓ(Φ)`. Edge by
edge: an edge-side of `F` with both ends in `S` is an edge-side of the face of `G[S]` holding `F`,
and the sides of different faces of `G` are different sides. -/
theorem sum_sideLenIn_le {A S : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSC : S ⊆ core A) (𝓕 Φs : Finset (Set ℂ)) (hΦs : ∀ Φ ∈ Φs, Φ ∈ unitFaces S)
    (hcov : ∀ F ∈ 𝓕, ∃ Φ ∈ Φs, F ⊆ Φ) :
    ∑ F ∈ 𝓕, sideLenIn A S F ≤ ∑ Φ ∈ Φs, unitSideLen S Φ := by
  have hCA : core A ⊆ A := core_subset A
  have hP := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep hCA)
  have hPS := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (hSC.trans hCA))
  have hV := cVerts_mono hSC
  have hE := cUnitEdges_mono hSC
  have key : ∀ a b, s(a, b) ∈ Erdos99.cUnitEdges S →
      leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) a b ∈ 𝓕 →
      leftFace (Erdos99.cVerts S) (Erdos99.cUnitEdges S) a b ∈ Φs := by
    intro a b he hF
    obtain ⟨Φ, hΦ, hsub⟩ := hcov _ hF
    rw [leftFace_eq_of_subset hP hPS hV hE he (hΦs Φ hΦ) hsub]
    exact hΦ
  simp only [sideLenIn_eq hSC]
  unfold unitSideLen sideLen
  rw [Finset.sum_comm, Finset.sum_comm (s := Φs)]
  refine Finset.sum_le_sum fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [sum_edgeSides, sum_edgeSides]
    have h1 := key a b he
    have h2 := key b a (swap_mem_edges he)
    have e1 : (if leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) a b ∈ 𝓕
        then 1 else 0) ≤
        (if leftFace (Erdos99.cVerts S) (Erdos99.cUnitEdges S) a b ∈ Φs then 1 else 0) := by
      split_ifs with hx hy <;> first | omega | exact absurd (h1 hx) hy
    have e2 : (if leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) b a ∈ 𝓕
        then 1 else 0) ≤
        (if leftFace (Erdos99.cVerts S) (Erdos99.cUnitEdges S) b a ∈ Φs then 1 else 0) := by
      split_ifs with hx hy <;> first | omega | exact absurd (h2 hx) hy
    omega

/-- The faces of `G[S]` holding some face of a finite set `𝓕` of faces of `G` are at most `|𝓕|`
in number (faces of `G` are non-empty and faces of `G[S]` are disjoint). -/
theorem card_superFaces_le {A S : Finset ℝ²} (𝓕 Φs : Finset (Set ℂ))
    (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (hΦs : ∀ Φ ∈ Φs, Φ ∈ unitFaces S ∧ ∃ F ∈ 𝓕, F ⊆ Φ) :
    Φs.card ≤ 𝓕.card := by
  let g : Set ℂ → Set ℂ := fun Φ => if h : ∃ F ∈ 𝓕, F ⊆ Φ then h.choose else ∅
  have hg : ∀ Φ ∈ Φs, g Φ ∈ 𝓕 ∧ g Φ ⊆ Φ := by
    intro Φ hΦ
    have h := (hΦs Φ hΦ).2
    simp only [g, dif_pos h]
    exact h.choose_spec
  refine Finset.card_le_card_of_injOn g (fun Φ hΦ => (hg Φ (Finset.mem_coe.1 hΦ)).1) ?_
  intro Φ hΦ Φ' hΦ' heq
  have h1 := hg Φ (Finset.mem_coe.1 hΦ)
  have h2 := hg Φ' (Finset.mem_coe.1 hΦ')
  obtain ⟨y, hy⟩ := face_nonempty (h𝓕 _ h1.1)
  exact face_eq_of_mem (hΦs Φ hΦ).1 (hΦs Φ' hΦ').1 (h1.2 hy) (h2.2 (heq ▸ hy))

/-- **`WALLS2:Z0`, several faces of `G`.** For a finite set `𝓕` of faces of `G` (bounded or outer)
and a non-empty set `S` of non-diametral core points of a pinned set:
`2 ∂(S) ≥ 6 + Σ_{F ∈ 𝓕} a_F(S) - 4|𝓕|`, i.e. `∂(S) ≥ 3 + (Σ a_F(S) - 4|𝓕|)/2`, in edge-sides. -/
theorem IsPinned.cut_ineq_faces {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) :
    6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  have hSA : S ⊆ A := fun p hp => core_subset A (hSC hp)
  have hS : Erdos99.IsSeparated S := isSeparated_of_subset hsep hSA
  have hfin := unitFaces_finite S hS
  set Φs := hfin.toFinset.filter (fun Φ => ∃ F ∈ 𝓕, F ⊆ Φ) with hΦsdef
  have hΦs : ∀ Φ ∈ Φs, Φ ∈ unitFaces S ∧ ∃ F ∈ 𝓕, F ⊆ Φ := by
    intro Φ hΦ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hΦ
    exact hΦ
  have hcov : ∀ F ∈ 𝓕, ∃ Φ ∈ Φs, F ⊆ Φ := by
    intro F hF
    obtain ⟨Φ, hΦ, hFΦ, -⟩ := exists_face_superset A S hSC F (h𝓕 F hF)
    exact ⟨Φ, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hΦ, F, hF, hFΦ⟩, hFΦ⟩
  have hsum := sum_sideLenIn_le hsep hSC 𝓕 Φs (fun Φ hΦ => (hΦs Φ hΦ).1) hcov
  have hcard := card_superFaces_le 𝓕 Φs h𝓕 hΦs
  have hc : (1 : ℤ) ≤ numUnitComps S := by exact_mod_cast numUnitComps_pos hne
  have hsumZ : ∑ Φ ∈ Φs, ((unitSideLen S Φ : ℤ) - 4) =
      ((∑ Φ ∈ Φs, unitSideLen S Φ : ℕ) : ℤ) - 4 * (Φs.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  have hsum' : (∑ F ∈ 𝓕, (sideLenIn A S F : ℤ)) ≤ ((∑ Φ ∈ Φs, unitSideLen S Φ : ℕ) : ℤ) := by
    exact_mod_cast hsum
  have hcard' : (Φs.card : ℤ) ≤ 𝓕.card := by exact_mod_cast hcard
  -- the main form, with `f0` a face outside `Φs` if there is one, else with `f0 ∈ Φs`
  have hmain : 6 + ∑ Φ ∈ Φs, ((unitSideLen S Φ : ℤ) - 4) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
    by_cases hout : ∃ f0 ∈ unitFaces S, f0 ∉ Φs
    · obtain ⟨f0, hf0, hf0n⟩ := hout
      have h := hA.cut_ineq_sides hsep htf S hSC hST f0 hf0 Φs
        (fun f hf => ⟨(hΦs f hf).1, fun h => hf0n (h ▸ hf)⟩)
      have h0 : (0 : ℤ) ≤ unitSideLen S f0 := by positivity
      linarith
    · push Not at hout
      obtain ⟨f0, hf0, -⟩ := exists_unbounded_unitFace S hS
      have hf0Φ := hout f0 hf0
      have h := hA.cut_ineq_sides hsep htf S hSC hST f0 hf0 (Φs.erase f0)
        (fun f hf => ⟨(hΦs f (Finset.mem_of_mem_erase hf)).1, Finset.ne_of_mem_erase hf⟩)
      have hsplit := Finset.add_sum_erase Φs (fun Φ => ((unitSideLen S Φ : ℤ) - 4)) hf0Φ
      linarith
  rw [hsumZ] at hmain
  linarith

/-- **`WALLS2:Z0`, one face of `G`, 2-stronger form:** for every face `F` of `G` (bounded or
outer), `2 ∂(S) ≥ 6 + a_F(S)` in edge-sides. -/
theorem IsPinned.cut_ineq_one_face_sides {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (sideLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  obtain ⟨Φ, hΦ, hFΦ, -⟩ := exists_face_superset A S hSC F hF
  have hsum := sum_sideLenIn_le hsep hSC {F} {Φ} (fun Φ' hΦ' => (Finset.mem_singleton.1 hΦ') ▸ hΦ)
    (fun F' hF' => ⟨Φ, Finset.mem_singleton_self Φ, (Finset.mem_singleton.1 hF') ▸ hFΦ⟩)
  rw [Finset.sum_singleton, Finset.sum_singleton] at hsum
  have h := hA.cut_ineq_sides hsep htf S hSC hST Φ hΦ ∅ (fun f hf => absurd hf (Finset.notMem_empty f))
  rw [Finset.sum_empty, add_zero] at h
  have hc : (1 : ℤ) ≤ numUnitComps S := by exact_mod_cast numUnitComps_pos hne
  have hsum' : (sideLenIn A S F : ℤ) ≤ unitSideLen S Φ := by exact_mod_cast hsum
  linarith

/-- **`WALLS2:Z0`, one face, the registry's form:** `∂(S) ≥ a_F(S)/2 + 1` for every face of `G`. -/
theorem IsPinned.cut_ineq_one_face_sides_registry {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    sideLenIn A S F + 2 ≤ 2 * (edgesLeaving A S).card := by
  have h := hA.cut_ineq_one_face_sides hsep htf S hne hSC hST F hF
  omega

/- ### Convex faces and face polygons -/

/-- For a convex face `F` of `G` (for example a bounded face of the core of a set in normal form),
`a_F(S)` in edge-sides equals push 2's `a′_F(S)` in distinct edges. -/
theorem sideLenIn_eq_faceLenIn_of_convex {A : Finset ℝ²}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (S : Finset ℝ²) {F : Set ℂ}
    (hF : F ∈ coreFaces A) (hc : Convex ℝ F) : sideLenIn A S F = faceLenIn A S F := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  unfold sideLenIn faceLenIn
  have hsub : (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).filter
        (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S) ⊆
      (Erdos99.cUnitEdges (core A)).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨bdryEdges_subset _ F he.1, he.2⟩
  have hzero : ∀ e ∈ (Erdos99.cUnitEdges (core A)).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S),
      e ∉ (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).filter
        (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S) →
      edgeSides (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) e F = 0 := by
    intro e he hne
    rw [Finset.mem_filter] at he hne
    have hnb : e ∉ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F :=
      fun h => hne ⟨h, he.2⟩
    have := (one_le_edgeSides_iff hPl he.1 hF).not.2 hnb
    omega
  rw [← Finset.sum_subset hsub hzero, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := (Finset.mem_filter.1 he).1
  have heE := bdryEdges_subset _ F he'
  have h1 := (one_le_edgeSides_iff hPl heE hF).2 he'
  induction e using Sym2.ind with
  | _ a b =>
    have h2 := edgeSides_le_one_of_convex hPl heE hF hc
    omega

theorem IsFacePolygon.convex {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    Convex ℝ F := by
  rw [hP.2.2.1]
  exact (convex_convexHull ℝ _).interior

/-- **On a face polygon, edge-sides are sides:** `ℓ(F) = |P|` (push 3's `a′ = a`). -/
theorem IsFacePolygon.sideLen_eq {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hF : F ∈ coreFaces A) :
    sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) F = P.card := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  rw [sideLen_eq_card_bdryEdges_of_convex hPl hF hP.convex]
  exact hP.card_bdryEdges hF

/-- On a face polygon, `a_F(S)` is the number of sides of `P` with both ends in `S`. -/
theorem IsFacePolygon.sideLenIn_eq {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hF : F ∈ coreFaces A) (S : Finset ℝ²) : sideLenIn A S F = (sidesIn P S).card := by
  rw [sideLenIn_eq_faceLenIn_of_convex hsep S hF hP.convex, faceLenIn_eq_sidesIn hP S]

/- ### The outer face of `G[S]` -/

/-- The complement of a closed disc of radius `r ≥ 0` about 0 is preconnected. -/
theorem isPreconnected_norm_gt (r : ℝ) (hr : 0 ≤ r) : IsPreconnected {z : ℂ | r < ‖z‖} := by
  have himg : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) ''
      (Set.Ioi r ×ˢ Set.univ) = {z : ℂ | r < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have ht' : r < t := ht
      show r < ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact ht'
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, Set.mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← himg]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

/-- **A plane graph has at most one unbounded face** (outside a disc holding the drawing, the
complement is connected). -/
theorem unbounded_face_unique {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f g : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hg : g ∈ EstablishedExternalResults.faces V E)
    (hfb : ¬ Bornology.IsBounded f) (hgb : ¬ Bornology.IsBounded g) : f = g := by
  obtain ⟨r0, hr0⟩ := (Erdos99.isCompact_drawing V E).isBounded.subset_closedBall 0
  set r := max r0 0 with hr
  have hD : ∀ z ∈ EstablishedExternalResults.drawing V E, ‖z‖ ≤ r := by
    intro z hz
    have := hr0 hz
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hU : {z : ℂ | r < ‖z‖} ⊆ (EstablishedExternalResults.drawing V E)ᶜ :=
    fun z hz hzd => absurd (hD z hzd) (not_le.2 hz)
  have hpre := isPreconnected_norm_gt r (le_max_right _ _)
  have hfar : ∀ h : Set ℂ, h ∈ EstablishedExternalResults.faces V E → ¬ Bornology.IsBounded h →
      {z : ℂ | r < ‖z‖} ⊆ h := by
    intro h hh hhb
    obtain ⟨z, hzh, hz⟩ : ∃ z ∈ h, r < ‖z‖ := by
      by_contra hcon
      push Not at hcon
      apply hhb
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hcon z hz
    obtain ⟨x, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hh
    rw [connectedComponentIn_eq hzh]
    exact hpre.subset_connectedComponentIn hz hU
  have hz : ((r + 1 : ℝ) : ℂ) ∈ {z : ℂ | r < ‖z‖} := by
    show r < ‖((r + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right r0 0])]
    linarith
  exact face_eq_of_mem hf hg (hfar f hf hfb hz) (hfar g hg hgb hz)

theorem existsUnique_unbounded_unitFace (S : Finset ℝ²) (hS : Erdos99.IsSeparated S) :
    ∃! f, f ∈ unitFaces S ∧ ¬ Bornology.IsBounded f := by
  obtain ⟨f0, hf0, hf0b⟩ := exists_unbounded_unitFace S hS
  exact ⟨f0, ⟨hf0, hf0b⟩, fun g hg => unbounded_face_unique hg.1 hf0 hg.2 hf0b⟩

/-- `O`, the outer face of `G[S]` (the unbounded face; unique by `existsUnique_unbounded_unitFace`). -/
noncomputable def outerFace (S : Finset ℝ²) : Set ℂ :=
  Classical.epsilon (fun f => f ∈ unitFaces S ∧ ¬ Bornology.IsBounded f)

/-- The bounded faces of `G[S]`, as a finite set (empty when `G[S]` has infinitely many faces,
which no separated `S` has: `mem_boundedFaces`). -/
noncomputable def boundedFaces (S : Finset ℝ²) : Finset (Set ℂ) :=
  if h : (unitFaces S).Finite then h.toFinset.filter (fun f => Bornology.IsBounded f) else ∅

/-- `ℓ_out(S)`: the edge-side length of the outer face of `G[S]`. -/
noncomputable def ellOut (S : Finset ℝ²) : ℕ := unitSideLen S (outerFace S)

/-- `B(S)`: the sum over the bounded faces of `G[S]` of `(ℓ - 4)`. -/
noncomputable def excessB (S : Finset ℝ²) : ℤ :=
  ∑ f ∈ boundedFaces S, ((unitSideLen S f : ℤ) - 4)

theorem outerFace_spec (S : Finset ℝ²) (hS : Erdos99.IsSeparated S) :
    outerFace S ∈ unitFaces S ∧ ¬ Bornology.IsBounded (outerFace S) :=
  Classical.epsilon_spec (exists_unbounded_unitFace S hS)

theorem eq_outerFace (S : Finset ℝ²) (hS : Erdos99.IsSeparated S) {f : Set ℂ}
    (hf : f ∈ unitFaces S) (hfb : ¬ Bornology.IsBounded f) : f = outerFace S :=
  unbounded_face_unique hf (outerFace_spec S hS).1 hfb (outerFace_spec S hS).2

theorem mem_boundedFaces (S : Finset ℝ²) (hS : Erdos99.IsSeparated S) (f : Set ℂ) :
    f ∈ boundedFaces S ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f := by
  unfold boundedFaces
  rw [dif_pos (unitFaces_finite S hS), Finset.mem_filter, Set.Finite.mem_toFinset]

/-- Every bounded face of `G[S]` has `ℓ ≥ 4` (no unit triangle), so `B(S) ≥ 0`. -/
theorem excessB_nonneg {A S : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hSA : S ⊆ A) : 0 ≤ excessB S := by
  have hS : Erdos99.IsSeparated S := isSeparated_of_subset hsep hSA
  unfold excessB
  refine Finset.sum_nonneg fun f hf => ?_
  have hf' := (mem_boundedFaces S hS f).1 hf
  have h4 := four_le_unitSideLen hsep htf hSA (outerFace_spec S hS).1 hf'.1
    (fun h => (outerFace_spec S hS).2 (h ▸ hf'.2))
  have h4' : (4 : ℤ) ≤ unitSideLen S f := by exact_mod_cast h4
  linarith

/-- **`WALLS2:Z0`, the row's per-component form:** `∂(S) ≥ 3c + (ℓ_out + B)/2`, as
`6c + ℓ_out + B ≤ 2 ∂(S)`. -/
theorem IsPinned.cut_ineq_ellOut {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    6 * (numUnitComps S : ℤ) + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  have hSA : S ⊆ A := fun p hp => core_subset A (hSC hp)
  have hS : Erdos99.IsSeparated S := isSeparated_of_subset hsep hSA
  exact hA.cut_ineq_outer_sides hsep htf S hSC hST (outerFace S) (outerFace_spec S hS).1
    (outerFace_spec S hS).2 (boundedFaces S) (mem_boundedFaces S hS)

/-- **`WALLS2:Z0`, the row's literal form:** for non-empty `S`, `∂(S) ≥ 2c + 1 + (ℓ_out + B)/2`, as
`4c + 2 + ℓ_out + B ≤ 2 ∂(S)`. -/
theorem IsPinned.cut_ineq_ellOut_registry {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    4 * (numUnitComps S : ℤ) + 2 + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  have h := hA.cut_ineq_ellOut hsep htf S hSC hST
  have hc : (1 : ℤ) ≤ numUnitComps S := by exact_mod_cast numUnitComps_pos hne
  linarith

/- ### The classes: normal form, minimal and lex-minimal optima -/

theorem IsNormalForm.cut_ineq_sides {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 * (numUnitComps S : ℤ) + (unitSideLen S f0 : ℤ) + ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_sides hsep htf S hSC hST f0 hf0 Fs hFs

theorem IsNormalForm.cut_ineq_ellOut {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    6 * (numUnitComps S : ℤ) + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_ellOut hsep htf S hSC hST

theorem IsNormalForm.cut_ineq_ellOut_registry {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    4 * (numUnitComps S : ℤ) + 2 + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_ellOut_registry hsep htf S hne hSC hST

theorem IsNormalForm.cut_ineq_faces {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) :
    6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_faces hsep htf S hne hSC hST 𝓕 h𝓕

theorem IsNormalForm.cut_ineq_one_face_sides {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (sideLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_one_face_sides hsep htf S hne hSC hST F hF

theorem IsMinimalOptimum.cut_ineq_ellOut {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (S : Finset ℝ²) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    6 * (numUnitComps S : ℤ) + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isNormalForm.cut_ineq_ellOut h.isOptimal.sep h.triangleFree S hSC hST

theorem IsMinimalOptimum.cut_ineq_faces {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) :
    6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isNormalForm.cut_ineq_faces h.isOptimal.sep h.triangleFree S hne hSC hST 𝓕 h𝓕

theorem IsLexMinimalOptimum.cut_ineq_ellOut {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (S : Finset ℝ²) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    6 * (numUnitComps S : ℤ) + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isMinimalOptimum.cut_ineq_ellOut S hSC hST

theorem IsLexMinimalOptimum.cut_ineq_faces {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) :
    6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isMinimalOptimum.cut_ineq_faces S hne hSC hST 𝓕 h𝓕

end Erdos99Lean
