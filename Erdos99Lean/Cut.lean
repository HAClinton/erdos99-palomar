module

public import Erdos99Lean.NF
public import Reduction.Core01

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the cut inequality `WALLS2:Z0`

Workspace file `data/erdos-99/lean/Erdos99Lean/Cut.lean` (stage 3, second push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The plane-graph layer is the Factory Droid chain's (`factory-ahmet-demirbas/erdos99-reduction`,
commit `6ac62e9`, Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0,
for the copied parts), vendored unchanged in `data/erdos-99/lean/vendor/factory/`
(`Reduction/Core01.lean`, `Reduction/RobustInterface.lean`; `VENDOR.md`). Used here, all from the
general layer (none is stated with `Core01`'s redefined `Erdos99.IsOptimal`):
`EstablishedExternalResults.isPlaneGraph_unitPairs`, `euler_ineq`, `encard_faces_bdry_le_two`,
`not_forest_bdryEdges`, `cycle_of_not_forest`, `faces_finite`, `mem_faces_iff`, `mem_unitPairs`,
`unit_graph_counts` (only in `card_unitEdges_add_two_le`); and `Erdos99.toC`, `dist_toC`, `cVerts`,
`cUnitEdges`, `faceSize`, `mem_cVerts`, `cVerts_sep`, `cVerts_tri`, `cUnitEdges_isPlaneGraph`,
`unitPairs_image`, `isCompact_drawing`, `exists_not_mem_of_isBounded`.
The transport is `Erdos99.toC` of `Core01.lean` line 4366 (an isometry `ℝ² ≃ ℂ`), not the
`E99.Skeleton.toC` of `SkeletonEHyp.lean`.

## Setting and words

`A` is a finite set of points with minimum distance at least 1 and no unit triangle, which is
pinned (`IsPinned`, `M1.lean`: a field that is 0 on the diametral points and `≥ 0` on every unit
pair is 0 on the core); every set in normal form is pinned (`IsNormalForm.isPinned`). `C = core A`,
`T = diamPoints A`. For a set `S` of points, `G[S]` is the unit graph on `S`, drawn in the complex
plane through `Erdos99.toC`: vertices `Erdos99.cVerts S`, edges `Erdos99.cUnitEdges S` (the unit
pairs of `S`). A face of `G[S]` is a connected component of the complement of its drawing (outer
face included). **Face lengths are counted in distinct boundary edges** (the Factory's
`bdryEdges`: the edges whose open segment meets the closure of the face). The registry counts
edge-sides, so a unit pair with the same face on both sides counts once here and twice there
(see `CutExamples.lean`, `pendant_control`).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z0` (cut inequality), PARTLY: in distinct boundary edges and with `c(S)` replaced by 1.
  - `IsPinned.cut_ineq`: for every non-empty `S ⊆ C ∖ T`, every face `f0` of `G[S]` and every
    finite set `Fs` of other faces of `G[S]`:
    `2 ∂(S) ≥ 6 + len′(f0) + Σ_{f ∈ Fs} (len′(f) - 4)`. With `f0` the outer face and `Fs` the
    bounded faces (`IsPinned.cut_ineq_outer`) this is `∂(S) ≥ 3 + (ℓ′_out(S) + B′(S))/2`.
  - `IsPinned.cut_ineq_one_face`: for every face `F` of the unit graph `G` on `C`,
    `∂(S) ≥ 3 + a′_F/2`, where `a′_F` counts the distinct boundary edges of `F` with both ends
    in `S`; `IsPinned.cut_ineq_one_face_registry`: the registry's `∂(S) ≥ a′_F/2 + 1`.
* `WALLS2:Z1`, last sentence (`|E(G)| ≤ 2|C| - 4` is replaced by the weaker `|E(G)| + 2 ≤ 2|C|`
  of the Factory): `card_unitEdges_add_two_le`.

## Definitions, in plain words

* `unitFaces S`: the faces of `G[S]`.
* `coreFaces A`: the faces of the unit graph `G` on the core of `A` (that is, `unitFaces (core A)`).
* `faceLen S f`: the length of `f` as a face of `G[S]`, in distinct boundary edges (the Factory's
  `Erdos99.faceSize S f`, `faceLen_eq_faceSize`).
* `faceLenIn A S F`: `a′_F`, the number of distinct boundary edges of `F` (a face of `G`) whose two
  ends lie in `S`.
* `planeFaceLen X f`: the same length for the unit graph on a finite set `X` of complex numbers
  (`faceLen S f` is `planeFaceLen (Erdos99.cVerts S) f`).

## Theorems, in plain words

Transport and plane-graph facts (no optimality):
* `cVerts_card`: `G[S]` has `|S|` vertices.
* `mk_mem_cUnitEdges`: `s(toC p, toC q)` is an edge of `G[S]` iff `p, q ∈ S` and `dist p q = 1`.
* `unitEdges_image_toC`: the image of our `unitEdges S` under `toC` is `cUnitEdges S`.
* `card_cUnitEdges`: `G[S]` has `(unitEdges S).card` edges.
* `edgesWithin_eq_unitEdges`: for `S ⊆ A`, `edgesWithin A S = unitEdges S`.
* `edgesWithin_image_toC`, `card_cUnitEdges_eq_edgesWithin`: for `S ⊆ A`, the image of
  `edgesWithin A S` under `toC` is `cUnitEdges S`, and `G[S]` has e(S) edges.
* `isSeparated_of_subset`, `not_hasUnitTriangle_of_subset`: a subset of `A` keeps minimum distance
  `≥ 1` and has no unit triangle (in the Factory's words).
* `faceLen_eq_faceSize`: `faceLen` is the Factory's `faceSize`.
* `bdryEdges_subset`: the boundary edges of a face are edges.
* `four_le_bdryEdges_of_ne`: in a triangle-free unit graph, every face other than a given face
  `f0` has at least 4 distinct boundary edges.
* `sum_bdryEdges_le`: the lengths of the faces of a finite set of faces sum to at most `2e`.
* `plane_unit_count`: Euler's inequality with face lengths, for a triangle-free unit graph on a
  1-separated set `X` of `v` points with `e` edges: `2e + 4 + len′(f0) + Σ_{Fs}(len′ - 4) ≤ 4v`.
* `unitFaces_finite`: `G[S]` has finitely many faces.
* `exists_unbounded_unitFace`: `G[S]` has an unbounded face (the outer face).
* `exists_finset_boundedFaces`: the bounded faces of `G[S]` form a finite set.
* `drawing_subset`, `cVerts_mono`, `cUnitEdges_mono`: the drawing grows with the vertex and edge
  sets; `S ⊆ S'` gives `cVerts S ⊆ cVerts S'` and `cUnitEdges S ⊆ cUnitEdges S'`.
* `exists_face_superset`: a face `F` of `G` lies in a face of `G[S]` for `S ⊆ C`, and every
  boundary edge of `F` with both ends in `S` is a boundary edge of that face, so
  `faceLenIn A S F ≤ faceLen S Φ`.
* `card_unitEdges_add_two_le`: a non-empty triangle-free 1-separated set has
  `|unit pairs| + 2 ≤ 2 |core|`.

`WALLS2:Z0`:
* `IsPinned.cut_ineq` (main form, stated above).
* `IsPinned.cut_ineq_outer`: the same with `f0` an unbounded face and `Fs` exactly the bounded
  faces: `2 ∂(S) ≥ 6 + ℓ′_out(S) + B′(S)`.
* `IsPinned.cut_ineq_one_face`: `2 ∂(S) ≥ 6 + a′_F` for every face `F` of `G`.
* `IsPinned.cut_ineq_one_face_registry`: `2 ∂(S) ≥ a′_F + 2` (the registry's constant).
* `IsNormalForm.cut_ineq`, `IsNormalForm.cut_ineq_outer`, `IsNormalForm.cut_ineq_one_face`: the
  same for every set in normal form (the registry's class).
* `IsOptimal.sep`: an optimal set has minimum distance at least 1.
* `IsMinimalOptimum.cut_ineq`, `IsMinimalOptimum.cut_ineq_one_face`,
  `IsLexMinimalOptimum.cut_ineq`, `IsLexMinimalOptimum.cut_ineq_one_face`: the same for minimal
  and lex-minimal optima (no extra hypothesis).

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Words -/

/-- The faces of `G[S]`, the unit graph on `S` drawn in `ℂ` through `Erdos99.toC`. -/
noncomputable def unitFaces (S : Finset ℝ²) : Set (Set ℂ) :=
  EstablishedExternalResults.faces (Erdos99.cVerts S) (Erdos99.cUnitEdges S)

/-- The faces of the unit graph `G` on the core of `A`. -/
noncomputable def coreFaces (A : Finset ℝ²) : Set (Set ℂ) := unitFaces (core A)

/-- The length of `f` as a face of `G[S]`, in distinct boundary edges. -/
noncomputable def faceLen (S : Finset ℝ²) (f : Set ℂ) : ℕ :=
  (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges S) f).card

/-- `a′_F`: the distinct boundary edges of `F` (edges of `G`) with both ends in `S`. -/
noncomputable def faceLenIn (A S : Finset ℝ²) (F : Set ℂ) : ℕ :=
  ((EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).filter
    (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S)).card

theorem faceLen_eq_faceSize (S : Finset ℝ²) (f : Set ℂ) : faceLen S f = Erdos99.faceSize S f :=
  rfl

/- ### The transport `ℝ² → ℂ` -/

theorem cVerts_card (S : Finset ℝ²) : (Erdos99.cVerts S).card = S.card := by
  unfold Erdos99.cVerts
  exact Finset.card_image_of_injective _ Erdos99.toC.injective

theorem mk_mem_cUnitEdges (S : Finset ℝ²) (p q : ℝ²) :
    s(Erdos99.toC p, Erdos99.toC q) ∈ Erdos99.cUnitEdges S ↔ p ∈ S ∧ q ∈ S ∧ dist p q = 1 := by
  unfold Erdos99.cUnitEdges
  rw [EstablishedExternalResults.mem_unitPairs, Erdos99.mem_cVerts, Erdos99.mem_cVerts,
    Erdos99.dist_toC, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem unitEdges_image_toC (S : Finset ℝ²) :
    (unitEdges S).image (Sym2.map Erdos99.toC) = Erdos99.cUnitEdges S := by
  unfold Erdos99.cUnitEdges Erdos99.cVerts
  rw [Erdos99.unitPairs_image, unitEdges_eq_factory]

theorem card_cUnitEdges (S : Finset ℝ²) : (Erdos99.cUnitEdges S).card = (unitEdges S).card := by
  rw [← unitEdges_image_toC,
    Finset.card_image_of_injective _ (Sym2.map.injective Erdos99.toC.injective)]

theorem edgesWithin_eq_unitEdges (A S : Finset ℝ²) (hS : S ⊆ A) :
    edgesWithin A S = unitEdges S := by
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [mk_mem_edgesWithin, mk_mem_unitEdges]
    constructor
    · rintro ⟨⟨-, -, h⟩, hp, hq⟩
      exact ⟨hp, hq, h⟩
    · rintro ⟨hp, hq, h⟩
      exact ⟨⟨hS hp, hS hq, h⟩, hp, hq⟩

theorem edgesWithin_image_toC (A S : Finset ℝ²) (hS : S ⊆ A) :
    (edgesWithin A S).image (Sym2.map Erdos99.toC) = Erdos99.cUnitEdges S := by
  rw [edgesWithin_eq_unitEdges A S hS, unitEdges_image_toC]

theorem card_cUnitEdges_eq_edgesWithin (A S : Finset ℝ²) (hS : S ⊆ A) :
    (Erdos99.cUnitEdges S).card = (edgesWithin A S).card := by
  rw [card_cUnitEdges, edgesWithin_eq_unitEdges A S hS]

theorem isSeparated_of_subset {A S : Finset ℝ²}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hS : S ⊆ A) : Erdos99.IsSeparated S :=
  fun x hx y hy hxy => hsep x (hS hx) y (hS hy) hxy

theorem not_hasUnitTriangle_of_subset {A S : Finset ℝ²} (htf : TriangleFree A) (hS : S ⊆ A) :
    ¬ Erdos99.HasUnitTriangle S := by
  rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩
  apply htf
  refine ⟨a, hS ha, b, hS hb, c, hS hc, ?_⟩
  unfold Erdos99.FormsEquilateralTriangle
  exact ⟨h1, h2, h3⟩

/- ### Euler's inequality with face lengths (any triangle-free unit graph in `ℂ`) -/

theorem bdryEdges_subset (E : Finset (Sym2 ℂ)) (f : Set ℂ) :
    EstablishedExternalResults.bdryEdges E f ⊆ E := by
  unfold EstablishedExternalResults.bdryEdges
  exact Finset.filter_subset _ _

theorem four_le_bdryEdges_of_ne (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    {f0 f : Set ℂ}
    (hf0 : f0 ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (hf : f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (hne : f ≠ f0) :
    4 ≤ (EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f).card := by
  have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
  obtain ⟨x0, hx0, hf0eq⟩ := EstablishedExternalResults.mem_faces_iff.1 hf0
  have hx0f : x0 ∉ f := by
    intro hx
    obtain ⟨y, -, hfy⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
    apply hne
    rw [hf0eq, hfy]
    rw [hfy] at hx
    exact connectedComponentIn_eq hx
  exact (EstablishedExternalResults.cycle_of_not_forest (bdryEdges_subset _ f) htri
    (EstablishedExternalResults.not_forest_bdryEdges hP hf hx0 hx0f)).1

theorem sum_bdryEdges_le (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (F : Finset (Set ℂ))
    (hF : ∀ f ∈ F, f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X)) :
    ∑ f ∈ F, (EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f).card
      ≤ 2 * (EstablishedExternalResults.unitPairs X).card := by
  have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
  calc ∑ f ∈ F, (EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f).card
      = ∑ f ∈ F, ∑ e ∈ EstablishedExternalResults.unitPairs X,
          if e ∈ EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f
          then 1 else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext e
        rw [Finset.mem_filter]
        exact ⟨fun h => ⟨bdryEdges_subset _ f h, h⟩, fun h => h.2⟩
    _ = ∑ e ∈ EstablishedExternalResults.unitPairs X,
          (F.filter (fun f => e ∈ EstablishedExternalResults.bdryEdges
            (EstablishedExternalResults.unitPairs X) f)).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ e ∈ EstablishedExternalResults.unitPairs X, 2 := by
        refine Finset.sum_le_sum fun e he => ?_
        have h2 := EstablishedExternalResults.encard_faces_bdry_le_two hP he
        have hsub : ((F.filter (fun f => e ∈ EstablishedExternalResults.bdryEdges
            (EstablishedExternalResults.unitPairs X) f) : Finset (Set ℂ)) : Set (Set ℂ)) ⊆
            {f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X) |
              e ∈ EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f} := by
          intro f hf
          rw [Finset.coe_filter] at hf
          exact ⟨hF f hf.1, hf.2⟩
        have := (Set.encard_le_encard hsub).trans h2
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
    _ = 2 * (EstablishedExternalResults.unitPairs X).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The length of a face `f` of the unit graph on `X ⊆ ℂ`, in distinct boundary edges. -/
noncomputable def planeFaceLen (X : Finset ℂ) (f : Set ℂ) : ℕ :=
  (EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f).card

/-- Euler's inequality with face lengths: for a triangle-free unit graph on a 1-separated
non-empty set `X` of `v` points with `e` edges, any face `f0` and any finite set `Fs` of other
faces, `2e + 4 + len′(f0) + Σ_{f ∈ Fs} (len′(f) - 4) ≤ 4v`. -/
theorem plane_unit_count (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    (hne : X.Nonempty) (f0 : Set ℂ)
    (hf0 : f0 ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs,
      f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X) ∧ f ≠ f0) :
    2 * ((EstablishedExternalResults.unitPairs X).card : ℤ) + 4 + (planeFaceLen X f0 : ℤ) +
        ∑ f ∈ Fs, ((planeFaceLen X f : ℤ) - 4) ≤ 4 * (X.card : ℤ) := by
  have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
  have hfin := EstablishedExternalResults.faces_finite hP
  have heul := EstablishedExternalResults.euler_ineq _ rfl hP hne
  rw [hfin.encard_eq_coe_toFinset_card] at heul
  have heul' : (EstablishedExternalResults.unitPairs X).card + 2 ≤ hfin.toFinset.card + X.card := by
    exact_mod_cast heul
  have hF : ∀ f ∈ hfin.toFinset,
      f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X) :=
    fun f hf => hfin.mem_toFinset.1 hf
  have hsum : ∑ f ∈ hfin.toFinset, planeFaceLen X f ≤
      2 * (EstablishedExternalResults.unitPairs X).card :=
    sum_bdryEdges_le X hX hfin.toFinset hF
  have hf0F : f0 ∈ hfin.toFinset := hfin.mem_toFinset.2 hf0
  have hFsub : Fs ⊆ hfin.toFinset.erase f0 := by
    intro f hf
    exact Finset.mem_erase.2 ⟨(hFs f hf).2, hfin.mem_toFinset.2 (hFs f hf).1⟩
  have hsplit1 : planeFaceLen X f0 + ∑ f ∈ hfin.toFinset.erase f0, planeFaceLen X f =
      ∑ f ∈ hfin.toFinset, planeFaceLen X f :=
    Finset.add_sum_erase _ _ hf0F
  have hsplit2 : ∑ f ∈ hfin.toFinset.erase f0 \ Fs, planeFaceLen X f +
      ∑ f ∈ Fs, planeFaceLen X f = ∑ f ∈ hfin.toFinset.erase f0, planeFaceLen X f :=
    Finset.sum_sdiff hFsub
  have hR4 : 4 * (hfin.toFinset.erase f0 \ Fs).card ≤
      ∑ f ∈ hfin.toFinset.erase f0 \ Fs, planeFaceLen X f := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    have hf' := Finset.mem_sdiff.1 hf
    have hf'' := Finset.mem_erase.1 hf'.1
    exact four_le_bdryEdges_of_ne X hX htri hf0 (hfin.mem_toFinset.1 hf''.2) hf''.1
  have hRc : (hfin.toFinset.erase f0 \ Fs).card + Fs.card = (hfin.toFinset.erase f0).card :=
    Finset.card_sdiff_add_card_eq_card hFsub
  have hEc : (hfin.toFinset.erase f0).card + 1 = hfin.toFinset.card :=
    Finset.card_erase_add_one hf0F
  have hsumZ : ∑ f ∈ Fs, ((planeFaceLen X f : ℤ) - 4) =
      ((∑ f ∈ Fs, planeFaceLen X f : ℕ) : ℤ) - 4 * (Fs.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  rw [hsumZ]
  omega

/- ### Faces of `G[S]`: finitely many, an outer one, the bounded ones -/

theorem unitFaces_finite (S : Finset ℝ²) (hS : Erdos99.IsSeparated S) : (unitFaces S).Finite :=
  EstablishedExternalResults.faces_finite (Erdos99.cUnitEdges_isPlaneGraph hS)

theorem exists_unbounded_unitFace (S : Finset ℝ²) (hS : Erdos99.IsSeparated S) :
    ∃ f0 ∈ unitFaces S, ¬ Bornology.IsBounded f0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hb : Bornology.IsBounded (⋃ f ∈ unitFaces S, f) :=
    (Bornology.isBounded_biUnion (unitFaces_finite S hS)).2 hcon
  have hd := (Erdos99.isCompact_drawing (Erdos99.cVerts S)
    (Erdos99.cUnitEdges S)).isBounded
  obtain ⟨p, hp⟩ := Erdos99.exists_not_mem_of_isBounded (hd.union hb)
  apply hp
  by_cases hpd : p ∈ EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S)
  · exact Or.inl hpd
  · have hpc : p ∈ (EstablishedExternalResults.drawing (Erdos99.cVerts S)
        (Erdos99.cUnitEdges S))ᶜ := hpd
    exact Or.inr (Set.mem_iUnion₂.2 ⟨connectedComponentIn _ p,
      EstablishedExternalResults.mem_faces_iff.2 ⟨p, hpc, rfl⟩, mem_connectedComponentIn hpc⟩)

theorem exists_finset_boundedFaces (S : Finset ℝ²) (hS : Erdos99.IsSeparated S) :
    ∃ Fs : Finset (Set ℂ), ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f := by
  refine ⟨(unitFaces_finite S hS).toFinset.filter (fun f => Bornology.IsBounded f), fun f => ?_⟩
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]

/- ### `WALLS2:Z0` -/

/-- **`WALLS2:Z0`, first form (distinct boundary edges, `c(S)` replaced by 1).** For a pinned
set `A` with minimum distance at least 1 and no unit triangle, a non-empty set `S` of
non-diametral core points, any face `f0` of `G[S]` and any finite set `Fs` of other faces of
`G[S]`: `2 ∂(S) ≥ 6 + len′(f0) + Σ_{f ∈ Fs} (len′(f) - 4)`. -/
theorem IsPinned.cut_ineq {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  have hSA : S ⊆ A := fun p hp => core_subset A (hSC hp)
  have hM1 := sub_patch_count_of_isPinned hA S hne hSC hST
  have h := plane_unit_count (Erdos99.cVerts S)
    (Erdos99.cVerts_sep (isSeparated_of_subset hsep hSA))
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hSA)) (hne.image _) f0 hf0 Fs hFs
  have hE : ((EstablishedExternalResults.unitPairs (Erdos99.cVerts S)).card : ℤ) =
      (edgesWithin A S).card := by
    exact_mod_cast card_cUnitEdges_eq_edgesWithin A S hSA
  have hV : ((Erdos99.cVerts S).card : ℤ) = S.card := by exact_mod_cast cVerts_card S
  rw [hE, hV] at h
  have h' : 2 * ((edgesWithin A S).card : ℤ) + 4 + (faceLen S f0 : ℤ) +
      ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤ 4 * (S.card : ℤ) := h
  have hM1' : 2 * (S.card : ℤ) + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card := by
    exact_mod_cast hM1
  linarith

/-- **`WALLS2:Z0`, first form with the outer face:** `f0` an unbounded face of `G[S]` and `Fs`
exactly the bounded faces give `2 ∂(S) ≥ 6 + ℓ′_out(S) + B′(S)`. -/
theorem IsPinned.cut_ineq_outer {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (hf0b : ¬ Bornology.IsBounded f0)
    (Fs : Finset (Set ℂ)) (hFs : ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  refine hA.cut_ineq hsep htf S hne hSC hST f0 hf0 Fs (fun f hf => ?_)
  have h := (hFs f).1 hf
  refine ⟨h.1, fun hff => hf0b ?_⟩
  rw [← hff]
  exact h.2

/- ### The one-face form -/

theorem drawing_subset {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (hV : V' ⊆ V) (hE : E' ⊆ E) :
    EstablishedExternalResults.drawing V' E' ⊆ EstablishedExternalResults.drawing V E := by
  intro z hz
  unfold EstablishedExternalResults.drawing at hz ⊢
  rcases hz with hz | hz
  · exact Or.inl (hV hz)
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    exact Or.inr (Set.mem_iUnion₂.2 ⟨e, hE he, hze⟩)

theorem cVerts_mono {S S' : Finset ℝ²} (h : S ⊆ S') : Erdos99.cVerts S ⊆ Erdos99.cVerts S' := by
  unfold Erdos99.cVerts
  exact Finset.image_subset_image h

theorem cUnitEdges_mono {S S' : Finset ℝ²} (h : S ⊆ S') :
    Erdos99.cUnitEdges S ⊆ Erdos99.cUnitEdges S' := by
  intro e he
  unfold Erdos99.cUnitEdges at he ⊢
  induction e using Sym2.ind with
  | _ a b =>
    rw [EstablishedExternalResults.mem_unitPairs] at he ⊢
    exact ⟨cVerts_mono h he.1, cVerts_mono h he.2.1, he.2.2⟩

/-- A face `F` of `G` (the unit graph on `C`) lies in a face `Φ` of `G[S]` for `S ⊆ C`, and its
boundary edges with both ends in `S` are boundary edges of `Φ`. -/
theorem exists_face_superset (A S : Finset ℝ²) (hSC : S ⊆ core A) (F : Set ℂ)
    (hF : F ∈ coreFaces A) :
    ∃ Φ ∈ unitFaces S, F ⊆ Φ ∧ faceLenIn A S F ≤ faceLen S Φ := by
  obtain ⟨x, hx, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hF
  have hsub : EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S) ⊆
      EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
    drawing_subset (cVerts_mono hSC) (cUnitEdges_mono hSC)
  have hxS : x ∈ (EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S))ᶜ :=
    fun h => hx (hsub h)
  have hFΦ : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
        (Erdos99.cUnitEdges (core A)))ᶜ x ⊆
      connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts S)
        (Erdos99.cUnitEdges S))ᶜ x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
      ((connectedComponentIn_subset _ _).trans (Set.compl_subset_compl.2 hsub))
  refine ⟨_, EstablishedExternalResults.mem_faces_iff.2 ⟨x, hxS, rfl⟩, hFΦ, ?_⟩
  unfold faceLenIn faceLen
  apply Finset.card_le_card
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_filter] at he
    obtain ⟨heB, hab⟩ := he
    unfold EstablishedExternalResults.bdryEdges at heB ⊢
    rw [Finset.mem_filter] at heB ⊢
    refine ⟨?_, heB.2.mono (Set.inter_subset_inter_right _ (closure_mono hFΦ))⟩
    have heE := heB.1
    unfold Erdos99.cUnitEdges at heE ⊢
    rw [EstablishedExternalResults.mem_unitPairs] at heE ⊢
    exact ⟨Erdos99.mem_cVerts.2 (hab a (Sym2.mem_mk_left a b)),
      Erdos99.mem_cVerts.2 (hab b (Sym2.mem_mk_right a b)), heE.2.2⟩

/-- **`WALLS2:Z0`, one-face form.** For every face `F` of the unit graph `G` on the core:
`2 ∂(S) ≥ 6 + a′_F`, i.e. `∂(S) ≥ 3 + a′_F/2`. -/
theorem IsPinned.cut_ineq_one_face {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (faceLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  obtain ⟨Φ, hΦ, -, hle⟩ := exists_face_superset A S hSC F hF
  have hmain := hA.cut_ineq hsep htf S hne hSC hST Φ hΦ ∅ (fun f hf => absurd hf (Finset.notMem_empty f))
  rw [Finset.sum_empty, add_zero] at hmain
  have hle' : (faceLenIn A S F : ℤ) ≤ faceLen S Φ := by exact_mod_cast hle
  linarith

/-- `WALLS2:Z0`, one-face form with the registry's constant: `∂(S) ≥ a′_F/2 + 1`. -/
theorem IsPinned.cut_ineq_one_face_registry {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    faceLenIn A S F + 2 ≤ 2 * (edgesLeaving A S).card := by
  have h := hA.cut_ineq_one_face hsep htf S hne hSC hST F hF
  omega

/- ### The classes: normal form, minimal and lex-minimal optima -/

theorem IsNormalForm.cut_ineq {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq hsep htf S hne hSC hST f0 hf0 Fs hFs

theorem IsNormalForm.cut_ineq_outer {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (hf0b : ¬ Bornology.IsBounded f0)
    (Fs : Finset (Set ℂ)) (hFs : ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_outer hsep htf S hne hSC hST f0 hf0 hf0b Fs hFs

theorem IsNormalForm.cut_ineq_one_face {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (faceLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_one_face hsep htf S hne hSC hST F hF

theorem IsOptimal.sep {n : ℕ} {A : Finset ℝ²} (h : IsOptimal n A) :
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q :=
  h.2.1.1

theorem IsMinimalOptimum.cut_ineq {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  h.isNormalForm.cut_ineq h.isOptimal.sep h.triangleFree S hne hSC hST f0 hf0 Fs hFs

theorem IsMinimalOptimum.cut_ineq_one_face {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (faceLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isNormalForm.cut_ineq_one_face h.isOptimal.sep h.triangleFree S hne hSC hST F hF

theorem IsLexMinimalOptimum.cut_ineq {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  h.isMinimalOptimum.cut_ineq S hne hSC hST f0 hf0 Fs hFs

theorem IsLexMinimalOptimum.cut_ineq_one_face {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (faceLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isMinimalOptimum.cut_ineq_one_face S hne hSC hST F hF

/- ### `WALLS2:Z1`, last sentence, in the Factory's weaker form -/

/-- A non-empty triangle-free set with minimum distance at least 1 has at most `2|C| - 2` unit
pairs, `C` its core. -/
theorem card_unitEdges_add_two_le (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hC : (core A).Nonempty) :
    (unitEdges A).card + 2 ≤ 2 * (core A).card := by
  have hCA : core A ⊆ A := core_subset A
  have h := EstablishedExternalResults.unit_graph_counts
    (Erdos99.cVerts_sep (isSeparated_of_subset hsep hCA))
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hCA)) (hC.image _)
  have hE : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card =
      (unitEdges A).card := by
    have h1 : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card =
        (edgesWithin A (core A)).card := card_cUnitEdges_eq_edgesWithin A (core A) hCA
    rw [h1]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      rw [mk_mem_edgesWithin, mk_mem_unitEdges]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, (mem_core A p).2 ⟨h.1, q, h.2.1, h.2.2⟩,
          (mem_core A q).2 ⟨h.2.1, p, h.1, by rw [dist_comm]; exact h.2.2⟩⟩
  rw [hE, cVerts_card] at h
  exact h.1

end Erdos99Lean
