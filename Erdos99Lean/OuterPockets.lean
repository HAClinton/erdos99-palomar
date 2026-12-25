module

public import Erdos99Lean.PocketCount

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3, push 11: `FAMILIES:FD4`'s link to the outer walk, and `ℓ_O ≥ 2D`

Workspace file `data/erdos-99/lean/Erdos99Lean/OuterPockets.lean` (stage 3, eleventh push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses, and does not re-prove, definitions and theorems of the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0; their `NOTICE` credits N. Stewart's
Erdos-99-Partial, Apache-2.0), vendored unchanged in `data/erdos-99/lean/vendor/factory/`: the plane-graph layer of
`Reduction.Core01` (`EstablishedExternalResults.IsPlaneGraph`, `drawing`, `faces`, `bdryEdges`, `wc`, `mem_faces_iff`,
`exists_mem_openSegment`) and, from `Reduction.Core03`, `Erdos99.toC`, `Erdos99.cVerts`, `Erdos99.cUnitEdges`,
`Erdos99.cSides`, `Erdos99.IsCcwHullSide` and `Erdos99.cUnitEdges_isPlaneGraph`. None is stated with `Core01`'s
redefined `Erdos99.IsOptimal`, and none is one of `Core03`'s trap declarations. From Mathlib: `convexHull_min`,
`Convex.interior`, `connectedComponentIn_eq`, `IsPreconnected.subset_connectedComponentIn`, `Finset.card_biUnion`.
What is ours: the statements below and their proofs, on our pushes 1 to 10 (`Sides.lean`'s faces and edge-sides,
`OuterWalk.lean`'s outer walk, `Pockets.lean`'s pockets, `PocketSides.lean`'s `BAYS:B3′`, `PocketCount.lean`'s count).

## Setting and words

`A` is a finite set with minimum distance at least 1, `C = core A`, `T = diamPoints A`, `D = diam A`; `G` is the
unit graph on `C` drawn in `ℂ` through `Erdos99.toC`, with outer face `O = outerFace C`; `G′` adds the hull sides
of `C` (`primeEdges A`); a dart is an ordered pair `(a, b)` of ends of an edge; `ℓ_out = ellOut C` is the number of
darts of `G` whose left face is `O` (each unit edge counted once per side on `O`).

* `edgesT A`: the edges `v → w` of `conv T`, directed counterclockwise (`IsEdgeT`), as ordered pairs.
* `pocketB A v w`: `b(v, w)`, which is 1 for a unit edge and, for a long edge, the number of sides of its pocket
  (its boundary edges in `G′`) other than `vw`.
* `pocketDarts A v w`: the darts of `G′` whose left face is the pocket of `v → w`, other than `(v, w)`.
* `edgeDarts A v w`: the darts the edge `v → w` contributes to `O`: the reversed dart `(w, v)` for a unit
  edge, the pocket's darts for a long one.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `FAMILIES:FD4`, the link to the outer walk, as an inequality: **the darts that the edges of `conv T` contribute
  (one per unit edge, the `b` unit sides of the pocket per long edge) are distinct darts of `G` on `O`**, so
  `Σ_{v → w} b(v, w) ≤ ℓ_out` (`IsNormalForm.sum_pocketB_le_ellOut`, `IsLexMinimalOptimum.sum_pocketB_le_ellOut`).
  The identity (every dart of `G` on `O` comes from an edge of `conv T`) is not stated here: PARTLY.
* The perimeter bound `ℓ_O ≥ 2D` for every lex-minimal optimum (`IsLexMinimalOptimum.two_mul_diam_le_ellOut`), by the
  outer walk of push 6, and the perimeter of `conv T` at most `ℓ_out` (`IsLexMinimalOptimum.sum_dist_le_ellOut`).

## Theorems, in plain words

Helpers (any plane graph):
* `face_eq_component`: a face is the component of the complement of the drawing at any of its points.
* `convex_wc_im_nonneg`: the closed left half-plane of a line is convex.
* `exists_right_point`: near a point of an open segment there are points strictly on its right.
* `not_isBounded_component_of_im_neg`: if a set lies on the closed left of a line, the component of its complement
  at a point strictly on the right is unbounded (it holds a ray).
The right side of a hull side:
* `im_wc_nonneg_of_mem_convexHull`: `conv C` lies on the closed left of every hull side.
* `rightFace_eq_outerFace_of_unit`: **the face of `G` on the right of a hull side that is a unit edge is `O`.**
* `IsNormalForm.rightFace_ne_pocket`: the face of `G′` on the right of a hull side is no pocket.
* `dist_eq_of_sym2_toC`: two pairs with the same edge in `ℂ` are at the same distance.
* `IsNormalForm.pocket_inj`: two long edges of `conv T` with the same pocket are the same edge.
The count:
* `mem_edgesT`, `one_le_dist_of_edgeT`: membership in `edgesT`, and an edge of `conv T` has length at least 1.
* `card_outerDarts`: the darts of `G` whose left face is `O` number `ℓ_out`.
* `IsNormalForm.card_pocketDarts`, `IsNormalForm.card_edgeDarts`: an edge contributes `b(v, w)` darts.
* `IsNormalForm.edgeDarts_subset`: every contributed dart is a dart of `G` on `O`.
* `IsNormalForm.edgeDarts_disjoint`: distinct edges contribute disjoint sets of darts.
* `IsNormalForm.sum_pocketB_le_ellOut`, `IsLexMinimalOptimum.sum_pocketB_le_ellOut`: **`Σ b(v, w) ≤ ℓ_out`.**
* `IsNormalForm.dist_le_pocketB`: `|vw| ≤ b(v, w)` (equality for a unit edge; `FAMILIES:FD4`'s `ℓ_i < b` for a long one).
* `IsNormalForm.sum_dist_le_ellOut`, `IsLexMinimalOptimum.sum_dist_le_ellOut`: **the perimeter of `conv T` is at
  most `ℓ_out`.**
The perimeter bound:
* `IsNormalForm.two_mul_diam_le_ellOut`, `IsLexMinimalOptimum.two_mul_diam_le_ellOut`: **`2D ≤ ℓ_out`.** The outer
  walk of the component of `G` through a diametral point `t` has every point `y` on it within half its length of
  `t` (push 6); the diametral partner `t′` of `t` lies on a dart of `G` on `O` (push 6's `exists_outerDart`), which is
  on that walk when `G` is connected; and the walk's darts are darts of `G` on `O`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. Helpers (any plane graph) -/

/-- A face is the component of the complement of the drawing at any of its points. -/
theorem face_eq_component {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) {y : ℂ} (hy : y ∈ f) :
    f = connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y := by
  obtain ⟨x, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
  exact connectedComponentIn_eq hy

/-- The closed left half-plane of the line from `a` to `b` is convex. -/
theorem convex_wc_im_nonneg (a b : ℂ) :
    Convex ℝ {y : ℂ | 0 ≤ (EstablishedExternalResults.wc a b y).im} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  unfold EstablishedExternalResults.wc at hx hy ⊢
  have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
  have h1 : s • x + t • y - a = (s : ℂ) * (x - a) + (t : ℂ) * (y - a) := by
    rw [Complex.real_smul, Complex.real_smul]
    linear_combination a * hst'
  rw [h1, add_div, mul_div_assoc, mul_div_assoc, Complex.add_im, Complex.im_ofReal_mul,
    Complex.im_ofReal_mul]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

/-- Near a point of an open segment there are points strictly on its right. -/
theorem exists_right_point {a b z : ℂ} (hab : a ≠ b) (hz : z ∈ openSegment ℝ a b) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ y ∈ Metric.ball z ρ, (EstablishedExternalResults.wc a b y).im < 0 := by
  obtain ⟨s, hs, -, h2, -, h4⟩ := exists_side_points hab hz hρ
  exact ⟨_, h2, by rw [h4]; linarith⟩

/-- **A ray to the right.** If a set `D` lies on the closed left of the line from `a` to `b`, a point
`y0` strictly on the right is off `D`, and its component in the complement of `D` is unbounded. -/
theorem not_isBounded_component_of_im_neg {D : Set ℂ} {a b : ℂ} (hab : a ≠ b)
    (hD : ∀ y ∈ D, 0 ≤ (EstablishedExternalResults.wc a b y).im) {y0 : ℂ}
    (hy0 : (EstablishedExternalResults.wc a b y0).im < 0) :
    y0 ∈ Dᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Dᶜ y0) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = Complex.I * (b - a) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact mul_ne_zero Complex.I_ne_zero hba
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun s : ℝ => y0 + (s : ℂ) * d := ⟨_, rfl⟩
  have him : ∀ s : ℝ, (EstablishedExternalResults.wc a b (f s)).im =
      (EstablishedExternalResults.wc a b y0).im + s := by
    intro s
    unfold EstablishedExternalResults.wc
    have e1 : f s - a = (y0 - a) + ((s : ℂ) * Complex.I) * (b - a) := by
      rw [hf, hd]
      ring
    rw [e1, add_div, mul_div_assoc, div_self hba, mul_one, Complex.add_im]
    simp
  have hR : f '' Set.Iic 0 ⊆ Dᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hsD
    have h1 := hD _ hsD
    rw [him s] at h1
    linarith [Set.mem_Iic.1 hs]
  have hmem : y0 ∈ f '' Set.Iic 0 := ⟨0, Set.mem_Iic.2 (le_refl (0 : ℝ)), by rw [hf]; simp⟩
  have hpre : IsPreconnected (f '' Set.Iic 0) := by
    refine (convex_Iic (0 : ℝ)).isPreconnected.image f ?_
    rw [hf]
    fun_prop
  refine ⟨hR hmem, fun hb => not_isBounded_ray y0 d hd0 0 ?_⟩
  rw [← hf]
  exact hb.subset (hpre.subset_connectedComponentIn hmem hR)

/- ### 2. The right side of a hull side -/

/-- `conv C` (drawn in `ℂ`) lies on the closed left of every hull side of `C`. -/
theorem im_wc_nonneg_of_mem_convexHull {A : Finset ℝ²} {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) {y : ℂ}
    (hy : y ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :
    0 ≤ (EstablishedExternalResults.wc (Erdos99.toC v) (Erdos99.toC w) y).im := by
  refine convexHull_min (fun x hx => ?_) (convex_wc_im_nonneg _ _) hy
  refine im_wc_nonneg_of_mem_unitDrawing hs ?_
  unfold EstablishedExternalResults.drawing
  exact Or.inl hx

/-- **The face of `G` on the right of a hull side that is a unit edge is the outer face.** -/
theorem rightFace_eq_outerFace_of_unit {A : Finset ℝ²}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w)
    (he : s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cUnitEdges (core A)) :
    leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) (Erdos99.toC w)
      (Erdos99.toC v) = outerFace (core A) := by
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hP := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hab := ne_of_mem_edges hP he
  obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
  obtain ⟨ρ, hρ, hright⟩ := leftFace_local_swap hP he hz
  obtain ⟨y, hyb, hyim⟩ := exists_right_point hab hz hρ
  have hyL := hright y hyb hyim
  have hf := leftFace_mem_faces hP (swap_mem_edges he)
  obtain ⟨-, hU⟩ := not_isBounded_component_of_im_neg
    (D := EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))
    hab (fun x hx => im_wc_nonneg_of_mem_unitDrawing hs hx) hyim
  refine eq_outerFace (core A) hsC hf ?_
  rw [face_eq_component hf hyL]
  exact hU

/-- The face of `G′` on the right of a hull side of `C` is no pocket: the pocket of a long hull side lies
inside `conv C`, the right of a hull side outside it. -/
theorem IsNormalForm.rightFace_ne_pocket {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w v' w' : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hs' : Erdos99.IsCcwHullSide (core A) v' w')
    (hlong' : 1 < dist v' w') :
    leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC w) (Erdos99.toC v) ≠
      pocket A v' w' := by
  intro heq
  have hP := hA.primeEdges_isPlaneGraph hsep
  have he := hullSide_mem_primeEdges hs
  have hab := ne_of_mem_edges hP he
  obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
  obtain ⟨ρ, hρ, hright⟩ := leftFace_local_swap hP he hz
  obtain ⟨y, hyb, hyim⟩ := exists_right_point hab hz hρ
  have hyL := hright y hyb hyim
  rw [heq] at hyL
  have h1 := im_wc_nonneg_of_mem_convexHull hs
    (interior_subset (hA.pocket_subset_interior hsep hs' hlong' hyL))
  linarith

/-- Two pairs of core points with the same edge in `ℂ` are at the same distance. -/
theorem dist_eq_of_sym2_toC {x y p q : ℝ²}
    (h : s(Erdos99.toC x, Erdos99.toC y) = s(Erdos99.toC p, Erdos99.toC q)) : dist x y = dist p q := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
  · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2, dist_comm]

/-- **Distinct long edges of `conv T` have distinct pockets** (normal form, `T ⊆ C`, minimum distance at
least 1, (St)): the only long side of a pocket is its own hull side, and the face on the right of a hull
side is no pocket. -/
theorem IsNormalForm.pocket_inj {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w v' w' : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) (hs' : IsEdgeT A v' w')
    (hlong' : 1 < dist v' w') (heq : pocket A v w = pocket A v' w') : v = v' ∧ w = w' := by
  have hsC := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hsC' := (hA.isCcwHullSide_core_iff_edgeT hTC v' w').2 hs'
  obtain ⟨S, -, hbd, -, hunit, -⟩ := hA.pocket_count hTC hsep hSt hs hlong
  have hmem := hA.hullSide_mem_bdryEdges_pocket hsep hsC'
  rw [← heq, hbd] at hmem
  by_cases hne : s(Erdos99.toC v', Erdos99.toC w') = s(Erdos99.toC v, Erdos99.toC w)
  · rcases Sym2.eq_iff.1 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(Erdos99.toC.injective h1).symm, (Erdos99.toC.injective h2).symm⟩
    · exfalso
      have hv' : v' = w := Erdos99.toC.injective h1
      have hw' : w' = v := Erdos99.toC.injective h2
      rw [hv', hw'] at heq
      exact hA.rightFace_ne_pocket hsep hsC hsC hlong heq.symm
  · exfalso
    obtain ⟨a, -, b, -, hab, he⟩ := hunit _ hmem hne
    have hd := dist_eq_of_sym2_toC he
    rw [hab] at hd
    linarith

/- ### 3. `FAMILIES:FD4`'s link to the outer walk: `Σ b(v, w) ≤ ℓ_out` -/

/-- The edges `v → w` of `conv T`, directed counterclockwise, as ordered pairs. -/
noncomputable def edgesT (A : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (diamPoints A ×ˢ diamPoints A).filter (fun p => IsEdgeT A p.1 p.2)

/-- `b(v, w)`: 1 for a unit edge; for a long edge, the number of sides of its pocket other than `vw`. -/
noncomputable def pocketB (A : Finset ℝ²) (v w : ℝ²) : ℕ :=
  if dist v w = 1 then 1
  else (EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w)).card - 1

/-- The darts of `G′` whose left face is the pocket of `v → w`, other than `(v, w)` itself. -/
noncomputable def pocketDarts (A : Finset ℝ²) (v w : ℝ²) : Finset (ℂ × ℂ) :=
  ((darts (Erdos99.cVerts (core A)) (primeEdges A)).filter
    (fun d => leftFace (Erdos99.cVerts (core A)) (primeEdges A) d.1 d.2 = pocket A v w)).erase
    (Erdos99.toC v, Erdos99.toC w)

/-- The darts that the edge `v → w` of `conv T` contributes to `O`: the reversed dart for a unit edge,
the pocket's darts for a long one. -/
noncomputable def edgeDarts (A : Finset ℝ²) (v w : ℝ²) : Finset (ℂ × ℂ) :=
  if dist v w = 1 then {(Erdos99.toC w, Erdos99.toC v)} else pocketDarts A v w

theorem mem_edgesT {A : Finset ℝ²} {p : ℝ² × ℝ²} : p ∈ edgesT A ↔ IsEdgeT A p.1 p.2 := by
  unfold edgesT
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- An edge of `conv T` has length at least 1. -/
theorem one_le_dist_of_edgeT {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {v w : ℝ²} (hs : IsEdgeT A v w) : 1 ≤ dist v w :=
  hsep v ((mem_diamPoints A v).1 hs.1).1 w ((mem_diamPoints A w).1 hs.2.1).1 hs.2.2.1

/-- The darts of `G` whose left face is `O` number `ℓ_out`. -/
theorem card_outerDarts {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ((uDarts (core A)).filter (fun d => uLeft (core A) d = outerFace (core A))).card =
      ellOut (core A) :=
  card_darts_leftFace (Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A)))
    (outerFace (core A))

/-- A long edge of `conv T` contributes as many darts as its pocket has sides other than `vw`. -/
theorem IsNormalForm.card_pocketDarts {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    (pocketDarts A v w).card =
      (EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w)).card - 1 := by
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hsC := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  obtain ⟨S, hFS, -, -, -, -⟩ := hA.pocket_count hTC hsep hSt hs hlong
  have hPf : pocket A v w ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A) :=
    hA.pocket_mem_primeFaces hsep hsC
  have hconv : Convex ℝ (pocket A v w) := by
    rw [hFS]
    exact (convex_convexHull ℝ _).interior
  have hmem : (Erdos99.toC v, Erdos99.toC w) ∈ (darts (Erdos99.cVerts (core A)) (primeEdges A)).filter
      (fun d => leftFace (Erdos99.cVerts (core A)) (primeEdges A) d.1 d.2 = pocket A v w) :=
    Finset.mem_filter.2 ⟨(mem_darts hP).2 (hullSide_mem_primeEdges hsC), rfl⟩
  unfold pocketDarts
  rw [Finset.card_erase_of_mem hmem, card_darts_leftFace hP,
    sideLen_eq_card_bdryEdges_of_convex hP hPf hconv]

/-- An edge `v → w` of `conv T` contributes `b(v, w)` darts. -/
theorem IsNormalForm.card_edgeDarts {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : ℝ²} (hs : IsEdgeT A v w) : (edgeDarts A v w).card = pocketB A v w := by
  unfold edgeDarts pocketB
  by_cases h1 : dist v w = 1
  · rw [if_pos h1, if_pos h1, Finset.card_singleton]
  · rw [if_neg h1, if_neg h1]
    exact hA.card_pocketDarts hTC hsep hSt hs
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1))

/-- **Every dart an edge of `conv T` contributes is a dart of `G` whose left face is `O`.** For a unit
edge `v → w`, the reversed dart `(w, v)` has `O` on its left (the right of a hull side is outside). For a
long edge, a dart of `G′` on the pocket other than `(v, w)` is a unit pair (`BAYS:B3′`), and its left face
in `G` holds the pocket, which lies in `O`. -/
theorem IsNormalForm.edgeDarts_subset {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : ℝ²} (hs : IsEdgeT A v w) :
    edgeDarts A v w ⊆ (uDarts (core A)).filter (fun d => uLeft (core A) d = outerFace (core A)) := by
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hcc := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hvC : v ∈ core A := hTC hs.1
  have hwC : w ∈ core A := hTC hs.2.1
  intro d hd
  unfold edgeDarts at hd
  by_cases h1 : dist v w = 1
  · rw [if_pos h1, Finset.mem_singleton] at hd
    subst hd
    have he : s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cUnitEdges (core A) :=
      (mk_mem_cUnitEdges (core A) v w).2 ⟨hvC, hwC, h1⟩
    exact Finset.mem_filter.2 ⟨(mem_darts hPC).2 (swap_mem_edges he),
      rightFace_eq_outerFace_of_unit hsep hcc he⟩
  · rw [if_neg h1] at hd
    have hlong : 1 < dist v w := lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1)
    obtain ⟨S, -, hbd, -, hunit, -⟩ := hA.pocket_count hTC hsep hSt hs hlong
    have hPf : pocket A v w ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A) :=
      hA.pocket_mem_primeFaces hsep hcc
    unfold pocketDarts at hd
    obtain ⟨hdne, hd'⟩ := Finset.mem_erase.1 hd
    obtain ⟨hdD, hdL⟩ := Finset.mem_filter.1 hd'
    have hdE' := (mem_darts hP).1 hdD
    have hbdry : s(d.1, d.2) ∈ EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) :=
      (mem_bdryEdges_iff hP hdE' hPf).2 (Or.inl hdL)
    rw [hbd] at hbdry
    have hne : s(d.1, d.2) ≠ s(Erdos99.toC v, Erdos99.toC w) := by
      intro heq
      rcases Sym2.eq_iff.1 heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hdne (Prod.ext h1' h2')
      · rw [h1', h2'] at hdL
        exact hA.rightFace_ne_pocket hsep hcc hcc hlong hdL
    obtain ⟨a, haC, b, hbC, hab, hdab⟩ := hunit _ hbdry hne
    have hdE : s(d.1, d.2) ∈ Erdos99.cUnitEdges (core A) := by
      rw [hdab]
      exact (mk_mem_cUnitEdges (core A) a b).2 ⟨haC, hbC, hab⟩
    refine Finset.mem_filter.2 ⟨(mem_darts hPC).2 hdE, ?_⟩
    have hsub : leftFace (Erdos99.cVerts (core A)) (primeEdges A) d.1 d.2 ⊆
        leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2 :=
      leftFace_subset hP hPC (subset_refl _) Finset.subset_union_left hdE
    obtain ⟨y, hy⟩ := face_nonempty hPf
    have hy' : y ∈ leftFace (Erdos99.cVerts (core A)) (primeEdges A) d.1 d.2 := by
      rw [hdL]
      exact hy
    exact face_eq_of_mem (leftFace_mem_faces hPC hdE) (outerFace_spec (core A) hsC).1 (hsub hy')
      (hA.pocket_subset_outerFace hsep hcc hlong hy)

/-- **Distinct edges of `conv T` contribute disjoint sets of darts.** -/
theorem IsNormalForm.edgeDarts_disjoint {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {p q : ℝ² × ℝ²} (hp : p ∈ edgesT A) (hq : q ∈ edgesT A) (hpq : p ≠ q) :
    Disjoint (edgeDarts A p.1 p.2) (edgeDarts A q.1 q.2) := by
  obtain ⟨v, w⟩ := p
  obtain ⟨v', w'⟩ := q
  have hs : IsEdgeT A v w := mem_edgesT.1 hp
  have hs' : IsEdgeT A v' w' := mem_edgesT.1 hq
  have hcc := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hcc' := (hA.isCcwHullSide_core_iff_edgeT hTC v' w').2 hs'
  rw [Finset.disjoint_left]
  intro d hd hd'
  simp only at hd hd'
  unfold edgeDarts at hd hd'
  by_cases h1 : dist v w = 1 <;> by_cases h2 : dist v' w' = 1
  · rw [if_pos h1, Finset.mem_singleton] at hd
    rw [if_pos h2, Finset.mem_singleton] at hd'
    rw [hd] at hd'
    obtain ⟨h3, h4⟩ := Prod.mk.inj hd'
    apply hpq
    rw [Erdos99.toC.injective h3, Erdos99.toC.injective h4]
  · rw [if_pos h1, Finset.mem_singleton] at hd
    rw [if_neg h2] at hd'
    unfold pocketDarts at hd'
    have hL := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hd')).2
    rw [hd] at hL
    exact hA.rightFace_ne_pocket hsep hcc hcc'
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs') (Ne.symm h2)) hL
  · rw [if_neg h1] at hd
    rw [if_pos h2, Finset.mem_singleton] at hd'
    unfold pocketDarts at hd
    have hL := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hd)).2
    rw [hd'] at hL
    exact hA.rightFace_ne_pocket hsep hcc' hcc
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1)) hL
  · rw [if_neg h1] at hd
    rw [if_neg h2] at hd'
    unfold pocketDarts at hd hd'
    have hL := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hd)).2
    have hL' := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hd')).2
    rw [hL] at hL'
    obtain ⟨rfl, rfl⟩ := hA.pocket_inj hTC hsep hSt hs
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1)) hs'
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs') (Ne.symm h2)) hL'
    exact hpq rfl

/-- **`FAMILIES:FD4`'s link to the outer walk, as an inequality** (normal form, `T ⊆ C`, minimum distance at
least 1, (St)): `Σ_{v → w edge of conv T} b(v, w) ≤ ℓ_out`, with `b = 1` for a unit edge and `b` the number
of sides of the pocket other than `vw` for a long edge. -/
theorem IsNormalForm.sum_pocketB_le_ellOut {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q) :
    ∑ p ∈ edgesT A, pocketB A p.1 p.2 ≤ ellOut (core A) := by
  have hdisj : ((edgesT A : Set (ℝ² × ℝ²))).PairwiseDisjoint (fun p => edgeDarts A p.1 p.2) :=
    fun p hp q hq hpq => hA.edgeDarts_disjoint hTC hsep hSt hp hq hpq
  calc ∑ p ∈ edgesT A, pocketB A p.1 p.2 = ∑ p ∈ edgesT A, (edgeDarts A p.1 p.2).card :=
        Finset.sum_congr rfl (fun p hp => (hA.card_edgeDarts hTC hsep hSt (mem_edgesT.1 hp)).symm)
    _ = ((edgesT A).biUnion (fun p => edgeDarts A p.1 p.2)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((uDarts (core A)).filter (fun d => uLeft (core A) d = outerFace (core A))).card :=
        Finset.card_le_card (Finset.biUnion_subset.2
          (fun p hp => hA.edgeDarts_subset hTC hsep hSt (mem_edgesT.1 hp)))
    _ = ellOut (core A) := card_outerDarts hsep

/-- **`FAMILIES:FD4`'s link to the outer walk, as an inequality, for every lex-minimal optimum:**
`Σ_{v → w edge of conv T} b(v, w) ≤ ℓ_out`. -/
theorem IsLexMinimalOptimum.sum_pocketB_le_ellOut {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) : ∑ p ∈ edgesT A, pocketB A p.1 p.2 ≤ ellOut (core A) :=
  h.isNormalForm.sum_pocketB_le_ellOut (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq)

/-- `|vw| ≤ b(v, w)`: equality for a unit edge, and `FAMILIES:FD4`'s `ℓ_i < b` for a long one. -/
theorem IsNormalForm.dist_le_pocketB {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : ℝ²} (hs : IsEdgeT A v w) : dist v w ≤ (pocketB A v w : ℝ) := by
  unfold pocketB
  by_cases h1 : dist v w = 1
  · rw [if_pos h1, h1, Nat.cast_one]
  · rw [if_neg h1]
    have hlong : 1 < dist v w := lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1)
    obtain ⟨S, -, hbd, -, -, hlt⟩ := hA.pocket_count hTC hsep hSt hs hlong
    rw [hbd]
    have h0 : (0 : ℝ) < ((Erdos99.cSides S).card : ℝ) := by linarith
    have hpos : 1 ≤ (Erdos99.cSides S).card := Nat.succ_le_of_lt (Nat.cast_pos.1 h0)
    rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

/-- **The perimeter of `conv T` is at most `ℓ_out`** (normal form, `T ⊆ C`, minimum distance at least 1,
(St)). -/
theorem IsNormalForm.sum_dist_le_ellOut {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q) :
    ∑ p ∈ edgesT A, dist p.1 p.2 ≤ (ellOut (core A) : ℝ) := by
  have h1 : ∑ p ∈ edgesT A, dist p.1 p.2 ≤ ∑ p ∈ edgesT A, (pocketB A p.1 p.2 : ℝ) :=
    Finset.sum_le_sum (fun p hp => hA.dist_le_pocketB hTC hsep hSt (mem_edgesT.1 hp))
  have h2 : ((∑ p ∈ edgesT A, pocketB A p.1 p.2 : ℕ) : ℝ) ≤ (ellOut (core A) : ℝ) := by
    exact_mod_cast hA.sum_pocketB_le_ellOut hTC hsep hSt
  rw [Nat.cast_sum] at h2
  linarith

/-- **The perimeter of `conv T` is at most `ℓ_out`, for every lex-minimal optimum.** -/
theorem IsLexMinimalOptimum.sum_dist_le_ellOut {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) : ∑ p ∈ edgesT A, dist p.1 p.2 ≤ (ellOut (core A) : ℝ) :=
  h.isNormalForm.sum_dist_le_ellOut (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq)

/- ### 4. `ℓ_O ≥ 2D` -/

/-- **`2D ≤ ℓ_out`** for a nonempty set in normal form with `T ⊆ C`, minimum distance at least 1 and (St).
Take the outer walk `W` of `G` through a diametral point `t` (push 6), and the diametral partner `t′` of
`t`. Push 6's `exists_outerDart` gives a dart of `G` into `t′` with `O` on its left; with (St), `G` is
connected, so that dart is on `W`, and `2|t′ - t| ≤ len W`; the darts of `W` are darts of `G` on `O`. -/
theorem IsNormalForm.two_mul_diam_le_ellOut {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    (hne : A.Nonempty) :
    2 * Metric.diam (A : Set ℝ²) ≤ (ellOut (core A) : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := exists_dist_eq_diam A hne
  have hp0C : p0 ∈ core A := hTC ((mem_diamPoints A p0).2 ⟨hp0, q0, hq0, hpq0⟩)
  obtain ⟨t, -, htT, d0, -, -, -, -, hiffC, hbound⟩ := hA.exists_outerWalk hsep hp0C
  obtain ⟨htA, t', ht'A, htt'⟩ := (mem_diamPoints A t).1 htT
  have ht'T : t' ∈ diamPoints A :=
    (mem_diamPoints A t').2 ⟨ht'A, t, htA, by rw [dist_comm]; exact htt'⟩
  have ht'C : t' ∈ core A := hTC ht'T
  obtain ⟨-, u0, hu0A, ht'u0⟩ := (mem_core A t').1 ht'C
  have hu0C : u0 ∈ core A := (mem_core A u0).2 ⟨hu0A, t', ht'A, by rw [dist_comm]; exact ht'u0⟩
  obtain ⟨u, huE, huL⟩ := exists_outerDart hsC hCA ht'C ht'T hu0C ht'u0
  have hKC : unitComp (core A) p0 ⊆ core A := unitComp_subset
  have hsK : Erdos99.IsSeparated (unitComp (core A) p0) := isSeparated_of_subset hsep (hKC.trans hCA)
  have hPK := Erdos99.cUnitEdges_isPlaneGraph hsK
  have ht'K : t' ∈ unitComp (core A) p0 := by
    refine mem_unitComp.2 ⟨ht'C, ?_⟩
    exact Relation.ReflTransGen.lift Erdos99.toC
      (fun a b hab => (mk_mem_cUnitEdges (core A) a b).2 hab) _ _ (hSt p0 hp0C t' ht'C)
  have ht'K' : Erdos99.toC.symm (Erdos99.toC t') ∈ unitComp (core A) p0 := by
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact ht'K
  have huK : s(u, Erdos99.toC t') ∈ Erdos99.cUnitEdges (unitComp (core A) p0) :=
    swap_mem_edges (mem_cUnitEdges_comp ht'K' (swap_mem_edges huE))
  have hdK : (u, Erdos99.toC t') ∈ uDarts (unitComp (core A) p0) := (mem_darts hPK).2 huK
  have hdW : (u, Erdos99.toC t') ∈ walkOf (unitComp (core A) p0) d0 := (hiffC _ hdK).2 huL
  have h2 := hbound (u, Erdos99.toC t') hdW (Erdos99.toC t') (right_mem_segment ℝ u (Erdos99.toC t'))
  rw [Erdos99.toC.dist_map, dist_comm, htt'] at h2
  have hsub : walkOf (unitComp (core A) p0) d0 ⊆
      (uDarts (core A)).filter (fun d => uLeft (core A) d = outerFace (core A)) := by
    intro d hd
    have hdK' := (mem_orbitIn.1 hd).1
    refine Finset.mem_filter.2 ⟨?_, (hiffC d hdK').1 hd⟩
    have hdE := (mem_darts hPK).1 hdK'
    obtain ⟨ha, hb, hab⟩ := (mk_mem_cUnitEdges' _ d.1 d.2).1 hdE
    exact (mem_darts hPC).2 ((mk_mem_cUnitEdges' _ d.1 d.2).2 ⟨hKC ha, hKC hb, hab⟩)
  have hcard := Finset.card_le_card hsub
  rw [card_outerDarts hsep] at hcard
  have hcard' : ((walkOf (unitComp (core A) p0) d0).card : ℝ) ≤ (ellOut (core A) : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- **`ℓ_O ≥ 2D` for every lex-minimal optimum.** -/
theorem IsLexMinimalOptimum.two_mul_diam_le_ellOut {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) : 2 * Metric.diam (A : Set ℝ²) ≤ (ellOut (core A) : ℝ) := by
  obtain ⟨p, hp⟩ := core_nonempty A h.1.1.2.1
  exact h.isNormalForm.two_mul_diam_le_ellOut (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) ⟨p, core_subset A hp⟩

end Erdos99Lean
