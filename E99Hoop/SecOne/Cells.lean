module

public import E99Hoop.SecOne.CellFace

@[expose] public section

/-!
# E99Hoop, Section 1: the cells (Lean push HSECA, the bridge, part 2)

Setting: `A` is a lex-minimal optimum with `n ≥ 3` points, `core A` its core, `diamPoints A` the corners of `F`. A **cell** is a
corner set `X : Finset ℝ²` in convex position whose open polygon is a bounded face of `G'` (unit pairs and sides of F).

* `IsCell`, `cells A`, `mem_cells`; `IsCell.three_le`, `IsCell.unique`, `exists_cell_of_face`.
* `innerDarts A`: the directed edges of `G'` that aren't reversed sides of F. `IsCell.side_mem`, `exists_unique_cell`: every inner dart is a side
  (with the cell on its left) of exactly one cell, and every side of a cell is an inner dart.
* `sum_cells`: a sum over all cells and all their sides is the sum over the inner darts.
* `card_cells`: Euler's formula, `card (cells A) + card (core A) = (number of edges of G') + 1`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum IsNormalForm core
  diamPoints IsEdgeT primeEdges primeFaces leftFace IsLeftFace)

namespace E99Hoop.SecOne

/-- `X` is the corner set of a cell of `A`. -/
def IsCell (A X : Finset ℝ²) : Prop :=
  X ⊆ core A ∧ InConvexPosition X ∧ Erdos99.cInterior X ∈ primeFaces A

/-- The cells of `A`. -/
noncomputable def cells (A : Finset ℝ²) : Finset (Finset ℝ²) := (core A).powerset.filter (IsCell A)

theorem mem_cells {A X : Finset ℝ²} : X ∈ cells A ↔ IsCell A X := by
  unfold cells
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The directed edges of `G'` that aren't reversed sides of F. -/
noncomputable def innerDarts (A : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (core A ×ˢ core A).filter (fun p => (dist p.1 p.2 = 1 ∨ IsEdgeT A p.1 p.2) ∧ ¬ IsEdgeT A p.2 p.1)

theorem cVerts_injective : Function.Injective Erdos99.cVerts := by
  intro X Y h
  unfold Erdos99.cVerts at h
  exact Finset.image_injective Erdos99.toC.injective h

theorem IsCell.interior_nonempty {A X : Finset ℝ²} (hX : IsCell A X) :
    (interior (convexHull ℝ (Erdos99.cVerts X : Set ℂ))).Nonempty := by
  have h := hX.2.2
  rw [cInterior_eq] at h
  exact Erdos99Lean.face_nonempty h

theorem IsCell.three_le {A X : Finset ℝ²} (hX : IsCell A X) : 3 ≤ X.card := by
  have h := Erdos99.three_le_card_of_interior hX.interior_nonempty
  unfold Erdos99.cVerts at h
  rwa [Finset.card_image_of_injective _ Erdos99.toC.injective] at h

theorem isBounded_cInterior (X : Finset ℝ²) : Bornology.IsBounded (Erdos99.cInterior X) := by
  rw [cInterior_eq]
  exact ((Erdos99.cVerts X).finite_toSet.isCompact_convexHull ℝ).isBounded.subset interior_subset

/-- Two corner sets of polygons with the same nonempty interior are equal. -/
theorem corners_unique {S S' : Finset ℂ} (hS : ∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
    (hS' : ∀ s ∈ S', s ∈ Set.extremePoints ℝ (convexHull ℝ (S' : Set ℂ)))
    (hne : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    (he : interior (convexHull ℝ (S : Set ℂ)) = interior (convexHull ℝ (S' : Set ℂ))) : S = S' := by
  have hne' : (interior (convexHull ℝ (S' : Set ℂ))).Nonempty := he ▸ hne
  have h1 : convexHull ℝ (S : Set ℂ) = convexHull ℝ (S' : Set ℂ) := by
    rw [← (S.finite_toSet.isClosed_convexHull ℝ).closure_eq, ← (S'.finite_toSet.isClosed_convexHull ℝ).closure_eq,
      ← (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne,
      ← (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne', he]
  ext s
  constructor
  · intro hs
    have h2 := hS s hs
    rw [h1] at h2
    exact Finset.mem_coe.1 (extremePoints_convexHull_subset h2)
  · intro hs
    have h2 := hS' s hs
    rw [← h1] at h2
    exact Finset.mem_coe.1 (extremePoints_convexHull_subset h2)

theorem IsCell.unique {A X Y : Finset ℝ²} (hX : IsCell A X) (hY : IsCell A Y)
    (he : Erdos99.cInterior X = Erdos99.cInterior Y) : X = Y := by
  rw [cInterior_eq, cInterior_eq] at he
  exact cVerts_injective (corners_unique (inConvexPosition_iff.1 hX.2.1) (inConvexPosition_iff.1 hY.2.1)
    hX.interior_nonempty he)

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

/-- Every bounded face of `G'` is the open polygon of a cell, with the sides as boundary edges. -/
theorem exists_cell_of_face {F : Set ℂ} (hF : F ∈ primeFaces A) (hb : Bornology.IsBounded F) :
    ∃ X, IsCell A X ∧ F = Erdos99.cInterior X ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) F = Erdos99.cSides (Erdos99.cVerts X) := by
  obtain ⟨S, hS, hext, hFS, hbd, -⟩ := h.b1.2.2 F hF hb
  have hc : Erdos99.cVerts (S.image Erdos99.toC.symm) = S := Erdos99.cVerts_image_symm S
  have hF' : F = Erdos99.cInterior (S.image Erdos99.toC.symm) := by rw [cInterior_eq, hc]; exact hFS
  refine ⟨S.image Erdos99.toC.symm, ⟨?_, ?_, hF' ▸ hF⟩, hF', by rw [hc]; exact hbd⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact Erdos99.mem_cVerts.1 (hS hz)
  · rw [inConvexPosition_iff, hc]
    exact hext

theorem IsCell.bdry {X : Finset ℝ²} (hX : IsCell A X) :
    EstablishedExternalResults.bdryEdges (primeEdges A) (Erdos99.cInterior X) = Erdos99.cSides (Erdos99.cVerts X) := by
  obtain ⟨Y, hY, he, hbd⟩ := exists_cell_of_face h hX.2.2 (isBounded_cInterior X)
  rw [hbd, hX.unique hY he]

omit h in
theorem mem_cSides_cVerts {X : Finset ℝ²} {a b : ℝ²} :
    s(Erdos99.toC a, Erdos99.toC b) ∈ Erdos99.cSides (Erdos99.cVerts X) ↔ IsSide X a b ∨ IsSide X b a := by
  constructor
  · intro he
    obtain ⟨⟨p, q⟩, hpq, he'⟩ := Finset.mem_image.1 he
    have hs : Erdos99.IsCSide (Erdos99.cVerts X) p q := (Finset.mem_filter.1 hpq).2
    rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      rw [h1, h2] at hs
      exact Or.inl (isCSide_cVerts.1 hs)
    · simp only at h1 h2
      rw [h1, h2] at hs
      exact Or.inr (isCSide_cVerts.1 hs)
  · rintro (hs | hs)
    · have h1 := isCSide_cVerts.2 hs
      exact Finset.mem_image.2 ⟨(_, _), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1.1, h1.2.1⟩, h1⟩, rfl⟩
    · have h1 := isCSide_cVerts.2 hs
      exact Finset.mem_image.2 ⟨(_, _), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1.1, h1.2.1⟩, h1⟩, Sym2.eq_swap⟩

/-- A side of a cell is an edge of `G'`. -/
theorem IsCell.side_edge {X : Finset ℝ²} (hX : IsCell A X) {a b : ℝ²} (hs : IsSide X a b) :
    s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A := by
  have h1 := mem_cSides_cVerts.2 (Or.inl hs)
  rw [← IsCell.bdry h hX] at h1
  exact (Finset.mem_filter.1 h1).1

/-- The left face of a side of a cell is the cell. -/
theorem IsCell.leftFace_eq {X : Finset ℝ²} (hX : IsCell A X) {a b : ℝ²} (hs : IsSide X a b) :
    leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC a) (Erdos99.toC b) = Erdos99.cInterior X := by
  have hP := lex_plane h
  have he := IsCell.side_edge h hX hs
  have h1 := mem_cSides_cVerts.2 (Or.inl hs)
  rw [← IsCell.bdry h hX] at h1
  rcases (Erdos99Lean.mem_bdryEdges_iff hP he hX.2.2).1 h1 with h2 | h2
  · exact h2
  · exfalso
    obtain ⟨-, z, hz, ρ, hρ, hleft⟩ := Erdos99Lean.isLeftFace_leftFace hP (Erdos99Lean.swap_mem_edges he)
    have hab : Erdos99.toC a ≠ Erdos99.toC b := Erdos99Lean.ne_of_mem_edges hP he
    obtain ⟨y, hy, hyl⟩ := Erdos99Lean.exists_left_point hab.symm hz hρ
    have h3 := hleft y hy hyl
    rw [h2, cInterior_eq] at h3
    have h4 := Erdos99.side_pos (isCSide_cVerts.2 hs) h3
    rw [Erdos99.wc_im_swap] at h4
    linarith

/-- Conversely, an edge of `G'` whose left face is a cell is a side of it. -/
theorem IsCell.side_of_leftFace {X : Finset ℝ²} (hX : IsCell A X) {a b : ℝ²}
    (he : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A)
    (hl : leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC a) (Erdos99.toC b) = Erdos99.cInterior X) :
    IsSide X a b := by
  have hP := lex_plane h
  have h1 := (Erdos99Lean.mem_bdryEdges_iff hP he hX.2.2).2 (Or.inl hl)
  rw [IsCell.bdry h hX] at h1
  rcases mem_cSides_cVerts.1 h1 with h2 | h2
  · exact h2
  · exfalso
    obtain ⟨-, z, hz, ρ, hρ, hleft⟩ := Erdos99Lean.isLeftFace_leftFace hP he
    have hab : Erdos99.toC a ≠ Erdos99.toC b := Erdos99Lean.ne_of_mem_edges hP he
    obtain ⟨y, hy, hyl⟩ := Erdos99Lean.exists_left_point hab hz hρ
    have h3 := hleft y hy hyl
    rw [hl, cInterior_eq] at h3
    have h4 := Erdos99.side_pos (isCSide_cVerts.2 h2) h3
    rw [Erdos99.wc_im_swap] at h4
    linarith

omit h in
/-- A polygon with corners in the core has no side that is a reversed side of F. -/
theorem not_edgeT_of_side (hK : ∀ v w, IsEdgeT A v w → Erdos99.IsCcwHullSide (core A) v w)
    {X : Finset ℝ²} (hXc : X ⊆ core A) (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    {a b : ℝ²} (hs : IsSide X a b) : ¬ IsEdgeT A b a := by
  intro hba
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ b := by
    by_contra hno
    push Not at hno
    have hsub : X ⊆ {a, b} := by
      intro c hc
      by_cases h : c = a
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [hno c hc h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h1 := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset ℝ²).card ≤ 2 := Finset.card_le_two
    omega
  have h1 := det2_pos_of_isSide hX hs hc hca hcb
  have h2 := (hK b a hba).2.2.2 c (hXc hc)
  unfold Erdos99.det2 at h1 h2
  simp only [PiLp.sub_apply] at h1 h2
  linarith

/-- Every side of a cell is an inner dart. -/
theorem IsCell.side_mem {X : Finset ℝ²} (hX : IsCell A X) {a b : ℝ²} (hs : IsSide X a b) : (a, b) ∈ innerDarts A := by
  have hba := not_edgeT_of_side (fun v w => (isHull_iff h).2) hX.1 hX.2.1 hX.three_le hs
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hX.1 hs.1, hX.1 hs.2.1⟩, ?_, hba⟩
  rcases (mk_mem_primeEdges h).1 (IsCell.side_edge h hX hs) with h1 | h1 | h1
  · exact Or.inl h1.2.2
  · exact Or.inr h1
  · exact absurd h1 hba

theorem innerDart_edge {p : ℝ² × ℝ²} (hp : p ∈ innerDarts A) :
    s(Erdos99.toC p.1, Erdos99.toC p.2) ∈ primeEdges A := by
  obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 h1
  rcases h2 with h2 | h2
  · exact (mk_mem_primeEdges h).2 (Or.inl ⟨ha, hb, h2⟩)
  · exact (mk_mem_primeEdges h).2 (Or.inr (Or.inl h2))

/-- Two cells with a common directed side are equal. -/
theorem IsCell.eq_of_side {X Y : Finset ℝ²} (hX : IsCell A X) (hY : IsCell A Y) {a b : ℝ²} (hs : IsSide X a b)
    (hs' : IsSide Y a b) : X = Y :=
  hX.unique hY ((IsCell.leftFace_eq h hX hs).symm.trans (IsCell.leftFace_eq h hY hs'))

variable (hn : 3 ≤ n)
include hn

/-- **Every inner dart is a side of exactly one cell**, the one on its left. -/
theorem exists_unique_cell {p : ℝ² × ℝ²} (hp : p ∈ innerDarts A) : ∃! X, X ∈ cells A ∧ IsSide X p.1 p.2 := by
  have he := innerDart_edge h hp
  have hb := leftFace_bounded h hn he (Finset.mem_filter.1 hp).2.2
  obtain ⟨X, hX, hF, -⟩ := exists_cell_of_face h (Erdos99Lean.leftFace_mem_faces (lex_plane h) he) hb
  have hs := IsCell.side_of_leftFace h hX he hF
  exact ⟨X, ⟨mem_cells.2 hX, hs⟩, fun Y hY => IsCell.eq_of_side h (mem_cells.1 hY.1) hX hY.2 hs⟩

theorem biUnion_ccwSides : (cells A).biUnion ccwSides = innerDarts A := by
  ext p
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨X, hX, hp⟩
    exact IsCell.side_mem h (mem_cells.1 hX) (mem_ccwSides.1 hp)
  · intro hp
    obtain ⟨X, ⟨hX, hs⟩, -⟩ := exists_unique_cell h hn hp
    exact ⟨X, hX, mem_ccwSides.2 hs⟩

/-- **The double count:** cells with their sides against inner darts. -/
theorem sum_cells {M : Type*} [AddCommMonoid M] (f : ℝ² × ℝ² → M) :
    ∑ X ∈ cells A, ∑ p ∈ ccwSides X, f p = ∑ p ∈ innerDarts A, f p := by
  rw [← biUnion_ccwSides h hn, Finset.sum_biUnion]
  intro X hX Y hY hXY
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp hp'
  exact hXY (IsCell.eq_of_side h (mem_cells.1 hX) (mem_cells.1 hY) (mem_ccwSides.1 hp) (mem_ccwSides.1 hp'))

omit hn in
theorem exists_unbounded_primeFace : ∃ f ∈ primeFaces A, ¬ Bornology.IsBounded f := by
  by_contra hno
  push Not at hno
  have hfin : (primeFaces A).Finite := EstablishedExternalResults.faces_finite (lex_plane h)
  have hb : Bornology.IsBounded (⋃ f ∈ primeFaces A, f) := (Bornology.isBounded_biUnion hfin).2 hno
  have hD := (Erdos99.isCompact_drawing (Erdos99.cVerts (core A)) (primeEdges A)).isBounded
  refine NormedSpace.unbounded_univ ℝ ℂ ((hb.union hD).subset fun z _ => ?_)
  by_cases hz : z ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A)
  · exact Or.inr hz
  · exact Or.inl (Set.mem_iUnion₂.2 ⟨_, EstablishedExternalResults.mem_faces_iff.2 ⟨z, hz, rfl⟩,
      mem_connectedComponentIn hz⟩)

omit hn in
/-- **Euler's formula for the cells.** -/
theorem card_cells : (cells A).card + (core A).card = (primeEdges A).card + 1 := by
  obtain ⟨hfin, heul⟩ := EstablishedExternalResults.euler_formula (lex_plane h) h.b1.2.1
  obtain ⟨f0, hf0, hf0b⟩ := exists_unbounded_primeFace h
  have himg : (cells A).image Erdos99.cInterior = hfin.toFinset.erase f0 := by
    ext F
    rw [Finset.mem_image, Finset.mem_erase, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨fun he => hf0b (he ▸ isBounded_cInterior X), (mem_cells.1 hX).2.2⟩
    · rintro ⟨hne, hF⟩
      have hb : Bornology.IsBounded F := by
        by_contra hFb
        exact hne (Erdos99Lean.unbounded_face_unique hF hf0 hFb hf0b)
      obtain ⟨X, hX, he, -⟩ := exists_cell_of_face h hF hb
      exact ⟨X, mem_cells.2 hX, he.symm⟩
  have h1 : (cells A).card = (hfin.toFinset.erase f0).card := by
    rw [← himg, Finset.card_image_of_injOn]
    intro X hX Y hY he
    exact (mem_cells.1 hX).unique (mem_cells.1 hY) he
  rw [Finset.card_erase_of_mem (hfin.mem_toFinset.2 hf0), ← Set.ncard_eq_toFinset_card _ hfin] at h1
  have h2 : 0 < (EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A)).ncard :=
    (Set.ncard_pos hfin).2 ⟨f0, hf0⟩
  have h3 : (Erdos99.cVerts (core A)).card = (core A).card := Finset.card_image_of_injective _ Erdos99.toC.injective
  rw [h3] at heul
  omega

end Lex

end E99Hoop.SecOne
