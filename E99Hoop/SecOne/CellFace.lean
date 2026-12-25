module

public import Erdos99Lean.K5Outer
public import Erdos99Lean.Hopf
public import Erdos99Lean.HullFrontier
public import E99Hoop.SecOne.Sides

@[expose] public section

/-!
# E99Hoop, Section 1: the faces of G' as polygons in the plane ℝ² (Lean push HSECA, the bridge, part 1)

`G'` is the plane graph of the unit pairs of the core and the sides of `F = conv(core A)` (`Erdos99Lean.primeEdges`,
drawn in ℂ through `Erdos99.toC`). This file moves its bounded faces to corner sets `X : Finset ℝ²` in convex position.

* `isCSide_cVerts`, `inConvexPosition_iff`, `interior_nonempty`: sides, convex position, interior: ℂ against ℝ².
* `leftFace_bounded`: for a dart `(a, b)` of `G'` that isn't a reversed side of F, the face on its left lies inside `conv F`.
* `mk_mem_primeEdges`: the edges of `G'` are the unit pairs of the core and the sides of F.
* the names `lex_…`: what a lex-minimal optimum gives (separation, no unit triangle, corners of F in convex position).
The bounded faces as polygons, and their sides against left faces, are in `Cells.lean` (`exists_cell_of_face`, `IsCell.unique`,
`IsCell.leftFace_eq`, `IsCell.side_of_leftFace`).
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum IsNormalForm core
  diamPoints IsEdgeT primeEdges primeFaces leftFace IsLeftFace)

namespace E99Hoop.SecOne

/- ### ℂ against ℝ² -/

theorem coe_cVerts (X : Finset ℝ²) : (Erdos99.cVerts X : Set ℂ) = Erdos99.toC '' (X : Set ℝ²) := by
  unfold Erdos99.cVerts
  rw [Finset.coe_image]

theorem cInterior_eq (X : Finset ℝ²) :
    Erdos99.cInterior X = interior (convexHull ℝ (Erdos99.cVerts X : Set ℂ)) := by
  unfold Erdos99.cInterior
  rw [coe_cVerts]

theorem isCSide_cVerts {X : Finset ℝ²} {a b : ℝ²} :
    Erdos99.IsCSide (Erdos99.cVerts X) (Erdos99.toC a) (Erdos99.toC b) ↔ IsSide X a b := by
  unfold Erdos99.IsCSide IsSide
  rw [Erdos99.mem_cVerts, Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  have hne : Erdos99.toC a ≠ Erdos99.toC b ↔ a ≠ b := Erdos99.toC.injective.ne_iff
  rw [hne]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hab => ?_
  have hn : 0 < Complex.normSq (Erdos99.toC b - Erdos99.toC a) :=
    Complex.normSq_pos.2 (sub_ne_zero.2 (hne.2 hab).symm)
  constructor
  · intro h c hc
    have h1 := h (Erdos99.toC c) (by rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]; exact hc)
    rw [Erdos99.im_wc_toC] at h1
    have h2 := mul_nonneg h1 hn.le
    rwa [div_mul_cancel₀ _ hn.ne'] at h2
  · intro h c hc
    rw [Erdos99.mem_cVerts] at hc
    have h1 := h _ hc
    rw [← Erdos99.toC.apply_symm_apply c, Erdos99.im_wc_toC]
    exact div_nonneg h1 hn.le

theorem inConvexPosition_iff {X : Finset ℝ²} : InConvexPosition X ↔
    ∀ s ∈ Erdos99.cVerts X, s ∈ Set.extremePoints ℝ (convexHull ℝ (Erdos99.cVerts X : Set ℂ)) := by
  have e : Erdos99.toC '' convexHull ℝ (X : Set ℝ²) = convexHull ℝ (Erdos99.toC '' (X : Set ℝ²)) :=
    LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
  have key : ∀ x : ℝ², Erdos99.toC x ∈ Set.extremePoints ℝ (convexHull ℝ (Erdos99.cVerts X : Set ℂ)) ↔
      x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) := by
    intro x
    rw [coe_cVerts, ← e, ← image_extremePoints]
    exact Erdos99.toC.injective.mem_set_image
  constructor
  · intro h s hs
    rw [Erdos99.mem_cVerts] at hs
    rw [← Erdos99.toC.apply_symm_apply s]
    exact (key _).2 (h _ hs)
  · intro h x hx
    exact (key x).1 (h _ (by rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]; exact hx))

/-- A convex polygon with at least three corners has interior points. -/
theorem interior_nonempty {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    (interior (convexHull ℝ (Erdos99.cVerts X : Set ℂ))).Nonempty := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  have hs := isSide_polySucc hX h3 ha
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ polySucc X a := by
    by_contra hno
    push Not at hno
    have hsub : X ⊆ {a, polySucc X a} := by
      intro c hc
      by_cases h : c = a
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [hno c hc h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h1 := Finset.card_le_card hsub
    have h2 : ({a, polySucc X a} : Finset ℝ²).card ≤ 2 := Finset.card_le_two
    omega
  have hd := det2_pos_of_isSide hX hs hc hca hcb
  have hab : Erdos99.toC a ≠ Erdos99.toC (polySucc X a) := Erdos99.toC.injective.ne hs.2.2.1
  have hn : 0 < Complex.normSq (Erdos99.toC (polySucc X a) - Erdos99.toC a) :=
    Complex.normSq_pos.2 (sub_ne_zero.2 hab.symm)
  have him : (EstablishedExternalResults.wc (Erdos99.toC a) (Erdos99.toC (polySucc X a)) (Erdos99.toC c)).im ≠ 0 := by
    rw [Erdos99.im_wc_toC]
    exact (div_pos hd hn).ne'
  have hm : ∀ x ∈ X, Erdos99.toC x ∈ (Erdos99.cVerts X : Set ℂ) := by
    intro x hx
    rw [coe_cVerts]
    exact ⟨x, hx, rfl⟩
  exact Erdos99Lean.interior_convexHull_nonempty_of_not_collinear
    (Erdos99Lean.not_collinear_of_wc_im_ne (hm a ha) (hm _ hs.2.1) (hm c hc) hab him)

/- ### The hull F of a lex-minimal optimum -/

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

theorem lex_sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := h.1.1.2.1.1

theorem lex_sepCore : Erdos99.IsSeparated (core A) :=
  Erdos99Lean.isSeparated_of_subset (lex_sep h) (Erdos99Lean.core_subset A)

theorem lex_triCore : ¬ Erdos99.HasUnitTriangle (core A) :=
  Erdos99Lean.not_hasUnitTriangle_of_subset h.1.2.1 (Erdos99Lean.core_subset A)

theorem lex_plane : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (primeEdges A) :=
  h.isNormalForm.primeEdges_isPlaneGraph (lex_sep h)

theorem lex_diam_core : diamPoints A ⊆ core A := Erdos99Lean.diamPoints_subset_core n A h

/-- The corners of F, the diametral points, are in convex position. -/
theorem inConvexPosition_diamPoints : InConvexPosition (diamPoints A) := by
  intro t ht
  have h1 := Erdos99Lean.diamPoint_extreme_core A t (lex_diam_core h ht) ht
  rwa [h.isNormalForm.convexHull_core_eq (lex_diam_core h)] at h1

omit h in
theorem isSide_diamPoints_iff {v w : ℝ²} : IsSide (diamPoints A) v w ↔ IsEdgeT A v w := Iff.rfl

omit h in
theorem ccwSides_diamPoints : ccwSides (diamPoints A) = Erdos99Lean.edgesT A := rfl

theorem isHull_iff {v w : ℝ²} : Erdos99.IsCcwHullSide (core A) v w ↔ IsEdgeT A v w :=
  h.isCcwHullSide_core_iff_edgeT v w

theorem hull_cVerts_eq : convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) =
    convexHull ℝ (Erdos99.cVerts (diamPoints A) : Set ℂ) := by
  ext z
  rw [← Erdos99.toC.apply_symm_apply z, Erdos99Lean.toC_mem_convexHull_iff, Erdos99Lean.toC_mem_convexHull_iff,
    h.isNormalForm.convexHull_core_eq (lex_diam_core h)]

/-- The edges of G', as pairs of points of the plane. -/
theorem mk_mem_primeEdges {a b : ℝ²} : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A ↔
    (a ∈ core A ∧ b ∈ core A ∧ dist a b = 1) ∨ IsEdgeT A a b ∨ IsEdgeT A b a := by
  rw [Erdos99Lean.mem_primeEdges]
  constructor
  · rintro (⟨p, hp, q, hq, hd, he⟩ | ⟨v, w, hs, he⟩)
    · left
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
        exact ⟨hp, hq, hd⟩
      · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
        exact ⟨hq, hp, by rw [dist_comm]; exact hd⟩
    · right
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
        exact Or.inl ((isHull_iff h).1 hs)
      · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
        exact Or.inr ((isHull_iff h).1 hs)
  · rintro (⟨ha, hb, hd⟩ | hs | hs)
    · exact Or.inl ⟨a, ha, b, hb, hd, rfl⟩
    · exact Or.inr ⟨a, b, (isHull_iff h).2 hs, rfl⟩
    · exact Or.inr ⟨b, a, (isHull_iff h).2 hs, Sym2.eq_swap⟩

theorem mem_core_of_primeEdge {a b : ℝ²} (he : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A) :
    a ∈ core A ∧ b ∈ core A := by
  rcases (mk_mem_primeEdges h).1 he with h1 | h1 | h1
  · exact ⟨h1.1, h1.2.1⟩
  · exact ⟨lex_diam_core h h1.1, lex_diam_core h h1.2.1⟩
  · exact ⟨lex_diam_core h h1.2.1, lex_diam_core h h1.1⟩

/-- A face of G' with a point in the interior of conv F lies in it. -/
theorem face_subset_interior {f : Set ℂ} (hf : f ∈ primeFaces A) {y : ℂ} (hy : y ∈ f)
    (hyK : y ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))) :
    f ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
  have hfD := Erdos99Lean.face_subset_compl' hf
  have hKc : IsCompact (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
    (Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ
  have hsplit : f ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∪
      (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))ᶜ := by
    intro q hq
    by_cases hqK : q ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)
    · left
      by_contra hqi
      exact hfD hq (h.isNormalForm.mem_primeDrawing_of_frontier ⟨y, hyK⟩ hqK hqi)
    · exact Or.inr hqK
  have hfpre : IsPreconnected f := by
    obtain ⟨x, -, hx⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
    rw [hx]
    exact isPreconnected_connectedComponentIn
  exact hfpre.subset_left_of_subset_union isOpen_interior hKc.isClosed.isOpen_compl
    (Set.disjoint_left.2 (fun x hx hxc => hxc (interior_subset hx))) hsplit ⟨y, hy, hyK⟩

variable (hn : 3 ≤ n)
include hn

theorem three_le_diam : 3 ≤ (diamPoints A).card := h.three_le_card_diamPoints hn

theorem hull_interior_nonempty : (interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))).Nonempty := by
  rw [hull_cVerts_eq h]
  exact interior_nonempty (inConvexPosition_diamPoints h) (three_le_diam h hn)

/-- An interior point of an edge of G' that is no side of F is an interior point of conv F. -/
theorem mem_interior_of_not_edgeT {a b : ℝ²} (ha : a ∈ core A) (hb : b ∈ core A) (hd : dist a b = 1)
    (h1 : ¬ IsEdgeT A a b) (h2 : ¬ IsEdgeT A b a) {z : ℂ} (hz : z ∈ openSegment ℝ (Erdos99.toC a) (Erdos99.toC b)) :
    z ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
  have hTC := lex_diam_core h
  set x := Erdos99.toC.symm z with hx
  have hzx : z = Erdos99.toC x := (Erdos99.toC.apply_symm_apply z).symm
  have hxo : x ∈ openSegment ℝ a b := Erdos99Lean.mem_openSegment_toC.1 hz
  have hxs : x ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hxo
  have hK := h.isNormalForm.convexHull_core_eq hTC
  have hxK : x ∈ convexHull ℝ (diamPoints A : Set ℝ²) := by
    rw [← hK]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) hxs
  rw [hzx, Erdos99Lean.toC_mem_interior_hull_iff h.isNormalForm hTC]
  by_contra hni
  have hfr : x ∈ frontier (convexHull ℝ (diamPoints A : Set ℝ²)) := ⟨subset_closure hxK, hni⟩
  obtain ⟨v, hv, hxv⟩ := Erdos99Lean.frontier_subset_sides (inConvexPosition_diamPoints h) (three_le_diam h hn) hfr
  have hs : IsEdgeT A v (polySucc (diamPoints A) v) :=
    isSide_polySucc (inConvexPosition_diamPoints h) (three_le_diam h hn) hv
  have hab : a ≠ b := by
    intro hab
    rw [hab, dist_self] at hd
    exact zero_ne_one hd
  have hnot : ∀ t ∈ diamPoints A, x ≠ t := by
    intro t ht hxt
    have hext := Erdos99Lean.diamPoint_extreme_core A t (hTC ht) ht
    have h3 := (mem_extremePoints.1 hext).2 a (subset_convexHull ℝ _ (Finset.mem_coe.2 ha)) b
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) (hxt ▸ hxo)
    exact hab (h3.1.trans h3.2.symm)
  have hxo' : x ∈ openSegment ℝ v (polySucc (diamPoints A) v) := by
    rw [← insert_endpoints_openSegment] at hxv
    rcases Set.mem_insert_iff.1 hxv with h3 | h3
    · exact absurd h3 (hnot _ hs.1)
    · rcases Set.mem_insert_iff.1 h3 with h4 | h4
      · exact absurd h4 (hnot _ hs.2.1)
      · exact h4
  have he := h.isNormalForm.eq_of_unit_segment_meets_openSegment ((isHull_iff h).2 hs)
    (Erdos99Lean.core_subset A ha) (Erdos99Lean.core_subset A hb) hd hxs hxo'
  rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact h1 (by rw [e1, e2]; exact hs)
  · exact h2 (by rw [e1, e2]; exact hs)

/-- **The left face of a dart that isn't a reversed side of F lies inside conv F.** -/
theorem leftFace_subset_interior {a b : ℝ²} (he : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A)
    (hba : ¬ IsEdgeT A b a) :
    leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC a) (Erdos99.toC b) ⊆
      interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
  have hP := lex_plane h
  have hab : Erdos99.toC a ≠ Erdos99.toC b := Erdos99Lean.ne_of_mem_edges hP he
  obtain ⟨hf, z, hz, ρ, hρ, hleft⟩ := Erdos99Lean.isLeftFace_leftFace hP he
  by_cases hs : IsEdgeT A a b
  · -- a side of F: go a little towards an interior point
    obtain ⟨c, hc⟩ := hull_interior_nonempty h hn
    have hcs : Erdos99.IsCSide (Erdos99.cVerts (diamPoints A)) (Erdos99.toC a) (Erdos99.toC b) := isCSide_cVerts.2 hs
    have hcl : 0 < (EstablishedExternalResults.wc (Erdos99.toC a) (Erdos99.toC b) c).im := by
      refine Erdos99.side_pos hcs ?_
      rw [← hull_cVerts_eq h]
      exact hc
    have hzK : z ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) := by
      rw [hull_cVerts_eq h]
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hcs.1))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 hcs.2.1)) (openSegment_subset_segment ℝ _ _ hz)
    have hz0 : (EstablishedExternalResults.wc (Erdos99.toC a) (Erdos99.toC b) z).im = 0 :=
      (Erdos99.mem_openSegment_wc hab hz).1
    have hcont : Filter.Tendsto (fun t : ℝ => z + t • (c - z)) (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
      have h1 : Continuous (fun t : ℝ => z + t • (c - z)) := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hev := (hcont.eventually (Metric.ball_mem_nhds z hρ)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨t, htb, ht0, ht1⟩ := hev.exists
    have hyo : z + t • (c - z) ∈ openSegment ℝ z c := by
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      rw [sub_smul, one_smul, smul_sub]
      abel
    refine face_subset_interior h hf (hleft _ htb ?_)
      ((convex_convexHull ℝ _).openSegment_self_interior_subset_interior hzK hc hyo)
    have hw := EstablishedExternalResults.wc_combo z c (1 - t) t (by ring) (a := Erdos99.toC a) (b := Erdos99.toC b)
    have hy : z + t • (c - z) = (1 - t) • z + t • c := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    change 0 < (EstablishedExternalResults.wc (Erdos99.toC a) (Erdos99.toC b) (z + t • (c - z))).im
    rw [hy, hw, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hz0, mul_zero, zero_add]
    exact mul_pos ht0 hcl
  · obtain ⟨ha, hb, hd⟩ : a ∈ core A ∧ b ∈ core A ∧ dist a b = 1 := by
      rcases (mk_mem_primeEdges h).1 he with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hs
      · exact absurd h1 hba
    have hzi := mem_interior_of_not_edgeT h hn ha hb hd hs hba hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hzi
    obtain ⟨y, hy, hyl⟩ := Erdos99Lean.exists_left_point hab hz (lt_min hρ hr)
    exact face_subset_interior h hf (hleft y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl)
      (hball (Metric.ball_subset_ball (min_le_right _ _) hy))

theorem leftFace_bounded {a b : ℝ²} (he : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A) (hba : ¬ IsEdgeT A b a) :
    Bornology.IsBounded (leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC a) (Erdos99.toC b)) :=
  ((Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ).isBounded.subset
    ((leftFace_subset_interior h hn he hba).trans interior_subset)

end Lex

end E99Hoop.SecOne
