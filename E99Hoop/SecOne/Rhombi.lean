module

public import E99Hoop.SecOne.Weights

@[expose] public section

/-!
# E99Hoop, Section 1: the cells of weight 0 are the unit rhombi (Lean push HSECA, the bridge, part 4)

Setting as in `Cells.lean`. `Erdos99.rhombi (core A)` (the Factory's notion: the unit 4-cycles of the core) is what its strips
(`Erdos99.tracks`, `LeftStep`) are made of.

* `extreme_of_min`: a point where a linear functional is strictly smallest on a finite set is extreme in its hull.
* `inConvexPosition_rhombus`, `rhombus_side_unit`: a unit rhombus is in convex position and its sides are unit.
* `isCell_of_mem_rhombi`: a unit rhombus of the core is a cell. `mem_rhombi_iff`: **𝓡 = the cells of weight 0.**
* `excCells A`: the exceptional cells 𝓔 (weight ≥ 1); `card_excCells_le`, `sum_card_excCells_le`: there are at most q of them, with at most 5q sides.
* `card_core_le`: `v ≤ card 𝓡 + 2q + 1`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum IsNormalForm core
  diamPoints IsEdgeT primeEdges primeFaces leftFace IsLeftFace edgesT mem_edgesT unitPairs mem_unitPairs unitEdges diamEdges)

namespace E99Hoop.SecOne

/- ### Unit rhombi as polygons -/

theorem extreme_of_min {X : Finset ℝ²} {a c : ℝ²} (ha : a ∈ X)
    (hlt : ∀ x ∈ X, x ≠ a → (inner ℝ c a : ℝ) < inner ℝ c x) :
    a ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) := by
  have hconv : Convex ℝ {z : ℝ² | z = a ∨ (inner ℝ c a : ℝ) < inner ℝ c z} := by
    intro x hx y hy s t hs ht hst
    have key : (inner ℝ c (s • x + t • y) : ℝ) = s * inner ℝ c x + t * inner ℝ c y := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e : s * (inner ℝ c a : ℝ) + t * inner ℝ c a = inner ℝ c a := by rw [← add_mul, hst, one_mul]
    have hx' : (inner ℝ c a : ℝ) ≤ inner ℝ c x := by rcases hx with rfl | hx; exacts [le_refl _, le_of_lt hx]
    have hy' : (inner ℝ c a : ℝ) ≤ inner ℝ c y := by rcases hy with rfl | hy; exacts [le_refl _, le_of_lt hy]
    rcases hx with hxe | hx
    · rcases hy with hye | hy
      · left
        rw [hxe, hye, ← add_smul, hst, one_smul]
      · rcases ht.eq_or_lt with h0 | h0
        · left
          rw [← h0, zero_smul, add_zero, show s = 1 by linarith, one_smul, hxe]
        · right
          rw [key]
          nlinarith [mul_lt_mul_of_pos_left hy h0, mul_le_mul_of_nonneg_left hx' hs]
    · rcases hs.eq_or_lt with h0 | h0
      · rcases hy with hye | hy
        · left
          rw [← h0, zero_smul, zero_add, show t = 1 by linarith, one_smul, hye]
        · right
          rw [← h0, zero_smul, zero_add, show t = 1 by linarith, one_smul]
          exact hy
      · right
        rw [key]
        nlinarith [mul_lt_mul_of_pos_left hx h0, mul_le_mul_of_nonneg_left hy' ht]
  have hsub : convexHull ℝ (X : Set ℝ²) ⊆ {z : ℝ² | z = a ∨ (inner ℝ c a : ℝ) < inner ℝ c z} := by
    refine convexHull_min (fun x hx => ?_) hconv
    by_cases h : x = a
    · exact Or.inl h
    · exact Or.inr (hlt x hx h)
  refine mem_extremePoints.2 ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 ha), fun x hx y hy hxy => ?_⟩
  obtain ⟨s, t, hs, ht, hst, he⟩ := hxy
  have key : (inner ℝ c a : ℝ) = s * inner ℝ c x + t * inner ℝ c y := by
    rw [← he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e : s * (inner ℝ c a : ℝ) + t * inner ℝ c a = inner ℝ c a := by rw [← add_mul, hst, one_mul]
  rcases hsub hx with h1 | h1 <;> rcases hsub hy with h2 | h2
  · exact ⟨h1, h2⟩
  · exfalso
    rw [h1] at key
    nlinarith [mul_lt_mul_of_pos_left h2 ht]
  · exfalso
    rw [h2] at key
    nlinarith [mul_lt_mul_of_pos_left h1 hs]
  · exfalso
    nlinarith [mul_lt_mul_of_pos_left h1 hs, mul_lt_mul_of_pos_left h2 ht]

/-- The corner `a` of a unit rhombus is extreme. -/
theorem extreme_rhombus {X : Finset ℝ²} {a u w : ℝ²} (hX : X = {a, a + u, a + w, a + u + w}) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |(inner ℝ u w : ℝ)| < 1 / 2) : a ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) := by
  have hi' := abs_lt.1 hi
  have huu : (inner ℝ u u : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hww : (inner ℝ w w : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hwu : (inner ℝ w u : ℝ) = inner ℝ u w := real_inner_comm _ _
  refine extreme_of_min (c := u + w) (by rw [hX]; simp) fun x hx hne => ?_
  rw [hX] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  all_goals
    simp only [inner_add_right, inner_add_left, huu, hww, hwu]
    linarith

theorem inConvexPosition_rhombus {X : Finset ℝ²} {a u w : ℝ²} (hX : X = {a, a + u, a + w, a + u + w}) (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1) (hi : |(inner ℝ u w : ℝ)| < 1 / 2) : InConvexPosition X := by
  intro x hx
  have hx' := hx
  rw [hX] at hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl
  · exact extreme_rhombus hX hu hw hi
  · refine extreme_rhombus (u := -u) (w := w) ?_ (by rwa [norm_neg]) hw (by rwa [inner_neg_left, abs_neg])
    rw [hX]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, add_neg_cancel_right]
    tauto
  · refine extreme_rhombus (u := u) (w := -w) ?_ hu (by rwa [norm_neg]) (by rwa [inner_neg_right, abs_neg])
    have e : a + w + u = a + u + w := by abel
    have e' : a + w + u + -w = a + u := by abel
    rw [hX, e', e, add_neg_cancel_right]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine extreme_rhombus (u := -u) (w := -w) ?_ (by rwa [norm_neg]) (by rwa [norm_neg])
      (by rwa [inner_neg_left, inner_neg_right, neg_neg])
    have e1 : a + u + w + -u = a + w := by abel
    have e2 : a + u + w + -w = a + u := by abel
    have e3 : a + w + -w = a := by abel
    rw [hX, e1, e2, e3]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- No diagonal of a parallelogram in convex position is a side. -/
theorem not_isSide_diag {X : Finset ℝ²} (hX : InConvexPosition X) {p q r s : ℝ²} (hr : r ∈ X) (hs : s ∈ X)
    (hrp : r ≠ p) (hrq : r ≠ q) (he : p + q = r + s) : ¬ IsSide X p q := by
  intro h
  have h1 := det2_pos_of_isSide hX h hr hrp hrq
  have h2 := h.2.2.2 s hs
  have hs' : s = p + q - r := by rw [he]; abel
  rw [hs'] at h2
  unfold Erdos99.det2 at h1 h2
  simp only [PiLp.sub_apply, PiLp.add_apply] at h1 h2
  nlinarith

theorem rhombus_side_unit {X : Finset ℝ²} {a u w : ℝ²} (hX : X = {a, a + u, a + w, a + u + w}) (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1) (hi : |(inner ℝ u w : ℝ)| < 1 / 2) (h4 : X.card = 4) {p q : ℝ²} (h : IsSide X p q) : dist p q = 1 := by
  have hc := inConvexPosition_rhombus hX hu hw hi
  have h4' := h4
  rw [hX] at h4'
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := Erdos99.distinct_of_card_four h4'
  have ma : a ∈ X := by rw [hX]; simp
  have mb : a + u ∈ X := by rw [hX]; simp
  have mc : a + w ∈ X := by rw [hX]; simp
  have md : a + u + w ∈ X := by rw [hX]; simp
  have hp := h.1
  have hq := h.2.1
  rw [hX] at hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  have hne := h.2.2.1
  rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq
  · exact absurd (hp.trans hq.symm) hne
  · rw [hp, hq, dist_eq_norm, show a - (a + u) = -u by abel, norm_neg, hu]
  · rw [hp, hq, dist_eq_norm, show a - (a + w) = -w by abel, norm_neg, hw]
  · rw [hp, hq] at h
    exact absurd h (not_isSide_diag hc mb mc (Ne.symm n1) n5 (by abel))
  · rw [hp, hq, dist_eq_norm, show a + u - a = u by abel, hu]
  · exact absurd (hp.trans hq.symm) hne
  · rw [hp, hq] at h
    exact absurd h (not_isSide_diag hc ma md n1 n2 (by abel))
  · rw [hp, hq, dist_eq_norm, show a + u - (a + u + w) = -w by abel, norm_neg, hw]
  · rw [hp, hq, dist_eq_norm, show a + w - a = w by abel, hw]
  · rw [hp, hq] at h
    exact absurd h (not_isSide_diag hc ma md n2 n1 (by abel))
  · exact absurd (hp.trans hq.symm) hne
  · rw [hp, hq, dist_eq_norm, show a + w - (a + u + w) = -u by abel, norm_neg, hu]
  · rw [hp, hq] at h
    exact absurd h (not_isSide_diag hc mb mc n5 (Ne.symm n1) (by abel))
  · rw [hp, hq, dist_eq_norm, show a + u + w - (a + u) = w by abel, hw]
  · rw [hp, hq, dist_eq_norm, show a + u + w - (a + w) = u by abel, hu]
  · exact absurd (hp.trans hq.symm) hne

/- ### 𝓡 = the cells of weight 0 -/

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

/-- **A unit rhombus of the core is a cell.** -/
theorem isCell_of_mem_rhombi {R : Finset ℝ²} (hR : R ∈ Erdos99.rhombi (core A)) : IsCell A R := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  obtain ⟨a, u, w, hRe, hu, hw, hi⟩ := Erdos99.rhombus_rep hS ht hR
  have hRc : R ⊆ core A := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hR).1).1
  refine ⟨hRc, inConvexPosition_rhombus hRe hu hw hi, ?_⟩
  have hface : Erdos99.cInterior R ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
    (Erdos99.rhombus_mem_rhombusFaces hS ht hR).1.1.1
  obtain ⟨y, hy⟩ := Erdos99Lean.face_nonempty hface
  have hin : Erdos99.cInterior R ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
    rw [cInterior_eq]
    exact interior_mono (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hRc)))
  have hoff : Erdos99.cInterior R ⊆ (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ := by
    intro z hz hzD
    have hzG := Erdos99Lean.face_subset_compl' hface hz
    unfold EstablishedExternalResults.drawing at hzD hzG
    rcases (Set.mem_union _ _ _).1 hzD with hD | hD
    · exact hzG (Set.mem_union_left _ hD)
    · rw [Set.mem_iUnion₂] at hD
      obtain ⟨e, he, hze⟩ := hD
      rcases (Erdos99Lean.mem_primeEdges A e).1 he with ⟨p, hp, q, hq, hpq, rfl⟩ | ⟨v, w, hs, rfl⟩
      · exact hzG (Set.mem_union_right _
          (Set.mem_iUnion₂.2 ⟨_, (Erdos99Lean.mk_mem_cUnitEdges (core A) p q).2 ⟨hp, hq, hpq⟩, hze⟩))
      · have hvm : ∀ x ∈ core A, Erdos99.toC x ∈ (Erdos99.cVerts (core A) : Set ℂ) := by
          intro x hx
          rw [coe_cVerts]
          exact ⟨x, hx, rfl⟩
        rw [EstablishedExternalResults.edgeSeg_mk, ← insert_endpoints_openSegment] at hze
        rcases Set.mem_insert_iff.1 hze with h1 | h1
        · rw [h1] at hzG
          exact hzG (Set.mem_union_left _ (hvm _ (Erdos99.mem_of_mem_hullVertices hs.1)))
        · rcases Set.mem_insert_iff.1 h1 with h2 | h2
          · rw [h2] at hzG
            exact hzG (Set.mem_union_left _ (hvm _ (Erdos99.mem_of_mem_hullVertices hs.2.1)))
          · exact Erdos99Lean.not_mem_openSegment_of_interior hs (hin hz) h2
  have hpre : IsPreconnected (Erdos99.cInterior R) := by
    rw [cInterior_eq]
    exact (convex_convexHull ℝ _).interior.isPreconnected
  have h1 : Erdos99.cInterior R ⊆
      connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ y :=
    hpre.subset_connectedComponentIn hy hoff
  have h2 : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ y ⊆
      Erdos99.cInterior R := by
    conv_rhs => rw [Erdos99Lean.face_eq_component hface hy]
    exact connectedComponentIn_mono y (Set.compl_subset_compl.2 (Erdos99Lean.drawing_unit_subset_prime A))
  exact EstablishedExternalResults.mem_faces_iff.2 ⟨y, hoff hy, Set.Subset.antisymm h1 h2⟩

/-- **The unit rhombi of the core are exactly the cells of weight 0.** -/
theorem mem_rhombi_iff {X : Finset ℝ²} : X ∈ Erdos99.rhombi (core A) ↔ X ∈ cells A ∧ wt X = 0 := by
  constructor
  · intro hX
    have hc := isCell_of_mem_rhombi h hX
    have h4 : X.card = 4 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hX).1).2
    refine ⟨mem_cells.2 hc, (wt_eq_zero_iff h hc).2 ⟨h4, ?_⟩⟩
    obtain ⟨a, u, w, hRe, hu, hw, hi⟩ := Erdos99.rhombus_rep (lex_sepCore h) (lex_triCore h) hX
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hs, hd⟩ := mem_addedSides.1 hp
    exact hd (rhombus_side_unit hRe hu hw hi h4 hs)
  · rintro ⟨hX, h0⟩
    have hc := mem_cells.1 hX
    obtain ⟨h4, hadd⟩ := (wt_eq_zero_iff h hc).1 h0
    have h3 := hc.three_le
    have hunit : ∀ a b, IsSide X a b → dist a b = 1 := by
      intro a b hs
      by_contra hd
      have : (a, b) ∈ addedSides X := mem_addedSides.2 ⟨hs, hd⟩
      rw [hadd] at this
      exact Finset.notMem_empty _ this
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
    have s1 := isSide_polySucc hc.2.1 h3 ha
    have s2 := isSide_polySucc hc.2.1 h3 s1.2.1
    have s3 := isSide_polySucc hc.2.1 h3 s2.2.1
    have s4 := isSide_polySucc hc.2.1 h3 s3.2.1
    have e4 := Erdos99Lean.iterate_card hc.2.1 h3 ha
    rw [h4] at e4
    have e4' : polySucc X (polySucc X (polySucc X (polySucc X a))) = a := e4
    rw [e4'] at s4
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hc.1, h4⟩, a, _, _, _, ?_, hunit _ _ s1, hunit _ _ s2,
      hunit _ _ s3, hunit _ _ s4⟩
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := Erdos99Lean.polySucc_cycle hc.2.1 h3 ha hx
      have hmod : ∀ j, (polySucc X)^[j] a ∈
          ({a, polySucc X a, polySucc X (polySucc X a), polySucc X (polySucc X (polySucc X a))} : Finset ℝ²) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
          rcases ih with e | e | e | e <;> rw [e]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl e4'
      rw [← hi]
      exact hmod i
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [ha, s1.2.1, s2.2.1, s3.2.1]

omit h in
/-- The exceptional cells 𝓔: the cells of weight at least 1. -/
noncomputable def excCells (A : Finset ℝ²) : Finset (Finset ℝ²) := (cells A).filter (fun X => wt X ≠ 0)

theorem rhombi_eq : Erdos99.rhombi (core A) = (cells A).filter (fun X => wt X = 0) := by
  ext X
  rw [mem_rhombi_iff h, Finset.mem_filter]

/-- A sum over the cells is a sum over the rhombi and a sum over the exceptional cells. -/
theorem sum_cells_split {M : Type*} [AddCommMonoid M] (f : Finset ℝ² → M) :
    ∑ X ∈ cells A, f X = ∑ X ∈ Erdos99.rhombi (core A), f X + ∑ X ∈ excCells A, f X := by
  rw [rhombi_eq h]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem sum_wt_exc : ∑ X ∈ excCells A, wt X = ∑ X ∈ cells A, wt X := by
  rw [sum_cells_split h, Finset.sum_eq_zero (s := Erdos99.rhombi (core A)) (fun X hX => ((mem_rhombi_iff h).1 hX).2), zero_add]

theorem one_le_wt {X : Finset ℝ²} (hX : X ∈ excCells A) : 1 ≤ wt X := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hX
  have h3 := wt_nonneg h (mem_cells.1 h1)
  omega

variable (hn : 3 ≤ n)
include hn

theorem card_excCells_le : (excCells A).card ≤ (edgesT A).card := by
  have h1 : ((excCells A).card : ℤ) ≤ ∑ X ∈ excCells A, wt X := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    exact Finset.sum_le_sum fun X hX => one_le_wt h hX
  have h2 := (sum_wt_le h hn).2
  rw [← sum_wt_exc h] at h2
  exact_mod_cast h1.trans h2

/-- The exceptional cells have at most `5q` sides together. -/
theorem sum_card_excCells_le : ∑ X ∈ excCells A, X.card ≤ 5 * (edgesT A).card := by
  have h1 : (∑ X ∈ excCells A, (X.card : ℤ)) ≤ ∑ X ∈ excCells A, 5 * wt X := by
    refine Finset.sum_le_sum fun X hX => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hX
    exact card_le_five_wt h (mem_cells.1 h1) h2
  have h2 := (sum_wt_le h hn).2
  rw [← sum_wt_exc h] at h2
  rw [← Finset.mul_sum] at h1
  have h3 : (∑ X ∈ excCells A, (X.card : ℤ)) ≤ 5 * (edgesT A).card := by linarith
  exact_mod_cast h3

/-- **`v ≤ card 𝓡 + 2q + 1`** (from Euler's formula and the budget). -/
theorem card_core_le : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1 := by
  have h1 : ((cells A).card : ℤ) + (core A).card = (unitEdges A).card + numAdded A + 1 := by
    have := card_cells h
    rw [card_primeEdges h hn] at this
    exact_mod_cast this
  have h2 := sum_wt h hn
  have h3 := (sum_wt_le h hn).2
  have h4 : ((cells A).card : ℤ) = (Erdos99.rhombi (core A)).card + (excCells A).card := by
    have := sum_cells_split h (fun _ => (1 : ℤ))
    simpa using this
  have h5 : ((excCells A).card : ℤ) ≤ (edgesT A).card := by exact_mod_cast card_excCells_le h hn
  have h6 : (0 : ℤ) ≤ numAdded A := Int.natCast_nonneg _
  have h7 : ((core A).card : ℤ) ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1 := by linarith
  exact_mod_cast h7

end Lex

end E99Hoop.SecOne
