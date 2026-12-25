module

public import E99Hoop.SecOne.Cells

@[expose] public section

/-!
# E99Hoop, Section 1: weights of cells and the budget, Lemma 1.10 (Lean push HSECA, the bridge, part 3)

Setting as in `Cells.lean`: `A` lex-minimal, `n ≥ 3`. `v = card (core A)`, `m₁ = card (unitEdges A)`, `q = card (edgesT A)` the number of
sides of F, `t = numAdded A` the number of added sides (sides of F that aren't unit pairs), `m_D = card (diamEdges A)`.

* `addedSides X`: the sides of X that aren't unit; `wt X = k - 4 + 2 * (number of added sides)`: k - 4, or k - 2 for a pocket.
* `sum_innerDarts`: a sum over the inner darts, split into unit pairs and sides of F. `sum_innerDarts_odd`: for an f with
  f (b, a) = - f (a, b) the sum over all sides of all cells is the sum over the sides of F (the heart of Lemma 1.15).
* `IsCell.added_edgeT`, `IsCell.card_added_le_one`: an added side of a cell is a side of F longer than 1; a cell has at most one.
* `IsCell.four_le`, `one_le_wt_of_added`, `wt_nonneg`, `card_le_five_wt` (1.13).
* `sum_wt`: **Lemma 1.10**, `Σ w = 4v - 2m₁ - q - 4`; `sum_wt_le`: `≤ 2 m_D - q ≤ q`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum IsNormalForm core
  diamPoints IsEdgeT primeEdges primeFaces leftFace IsLeftFace edgesT mem_edgesT unitPairs mem_unitPairs unitEdges diamEdges)

namespace E99Hoop.SecOne

/-- The added sides of a polygon: the directed sides that aren't unit pairs. -/
noncomputable def addedSides (X : Finset ℝ²) : Finset (ℝ² × ℝ²) := (ccwSides X).filter (fun p => dist p.1 p.2 ≠ 1)

/-- The weight of a cell: `k - 4`, and `k - 2` for a pocket. -/
noncomputable def wt (X : Finset ℝ²) : ℤ := (X.card : ℤ) - 4 + 2 * ((addedSides X).card : ℤ)

/-- The number `t` of the added sides of F. -/
noncomputable def numAdded (A : Finset ℝ²) : ℕ := ((edgesT A).filter (fun p => dist p.1 p.2 ≠ 1)).card

theorem mem_addedSides {X : Finset ℝ²} {p : ℝ² × ℝ²} : p ∈ addedSides X ↔ IsSide X p.1 p.2 ∧ dist p.1 p.2 ≠ 1 := by
  unfold addedSides
  rw [Finset.mem_filter, mem_ccwSides]

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n)
include h hn

theorem edgeT_asymm {a b : ℝ²} (h1 : IsEdgeT A a b) : ¬ IsEdgeT A b a :=
  fun h2 => Erdos99Lean.not_isSide_both (inConvexPosition_diamPoints h) (three_le_diam h hn) h1 h2

omit h hn in
theorem mem_core_of_unit {a b : ℝ²} (hp : (a, b) ∈ unitPairs A) : a ∈ core A ∧ b ∈ core A := by
  obtain ⟨ha, hb, hd⟩ := (mem_unitPairs A a b).1 hp
  exact ⟨(Erdos99Lean.mem_core A a).2 ⟨ha, b, hb, hd⟩, (Erdos99Lean.mem_core A b).2 ⟨hb, a, ha, by rw [dist_comm]; exact hd⟩⟩

/-- The inner darts are the unit pairs that aren't reversed sides of F, and the added sides of F. -/
theorem innerDarts_eq : innerDarts A =
    (unitPairs A).filter (fun p => ¬ IsEdgeT A p.2 p.1) ∪ (edgesT A).filter (fun p => dist p.1 p.2 ≠ 1) := by
  ext ⟨a, b⟩
  unfold innerDarts
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, mem_unitPairs, mem_edgesT]
  constructor
  · rintro ⟨⟨ha, hb⟩, h1 | h1, h2⟩
    · exact Or.inl ⟨⟨Erdos99Lean.core_subset A ha, Erdos99Lean.core_subset A hb, h1⟩, h2⟩
    · by_cases hd : dist a b = 1
      · exact Or.inl ⟨⟨Erdos99Lean.core_subset A ha, Erdos99Lean.core_subset A hb, hd⟩, h2⟩
      · exact Or.inr ⟨h1, hd⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact ⟨mem_core_of_unit ((mem_unitPairs A a b).2 h1), Or.inl h1.2.2, h2⟩
    · exact ⟨⟨lex_diam_core h h1.1, lex_diam_core h h1.2.1⟩, Or.inr h1, edgeT_asymm h hn h1⟩

/-- A sum over the inner darts in terms of the unit pairs and the sides of F. -/
theorem sum_innerDarts {M : Type*} [AddCommGroup M] (f : ℝ² × ℝ² → M) :
    ∑ p ∈ innerDarts A, f p = ∑ p ∈ unitPairs A, f p - ∑ p ∈ (edgesT A).filter (fun p => dist p.1 p.2 = 1), f p.swap +
      ∑ p ∈ (edgesT A).filter (fun p => dist p.1 p.2 ≠ 1), f p := by
  rw [innerDarts_eq h hn, Finset.sum_union]
  · congr 1
    rw [eq_sub_iff_add_eq, ← Finset.sum_filter_not_add_sum_filter (unitPairs A) (fun p => IsEdgeT A p.2 p.1) f]
    congr 1
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      have h3 := mem_edgesT.1 h1
      refine Finset.mem_filter.2 ⟨(mem_unitPairs A b a).2 ⟨?_, ?_, by rw [dist_comm]; exact h2⟩, h3⟩
      · exact Erdos99Lean.diamPoints_subset A h3.2.1
      · exact Erdos99Lean.diamPoints_subset A h3.1
    · rintro p _ q _ hpq
      exact Prod.swap_injective hpq
    · rintro ⟨a, b⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine ⟨(b, a), Finset.mem_filter.2 ⟨mem_edgesT.2 h2, ?_⟩, rfl⟩
      rw [dist_comm]
      exact ((mem_unitPairs A a b).1 h1).2.2
    · rintro p _
      rfl
  · rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_filter.1 hp').2 ((mem_unitPairs A p.1 p.2).1 (Finset.mem_filter.1 hp).1).2.2

/-- **For an f that is odd under reversal the sides of all cells give the sides of F.** -/
theorem sum_cells_odd {M : Type*} [AddCommGroup M] [Module ℚ M] (f : ℝ² × ℝ² → M) (hf : ∀ p, f p.swap = -f p) :
    ∑ X ∈ cells A, ∑ p ∈ ccwSides X, f p = ∑ p ∈ edgesT A, f p := by
  have h0 : ∑ p ∈ unitPairs A, f p = 0 := by
    have h1 : ∑ p ∈ unitPairs A, f p = ∑ p ∈ unitPairs A, f p.swap := by
      refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        exact Erdos99Lean.swap_mem_unitPairs A a b hp
      · rintro p _ q _ hpq
        exact Prod.swap_injective hpq
      · rintro ⟨a, b⟩ hp
        exact ⟨(b, a), Erdos99Lean.swap_mem_unitPairs A a b hp, rfl⟩
      · rintro p _
        rw [Prod.swap_swap]
    have h2 : ∑ p ∈ unitPairs A, f p.swap = -∑ p ∈ unitPairs A, f p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => hf p
    rw [h2] at h1
    have h3 : (2 : ℚ) • ∑ p ∈ unitPairs A, f p = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h1]
      exact neg_add_cancel _
    calc ∑ p ∈ unitPairs A, f p = ((1 / 2 : ℚ) * 2) • ∑ p ∈ unitPairs A, f p := by norm_num
      _ = 0 := by rw [mul_smul, h3, smul_zero]
  rw [sum_cells h hn, sum_innerDarts h hn, h0, zero_sub, Finset.sum_congr rfl (fun p _ => hf p), Finset.sum_neg_distrib,
    neg_neg, Finset.sum_filter_add_sum_filter_not]

theorem card_innerDarts : ((innerDarts A).card : ℤ) + (edgesT A).card = 2 * (unitEdges A).card + 2 * numAdded A := by
  have h1 := sum_innerDarts h hn (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 := Erdos99Lean.numUnitPairs_eq_two_mul A
  unfold Erdos99Lean.numUnitPairs at h2
  have h3 := Finset.card_filter_add_card_filter_not (s := edgesT A) (fun p => dist p.1 p.2 = 1)
  unfold numAdded
  rw [h1, h2, ← h3]
  push_cast
  ring

/-- `G'` has `m₁ + t` edges. -/
theorem card_primeEdges : (primeEdges A).card = (unitEdges A).card + numAdded A := by
  have hU : (Erdos99.cUnitEdges (core A)).card = (unitEdges A).card := by
    rw [Erdos99Lean.card_cUnitEdges, Erdos99Lean.unitEdges_eq_factory, Erdos99Lean.factory_unitEdges_core]
  have hinj : Set.InjOn (fun p : ℝ² × ℝ² => s(Erdos99.toC p.1, Erdos99.toC p.2)) (edgesT A : Set (ℝ² × ℝ²)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    have hp' := mem_edgesT.1 (Finset.mem_coe.1 hp)
    have hq' := mem_edgesT.1 (Finset.mem_coe.1 hq)
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Erdos99.toC.injective h1) (Erdos99.toC.injective h2)
    · exfalso
      have e1 := Erdos99.toC.injective h1
      have e2 := Erdos99.toC.injective h2
      simp only at e1 e2 hp' hq'
      rw [e1, e2] at hp'
      exact edgeT_asymm h hn hq' hp'
  have hE : primeEdges A = Erdos99.cUnitEdges (core A) ∪
      ((edgesT A).filter (fun p => dist p.1 p.2 ≠ 1)).image (fun p => s(Erdos99.toC p.1, Erdos99.toC p.2)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [← Erdos99.toC.apply_symm_apply x, ← Erdos99.toC.apply_symm_apply y, mk_mem_primeEdges h, Finset.mem_union,
        Erdos99Lean.mk_mem_cUnitEdges]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inl h1
        · by_cases hd : dist (Erdos99.toC.symm x) (Erdos99.toC.symm y) = 1
          · exact Or.inl ⟨lex_diam_core h h1.1, lex_diam_core h h1.2.1, hd⟩
          · exact Or.inr (Finset.mem_image.2 ⟨(_, _), Finset.mem_filter.2 ⟨mem_edgesT.2 h1, hd⟩, rfl⟩)
        · by_cases hd : dist (Erdos99.toC.symm x) (Erdos99.toC.symm y) = 1
          · exact Or.inl ⟨lex_diam_core h h1.2.1, lex_diam_core h h1.1, hd⟩
          · exact Or.inr (Finset.mem_image.2 ⟨(_, _), Finset.mem_filter.2 ⟨mem_edgesT.2 h1, by rw [dist_comm]; exact hd⟩,
              Sym2.eq_swap⟩)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · obtain ⟨⟨a, b⟩, hp, he⟩ := Finset.mem_image.1 h1
          have hp' := mem_edgesT.1 (Finset.mem_filter.1 hp).1
          rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← Erdos99.toC.injective h1, ← Erdos99.toC.injective h2]
            exact Or.inr (Or.inl hp')
          · rw [← Erdos99.toC.injective h1, ← Erdos99.toC.injective h2]
            exact Or.inr (Or.inr hp')
  rw [hE, Finset.card_union_of_disjoint, hU, Finset.card_image_of_injOn]
  · rfl
  · exact hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he'
    exact (Finset.mem_filter.1 hp).2 ((Erdos99Lean.mk_mem_cUnitEdges (core A) a b).1 he).2.2

theorem sum_card_cells : ∑ X ∈ cells A, X.card = (innerDarts A).card := by
  have h1 := sum_cells h hn (fun _ => (1 : ℕ))
  rw [← Finset.card_eq_sum_ones] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun X hX => ?_
  have hc := mem_cells.1 hX
  rw [← Finset.card_eq_sum_ones, card_ccwSides hc.2.1 hc.three_le]

theorem sum_card_added : ∑ X ∈ cells A, (addedSides X).card = numAdded A := by
  have h1 := sum_cells h hn (fun p => if dist p.1 p.2 ≠ 1 then (1 : ℕ) else 0)
  have h2 : ∀ X ∈ cells A, (addedSides X).card = ∑ p ∈ ccwSides X, if dist p.1 p.2 ≠ 1 then (1 : ℕ) else 0 := by
    intro X _
    unfold addedSides
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h2, h1, ← Finset.card_filter]
  unfold numAdded
  congr 1
  ext p
  rw [innerDarts_eq h hn, Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨h3 | h3, h4⟩
    · exact absurd ((mem_unitPairs A p.1 p.2).1 h3.1).2.2 h4
    · exact h3
  · intro h3
    exact ⟨Or.inr h3, h3.2⟩

/-- **Lemma 1.10, the budget:** the total weight of the cells is `4v - 2m₁ - q - 4`. -/
theorem sum_wt : ∑ X ∈ cells A, wt X =
    4 * ((core A).card : ℤ) - 2 * (unitEdges A).card - (edgesT A).card - 4 := by
  have h1 : ((cells A).card : ℤ) + (core A).card = (unitEdges A).card + numAdded A + 1 := by
    have := card_cells h
    rw [card_primeEdges h hn] at this
    exact_mod_cast this
  have h2 : (∑ X ∈ cells A, (X.card : ℤ)) = (innerDarts A).card := by exact_mod_cast sum_card_cells h hn
  have h3 : (∑ X ∈ cells A, ((addedSides X).card : ℤ)) = numAdded A := by exact_mod_cast sum_card_added h hn
  have h4 := card_innerDarts h hn
  unfold wt
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, h2, h3]
  linarith

/-- Lemma 1.10, the bounds: the total weight is at most `2 m_D - q`, and at most `q`. -/
theorem sum_wt_le : ∑ X ∈ cells A, wt X ≤ 2 * ((diamEdges A).card : ℤ) - (edgesT A).card ∧
    ∑ X ∈ cells A, wt X ≤ (edgesT A).card := by
  have h1 := sum_wt h hn
  have h2 : 2 * ((core A).card : ℤ) ≤ (unitEdges A).card + (diamEdges A).card + 2 := by exact_mod_cast h.rowCount_all
  have h3 : ((diamEdges A).card : ℤ) ≤ (edgesT A).card := by exact_mod_cast h.card_diamEdges_le_card_edgesT
  constructor <;> linarith

/- ### The weight of one cell -/

omit hn in
/-- An added side of a cell is a side of F, longer than 1. -/
theorem IsCell.added_edgeT {X : Finset ℝ²} (hX : IsCell A X) {a b : ℝ²} (hs : IsSide X a b) (hd : dist a b ≠ 1) :
    IsEdgeT A a b ∧ 1 < dist a b := by
  have h1 := (Finset.mem_filter.1 (IsCell.side_mem h hX hs)).2.1
  rcases h1 with h1 | h1
  · exact absurd h1 hd
  · exact ⟨h1, lt_of_le_of_ne (Erdos99Lean.one_le_dist_of_edgeT (lex_sep h) h1) (Ne.symm hd)⟩

omit hn in
/-- **A cell has at most one added side.** -/
theorem IsCell.card_added_le_one {X : Finset ℝ²} (hX : IsCell A X) : (addedSides X).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq
  obtain ⟨hs, hd⟩ := mem_addedSides.1 hp
  obtain ⟨hs', hd'⟩ := mem_addedSides.1 hq
  simp only at hs hd hs' hd'
  obtain ⟨he, hlong⟩ := IsCell.added_edgeT h hX hs hd
  have hPS := h.pocketSidesUnit he hlong
  have hpk : Erdos99Lean.pocket A a b = Erdos99.cInterior X := IsCell.leftFace_eq h hX hs
  by_contra hne
  have h1 : s(Erdos99.toC c, Erdos99.toC d) ∈
      EstablishedExternalResults.bdryEdges (primeEdges A) (Erdos99Lean.pocket A a b) := by
    rw [hpk, IsCell.bdry h hX]
    exact mem_cSides_cVerts.2 (Or.inl hs')
  have h2 : s(Erdos99.toC c, Erdos99.toC d) ≠ s(Erdos99.toC a, Erdos99.toC b) := by
    intro he'
    rcases Sym2.eq_iff.1 he' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hne (Prod.ext (Erdos99.toC.injective e1).symm (Erdos99.toC.injective e2).symm)
    · rw [Erdos99.toC.injective e1, Erdos99.toC.injective e2] at hs'
      exact Erdos99Lean.not_isSide_both hX.2.1 hX.three_le hs hs'
  obtain ⟨x, -, y, -, hxy, he'⟩ := hPS _ h1 h2
  apply hd'
  rcases Sym2.eq_iff.1 he' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [Erdos99.toC.injective e1, Erdos99.toC.injective e2, hxy]
  · rw [Erdos99.toC.injective e1, Erdos99.toC.injective e2, dist_comm, hxy]

omit hn in
/-- A cell without an added side has at least four corners (A has no unit triangle). -/
theorem IsCell.four_le {X : Finset ℝ²} (hX : IsCell A X) (h0 : addedSides X = ∅) : 4 ≤ X.card := by
  have h3 := hX.three_le
  by_contra hlt
  have hc : X.card = 3 := by omega
  have hunit : ∀ a b, IsSide X a b → dist a b = 1 := by
    intro a b hs
    by_contra hd
    have : (a, b) ∈ addedSides X := mem_addedSides.2 ⟨hs, hd⟩
    rw [h0] at this
    exact Finset.notMem_empty _ this
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  have s1 := isSide_polySucc hX.2.1 h3 ha
  have s2 := isSide_polySucc hX.2.1 h3 s1.2.1
  have s3 := isSide_polySucc hX.2.1 h3 s2.2.1
  have e3 := Erdos99Lean.iterate_card hX.2.1 h3 ha
  rw [hc] at e3
  have e3' : polySucc X (polySucc X (polySucc X a)) = a := e3
  rw [e3'] at s3
  exact h.1.2.1 ⟨a, Erdos99Lean.core_subset A (hX.1 ha), _, Erdos99Lean.core_subset A (hX.1 s1.2.1), _,
    Erdos99Lean.core_subset A (hX.1 s2.2.1), hunit _ _ s1, hunit _ _ s2, by rw [dist_comm]; exact hunit _ _ s3⟩

omit hn in
theorem wt_cases {X : Finset ℝ²} (hX : IsCell A X) :
    (addedSides X = ∅ ∧ 4 ≤ X.card ∧ wt X = X.card - 4) ∨ ((addedSides X).card = 1 ∧ 3 ≤ X.card ∧ wt X = X.card - 2) := by
  have h1 := IsCell.card_added_le_one h hX
  have h3 := hX.three_le
  rcases Nat.eq_zero_or_pos (addedSides X).card with h0 | h0
  · left
    have h0' := Finset.card_eq_zero.1 h0
    refine ⟨h0', IsCell.four_le h hX h0', ?_⟩
    unfold wt
    rw [h0]
    simp
  · right
    have h2 : (addedSides X).card = 1 := by omega
    refine ⟨h2, h3, ?_⟩
    unfold wt
    rw [h2]
    push_cast
    ring

omit hn in
theorem wt_nonneg {X : Finset ℝ²} (hX : IsCell A X) : 0 ≤ wt X := by
  rcases wt_cases h hX with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega

omit hn in
theorem wt_le_card {X : Finset ℝ²} (hX : IsCell A X) : wt X ≤ X.card := by
  rcases wt_cases h hX with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega

omit hn in
/-- **(1.13):** an exceptional cell (weight not 0) has at most `5w` sides. -/
theorem card_le_five_wt {X : Finset ℝ²} (hX : IsCell A X) (h0 : wt X ≠ 0) : (X.card : ℤ) ≤ 5 * wt X := by
  rcases wt_cases h hX with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega

omit hn in
theorem wt_eq_zero_iff {X : Finset ℝ²} (hX : IsCell A X) : wt X = 0 ↔ X.card = 4 ∧ addedSides X = ∅ := by
  rcases wt_cases h hX with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [h2]
    constructor
    · intro h3
      exact ⟨by omega, h0⟩
    · rintro ⟨h3, -⟩
      omega
  · constructor
    · intro h3
      omega
    · rintro ⟨-, h3⟩
      rw [h3, Finset.card_empty] at h0
      omega

end Lex

end E99Hoop.SecOne
