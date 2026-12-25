module

public import E99Hoop.SecOne.Rhombi
public import E99Hoop.SecOne.Strip

@[expose] public section

/-!
# E99Hoop, Section 1: Lemma 1.15 (Lean push HSECA)

Setting as in `Cells.lean`. A strip is given by its first dart `p` with `IsStrip (core A) p` (`Strip.lean`); each strip occurs twice, once
for each orientation. `strips A` is the finset of these darts.

* `rhombDarts X`: the darts with a rhombus on their left. `sum_rhombi_sides`: the sides of all rhombi are these darts.
* `two_mul_sum_rhombDarts`: for f odd under reversal, `2 Σ_{rhombus sides} f = Σ_{strips p} (f p - f (last dart of p))`.
* `sum_edgesT_eq`: **Lemma 1.15:** for f odd under reversal,
  `Σ_{sides of F} f = Σ_{exceptional cells} Σ_{sides} f + (1/2) Σ_{strips p} (f p - f (hopEnd p))`.
* `strip_start_cases`: the first dart of a strip is a side of F, or its reverse is a side of an exceptional cell. `strip_end_cases`: the last dart.
* `card_strips_le`: there are at most `6q` oriented strips.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum core
  diamPoints IsEdgeT edgesT mem_edgesT)

namespace E99Hoop.SecOne

/-- The darts with a rhombus on their left. -/
noncomputable def rhombDarts (X : Finset ℝ²) : Finset (ℝ² × ℝ²) := (X ×ˢ X).filter (fun p => ∃ q, LeftStep X p q)

/-- The oriented strips, by their first darts. -/
noncomputable def strips (A : Finset ℝ²) : Finset (ℝ² × ℝ²) := (core A ×ˢ core A).filter (IsStrip (core A))

theorem mem_rhombDarts {X : Finset ℝ²} {p : ℝ² × ℝ²} : p ∈ rhombDarts X ↔ ∃ q, LeftStep X p q := by
  unfold rhombDarts
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨leftStep_mem_product h.choose_spec, h⟩⟩

theorem mem_strips {A : Finset ℝ²} {p : ℝ² × ℝ²} : p ∈ strips A ↔ IsStrip (core A) p := by
  unfold strips
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.mem, h⟩⟩

theorem mem_rhombi_of_leftStep {X : Finset ℝ²} {p q : ℝ² × ℝ²} (h : LeftStep X p q) :
    ({p.1, p.2, q.2, q.1} : Finset ℝ²) ∈ Erdos99.rhombi X := h.1

/-- A dart with a rhombus on its left is a side of this rhombus. -/
theorem isSide_of_leftStep {X : Finset ℝ²} {p q : ℝ² × ℝ²} (h : LeftStep X p q) :
    IsSide ({p.1, p.2, q.2, q.1} : Finset ℝ²) p.1 p.2 := by
  obtain ⟨-, h1, -, -, -, hpar, hdet⟩ := h
  refine ⟨by simp, by simp, ?_, fun c hc => ?_⟩
  · intro he
    rw [he, dist_self] at h1
    exact zero_ne_one h1
  · have e2 : q.2 - p.1 = (q.1 - p.1) + (p.2 - p.1) := by rw [← hpar]; abel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    unfold Erdos99.det2 at hdet ⊢
    rcases hc with rfl | rfl | rfl | rfl
    · simp
    · simp only [PiLp.sub_apply]
      linarith
    · rw [e2]
      simp only [PiLp.sub_apply, PiLp.add_apply] at hdet ⊢
      linarith
    · exact hdet.le

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

/-- A side of a rhombus of the core has this rhombus on its left. -/
theorem exists_leftStep_of_side {R : Finset ℝ²} (hR : R ∈ Erdos99.rhombi (core A)) {a b : ℝ²} (hs : IsSide R a b) :
    ∃ q, LeftStep (core A) (a, b) q := by
  have hc := isCell_of_mem_rhombi h hR
  have h4 : R.card = 4 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hR).1).2
  have h3 := hc.three_le
  have h0 := ((wt_eq_zero_iff h hc).1 ((mem_rhombi_iff h).1 hR).2).2
  have hunit : ∀ a b, IsSide R a b → dist a b = 1 := by
    intro a b hs
    by_contra hd
    have : (a, b) ∈ addedSides R := mem_addedSides.2 ⟨hs, hd⟩
    rw [h0] at this
    exact Finset.notMem_empty _ this
  -- the corners in order: a, b, c, d
  have s2 := isSide_polySucc hc.2.1 h3 hs.2.1
  have s3 := isSide_polySucc hc.2.1 h3 s2.2.1
  have s4 := isSide_polySucc hc.2.1 h3 s3.2.1
  have e4 := Erdos99Lean.iterate_card hc.2.1 h3 hs.2.1
  rw [h4] at e4
  have e4' : polySucc R (polySucc R (polySucc R (polySucc R b))) = b := e4
  have ha : polySucc R (polySucc R (polySucc R b)) = a := by
    have s5 := isSide_polySucc hc.2.1 h3 s4.2.1
    rw [e4'] at s5
    exact s5.pred_unique hc.2.1 hs
  rw [ha] at s4
  replace s3 := s4
  set c := polySucc R b with hcdef
  set d := polySucc R c with hddef
  have hac : a ≠ c := by
    intro he
    rw [← he] at s2
    exact Erdos99Lean.not_isSide_both hc.2.1 h3 hs s2
  have hbd : b ≠ d := by
    intro he
    rw [← he] at s3
    exact Erdos99Lean.not_isSide_both hc.2.1 h3 hs s3
  have hpar := Erdos99.rhombus_parallelogram hac hbd (hunit _ _ hs) (hunit _ _ s2) (hunit _ _ (isSide_polySucc hc.2.1 h3 s2.2.1))
    (hunit _ _ s3)
  have hRe : ({a, b, c, d} : Finset ℝ²) = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hs.1, hs.2.1, s2.2.1, s3.1]
    · rw [h4]
      have n1 := hs.2.2.1
      have n2 := s2.2.2.1
      have n3 : c ≠ d := (isSide_polySucc hc.2.1 h3 s2.2.1).2.2.1
      have n4 := s3.2.2.1
      rw [Finset.card_insert_of_notMem (by simp [n1, hac, Ne.symm n4]), Finset.card_insert_of_notMem (by simp [n2, hbd]),
        Finset.card_pair n3]
  refine ⟨(d, c), by simpa only [hRe] using hR, hunit _ _ hs, hunit _ _ s2,
    hunit _ _ (isSide_polySucc hc.2.1 h3 s2.2.1), hunit _ _ s3, ?_, ?_⟩
  · show c - d = b - a
    rw [sub_eq_sub_iff_add_eq_add, add_comm c a, hpar]
  · exact det2_pos_of_isSide hc.2.1 hs s3.1 s3.2.2.1 (Ne.symm hbd)

/-- The sides of the rhombi of the core are the darts with a rhombus on their left. -/
theorem sum_rhombi_sides {M : Type*} [AddCommMonoid M] (f : ℝ² × ℝ² → M) :
    ∑ R ∈ Erdos99.rhombi (core A), ∑ p ∈ ccwSides R, f p = ∑ p ∈ rhombDarts (core A), f p := by
  have hU : (Erdos99.rhombi (core A)).biUnion ccwSides = rhombDarts (core A) := by
    ext p
    rw [Finset.mem_biUnion, mem_rhombDarts]
    constructor
    · rintro ⟨R, hR, hp⟩
      exact exists_leftStep_of_side h hR (mem_ccwSides.1 hp)
    · rintro ⟨q, hq⟩
      exact ⟨_, hq.1, mem_ccwSides.2 (isSide_of_leftStep hq)⟩
  rw [← hU, Finset.sum_biUnion]
  intro X hX Y hY hXY
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp hp'
  exact hXY (IsCell.eq_of_side h (isCell_of_mem_rhombi h hX) (isCell_of_mem_rhombi h hY) (mem_ccwSides.1 hp)
    (mem_ccwSides.1 hp'))

/-- `p ↦ (stepL p)` reversed is an involution of the rhombus darts. -/
theorem sum_rhombDarts_step {M : Type*} [AddCommMonoid M] (f : ℝ² × ℝ² → M) :
    ∑ p ∈ rhombDarts (core A), f (revDart (stepL (core A) p)) = ∑ p ∈ rhombDarts (core A), f p := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  have hrev : ∀ p ∈ rhombDarts (core A), LeftStep (core A) (revDart (stepL (core A) p)) (revDart p) :=
    fun p hp => (stepL_spec (mem_rhombDarts.1 hp)).rev
  refine Finset.sum_bij (fun p _ => revDart (stepL (core A) p)) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_rhombDarts.2 ⟨_, hrev p hp⟩
  · intro p hp q hq he
    have h1 := hrev p hp
    have h2 := hrev q hq
    have he' : revDart (stepL (core A) p) = revDart (stepL (core A) q) := he
    rw [he'] at h1
    have h3 := LeftStep.unique hS ht h1 h2
    exact Prod.ext (congrArg Prod.snd h3) (congrArg Prod.fst h3)
  · intro q hq
    have h1 := hrev q hq
    have h2 : revDart (stepL (core A) q) ∈ rhombDarts (core A) := mem_rhombDarts.2 ⟨_, h1⟩
    refine ⟨_, h2, ?_⟩
    have h3 := stepL_spec (mem_rhombDarts.1 h2)
    rw [LeftStep.unique hS ht h3 h1]
    rfl
  · intro p _
    rfl

/-- **Telescoping along the strips.** -/
theorem sum_sub_step {M : Type*} [AddCommGroup M] (f : ℝ² × ℝ² → M) :
    ∑ p ∈ rhombDarts (core A), (f p - f (stepL (core A) p)) =
      ∑ p ∈ strips A, (f p - f (hopEnd (core A) p)) := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  set D := rhombDarts (core A) with hD
  set D' := D.image (stepL (core A)) with hD'
  have hinj : Set.InjOn (stepL (core A)) (D : Set (ℝ² × ℝ²)) := by
    intro p hp q hq he
    have h1 := stepL_spec (mem_rhombDarts.1 (Finset.mem_coe.1 hp))
    have h2 := stepL_spec (mem_rhombDarts.1 (Finset.mem_coe.1 hq))
    rw [he] at h1
    exact LeftStep.unique_pred hS ht h1 h2
  have h1 : ∑ p ∈ D, f (stepL (core A) p) = ∑ p ∈ D', f p := (Finset.sum_image hinj).symm
  have hstart : D \ D' = strips A := by
    ext p
    rw [Finset.mem_sdiff, mem_strips, hD, mem_rhombDarts, hD', Finset.mem_image]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨?_, h2⟩
      rintro ⟨q, hq⟩
      exact h3 ⟨q, mem_rhombDarts.2 ⟨p, hq⟩, LeftStep.unique hS ht (stepL_spec ⟨p, hq⟩) hq⟩
    · rintro ⟨h2, h3⟩
      refine ⟨h3, ?_⟩
      rintro ⟨q, hq, he⟩
      exact h2 ⟨q, he ▸ stepL_spec (mem_rhombDarts.1 hq)⟩
  have hend : D' \ D = (strips A).image (hopEnd (core A)) := by
    ext p
    have hm : p ∈ D' ↔ ∃ q ∈ D, stepL (core A) q = p := Finset.mem_image
    rw [Finset.mem_sdiff, hm, hD, mem_rhombDarts, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, he⟩, h3⟩
      have hstep := stepL_spec (mem_rhombDarts.1 hq)
      rw [he] at hstep
      have hs : IsStrip (core A) (revDart p) := by
        refine ⟨?_, _, hstep.rev⟩
        rintro ⟨r, hr⟩
        exact h3 ⟨_, hr.rev⟩
      refine ⟨revDart (hopEnd (core A) (revDart p)), mem_strips.2 (hs.rev), ?_⟩
      rw [hs.hopEnd_rev hS ht, revDart_revDart]
    · rintro ⟨q, hq, rfl⟩
      have hs := mem_strips.1 hq
      have hm := hs.one_le_hopLen
      have h4 : LeftStep (core A) (dart (core A) q (hopLen (core A) q - 1)) (dart (core A) q (hopLen (core A) q - 1 + 1)) :=
        leftStep_dart (by omega)
      rw [show hopLen (core A) q - 1 + 1 = hopLen (core A) q by omega, hs.dart_hopLen] at h4
      refine ⟨⟨_, mem_rhombDarts.2 ⟨_, h4⟩, LeftStep.unique hS ht (stepL_spec ⟨_, h4⟩) h4⟩, ?_⟩
      have h5 := hs.not_leftStep_last
      rwa [hs.dart_hopLen] at h5
  have hinj' : Set.InjOn (hopEnd (core A)) (strips A : Set (ℝ² × ℝ²)) := by
    intro p hp q hq he
    have hp' := mem_strips.1 (Finset.mem_coe.1 hp)
    have hq' := mem_strips.1 (Finset.mem_coe.1 hq)
    exact hopEnd_injOn hS ht hp'.mem hq'.mem hp'.1 hq'.1 he
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, ← Finset.sum_image (f := f) hinj', ← hend, ← hstart,
    Finset.sum_sdiff_sub_sum_sdiff]

/-- Twice the sum of an odd f over the sides of the rhombi. -/
theorem two_mul_sum_rhombDarts (f : ℝ² × ℝ² → ℝ) (hf : ∀ p, f (revDart p) = -f p) :
    2 * ∑ p ∈ rhombDarts (core A), f p = ∑ p ∈ strips A, (f p - f (hopEnd (core A) p)) := by
  rw [← sum_sub_step h, Finset.sum_sub_distrib]
  have h1 := sum_rhombDarts_step h f
  rw [Finset.sum_congr rfl (fun p _ => hf (stepL (core A) p)), Finset.sum_neg_distrib] at h1
  linarith

variable (hn : 3 ≤ n)
include hn

/-- **Lemma 1.15.** For a function f of directed edges that is odd under reversal, the sum over the sides of F is the sum over the
sides of the exceptional cells plus the sum over the strips of (first dart) - (last dart), each strip counted once. -/
theorem sum_edgesT_eq (f : ℝ² × ℝ² → ℝ) (hf : ∀ p, f (revDart p) = -f p) :
    ∑ p ∈ edgesT A, f p = ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, f p +
      1 / 2 * ∑ p ∈ strips A, (f p - f (hopEnd (core A) p)) := by
  rw [← sum_cells_odd h hn f hf, sum_cells_split h, sum_rhombi_sides h, ← two_mul_sum_rhombDarts h f hf]
  ring

/- ### The ends of strips -/

/-- A unit dart of the core without a rhombus on its left is a reversed side of F or a side of an exceptional cell. -/
theorem side_exc_of_not_leftStep {a b : ℝ²} (ha : a ∈ core A) (hb : b ∈ core A) (hd : dist a b = 1)
    (hno : ¬ ∃ q, LeftStep (core A) (a, b) q) : IsEdgeT A b a ∨ ∃ X ∈ excCells A, IsSide X a b := by
  by_cases hba : IsEdgeT A b a
  · exact Or.inl hba
  · right
    have hp : (a, b) ∈ innerDarts A := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, Or.inl hd, hba⟩
    obtain ⟨X, ⟨hX, hs⟩, -⟩ := exists_unique_cell h hn hp
    refine ⟨X, Finset.mem_filter.2 ⟨hX, fun h0 => hno ?_⟩, hs⟩
    exact exists_leftStep_of_side h ((mem_rhombi_iff h).2 ⟨hX, h0⟩) hs

/-- The first dart of a strip is a side of F, or its reverse is a side of an exceptional cell. -/
theorem strip_start_cases {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) :
    IsEdgeT A p.1 p.2 ∨ ∃ X ∈ excCells A, IsSide X p.2 p.1 := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp.mem
  obtain ⟨q, hq⟩ := hp.2
  refine side_exc_of_not_leftStep h hn h2 h1 (by rw [dist_comm]; exact hq.2.1) ?_
  rintro ⟨r, hr⟩
  exact hp.1 ⟨_, hr.rev⟩

/-- The last dart of a strip is a reversed side of F, or a side of an exceptional cell. -/
theorem strip_end_cases {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) :
    IsEdgeT A (hopEnd (core A) p).2 (hopEnd (core A) p).1 ∨
      ∃ X ∈ excCells A, IsSide X (hopEnd (core A) p).1 (hopEnd (core A) p).2 :=
  strip_start_cases h hn hp.rev

/-- **There are at most `6q` oriented strips.** -/
theorem card_strips_le : (strips A).card ≤ 6 * (edgesT A).card := by
  have hsub : (strips A).image revDart ⊆ (edgesT A).image revDart ∪ (excCells A).biUnion ccwSides := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rcases strip_start_cases h hn (mem_strips.1 hq) with h1 | ⟨X, hX, hs⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, mem_edgesT.2 h1, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨X, hX, mem_ccwSides.2 hs⟩)
  have hrev : Function.Injective revDart := fun p q hpq => by
    have := congrArg revDart hpq
    simpa using this
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hrev] at h1
  have h2 := Finset.card_union_le ((edgesT A).image revDart) ((excCells A).biUnion ccwSides)
  rw [Finset.card_image_of_injective _ hrev] at h2
  have h3 : ((excCells A).biUnion ccwSides).card ≤ ∑ X ∈ excCells A, X.card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun X hX => ?_)
    have hc := mem_cells.1 (Finset.mem_filter.1 hX).1
    exact (card_ccwSides hc.2.1 hc.three_le).le
  have h4 := sum_card_excCells_le h hn
  omega

end Lex

end E99Hoop.SecOne
