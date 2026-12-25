module

public import E99Hoop.Corner.Statements
public import E99Hoop.Close.RingBounds

@[expose] public section

/-!
# E99Hoop, Proposition 1.31: the three counts (Lean push HCORNER, helper CELLS)

`smallSides A X`: the directed sides of the small cells; there are at most `5 w_sm - 2t` of them (`t` = the number of added sides of `F`).
The strips are followed with `hopEnd`, which is the identity on a dart without a rhombus on its left; so the sides of the cell and of `F` that carry no strip
need no case of their own.

* `Cells.end_cases`: the last dart of the run from a unit dart is a reversed side of `F`, a side of the large cell, or a side of a small cell.
* `fewSides`: `s ↦ hopEnd (s reversed)` maps the sides of the cell without a connecting strip injectively into `smallSides`.
* `innerCount` (Lemma 1.28): the reversed first darts of the inner strips and the `hopEnd e`, `e` a side of `F` whose run doesn't end on the large cell, are different
  elements of `smallSides`.
* `outsideCount` (Lemma 1.29 (c)): Euler's formula and the budget give `card (core A) - card X ≤ card 𝓡 + 2 K₀`; a rhombus lies on a connecting strip or is the only common
  rhombus of two strips that start on small cells. No metric estimate is used.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT supportFn primeEdges unitEdges)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

namespace Cells

/-- The directed sides of the small cells. -/
noncomputable def smallSides (A X : Finset ℝ²) : Finset (ℝ² × ℝ²) := (smallCells A X).biUnion ccwSides

theorem mem_smallSides {A X : Finset ℝ²} {p : ℝ² × ℝ²} : p ∈ smallSides A X ↔ ∃ Q ∈ smallCells A X, IsSide Q p.1 p.2 := by
  unfold smallSides
  simp only [Finset.mem_biUnion, mem_ccwSides]

theorem revDart_injective : Function.Injective revDart := fun p q hpq => by simpa using congrArg revDart hpq

/-- Without a rhombus on the left the run stops at once. -/
theorem hopEnd_of_not {Y : Finset ℝ²} {p : ℝ² × ℝ²} (hno : ¬ ∃ q, LeftStep Y p q) : hopEnd Y p = p :=
  iterate_stepL_stuck (k := 0) hno _ (Nat.zero_le _)

/-- A dart whose reverse has no rhombus on its left is initial. -/
theorem initial_of_not {Y : Finset ℝ²} {p : ℝ² × ℝ²} (hno : ¬ ∃ q, LeftStep Y (p.2, p.1) q) : Initial Y p := by
  rintro ⟨q, hq⟩
  exact hno ⟨_, hq.rev⟩

section Ring

variable {n : ℕ} {A X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : Ring n A X o R δ)
include h

/-- The left side of a side of the large cell is no rhombus. -/
theorem no_left_of_cell {a b : ℝ²} (hs : IsSide X a b) : ¬ ∃ q, LeftStep (core A) (a, b) q := by
  rintro ⟨q, hq⟩
  have he := IsCell.eq_of_side h.lex h.cell (isCell_of_mem_rhombi h.lex hq.1) hs (isSide_of_leftStep hq)
  have h0 := ((mem_rhombi_iff h.lex).1 hq.1).2
  rw [← he] at h0
  exact (Finset.mem_filter.1 h.mem_exc).2 h0

/-- On the outer side of a side of `F` there is no rhombus. -/
theorem no_left_of_edgeT {a b : ℝ²} (hs : IsEdgeT A a b) : ¬ ∃ q, LeftStep (core A) (b, a) q := by
  rintro ⟨q, hq⟩
  have h1 := IsCell.side_mem h.lex (isCell_of_mem_rhombi h.lex hq.1) (isSide_of_leftStep hq)
  exact (Finset.mem_filter.1 h1).2.2 hs

theorem side_core {a b : ℝ²} (hs : IsSide X a b) : a ∈ core A ∧ b ∈ core A := ⟨h.cell.1 hs.1, h.cell.1 hs.2.1⟩

theorem edgeT_core {a b : ℝ²} (hs : IsEdgeT A a b) : a ∈ core A ∧ b ∈ core A :=
  ⟨lex_diam_core h.lex hs.1, lex_diam_core h.lex hs.2.1⟩

/-- **The end of the run from a unit dart.** -/
theorem end_cases {p : ℝ² × ℝ²} (hp : p ∈ core A ×ˢ core A) (hd : dist p.1 p.2 = 1) :
    IsEdgeT A (hopEnd (core A) p).2 (hopEnd (core A) p).1 ∨ IsSide X (hopEnd (core A) p).1 (hopEnd (core A) p).2 ∨
      hopEnd (core A) p ∈ smallSides A X := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 (hopEnd_mem hp)
  have hd' : dist (hopEnd (core A) p).1 (hopEnd (core A) p).2 = 1 := by
    rw [dist_comm, dist_eq_norm, hopEnd_sub, ← dist_eq_norm, dist_comm, hd]
  rcases side_exc_of_not_leftStep h.lex h.three_le h1 h2 hd' (hopEnd_terminal hp) with h3 | ⟨Q, hQ, hs⟩
  · exact Or.inl h3
  · right
    by_cases hQX : Q = X
    · exact Or.inl (hQX ▸ hs)
    · exact Or.inr (mem_smallSides.2 ⟨Q, Finset.mem_erase.2 ⟨hQX, hQ⟩, hs⟩)

omit h in
theorem card_smallSides_le_sum : (smallSides A X).card ≤ ∑ Q ∈ smallCells A X, Q.card := by
  refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun Q hQ => ?_))
  have hc := isCell_of_small hQ
  exact card_ccwSides hc.2.1 hc.three_le

theorem card_smallSides_le : ((smallSides A X).card : ℤ) ≤ 5 * smallW A X := by
  refine le_trans ?_ h.sum_card_small_le
  exact_mod_cast card_smallSides_le_sum

/-- **The small cells have at most `5 w_sm - 2t` sides.** -/
theorem card_smallSides_le' : ((smallSides A X).card : ℤ) ≤ 5 * smallW A X - 2 * numAdded A := by
  have h1 : ((smallSides A X).card : ℤ) ≤ ∑ Q ∈ smallCells A X, (Q.card : ℤ) := by exact_mod_cast card_smallSides_le_sum
  have hsub : (edgesT A).filter (fun p => dist p.1 p.2 ≠ 1) ⊆ (smallCells A X).biUnion addedSides := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨Q, hQ, hs⟩ := h.exists_small_of_added (mem_edgesT.1 h1) h2
    exact Finset.mem_biUnion.2 ⟨Q, hQ, mem_addedSides.2 ⟨hs, h2⟩⟩
  have h2 : (numAdded A : ℤ) ≤ ∑ Q ∈ smallCells A X, ((addedSides Q).card : ℤ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h3 : ∑ Q ∈ smallCells A X, (Q.card : ℤ) =
      smallW A X + 4 * (smallCells A X).card - 2 * ∑ Q ∈ smallCells A X, ((addedSides Q).card : ℤ) := by
    have e : ∀ Q ∈ smallCells A X, (Q.card : ℤ) = wt Q + 4 - 2 * ((addedSides Q).card : ℤ) := fun Q _ => by
      unfold wt
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    unfold smallW
    ring
  have h4 := h.card_smallCells_le
  linarith

/- ### The sides of the large cell -/

theorem rev_side_mem {s : ℝ² × ℝ²} (hs : IsSide X s.1 s.2) : revDart s ∈ core A ×ˢ core A :=
  Finset.mem_product.2 ⟨(side_core h hs).2, (side_core h hs).1⟩

theorem rev_side_initial {s : ℝ² × ℝ²} (hs : IsSide X s.1 s.2) : Initial (core A) (revDart s) :=
  initial_of_not (no_left_of_cell h hs)

/-- A side of the large cell without a connecting strip leads to a side of a small cell. -/
theorem hopEnd_of_not_conn {s : ℝ² × ℝ²} (hs : IsSide X s.1 s.2) (hc : ¬ IsConn A X (s.2, s.1)) :
    hopEnd (core A) (revDart s) ∈ smallSides A X := by
  have hd : dist (revDart s).1 (revDart s).2 = 1 := by
    rw [dist_comm]
    exact h.unit hs
  by_cases hl : ∃ q, LeftStep (core A) (revDart s) q
  · have hp : IsStrip (core A) (revDart s) := ⟨rev_side_initial h hs, hl⟩
    rcases end_cases h (rev_side_mem h hs) hd with h1 | h1 | h1
    · exact absurd ⟨hp, hs, h1⟩ hc
    · exact absurd h1 (h.cell_end hp hs)
    · exact h1
  · have h0 := end_cases h (rev_side_mem h hs) hd
    rw [hopEnd_of_not hl] at h0 ⊢
    rcases h0 with h1 | h1 | h1
    · exact absurd h1.1 (h.disj _ hs.1)
    · exact absurd h1 (Erdos99Lean.not_isSide_both h.cell.2.1 h.cell.three_le hs)
    · exact h1

/- ### The sides of F -/

theorem edge_mem {e : ℝ² × ℝ²} (he : IsEdgeT A e.1 e.2) : e ∈ core A ×ˢ core A :=
  Finset.mem_product.2 (edgeT_core h he)

theorem edge_initial {e : ℝ² × ℝ²} (he : IsEdgeT A e.1 e.2) : Initial (core A) e := initial_of_not (no_left_of_edgeT h he)

/-- The run from a side of `F` ends on a side of the large cell or of a small cell. -/
theorem hopEnd_of_edge {e : ℝ² × ℝ²} (he : IsEdgeT A e.1 e.2) :
    IsSide X (hopEnd (core A) e).1 (hopEnd (core A) e).2 ∨ hopEnd (core A) e ∈ smallSides A X := by
  by_cases hl : ∃ q, LeftStep (core A) e q
  · obtain ⟨q, hq⟩ := id hl
    rcases end_cases h (edge_mem h he) hq.2.1 with h1 | h1
    · exact absurd h1 (h.rim_end ⟨edge_initial h he, hl⟩ he)
    · exact h1
  · rw [hopEnd_of_not hl]
    by_cases hd : dist e.1 e.2 = 1
    · have h0 := end_cases h (edge_mem h he) hd
      rw [hopEnd_of_not hl] at h0
      exact h0.resolve_left (edgeT_asymm h.lex h.three_le he)
    · obtain ⟨Q, hQ, hs⟩ := h.exists_small_of_added he hd
      exact Or.inr (mem_smallSides.2 ⟨Q, hQ, hs⟩)

/-- The sides of `F` whose run ends off the large cell. -/
noncomputable def _root_.E99Hoop.Corner.Cells.offSides (A X : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (edgesT A).filter (fun e => ¬ IsSide X (hopEnd (core A) e).1 (hopEnd (core A) e).2)

theorem hopEnd_edge_injOn : Set.InjOn (hopEnd (core A)) (edgesT A : Set (ℝ² × ℝ²)) := by
  intro e he e' he' hh
  have h1 := mem_edgesT.1 (Finset.mem_coe.1 he)
  have h2 := mem_edgesT.1 (Finset.mem_coe.1 he')
  exact hopEnd_injOn (lex_sepCore h.lex) (lex_triCore h.lex) (edge_mem h h1) (edge_mem h h2) (edge_initial h h1) (edge_initial h h2) hh

/-- At least `q - p` sides of `F` are off the large cell. -/
theorem card_offSides_ge : (edgesT A).card ≤ X.card + (offSides A X).card := by
  have h1 : ((edgesT A).filter (fun e => IsSide X (hopEnd (core A) e).1 (hopEnd (core A) e).2)).card ≤ (ccwSides X).card := by
    refine Finset.card_le_card_of_injOn (hopEnd (core A)) (fun e he => ?_) ((hopEnd_edge_injOn h).mono ?_)
    · exact Finset.mem_coe.2 (mem_ccwSides.2 (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2)
    · exact Finset.coe_subset.2 (Finset.filter_subset _ _)
  rw [card_ccwSides h.cell.2.1 h.cell.three_le] at h1
  have h2 : ((edgesT A).filter (fun e => IsSide X (hopEnd (core A) e).1 (hopEnd (core A) e).2)).card + (offSides A X).card = (edgesT A).card :=
    Finset.card_filter_add_card_filter_not _
  omega

/-- **The ends of the inner strips and of the runs from `F` are different sides of small cells.** -/
theorem card_inner_add_off_le : (innerStrips A X).card + (offSides A X).card ≤ (smallSides A X).card := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hoff : ∀ e ∈ offSides A X, IsEdgeT A e.1 e.2 := fun e he => mem_edgesT.1 (Finset.mem_filter.1 he).1
  have hsub : (innerStrips A X).image revDart ∪ (offSides A X).image (hopEnd (core A)) ⊆ smallSides A X := by
    refine Finset.union_subset ?_ ?_
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h1, h2⟩ := mem_innerStrips.1 hq
      rcases strip_start_cases h.lex h.three_le h1 with h3 | ⟨Q, hQ, hs⟩
      · exact absurd (Or.inl (Or.inl h3)) h2
      · refine mem_smallSides.2 ⟨Q, Finset.mem_erase.2 ⟨?_, hQ⟩, hs⟩
        rintro rfl
        exact h2 (Or.inl (Or.inr hs))
    · intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      exact (hopEnd_of_edge h (hoff e he)).resolve_left (Finset.mem_filter.1 he).2
  have hdisj : Disjoint ((innerStrips A X).image revDart) ((offSides A X).image (hopEnd (core A))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨e, he, hee⟩ := Finset.mem_image.1 hp'
    obtain ⟨h1, h2⟩ := mem_innerStrips.1 hq
    have he' := hoff e he
    have hqe : q = revDart (hopEnd (core A) e) := by rw [hee, revDart_revDart]
    by_cases hl : ∃ q, LeftStep (core A) e q
    · have hs : IsStrip (core A) e := ⟨edge_initial h he', hl⟩
      apply h2
      right
      left
      rw [hqe, hs.hopEnd_rev hS ht]
      exact he'
    · rw [hopEnd_of_not hl] at hqe
      subst hqe
      exact no_left_of_edgeT h he' h1.2
  have h1 := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ revDart_injective,
    Finset.card_image_of_injOn ((hopEnd_edge_injOn h).mono (Finset.coe_subset.2 (show offSides A X ⊆ edgesT A from Finset.filter_subset _ _)))] at h1

/- ### The rhombi -/

/-- The strips that start on a small cell. -/
noncomputable def _root_.E99Hoop.Corner.Cells.looseStrips (A X : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (strips A).filter (fun p => revDart p ∈ smallSides A X)

theorem card_loose_le : ((looseStrips A X).card : ℤ) ≤ 5 * smallW A X := by
  refine le_trans ?_ (card_smallSides_le h)
  have h1 : (looseStrips A X).card ≤ (smallSides A X).card :=
    Finset.card_le_card_of_injOn revDart (fun p hp => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2) revDart_injective.injOn
  exact_mod_cast h1

/-- **Every track belongs to a connecting strip or to a strip that starts on a small cell.** -/
theorem track_cases {T : Finset (Sym2 ℝ²)} (hT : T ∈ Erdos99.tracks (core A)) :
    ∃ p, IsStrip (core A) p ∧ stripEdges (core A) p = T ∧ (IsConn A X p ∨ p ∈ looseStrips A X) := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨p, hp, -, hiff⟩ := exists_strip_of_mem_tracks hS ht hT
  have hpT := ((hiff p).2 (Or.inl rfl)).2
  have hr := hp.rev
  have hrT : stripEdges (core A) (revDart (hopEnd (core A) p)) = T := by rw [hp.stripEdges_rev hS ht, hpT]
  have start : ∀ {q : ℝ² × ℝ²}, IsStrip (core A) q → IsEdgeT A q.1 q.2 ∨ IsSide X q.2 q.1 ∨ q ∈ looseStrips A X := by
    intro q hq
    rcases strip_start_cases h.lex h.three_le hq with h1 | ⟨Q, hQ, hs⟩
    · exact Or.inl h1
    · right
      by_cases hQX : Q = X
      · exact Or.inl (hQX ▸ hs)
      · exact Or.inr (Finset.mem_filter.2 ⟨mem_strips.2 hq, mem_smallSides.2 ⟨Q, Finset.mem_erase.2 ⟨hQX, hQ⟩, hs⟩⟩)
  rcases start hp with h1 | h1 | h1
  · rcases start hr with h2 | h2 | h2
    · exact absurd h2 (h.rim_end hp h1)
    · refine ⟨_, hr, hrT, Or.inl ⟨hr, h2, ?_⟩⟩
      rw [hp.hopEnd_rev hS ht]
      exact h1
    · exact ⟨_, hr, hrT, Or.inr h2⟩
  · rcases start hr with h2 | h2 | h2
    · exact ⟨p, hp, hpT, Or.inl ⟨hp, h1, h2⟩⟩
    · exact absurd h2 (h.cell_end hp h1)
    · exact ⟨_, hr, hrT, Or.inr h2⟩
  · exact ⟨p, hp, hpT, Or.inr h1⟩

/-- **The rhombi against the connecting strips.** -/
theorem card_rhombi_le_conn : (Erdos99.rhombi (core A)).card ≤
    ∑ s ∈ (ccwSides X).filter (fun s => IsConn A X (s.2, s.1)), hopLen (core A) (s.2, s.1) + (looseStrips A X).card ^ 2 := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  set 𝓡 := Erdos99.rhombi (core A) with h𝓡
  set C := (ccwSides X).filter (fun s => IsConn A X (s.2, s.1)) with hC
  set L := looseStrips A X with hL
  set S1 := C.biUnion (fun s => 𝓡.filter (Erdos99.Crosses (stripEdges (core A) (s.2, s.1)))) with hS1
  set S2 := ((L ×ˢ L).filter (fun x => stripEdges (core A) x.1 ≠ stripEdges (core A) x.2)).biUnion (fun x =>
    𝓡.filter (fun Q => Erdos99.Crosses (stripEdges (core A) x.1) Q ∧ Erdos99.Crosses (stripEdges (core A) x.2) Q)) with hS2
  have hconn : ∀ {p : ℝ² × ℝ²} {Q : Finset ℝ²}, Q ∈ 𝓡 → IsConn A X p → Erdos99.Crosses (stripEdges (core A) p) Q → Q ∈ S1 := by
    intro p Q hQ hp hc
    exact Finset.mem_biUnion.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨mem_ccwSides.2 hp.2.1, hp⟩, Finset.mem_filter.2 ⟨hQ, hc⟩⟩
  have hsub : 𝓡 ⊆ S1 ∪ S2 := by
    intro Q hQ
    obtain ⟨T, hT, T', hT', hne, hiff⟩ := Erdos99.rhombus_two_tracks_of_separated hS ht hQ
    have hc := (hiff T hT).2 (Or.inl rfl)
    have hc' := (hiff T' hT').2 (Or.inr rfl)
    obtain ⟨p, -, rfl, h1⟩ := track_cases h hT
    obtain ⟨p', -, rfl, h2⟩ := track_cases h hT'
    rcases h1 with h1 | h1
    · exact Finset.mem_union_left _ (hconn hQ h1 hc)
    rcases h2 with h2 | h2
    · exact Finset.mem_union_left _ (hconn hQ h2 hc')
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(p, p'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, hne⟩,
        Finset.mem_filter.2 ⟨hQ, hc, hc'⟩⟩)
  have c1 : S1.card ≤ ∑ s ∈ C, hopLen (core A) (s.2, s.1) := by
    refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun s hs => ?_))
    have hp := (Finset.mem_filter.1 hs).2.1
    have h1 := hp.trackLength_trackOf hS ht
    rw [← hp.stripEdges_eq hS ht] at h1
    exact h1
  have c2 : S2.card ≤ L.card ^ 2 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun x hx => ?_).trans ?_
    · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx1
      have h1' := mem_strips.1 (Finset.mem_filter.1 h1).1
      have h2' := mem_strips.1 (Finset.mem_filter.1 h2).1
      exact Erdos99.tracks_cross_at_most_once_of_separated hS ht (h1'.stripEdges_mem hS ht) (h2'.stripEdges_mem hS ht) hx2
    · rw [mul_one, sq, ← Finset.card_product]
      exact Finset.card_le_card (Finset.filter_subset _ _)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2))

/-- **Euler's formula with the budget:** `2 (v - p) = 2 card 𝓡 + 2 f + (q - p) + w_sm - 2t`. -/
theorem card_core_eq : 2 * (((core A).card : ℤ) - X.card) = 2 * (Erdos99.rhombi (core A)).card + 2 * (smallCells A X).card +
    ((edgesT A).card - X.card) + smallW A X - 2 * numAdded A := by
  have h1 : ((cells A).card : ℤ) + (core A).card = (primeEdges A).card + 1 := by exact_mod_cast card_cells h.lex
  have h2 : ((primeEdges A).card : ℤ) = (unitEdges A).card + numAdded A := by exact_mod_cast card_primeEdges h.lex h.three_le
  have h3 := sum_wt h.lex h.three_le
  have h4 := h.smallW_add
  rw [sum_wt_exc h.lex] at h4
  have h5 : (cells A).card = (Erdos99.rhombi (core A)).card + (excCells A).card := by
    have := sum_cells_split h.lex (fun _ => 1)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using this
  have h6 : (smallCells A X).card + 1 = (excCells A).card := Finset.card_erase_add_one h.mem_exc
  have h5' : ((cells A).card : ℤ) = (Erdos99.rhombi (core A)).card + ((smallCells A X).card + 1) := by exact_mod_cast h5.trans (by rw [h6])
  linarith

/-- The points of `A` outside the closed large cell are core points beside its corners, or free. -/
theorem card_outside_le : (A.filter (fun x => x ∉ convexHull ℝ (X : Set ℝ²))).card ≤ ((core A).card - X.card) + (freeOut A X).card := by
  have hsub : A.filter (fun x => x ∉ convexHull ℝ (X : Set ℝ²)) ⊆ (core A \ X) ∪ freeOut A X := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    by_cases hc : x ∈ core A
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hc, fun hxX => h2 (subset_convexHull ℝ _ (Finset.mem_coe.2 hxX))⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, hc, h2⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rwa [Finset.card_sdiff_of_subset h.cell.1] at h1

end Ring

end Cells

open Cells

/-- **All but `5 w_sm` sides of the cell have a connecting strip.** -/
theorem fewSides : FewSides := by
  intro n A X o R δ h
  refine le_trans ?_ (card_smallSides_le h)
  have h1 : ((ccwSides X).filter (fun s => ¬ IsConn A X (s.2, s.1))).card ≤ (smallSides A X).card := by
    refine Finset.card_le_card_of_injOn (fun s => hopEnd (core A) (revDart s)) (fun s hs => ?_) (fun s hs s' hs' he => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
      exact Finset.mem_coe.2 (hopEnd_of_not_conn h (mem_ccwSides.1 h1) h2)
    · have h1 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).1
      have h2 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hs')).1
      exact revDart_injective (hopEnd_injOn (lex_sepCore h.lex) (lex_triCore h.lex) (rev_side_mem h h1) (rev_side_mem h h2)
        (rev_side_initial h h1) (rev_side_initial h h2) he)
  exact_mod_cast h1

/-- **Lemma 1.28.** -/
theorem innerCount : InnerCount := by
  intro n A X o R δ h
  have h1 : ((innerStrips A X).card : ℤ) + (offSides A X).card ≤ (smallSides A X).card := by exact_mod_cast card_inner_add_off_le h
  have h2 : ((edgesT A).card : ℤ) ≤ X.card + (offSides A X).card := by exact_mod_cast card_offSides_ge h
  have h3 := card_smallSides_le' h
  have h4 := h.smallW_eq
  have hne : (core A \ diamPoints A).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by have := h.cell.three_le; omega : 0 < X.card)
    exact ⟨x, Finset.mem_sdiff.2 ⟨h.cell.1 hx, h.disj x hx⟩⟩
  have h5 := three_le_added_add_slack h.lex h.three_le hne
  have h6 := slack₁_nonneg h.lex
  have h7 := slack₂_nonneg h.lex
  linarith

/-- **Lemma 1.29 (c)**, exact, with `K₁ = 2 K₀ + 2050 K₀²`. -/
theorem outsideCount : OutsideCount := by
  intro K₀
  refine ⟨2 * K₀ + 2050 * K₀ ^ 2, fun n A X o R δ h hw hq _ _ => ?_⟩
  have h1 := card_outside_le h
  have h2 := card_core_eq h
  have h3 := card_rhombi_le_conn h
  have h4 := card_loose_le h
  have h5 := h.card_smallCells_le
  have h6 := h.card_free_le
  have hw0 := h.smallW_nonneg
  have h7 : (looseStrips A X).card ≤ 5 * K₀ := by
    have : ((looseStrips A X).card : ℤ) ≤ 5 * K₀ := by linarith
    exact_mod_cast this
  have h8 : (looseStrips A X).card ^ 2 ≤ 25 * K₀ ^ 2 := by
    have := Nat.pow_le_pow_left h7 2
    linarith [this, mul_pow 5 K₀ 2]
  have h9 : (freeOut A X).card ≤ 2025 * K₀ ^ 2 := by
    have e1 : (0 : ℝ) ≤ smallW A X := by exact_mod_cast hw0
    have e2 : (smallW A X : ℝ) ≤ K₀ := by exact_mod_cast hw
    have e3 := pow_le_pow_left₀ e1 e2 2
    have e4 : ((freeOut A X).card : ℝ) ≤ 2025 * (K₀ : ℝ) ^ 2 := by linarith
    exact_mod_cast e4
  have h10 : (core A).card - X.card ≤ (Erdos99.rhombi (core A)).card + 2 * K₀ := by
    have : ((core A).card : ℤ) - X.card ≤ (Erdos99.rhombi (core A)).card + 2 * K₀ := by
      have := Int.natCast_nonneg (numAdded A)
      linarith
    omega
  linarith

end E99Hoop.Corner
