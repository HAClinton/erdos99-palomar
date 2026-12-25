module

public import E99Hoop.Close.Main
public import E99Hoop.SecOne.StripSum

@[expose] public section

/-!
# E99Hoop, Section 1.7, the setting: the ring between the large cell and F (Lean push HCLOSE)

`Ring n A X o R δ`: `A` is a lex-minimal optimum, `X` is a cell with the numbers `Round A X o R δ`, and no corner of `X` is a corner of `F`.
(With a common corner `A` is a bare hoop: `isBareHoop_of_common`; so this is the only case that is left, step S12 of the plan.)

* `Ring.unit`: all sides of the cell are unit sides, so it is no pocket and the text's body `P⁺` is not needed; `Ring.wt_cell`: its weight is `card X - 4`.
* `Ring.le_dist`: every core point is at distance at least `R - δ` from `o`; `Ring.nearF`: `F` is nearly round with the same numbers.
* `smallCells A X`, `smallW A X`: the other exceptional cells and their total weight; `Ring.smallW_le` (1.28): `w_sm ≤ q - p + 4`;
  `Ring.sum_card_small_le`: they have at most `5 w_sm` sides.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT)

namespace E99Hoop.Close

open E99Hoop.SecOne

/-- The setting of Section 1.7. -/
structure Ring (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ) : Prop where
  lex : IsLexMinimalOptimum n A
  cell : IsCell A X
  round : Round A X o R δ
  disj : ∀ z ∈ X, z ∉ diamPoints A

/-- The exceptional cells other than the large one. -/
noncomputable def smallCells (A X : Finset ℝ²) : Finset (Finset ℝ²) := (excCells A).erase X

/-- The total weight of the small cells, `w_sm`. -/
noncomputable def smallW (A X : Finset ℝ²) : ℤ := ∑ Q ∈ smallCells A X, wt Q

namespace Ring

variable {n : ℕ} {A X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : Ring n A X o R δ)
include h

theorem three_le : 3 ≤ n := by
  have h1 := h.cell.three_le.trans (Finset.card_le_card (h.cell.1.trans (Erdos99Lean.core_subset A)))
  rwa [h.lex.1.1.1] at h1

theorem nearX : NearRound X o R δ := nearRound_cell h.cell h.round

theorem R_pos : 0 < R := by linarith [h.round.big]

/-- Every core point is outside the inner disk. -/
theorem le_dist {y : ℝ²} (hy : y ∈ core A) : R - δ ≤ dist y o := by
  by_contra hlt
  push Not at hlt
  have h1 := mem_of_mem_hull h.lex h.cell hy (h.round.inner (Metric.mem_closedBall.2 hlt.le))
  exact absurd (h.nearX.le_dist_corner h1) (not_le.2 hlt)

theorem dist_le {y : ℝ²} (hy : y ∈ core A) : dist y o ≤ R + δ := h.round.outer y (Erdos99Lean.core_subset A hy)

theorem nearF : NearRound (diamPoints A) o R δ := by
  refine h.round.nearRound (inConvexPosition_diamPoints h.lex) (three_le_diam h.lex h.three_le) (Erdos99Lean.diamPoints_subset A) ?_
  rw [← h.lex.isNormalForm.convexHull_core_eq (lex_diam_core h.lex)]
  exact convexHull_mono (Finset.coe_subset.2 h.cell.1)

/-- All sides of the large cell are unit sides: the ends of an added side are corners of F. -/
theorem unit {a b : ℝ²} (hs : IsSide X a b) : dist a b = 1 := by
  by_contra hd
  exact h.disj a hs.1 (IsCell.added_edgeT h.lex h.cell hs hd).1.1

theorem addedSides_eq : addedSides X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨h1, h2⟩ := mem_addedSides.1 hp
  exact h2 (h.unit h1)

theorem wt_cell : wt X = (X.card : ℤ) - 4 := by
  unfold wt
  rw [h.addedSides_eq, Finset.card_empty]
  simp

/-- The large cell has at least `6R` corners. -/
theorem card_ge : 6 * R ≤ X.card := by
  have h1 := (abs_le.1 (h.nearX.abs_card_sub_le (fun a b hs => h.unit hs))).1
  have h2 := Real.pi_gt_d2
  have h3 := Real.pi_lt_d2
  have h4 := mul_le_mul_of_nonneg_left h.round.small (show 0 ≤ Real.pi by linarith)
  have h5 := h.R_pos
  have h6 := h.round.nonneg
  nlinarith

theorem mem_exc : X ∈ excCells A := by
  refine Finset.mem_filter.2 ⟨mem_cells.2 h.cell, ?_⟩
  rw [h.wt_cell]
  have h1 := h.card_ge
  have h2 := h.round.big
  have h3 : (4 : ℝ) < X.card := by linarith
  have h4 : 4 < X.card := by exact_mod_cast h3
  omega

theorem smallW_add : smallW A X + ((X.card : ℤ) - 4) = ∑ Q ∈ excCells A, wt Q := by
  rw [← h.wt_cell]
  exact Finset.sum_erase_add _ _ h.mem_exc

/-- (1.28): `w_sm ≤ q - p + 4`. -/
theorem smallW_le : smallW A X ≤ (edgesT A).card - X.card + 4 := by
  have h1 := h.smallW_add
  rw [sum_wt_exc h.lex] at h1
  have h2 := (sum_wt_le h.lex h.three_le).2
  linarith

theorem smallW_nonneg : 0 ≤ smallW A X :=
  Finset.sum_nonneg fun _ hQ => (one_le_wt h.lex (Finset.mem_of_mem_erase hQ)).trans' zero_le_one

theorem card_small_le {Q : Finset ℝ²} (hQ : Q ∈ smallCells A X) : (Q.card : ℤ) ≤ 5 * wt Q := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_of_mem_erase hQ)
  exact card_le_five_wt h.lex (mem_cells.1 h1) h2

/-- The small cells have at most `5 w_sm` sides. -/
theorem sum_card_small_le : ((∑ Q ∈ smallCells A X, Q.card : ℕ) : ℤ) ≤ 5 * smallW A X := by
  rw [smallW, Finset.mul_sum]
  push_cast
  exact Finset.sum_le_sum fun Q hQ => h.card_small_le hQ

/-- There are at most `w_sm` small cells. -/
theorem card_smallCells_le : ((smallCells A X).card : ℤ) ≤ smallW A X := by
  rw [Finset.card_eq_sum_ones, smallW]
  push_cast
  exact Finset.sum_le_sum fun Q hQ => one_le_wt h.lex (Finset.mem_of_mem_erase hQ)

end Ring

end E99Hoop.Close
