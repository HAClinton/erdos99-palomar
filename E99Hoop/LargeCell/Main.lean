module

public import E99Hoop.LargeCell.CaseA
public import E99Hoop.LargeCell.Phase
public import E99Hoop.LargeCell.EqOne
public import E99Hoop.LargeCell.EqTwo
public import E99Hoop.LargeCell.Profile
public import E99Hoop.LargeCell.Span
public import E99Hoop.LargeCell.NoThree

@[expose] public section

/-!
# E99Hoop, Section 1: `OneLargeCell` (Lean push HLARGE)

**`oneLargeCell : OneLargeCell`** (`Interfaces/SectionOne.lean`): for every κ > 0 and all large n, a lex-minimal optimum A of n points has a cell that
contains the disk of radius `(1 - κ) D/2` about a point o, A lies in the disk of radius `(1 + κ) D/2` about o, and F has at most `κ D` more sides
than this cell. This is case (A) of Lemma 1.18 of the text with Proposition 1.19 (case (B) does not occur: `not_smallCells`).

Rows proposed (the registry holds the reviewed verdict): `LFINI:CELL`; on the way `LFINI:PHASE` (`exists_phase`), `LFINI:CIRCLE` (`eqOne`, `eqTwo`, `hasProfile`).

The proof is by contradiction, along a sequence of optima and an ultrafilter; F1 (`E99Hoop.SecOne.sat_step`) is used for each ε with the ultrafilter
limit in n taken first. The proof of the text is the outside draft's (erdos99.tex), credited; the strips and the clustering of their
directions are the Factory's (factory-ahmet-demirbas/erdos99-reduction, Apache-2.0: `track_clustering`, `exists_sparse_shell`, `crossingGraph_cliqueFree_of_separated`).
Different from the text: no measures; the strips are not cut at a circle; the three crossing strips come from the ranks of the strips on a
level line (`spans`), so the "exact cancellation" of 1.6.3 is a count between two levels.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsLexMinimalOptimum)

namespace E99Hoop.LargeC

theorem IsPhase.shift {S : LexSeq} {ω : ℝ} (h : IsPhase S ω) (j : ℤ) : IsPhase S (ω + j * (Real.pi / 3)) := by
  intro θ hθ c hc ε hε
  filter_upwards [h θ hθ c hc ε hε] with k hk
  refine le_trans ?_ hk
  exact_mod_cast Finset.card_le_card (fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨h1, h2, fun m => ?_⟩
    have := h3 (m - j)
    rwa [show ω + j * (Real.pi / 3) + ((m - j : ℤ) : ℝ) * (Real.pi / 3) = ω + m * (Real.pi / 3) by push_cast; ring] at this)

variable (S : LexSeq)

/-- **Proposition 1.19:** case (B) of Lemma 1.18, all exceptional cells small, is impossible. -/
theorem not_smallCells : ¬ SmallCells S := by
  intro hS
  have hF := shortSides S
  obtain ⟨ω, hω⟩ := exists_phase S hF hS
  have hprof : ∀ ω, IsPhase S ω → HasProfile S ω := fun ω h =>
    hasProfile S (fun a b hab hb => eqOne S hF hS h hab hb) (fun a b s₀ s₁ s₂ hab hb h0 h1 h2 hs => eqTwo S h hab hb h0 h1 h2 hs)
  have hsp : ∀ ω, IsPhase S ω → Spans S ω := fun ω h => spans S (hprof ω h) (hprof _ (by
    have := h.shift 3
    rwa [show ω + ((3 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi by push_cast; ring] at this))
  refine no_three S (hsp ω hω) (hsp _ ?_) (hsp _ ?_)
  · have := hω.shift 2
    rwa [show ω + ((2 : ℤ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 by push_cast; ring] at this
  · have := hω.shift (-2)
    rwa [show ω + ((-2 : ℤ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 by push_cast; ring] at this

end E99Hoop.LargeC

namespace E99Hoop

open LargeC

/-- **I3: one large cell** (Lemma 1.18 with Proposition 1.19). -/
theorem oneLargeCell : OneLargeCell := by
  intro κ hκ
  by_contra hno
  push Not at hno
  choose n hn A hA hP using fun N : ℕ => hno (max N 3)
  let S : LexSeq := ⟨n, A, hA, fun k => (le_max_right _ _).trans (hn k),
    tendsto_atTop_mono (fun k => (le_max_left k 3).trans (hn k)) tendsto_id⟩
  rcases large_or_small S (shortSides S) hκ with h | h
  · obtain ⟨k, P, hk⟩ := h.exists
    exact hP k _ P hk
  · exact not_smallCells S h

/-- What is left of Section 1 once the large cell is there. -/
theorem section1_of_two (h2 : CommonCorner) (h3 : HoopOfCommonCorner) : Section1 := section1_of_parts oneLargeCell h2 h3

end E99Hoop
