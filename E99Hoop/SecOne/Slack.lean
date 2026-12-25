module

public import E99Hoop.SecOne.Rhombi
public import Erdos99Lean.NF

@[expose] public section

/-!
# E99Hoop, Section 1: (1.33) and Lemma 1.27 (Lean push HSECA)

`slack₁ A = q - m_D`, `slack₂ A = m₁ + m_D - (2v - 2)`: both are ≥ 0. `sum_wt_eq`: `w_tot = q - 2 (d₁ + d₂)`.
`three_le_added_add_slack`: **Lemma 1.27**, `t + d₁ + d₂ ≥ 3` when some core point is not a corner of F. The count
`2 card S + 1 ≤ e(S) + ∂(S)` for S = the core points that aren't corners of F is `IsMinimalOptimum.sub_patch_count`
(`Erdos99Lean/NF.lean`, on the Factory's pinned locking).
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT unitPairs
  mem_unitPairs unitEdges diamEdges edgesWithin edgesLeaving edgesMeeting)

namespace E99Hoop.SecOne

/-- `d₁ = q - m_D`. -/
noncomputable def slack₁ (A : Finset ℝ²) : ℤ := ((edgesT A).card : ℤ) - (diamEdges A).card

/-- `d₂ = m₁ + m_D - (2v - 2)`. -/
noncomputable def slack₂ (A : Finset ℝ²) : ℤ := ((unitEdges A).card : ℤ) + (diamEdges A).card - (2 * (core A).card - 2)

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

theorem slack₁_nonneg : 0 ≤ slack₁ A := by
  have h3 : ((diamEdges A).card : ℤ) ≤ (edgesT A).card := by exact_mod_cast h.card_diamEdges_le_card_edgesT
  unfold slack₁
  linarith

theorem slack₂_nonneg : 0 ≤ slack₂ A := by
  have h2 : 2 * ((core A).card : ℤ) ≤ (unitEdges A).card + (diamEdges A).card + 2 := by exact_mod_cast h.rowCount_all
  unfold slack₂
  linarith

variable (hn : 3 ≤ n)
include hn

/-- (1.33): the total weight is `q - 2 (d₁ + d₂)`. -/
theorem sum_wt_eq : ∑ X ∈ cells A, wt X = (edgesT A).card - 2 * (slack₁ A + slack₂ A) := by
  rw [sum_wt h hn]
  unfold slack₁ slack₂
  ring

/-- The unit sides of F, as unordered pairs, are unit edges that don't meet the core points inside F. -/
theorem card_unit_sides_add_le :
    ((edgesT A).filter (fun p => dist p.1 p.2 = 1)).card + (edgesMeeting A (core A \ diamPoints A)).card ≤
      (unitEdges A).card := by
  have hinj : Set.InjOn (fun p : ℝ² × ℝ² => s(p.1, p.2)) (edgesT A : Set (ℝ² × ℝ²)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    have hp' := mem_edgesT.1 (Finset.mem_coe.1 hp)
    have hq' := mem_edgesT.1 (Finset.mem_coe.1 hq)
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      simp only at h1 h2 hp' hq'
      rw [h1, h2] at hp'
      exact edgeT_asymm h hn hq' hp'
  rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  have hdisj : Disjoint (((edgesT A).filter (fun p => dist p.1 p.2 = 1)).image (fun p : ℝ² × ℝ² => s(p.1, p.2)))
      (edgesMeeting A (core A \ diamPoints A)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
    have hp' := mem_edgesT.1 (Finset.mem_filter.1 hp).1
    rcases ((Erdos99Lean.mk_mem_edgesMeeting A _ a b).1 he').2 with h1 | h1
    · exact (Finset.mem_sdiff.1 h1).2 hp'.1
    · exact (Finset.mem_sdiff.1 h1).2 hp'.2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_le_card (Finset.union_subset ?_ (Finset.filter_subset _ _))
  intro e he
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
  have hp' := mem_edgesT.1 h1
  exact (Erdos99Lean.mk_mem_unitEdges A a b).2 ⟨Erdos99Lean.diamPoints_subset A hp'.1, Erdos99Lean.diamPoints_subset A hp'.2.1, h2⟩

/-- **Lemma 1.27:** `t + d₁ + d₂ ≥ 3`, when some core point is not a corner of F. -/
theorem three_le_added_add_slack (hin : (core A \ diamPoints A).Nonempty) :
    3 ≤ (numAdded A : ℤ) + slack₁ A + slack₂ A := by
  have h1 := h.1.sub_patch_count (core A \ diamPoints A) hin Finset.sdiff_subset (fun p hp => (Finset.mem_sdiff.1 hp).2)
  rw [← Erdos99Lean.card_edgesMeeting] at h1
  have h2 := card_unit_sides_add_le h hn
  have h3 : (core A \ diamPoints A).card + (edgesT A).card = (core A).card := by
    rw [Erdos99Lean.IsLexMinimalOptimum.card_edgesT_eq_card_diamPoints h]
    exact Finset.card_sdiff_add_card_eq_card (fun x hx => lex_diam_core h hx)
  have h4 := Finset.card_filter_add_card_filter_not (s := edgesT A) (fun p => dist p.1 p.2 = 1)
  have h5 : ((edgesT A).filter (fun p => dist p.1 p.2 ≠ 1)).card = numAdded A := rfl
  unfold slack₁ slack₂
  simp only [ne_eq] at h5
  omega

end Lex

end E99Hoop.SecOne
