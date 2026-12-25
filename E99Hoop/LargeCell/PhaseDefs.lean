module

public import E99Hoop.LargeCell.PhaseOn

@[expose] public section

/-!
# E99Hoop, Section 1: rhombi of the sequence, by place and by phase (Lean push HLARGE, piece PHASE)
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsLexMinimalOptimum core edgesT)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

variable (S : LexSeq)

namespace LexSeq

/-- The rhombi of the core. -/
def rh (k : ℕ) : Finset (Finset ℝ²) := Erdos99.rhombi (core (S.A k))

/-- All corners of `Q`, scaled, are within `δ` of `x`. -/
def phIn (k : ℕ) (x : ℝ²) (δ : ℝ) (Q : Finset ℝ²) : Prop := ∀ v ∈ Q, ‖v - S.o k - S.R k • x‖ ≤ δ * S.R k

/-- `Q` lies on a strip with a phase farther than `η` from `p`. -/
def phFar (k : ℕ) (p : ℂ) (η : ℝ) (Q : Finset ℝ²) : Prop := ∃ s ∈ S.st k, phOn (core (S.A k)) s Q ∧ η < ‖phDir s - p‖

/-- `Q` lies on a strip with a phase within `η` of `p`. -/
def phNear (k : ℕ) (p : ℂ) (η : ℝ) (Q : Finset ℝ²) : Prop := ∃ s ∈ S.st k, phOn (core (S.A k)) s Q ∧ ‖phDir s - p‖ ≤ η

end LexSeq

theorem ph_area_bounds (k : ℕ) {Q : Finset ℝ²} (hQ : Q ∈ S.rh k) : √3 / 2 < rhombusArea Q ∧ rhombusArea Q ≤ 1 :=
  rhombusArea_bounds (lex_sep (S.lex k)) (S.lex k).1.2.1 hQ

theorem ph_exists_on_st (k : ℕ) {Q : Finset ℝ²} (hQ : Q ∈ S.rh k) : ∃ s ∈ S.st k, phOn (core (S.A k)) s Q := by
  obtain ⟨s, h1, h2⟩ := ph_exists_on (S.lex k) hQ
  exact ⟨s, mem_strips.2 h1, h2⟩

/-- Two corners of a rhombus of a strip are at distance at most 2. -/
theorem ph_diam (k : ℕ) {Q : Finset ℝ²} (hQ : Q ∈ S.rh k) {v w : ℝ²} (hv : v ∈ Q) (hw : w ∈ Q) : ‖v - w‖ ≤ 2 := by
  obtain ⟨s, -, h2⟩ := ph_exists_on (S.lex k) hQ
  obtain ⟨t, -, -, -, h3, h4, a, e⟩ := phOn_other (lex_sepCore (S.lex k)) (lex_triCore (S.lex k)) h2
  have key : ∀ x ∈ Q, ‖x - (a + (1 / 2 : ℝ) • (edir s + edir t))‖ ≤ 1 := by
    intro x hx
    rw [e] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have n1 : ‖(1 / 2 : ℝ) • edir s‖ = 1 / 2 := by rw [norm_smul, h3]; norm_num
    have n2 : ‖(1 / 2 : ℝ) • edir t‖ = 1 / 2 := by rw [norm_smul, h4]; norm_num
    have n3 := norm_add_le ((1 / 2 : ℝ) • edir s) ((1 / 2 : ℝ) • edir t)
    have n4 := norm_sub_le ((1 / 2 : ℝ) • edir s) ((1 / 2 : ℝ) • edir t)
    rcases hx with rfl | rfl | rfl | rfl
    · rw [show x - (x + (1 / 2 : ℝ) • (edir s + edir t)) = -((1 / 2 : ℝ) • edir s + (1 / 2 : ℝ) • edir t) by module, norm_neg]
      linarith
    · rw [show a + edir s - (a + (1 / 2 : ℝ) • (edir s + edir t)) = (1 / 2 : ℝ) • edir s - (1 / 2 : ℝ) • edir t by module]
      linarith
    · rw [show a + edir t - (a + (1 / 2 : ℝ) • (edir s + edir t)) = -((1 / 2 : ℝ) • edir s - (1 / 2 : ℝ) • edir t) by module, norm_neg]
      linarith
    · rw [show a + edir s + edir t - (a + (1 / 2 : ℝ) • (edir s + edir t)) = (1 / 2 : ℝ) • edir s + (1 / 2 : ℝ) • edir t by module]
      linarith
  have h5 := norm_sub_le_norm_sub_add_norm_sub v (a + (1 / 2 : ℝ) • (edir s + edir t)) w
  have h6 := key v hv
  have h7 := key w hw
  rw [norm_sub_rev] at h7
  linarith

end

end E99Hoop.LargeC
