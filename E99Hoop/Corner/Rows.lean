module

public import E99Hoop.Corner.Statements

@[expose] public section

/-!
# E99Hoop, Section 1.9: the rows of new points over one block (Lean push HCORNER)

Coordinates `(ξ, y)` in the frame of the first side of a block of `B` sides, `h = √3/2`.

* `plainRows B r ρ`: `r` rows at the heights `h + ρ, 2 (h + ρ), …`, at the half integers and the integers in turn: `r (B - 6)` points.
* `lastRow B r ρ τ`: one more row above `r` plain ones, spaced by `√(1 - τ²)` with the heights alternating by `τ`: at least `(B - 6)(1 + τ²/2)` points.
* `plain_pattern`, `top_pattern`: both are patterns in the sense of `Pattern`.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace E99Hoop.Corner

open E99Hoop.SecOne

noncomputable section

namespace Rows

/-- The place number `k` of row number `s`. -/
def rowX (s k : ℕ) : ℝ := 3 + k + (if s % 2 = 0 then 1 / 2 else 0)

def plainPt (ρ : ℝ) (a : ℕ × ℕ) : ℝ × ℝ := (rowX a.1 a.2, ((a.1 : ℝ) + 1) * (√3 / 2 + ρ))

/-- `r` rows of `B - 6` points. -/
def plainRows (B r : ℕ) (ρ : ℝ) : Finset (ℝ × ℝ) := (Finset.range r ×ˢ Finset.range (B - 6)).image (plainPt ρ)

def lastPt (r : ℕ) (ρ τ : ℝ) (k : ℕ) : ℝ × ℝ := (3 + k * √(1 - τ ^ 2), r * (√3 / 2 + ρ) + 1 + ρ + (if k % 2 = 0 then 0 else τ))

/-- The zigzag row above `r` plain rows. -/
def lastRow (B r : ℕ) (ρ τ : ℝ) : Finset (ℝ × ℝ) := (Finset.range (⌊((B : ℝ) - 6) / √(1 - τ ^ 2)⌋₊ + 1)).image (lastPt r ρ τ)

theorem h_facts : (0.86602 : ℝ) < √3 / 2 ∧ √3 / 2 < 0.86603 ∧ (√3 / 2) * (√3 / 2) = 3 / 4 := ⟨h_gt, h_lt, h_sq⟩

/-- Points of different places in the plain rows are at distance at least 1. -/
theorem plain_sep {ρ : ℝ} (hρ : 0 < ρ) {a b : ℕ × ℕ} (hab : a ≠ b) :
    1 ≤ ((plainPt ρ a).1 - (plainPt ρ b).1) ^ 2 + ((plainPt ρ a).2 - (plainPt ρ b).2) ^ 2 := by
  obtain ⟨h1, -, h2⟩ := h_facts
  obtain ⟨s, k⟩ := a
  obtain ⟨t, l⟩ := b
  wlog hst : s ≤ t generalizing s k t l
  · have := this t l s k hab.symm (by omega)
    calc (1 : ℝ) ≤ _ := this
      _ = _ := by ring
  simp only [plainPt, rowX]
  have e : ((s : ℝ) + 1) * (√3 / 2 + ρ) - ((t : ℝ) + 1) * (√3 / 2 + ρ) = -(((t : ℝ) - s) * (√3 / 2 + ρ)) := by ring
  rw [e, neg_sq, mul_pow]
  have hq : 3 / 4 ≤ (√3 / 2 + ρ) ^ 2 := by nlinarith
  rcases hst.lt_or_eq with h3 | h3
  · rcases (Nat.succ_le_of_lt h3).lt_or_eq with h4 | h4
    · have h5 : (2 : ℝ) ≤ (t : ℝ) - s := by
        have h6 : ((s + 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast h4
        push_cast at h6
        linarith
      have h7 : (4 : ℝ) ≤ ((t : ℝ) - s) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (3 + (k : ℝ) + (if s % 2 = 0 then 1 / 2 else 0) - (3 + (l : ℝ) + (if t % 2 = 0 then 1 / 2 else 0)))]
    · have h5 : ((t : ℝ) - s) ^ 2 = 1 := by
        rw [← h4]
        push_cast
        ring
      rw [h5, one_mul]
      have h6 : 1 / 4 ≤ (3 + (k : ℝ) + (if s % 2 = 0 then 1 / 2 else 0) - (3 + (l : ℝ) + (if t % 2 = 0 then 1 / 2 else 0))) ^ 2 := by
        have key : ∀ x : ℤ, (1 : ℝ) / 4 ≤ ((x : ℝ) + 1 / 2) ^ 2 := by
          intro x
          have h8 : (0 : ℝ) ≤ (x : ℝ) * (x + 1) := by
            have h9 : (0 : ℤ) ≤ x * (x + 1) := by
              rcases le_or_gt 0 x with h10 | h10
              · positivity
              · nlinarith
            exact_mod_cast h9
          nlinarith
        by_cases h7 : s % 2 = 0
        · have h8 : ¬ t % 2 = 0 := by omega
          rw [if_pos h7, if_neg h8]
          have h9 := key ((k : ℤ) - l)
          push_cast at h9
          calc (1 : ℝ) / 4 ≤ _ := h9
            _ = _ := by ring
        · have h8 : t % 2 = 0 := by omega
          rw [if_neg h7, if_pos h8]
          have h9 := key ((l : ℤ) - k)
          push_cast at h9
          calc (1 : ℝ) / 4 ≤ _ := h9
            _ = _ := by ring
      linarith
  · subst h3
    have h4 : (k : ℤ) - l ≠ 0 := by
      intro h5
      exact hab (by rw [show k = l by omega])
    have h5 : (1 : ℝ) ≤ ((k : ℝ) - l) ^ 2 := by
      have h6 : (1 : ℤ) ≤ ((k : ℤ) - l) ^ 2 := by
        have := sq_pos_of_ne_zero h4
        omega
      exact_mod_cast h6
    have h7 : 3 + (k : ℝ) + (if s % 2 = 0 then 1 / 2 else 0) - (3 + (l : ℝ) + (if s % 2 = 0 then 1 / 2 else 0)) = (k : ℝ) - l := by ring
    rw [h7]
    nlinarith [sq_nonneg ((s : ℝ) - s), sq_nonneg (√3 / 2 + ρ)]

theorem plainPt_inj {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (plainPt ρ) := by
  intro a b hab
  by_contra hne
  have h1 := plain_sep hρ hne
  rw [hab] at h1
  norm_num at h1

theorem card_plainRows {B r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : (plainRows B r ρ).card = r * (B - 6) := by
  unfold plainRows
  rw [Finset.card_image_of_injective _ (plainPt_inj hρ), Finset.card_product, Finset.card_range, Finset.card_range]

/-- The heights of the plain rows. -/
theorem plain_height {B r : ℕ} {ρ : ℝ} {c : ℝ × ℝ} (hc : c ∈ plainRows B r ρ) : ∃ s < r, c.2 = ((s : ℝ) + 1) * (√3 / 2 + ρ) := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
  exact ⟨a.1, Finset.mem_range.1 (Finset.mem_product.1 ha).1, rfl⟩

theorem plain_place {B r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ × ℝ} (hc : c ∈ plainRows B r ρ) :
    3 ≤ c.1 ∧ c.1 ≤ B - 3 ∧ √3 / 2 + ρ ≤ c.2 ∧ c.2 ≤ r * (√3 / 2 + ρ) ∧ (1 + ρ ≤ c.2 ∨ ∃ k : ℤ, c.1 = k + 1 / 2) := by
  obtain ⟨h1, -, -⟩ := h_facts
  obtain ⟨⟨s, k⟩, ha, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hs, hk⟩ := Finset.mem_product.1 ha
  have hs' : s < r := Finset.mem_range.1 hs
  have hk' : k < B - 6 := Finset.mem_range.1 hk
  have hk2 : (k : ℝ) + 7 ≤ B := by exact_mod_cast (show k + 7 ≤ B by omega)
  have hs2 : (s : ℝ) + 1 ≤ r := by exact_mod_cast hs'
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb : (0 : ℝ) ≤ (if s % 2 = 0 then 1 / 2 else 0) ∧ (if s % 2 = 0 then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by split_ifs <;> norm_num
  simp only [plainPt, rowX]
  refine ⟨by linarith [hb.1], by linarith [hb.2], by nlinarith, mul_le_mul_of_nonneg_right hs2 (by linarith), ?_⟩
  rcases Nat.eq_zero_or_pos s with h3 | h3
  · right
    refine ⟨3 + k, ?_⟩
    rw [h3]
    push_cast
    simp
  · left
    have h4 : (1 : ℝ) ≤ s := by exact_mod_cast h3
    nlinarith

theorem plain_pattern {B r : ℕ} {ρ Y : ℝ} (hρ : 0 < ρ) (hY : r * (√3 / 2 + ρ) ≤ Y) : Pattern B Y ρ (plainRows B r ρ) := by
  refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := plain_place hρ hc
    exact ⟨h1, h2, h3, h4.trans hY, h5⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc'
    exact plain_sep hρ (fun h => hne (by rw [h]))

/- ### The last row -/

section Last

variable {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 10)
include hτ0 hτ

theorem vs_facts : √(1 - τ ^ 2) ^ 2 = 1 - τ ^ 2 ∧ 9 / 10 ≤ √(1 - τ ^ 2) ∧ √(1 - τ ^ 2) ≤ 1 - τ ^ 2 / 2 := by
  have h1 : 0 ≤ 1 - τ ^ 2 := by nlinarith
  refine ⟨Real.sq_sqrt h1, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    nlinarith
  · rw [Real.sqrt_le_left (by nlinarith)]
    nlinarith [sq_nonneg (τ ^ 2)]

theorem last_sep (r : ℕ) (ρ : ℝ) {k l : ℕ} (hkl : k ≠ l) :
    1 ≤ ((lastPt r ρ τ k).1 - (lastPt r ρ τ l).1) ^ 2 + ((lastPt r ρ τ k).2 - (lastPt r ρ τ l).2) ^ 2 := by
  obtain ⟨h1, h2, -⟩ := vs_facts hτ0 hτ
  wlog hkl' : k < l generalizing k l
  · have := this hkl.symm (by omega)
    calc (1 : ℝ) ≤ _ := this
      _ = _ := by ring
  simp only [lastPt]
  set ς := √(1 - τ ^ 2)
  have e : (3 + (k : ℝ) * ς - (3 + (l : ℝ) * ς)) ^ 2 = ((l : ℝ) - k) ^ 2 * ς ^ 2 := by ring
  rw [e]
  rcases (Nat.succ_le_of_lt hkl').lt_or_eq with h4 | h4
  · have h5 : (2 : ℝ) ≤ (l : ℝ) - k := by
      have h6 : ((k + 2 : ℕ) : ℝ) ≤ l := by exact_mod_cast h4
      push_cast at h6
      linarith
    have h7 : (4 : ℝ) ≤ ((l : ℝ) - k) ^ 2 := by nlinarith
    have h8 : (1 : ℝ) / 4 ≤ ς ^ 2 := by nlinarith
    nlinarith [sq_nonneg (r * (√3 / 2 + ρ) + 1 + ρ + (if k % 2 = 0 then 0 else τ) - (r * (√3 / 2 + ρ) + 1 + ρ + (if l % 2 = 0 then 0 else τ)))]
  · have h5 : ((l : ℝ) - k) ^ 2 = 1 := by
      rw [← h4]
      push_cast
      ring
    have h6 : (r * (√3 / 2 + ρ) + 1 + ρ + (if k % 2 = 0 then 0 else τ) - (r * (√3 / 2 + ρ) + 1 + ρ + (if l % 2 = 0 then 0 else τ))) ^ 2 = τ ^ 2 := by
      by_cases h7 : k % 2 = 0
      · have h8 : ¬ l % 2 = 0 := by omega
        rw [if_pos h7, if_neg h8]
        ring
      · have h8 : l % 2 = 0 := by omega
        rw [if_neg h7, if_pos h8]
        ring
    rw [h5, h6, h1]
    linarith

theorem lastPt_inj (r : ℕ) (ρ : ℝ) : Function.Injective (lastPt r ρ τ) := by
  intro a b hab
  by_contra hne
  have h1 := last_sep hτ0 hτ r ρ hne
  rw [hab] at h1
  norm_num at h1

theorem card_lastRow {B : ℕ} (hB : 6 ≤ B) (r : ℕ) (ρ : ℝ) : ((B : ℝ) - 6) * (1 + τ ^ 2 / 2) ≤ (lastRow B r ρ τ).card := by
  obtain ⟨h1, h2, h3⟩ := vs_facts hτ0 hτ
  unfold lastRow
  rw [Finset.card_image_of_injective _ (lastPt_inj hτ0 hτ r ρ), Finset.card_range]
  push_cast
  have h4 := (Nat.lt_floor_add_one (((B : ℝ) - 6) / √(1 - τ ^ 2))).le
  refine le_trans ?_ h4
  have hB' : (0 : ℝ) ≤ (B : ℝ) - 6 := by
    have : (6 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  rw [le_div_iff₀ (by linarith), mul_assoc]
  have h5 : (1 + τ ^ 2 / 2) * √(1 - τ ^ 2) ≤ 1 := by
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + τ ^ 2 / 2 by positivity)
    nlinarith [sq_nonneg (τ ^ 2)]
  calc ((B : ℝ) - 6) * ((1 + τ ^ 2 / 2) * √(1 - τ ^ 2)) ≤ ((B : ℝ) - 6) * 1 := mul_le_mul_of_nonneg_left h5 hB'
    _ = _ := mul_one _

theorem last_place {B : ℕ} (hB : 6 ≤ B) {r : ℕ} {ρ : ℝ} {c : ℝ × ℝ} (hc : c ∈ lastRow B r ρ τ) :
    3 ≤ c.1 ∧ c.1 ≤ B - 3 ∧ r * (√3 / 2 + ρ) + 1 + ρ ≤ c.2 ∧ c.2 ≤ r * (√3 / 2 + ρ) + 1 + ρ + τ := by
  obtain ⟨h1, h2, h3⟩ := vs_facts hτ0 hτ
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
  have hB' : (0 : ℝ) ≤ (B : ℝ) - 6 := by
    have : (6 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hk1 : k ≤ ⌊((B : ℝ) - 6) / √(1 - τ ^ 2)⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hk2 : (k : ℝ) ≤ ((B : ℝ) - 6) / √(1 - τ ^ 2) := (Nat.le_floor_iff (div_nonneg hB' (Real.sqrt_nonneg _))).1 hk1
  rw [le_div_iff₀ (by linarith)] at hk2
  simp only [lastPt]
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have : (0 : ℝ) ≤ k * √(1 - τ ^ 2) := by positivity
    linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

/-- `r` plain rows and the zigzag row above them. -/
theorem top_pattern {B : ℕ} (hB : 6 ≤ B) {r : ℕ} {ρ Y : ℝ} (hρ : 0 < ρ) (hY : r * (√3 / 2 + ρ) + 1 + ρ + τ ≤ Y) :
    Pattern B Y ρ (plainRows B r ρ ∪ lastRow B r ρ τ) := by
  obtain ⟨h1, h1', -⟩ := h_facts
  have hr0 : 0 ≤ r * (√3 / 2 + ρ) := by positivity
  have hmix : ∀ c ∈ plainRows B r ρ, ∀ c' ∈ lastRow B r ρ τ, 1 ≤ (c.1 - c'.1) ^ 2 + (c.2 - c'.2) ^ 2 := by
    intro c hc c' hc'
    have h2 := (plain_place hρ hc).2.2.2.1
    have h3 := (last_place hτ0 hτ hB hc').2.2.1
    nlinarith [sq_nonneg (c.1 - c'.1)]
  refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨h2, h3, h4, h5, h6⟩ := plain_place hρ hc
      exact ⟨h2, h3, h4, by linarith, h6⟩
    · obtain ⟨h2, h3, h4, h5⟩ := last_place hτ0 hτ hB hc
      exact ⟨h2, h3, by linarith, by linarith, Or.inl (by linarith)⟩
  · rcases Finset.mem_union.1 hc with hc | hc <;> rcases Finset.mem_union.1 hc' with hc' | hc'
    · exact (plain_pattern hρ le_rfl).2 c hc c' hc' hne
    · exact hmix c hc c' hc'
    · have := hmix c' hc' c hc
      calc (1 : ℝ) ≤ _ := this
        _ = _ := by ring
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc'
      exact last_sep hτ0 hτ r ρ (fun h => hne (by rw [h]))

theorem card_top {B : ℕ} (hB : 6 ≤ B) {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    (r : ℝ) * ((B : ℝ) - 6) + ((B : ℝ) - 6) * (1 + τ ^ 2 / 2) ≤ (plainRows B r ρ ∪ lastRow B r ρ τ).card := by
  have hdisj : Disjoint (plainRows B r ρ) (lastRow B r ρ τ) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    have h2 := (plain_place hρ hc).2.2.2.1
    have h3 := (last_place hτ0 hτ hB hc').2.2.1
    linarith
  rw [Finset.card_union_of_disjoint hdisj, card_plainRows hρ]
  have h1 := card_lastRow hτ0 hτ hB r ρ
  push_cast
  rw [Nat.cast_sub hB]
  push_cast
  linarith

end Last

end Rows

end

end E99Hoop.Corner
