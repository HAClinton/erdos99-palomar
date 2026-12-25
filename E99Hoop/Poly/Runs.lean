module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The polygon of a bare hoop 2: runs of sides that turn sharply are short in total (Lean push HPOLY)

Only integers and a monotone function. A run is a pair `(a, b)` of integers with `a ≤ b`: the sides `a, a + 1, …, b`. `f i` is the direction
of side `i`, so the run turns by `f b - f a`.
* `exists_disjoint_third`: among finitely many runs there are disjoint ones that hold a third of all sides covered (longest first).
* `card_sharp_le` (**N5** of `data/erdos-99/hoop/leanplan/h4/RESULT.md`, section 4): the sides of the run `(A, B)` that lie in some run inside
  it turning by more than `c` per side number at most `3 (f B - f A) / c`.
Degenerate: a run of one side doesn't turn, so it is never sharp for `c ≥ 0`.
-/

open scoped Classical

namespace E99Hoop

/-- Longest first: disjoint runs that hold a third of what all the runs cover. -/
theorem exists_disjoint_third (S : Finset (ℤ × ℤ)) (hS : ∀ Q ∈ S, Q.1 ≤ Q.2) :
    ∃ T ⊆ S, (∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint (Finset.Icc P.1 P.2) (Finset.Icc Q.1 Q.2)) ∧
      ((S.biUnion fun Q => Finset.Icc Q.1 Q.2).card : ℤ) ≤ 3 * ∑ Q ∈ T, (Q.2 - Q.1 + 1) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S (fun Q => Q.2 - Q.1) hne
    set S' := S.filter fun Q => Disjoint (Finset.Icc M.1 M.2) (Finset.Icc Q.1 Q.2) with hS'
    have hMM := hS M hM
    have hMS' : M ∉ S' := by
      intro h
      have h1 := (Finset.mem_filter.1 h).2
      rw [disjoint_self, Finset.bot_eq_empty, Finset.Icc_eq_empty_iff] at h1
      exact h1 hMM
    have hss : S' ⊂ S := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨M, hM, hMS'⟩
    obtain ⟨T, hTS, hTd, hTc⟩ := ih S' hss fun Q hQ => hS Q (Finset.mem_filter.1 hQ).1
    have hMT : M ∉ T := fun h => hMS' (hTS h)
    refine ⟨insert M T, ?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_insert.1 hQ with rfl | hQ
      · exact hM
      · exact (Finset.mem_filter.1 (hTS hQ)).1
    · intro P hP Q hQ hPQ
      rcases Finset.mem_insert.1 hP with hP' | hP' <;> rcases Finset.mem_insert.1 hQ with hQ' | hQ'
      · exact absurd (hP'.trans hQ'.symm) hPQ
      · rw [hP']
        exact (Finset.mem_filter.1 (hTS hQ')).2
      · rw [hQ']
        exact (Finset.mem_filter.1 (hTS hP')).2.symm
      · exact hTd P hP' Q hQ' hPQ
    · have hcov : (S.biUnion fun Q => Finset.Icc Q.1 Q.2) ⊆
          (S'.biUnion fun Q => Finset.Icc Q.1 Q.2) ∪ Finset.Icc (M.1 - (M.2 - M.1)) (M.2 + (M.2 - M.1)) := by
        intro x hx
        obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.1 hx
        by_cases hd : Disjoint (Finset.Icc M.1 M.2) (Finset.Icc Q.1 Q.2)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Q, Finset.mem_filter.2 ⟨hQ, hd⟩, hxQ⟩)
        · apply Finset.mem_union_right
          obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.1 hd
          have hl := hmax Q hQ
          simp only [Finset.mem_Icc] at hxQ hy1 hy2 ⊢
          constructor <;> omega
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      rw [Int.card_Icc] at h1
      rw [Finset.sum_insert hMT]
      have h2 : (((M.2 + (M.2 - M.1) + 1 - (M.1 - (M.2 - M.1))).toNat : ℕ) : ℤ) = 3 * (M.2 - M.1) + 1 := by
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      have h3 : ((S.biUnion fun Q => Finset.Icc Q.1 Q.2).card : ℤ) ≤
          ((S'.biUnion fun Q => Finset.Icc Q.1 Q.2).card : ℤ) + (3 * (M.2 - M.1) + 1) := by
        rw [← h2]
        exact_mod_cast h1
      linarith

theorem sum_Ico_steps (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) : ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    have h1 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h1, Finset.sum_insert (by simp), ih]
    ring

/-- Disjoint runs inside `(A, B)` turn together by no more than `(A, B)`. -/
theorem sum_turn_le {f : ℤ → ℝ} (hf : Monotone f) {A B : ℤ} (hAB : A ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ Q ∈ T, A ≤ Q.1 ∧ Q.1 ≤ Q.2 ∧ Q.2 ≤ B)
    (hd : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint (Finset.Icc P.1 P.2) (Finset.Icc Q.1 Q.2)) :
    ∑ Q ∈ T, (f Q.2 - f Q.1) ≤ f B - f A := by
  have h1 : ∑ Q ∈ T, (f Q.2 - f Q.1) = ∑ Q ∈ T, ∑ i ∈ Finset.Ico Q.1 Q.2, (f (i + 1) - f i) :=
    Finset.sum_congr rfl fun Q hQ => (sum_Ico_steps f (hT Q hQ).2.1).symm
  rw [h1, ← sum_Ico_steps f hAB, ← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨Q, hQ, hiQ⟩ := Finset.mem_biUnion.1 hi
      obtain ⟨h2, h3, h4⟩ := hT Q hQ
      rw [Finset.mem_Ico] at hiQ ⊢
      omega
    · intro i _ _
      exact sub_nonneg.2 (hf (by omega))
  · intro P hP Q hQ hPQ
    exact (hd P hP Q hQ hPQ).mono Finset.Ico_subset_Icc_self Finset.Ico_subset_Icc_self

/-- The sides of the run `(A, B)` that lie in some run inside it which turns by more than `c` per side. -/
noncomputable def sharpSides (f : ℤ → ℝ) (c : ℝ) (A B : ℤ) : Finset ℤ :=
  (Finset.Icc A B).filter fun i => ∃ a b, A ≤ a ∧ a ≤ i ∧ i ≤ b ∧ b ≤ B ∧ c * ((b : ℝ) - a + 1) < f b - f a

theorem mem_sharpSides {f : ℤ → ℝ} {c : ℝ} {A B i : ℤ} :
    i ∈ sharpSides f c A B ↔ ∃ a b, A ≤ a ∧ a ≤ i ∧ i ≤ b ∧ b ≤ B ∧ c * ((b : ℝ) - a + 1) < f b - f a := by
  unfold sharpSides
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, b, h1, h2, h3, h4, h5⟩
    exact ⟨⟨by omega, by omega⟩, a, b, h1, h2, h3, h4, h5⟩

/-- **N5.** The sides of `(A, B)` in sharply turning runs: `c · number ≤ 3 · turn(A, B)`. With `c = K / R`: at most `3 (R / K) turn`. -/
theorem card_sharp_le {f : ℤ → ℝ} (hf : Monotone f) {c : ℝ} (hc : 0 ≤ c) {A B : ℤ} (hAB : A ≤ B) :
    c * ((sharpSides f c A B).card : ℝ) ≤ 3 * (f B - f A) := by
  set S : Finset (ℤ × ℤ) := (Finset.Icc A B ×ˢ Finset.Icc A B).filter
    fun Q => Q.1 ≤ Q.2 ∧ c * ((Q.2 : ℝ) - Q.1 + 1) < f Q.2 - f Q.1 with hS
  have hSm : ∀ Q ∈ S, A ≤ Q.1 ∧ Q.1 ≤ Q.2 ∧ Q.2 ≤ B ∧ c * ((Q.2 : ℝ) - Q.1 + 1) < f Q.2 - f Q.1 := by
    intro Q hQ
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hQ
    exact ⟨hQ.1.1.1, hQ.2.1, hQ.1.2.2, hQ.2.2⟩
  obtain ⟨T, hTS, hTd, hTc⟩ := exists_disjoint_third S fun Q hQ => (hSm Q hQ).2.1
  have h1 : (sharpSides f c A B).card ≤ (S.biUnion fun Q => Finset.Icc Q.1 Q.2).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := mem_sharpSides.1 hi
    refine Finset.mem_biUnion.2 ⟨(a, b), ?_, Finset.mem_Icc.2 ⟨h2, h3⟩⟩
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨h1, by simp only; omega⟩, ⟨by simp only; omega, h4⟩⟩, by simp only; omega, h5⟩
  have h2 : ((sharpSides f c A B).card : ℝ) ≤ 3 * ∑ Q ∈ T, ((Q.2 : ℝ) - Q.1 + 1) := by
    have h3 : ((sharpSides f c A B).card : ℤ) ≤ 3 * ∑ Q ∈ T, (Q.2 - Q.1 + 1) := le_trans (by exact_mod_cast h1) hTc
    exact_mod_cast h3
  have h3 : c * ∑ Q ∈ T, ((Q.2 : ℝ) - Q.1 + 1) ≤ ∑ Q ∈ T, (f Q.2 - f Q.1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Q hQ => (hSm Q (hTS hQ)).2.2.2.le
  have h4 := sum_turn_le hf hAB T (fun Q hQ => ⟨(hSm Q (hTS hQ)).1, (hSm Q (hTS hQ)).2.1, (hSm Q (hTS hQ)).2.2.1⟩) hTd
  have h5 := mul_le_mul_of_nonneg_left h2 hc
  linarith

end E99Hoop
