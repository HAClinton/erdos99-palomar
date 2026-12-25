module

public import Erdos99Lean.LBon4Cover

@[expose] public section

/-! # Lean push LBON4: every finite set with the origin interior has a fan partition, so SupportAreaInterior holds

Rows proposed (the registry holds the reviewed verdict): none. This module proves `SupportAreaInterior`
(LBon3Shift) outright, and composes it with LBON3's chain, so the G3(o) case-H reduction rests on
`B42Pockets` alone.

Plain-word statements:
- `exists_sorted`: every finite set T of reals is listed in increasing order by a sequence s on the
  indices below the size of T, each value in T and every element of T a value.
- `sorted_no_gap`: no element of T lies strictly between two consecutive values of that sequence.
- `tieFin`: the finite set of angles of the form angleOf (a - b) + (2k + 1) pi / 2 with a, b in A and
  k between -3 and 3.
- `mem_tieFin`: every tie angle of A strictly between 0 and 2 pi lies in `tieFin`.
- `breakSet`: 0, 2 pi and the tie angles of A strictly between them.
- `breakSet_sub`: every element of the break set lies in the closed interval from 0 to 2 pi.
- `two_le_card_breakSet`: the break set has at least two elements.
- `supp_of_no_tie`: if a in A maximises the inner product with the unit vector at the midpoint of an
  interval p, q, and no tie angle of A lies strictly inside, then a attains the support function of
  the hull at every angle of the closed interval.
- `exists_fanPartition`: if the origin is interior to the hull of A, then A has a fan partition.
- `supportAreaInterior_holds`: `SupportAreaInterior` holds.
- `caseH_of_not_G3oLex_LBon4`: under `B42Pockets`, the failure of G3oLex gives the case-H sequence of
  LBON3's chain, with no other named hypothesis.

Credits: LBON3 (`tieSet`, `supportFn_hull_eq_sup'`, `inner_angleOf`, `supportAreaBound_of_interior`,
`caseH_of_not_G3oLex_LBon3`), LBon4Cover (`IsFanPartition.planeArea_le`); Mathlib
(`Finset.orderEmbOfFin`, `intermediate_value_uIcc`, `Real.cos_eq_zero_iff`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Real Filter Topology MeasureTheory

theorem exists_sorted (T : Finset ℝ) : ∃ s : ℕ → ℝ, (∀ i j, i < j → j < T.card → s i < s j) ∧
    (∀ i < T.card, s i ∈ T) ∧ (∀ t ∈ T, ∃ i < T.card, s i = t) := by
  refine ⟨fun i => if h : i < T.card then T.orderEmbOfFin rfl ⟨i, h⟩ else 0, ?_, ?_, ?_⟩
  · intro i j hij hj
    have hi : i < T.card := lt_trans hij hj
    simp only [dif_pos hi, dif_pos hj]
    exact (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hij)
  · intro i hi
    simp only [dif_pos hi]
    exact T.orderEmbOfFin_mem rfl _
  · intro t ht
    have h : t ∈ Set.range (T.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact ht
    obtain ⟨⟨i, hi⟩, hit⟩ := h
    refine ⟨i, hi, ?_⟩
    simp only [dif_pos hi]
    exact hit

theorem sorted_no_gap {T : Finset ℝ} {s : ℕ → ℝ} (hmono : ∀ i j, i < j → j < T.card → s i < s j)
    (hsurj : ∀ t ∈ T, ∃ i < T.card, s i = t) {j : ℕ} (hj : j + 1 < T.card) {t : ℝ} (ht : t ∈ T)
    (h1 : s j < t) (h2 : t < s (j + 1)) : False := by
  obtain ⟨i, hi, rfl⟩ := hsurj t ht
  rcases lt_or_ge i (j + 1) with hij | hij
  · rcases (Nat.lt_succ_iff.1 hij).lt_or_eq with hlt | heq
    · have := hmono i j hlt (by omega)
      linarith
    · rw [heq] at h1
      exact lt_irrefl _ h1
  · rcases hij.lt_or_eq with hlt | heq
    · have := hmono (j + 1) i hlt hi
      linarith
    · rw [← heq] at h2
      exact lt_irrefl _ h2

noncomputable def tieFin (A : Finset ℝ²) : Finset ℝ :=
  ((A ×ˢ A) ×ˢ Finset.Icc (-3 : ℤ) 3).image
    (fun p => angleOf (p.1.1 - p.1.2) + (2 * (p.2 : ℝ) + 1) * π / 2)

theorem mem_tieFin {A : Finset ℝ²} {t : ℝ} (ht : t ∈ tieSet A) (h0 : 0 < t) (h2 : t < 2 * π) :
    t ∈ tieFin A := by
  obtain ⟨a, ha, b, hb, hab, hz⟩ := ht
  have hd : a - b ≠ 0 := sub_ne_zero.2 hab
  rw [inner_angleOf hd] at hz
  have hc : Real.cos (t - angleOf (a - b)) = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h (norm_ne_zero_iff.2 hd)
    · exact h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
  have hlo : -π < angleOf (a - b) := Complex.neg_pi_lt_arg _
  have hhi : angleOf (a - b) ≤ π := Complex.arg_le_pi _
  have hk1 : (-2 : ℝ) < k := by nlinarith [Real.pi_pos]
  have hk2 : (k : ℝ) < 3 := by nlinarith [Real.pi_pos]
  have hk1' : (-2 : ℤ) < k := by exact_mod_cast hk1
  have hk2' : k < (3 : ℤ) := by exact_mod_cast hk2
  refine Finset.mem_image.2 ⟨((a, b), k), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩,
    Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, ?_⟩
  show angleOf (a - b) + (2 * (k : ℝ) + 1) * π / 2 = t
  linarith

noncomputable def breakSet (A : Finset ℝ²) : Finset ℝ :=
  insert 0 (insert (2 * π) ((tieFin A).filter (fun t => 0 < t ∧ t < 2 * π)))

theorem breakSet_sub {A : Finset ℝ²} {t : ℝ} (ht : t ∈ breakSet A) : 0 ≤ t ∧ t ≤ 2 * π := by
  rcases Finset.mem_insert.1 ht with h | h
  · rw [h]
    exact ⟨le_rfl, Real.two_pi_pos.le⟩
  rcases Finset.mem_insert.1 h with h | h
  · rw [h]
    exact ⟨Real.two_pi_pos.le, le_rfl⟩
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 h
  exact ⟨h1.le, h2.le⟩

theorem two_le_card_breakSet (A : Finset ℝ²) : 2 ≤ (breakSet A).card := by
  have h : ({0, 2 * π} : Finset ℝ) ⊆ breakSet A := by
    intro t ht
    rcases Finset.mem_insert.1 ht with h | h
    · rw [h]
      exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.1 h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have := Finset.card_le_card h
  rw [Finset.card_pair Real.two_pi_pos.ne] at this
  exact this

theorem supp_of_no_tie {A : Finset ℝ²} {a : ℝ²} (ha : a ∈ A) {p q : ℝ} (hpq : p < q)
    (hmax : ∀ b ∈ A, inner ℝ b (Erdos99.unitVec ((p + q) / 2)) ≤
      inner ℝ a (Erdos99.unitVec ((p + q) / 2)))
    (hno : ∀ t ∈ Set.Ioo p q, t ∉ tieSet A) {θ : ℝ} (hθ : θ ∈ Set.Icc p q) :
    inner ℝ a (Erdos99.unitVec θ) = hullSupp A θ := by
  have hA : A.Nonempty := ⟨a, ha⟩
  have hle : ∀ b ∈ A, inner ℝ b (Erdos99.unitVec θ) ≤ inner ℝ a (Erdos99.unitVec θ) := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have hcont : Continuous (fun t => inner ℝ (b - a) (Erdos99.unitVec t)) :=
      continuous_const.inner continuous_unitVec
    have hf1 : inner ℝ (b - a) (Erdos99.unitVec ((p + q) / 2)) ≤ 0 := by
      rw [inner_sub_left]
      linarith [hmax b hb]
    have hf2 : 0 < inner ℝ (b - a) (Erdos99.unitVec θ) := by
      rw [inner_sub_left]
      linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (a := (p + q) / 2) (b := θ) hcont.continuousOn
      (Set.mem_uIcc.2 (Or.inl ⟨hf1, hf2.le⟩))
    have hft' : inner ℝ (b - a) (Erdos99.unitVec t) = 0 := hft
    have htθ : t ≠ θ := by
      intro h
      rw [h] at hft'
      linarith
    have hba : b ≠ a := by
      intro h
      rw [h] at hlt
      exact lt_irrefl _ hlt
    apply hno t _ ⟨b, hb, a, ha, hba, hft'⟩
    rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, lt_of_lt_of_le (lt_of_le_of_ne h2 htθ) hθ.2⟩
    · exact ⟨lt_of_le_of_lt hθ.1 (lt_of_le_of_ne h1 (Ne.symm htθ)), by linarith⟩
  unfold hullSupp
  rw [supportFn_hull_eq_sup' hA]
  apply le_antisymm
  · exact Finset.le_sup' (fun b => inner ℝ b (Erdos99.unitVec θ)) ha
  · exact Finset.sup'_le hA _ hle

theorem exists_fanPartition {A : Finset ℝ²}
    (h0 : (0 : ℝ²) ∈ interior (convexHull ℝ (A : Set ℝ²))) :
    ∃ m s c, IsFanPartition A m s c := by
  have hA : A.Nonempty := by
    have : (convexHull ℝ (A : Set ℝ²)).Nonempty := ⟨0, interior_subset h0⟩
    exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 this)
  obtain ⟨s, hmono, hmem, hsurj⟩ := exists_sorted (breakSet A)
  have hcard := two_le_card_breakSet A
  have hle : ∀ i j, i ≤ j → j < (breakSet A).card → s i ≤ s j := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | h
    · exact (hmono i j h hj).le
    · rw [h]
  have hs0 : s 0 = 0 := by
    obtain ⟨i, hi, hsi⟩ := hsurj 0 (Finset.mem_insert_self _ _)
    have h1 := hle 0 i (Nat.zero_le _) hi
    have h2 := (breakSet_sub (hmem 0 (by omega))).1
    linarith
  have hsm : s ((breakSet A).card - 1) = 2 * π := by
    obtain ⟨i, hi, hsi⟩ :=
      hsurj (2 * π) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have h1 := hle i ((breakSet A).card - 1) (by omega) (by omega)
    have h2 := (breakSet_sub (hmem ((breakSet A).card - 1) (by omega))).2
    linarith
  choose g hgA hgmax using
    fun t : ℝ => Finset.exists_max_image A (fun a => inner ℝ a (Erdos99.unitVec t)) hA
  refine ⟨(breakSet A).card - 1, s, fun j => if j < (breakSet A).card - 1 then
    g ((s j + s (j + 1)) / 2) else g ((s 0 + s (0 + 1)) / 2), ?_⟩
  refine ⟨by omega, hs0, hsm, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hmono j (j + 1) (Nat.lt_succ_self j) (by omega)
  · intro j _
    split_ifs
    · exact hgA _
    · exact hgA _
  · have h1 : 0 < (breakSet A).card - 1 := by omega
    rw [if_neg (lt_irrefl _), if_pos h1]
  · intro j hj θ hθ
    rw [if_pos hj]
    refine supp_of_no_tie (hgA _) (hmono j (j + 1) (Nat.lt_succ_self j) (by omega)) (hgmax _) ?_ hθ
    intro t ht htie
    have ht0 : 0 < t := lt_of_le_of_lt (breakSet_sub (hmem j (by omega))).1 ht.1
    have ht2 : t < 2 * π := lt_of_lt_of_le ht.2 (breakSet_sub (hmem (j + 1) (by omega))).2
    have htB : t ∈ breakSet A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨mem_tieFin htie ht0 ht2, ht0, ht2⟩))
    exact sorted_no_gap hmono hsurj (by omega) htB ht.1 ht.2

theorem supportAreaInterior_holds : SupportAreaInterior := by
  intro A h0
  obtain ⟨m, s, c, P⟩ := exists_fanPartition h0
  exact P.planeArea_le h0

theorem caseH_of_not_G3oLex_LBon4 (hB42 : B42Pockets) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LBon3 (supportAreaBound_of_interior supportAreaInterior_holds) hB42 hG

end Erdos99Lean
