module

public import E99Hoop.LargeCell.Seq

@[expose] public section

/-!
# E99Hoop, Section 1: the rhombi of a strip (Lean push HLARGE, piece PHASE)

`phOn X s Q`: `Q` is a rhombus of the strip that starts at the dart `s`. A strip with `m` steps has `m` rhombi (`ph_card_on`), a rhombus is
on at most 16 (in fact 4) oriented strips (`ph_card_on_le`); a rhombus of a strip with edge vector `u` is also on a strip with an edge
vector `w`, `|⟨u, w⟩| < 1/2`, its other side (`phOn_other`); two strips with `|⟨u, w⟩| < 1/2 - η` have only flat rhombi in common.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide IsLexMinimalOptimum core)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

/-- `Q` is a rhombus of the strip that starts at `s`. -/
def phOn (X : Finset ℝ²) (s : ℝ² × ℝ²) (Q : Finset ℝ²) : Prop :=
  ∃ i < hopLen X s, Q = rhomb (dart X s i) (dart X s (i + 1))

/-- The phase of a strip. -/
def phDir (s : ℝ² × ℝ²) : ℂ := Erdos99.dir6 (edir s)

theorem ph_edir_dart (X : Finset ℝ²) (s : ℝ² × ℝ²) (i : ℕ) : edir (dart X s i) = edir s := dart_sub i

theorem ph_edir_rev (s : ℝ² × ℝ²) : edir (revDart s) = -edir s := (neg_sub _ _).symm

section
variable {X : Finset ℝ²} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri

omit hX htri in
theorem ph_mem_stripEdges_dart {s : ℝ² × ℝ²} {i : ℕ} (hi : i ≤ hopLen X s) :
    s((dart X s i).1, (dart X s i).2) ∈ stripEdges X s := (mem_stripEdges).2 ⟨i, hi, rfl⟩

/-- A dart lies on at most one oriented strip. -/
theorem ph_strip_unique {s t : ℝ² × ℝ²} (hs : IsStrip X s) (ht : IsStrip X t) {i j : ℕ} (hi : i ≤ hopLen X s)
    (hj : j ≤ hopLen X t) (h : dart X s i = dart X t j) : s = t := by
  have h1 := ph_mem_stripEdges_dart hi
  have h2 := ph_mem_stripEdges_dart hj
  rw [h] at h1
  have e1 := Erdos99.eq_trackOf_of_mem (hs.stripEdges_mem hX htri) h1
  have e2 := Erdos99.eq_trackOf_of_mem (ht.stripEdges_mem hX htri) h2
  have h3 : s(t.1, t.2) ∈ stripEdges X s := by
    rw [e1, ← e2]
    exact ph_mem_stripEdges_dart (s := t) (i := 0) (Nat.zero_le _)
  rcases hs.eq_or_eq_rev ht h3 with h4 | h4
  · exact h4.symm
  · exfalso
    have h5 : edir s = edir t := by rw [← ph_edir_dart X s i, h, ph_edir_dart]
    have h6 : edir t = -edir s := by
      rw [h4, ph_edir_rev, edir_hopEnd]
    have h7 : ‖edir s‖ = 1 := hs.norm_dir hX htri
    rw [← h5] at h6
    have h9 : edir s + edir s = 0 := by
      nth_rewrite 2 [h6]
      exact add_neg_cancel _
    have h8 : edir s = 0 := by
      rw [← two_smul ℝ, smul_eq_zero] at h9
      exact h9.resolve_left two_ne_zero
    rw [h8, norm_zero] at h7
    exact zero_ne_one h7

/-- Every dart with a rhombus on its left lies on a strip. -/
theorem ph_exists_strip {p q : ℝ² × ℝ²} (h : LeftStep X p q) : ∃ s, IsStrip X s ∧ ∃ i < hopLen X s, dart X s i = p := by
  have hT : Erdos99.trackOf X s(p.1, p.2) ∈ Erdos99.tracks X := Finset.mem_image_of_mem _ h.rhombusEdge
  obtain ⟨s, hs, -, h2⟩ := exists_strip_of_mem_tracks hX htri hT
  have h3 := ((h2 s).2 (Or.inl rfl)).2
  have h4 : s(p.1, p.2) ∈ stripEdges X s := by
    rw [h3]
    exact Erdos99.mem_trackOf_self h.rhombusEdge
  obtain ⟨k, hk, h5⟩ := mem_stripEdges.1 h4
  rcases Sym2.eq_iff.1 h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e : dart X s k = p := Prod.ext e1.symm e2.symm
    refine ⟨s, hs, k, ?_, e⟩
    rw [← e] at h
    exact hs.lt_of_leftStep hk h
  · have hr := hs.rev
    have hl := hs.hopLen_rev hX htri
    have e : dart X (revDart (hopEnd X s)) (hopLen X s - k) = p := by
      rw [hs.dart_rev hX htri (Nat.sub_le _ _), Nat.sub_sub_self hk]
      exact Prod.ext e1.symm e2.symm
    refine ⟨_, hr, hopLen X s - k, ?_, e⟩
    rw [← e] at h
    exact hr.lt_of_leftStep (by rw [hl]; exact Nat.sub_le _ _) h

/-- The rhombus of a step lies on a strip with the edge vector of the step. -/
theorem phOn_of_leftStep {p q : ℝ² × ℝ²} (h : LeftStep X p q) : ∃ s, IsStrip X s ∧ edir s = edir p ∧ phOn X s (rhomb p q) := by
  obtain ⟨s, hs, i, hi, e⟩ := ph_exists_strip hX htri h
  refine ⟨s, hs, by rw [← e, ph_edir_dart], i, hi, ?_⟩
  rw [dart_succ, e, stepL_eq hX htri h]

omit hX htri in
theorem phOn.mem_rhombi {s : ℝ² × ℝ²} {Q : Finset ℝ²} (h : phOn X s Q) : Q ∈ Erdos99.rhombi X := by
  obtain ⟨i, hi, rfl⟩ := h
  exact mem_rhombi_of_leftStep (leftStep_dart hi)

omit hX htri in
/-- The step along the other side of the rhombus. -/
theorem ph_leftStep_turn {p q : ℝ² × ℝ²} (h : LeftStep X p q) : LeftStep X (p.2, q.2) (p.1, q.1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : q.2 - p.2 = q.1 - p.1 := by
    have : q.2 = q.1 + (p.2 - p.1) := by rw [← h5]; abel
    rw [this]; abel
  refine ⟨?_, h2, h3, h4, h1, ?_, ?_⟩
  · convert h0 using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact e1.symm
  · show 0 < Erdos99.det2 (q.2 - p.2) (p.1 - p.2)
    rw [e1]
    unfold Erdos99.det2 at h6 ⊢
    simp only [PiLp.sub_apply] at h6 ⊢
    linarith

/-- A rhombus of a strip is also a rhombus of a strip along its other side. -/
theorem phOn_other {s : ℝ² × ℝ²} {Q : Finset ℝ²} (h : phOn X s Q) : ∃ t, IsStrip X t ∧ phOn X t Q ∧
    |inner ℝ (edir s) (edir t)| < 1 / 2 ∧ ‖edir s‖ = 1 ∧ ‖edir t‖ = 1 ∧
      ∃ a, Q = {a, a + edir s, a + edir t, a + edir s + edir t} := by
  obtain ⟨i, hi, rfl⟩ := h
  have hst := leftStep_dart hi
  have hg := leftStep_geom hX htri hst
  obtain ⟨t, ht, he, hon⟩ := phOn_of_leftStep hX htri (ph_leftStep_turn hst)
  have e1 : (dart X s i).2 - (dart X s i).1 = edir s := dart_sub i
  have e2 : edir t = (dart X s (i + 1)).1 - (dart X s i).1 := by
    rw [he]
    show (dart X s (i + 1)).2 - (dart X s i).2 = _
    have h5 := hst.2.2.2.2.2.1
    have : (dart X s (i + 1)).2 = (dart X s (i + 1)).1 + ((dart X s i).2 - (dart X s i).1) := by rw [← h5]; abel
    rw [this]; abel
  refine ⟨t, ht, ?_, ?_, ?_, ?_, (dart X s i).1, ?_⟩
  · convert hon using 1
    unfold rhomb
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [← e1, e2]; exact hg.2.2.1
  · rw [← e1]; exact hg.1
  · rw [e2]; exact hg.2.1
  · rw [rhomb_eq hst, e1, e2]

omit hX htri in
/-- The edge vector of a strip through a rhombus is a side of it. -/
theorem phOn_edge {t : ℝ² × ℝ²} {Q : Finset ℝ²} (h : phOn X t Q) : ∃ x ∈ Q, ∃ y ∈ Q, y - x = edir t := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨(dart X t i).1, by simp [rhomb], (dart X t i).2, by simp [rhomb], dart_sub i⟩

/-- Two strips with an angle between 60° and 120°, by a margin, only have flat rhombi in common. -/
theorem phOn_flat {s t : ℝ² × ℝ²} {Q : Finset ℝ²} (hs : phOn X s Q) (ht : phOn X t Q) (htn : ‖edir t‖ = 1) {η : ℝ} (hη : 0 ≤ η)
    (h : |inner ℝ (edir s) (edir t)| < 1 / 2 - η) : IsFlat η Q := by
  obtain ⟨s', -, -, h1, h2, h3, a, hQ⟩ := phOn_other hX htri hs
  obtain ⟨x, hx, y, hy, hxy⟩ := phOn_edge ht
  set u := edir s
  set w := edir s'
  set v := edir t
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have hww : inner ℝ w w = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h3]; norm_num
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, htn]; norm_num
  have h1' := abs_lt.1 h1
  have hwu : inner ℝ w u = (inner ℝ u w : ℝ) := real_inner_comm _ _
  -- v is one of 0, ±u, ±w, ±(u+w), ±(u-w)
  have key : v = u ∨ v = -u ∨ v = w ∨ v = -w := by
    rw [hQ] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | (left; rw [← hxy]; abel1)
      | (right; left; rw [← hxy]; abel1)
      | (right; right; left; rw [← hxy]; abel1)
      | (right; right; right; rw [← hxy]; abel1)
      | (exfalso
         have h0 : v = 0 := by rw [← hxy]; abel1
         rw [h0, inner_zero_left] at hvv
         exact zero_ne_one hvv)
      | (exfalso
         have h0 : v = u + w := by rw [← hxy]; abel1
         rw [h0, inner_add_left, inner_add_right, inner_add_right, huu, hww, hwu] at hvv
         linarith [h1'.1])
      | (exfalso
         have h0 : v = -(u + w) := by rw [← hxy]; abel1
         rw [h0, inner_neg_neg, inner_add_left, inner_add_right, inner_add_right, huu, hww, hwu] at hvv
         linarith [h1'.1])
      | (exfalso
         have h0 : v = u - w := by rw [← hxy]; abel1
         rw [h0, inner_sub_left, inner_sub_right, inner_sub_right, huu, hww, hwu] at hvv
         linarith [h1'.2])
      | (exfalso
         have h0 : v = w - u := by rw [← hxy]; abel1
         rw [h0, inner_sub_left, inner_sub_right, inner_sub_right, huu, hww, hwu] at hvv
         linarith [h1'.2])
  rcases key with e | e | e | e
  · rw [e, huu, abs_one] at h
    linarith
  · rw [e, inner_neg_right, huu, abs_neg, abs_one] at h
    linarith
  · rw [e] at h
    exact ⟨a, u, w, hQ, h2, h3, h⟩
  · rw [e, inner_neg_right, abs_neg] at h
    exact ⟨a, u, w, hQ, h2, h3, h⟩

theorem ph_rhomb_inj {s : ℝ² × ℝ²} {i j : ℕ} (hij : i < j) (hj : j < hopLen X s) :
    rhomb (dart X s i) (dart X s (i + 1)) ≠ rhomb (dart X s j) (dart X s (j + 1)) := by
  intro he
  have hc : ∀ k, cross (s.2 - s.1) (dart X s k).2 = cross (s.2 - s.1) (dart X s k).1 := by
    intro k
    have : (dart X s k).2 = (dart X s k).1 + (s.2 - s.1) := by rw [← dart_sub (X := X) (p := s) k]; abel
    rw [this, cross_add_right, cross_self, add_zero]
  have hm : ∀ k, cross (s.2 - s.1) (mids X s k) = cross (s.2 - s.1) (dart X s k).1 := by
    intro k
    unfold mids midpt
    rw [cross_smul_right, cross_add_right, hc k]
    ring
  have hlt : ∀ k l, k < l → l ≤ hopLen X s → cross (s.2 - s.1) (dart X s k).1 < cross (s.2 - s.1) (dart X s l).1 := by
    intro k l hkl hl
    have h1 := cross_mids_lt hX htri hkl hl
    have h2 : (0 : ℝ) < (l : ℝ) - k := by
      have : (k : ℝ) < l := Nat.cast_lt.2 hkl
      linarith
    have h3 : 0 < ((l : ℝ) - k) * (√3 / 2) := by positivity
    have h4 : mids X s l = mids X s k + (mids X s l - mids X s k) := by abel
    rw [← hm, ← hm, h4, cross_add_right]
    linarith
  have h1 : (dart X s i).1 ∈ rhomb (dart X s j) (dart X s (j + 1)) := by
    rw [← he]; simp [rhomb]
  have h2 := hlt i j hij hj.le
  have h3 := hlt i (j + 1) (by omega) hj
  simp only [rhomb, Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with e | e | e | e
  · rw [e] at h2; exact lt_irrefl _ h2
  · rw [e, hc] at h2; exact lt_irrefl _ h2
  · rw [e, hc] at h3; exact lt_irrefl _ h3
  · rw [e] at h3; exact lt_irrefl _ h3

theorem ph_card_on {s : ℝ² × ℝ²} : ((Erdos99.rhombi X).filter (phOn X s)).card = hopLen X s := by
  have e : (Erdos99.rhombi X).filter (phOn X s) =
      (Finset.range (hopLen X s)).image (fun i => rhomb (dart X s i) (dart X s (i + 1))) := by
    ext Q
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, i, hi, rfl⟩
      exact ⟨i, Finset.mem_range.2 hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have h : phOn X s (rhomb (dart X s i) (dart X s (i + 1))) := ⟨i, Finset.mem_range.1 hi, rfl⟩
      exact ⟨h.mem_rhombi, h⟩
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
  have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (ph_rhomb_inj hX htri h1 hj')
  · exact h1
  · exact absurd h.symm (ph_rhomb_inj hX htri h1 hi')

theorem ph_card_on_le (T : Finset (ℝ² × ℝ²)) (hT : ∀ s ∈ T, IsStrip X s) (Q : Finset ℝ²) :
    (T.filter (fun s => phOn X s Q)).card ≤ 16 := by
  by_cases hQ : Q ∈ Erdos99.rhombi X
  · have h4 : Q.card = 4 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hQ).1).2
    have : ∀ s ∈ T.filter (fun s => phOn X s Q), ∃ i ≤ hopLen X s, dart X s i ∈ Q ×ˢ Q := by
      intro s hs
      obtain ⟨-, i, hi, e⟩ := Finset.mem_filter.1 hs
      refine ⟨i, hi.le, ?_⟩
      rw [e, Finset.mem_product]
      simp [rhomb]
    choose! i hi hm using this
    have h16 : (Q ×ˢ Q).card = 16 := by rw [Finset.card_product, h4]
    rw [← h16]
    refine Finset.card_le_card_of_injOn (fun s => dart X s (i s)) hm ?_
    intro s hs t ht h
    exact ph_strip_unique hX htri (hT s (Finset.mem_filter.1 hs).1) (hT t (Finset.mem_filter.1 ht).1) (hi s hs) (hi t ht) h
  · rw [Finset.filter_eq_empty_iff.2 (fun s _ h => hQ h.mem_rhombi)]
    simp

/-- A midpoint of the strip is within 1 of a corner of the rhombus. -/
theorem phOn_near {s : ℝ² × ℝ²} (hs : IsStrip X s) {Q : Finset ℝ²} (h : phOn X s Q) :
    ∃ i < hopLen X s, ∃ v ∈ Q, ‖mids X s i - v‖ ≤ 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨i, hi, (dart X s i).1, by simp [rhomb], ?_⟩
  have h1 : ‖edir s‖ = 1 := hs.norm_dir hX htri
  have e : mids X s i - (dart X s i).1 = (1 / 2 : ℝ) • edir s := by
    rw [← ph_edir_dart X s i]
    unfold mids midpt edir
    module
  rw [e, norm_smul, h1]
  norm_num

end

/-- Every rhombus of the core of a lex-minimal optimum is on a strip. -/
theorem ph_exists_on {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {Q : Finset ℝ²} (hQ : Q ∈ Erdos99.rhombi (core A)) :
    ∃ s, IsStrip (core A) s ∧ phOn (core A) s Q := by
  have hc := isCell_of_mem_rhombi h hQ
  have hne : (ccwSides Q).Nonempty := by
    rw [← Finset.card_pos, card_ccwSides hc.2.1 hc.three_le]
    have := hc.three_le
    omega
  obtain ⟨p, hp⟩ := hne
  have hs := mem_ccwSides.1 hp
  obtain ⟨q, hq⟩ := exists_leftStep_of_side h hQ hs
  have hs' := isSide_of_leftStep hq
  have e := hc.eq_of_side h (isCell_of_mem_rhombi h (mem_rhombi_of_leftStep hq)) hs hs'
  obtain ⟨s, h1, -, h2⟩ := phOn_of_leftStep (lex_sepCore h) (lex_triCore h) hq
  exact ⟨s, h1, by rw [e]; exact h2⟩

end

end E99Hoop.LargeC
