module

public import E99Hoop.Corner.Statements

@[expose] public section

/-!
# E99Hoop, Proposition 1.31: the thickness along a connecting strip (Lean push HCORNER, helper STRIPS)

* `StripsThick.strip_eq_of_rhombAt`: two strips with the same direction through the same rhombus are equal.
* `StripsThick.exists_crossing`: through each rhombus of a strip `p` runs a second strip, whose direction is the step of `p` there.
* `StripsThick.not_bdry_of_cross`: the second strip through a rhombus of a boundary strip is an inner strip.
* `StripsThick.supportFn_side`: the support function of a polygon in the direction of the outer normal of a side.
* `stripThick`: (1.37), exact.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

namespace StripsThick

theorem corner_unique {a a' d w w' : ℝ²} (hd : d ≠ 0) (hw : 0 < cross d w) (hw' : 0 < cross d w')
    (he : ({a, a + d, a + w, a + d + w} : Finset ℝ²) = {a', a' + d, a' + w', a' + d + w'}) : a = a' := by
  have h1 : a ∈ ({a', a' + d, a' + w', a' + d + w'} : Finset ℝ²) := by rw [← he]; simp
  have h2 : a' ∈ ({a, a + d, a + w, a + d + w} : Finset ℝ²) := by rw [he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hdd := cross_self d
  rcases h1 with h1 | h1 | h1 | h1
  · exact h1
  · rcases h2 with h2 | h2 | h2 | h2
    · exact h2.symm
    · exfalso
      have h3 : d + d = 0 := by
        rw [h2, add_assoc] at h1
        exact left_eq_add.1 h1
      have h4 : (2 : ℝ) • d = 0 := by rw [two_smul]; exact h3
      exact hd ((smul_eq_zero.1 h4).resolve_left two_ne_zero)
    all_goals
      exfalso
      have e1 := congrArg (cross d) h1
      have e2 := congrArg (cross d) h2
      simp only [cross_add_right, hdd] at e1 e2
      linarith
  all_goals
    exfalso
    have e1 := congrArg (cross d) h1
    simp only [cross_add_right, hdd] at e1
    rcases h2 with h2 | h2 | h2 | h2
    · rw [h2] at e1
      linarith
    all_goals
      have e2 := congrArg (cross d) h2
      simp only [cross_add_right, hdd] at e2
      linarith

section Sep

variable {Y : Finset ℝ²} (hS : Erdos99.IsSeparated Y) (ht : ¬ Erdos99.HasUnitTriangle Y)
include hS ht

theorem dir_ne_zero {q : ℝ² × ℝ²} (hq : IsStrip Y q) : q.2 - q.1 ≠ 0 := by
  intro h0
  have h1 := hq.norm_dir hS ht
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

theorem dart_eq_of_rhombAt {q q' : ℝ² × ℝ²} (hq : IsStrip Y q) {l l' : ℕ} (hl : l < hopLen Y q) (hl' : l' < hopLen Y q')
    (hd : q'.2 - q'.1 = q.2 - q.1) (he : rhombAt Y q l = rhombAt Y q' l') : dart Y q l = dart Y q' l' := by
  have h1 := (mids_step hS ht hl).2.2
  have h2 := (mids_step hS ht hl').2.2
  rw [rhombAt_eq q hl, rhombAt_eq q' hl', hd] at he
  rw [hd] at h2
  have h0 : (0 : ℝ) < √3 / 2 := by positivity
  have h3 := corner_unique (dir_ne_zero hS ht hq) (h0.trans h1) (h0.trans h2) he
  refine Prod.ext h3 ?_
  have e1 := dart_sub (X := Y) (p := q) l
  have e2 := dart_sub (X := Y) (p := q') l'
  rw [hd, ← e1, h3] at e2
  exact (sub_left_inj.1 e2).symm

theorem strip_eq_of_dart {q q' : ℝ² × ℝ²} (hq : IsStrip Y q) (hq' : IsStrip Y q') {l l' : ℕ} (hl : l ≤ hopLen Y q)
    (hl' : l' ≤ hopLen Y q') (he : dart Y q l = dart Y q' l') : q' = q := by
  have h1 : s((dart Y q l).1, (dart Y q l).2) ∈ stripEdges Y q := mem_stripEdges.2 ⟨l, hl, rfl⟩
  have h2 : s((dart Y q l).1, (dart Y q l).2) ∈ stripEdges Y q' := mem_stripEdges.2 ⟨l', hl', by rw [he]⟩
  have h3 : stripEdges Y q = stripEdges Y q' :=
    (Erdos99.eq_trackOf_of_mem (hq.stripEdges_mem hS ht) h1).trans (Erdos99.eq_trackOf_of_mem (hq'.stripEdges_mem hS ht) h2).symm
  have h4 : s(q'.1, q'.2) ∈ stripEdges Y q := by
    rw [h3]
    exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
  rcases hq.eq_or_eq_rev hq' h4 with h5 | h5
  · exact h5
  · exfalso
    have e1 := dart_sub (X := Y) (p := q) l
    have e2 := dart_sub (X := Y) (p := q') l'
    rw [← he, e1] at e2
    have e3 := hopEnd_sub (X := Y) q
    rw [h5, revDart_fst, revDart_snd, ← neg_sub (hopEnd Y q).2, e3] at e2
    have h6 : (2 : ℝ) • (q.2 - q.1) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 e2
    exact dir_ne_zero hS ht hq ((smul_eq_zero.1 h6).resolve_left two_ne_zero)

/-- Two strips with the same direction through the same rhombus are equal. -/
theorem strip_eq_of_rhombAt {q q' : ℝ² × ℝ²} (hq : IsStrip Y q) (hq' : IsStrip Y q') {l l' : ℕ} (hl : l < hopLen Y q)
    (hl' : l' < hopLen Y q') (hd : q'.2 - q'.1 = q.2 - q.1) (he : rhombAt Y q l = rhombAt Y q' l') : q' = q :=
  strip_eq_of_dart hS ht hq hq' hl.le hl'.le (dart_eq_of_rhombAt hS ht hq hl hl' hd he)

/-- The places of a strip have different rhombi. -/
theorem rhombAt_inj {p : ℝ² × ℝ²} (hp : IsStrip Y p) {k k' : ℕ} (hk : k < hopLen Y p) (hk' : k' < hopLen Y p)
    (he : rhombAt Y p k = rhombAt Y p k') : k = k' := by
  have h1 := dart_eq_of_rhombAt hS ht hp hk hk' rfl he
  have h2 : mids Y p k = mids Y p k' := by unfold mids; rw [h1]
  rcases lt_trichotomy k k' with h | h | h
  · exact absurd h2 (mids_ne hS ht h hk'.le)
  · exact h
  · exact absurd h2.symm (mids_ne hS ht h hk.le)

omit hS ht in
theorem rhombAt_mem {p : ℝ² × ℝ²} {k : ℕ} (hk : k < hopLen Y p) : rhombAt Y p k ∈ Erdos99.rhombi Y := (leftStep_dart hk).1

/-- Through each rhombus of a strip `p` runs a second strip, whose direction is the step of `p` there. -/
theorem exists_crossing {p : ℝ² × ℝ²} {k : ℕ} (hk : k < hopLen Y p) :
    ∃ q l, IsStrip Y q ∧ l < hopLen Y q ∧ rhombAt Y p k = rhombAt Y q l ∧ mids Y p (k + 1) - mids Y p k = q.2 - q.1 := by
  have hrs := leftStep_dart hk
  have hrs' := leftStep_turn hrs
  obtain ⟨q, l, hq, hl, hr⟩ := exists_strip_of_leftStep hS ht hrs'
  have hs : dart Y q (l + 1) = ((dart Y p k).1, (dart Y p (k + 1)).1) := LeftStep.unique hS ht (hr ▸ leftStep_dart hl) hrs'
  refine ⟨q, l, hq, hl, ?_, ?_⟩
  · unfold rhombAt
    rw [hr, hs]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [step_eq p hk, ← dart_sub (X := Y) (p := q) l, hr]
    exact hrs'.2.2.2.2.2.1

/-- The two strips through a rhombus, when the step of the first is the direction of the second. -/
theorem crossing_facts {p q : ℝ² × ℝ²} (hp : IsStrip Y p) (hq : IsStrip Y q) {k l : ℕ} (hk : k < hopLen Y p) (hl : l < hopLen Y q)
    (he : rhombAt Y p k = rhombAt Y q l) (hd : mids Y p (k + 1) - mids Y p k = q.2 - q.1) :
    mids Y q (l + 1) - mids Y q l = -(p.2 - p.1) ∧ ‖mids Y p k - mids Y q l‖ ≤ 1 ∧ |inner ℝ (p.2 - p.1) (q.2 - q.1)| < 1 / 2 ∧
      stripEdges Y p ≠ stripEdges Y q := by
  have hin : |inner ℝ (p.2 - p.1) (q.2 - q.1)| < 1 / 2 := by rw [← hd]; exact (mids_step hS ht hk).2.1
  have hne : stripEdges Y p ≠ stripEdges Y q := by
    intro h
    rw [abs_inner_eq_one hS ht hp hq h] at hin
    norm_num at hin
  have hrs := leftStep_dart hk
  have hrs' := leftStep_turn hrs
  obtain ⟨q₀, l₀, hq₀, hl₀, hr⟩ := exists_strip_of_leftStep hS ht hrs'
  have hs : dart Y q₀ (l₀ + 1) = ((dart Y p k).1, (dart Y p (k + 1)).1) := LeftStep.unique hS ht (hr ▸ leftStep_dart hl₀) hrs'
  have he₀ : rhombAt Y p k = rhombAt Y q₀ l₀ := by
    unfold rhombAt
    rw [hr, hs]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hd₀ : mids Y p (k + 1) - mids Y p k = q₀.2 - q₀.1 := by
    rw [step_eq p hk, ← dart_sub (X := Y) (p := q₀) l₀, hr]
    exact hrs'.2.2.2.2.2.1
  have hqq : q₀ = q := strip_eq_of_rhombAt hS ht hq hq₀ hl hl₀ (hd₀.symm.trans hd) (he.symm.trans he₀)
  subst hqq
  have hll : l = l₀ := rhombAt_inj hS ht hq hl hl₀ (he.symm.trans he₀)
  subst hll
  refine ⟨?_, ?_, hin, hne⟩
  · rw [step_eq q₀ hl, hr, hs, ← dart_sub (X := Y) (p := p) k]
    abel
  · rw [← dist_eq_norm]
    have h1 := (abs_dist_midpt_le (dart Y p k) hrs.2.1).2
    have h2 := (abs_dist_midpt_le ((dart Y p k).2, (dart Y p (k + 1)).2) hrs'.2.1).1
    have e2 : mids Y q₀ l = midpt ((dart Y p k).2, (dart Y p (k + 1)).2) := by unfold mids; rw [hr]
    rw [e2]
    refine (dist_triangle_right _ _ (dart Y p k).2).trans ?_
    unfold mids
    rw [h1, h2]
    norm_num

/-- Two different strips have at most one rhombus in common. -/
theorem rhombAt_unique {p q : ℝ² × ℝ²} (hp : IsStrip Y p) (hq : IsStrip Y q) (hne : stripEdges Y p ≠ stripEdges Y q) {k k' l l' : ℕ}
    (hk : k < hopLen Y p) (hk' : k' < hopLen Y p) (hl : l < hopLen Y q) (hl' : l' < hopLen Y q)
    (he : rhombAt Y p k = rhombAt Y q l) (he' : rhombAt Y p k' = rhombAt Y q l') : k = k' ∧ l = l' := by
  have h1 := Erdos99.tracks_cross_at_most_once_of_separated hS ht (hp.stripEdges_mem hS ht) (hq.stripEdges_mem hS ht) hne
  rw [Finset.card_le_one] at h1
  have h2 := h1 (rhombAt Y p k) (Finset.mem_filter.2 ⟨rhombAt_mem hk, crosses_rhombAt p hk, he ▸ crosses_rhombAt q hl⟩)
    (rhombAt Y p k') (Finset.mem_filter.2 ⟨rhombAt_mem hk', crosses_rhombAt p hk', he' ▸ crosses_rhombAt q hl'⟩)
  exact ⟨rhombAt_inj hS ht hp hk hk' h2, rhombAt_inj hS ht hq hl hl' (he.symm.trans (h2.trans he'))⟩

end Sep

section Geo

theorem cross_dir {p : ℝ² × ℝ²} {φ : ℝ} (hφ : p.1 - p.2 = J (e φ)) (w : ℝ²) : cross (p.2 - p.1) w = inner ℝ (e φ) w := by
  have h1 : p.2 - p.1 = -J (e φ) := by rw [← hφ, neg_sub]
  rw [h1, ← inner_J_left, J_neg, J_J, neg_neg]

/-- The support function of a polygon in the direction of the outer normal of a side. -/
theorem supportFn_side {X : Finset ℝ²} {a b : ℝ²} {φ : ℝ} (hs : IsSide X a b) (hd : b - a = J (e φ)) :
    supportFn (X : Set ℝ²) (e φ) = inner ℝ (e φ) a ∧ inner ℝ (e φ) b = inner ℝ (e φ) a ∧
      ∀ x ∈ convexHull ℝ (X : Set ℝ²), inner ℝ (e φ) x ≤ inner ℝ (e φ) a := by
  have key : ∀ x ∈ convexHull ℝ (X : Set ℝ²), inner ℝ (e φ) x ≤ inner ℝ (e φ) a := by
    intro x hx
    have h1 := cross_nonneg_of_mem_hull hs hx
    rw [hd, ← inner_J_left, J_J, inner_neg_left, inner_sub_right] at h1
    linarith
  have ha : a ∈ (X : Set ℝ²) := hs.1
  refine ⟨le_antisymm ?_ ?_, ?_, key⟩
  · refine Erdos99Lean.supportFn_le ⟨a, ha⟩ fun x hx => ?_
    rw [real_inner_comm]
    exact key x (subset_convexHull ℝ _ hx)
  · have h1 := Erdos99Lean.inner_le_supportFn X.finite_toSet.isBounded ha (e φ)
    rwa [real_inner_comm] at h1
  · have h1 : b = a + J (e φ) := by rw [← hd]; abel
    rw [h1, inner_add_right, inner_J_self, add_zero]

theorem inner_midpt {v : ℝ²} {p : ℝ² × ℝ²} (h : inner ℝ v p.1 = (inner ℝ v p.2 : ℝ)) : inner ℝ v (midpt p) = (inner ℝ v p.2 : ℝ) := by
  unfold midpt
  rw [real_inner_smul_right, inner_add_right, h]
  ring

end Geo

section InRing

variable {n : ℕ} {A X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : Ring n A X o R δ)
include h

theorem tan_small : 3 * (tanB R δ + 2) ≤ R - δ - 1 / 2 := by
  linarith [h.tanB_le, h.round.small, h.round.big, h.round.nonneg]

/-- **Lemma 1.23 (c):** of the two strips through a rhombus one at most is a boundary strip. -/
theorem not_bdry_of_cross {p q : ℝ² × ℝ²} (hp : IsStrip (core A) p) (hq : IsStrip (core A) q) {k l : ℕ}
    (hk : k < hopLen (core A) p) (hl : l < hopLen (core A) q) (he : rhombAt (core A) p k = rhombAt (core A) q l)
    (hd : mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1) (hb : Bdry A X p) : ¬ Bdry A X q := by
  intro hb'
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨-, hmm, hin, -⟩ := crossing_facts hS ht hp hq hk hl he hd
  have hτ0 : 0 ≤ tanB R δ := by
    unfold tanB
    have := h.round.nonneg
    positivity
  have h1 := h.tan_le hp hb hk.le
  have h2 := h.tan_le hq hb' hl.le
  have h3 := (h.mids_ring hp k).2.2
  have hmm' : ‖(mids (core A) p k - o) - (mids (core A) q l - o)‖ ≤ 2 := by
    rw [sub_sub_sub_cancel_right]
    linarith
  have h4 := not_both_tangential (hp.norm_dir hS ht) (hq.norm_dir hS ht) hτ0
    (by linarith [h.round.small, h.round.big, h.round.nonneg]) h3 hmm' h1 h2 (tan_small h)
  exact absurd hin (not_lt.2 h4)

omit h in
/-- Along a connecting strip the height over its first side rises from the support function of the cell to that of `F`. -/
theorem thick_eq {p : ℝ² × ℝ²} {φ : ℝ} (hp : IsConn A X p) (hφ : p.1 - p.2 = J (e φ)) :
    thick A X φ = inner ℝ (e φ) (mids (core A) p (hopLen (core A) p) - mids (core A) p 0) ∧
      supportFn (X : Set ℝ²) (e φ) = inner ℝ (e φ) (mids (core A) p 0) := by
  obtain ⟨hp0, hs, he⟩ := hp
  have he' : IsSide (diamPoints A) (hopEnd (core A) p).2 (hopEnd (core A) p).1 := he
  have hd : (hopEnd (core A) p).1 - (hopEnd (core A) p).2 = J (e φ) := by
    rw [← neg_sub (hopEnd (core A) p).2, hopEnd_sub, neg_sub, hφ]
  obtain ⟨a1, a2, -⟩ := supportFn_side hs hφ
  obtain ⟨b1, b2, -⟩ := supportFn_side he' hd
  have c1 : inner ℝ (e φ) (mids (core A) p 0) = (inner ℝ (e φ) p.2 : ℝ) := inner_midpt a2
  have c2 : inner ℝ (e φ) (mids (core A) p (hopLen (core A) p)) = (inner ℝ (e φ) (hopEnd (core A) p).2 : ℝ) := by
    unfold mids
    rw [hp0.dart_hopLen]
    exact inner_midpt b2
  unfold thick
  rw [inner_sub_right, a1, b1, c1, c2]
  exact ⟨rfl, rfl⟩

end InRing

end StripsThick

open StripsThick in
/-- **(1.37), exact.** -/
theorem stripThick : StripThick := by
  refine ⟨0, fun n A X o R δ h _ p φ hp hφ => ?_⟩
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hp0 := hp.1
  have hb : Bdry A X p := Or.inl (Or.inr hp.2.1)
  have ex : ∀ k, k < hopLen (core A) p → ∃ q, IsStrip (core A) q ∧ ∃ l < hopLen (core A) q,
      rhombAt (core A) p k = rhombAt (core A) q l ∧ mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1 := by
    intro k hk
    obtain ⟨q, l, h1, h2, h3, h4⟩ := exists_crossing hS ht hk
    exact ⟨q, h1, l, h2, h3, h4⟩
  choose! f hf using ex
  have himg : crossSet A X p = (Finset.range (hopLen (core A) p)).image f := by
    ext q
    unfold crossSet
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨h1, -, -, k, hk, l, hl, he, hd⟩
      obtain ⟨g1, l', hl', g2, g3⟩ := hf k hk
      refine ⟨k, Finset.mem_range.2 hk, ?_⟩
      exact strip_eq_of_rhombAt hS ht (mem_innerStrips.1 h1).1 g1 hl hl' (g3.symm.trans hd) (he.symm.trans g2)
    · rintro ⟨k, hk, rfl⟩
      have hk := Finset.mem_range.1 hk
      obtain ⟨g1, l', hl', g2, g3⟩ := hf k hk
      have h1 : f k ∈ innerStrips A X := mem_innerStrips.2 ⟨g1, not_bdry_of_cross h hp0 g1 hk hl' g2 g3 hb⟩
      exact ⟨h1, hp, h1, k, hk, l', hl', g2, g3⟩
  have hinj : Set.InjOn f (Finset.range (hopLen (core A) p) : Set ℕ) := by
    intro k hk k' hk' hkk
    have hk := Finset.mem_range.1 (Finset.mem_coe.1 hk)
    have hk' := Finset.mem_range.1 (Finset.mem_coe.1 hk')
    obtain ⟨g1, l, hl, g2, g3⟩ := hf k hk
    obtain ⟨-, l', hl', g2', -⟩ := hf k' hk'
    rw [← hkk] at hl' g2'
    exact (rhombAt_unique hS ht hp0 g1 (crossing_facts hS ht hp0 g1 hk hl g2 g3).2.2.2 hk hk' hl hl' g2 g2').1
  refine ⟨?_, ?_, ?_⟩
  · rw [himg, Finset.sum_image hinj, (thick_eq hp hφ).1, ← Finset.sum_range_sub, inner_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [(hf k (Finset.mem_range.1 hk)).2.choose_spec.2.2]
  · intro q hq
    rw [himg] at hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
    have hk := Finset.mem_range.1 hk
    rw [← (hf k hk).2.choose_spec.2.2, ← cross_dir hφ]
    exact (mids_step hS ht hk).2.2
  · rw [himg, Finset.card_image_of_injOn hinj, Finset.card_range]

end E99Hoop.Corner
