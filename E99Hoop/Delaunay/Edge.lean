module

public import E99Hoop.Delaunay.Exist

@[expose] public section

/-!
# Delaunay library 5: edges (Lean push HDEL)

- `IsDelaunay.exists_across` (L6): across a side `a b` of a triangle of `𝒯` that isn't a side of the hull (some point of `Y` lies beyond it)
  there is a triangle of `𝒯` with the side `b a`, on the other side.
- `IsDelaunay.existsUnique_across`: it is the only other triangle with the corners `a`, `b`. So an inner edge is in exactly two triangles.
- `IsDelaunay.edge_unique`: a directed edge (the triangle on its left) belongs to one triangle only.
- `dE T`: the three directed edges of a triangle, run counterclockwise; `bdry 𝒮`: the directed edges of a region `𝒮` whose reverse isn't
  one of `𝒮`.
- `IsDelaunay.sum_dE_eq_sum_bdry` (L7): for an odd edge function the sum over all edges of the triangles of a region is the sum over
  `bdry 𝒮`; `IsDelaunay.hull_of_mem_bdry`: for all of `𝒯` these are sides of the hull.
Degenerate cases: a point of `Y` on an edge is impossible (`DTri.corner_of_mem`), four points on one circle are allowed, a hull side
that holds further points of `Y` is allowed (its pieces are edges).
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

noncomputable section

/-- A point of a closed triangle that is neither inside nor a corner lies on an open side. -/
theorem TriOf.exists_edge {T : Finset ℝ²} {a b c x : ℝ²} (h : TriOf T a b c) (hx : x ∈ convexHull ℝ (T : Set ℝ²))
    (hi : x ∉ interior (convexHull ℝ (T : Set ℝ²))) (hc : x ∉ T) :
    ∃ (p q r : ℝ²) (l : ℝ), TriOf T p q r ∧ 0 < l ∧ l < 1 ∧ x = (1 - l) • p + l • q := by
  have key : ∀ {a b c : ℝ²}, TriOf T a b c → 0 ≤ ori b c x → 0 ≤ ori c a x → ori a b x = 0 →
      ∃ (p q r : ℝ²) (l : ℝ), TriOf T p q r ∧ 0 < l ∧ l < 1 ∧ x = (1 - l) • p + l • q := by
    intro a b c h h1 h2 h0
    obtain ⟨hab, -, -⟩ := ne_of_ori_pos h.2
    obtain ⟨m, hm⟩ := exists_param hab h0
    rw [hm, ori_comb2 _ _ _ _ (by ring)] at h1 h2
    rw [ori_rotate, ori_left, mul_zero, add_zero] at h1
    rw [ori_right, ori_rotate', mul_zero, zero_add] at h2
    have m0 : 0 ≤ m := nonneg_of_mul_nonneg_left h2 h.2
    have m1 : 0 ≤ 1 - m := nonneg_of_mul_nonneg_left h1 h.2
    refine ⟨a, b, c, m, h, m0.lt_of_ne ?_, (sub_nonneg.1 m1).lt_of_ne ?_, hm⟩
    · rintro rfl
      exact hc (by rw [hm]; simpa using h.ha)
    · rintro rfl
      exact hc (by rw [hm]; simpa using h.hb)
  obtain ⟨h1, h2, h3⟩ := h.mem_hull.1 hx
  rw [h.mem_int] at hi
  rcases h1.eq_or_lt with k1 | k1
  · exact key h h2 h3 k1.symm
  rcases h2.eq_or_lt with k2 | k2
  · exact key h.rotate h3 h1 k2.symm
  rcases h3.eq_or_lt with k3 | k3
  · exact key h.rotate.rotate h1 h2 k3.symm
  exact absurd ⟨k1, k2, k3⟩ hi

/-- Two chords on one line, neither with an end strictly inside the other circle, with a common inner point: they are equal. -/
theorem chords_eq {a b p q O O' x : ℝ²} {r r' m l : ℝ} (hab : a ≠ b) (hpq : p ≠ q) (ha : dist a O = r) (hb : dist b O = r)
    (hp : dist p O' = r') (hq : dist q O' = r') (hpO : r ≤ dist p O) (hqO : r ≤ dist q O) (haO : r' ≤ dist a O') (hbO : r' ≤ dist b O')
    (hm0 : 0 < m) (hm1 : m < 1) (hl0 : 0 < l) (hl1 : l < 1) (hx : x = (1 - m) • a + m • b) (hx' : x = (1 - l) • p + l • q)
    (hpl : ori a b p = 0) (hql : ori a b q = 0) : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  obtain ⟨s, hs⟩ := exists_param hab hpl
  obtain ⟨t, ht⟩ := exists_param hab hql
  have hr : 0 ≤ r := by rw [← ha]; exact dist_nonneg
  have hr' : 0 ≤ r' := by rw [← hp]; exact dist_nonneg
  have hinj : ∀ u v : ℝ, (1 - u) • a + u • b = (1 - v) • a + v • b → u = v := by
    intro u v h
    have h1 : (u - v) • (b - a) = 0 := by
      have : (u - v) • (b - a) = ((1 - u) • a + u • b) - ((1 - v) • a + v • b) := by module
      rw [this, h, sub_self]
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd (sub_eq_zero.1 h2).symm hab
  have hst : m = (1 - l) * s + l * t := by
    apply hinj
    rw [← hx, hx', hs, ht]
    module
  have hs' : ¬ (0 < s ∧ s < 1) := by
    rw [← chord_lt hab ha hb, ← hs, not_lt]
    gcongr
  have ht' : ¬ (0 < t ∧ t < 1) := by
    rw [← chord_lt hab ha hb, ← ht, not_lt]
    gcongr
  have hne : t - s ≠ 0 := by
    intro h
    apply hpq
    rw [hs, ht, sub_eq_zero.1 h]
  -- the parameters of `a` and `b` on the chord `p q`
  have aux : ∀ κ : ℝ, (1 - κ) • p + κ • q = (1 - ((1 - κ) * s + κ * t)) • a + ((1 - κ) * s + κ * t) • b := by
    intro κ
    rw [hs, ht]
    module
  have ea : a = (1 - (0 - s) / (t - s)) • p + ((0 - s) / (t - s)) • q := by
    have e : (1 - (0 - s) / (t - s)) * s + (0 - s) / (t - s) * t = 0 := by
      field_simp
      ring
    rw [aux, e]
    simp
  have eb : b = (1 - (1 - s) / (t - s)) • p + ((1 - s) / (t - s)) • q := by
    have e : (1 - (1 - s) / (t - s)) * s + (1 - s) / (t - s) * t = 1 := by
      field_simp
      ring
    rw [aux, e]
    simp
  have ha' : ¬ (0 < (0 - s) / (t - s) ∧ (0 - s) / (t - s) < 1) := by
    rw [← chord_lt hpq hp hq, ← ea, not_lt]
    gcongr
  have hb' : ¬ (0 < (1 - s) / (t - s) ∧ (1 - s) / (t - s) < 1) := by
    rw [← chord_lt hpq hp hq, ← eb, not_lt]
    gcongr
  have fin : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    rcases le_or_gt s 0 with s0 | s0
    · have t1 : 1 ≤ t := by
        by_contra hlt
        have t0 : t ≤ 0 := by
          by_contra h0
          exact ht' ⟨not_le.1 h0, not_le.1 hlt⟩
        have := mul_nonneg (sub_pos.2 hl1).le (neg_nonneg.2 s0)
        have := mul_nonneg hl0.le (neg_nonneg.2 t0)
        linarith
      have hd : 0 < t - s := by linarith
      left
      constructor
      · by_contra hs0
        have : s < 0 := lt_of_le_of_ne s0 hs0
        exact ha' ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
      · by_contra ht1
        have : 1 < t := lt_of_le_of_ne t1 (Ne.symm ht1)
        exact hb' ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
    · have s1 : 1 ≤ s := by
        by_contra hlt
        exact hs' ⟨s0, not_le.1 hlt⟩
      have t0 : t ≤ 0 := by
        by_contra h0
        have t1 : 1 ≤ t := by
          by_contra hlt
          exact ht' ⟨not_le.1 h0, not_le.1 hlt⟩
        have := mul_nonneg (sub_pos.2 hl1).le (sub_nonneg.2 s1)
        have := mul_nonneg hl0.le (sub_nonneg.2 t1)
        linarith
      have hd : t - s < 0 := by linarith
      right
      constructor
      · by_contra hs1
        have : 1 < s := lt_of_le_of_ne s1 (Ne.symm hs1)
        exact hb' ⟨div_pos_of_neg_of_neg (by linarith) hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
      · by_contra ht0
        have : t < 0 := lt_of_le_of_ne t0 ht0
        exact ha' ⟨div_pos_of_neg_of_neg (by linarith) hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
  rcases fin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    exact ⟨by rw [hs]; simp, by rw [ht]; simp⟩
  · right
    exact ⟨by rw [hs]; simp, by rw [ht]; simp⟩

/-- A second Delaunay triangle, with interior disjoint from the first, that holds an inner point of a side has the same side. -/
theorem DTri.across {Y S T : Finset ℝ²} {a b c x : ℝ²} {m : ℝ} (hS : DTri Y S) (hT : DTri Y T)
    (hd : Disjoint (interior (convexHull ℝ (S : Set ℝ²))) (interior (convexHull ℝ (T : Set ℝ²)))) (h : TriOf S a b c)
    (hm0 : 0 < m) (hm1 : m < 1) (hx : x = (1 - m) • a + m • b) (hxT : x ∈ convexHull ℝ (T : Set ℝ²)) :
    ∃ d, TriOf T b a d := by
  obtain ⟨a', b', c', hT0⟩ := hT.exists_triOf
  obtain ⟨hab, -, -⟩ := ne_of_ori_pos h.2
  obtain ⟨O, r, hr, hO⟩ := h.circum
  obtain ⟨O', r', hr', hO'⟩ := hT0.circum
  have hsubS := subset_convexHull ℝ (S : Set ℝ²)
  have hsubT := subset_convexHull ℝ (T : Set ℝ²)
  have hxS : x ∈ convexHull ℝ (S : Set ℝ²) := by
    rw [hx]
    exact convex_convexHull ℝ _ (hsubS h.ha) (hsubS h.hb) (by linarith) hm0.le (by ring)
  have hneg : ∀ t ∈ T, ori a b t ≤ 0 := by
    intro t ht
    by_contra hlt
    exact Set.not_disjoint_iff_nonempty_inter.2 (inter_of_edge h hm0 hm1 hx (convex_convexHull ℝ _) hT0.int_nonempty hxT (hsubT ht)
      (not_le.1 hlt)) hd
  have hxi : x ∉ interior (convexHull ℝ (T : Set ℝ²)) := by
    intro hxi
    refine Set.not_disjoint_iff_nonempty_inter.2 ?_ hd
    rw [inter_comm]
    exact interior_inter_of_mem (convex_convexHull ℝ _) h.int_nonempty hxi hxS
  have hxr : dist x O ^ 2 < r ^ 2 := by
    rw [hx]
    exact (chord_lt hab (hO a h.ha) (hO b h.hb)).2 ⟨hm0, hm1⟩
  have hxT' : x ∉ T := by
    intro hxT'
    have := hS.2 O r hO x (hT.sub hxT')
    have : r ^ 2 ≤ dist x O ^ 2 := by gcongr
    linarith
  obtain ⟨p, q, e, l, hT1, l0, l1, hl⟩ := hT0.exists_edge hxT hxi hxT'
  obtain ⟨hpq, -, -⟩ := ne_of_ori_pos hT1.2
  have h0 : ori a b x = 0 := by rw [hx, ori_comb2 _ _ _ _ (by ring)]; simp
  rw [hl, ori_comb2 _ _ _ _ (by ring)] at h0
  have np := hneg p hT1.ha
  have nq := hneg q hT1.hb
  have n1 := mul_nonneg (sub_pos.2 l1).le (neg_nonneg.2 np)
  have n2 := mul_nonneg l0.le (neg_nonneg.2 nq)
  have zp : ori a b p = 0 := (mul_eq_zero.1 (show (1 - l) * ori a b p = 0 by linarith)).resolve_left (by linarith)
  have zq : ori a b q = 0 := (mul_eq_zero.1 (show l * ori a b q = 0 by linarith)).resolve_left l0.ne'
  rcases chords_eq hab hpq (hO a h.ha) (hO b h.hb) (hO' p hT1.ha) (hO' q hT1.hb) (hS.2 O r hO p (hT.sub hT1.ha))
    (hS.2 O r hO q (hT.sub hT1.hb)) (hT.2 O' r' hO' a (hS.sub h.ha)) (hT.2 O' r' hO' b (hS.sub h.hb)) hm0 hm1 l0 l1 hx hl zp zq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hT1.2 (not_lt.2 (hneg e hT1.hc))
  · exact ⟨e, hT1⟩

namespace IsDelaunay

variable {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

theorem exists_triOf (h : IsDelaunay Y 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) : ∃ a b c, TriOf T a b c := (h.dtri hT).exists_triOf

theorem eq_of_inter (h : IsDelaunay Y 𝒯) {S T : Finset ℝ²} (hS : S ∈ 𝒯) (hT : T ∈ 𝒯)
    (hne : (interior (convexHull ℝ (S : Set ℝ²)) ∩ interior (convexHull ℝ (T : Set ℝ²))).Nonempty) : S = T := by
  by_contra hST
  exact Set.not_disjoint_iff_nonempty_inter.2 hne (h.disj S hS T hT hST)

/-- A directed edge belongs to one triangle. -/
theorem edge_unique (h : IsDelaunay Y 𝒯) {S T : Finset ℝ²} (hS : S ∈ 𝒯) (hT : T ∈ 𝒯) {a b c d : ℝ²} (h1 : TriOf S a b c)
    (h2 : TriOf T a b d) : S = T := by
  apply h.eq_of_inter hS hT
  have hsub := subset_convexHull ℝ (T : Set ℝ²)
  refine inter_of_edge h1 (m := 1 / 2) (by norm_num) (by norm_num) rfl (convex_convexHull ℝ _) h2.int_nonempty ?_ (hsub h2.hc) h2.2
  exact convex_convexHull ℝ _ (hsub h2.ha) (hsub h2.hb) (by norm_num) (by norm_num) (by norm_num)

/-- **L6.** Across a side that isn't a side of the hull lies another triangle. -/
theorem exists_across (h : IsDelaunay Y 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) {a b c : ℝ²} (h1 : TriOf T a b c)
    (hy : ∃ y ∈ convexHull ℝ (Y : Set ℝ²), ori a b y < 0) : ∃ T' ∈ 𝒯, ∃ d, TriOf T' b a d := by
  classical
  obtain ⟨y, hyY, hy0⟩ := hy
  set x : ℝ² := (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b with hx
  suffices hs : ∃ T' ∈ 𝒯, T' ≠ T ∧ x ∈ convexHull ℝ (T' : Set ℝ²) by
    obtain ⟨T', hT', hne, hxT'⟩ := hs
    obtain ⟨d, hd⟩ := (h.dtri hT).across (h.dtri hT') (h.disj T hT T' hT' hne.symm) h1 (by norm_num) (by norm_num) hx hxT'
    exact ⟨T', hT', d, hd⟩
  by_contra hcon
  push Not at hcon
  have hWc : IsClosed (⋃ T' ∈ 𝒯.erase T, convexHull ℝ (T' : Set ℝ²)) :=
    (𝒯.erase T).finite_toSet.isClosed_biUnion fun T' _ => T'.finite_toSet.isClosed_convexHull ℝ
  have hxW : x ∈ (⋃ T' ∈ 𝒯.erase T, convexHull ℝ (T' : Set ℝ²))ᶜ := by
    intro hx'
    obtain ⟨T', hT', hxT'⟩ := mem_iUnion₂.1 hx'
    exact hcon T' (Finset.mem_of_mem_erase hT') (Finset.ne_of_mem_erase hT') hxT'
  obtain ⟨η, hη, hmv⟩ := exists_move hWc.isOpen_compl hxW (y - x)
  set t := min η 1 with ht
  have ht0 : 0 < t := lt_min hη one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have hw := hmv t (by rw [abs_of_pos ht0]; exact min_le_left _ _)
  have hsub := subset_convexHull ℝ (Y : Set ℝ²)
  have haY : a ∈ Y := (h.dtri hT).sub h1.ha
  have hbY : b ∈ Y := (h.dtri hT).sub h1.hb
  have hxY : x ∈ convexHull ℝ (Y : Set ℝ²) :=
    convex_convexHull ℝ _ (hsub haY) (hsub hbY) (by norm_num) (by norm_num) (by norm_num)
  have hwY : x + t • (y - x) ∈ convexHull ℝ (Y : Set ℝ²) := by
    have : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [this]
    exact convex_convexHull ℝ _ hxY hyY (by linarith) ht0.le (by ring)
  rw [← h.cover] at hwY
  obtain ⟨T', hT', hwT'⟩ := mem_iUnion₂.1 hwY
  by_cases hTT : T' = T
  · subst hTT
    have h2 := (h1.mem_hull.1 hwT').1
    have h0 : ori a b x = 0 := by rw [hx, ori_comb2 _ _ _ _ (by ring)]; simp
    rw [ori_toward, h0, mul_zero, zero_add] at h2
    linarith [mul_neg_of_pos_of_neg ht0 hy0]
  · exact hw (mem_iUnion₂.2 ⟨T', Finset.mem_erase.2 ⟨hTT, hT'⟩, hwT'⟩)

/-- **L6.** An edge that isn't a side of the hull is in exactly one triangle besides `T`. -/
theorem existsUnique_across (h : IsDelaunay Y 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) {a b c : ℝ²} (h1 : TriOf T a b c)
    (hy : ∃ y ∈ convexHull ℝ (Y : Set ℝ²), ori a b y < 0) : ∃! T', T' ∈ 𝒯 ∧ T' ≠ T ∧ a ∈ T' ∧ b ∈ T' := by
  obtain ⟨T', hT', d, hd⟩ := h.exists_across hT h1 hy
  refine ⟨T', ⟨hT', ?_, hd.hb, hd.ha⟩, ?_⟩
  · rintro rfl
    have h2 := h1.2
    have h3 := hd.2
    rcases hd.mem_iff.1 h1.hc with rfl | rfl | rfl
    · simp at h2
    · simp at h2
    · rw [ori_swap] at h3
      linarith
  · rintro S ⟨hS, hne, haS, hbS⟩
    obtain ⟨p, q, r, hS0⟩ := h.exists_triOf hS
    obtain ⟨e, he | he⟩ := exists_triOf_edge hS0 haS hbS (ne_of_ori_pos h1.2).1
    · exact absurd (h.edge_unique hS hT he h1) hne
    · exact h.edge_unique hS hT' he hd

end IsDelaunay

open Classical in
/-- The directed edges of a triangle, run counterclockwise. -/
def dE (T : Finset ℝ²) : Finset (ℝ² × ℝ²) := (T ×ˢ T).filter fun e => ∃ c ∈ T, 0 < ori e.1 e.2 c

theorem TriOf.mem_dE {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) {e : ℝ² × ℝ²} :
    e ∈ dE T ↔ ∃ d, TriOf T e.1 e.2 d := by
  rw [dE, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, d, hd, hpos⟩
    obtain ⟨hne, -, -⟩ := ne_of_ori_pos hpos
    obtain ⟨r, hr | hr⟩ := exists_triOf_edge h h1 h2 hne
    · exact ⟨r, hr⟩
    · exfalso
      have h3 := hr.2
      rw [ori_swap] at h3
      rcases hr.mem_iff.1 hd with e1 | e1 | e1 <;> rw [e1] at hpos
      · simp at hpos
      · simp at hpos
      · linarith
  · rintro ⟨d, hd⟩
    exact ⟨⟨hd.ha, hd.hb⟩, d, hd.hc, hd.2⟩

theorem TriOf.dE_eq {T : Finset ℝ²} {a b c : ℝ²} [DecidableEq (ℝ² × ℝ²)] (h : TriOf T a b c) : dE T = {(a, b), (b, c), (c, a)} := by
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  ext ⟨p, q⟩
  rw [h.mem_dE]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨d, hd⟩
    have hpos := hd.2
    have h1 := h.2
    have h2 : ori b a c < 0 := by rw [ori_swap]; linarith
    have h3 : ori c b a < 0 := by rw [ori_swap, ori_rotate]; linarith
    have h4 : ori a c b < 0 := by rw [ori_swap, ori_rotate']; linarith
    rcases h.mem_iff.1 hd.ha with rfl | rfl | rfl <;> rcases h.mem_iff.1 hd.hb with rfl | rfl | rfl <;>
      rcases h.mem_iff.1 hd.hc with rfl | rfl | rfl <;> simp_all <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, h⟩
    · exact ⟨_, h.rotate⟩
    · exact ⟨_, h.rotate.rotate⟩

/-- The sum over the three directed edges. -/
theorem TriOf.sum_dE {M : Type*} [AddCommMonoid M] {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) (g : ℝ² → ℝ² → M) :
    ∑ e ∈ dE T, g e.1 e.2 = g a b + g b c + g c a := by
  classical
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  rw [h.dE_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simp [hbc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h' => absurd h' hab, fun h' => absurd h'.symm hca⟩

open Classical in
/-- All directed edges of a region. -/
def edges (𝒮 : Finset (Finset ℝ²)) : Finset (ℝ² × ℝ²) := 𝒮.biUnion dE

open Classical in
/-- The boundary of a region: the directed edges whose reverse isn't an edge of the region. The region is on their left. -/
def bdry (𝒮 : Finset (Finset ℝ²)) : Finset (ℝ² × ℝ²) := (edges 𝒮).filter fun e => (e.2, e.1) ∉ edges 𝒮

namespace IsDelaunay

variable {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)}

theorem mem_edges (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {e : ℝ² × ℝ²} : e ∈ edges 𝒮 ↔ ∃ T ∈ 𝒮, ∃ d, TriOf T e.1 e.2 d := by
  rw [edges, Finset.mem_biUnion]
  constructor
  · rintro ⟨T, hT, he⟩
    obtain ⟨a, b, c, h1⟩ := h.exists_triOf (h𝒮 hT)
    exact ⟨T, hT, h1.mem_dE.1 he⟩
  · rintro ⟨T, hT, d, hd⟩
    exact ⟨T, hT, hd.mem_dE.2 ⟨d, hd⟩⟩

/-- **L7.** For an odd edge function `g` the inner edges of a region cancel. -/
theorem sum_dE_eq_sum_bdry {M : Type*} [AddCommGroup M] (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (g : ℝ² → ℝ² → M)
    (hg : ∀ a b, g b a = -g a b) : ∑ T ∈ 𝒮, ∑ e ∈ dE T, g e.1 e.2 = ∑ e ∈ bdry 𝒮, g e.1 e.2 := by
  classical
  have hdis : (𝒮 : Set (Finset ℝ²)).PairwiseDisjoint dE := by
    intro S hS T hT hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e heS heT
    obtain ⟨a, b, c, h1⟩ := h.exists_triOf (h𝒮 hS)
    obtain ⟨a', b', c', h2⟩ := h.exists_triOf (h𝒮 hT)
    obtain ⟨d, hd⟩ := h1.mem_dE.1 heS
    obtain ⟨d', hd'⟩ := h2.mem_dE.1 heT
    exact hne (h.edge_unique (h𝒮 hS) (h𝒮 hT) hd hd')
  rw [← Finset.sum_biUnion hdis]
  change ∑ e ∈ edges 𝒮, g e.1 e.2 = _
  rw [← Finset.sum_filter_add_sum_filter_not (edges 𝒮) (fun e => (e.2, e.1) ∉ edges 𝒮)]
  change ∑ e ∈ bdry 𝒮, g e.1 e.2 + _ = _
  rw [add_eq_left]
  refine Finset.sum_involution (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
  · intro e _
    rw [hg e.1 e.2, add_neg_cancel]
  · intro e he _ heq
    obtain ⟨T, hT, d, hd⟩ := (h.mem_edges h𝒮).1 (Finset.mem_filter.1 he).1
    exact (ne_of_ori_pos hd.2).1 (congrArg Prod.snd heq)
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    rw [Finset.mem_filter]
    exact ⟨not_not.1 h2, not_not.2 h1⟩
  · intro e _
    rfl

/-- The boundary edges of the whole triangulation are sides of the hull. -/
theorem hull_of_mem_bdry (h : IsDelaunay Y 𝒯) {e : ℝ² × ℝ²} (he : e ∈ bdry 𝒯) :
    ∀ y ∈ convexHull ℝ (Y : Set ℝ²), 0 ≤ ori e.1 e.2 y := by
  classical
  intro y hy
  by_contra hlt
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
  obtain ⟨T, hT, d, hd⟩ := (h.mem_edges subset_rfl).1 h1
  obtain ⟨T', hT', d', hd'⟩ := h.exists_across hT hd ⟨y, hy, not_le.1 hlt⟩
  exact h2 ((h.mem_edges subset_rfl).2 ⟨T', hT', d', hd'⟩)

/-- A boundary edge of a region: its triangle is in the region, and the triangle across, if there is one, isn't. -/
theorem mem_bdry (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {e : ℝ² × ℝ²} : e ∈ bdry 𝒮 ↔
    (∃ T ∈ 𝒮, ∃ d, TriOf T e.1 e.2 d) ∧ ∀ T ∈ 𝒯, ∀ d, TriOf T e.2 e.1 d → T ∉ 𝒮 := by
  classical
  rw [bdry, Finset.mem_filter, h.mem_edges h𝒮, h.mem_edges h𝒮]
  refine and_congr_right fun _ => ⟨fun h1 T _ d hd hTS => h1 ⟨T, hTS, d, hd⟩, ?_⟩
  rintro h1 ⟨T, hT, d, hd⟩
  exact h1 T (h𝒮 hT) d hd hT

end IsDelaunay

end

end E99Hoop
