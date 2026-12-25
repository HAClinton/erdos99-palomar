module

public import E99Hoop.Delaunay.Middle

@[expose] public section

/-!
# Delaunay library 7: the number of triangles (Lean push HDEL)

`IsDelaunay.card_eq` (L8): `|𝒯| + k + 2 = 2|Y|`, `k` the number of points of `Y` on the boundary of the hull of `Y`. Proof by middle vertices:
an inner point of `Y` is entered in both directions `±d`, a boundary point in one, the two extreme points across `d` in none.
Degenerate cases: points of `Y` inside a hull side are boundary points and count in `k`; no condition on circles.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

noncomputable section

/-- A supporting functional at a point that isn't an inner point. -/
theorem exists_support {K : Set ℝ²} (hK : Convex ℝ K) (hi : (interior K).Nonempty) {v : ℝ²} (hv : v ∉ interior K) :
    ∃ f : ℝ² →L[ℝ] ℝ, (∀ a ∈ K, f v ≤ f a) ∧ ∀ a ∈ interior K, f v < f a := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK.interior isOpen_interior hv
  refine ⟨f, fun a ha => ?_, hf⟩
  have hcl : a ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure ha
  have hsub : closure (interior K) ⊆ {x | f v ≤ f x} :=
    closure_minimal (fun x hx => (hf x hx).le) (isClosed_le continuous_const f.continuous)
  exact hsub hcl

theorem ori_dir (v d y : ℝ²) : ori v (v + d) y = cross d (y - v) := by
  rw [ori, add_sub_cancel_left]

theorem exists_smul_of_cross {d w : ℝ²} (hd : d ≠ 0) (h : cross d w = 0) : ∃ τ : ℝ, w = τ • d := by
  obtain ⟨m, hm⟩ := exists_param (a := 0) (b := d) (x := w) hd.symm (by simpa [ori] using h)
  exact ⟨m, by simpa using hm⟩

/-- Across `d` the point `v` is extreme in `Y`. -/
def Extreme (Y : Finset ℝ²) (d v : ℝ²) : Prop := (∀ y ∈ Y, 0 ≤ cross d (y - v)) ∨ ∀ y ∈ Y, cross d (y - v) ≤ 0

/-- From an extreme point no step along `d` leads into the hull. -/
theorem extreme_not_mem {Y : Finset ℝ²} {d v : ℝ²} (hv : v ∈ Y) (hd : GenDir Y d) (hd0 : d ≠ 0) (h : Extreme Y d v) {t : ℝ}
    (ht : t ≠ 0) : v + t • d ∉ convexHull ℝ (Y : Set ℝ²) := by
  classical
  have key : ∀ e : ℝ², GenDir Y e → e ≠ 0 → (∀ y ∈ Y, 0 ≤ cross e (y - v)) → ∀ t : ℝ, t ≠ 0 →
      v + t • e ∉ convexHull ℝ (Y : Set ℝ²) := by
    intro e he he0 hall t ht hmem
    have hY : (Y : Set ℝ²) = insert v ((Y.erase v : Finset ℝ²) : Set ℝ²) := by
      rw [← Finset.coe_insert, Finset.insert_erase hv]
    have hcz : cross e (v + t • e - v) = 0 := by
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hne : v + t • e ≠ v := by
      intro h'
      rw [add_eq_left] at h'
      exact (smul_ne_zero ht he0) h'
    rcases (Y.erase v).eq_empty_or_nonempty with h0 | h0
    · rw [hY, h0] at hmem
      simp only [Finset.coe_empty, insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hmem
      exact hne hmem
    · rw [hY, convexHull_insert (by exact_mod_cast h0), mem_convexJoin] at hmem
      obtain ⟨p, hp, w, hw, s, l, hs, hl, hsl, hx⟩ := hmem
      rw [mem_singleton_iff] at hp
      subst hp
      have hw0 : 0 < cross e (w - p) := by
        rw [← ori_dir]
        refine convexHull_min ?_ (convex_ori_pos p (p + e)) hw
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
        rw [mem_ofPred_eq, ori_dir]
        exact (hall y hy2).lt_of_ne (he p hv y hy2 hy1.symm).symm
      rw [← hx, ← ori_dir, ori_comb2 _ _ _ _ hsl, ori_left, mul_zero, zero_add, ori_dir] at hcz
      have l0 : l = 0 := (mul_eq_zero.1 hcz).resolve_right hw0.ne'
      have s1 : s = 1 := by linarith
      rw [l0, s1] at hx
      exact hne (by rw [← hx]; simp)
  rcases h with h | h
  · exact key d hd hd0 h t ht
  · have := key (-d) hd.neg (neg_ne_zero.2 hd0) (fun y hy => by rw [cross_neg_left]; linarith [h y hy]) (-t) (neg_ne_zero.2 ht)
    simpa using this

/-- Two points on different sides of the line `v + ℝd`, one of them an inner point: the hull holds a point `v + τd`, `τ ≠ 0`. -/
theorem exists_step {K : Set ℝ²} (hK : Convex ℝ K) {v d p u : ℝ²} (hd0 : d ≠ 0) (hp : p ∈ K) (hu : u ∈ interior K)
    (h : cross d (p - v) * cross d (u - v) < 0) : ∃ τ : ℝ, τ ≠ 0 ∧ v + τ • d ∈ K := by
  obtain ⟨η, hη, hmv⟩ := exists_move isOpen_interior hu d
  have hu1 : u ∈ K := interior_subset hu
  have hu2 : u + η • d ∈ K := interior_subset (hmv η (by rw [abs_of_pos hη]))
  set A := cross d (p - v) with hA
  set B := cross d (u - v) with hB
  have hAB : A - B ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at h
    nlinarith [mul_self_nonneg B]
  set l := A / (A - B) with hl
  have l01 : 0 < l ∧ l < 1 := by
    rcases mul_neg_iff.1 h with ⟨a0, b0⟩ | ⟨a0, b0⟩
    · have hd : 0 < A - B := by linarith
      exact ⟨div_pos a0 hd, (div_lt_one hd).2 (by linarith)⟩
    · have hd : A - B < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg a0 hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
  have hc : cross d ((1 - l) • p + l • u - v) = 0 := by
    rw [← ori_dir, ori_comb2 _ _ _ _ (by ring), ori_dir, ori_dir, ← hA, ← hB, hl]
    field_simp
    ring
  obtain ⟨τ, hτ⟩ := exists_smul_of_cross hd0 hc
  have e1 : (1 - l) • p + l • u = v + τ • d := by rw [← hτ]; abel
  have e2 : (1 - l) • p + l • (u + η • d) = v + (τ + l * η) • d := by
    rw [smul_add, ← add_assoc, e1]
    module
  by_cases h0 : τ = 0
  · refine ⟨τ + l * η, ?_, ?_⟩
    · rw [h0, zero_add]
      exact (mul_pos l01.1 hη).ne'
    · rw [← e2]
      exact hK hp hu2 (by linarith [l01.2]) l01.1.le (by ring)
  · refine ⟨τ, h0, ?_⟩
    rw [← e1]
    exact hK hp hu1 (by linarith [l01.2]) l01.1.le (by ring)

/-- If both `d` and `-d` lead into the hull and there are points on both sides, `v` is an inner point. -/
theorem mem_interior_of_steps {K : Set ℝ²} (hK : Convex ℝ K) (hi : (interior K).Nonempty) {v d y₁ y₂ : ℝ²} (hd0 : d ≠ 0) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h1 : v + s • d ∈ K) (h2 : v + t • (-d) ∈ K) (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K)
    (hc₁ : cross d (y₁ - v) < 0) (hc₂ : 0 < cross d (y₂ - v)) : v ∈ interior K := by
  by_contra hv
  obtain ⟨f, hf, hf'⟩ := exists_support hK hi hv
  have g1 := hf _ h1
  have g2 := hf _ h2
  rw [map_add, map_smul, smul_eq_mul] at g1 g2
  rw [map_neg] at g2
  have fd : f d = 0 := by
    have k1 : 0 ≤ f d := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * f d) hs
    have k2 : 0 ≤ -f d := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * -f d) ht
    linarith
  have hn : 0 < ‖d‖ ^ 2 := by
    have := norm_pos_iff.2 hd0
    positivity
  have dec : ∀ w : ℝ², ‖d‖ ^ 2 * f w = cross d w * f (J d) := by
    intro w
    have e : ‖d‖ ^ 2 • w = inner ℝ d w • d + cross d w • J d := by
      apply ext2 <;> simp only [norm_sq_eq, inner_eq, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord] <;> ring
    have := congrArg f e
    rwa [map_smul, map_add, map_smul, map_smul, fd, smul_zero, zero_add, smul_eq_mul, smul_eq_mul] at this
  have p1 : 0 ≤ cross d (y₁ - v) * f (J d) := by
    rw [← dec, map_sub]
    exact mul_nonneg hn.le (by linarith [hf y₁ hy₁])
  have p2 : 0 ≤ cross d (y₂ - v) * f (J d) := by
    rw [← dec, map_sub]
    exact mul_nonneg hn.le (by linarith [hf y₂ hy₂])
  have q1 : f (J d) ≤ 0 := by
    by_contra h
    linarith [mul_neg_of_neg_of_pos hc₁ (not_le.1 h)]
  have q2 : 0 ≤ f (J d) := nonneg_of_mul_nonneg_right p2 hc₂
  obtain ⟨a, ha⟩ := hi
  have h3 := dec (a - v)
  rw [le_antisymm q1 q2, mul_zero, map_sub] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left hn.ne'
  linarith [hf' a ha]

theorem count_aux {I E A B R X : Prop} [Decidable A] [Decidable B] [Decidable R] [Decidable X] (k1 : I → A ∧ B) (k2 : ¬I → ¬(A ∧ B))
    (k3 : E → ¬A ∧ ¬B) (k4 : ¬E → A ∨ B) (k5 : R ↔ ¬I) (k6 : X ↔ E) :
    (if A then 1 else 0) + (if B then 1 else 0) + (if R then 1 else 0) + (if X then 1 else 0) = 1 * 2 := by
  by_cases a1 : I <;> by_cases a2 : E <;> by_cases a3 : A <;> by_cases a4 : B <;> simp_all

namespace IsDelaunay

variable {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

open Classical in
/-- The points of `Y` on the boundary of its hull. -/
def rim (Y : Finset ℝ²) : Finset ℝ² := Y.filter fun y => y ∈ frontier (convexHull ℝ (Y : Set ℝ²))

/-- **L8, the number of triangles.** `|𝒯| = 2|Y| - k - 2`, `k` the number of points of `Y` on the boundary of the hull. -/
theorem card_eq (h : IsDelaunay Y 𝒯) (hY : Y.Nonempty) : 𝒯.card + (rim Y).card + 2 = 2 * Y.card := by
  classical
  have hi := h.interior_nonempty hY
  set K := convexHull ℝ (Y : Set ℝ²) with hKdef
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hsub : ∀ y ∈ Y, y ∈ K := fun y hy => subset_convexHull ℝ _ (Finset.mem_coe.2 hy)
  have hKcl : IsClosed K := Y.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨d, hd0, hd⟩ := exists_genDir Y (isOpen_compl_singleton (x := (0 : ℝ²))) ⟨J (e 0), by
    intro h0
    have h1 := norm_J (e 0)
    rw [mem_singleton_iff.1 h0, norm_zero, norm_e] at h1
    exact zero_ne_one h1⟩
  replace hd0 : d ≠ 0 := hd0
  have ed : ∀ v ∈ Y, (v ∈ ent Y 𝒯 d ↔ ∃ t : ℝ, 0 < t ∧ v + t • d ∈ K) := fun v hv => by
    rw [mem_ent, and_iff_right hv, h.exists_enters_iff hd hv]
  have ed' : ∀ v ∈ Y, (v ∈ ent Y 𝒯 (-d) ↔ ∃ t : ℝ, 0 < t ∧ v + t • (-d) ∈ K) := fun v hv => by
    rw [mem_ent, and_iff_right hv, h.exists_enters_iff hd.neg hv]
  have rm : ∀ v ∈ Y, (v ∈ rim Y ↔ v ∉ interior K) := by
    intro v hv
    rw [rim, Finset.mem_filter, and_iff_right hv, ← hKdef, hKcl.frontier_eq, mem_sdiff, and_iff_right (hsub v hv)]
  -- an inner point is entered in both directions
  have c1 : ∀ v ∈ Y, v ∈ interior K → v ∈ ent Y 𝒯 d ∧ v ∈ ent Y 𝒯 (-d) := by
    intro v hv hvi
    obtain ⟨η, hη, hmv⟩ := exists_move isOpen_interior hvi d
    refine ⟨(ed v hv).2 ⟨η, hη, interior_subset (hmv η (by rw [abs_of_pos hη]))⟩, (ed' v hv).2 ⟨η, hη, ?_⟩⟩
    have := interior_subset (hmv (-η) (by rw [abs_neg, abs_of_pos hη]))
    rwa [neg_smul, ← smul_neg] at this
  have c3 : ∀ v ∈ Y, Extreme Y d v → v ∉ ent Y 𝒯 d ∧ v ∉ ent Y 𝒯 (-d) := by
    intro v hv he
    constructor
    · intro h1
      obtain ⟨t, ht, hm⟩ := (ed v hv).1 h1
      exact extreme_not_mem hv hd hd0 he ht.ne' hm
    · intro h1
      obtain ⟨t, ht, hm⟩ := (ed' v hv).1 h1
      refine extreme_not_mem hv hd hd0 he (neg_ne_zero.2 ht.ne') ?_
      rwa [neg_smul, ← smul_neg]
  have nex : ∀ v, ¬ Extreme Y d v → (∃ y ∈ Y, cross d (y - v) < 0) ∧ ∃ y ∈ Y, 0 < cross d (y - v) := by
    intro v hv
    rw [Extreme, not_or] at hv
    push Not at hv
    exact hv
  have c2 : ∀ v ∈ Y, v ∉ interior K → ¬ (v ∈ ent Y 𝒯 d ∧ v ∈ ent Y 𝒯 (-d)) := by
    rintro v hv hvi ⟨h1, h2⟩
    have hne : ¬ Extreme Y d v := fun he => (c3 v hv he).1 h1
    obtain ⟨⟨y₁, hy₁, k1⟩, y₂, hy₂, k2⟩ := nex v hne
    obtain ⟨s, hs, hms⟩ := (ed v hv).1 h1
    obtain ⟨t, ht, hmt⟩ := (ed' v hv).1 h2
    exact hvi (mem_interior_of_steps hK hi hd0 hs ht hms hmt (hsub _ hy₁) (hsub _ hy₂) k1 k2)
  have c4 : ∀ v ∈ Y, ¬ Extreme Y d v → v ∈ ent Y 𝒯 d ∨ v ∈ ent Y 𝒯 (-d) := by
    intro v hv hne
    obtain ⟨⟨y₁, hy₁, k1⟩, y₂, hy₂, k2⟩ := nex v hne
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ interior K, cross d (u - v) ≠ 0 := by
      obtain ⟨u, hu, hu'⟩ := dense_iff_inter_open.1 (dense_ori_ne (p := v) (q := v + d) (by simpa using hd0)) _ isOpen_interior hi
      exact ⟨u, hu, by rw [← ori_dir]; exact hu'⟩
    have hτ : ∃ τ : ℝ, τ ≠ 0 ∧ v + τ • d ∈ K := by
      rcases lt_or_gt_of_ne hu0 with u0 | u0
      · exact exists_step hK hd0 (hsub _ hy₂) hu (mul_neg_of_pos_of_neg k2 u0)
      · exact exists_step hK hd0 (hsub _ hy₁) hu (mul_neg_of_neg_of_pos k1 u0)
    obtain ⟨τ, h0, hm⟩ := hτ
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · right
      refine (ed' v hv).2 ⟨-τ, by linarith, ?_⟩
      rwa [smul_neg, neg_smul, neg_neg]
    · exact Or.inl ((ed v hv).2 ⟨τ, h0, hm⟩)
  -- two extreme points
  have hext : (Y.filter fun v => Extreme Y d v).card = 2 := by
    have hone : ∃ p ∈ Y, ∃ q ∈ Y, p ≠ q := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y, hy⟩ := hY
      have : Y = {y} := Finset.eq_singleton_iff_unique_mem.2 ⟨hy, fun x hx => hcon x hx y hy⟩
      rw [hKdef, this] at hi
      simp at hi
    have sw : ∀ p q : ℝ², cross d (q - p) = cross d q - cross d p := by
      intro p q
      simp only [cross, PiLp.sub_apply]
      ring
    obtain ⟨p, hp, hpm⟩ := Y.exists_min_image (fun y => cross d y) hY
    obtain ⟨q, hq, hqm⟩ := Y.exists_max_image (fun y => cross d y) hY
    have hinj : ∀ x ∈ Y, ∀ y ∈ Y, cross d x = cross d y → x = y := by
      intro x hx y hy hxy
      by_contra hne
      exact hd x hx y hy hne (by rw [sw, hxy, sub_self])
    have hpq : p ≠ q := by
      rintro rfl
      obtain ⟨x, hx, y, hy, hxy⟩ := hone
      apply hxy
      rw [hinj x hx p hp (le_antisymm (hqm x hx) (hpm x hx)), hinj y hy p hp (le_antisymm (hqm y hy) (hpm y hy))]
    rw [Finset.card_eq_two]
    refine ⟨p, q, hpq, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, he | he⟩
      · left
        have := he p hp
        rw [sw] at this
        exact hinj v hv p hp (le_antisymm (by linarith) (hpm v hv))
      · right
        have := he q hq
        rw [sw] at this
        exact hinj v hv q hq (le_antisymm (hqm v hv) (by linarith))
    · rintro (rfl | rfl)
      · exact ⟨hp, Or.inl fun y hy => by rw [sw]; linarith [hpm y hy]⟩
      · exact ⟨hq, Or.inr fun y hy => by rw [sw]; linarith [hqm y hy]⟩
  suffices hs : (ent Y 𝒯 d).card + (ent Y 𝒯 (-d)).card + (rim Y).card + (Y.filter fun v => Extreme Y d v).card = 2 * Y.card by
    rw [hext] at hs
    rw [h.card_eq_sum subset_rfl hd]
    exact hs
  have hfil : ∀ S : Finset ℝ², S ⊆ Y → S.card = ∑ v ∈ Y, if v ∈ S then 1 else 0 := by
    intro S hS
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
  rw [hfil (ent Y 𝒯 d) (Finset.filter_subset _ _), hfil (ent Y 𝒯 (-d)) (Finset.filter_subset _ _),
    hfil (rim Y) (Finset.filter_subset _ _), hfil _ (Finset.filter_subset (fun v => Extreme Y d v) _), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_comm, Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  exact count_aux (c1 v hv) (c2 v hv) (c3 v hv) (c4 v hv) (rm v hv) (by rw [Finset.mem_filter, and_iff_right hv])

end IsDelaunay

end

end E99Hoop
