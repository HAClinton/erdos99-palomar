module

public import E99Hoop.Delaunay.Edge

@[expose] public section

/-!
# Delaunay library 6: counting triangles by middle vertices (Lean push HDEL)

Fix a direction `d` that is parallel to no line through two points of `Y` (`GenDir`; almost every `d`, `exists_genDir`). Every triangle has
exactly one corner `v` at which `d` or `-d` points into the triangle (`Enters T v d`, `Enters T v (-d)`): its middle vertex across `d`.
- `IsDelaunay.card_eq_sum`: a subfamily `𝒮` of `𝒯` has as many triangles as there are pairs `(v, ±d)` that enter a triangle of `𝒮`.
- `IsDelaunay.card_le_local` (L8b): the local count, at most 2 for each point of `V` and 1 for each point of `W₁`, `W₂`.
- `IsDelaunay.card_eq` (L8): `|𝒯| + k + 2 = 2|Y|`, where `k` is the number of points of `Y` on the boundary of the hull.
No angles, no Euler characteristic. Degenerate cases: points of `Y` inside a hull side count in `k`; cocircular points don't matter.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

noncomputable section

/-- `d` is parallel to no line through two points of `Y`. -/
def GenDir (Y : Finset ℝ²) (d : ℝ²) : Prop := ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → cross d (q - p) ≠ 0

theorem GenDir.neg {Y : Finset ℝ²} {d : ℝ²} (h : GenDir Y d) : GenDir Y (-d) := by
  intro p hp q hq hne h0
  apply h p hp q hq hne
  simp only [cross, PiLp.neg_apply, PiLp.sub_apply] at h0 ⊢
  linarith

/-- General directions are dense. -/
theorem exists_genDir (Y : Finset ℝ²) {U : Set ℝ²} (hU : IsOpen U) (hne : U.Nonempty) : ∃ d ∈ U, GenDir Y d := by
  classical
  have h2 : Dense (⋂ t ∈ {t : ℝ² × ℝ² | t ∈ Y ×ˢ Y ∧ t.1 ≠ t.2}, {z | ori 0 (t.2 - t.1) z ≠ 0}) := by
    refine dense_biInter_of_isOpen (fun t _ => ?_) ?_ (fun t ht => dense_ori_ne (sub_ne_zero.2 ht.2.symm).symm)
    · exact isOpen_ne_fun (continuous_ori _ _) continuous_const
    · exact ((Y ×ˢ Y).countable_toSet).mono fun t ht => Finset.mem_coe.2 ht.1
  obtain ⟨d, hdU, hd⟩ := dense_iff_inter_open.1 h2 U hU hne
  simp only [mem_iInter] at hd
  refine ⟨d, hdU, fun p hp q hq hpq h0 => ?_⟩
  refine hd (p, q) ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩ ?_
  rw [cross_swap] at h0
  simpa [ori] using h0

/-- From the corner `v` the direction `d` points into the triangle `T`. -/
def Enters (T : Finset ℝ²) (v d : ℝ²) : Prop := ∃ p q, TriOf T v p q ∧ 0 < cross (p - v) d ∧ 0 < cross d (q - v)

theorem Enters.mem {T : Finset ℝ²} {v d : ℝ²} (h : Enters T v d) : v ∈ T := by
  obtain ⟨p, q, h, -⟩ := h
  exact h.ha

theorem cross_neg_left (d v : ℝ²) : cross (-d) v = -cross d v := by
  simp only [cross, PiLp.neg_apply]
  ring

theorem cross_neg_right (d v : ℝ²) : cross d (-v) = -cross d v := by
  simp only [cross, PiLp.neg_apply]
  ring

/-- Short steps in the direction `d` lead to inner points. -/
theorem Enters.exists_interior {T : Finset ℝ²} {v d : ℝ²} (h : Enters T v d) :
    ∃ η > 0, ∀ t : ℝ, 0 < t → t ≤ η → v + t • d ∈ interior (convexHull ℝ (T : Set ℝ²)) := by
  obtain ⟨p, q, hT, h1, h2⟩ := h
  have h3 : 0 < ori p q v := by rw [ori_rotate]; exact hT.2
  obtain ⟨η, hη, hmv⟩ := exists_move (isOpen_ori_pos p q) (z := v) h3 d
  refine ⟨η, hη, fun t ht0 ht => hT.mem_int.2 ⟨?_, hmv t (by rwa [abs_of_pos ht0]), ?_⟩⟩
  · rw [ori_add_smul, ori_left, zero_add]
    exact mul_pos ht0 h1
  · rw [ori_add_smul, ori_right, zero_add]
    refine mul_pos ht0 ?_
    have : cross (v - q) d = cross d (q - v) := by
      simp only [cross, PiLp.sub_apply]
      ring
    rw [this]
    exact h2

/-- The three cases, in terms of the steps across `d` along the sides. -/
theorem enters_iff {T : Finset ℝ²} {a b c d : ℝ²} (h : TriOf T a b c) :
    Enters T a d ↔ cross d (b - a) < 0 ∧ cross d (a - c) < 0 := by
  have e1 : cross (b - a) d = -cross d (b - a) := cross_swap _ _
  have e2 : cross d (c - a) = -cross d (a - c) := by
    simp only [cross, PiLp.sub_apply]
    ring
  constructor
  · rintro ⟨p, q, hT, h1, h2⟩
    have hp := h.mem_iff.1 hT.hb
    have hq := h.mem_iff.1 hT.hc
    obtain ⟨n1, n2, n3⟩ := ne_of_ori_pos hT.2
    have hpq : p = b ∧ q = c := by
      have h3 := hT.2
      have h4 := h.2
      rcases hp with e | e | e
      · exact absurd e.symm n1
      · rcases hq with e' | e' | e'
        · exact absurd e' n3
        · exact absurd (e.trans e'.symm) n2
        · exact ⟨e, e'⟩
      · rcases hq with e' | e' | e'
        · exact absurd e' n3
        · exfalso
          rw [e, e', ori_swap, ori_rotate'] at h3
          linarith
        · exact absurd (e.trans e'.symm) n2
    obtain ⟨rfl, rfl⟩ := hpq
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨b, c, h, by rw [e1]; linarith, by rw [e2]; linarith⟩

/-- Every triangle is entered from exactly one corner in exactly one of the directions `d`, `-d`. -/
theorem exists_enters {Y T : Finset ℝ²} {a b c d : ℝ²} (h : TriOf T a b c) (hT : T ⊆ Y) (hd : GenDir Y d) :
    ∃ v, (Enters T v d ∧ (∀ w, Enters T w d → w = v) ∧ ∀ w, ¬ Enters T w (-d)) ∨
      (Enters T v (-d) ∧ (∀ w, Enters T w (-d) → w = v) ∧ ∀ w, ¬ Enters T w d) := by
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have hA := hd a (hT h.ha) b (hT h.hb) hab
  have hB := hd b (hT h.hb) c (hT h.hc) hbc
  have hC := hd c (hT h.hc) a (hT h.ha) hca
  have hsum : cross d (b - a) + cross d (c - b) + cross d (a - c) = 0 := by
    simp only [cross, PiLp.sub_apply]
    ring
  have ea := enters_iff (d := d) h
  have eb := enters_iff (d := d) h.rotate
  have ec := enters_iff (d := d) h.rotate.rotate
  have ea' := enters_iff (d := -d) h
  have eb' := enters_iff (d := -d) h.rotate
  have ec' := enters_iff (d := -d) h.rotate.rotate
  simp only [cross_neg_left, neg_lt_zero] at ea' eb' ec'
  have hw : ∀ w e, Enters T w e → w = a ∨ w = b ∨ w = c := fun w e he => h.mem_iff.1 he.mem
  generalize cross d (b - a) = A at *
  generalize cross d (c - b) = B at *
  generalize cross d (a - c) = C at *
  have uniq : ∀ (e : ℝ²) (v : ℝ²), (Enters T a e → a = v) → (Enters T b e → b = v) → (Enters T c e → c = v) →
      ∀ w, Enters T w e → w = v := by
    intro e v h1 h2 h3 w hwe
    rcases hw w e hwe with rfl | rfl | rfl
    · exact h1 hwe
    · exact h2 hwe
    · exact h3 hwe
  have none : ∀ e : ℝ², ¬ Enters T a e → ¬ Enters T b e → ¬ Enters T c e → ∀ w, ¬ Enters T w e := by
    intro e h1 h2 h3 w hwe
    rcases hw w e hwe with rfl | rfl | rfl
    · exact h1 hwe
    · exact h2 hwe
    · exact h3 hwe
  rcases lt_or_gt_of_ne hA with A0 | A0 <;> rcases lt_or_gt_of_ne hB with B0 | B0 <;> rcases lt_or_gt_of_ne hC with C0 | C0
  · linarith
  · refine ⟨b, Or.inl ⟨eb.2 ⟨B0, A0⟩, uniq _ _ (fun k => ?_) (fun _ => rfl) (fun k => ?_), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(ea.1 k).2]
    · linarith [(ec.1 k).1]
    · linarith [(ea'.1 k).1]
    · linarith [(eb'.1 k).1]
    · linarith [(ec'.1 k).2]
  · refine ⟨a, Or.inl ⟨ea.2 ⟨A0, C0⟩, uniq _ _ (fun _ => rfl) (fun k => ?_) (fun k => ?_), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(eb.1 k).1]
    · linarith [(ec.1 k).2]
    · linarith [(ea'.1 k).1]
    · linarith [(eb'.1 k).2]
    · linarith [(ec'.1 k).1]
  · refine ⟨c, Or.inr ⟨ec'.2 ⟨C0, B0⟩, uniq _ _ (fun k => ?_) (fun k => ?_) (fun _ => rfl), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(ea'.1 k).1]
    · linarith [(eb'.1 k).2]
    · linarith [(ea.1 k).2]
    · linarith [(eb.1 k).1]
    · linarith [(ec.1 k).1]
  · refine ⟨c, Or.inl ⟨ec.2 ⟨C0, B0⟩, uniq _ _ (fun k => ?_) (fun k => ?_) (fun _ => rfl), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(ea.1 k).1]
    · linarith [(eb.1 k).2]
    · linarith [(ea'.1 k).2]
    · linarith [(eb'.1 k).1]
    · linarith [(ec'.1 k).1]
  · refine ⟨a, Or.inr ⟨ea'.2 ⟨A0, C0⟩, uniq _ _ (fun _ => rfl) (fun k => ?_) (fun k => ?_), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(eb'.1 k).1]
    · linarith [(ec'.1 k).2]
    · linarith [(ea.1 k).1]
    · linarith [(eb.1 k).2]
    · linarith [(ec.1 k).1]
  · refine ⟨b, Or.inr ⟨eb'.2 ⟨B0, A0⟩, uniq _ _ (fun k => ?_) (fun _ => rfl) (fun k => ?_), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(ea'.1 k).2]
    · linarith [(ec'.1 k).1]
    · linarith [(ea.1 k).1]
    · linarith [(eb.1 k).1]
    · linarith [(ec.1 k).2]
  · linarith

namespace IsDelaunay

variable {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)} {d : ℝ²}

/-- One triangle at most is entered from `v` in the direction `d`. -/
theorem enters_unique (h : IsDelaunay Y 𝒯) {S T : Finset ℝ²} (hS : S ∈ 𝒯) (hT : T ∈ 𝒯) {v d : ℝ²} (h1 : Enters S v d)
    (h2 : Enters T v d) : S = T := by
  obtain ⟨η, hη, k1⟩ := h1.exists_interior
  obtain ⟨θ, hθ, k2⟩ := h2.exists_interior
  exact h.eq_of_inter hS hT ⟨v + min η θ • d, k1 _ (lt_min hη hθ) (min_le_left _ _), k2 _ (lt_min hη hθ) (min_le_right _ _)⟩

open Classical in
/-- The points of `Y` from which `d` leads into a triangle of `𝒮`. -/
def ent (Y : Finset ℝ²) (𝒮 : Finset (Finset ℝ²)) (d : ℝ²) : Finset ℝ² := Y.filter fun v => ∃ T ∈ 𝒮, Enters T v d

theorem mem_ent {v : ℝ²} : v ∈ ent Y 𝒮 d ↔ v ∈ Y ∧ ∃ T ∈ 𝒮, Enters T v d := by
  classical
  exact Finset.mem_filter

/-- **Middle vertices.** The triangles of a subfamily are counted by the pairs `(v, ±d)` that enter them. -/
theorem card_eq_sum (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hd : GenDir Y d) :
    𝒮.card = (ent Y 𝒮 d).card + (ent Y 𝒮 (-d)).card := by
  classical
  have key : ∀ e : ℝ², (∀ T ∈ 𝒮, ∀ v w, Enters T v e → Enters T w e → v = w) →
      (𝒮.filter fun T => ∃ v, Enters T v e).card = (ent Y 𝒮 e).card := by
    intro e hu
    choose! f hf using fun (T : Finset ℝ²) (hT : ∃ v, Enters T v e) => hT
    refine Finset.card_bij (fun T _ => f T) ?_ ?_ ?_
    · intro T hT
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
      exact mem_ent.2 ⟨(h.dtri (h𝒮 hT1)).sub (hf T hT2).mem, T, hT1, hf T hT2⟩
    · intro S hS T hT hST
      obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
      have h1 := hf S hS2
      have h2 := hf T hT2
      rw [hST] at h1
      exact h.enters_unique (h𝒮 hS1) (h𝒮 hT1) h1 h2
    · intro v hv
      obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 hv
      exact ⟨T, Finset.mem_filter.2 ⟨hT, v, hTv⟩, hu T hT _ _ (hf T ⟨v, hTv⟩) hTv⟩
  have hex : ∀ T ∈ 𝒮, ∃ v, (Enters T v d ∧ (∀ w, Enters T w d → w = v) ∧ ∀ w, ¬ Enters T w (-d)) ∨
      (Enters T v (-d) ∧ (∀ w, Enters T w (-d) → w = v) ∧ ∀ w, ¬ Enters T w d) := by
    intro T hT
    obtain ⟨a, b, c, h1⟩ := h.exists_triOf (h𝒮 hT)
    exact exists_enters h1 (h.dtri (h𝒮 hT)).sub hd
  rw [← key d, ← key (-d), ← Finset.card_filter_add_card_filter_not (s := 𝒮) (fun T => ∃ v, Enters T v d)]
  · congr 2
    apply Finset.filter_congr
    intro T hT
    obtain ⟨v, ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩⟩ := hex T hT
    · exact ⟨fun h' => absurd ⟨v, h1⟩ h', fun ⟨w, hw⟩ => absurd hw (h3 w)⟩
    · exact ⟨fun _ => ⟨v, h1⟩, fun _ ⟨w, hw⟩ => h3 w hw⟩
  · intro T hT v w hv hw
    obtain ⟨u, ⟨-, -, h3⟩ | ⟨-, h2, -⟩⟩ := hex T hT
    · exact absurd hv (h3 v)
    · rw [h2 v hv, h2 w hw]
  · intro T hT v w hv hw
    obtain ⟨u, ⟨-, h2, -⟩ | ⟨-, -, h3⟩⟩ := hex T hT
    · rw [h2 v hv, h2 w hw]
    · exact absurd hv (h3 v)

/-- **L8b, the local count.** Triangles of `𝒮`: at most two for each point of `V`, one for each point of `W₁`, `W₂`. -/
theorem card_le_local (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hd : GenDir Y d) {V W₁ W₂ : Finset ℝ²}
    (h1 : ∀ T ∈ 𝒮, ∀ v, Enters T v d → v ∈ V ∨ v ∈ W₁) (h2 : ∀ T ∈ 𝒮, ∀ v, Enters T v (-d) → v ∈ V ∨ v ∈ W₂) :
    𝒮.card ≤ 2 * V.card + W₁.card + W₂.card := by
  classical
  rw [h.card_eq_sum h𝒮 hd]
  have k1 : (ent Y 𝒮 d).card ≤ V.card + W₁.card := by
    refine (Finset.card_le_card (t := V ∪ W₁) fun v hv => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 hv
    exact Finset.mem_union.2 (h1 T hT v hTv)
  have k2 : (ent Y 𝒮 (-d)).card ≤ V.card + W₂.card := by
    refine (Finset.card_le_card (t := V ∪ W₂) fun v hv => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 hv
    exact Finset.mem_union.2 (h2 T hT v hTv)
  omega

/-- The same from below: `V₁`, `V₂` are points from which `d`, `-d` lead into a triangle of `𝒮`. -/
theorem local_le_card (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hd : GenDir Y d) {V₁ V₂ : Finset ℝ²}
    (h1 : ∀ v ∈ V₁, ∃ T ∈ 𝒮, Enters T v d) (h2 : ∀ v ∈ V₂, ∃ T ∈ 𝒮, Enters T v (-d)) : V₁.card + V₂.card ≤ 𝒮.card := by
  rw [h.card_eq_sum h𝒮 hd]
  refine add_le_add (Finset.card_le_card fun v hv => ?_) (Finset.card_le_card fun v hv => ?_)
  · obtain ⟨T, hT, hTv⟩ := h1 v hv
    exact mem_ent.2 ⟨(h.dtri (h𝒮 hT)).sub hTv.mem, T, hT, hTv⟩
  · obtain ⟨T, hT, hTv⟩ := h2 v hv
    exact mem_ent.2 ⟨(h.dtri (h𝒮 hT)).sub hTv.mem, T, hT, hTv⟩

/-- `d` leads from `v` into a triangle exactly when it leads into the hull. -/
theorem exists_enters_iff (h : IsDelaunay Y 𝒯) (hd : GenDir Y d) {v : ℝ²} (hv : v ∈ Y) :
    (∃ T ∈ 𝒯, Enters T v d) ↔ ∃ t : ℝ, 0 < t ∧ v + t • d ∈ convexHull ℝ (Y : Set ℝ²) := by
  classical
  constructor
  · rintro ⟨T, hT, hTv⟩
    obtain ⟨η, hη, k⟩ := hTv.exists_interior
    exact ⟨η, hη, convexHull_mono (by exact_mod_cast (h.dtri hT).sub) (interior_subset (k η hη le_rfl))⟩
  · rintro ⟨t₀, ht₀, hmem⟩
    -- the triangles without the corner `v` stay away from `v`
    have hWc : IsClosed (⋃ T ∈ 𝒯.filter (fun T => v ∉ T), convexHull ℝ (T : Set ℝ²)) :=
      (𝒯.filter _).finite_toSet.isClosed_biUnion fun T _ => T.finite_toSet.isClosed_convexHull ℝ
    have hvW : v ∈ (⋃ T ∈ 𝒯.filter (fun T => v ∉ T), convexHull ℝ (T : Set ℝ²))ᶜ := by
      intro hx
      obtain ⟨T, hT, hvT⟩ := mem_iUnion₂.1 hx
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
      exact hT2 ((h.dtri hT1).corner_of_mem hv hvT)
    obtain ⟨η, hη, hmv⟩ := exists_move hWc.isOpen_compl hvW d
    set t := min η t₀ with ht
    have t0 : 0 < t := lt_min hη ht₀
    have hw := hmv t (by rw [abs_of_pos t0]; exact min_le_left _ _)
    have hwY : v + t • d ∈ convexHull ℝ (Y : Set ℝ²) := by
      have e : v + t • d = (1 - t / t₀) • v + (t / t₀) • (v + t₀ • d) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ht₀.ne']
        module
      rw [e]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)) hmem
        (sub_nonneg.2 ((div_le_one ht₀).2 (min_le_right _ _))) (by positivity) (by ring)
    rw [← h.cover] at hwY
    obtain ⟨T, hT, hwT⟩ := mem_iUnion₂.1 hwY
    have hvT : v ∈ T := by
      by_contra hvT
      exact hw (mem_iUnion₂.2 ⟨T, Finset.mem_filter.2 ⟨hT, hvT⟩, hwT⟩)
    obtain ⟨a, b, c, hT0⟩ := h.exists_triOf hT
    obtain ⟨p, q, hT1⟩ := exists_triOf_first hT0 hvT
    obtain ⟨n1, -, n3⟩ := ne_of_ori_pos hT1.2
    obtain ⟨k1, -, k3⟩ := hT1.mem_hull.1 hwT
    rw [ori_add_smul, ori_left, zero_add] at k1
    rw [ori_add_smul, ori_right, zero_add] at k3
    have g1 := hd v hv p ((h.dtri hT).sub hT1.hb) n1
    have g3 := hd v hv q ((h.dtri hT).sub hT1.hc) n3.symm
    have e1 : cross (p - v) d = -cross d (p - v) := cross_swap _ _
    have e3 : cross (v - q) d = cross d (q - v) := by
      simp only [cross, PiLp.sub_apply]
      ring
    refine ⟨T, hT, p, q, hT1, ?_, ?_⟩
    · refine (nonneg_of_mul_nonneg_right k1 t0).lt_of_ne ?_
      rw [e1]
      exact (neg_ne_zero.2 g1).symm
    · rw [← e3]
      refine (nonneg_of_mul_nonneg_right k3 t0).lt_of_ne ?_
      rw [e3]
      exact g3.symm

end IsDelaunay

end

end E99Hoop
