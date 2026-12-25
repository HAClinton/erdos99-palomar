module

public import E99Hoop.Price.PathSum

@[expose] public section

/-!
# The boundary of the triangles above a cut, or between two cuts (Lean push HPRICE)

* `end_sum`: boundary edges of triangles near the ends of the column add up to at most `C · 15552 (H/8 + 1)`, `H` the height of the region.
* `exists_across_clean`: inside a clean region every edge has a triangle on either side.
* `between_sum`: two cuts, one from below and one from above. The boundary of the triangles above the first and beyond (that is, below) the second consists of the
  lower edges of both, but for edges near the ends of the column.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Price

noncomputable section

variable {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {Φ : ℝ² → ℝ² → ℝ} {C : ℝ}

theorem _root_.E99Hoop.Cut.Above.hp_lv_ge {Q : Cut} {p : ℝ²} (h : Q.Above p) (hσ : Q.σ ≤ 1 / 100) : Q.c - 1 / 100 ≤ Q.lv p := by
  rcases h with h | ⟨x, -, h1, h2⟩
  · linarith
  · have h3 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p x)).1
    simp only [Cut.lv] at *
    linarith

theorem _root_.E99Hoop.Cut.hp_lv_le_of_not {Q : Cut} {p : ℝ²} (h : ¬ Q.Above p) : Q.lv p ≤ Q.c + 3 := not_lt.1 fun h1 => h (Or.inl h1)

theorem card_dE_le (hd : IsDelaunay Y 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) : (dE T).card ≤ 3 := by
  classical
  obtain ⟨a, b, c, h⟩ := hd.exists_triOf hT
  rw [h.dE_eq]
  exact Finset.card_le_three

/-- Edges of triangles near the two ends of a column. -/
theorem end_sum (hd : IsDelaunay Y 𝒯) (hC : 0 ≤ C) (hΦ : ∀ p q, dist p q ≤ 2 → |Φ p q| ≤ C) (z₀ : ℝ²) (φ ℓ a H : ℝ) (hH : 0 ≤ H)
    (R : Finset (ℝ² × ℝ²))
    (hR : ∀ e ∈ R, ∃ T ∈ 𝒯, AdmissibleF T ∧ e ∈ dE T ∧ (|pos z₀ φ (centroid T) - ℓ / 2| ≤ 8 ∨ |pos z₀ φ (centroid T) - -(ℓ / 2)| ≤ 8) ∧
      a ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ a + H) :
    |∑ e ∈ R, Φ e.1 e.2| ≤ C * (15552 * (H / 8 + 1)) := by
  classical
  let 𝒮 : ℝ → Finset (Finset ℝ²) := fun p₀ => 𝒯.filter fun T => AdmissibleF T ∧ |pos z₀ φ (centroid T) - p₀| ≤ 8 ∧
    a ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ a + H
  have h1 : ∀ p₀, ((𝒮 p₀).card : ℝ) ≤ 2592 * (H / 8 + 1) := fun p₀ =>
    card_near_le hd (Finset.filter_subset _ _) (fun T hT => (Finset.mem_filter.1 hT).2.1) z₀ φ p₀ a H hH
      fun T hT => ⟨centroid T, centroid_mem_hull (hd.triple T (Finset.mem_filter.1 hT).1).2.1, (Finset.mem_filter.1 hT).2.2⟩
  have h2 : R ⊆ (𝒮 (ℓ / 2) ∪ 𝒮 (-(ℓ / 2))).biUnion dE := by
    intro e he
    obtain ⟨T, hT, hA, h3, h4, h5⟩ := hR e he
    refine Finset.mem_biUnion.2 ⟨T, ?_, h3⟩
    rw [Finset.mem_union]
    rcases h4 with h4 | h4
    · exact Or.inl (Finset.mem_filter.2 ⟨hT, hA, h4, h5⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hT, hA, h4, h5⟩)
  have h3 : (R.card : ℝ) ≤ 15552 * (H / 8 + 1) := by
    have h4 : R.card ≤ (𝒮 (ℓ / 2) ∪ 𝒮 (-(ℓ / 2))).card * 3 := by
      refine (Finset.card_le_card h2).trans (Finset.card_biUnion_le_card_mul _ _ _ fun T hT => card_dE_le hd ?_)
      rcases Finset.mem_union.1 hT with hT | hT <;> exact (Finset.mem_filter.1 hT).1
    have h5 := h4.trans (Nat.mul_le_mul_right 3 (Finset.card_union_le _ _))
    have h6 : (R.card : ℝ) ≤ ((𝒮 (ℓ / 2)).card + (𝒮 (-(ℓ / 2))).card) * 3 := by exact_mod_cast h5
    linarith [h1 (ℓ / 2), h1 (-(ℓ / 2))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun e he => ?_).trans ?_)
  · obtain ⟨T, hT, hA, h4, -⟩ := hR e he
    obtain ⟨x, y, w, hx⟩ := hd.exists_triOf hT
    obtain ⟨d, h5⟩ := hx.mem_dE.1 h4
    exact hΦ _ _ (hA.dist_le_two h5.ha h5.hb)
  · rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left h3 hC

theorem ori_behind (a b : ℝ²) (h : a ≠ b) : ori a b (a + (-(1 / 2 : ℝ)) • J (b - a)) < 0 := by
  rw [ori_add_smul, ori_left]
  have := cross_sub_J_pos h
  linarith

theorem dist_behind (a b : ℝ²) : dist (a + (-(1 / 2 : ℝ)) • J (b - a)) a = dist a b / 2 := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_J, norm_neg, dist_comm a b, dist_eq_norm]
  norm_num
  ring

/-- Inside a clean region an edge has a triangle on its other side, an admissible one. -/
theorem exists_across_clean (hd : IsDelaunay Y 𝒯) {U : Set ℝ²} (hU : CleanOn 𝒯 U) {T : Finset ℝ²} (hT : T ∈ 𝒯) (hA : AdmissibleF T) {a b c : ℝ²}
    (h : TriOf T a b c) (hball : Metric.closedBall a 1 ⊆ U) : ∃ T' ∈ 𝒯, ∃ d, TriOf T' b a d ∧ AdmissibleF T' := by
  have hab := (ne_of_ori_pos h.2).1
  have h1 : a + (-(1 / 2 : ℝ)) • J (b - a) ∈ U := by
    apply hball
    rw [Metric.mem_closedBall, dist_behind]
    linarith [hA.dist_le_two h.ha h.hb]
  have h2 := hU.2 h1
  rw [hd.cover] at h2
  obtain ⟨T', hT', d, h3⟩ := hd.exists_across hT h ⟨_, h2, ori_behind a b hab⟩
  exact ⟨T', hT', d, h3, hU.1 T' hT' ⟨a, subset_convexHull ℝ _ h3.hb, hball (Metric.mem_closedBall_self zero_le_one)⟩⟩

/-- A disk of radius 1 in a slab. -/
theorem closedBall_subset_slab {z₀ a : ℝ²} {φ l x y : ℝ} (h1 : |pos z₀ φ a| + 1 ≤ l) (h2 : x + 1 ≤ lvl z₀ φ a) (h3 : lvl z₀ φ a + 1 ≤ y) :
    Metric.closedBall a 1 ⊆ slab z₀ φ l x y := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  have h4 := abs_le.1 ((abs_pos_sub_le z₀ φ z a).trans hz)
  have h5 := abs_le.1 ((abs_lvl_sub_le z₀ φ z a).trans hz)
  rw [mem_slab]
  refine ⟨?_, by linarith, by linarith⟩
  have h6 := abs_add_le (pos z₀ φ a) (pos z₀ φ z - pos z₀ φ a)
  rw [add_sub_cancel] at h6
  linarith [abs_le.2 h4]

/-- An edge of the triangles above a cut whose other triangle, admissible and with centroid in the column, has no corner above, is a lower edge. -/
theorem mem_lowEdges_of (hd : IsDelaunay Y 𝒯) {Q : Cut} {T T' : Finset ℝ²} {a b c d : ℝ²} (hT : T ∈ Q.up 𝒯) (h : TriOf T a b c) (hT' : T' ∈ 𝒯)
    (h' : TriOf T' b a d) (hno : ∀ p ∈ T', ¬ Q.Above p) : (a, b) ∈ Q.lowEdges 𝒯 := by
  classical
  refine Finset.mem_filter.2 ⟨(hd.mem_bdry (Finset.filter_subset _ _)).2 ⟨⟨T, hT, c, h⟩, fun S hS w hw hSu => ?_⟩, hno a h'.hb, hno b h'.ha⟩
  obtain rfl := hd.edge_unique hS hT' hw h'
  obtain ⟨p, hp, h1⟩ := (Finset.mem_filter.1 hSu).2.2.2
  exact hno p hp h1

/-- What the boundary between two cuts needs of them: one looks up from level `c₁`, the other down from level `-c₂`. -/
structure Facing (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ ℓ c₁ c₂ : ℝ) (Q₁ Q₂ : Cut) : Prop where
  m1 : ∀ {T}, T ∈ Q₁.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ |pos z₀ φ (centroid T)| ≤ ℓ / 2 ∧ ∃ p ∈ T, Q₁.Above p
  m2 : ∀ {T}, T ∈ Q₂.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ |pos z₀ φ (centroid T)| ≤ ℓ / 2 ∧ ∃ p ∈ T, Q₂.Above p
  a1 : ∀ {p}, Q₁.Above p → c₁ - 1 / 100 ≤ lvl z₀ φ p
  a2 : ∀ {p}, Q₂.Above p → lvl z₀ φ p ≤ -c₂ + 1 / 100
  n1 : ∀ {p}, ¬ Q₁.Above p → lvl z₀ φ p ≤ c₁ + 3
  n2 : ∀ {p}, ¬ Q₂.Above p → -c₂ - 3 ≤ lvl z₀ φ p

theorem _root_.E99Hoop.Cut.hp_mem_up {Q : Cut} {T : Finset ℝ²} :
    T ∈ Q.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ |pos Q.z₀ Q.φ (centroid T)| ≤ Q.ℓ / 2 ∧ ∃ p ∈ T, Q.Above p := by
  classical
  exact Finset.mem_filter

theorem facing_of {z₀ : ℝ²} {φ ℓ c₁ c₂ : ℝ} (Q₁ Q₂ : Cut) (e1 : Q₁.z₀ = z₀) (e2 : Q₁.φ = φ) (e3 : Q₁.ℓ = ℓ) (e4 : Q₁.c = c₁) (e5 : Q₁.σ ≤ 1 / 100)
    (f1 : Q₂.z₀ = z₀) (f2 : Q₂.φ = φ + π) (f3 : Q₂.ℓ = ℓ) (f4 : Q₂.c = c₂) (f5 : Q₂.σ ≤ 1 / 100) (𝒯 : Finset (Finset ℝ²)) :
    Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T
    rw [Cut.hp_mem_up, e1, e2, e3]
  · intro T
    rw [Cut.hp_mem_up, f1, f2, f3, pos_flip, abs_neg]
  · intro p h
    have h5 := h.hp_lv_ge e5
    rwa [Cut.lv, e1, e2, e4] at h5
  · intro p h
    have h5 := h.hp_lv_ge f5
    rw [Cut.lv, f1, f2, f4, lvl_flip] at h5
    linarith
  · intro p h
    have h5 := Cut.hp_lv_le_of_not h
    rwa [Cut.lv, e1, e2, e4] at h5
  · intro p h
    have h5 := Cut.hp_lv_le_of_not h
    rw [Cut.lv, f1, f2, f4, lvl_flip] at h5
    linarith

theorem mem_hull_of_mem {T : Finset ℝ²} {p : ℝ²} (h : p ∈ T) : p ∈ hull T := subset_convexHull ℝ _ h

namespace Facing

variable {z₀ : ℝ²} {φ ℓ c₁ c₂ H : ℝ} {Q₁ Q₂ : Cut}

/-- The levels of the triangles between the cuts. -/
theorem lvl_mem (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (h1 : -H + 20 ≤ c₁) (h3 : -H + 20 ≤ c₂) {T : Finset ℝ²} (hT1 : T ∈ Q₁.up 𝒯) (hT2 : T ∈ Q₂.up 𝒯)
    {x : ℝ²} (hx : x ∈ hull T) : -H + 17 ≤ lvl z₀ φ x ∧ lvl z₀ φ x ≤ H - 17 := by
  obtain ⟨-, hA, -, p, hp, h5⟩ := F.m1.1 hT1
  obtain ⟨-, -, -, q, hq, h6⟩ := F.m2.1 hT2
  have h7 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA hx (mem_hull_of_mem hp))
  have h8 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA hx (mem_hull_of_mem hq))
  have := F.a1 h5
  have := F.a2 h6
  constructor <;> linarith

variable [DecidableEq (Finset ℝ²)]

theorem low₁_subset (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (hd : IsDelaunay Y 𝒯) (h2 : c₁ ≤ -20) (h4 : c₂ ≤ -20) :
    Q₁.lowEdges 𝒯 ⊆ bdry (Q₁.up 𝒯 ∩ Q₂.up 𝒯) := by
  classical
  have hsub1 : Q₁.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m1.1 hT).1
  intro e he
  obtain ⟨h5, h6, -⟩ := Finset.mem_filter.1 he
  obtain ⟨⟨T, hT, d, hTd⟩, h7⟩ := (hd.mem_bdry hsub1).1 h5
  refine (hd.mem_bdry (Finset.inter_subset_left.trans hsub1)).2
    ⟨⟨T, ?_, d, hTd⟩, fun S hS w hw hSu => h7 S hS w hw (Finset.mem_inter.1 hSu).1⟩
  obtain ⟨h8, h9, h10, -⟩ := F.m1.1 hT
  refine Finset.mem_inter.2 ⟨hT, F.m2.2 ⟨h8, h9, h10, e.1, hTd.ha, ?_⟩⟩
  by_contra h11
  linarith [F.n1 h6, F.n2 h11]

theorem low₂_subset (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (hd : IsDelaunay Y 𝒯) (h2 : c₁ ≤ -20) (h4 : c₂ ≤ -20) :
    Q₂.lowEdges 𝒯 ⊆ bdry (Q₁.up 𝒯 ∩ Q₂.up 𝒯) := by
  classical
  have hsub2 : Q₂.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m2.1 hT).1
  intro e he
  obtain ⟨h5, h6, -⟩ := Finset.mem_filter.1 he
  obtain ⟨⟨T, hT, d, hTd⟩, h7⟩ := (hd.mem_bdry hsub2).1 h5
  refine (hd.mem_bdry (Finset.inter_subset_right.trans hsub2)).2
    ⟨⟨T, ?_, d, hTd⟩, fun S hS w hw hSu => h7 S hS w hw (Finset.mem_inter.1 hSu).2⟩
  obtain ⟨h8, h9, h10, -⟩ := F.m2.1 hT
  refine Finset.mem_inter.2 ⟨F.m1.2 ⟨h8, h9, h10, e.1, hTd.ha, ?_⟩, hT⟩
  by_contra h11
  linarith [F.n2 h6, F.n1 h11]

omit [DecidableEq (Finset ℝ²)] in
theorem low_disjoint (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (h2 : c₁ ≤ -20) (h4 : c₂ ≤ -20) :
    Disjoint (Q₁.lowEdges 𝒯) (Q₂.lowEdges 𝒯) := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  linarith [F.n1 (Finset.mem_filter.1 he).2.1, F.n2 (Finset.mem_filter.1 he').2.1]

/-- The other boundary edges lie near the ends of the column. -/
theorem near_end (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (hd : IsDelaunay Y 𝒯) (hU : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-H - 10) (H + 10)))
    (h1 : -H + 20 ≤ c₁) (h3 : -H + 20 ≤ c₂) {e : ℝ² × ℝ²} (he : e ∈ bdry (Q₁.up 𝒯 ∩ Q₂.up 𝒯)) (he1 : e ∉ Q₁.lowEdges 𝒯) (he2 : e ∉ Q₂.lowEdges 𝒯) :
    ∃ T ∈ 𝒯, AdmissibleF T ∧ e ∈ dE T ∧ (|pos z₀ φ (centroid T) - ℓ / 2| ≤ 8 ∨ |pos z₀ φ (centroid T) - -(ℓ / 2)| ≤ 8) ∧
      -H ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ -H + 2 * H := by
  have hsub : Q₁.up 𝒯 ∩ Q₂.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).1
  have hcen : ∀ T ∈ 𝒯, centroid T ∈ hull T := fun T hT => centroid_mem_hull (hd.triple T hT).2.1
  obtain ⟨⟨T, hT, d, hTd⟩, h7⟩ := (hd.mem_bdry hsub).1 he
  obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
  obtain ⟨h8, hA, h10, -⟩ := F.m1.1 hT1
  have hc := hcen T h8
  have hl := F.lvl_mem h1 h3 hT1 hT2 hc
  have hl1 := F.lvl_mem h1 h3 hT1 hT2 (mem_hull_of_mem hTd.ha)
  have hp1 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA (mem_hull_of_mem hTd.ha) hc)
  have h10' := abs_le.1 h10
  have hp3 : |pos z₀ φ e.1| ≤ ℓ / 2 + 2 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨T', hT', d', hTd', hA'⟩ := exists_across_clean hd hU h8 hA hTd
    (closedBall_subset_slab (by linarith) (by linarith) (by linarith))
  refine ⟨T, h8, hA, hTd.mem_dE.2 ⟨d, hTd⟩, ?_, by linarith, by linarith⟩
  have hp2 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA' (mem_hull_of_mem hTd'.hb) (hcen T' hT'))
  by_cases hcol : |pos z₀ φ (centroid T')| ≤ ℓ / 2
  · exfalso
    apply h7 T' hT' d' hTd'
    refine Finset.mem_inter.2 ⟨?_, ?_⟩
    · by_contra h11
      exact he1 (mem_lowEdges_of hd hT1 hTd hT' hTd' fun p hp h12 => h11 (F.m1.2 ⟨hT', hA', hcol, p, hp, h12⟩))
    · by_contra h11
      exact he2 (mem_lowEdges_of hd hT2 hTd hT' hTd' fun p hp h12 => h11 (F.m2.2 ⟨hT', hA', hcol, p, hp, h12⟩))
  · rw [not_le, lt_abs] at hcol
    rcases hcol with h11 | h11
    · exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **The boundary between two cuts.** -/
theorem between_sum (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (hd : IsDelaunay Y 𝒯) (hC : 0 ≤ C) (hΦ : ∀ p q, dist p q ≤ 2 → |Φ p q| ≤ C)
    (hU : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-H - 10) (H + 10))) (h1 : -H + 20 ≤ c₁) (h2 : c₁ ≤ -20) (h3 : -H + 20 ≤ c₂) (h4 : c₂ ≤ -20) :
    |∑ e ∈ bdry (Q₁.up 𝒯 ∩ Q₂.up 𝒯), Φ e.1 e.2 - (∑ e ∈ Q₁.lowEdges 𝒯, Φ e.1 e.2 + ∑ e ∈ Q₂.lowEdges 𝒯, Φ e.1 e.2)| ≤
        C * (15552 * (2 * H / 8 + 1)) := by
  classical
  rw [← Finset.sum_union (F.low_disjoint h2 h4), ← Finset.sum_sdiff (Finset.union_subset (F.low₁_subset hd h2 h4) (F.low₂_subset hd h2 h4)),
    add_sub_cancel_right]
  refine end_sum hd hC hΦ z₀ φ ℓ (-H) (2 * H) (by linarith) _ fun e he => ?_
  obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 he
  rw [Finset.mem_union, not_or] at h6
  exact F.near_end hd hU h1 h3 h5 h6.1 h6.2

end Facing

end

end E99Hoop.Price
