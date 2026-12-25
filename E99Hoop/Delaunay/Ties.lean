module

public import E99Hoop.Delaunay.Disk

@[expose] public section

/-!
# Delaunay library 3: a Delaunay triangle at a point, and ties on a circle (Lean push HDEL)

- `exists_dtri` (L1 of the plan, without a perturbation): a point `z` of the hull of `Y` off the lines through two points of `Y` lies in
  a triangle whose open circumdisk holds no point of `Y`. Proof: among the triangles with corners in `Y` that contain `z` take one
  with the least lifted height at `z`.
- `exists_tri_avoiding` (in place of L0 and L4): let the points of `P` lie on one circle and let `𝒮` be triangles with corners in `P` and
  disjoint interiors, none of which contains `z`. Then a triangle with corners in `P` contains `z` and has its interior off all of `𝒮`.
Degenerate cases: any number of points on the circle; `𝒮` empty. Points `z` on a line through two points of `Y` are excluded here
(`Gen`); `Exist.lean` reaches them by closure.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

noncomputable section

/-- `z` is on no line through two points of `P`, and isn't in `P`. -/
def Gen (P : Finset ℝ²) (z : ℝ²) : Prop := z ∉ P ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ori p q z ≠ 0

theorem Gen.mono {P Q : Finset ℝ²} {z : ℝ²} (h : Gen P z) (hQ : Q ⊆ P) : Gen Q z :=
  ⟨fun hz => h.1 (hQ hz), fun p hp q hq hne => h.2 p (hQ hp) q (hQ hq) hne⟩

/-- Carathéodory in the plane. -/
theorem exists_triple {P : Finset ℝ²} {z : ℝ²} (hz : z ∈ convexHull ℝ (P : Set ℝ²)) (hg : Gen P z) :
    ∃ T ⊆ P, (∃ a b c, TriOf T a b c) ∧ z ∈ convexHull ℝ (T : Set ℝ²) := by
  classical
  rw [convexHull_eq_union] at hz
  simp only [exists_prop, Set.mem_iUnion] at hz
  obtain ⟨t, ht, hind, hzt⟩ := hz
  have ht' : t ⊆ P := by exact_mod_cast ht
  have hcard : t.card ≤ 3 := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → ℝ²)))
    have h3 : Module.finrank ℝ ℝ² = 2 := by simp
    rw [Fintype.card_coe] at h1
    omega
  have hcol : ∀ p q : ℝ², ∀ S : Set ℝ², (∀ x ∈ S, ori p q x = 0) → ∀ x ∈ convexHull ℝ S, ori p q x = 0 := by
    intro p q S hS x hx
    have hsub : convexHull ℝ S ⊆ {z | 0 ≤ ori p q z} ∩ {z | ori p q z ≤ 0} :=
      convexHull_min (fun y hy => ⟨(hS y hy).ge, (hS y hy).le⟩) ((convex_ori_nonneg p q).inter (convex_ori_nonpos p q))
    exact le_antisymm (hsub hx).2 (hsub hx).1
  have h03 : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases h03 with h | h | h | h
  · rw [Finset.card_eq_zero.1 h] at hzt
    simp at hzt
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
    simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzt
    exact absurd (hzt ▸ ht' (by simp)) hg.1
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h
    exfalso
    refine hg.2 p (ht' (by simp)) q (ht' (by simp)) hpq (hcol p q _ ?_ z hzt)
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 h
    have hne : ori p q r ≠ 0 := by
      intro h0
      refine hg.2 p (ht' (by simp)) q (ht' (by simp)) hpq (hcol p q _ ?_ z hzt)
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · simp
      · simp
      · exact h0
    refine ⟨_, ht', ?_, hzt⟩
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨q, p, r, ?_, by rw [ori_swap]; linarith⟩
      ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      tauto
    · exact ⟨p, q, r, by simp, h⟩

/-- The lifted height at `z` of the plane over the triangle `a b c`, less `|z|²`: `r² - |z - O|²` for its circumcircle. -/
def lift (z a b c : ℝ²) : ℝ :=
  ori b c z / ori a b c * (ori c a z / ori a b c) * dist a b ^ 2 + ori c a z / ori a b c * (ori a b z / ori a b c) * dist b c ^ 2
    + ori a b z / ori a b c * (ori b c z / ori a b c) * dist c a ^ 2

theorem lift_rotate (z a b c : ℝ²) : lift z b c a = lift z a b c := by
  unfold lift
  rw [ori_rotate a b c]
  ring

/-- If `y` lies in the open circumdisk, replacing the right corner by `y` keeps `z` and lowers the height. -/
theorem lift_improve {a b c z y O : ℝ²} {r : ℝ} (h : 0 < ori a b c) (ha : dist a O = r) (hb : dist b O = r) (hc : dist c O = r)
    (hy : dist y O < r) (s0 : 0 < ori b c z) (hs' : 0 < ori b c y)
    (h1 : ori b c z * ori c a y ≤ ori c a z * ori b c y) (h2 : ori b c z * ori a b y ≤ ori a b z * ori b c y) :
    0 < ori y b c ∧ z ∈ convexHull ℝ ({y, b, c} : Set ℝ²) ∧ lift z y b c < lift z a b c := by
  have hD : ori y b c = ori b c y := (ori_rotate y b c).symm
  have hD0 : 0 < ori y b c := by rw [hD]; exact hs'
  have i1 : ori y b z * ori a b c = ori a b z * ori b c y - ori b c z * ori a b y := by
    simp only [ori_eq]
    ring
  have i2 : ori c y z * ori a b c = ori c a z * ori b c y - ori b c z * ori c a y := by
    simp only [ori_eq]
    ring
  have j1 : 0 ≤ ori y b z := nonneg_of_mul_nonneg_left (by rw [i1]; linarith) h
  have j2 : 0 ≤ ori c y z := nonneg_of_mul_nonneg_left (by rw [i2]; linarith) h
  refine ⟨hD0, (mem_convexHull_tri hD0).2 ⟨j1, s0.le, j2⟩, ?_⟩
  obtain ⟨e1, k1⟩ := eq_bary h.ne' z
  obtain ⟨e2, k2⟩ := eq_bary hD0.ne' z
  have d1 := dist_sq_comb3 O a b c k1
  have d2 := dist_sq_comb3 O y b c k2
  rw [← e1, ha, hb, hc] at d1
  rw [← e2, hb, hc] at d2
  have hμ : 0 < ori b c z / ori y b c := div_pos s0 hD0
  have hyr : dist y O ^ 2 < r ^ 2 := by
    have := dist_nonneg (x := y) (y := O)
    gcongr
  have hm := mul_pos hμ (sub_pos.2 hyr)
  unfold lift
  have w1 : ori b c z / ori a b c * r ^ 2 + ori c a z / ori a b c * r ^ 2 + ori a b z / ori a b c * r ^ 2 = r ^ 2 := by
    rw [← add_mul, ← add_mul, k1, one_mul]
  have w2 : ori b c z / ori y b c * r ^ 2 + ori c y z / ori y b c * r ^ 2 + ori y b z / ori y b c * r ^ 2 = r ^ 2 := by
    rw [← add_mul, ← add_mul, k2, one_mul]
  linarith

/-- One of three ratios with positive denominators is the greatest and positive. -/
theorem exists_best {s t u s' t' u' : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (h : 0 < s' + t' + u') :
    (0 < s' ∧ s * t' ≤ t * s' ∧ s * u' ≤ u * s') ∨ (0 < t' ∧ t * u' ≤ u * t' ∧ t * s' ≤ s * t') ∨
      (0 < u' ∧ u * s' ≤ s * u' ∧ u * t' ≤ t * u') := by
  have key : ∀ {s t u s' t' u' : ℝ}, 0 < s → 0 < t → 0 < u → 0 < s' + t' + u' → s * t' ≤ t * s' → s * u' ≤ u * s' → 0 < s' := by
    intro s t u s' t' u' hs ht hu h h1 h2
    by_contra hle
    have h3 := not_lt.1 hle
    have h4 : s * (s' + t' + u') ≤ (s + t + u) * s' := by linarith
    have h5 : (s + t + u) * s' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
    have := mul_pos hs h
    linarith
  have e1 : s * t' ≤ t * s' ↔ t' / t ≤ s' / s := by rw [div_le_div_iff₀ ht hs]; constructor <;> intro h <;> linarith
  have e2 : s * u' ≤ u * s' ↔ u' / u ≤ s' / s := by rw [div_le_div_iff₀ hu hs]; constructor <;> intro h <;> linarith
  have e3 : t * u' ≤ u * t' ↔ u' / u ≤ t' / t := by rw [div_le_div_iff₀ hu ht]; constructor <;> intro h <;> linarith
  have e4 : t * s' ≤ s * t' ↔ s' / s ≤ t' / t := by rw [div_le_div_iff₀ hs ht]; constructor <;> intro h <;> linarith
  have e5 : u * s' ≤ s * u' ↔ s' / s ≤ u' / u := by rw [div_le_div_iff₀ hs hu]; constructor <;> intro h <;> linarith
  have e6 : u * t' ≤ t * u' ↔ t' / t ≤ u' / u := by rw [div_le_div_iff₀ ht hu]; constructor <;> intro h <;> linarith
  rcases le_total (t' / t) (s' / s) with h1 | h1
  · rcases le_total (u' / u) (s' / s) with h2 | h2
    · exact Or.inl ⟨key hs ht hu h (e1.2 h1) (e2.2 h2), e1.2 h1, e2.2 h2⟩
    · have h3 := h1.trans h2
      exact Or.inr (Or.inr ⟨key hu hs ht (by linarith) (e5.2 h2) (e6.2 h3), e5.2 h2, e6.2 h3⟩)
  · rcases le_total (u' / u) (t' / t) with h2 | h2
    · exact Or.inr (Or.inl ⟨key ht hu hs (by linarith) (e3.2 h2) (e4.2 h1), e3.2 h2, e4.2 h1⟩)
    · have h3 := h1.trans h2
      exact Or.inr (Or.inr ⟨key hu hs ht (by linarith) (e5.2 h3) (e6.2 h2), e5.2 h3, e6.2 h2⟩)

/-- **A Delaunay triangle at a general point of the hull.** -/
theorem exists_dtri {Y : Finset ℝ²} {z : ℝ²} (hz : z ∈ convexHull ℝ (Y : Set ℝ²)) (hg : Gen Y z) :
    ∃ T, DTri Y T ∧ z ∈ convexHull ℝ (T : Set ℝ²) := by
  classical
  set 𝒞 := (Y ×ˢ Y ×ˢ Y).filter (fun t => 0 < ori t.1 t.2.1 t.2.2 ∧ z ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²)) with h𝒞
  have hne : 𝒞.Nonempty := by
    obtain ⟨T, hT, ⟨a, b, c, h⟩, hzT⟩ := exists_triple hz hg
    refine ⟨(a, b, c), ?_⟩
    rw [h𝒞, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨hT h.ha, hT h.hb, hT h.hc⟩, h.2, by rw [← h.1]; exact hzT⟩
  obtain ⟨⟨a, b, c⟩, hm, hmin⟩ := 𝒞.exists_min_image (fun t => lift z t.1 t.2.1 t.2.2) hne
  rw [h𝒞, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hm
  obtain ⟨⟨haY, hbY, hcY⟩, hD, hzT⟩ := hm
  simp only at haY hbY hcY hD hzT
  obtain ⟨T, hT⟩ := exists_triOf_of_ori hD
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos hD
  have hTY : T ⊆ Y := by
    intro t ht
    rcases hT.mem_iff.1 ht with rfl | rfl | rfl <;> assumption
  obtain ⟨O, r, hr, hO⟩ := hT.circum
  refine ⟨T, hT.dtri hTY hO ?_, by rw [hT.1]; exact hzT⟩
  intro y hy
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨z1, z2, z3⟩ := (mem_convexHull_tri hD).1 hzT
  have p1 : 0 < ori b c z := z2.lt_of_ne (hg.2 b hbY c hcY hbc).symm
  have p2 : 0 < ori c a z := z3.lt_of_ne (hg.2 c hcY a haY hca).symm
  have p3 : 0 < ori a b z := z1.lt_of_ne (hg.2 a haY b hbY hab).symm
  have hsum : 0 < ori b c y + ori c a y + ori a b y := by
    have := ori_sum a b c y
    linarith
  have hmem : ∀ u ∈ Y, ∀ v ∈ Y, 0 < ori y u v → z ∈ convexHull ℝ ({y, u, v} : Set ℝ²) → lift z a b c ≤ lift z y u v := by
    intro u hu v hv h1 h2
    refine hmin (y, u, v) ?_
    rw [h𝒞, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨hy, hu, hv⟩, h1, h2⟩
  rcases exists_best p1 p2 p3 hsum with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
  · obtain ⟨k1, k2, k3⟩ := lift_improve hD (hO a hT.ha) (hO b hT.hb) (hO c hT.hc) hlt p1 q1 q2 q3
    exact absurd (hmem b hbY c hcY k1 k2) (not_le.2 k3)
  · obtain ⟨k1, k2, k3⟩ := lift_improve (a := b) (b := c) (c := a) (by rw [ori_rotate]; exact hD) (hO b hT.hb) (hO c hT.hc)
      (hO a hT.ha) hlt p2 q1 q2 q3
    rw [lift_rotate z a b c] at k3
    exact absurd (hmem c hcY a haY k1 k2) (not_le.2 k3)
  · obtain ⟨k1, k2, k3⟩ := lift_improve (a := c) (b := a) (c := b) (by rw [ori_rotate']; exact hD) (hO c hT.hc) (hO a hT.ha)
      (hO b hT.hb) hlt p3 q1 q2 q3
    rw [lift_rotate z b c a, lift_rotate z a b c] at k3
    exact absurd (hmem a haY b hbY k1 k2) (not_le.2 k3)

/-- A point of a triangle's open edge with a direction into the triangle: the interiors of the two triangles meet. -/
theorem inter_of_edge {S : Finset ℝ²} {B : Set ℝ²} {a b c x u : ℝ²} {m : ℝ} (hS : TriOf S a b c) (hm0 : 0 < m) (hm1 : m < 1)
    (hx : x = (1 - m) • a + m • b) (hB : Convex ℝ B) (hBi : (interior B).Nonempty) (hxB : x ∈ B) (huB : u ∈ B)
    (hu : 0 < ori a b u) : (interior (convexHull ℝ (S : Set ℝ²)) ∩ interior B).Nonempty := by
  have h1 : ori a b x = 0 := by rw [hx, ori_comb2 _ _ _ _ (by ring)]; simp
  have h2 : 0 < ori b c x := by
    rw [hx, ori_comb2 _ _ _ _ (by ring), ori_rotate, ori_left, mul_zero, add_zero]
    exact mul_pos (by linarith) hS.2
  have h3 : 0 < ori c a x := by
    rw [hx, ori_comb2 _ _ _ _ (by ring), ori_right, ori_rotate', mul_zero, zero_add]
    exact mul_pos hm0 hS.2
  obtain ⟨η, hη, hmv⟩ := exists_move ((isOpen_ori_pos b c).inter (isOpen_ori_pos c a)) (z := x) ⟨h2, h3⟩ (u - x)
  set t := min η 1 with ht
  have ht0 : 0 < t := lt_min hη one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  obtain ⟨k2, k3⟩ := hmv t (by rw [abs_of_pos ht0]; exact min_le_left _ _)
  refine interior_inter_of_mem hB hBi (w := x + t • (u - x)) (hS.mem_int.2 ⟨?_, k2, k3⟩) ?_
  · rw [ori_toward, h1, mul_zero, zero_add]
    exact mul_pos ht0 hu
  · have : x + t • (u - x) = (1 - t) • x + t • u := by module
    rw [this]
    exact hB hxB huB (by linarith) ht0.le (by ring)

/-- A point strictly between two points on different sides of a line, on the line. -/
theorem exists_cross {a b u v : ℝ²} (hu : 0 < ori a b u) (hv : ori a b v < 0) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ori a b ((1 - l) • u + l • v) = 0 := by
  have hd : 0 < ori a b u - ori a b v := by linarith
  refine ⟨ori a b u / (ori a b u - ori a b v), by positivity, ?_, ?_⟩
  · rw [div_lt_one hd]
    linarith
  · rw [ori_comb2 _ _ _ _ (by ring)]
    field_simp
    ring

/-- Two triangles on one circle: if the second has corners strictly on both sides of an edge of the first, the interiors meet. -/
theorem inter_of_cross {S T : Finset ℝ²} {a b c a' b' c' O u v : ℝ²} {r : ℝ} (hS : TriOf S a b c) (hT : TriOf T a' b' c')
    (hSO : ∀ t ∈ S, dist t O = r) (hTO : ∀ t ∈ T, dist t O = r) (hu : u ∈ T) (hv : v ∈ T) (hu0 : 0 < ori a b u)
    (hv0 : ori a b v < 0) : (interior (convexHull ℝ (S : Set ℝ²)) ∩ interior (convexHull ℝ (T : Set ℝ²))).Nonempty := by
  obtain ⟨hab, -, -⟩ := ne_of_ori_pos hS.2
  obtain ⟨l, l0, l1, hl⟩ := exists_cross hu0 hv0
  have huv : u ≠ v := by
    rintro rfl
    linarith
  have hin := (chord_lt (m := l) huv (hTO u hu) (hTO v hv)).2 ⟨l0, l1⟩
  obtain ⟨m, hm⟩ := exists_param hab hl
  rw [hm] at hin
  obtain ⟨m0, m1⟩ := (chord_lt hab (hSO a hS.ha) (hSO b hS.hb)).1 hin
  have hsub := subset_convexHull ℝ (T : Set ℝ²)
  exact inter_of_edge hS m0 m1 hm (convex_convexHull ℝ _) hT.int_nonempty
    (convex_convexHull ℝ _ (hsub hu) (hsub hv) (by linarith) l0.le (by ring)) (hsub hu) hu0

/-- Cutting an inscribed polygon along a chord between two of its corners. -/
theorem mem_cut {P : Finset ℝ²} {a b z O : ℝ²} {r : ℝ} [DecidablePred fun p => ori a b p ≤ 0] (hP : ∀ p ∈ P, dist p O = r)
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) (hz : z ∈ convexHull ℝ (P : Set ℝ²)) (hz0 : ori a b z < 0) :
    z ∈ convexHull ℝ ((P.filter fun p => ori a b p ≤ 0 : Finset ℝ²) : Set ℝ²) := by
  classical
  set P' := P.filter fun p => ori a b p ≤ 0 with hP'
  set Q := P.filter fun p => ¬ ori a b p ≤ 0 with hQ
  have hun : (P : Set ℝ²) = (P' : Set ℝ²) ∪ (Q : Set ℝ²) := by
    rw [← Finset.coe_union, Finset.filter_union_filter_not_eq]
  have haP' : a ∈ P' := by simp [hP', ha]
  have hbP' : b ∈ P' := by simp [hP', hb]
  have hr : 0 ≤ r := by rw [← hP a ha]; exact dist_nonneg
  rcases Q.eq_empty_or_nonempty with hQe | hQn
  · rw [hun, hQe, Finset.coe_empty, union_empty] at hz
    exact hz
  rw [hun, convexHull_union ⟨a, haP'⟩ (by exact_mod_cast hQn), mem_convexJoin] at hz
  obtain ⟨u, hu, v, hv, hzuv⟩ := hz
  have hu0 : ori a b u ≤ 0 := by
    refine convexHull_min ?_ (convex_ori_nonpos a b) hu
    intro x hx
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  have hv0 : 0 < ori a b v := by
    refine convexHull_min ?_ (convex_ori_pos a b) hv
    intro x hx
    exact not_le.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  rcases hu0.eq_or_lt with hu1 | hu1
  · exfalso
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hzuv
    rw [ori_comb2 _ _ _ _ hst, hu1] at hz0
    have := mul_nonneg ht hv0.le
    linarith
  obtain ⟨l, l0, l1, hl⟩ := exists_cross hv0 hu1
  set x := (1 - l) • v + l • u with hx
  have hball : ∀ p ∈ convexHull ℝ (P : Set ℝ²), dist p O ≤ r := by
    intro p hp
    have : convexHull ℝ (P : Set ℝ²) ⊆ Metric.closedBall O r :=
      convexHull_min (fun q hq => by rw [Metric.mem_closedBall]; exact (hP q hq).le) (convex_closedBall O r)
    exact this hp
  have hP'P : (P' : Set ℝ²) ⊆ P := by exact_mod_cast Finset.filter_subset _ _
  have hQP : (Q : Set ℝ²) ⊆ P := by exact_mod_cast Finset.filter_subset _ _
  have hxr : dist x O ≤ r := hball x (convex_convexHull ℝ _ (convexHull_mono hQP hv) (convexHull_mono hP'P hu) (by linarith) l0.le (by ring))
  obtain ⟨m, hm⟩ := exists_param hab hl
  have hxr2 : dist x O ^ 2 ≤ r ^ 2 := by gcongr
  rw [hm] at hxr2
  obtain ⟨m0, m1⟩ := (chord_le hab (hP a ha) (hP b hb)).1 hxr2
  have hsub := subset_convexHull ℝ (P' : Set ℝ²)
  have hxP' : x ∈ convexHull ℝ (P' : Set ℝ²) := by
    rw [hm]
    exact convex_convexHull ℝ _ (hsub haP') (hsub hbP') (by linarith) m0 (by ring)
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hzuv
  -- `z = s u + t v`, and `v = (x - l u)/(1 - l)`
  have hl1 : 0 < 1 - l := by linarith
  have e1 : (1 - l) * ori a b v + l * ori a b u = 0 := by rw [← ori_comb2 _ _ _ _ (by ring)]; exact hl
  rw [ori_comb2 _ _ _ _ hst] at hz0
  have htl : t ≤ 1 - l := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : s < l := by linarith
    have h2 := mul_pos (sub_pos.2 hlt) hv0
    have h3 := mul_pos_of_neg_of_neg (sub_neg.2 h1) hu1
    nlinarith
  have hv' : s • u + t • v = (s - t / (1 - l) * l) • u + (t / (1 - l)) • x := by
    rw [hx, smul_add, smul_smul, smul_smul, sub_smul, div_mul_cancel₀ _ hl1.ne']
    abel
  rw [hv']
  have hq1 : t / (1 - l) ≤ 1 := (div_le_one hl1).2 htl
  have hq0 : 0 ≤ t / (1 - l) := div_nonneg ht hl1.le
  have hq2 : s - t / (1 - l) * l + t / (1 - l) = 1 := by
    field_simp
    linear_combination (1 - l) * hst
  exact convex_convexHull ℝ _ hu hxP' (by linarith) hq0 hq2

/-- **Ties.** On one circle, a triangle at `z` that avoids given triangles off `z`. -/
theorem exists_tri_avoiding {O z : ℝ²} {r : ℝ} (P : Finset ℝ²) :
    (∀ p ∈ P, dist p O = r) → z ∈ convexHull ℝ (P : Set ℝ²) → Gen P z → ∀ 𝒮 : Finset (Finset ℝ²),
      (∀ S ∈ 𝒮, S ⊆ P ∧ ∃ a b c, TriOf S a b c) →
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set ℝ²))) (interior (convexHull ℝ (T : Set ℝ²)))) →
      (∀ S ∈ 𝒮, z ∉ convexHull ℝ (S : Set ℝ²)) →
      ∃ T ⊆ P, (∃ a b c, TriOf T a b c) ∧ z ∈ convexHull ℝ (T : Set ℝ²) ∧
        ∀ S ∈ 𝒮, Disjoint (interior (convexHull ℝ (S : Set ℝ²))) (interior (convexHull ℝ (T : Set ℝ²))) := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
  intro hP hz hg 𝒮 h𝒮 hdisj hz𝒮
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
  · obtain ⟨T, h1, h2, h3⟩ := exists_triple hz hg
    exact ⟨T, h1, h2, h3, by simp⟩
  -- a side of `S` that separates `z` from `S`
  obtain ⟨hSP, a₀, b₀, c₀, hS0⟩ := h𝒮 S hS
  obtain ⟨a, b, c, hSabc, hz0⟩ : ∃ a b c, TriOf S a b c ∧ ori a b z < 0 := by
    have h1 := hz𝒮 S hS
    rw [hS0.mem_hull] at h1
    by_contra hcon
    push Not at hcon
    exact h1 ⟨hcon _ _ _ hS0, hcon _ _ _ hS0.rotate, hcon _ _ _ hS0.rotate.rotate⟩
  obtain ⟨hab, -, -⟩ := ne_of_ori_pos hSabc.2
  set P' := P.filter fun p => ori a b p ≤ 0 with hP'
  have hP'P : P' ⊆ P := Finset.filter_subset _ _
  have hcP' : c ∉ P' := by
    rw [hP', Finset.mem_filter, not_and, not_le]
    exact fun _ => hSabc.2
  have hss : P' ⊂ P := (Finset.ssubset_iff_of_subset hP'P).2 ⟨c, hSP hSabc.hc, hcP'⟩
  obtain ⟨T, hTP, ⟨a', b', c', hT⟩, hzT, hTd⟩ := ih P' hss (fun p hp => hP p (hP'P hp))
    (mem_cut hP (hSP hSabc.ha) (hSP hSabc.hb) hab hz hz0) (hg.mono hP'P) (𝒮.filter fun S => S ⊆ P')
    (fun S' hS' => ⟨(Finset.mem_filter.1 hS').2, (h𝒮 S' (Finset.mem_filter.1 hS').1).2⟩)
    (fun S' hS' T' hT' hne => hdisj S' (Finset.mem_filter.1 hS').1 T' (Finset.mem_filter.1 hT').1 hne)
    (fun S' hS' => hz𝒮 S' (Finset.mem_filter.1 hS').1)
  refine ⟨T, hTP.trans hP'P, ⟨a', b', c', hT⟩, hzT, fun S' hS' => ?_⟩
  by_cases hsub : S' ⊆ P'
  · exact hTd S' (Finset.mem_filter.2 ⟨hS', hsub⟩)
  -- `S'` lies on the side of `S`
  obtain ⟨hS'P, a₁, b₁, c₁, hS1⟩ := h𝒮 S' hS'
  obtain ⟨u, huS', huP'⟩ := Finset.not_subset.1 hsub
  have hu0 : 0 < ori a b u := by
    rw [hP', Finset.mem_filter, not_and, not_le] at huP'
    exact huP' (hS'P huS')
  have hall : ∀ v ∈ S', 0 ≤ ori a b v := by
    intro v hv
    by_contra hlt
    rw [not_le] at hlt
    have hmeet := inter_of_cross hSabc hS1 (fun t ht => hP t (hSP ht)) (fun t ht => hP t (hS'P ht)) huS' hv hu0 hlt
    have hne : S ≠ S' := by
      rintro rfl
      rcases hSabc.mem_iff.1 hv with rfl | rfl | rfl
      · simp at hlt
      · simp at hlt
      · linarith [hSabc.2]
    exact Set.not_disjoint_iff_nonempty_inter.2 hmeet (hdisj S hS S' hS' hne)
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have h1 : 0 < ori a b w := by
    refine ori_pos_of_mem_interior hab (fun q hq => ?_) hw1
    exact convexHull_min (fun v hv => hall v hv) (convex_ori_nonneg a b) hq
  have h2 : ori a b w ≤ 0 :=
    convexHull_min (fun v hv => (Finset.mem_filter.1 (hTP hv)).2) (convex_ori_nonpos a b) (interior_subset hw2)
  linarith

end

end E99Hoop
