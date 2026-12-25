module

public import E99Hoop.Basic

@[expose] public section

/-!
# Delaunay library 1: triangles by orientations (Lean push HDEL)

`ori a b z` is twice the signed area of the triangle `a b z`: positive when `z` lies to the left of the line from `a` to `b`.
Main statements: the hull of a counterclockwise triangle is the set where the three orientations are `≥ 0`
(`mem_convexHull_tri`), its interior the set where they are `> 0` (`mem_interior_tri`); a set of three points whose hull has
inner points can be named counterclockwise (`exists_triOf`).
Degenerate case: three points on one line have `ori = 0`, and their hull has no inner point; `TriOf` excludes them.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

noncomputable section

/-- Twice the signed area of the triangle `a b z`; `Ccw a b z` says it is positive. -/
def ori (a b z : ℝ²) : ℝ := cross (b - a) (z - a)

theorem ori_eq (a b z : ℝ²) : ori a b z = (b 0 - a 0) * (z 1 - a 1) - (b 1 - a 1) * (z 0 - a 0) := rfl

theorem ccw_iff_ori {a b c : ℝ²} : Ccw a b c ↔ 0 < ori a b c := Iff.rfl

theorem triArea_eq_ori (a b c : ℝ²) : triArea a b c = |ori a b c| / 2 := rfl

theorem ori_rotate (a b c : ℝ²) : ori b c a = ori a b c := by
  simp only [ori_eq]
  ring

theorem ori_rotate' (a b c : ℝ²) : ori c a b = ori a b c := by
  simp only [ori_eq]
  ring

theorem ori_swap (a b z : ℝ²) : ori b a z = -ori a b z := by
  simp only [ori_eq]
  ring

@[simp] theorem ori_left (a b : ℝ²) : ori a b a = 0 := by
  simp only [ori_eq]
  ring

@[simp] theorem ori_right (a b : ℝ²) : ori a b b = 0 := by
  simp only [ori_eq]
  ring

@[simp] theorem ori_same (a z : ℝ²) : ori a a z = 0 := by
  simp only [ori_eq]
  ring

theorem ori_sum (a b c z : ℝ²) : ori a b z + ori b c z + ori c a z = ori a b c := by
  simp only [ori_eq]
  ring

theorem ne_of_ori_ne {a b z : ℝ²} (h : ori a b z ≠ 0) : a ≠ b := by
  rintro rfl
  exact h (ori_same a z)

theorem ori_comb2 (a b p q : ℝ²) {s t : ℝ} (h : s + t = 1) : ori a b (s • p + t • q) = s * ori a b p + t * ori a b q := by
  obtain rfl : s = 1 - t := by linarith
  simp only [ori_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem ori_comb3 (a b p q r : ℝ²) {s t u : ℝ} (h : s + t + u = 1) :
    ori a b (s • p + t • q + u • r) = s * ori a b p + t * ori a b q + u * ori a b r := by
  obtain rfl : s = 1 - t - u := by linarith
  simp only [ori_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Moving `z` by `t • v`. -/
theorem ori_add_smul (a b z v : ℝ²) (t : ℝ) : ori a b (z + t • v) = ori a b z + t * cross (b - a) v := by
  simp only [ori_eq, cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Moving `z` towards `w`. -/
theorem ori_toward (a b z w : ℝ²) (t : ℝ) : ori a b (z + t • (w - z)) = (1 - t) * ori a b z + t * ori a b w := by
  simp only [ori_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem cross_sub_J {a b : ℝ²} : cross (b - a) (J (b - a)) = ‖b - a‖ ^ 2 := by
  rw [norm_sq_eq]
  simp only [cross, J_zero_coord, J_one_coord]
  ring

theorem cross_sub_J_pos {a b : ℝ²} (h : a ≠ b) : 0 < cross (b - a) (J (b - a)) := by
  rw [cross_sub_J]
  have : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  positivity

/-- Barycentric coordinates. -/
theorem ori_bary (a b c z : ℝ²) : ori a b c • z = ori b c z • a + ori c a z • b + ori a b z • c := by
  apply ext2 <;> simp only [ori_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem eq_bary {a b c : ℝ²} (h : ori a b c ≠ 0) (z : ℝ²) :
    z = (ori b c z / ori a b c) • a + (ori c a z / ori a b c) • b + (ori a b z / ori a b c) • c ∧
      ori b c z / ori a b c + ori c a z / ori a b c + ori a b z / ori a b c = 1 := by
  constructor
  · have h1 := congrArg (fun v => (ori a b c)⁻¹ • v) (ori_bary a b c z)
    simp only [smul_smul, inv_mul_cancel₀ h, one_smul, smul_add] at h1
    simpa only [div_eq_inv_mul] using h1
  · rw [← add_div, ← add_div, div_eq_one_iff_eq h, ← ori_sum a b c z]
    ring

theorem continuous_ori (a b : ℝ²) : Continuous fun z => ori a b z := by
  simp only [ori_eq]
  fun_prop

theorem isOpen_ori_pos (a b : ℝ²) : IsOpen {z | 0 < ori a b z} := isOpen_lt continuous_const (continuous_ori a b)
theorem isClosed_ori_nonneg (a b : ℝ²) : IsClosed {z | 0 ≤ ori a b z} := isClosed_le continuous_const (continuous_ori a b)

theorem convex_ori_nonneg (a b : ℝ²) : Convex ℝ {z | 0 ≤ ori a b z} := by
  intro x hx y hy s t hs ht hst
  rw [mem_ofPred_eq] at *
  rw [ori_comb2 a b x y hst]
  positivity

theorem convex_ori_nonpos (a b : ℝ²) : Convex ℝ {z | ori a b z ≤ 0} := by
  have h := convex_ori_nonneg b a
  have h2 : {z | 0 ≤ ori b a z} = {z | ori a b z ≤ 0} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, ori_swap, neg_nonneg]
  rwa [h2] at h

theorem convex_ori_pos (a b : ℝ²) : Convex ℝ {z | 0 < ori a b z} := by
  intro x hx y hy s t hs ht hst
  rw [mem_ofPred_eq] at *
  rw [ori_comb2 a b x y hst]
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst
    rw [hst]
    linarith
  · have := mul_pos hs' hx
    have := mul_nonneg ht hy.le
    linarith

theorem comb3_mem {S : Set ℝ²} (hS : Convex ℝ S) {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h : s + t + u = 1) : s • a + t • b + u • c ∈ S := by
  have := hS.sum_mem (t := Finset.univ) (w := ![s, t, u]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h]) (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

/-- The hull of a counterclockwise triangle. -/
theorem mem_convexHull_tri {a b c : ℝ²} (h : 0 < ori a b c) {z : ℝ²} :
    z ∈ convexHull ℝ ({a, b, c} : Set ℝ²) ↔ 0 ≤ ori a b z ∧ 0 ≤ ori b c z ∧ 0 ≤ ori c a z := by
  constructor
  · intro hz
    have hsub : convexHull ℝ ({a, b, c} : Set ℝ²) ⊆ {z | 0 ≤ ori a b z} ∩ ({z | 0 ≤ ori b c z} ∩ {z | 0 ≤ ori c a z}) := by
      refine convexHull_min ?_ ((convex_ori_nonneg a b).inter ((convex_ori_nonneg b c).inter (convex_ori_nonneg c a)))
      rintro x (rfl | rfl | rfl)
      · exact ⟨by simp, by simpa [ori_rotate] using h.le, by simp⟩
      · exact ⟨by simp, by simp, by simpa [ori_rotate'] using h.le⟩
      · exact ⟨h.le, by simp, by simp⟩
    exact hsub hz
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hz, hs⟩ := eq_bary h.ne' z
    rw [hz]
    have hsub := subset_convexHull ℝ ({a, b, c} : Set ℝ²)
    exact comb3_mem (convex_convexHull ℝ _) (hsub (by simp)) (hsub (by simp)) (hsub (by simp))
      (by positivity) (by positivity) (by positivity) hs

/-- A small move inside an open set. -/
theorem exists_move {U : Set ℝ²} (hU : IsOpen U) {z : ℝ²} (hz : z ∈ U) (v : ℝ²) :
    ∃ η > 0, ∀ t : ℝ, |t| ≤ η → z + t • v ∈ U := by
  have hc : Continuous fun t : ℝ => z + t • v := by fun_prop
  have h0 : (fun t : ℝ => z + t • v) ⁻¹' U ∈ nhds (0 : ℝ) :=
    (hU.preimage hc).mem_nhds (by simpa using hz)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h0
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  exact hb (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)

/-- Inner points of a set on the left of a line lie strictly on the left. -/
theorem ori_pos_of_mem_interior {a b : ℝ²} (hab : a ≠ b) {S : Set ℝ²} (hS : ∀ z ∈ S, 0 ≤ ori a b z) {z : ℝ²}
    (hz : z ∈ interior S) : 0 < ori a b z := by
  obtain ⟨η, hη, h⟩ := exists_move isOpen_interior hz (J (b - a))
  have h1 := hS _ (interior_subset (h (-η) (by rw [abs_neg, abs_of_pos hη])))
  rw [ori_add_smul] at h1
  have := mul_pos hη (cross_sub_J_pos hab)
  linarith

theorem ne_of_ori_pos {a b c : ℝ²} (h : 0 < ori a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a :=
  ⟨ne_of_ori_ne h.ne', ne_of_ori_ne (z := a) (by rw [ori_rotate]; exact h.ne'), ne_of_ori_ne (z := b) (by rw [ori_rotate']; exact h.ne')⟩

/-- The inner points of a counterclockwise triangle. -/
theorem mem_interior_tri {a b c : ℝ²} (h : 0 < ori a b c) {z : ℝ²} :
    z ∈ interior (convexHull ℝ ({a, b, c} : Set ℝ²)) ↔ 0 < ori a b z ∧ 0 < ori b c z ∧ 0 < ori c a z := by
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h
  constructor
  · intro hz
    exact ⟨ori_pos_of_mem_interior hab (fun w hw => ((mem_convexHull_tri h).1 hw).1) hz,
      ori_pos_of_mem_interior hbc (fun w hw => ((mem_convexHull_tri h).1 hw).2.1) hz,
      ori_pos_of_mem_interior hca (fun w hw => ((mem_convexHull_tri h).1 hw).2.2) hz⟩
  · intro hz
    have ho : IsOpen ({z | 0 < ori a b z} ∩ ({z | 0 < ori b c z} ∩ {z | 0 < ori c a z})) :=
      (isOpen_ori_pos a b).inter ((isOpen_ori_pos b c).inter (isOpen_ori_pos c a))
    refine interior_maximal ?_ ho hz
    rintro w ⟨h1, h2, h3⟩
    exact (mem_convexHull_tri h).2 ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩

theorem interior_tri_nonempty {a b c : ℝ²} (h : 0 < ori a b c) : (interior (convexHull ℝ ({a, b, c} : Set ℝ²))).Nonempty := by
  refine ⟨(1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c, (mem_interior_tri h).2 ?_⟩
  rw [ori_comb3 _ _ _ _ _ (by norm_num), ori_comb3 _ _ _ _ _ (by norm_num), ori_comb3 _ _ _ _ _ (by norm_num)]
  simp only [ori_left, ori_right, ori_rotate]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- An inner point of `A` that lies in a convex set `B` with inner points: the interiors meet. -/
theorem interior_inter_of_mem {A B : Set ℝ²} (hB : Convex ℝ B) (hBi : (interior B).Nonempty) {w : ℝ²} (hA : w ∈ interior A)
    (hw : w ∈ B) : (interior A ∩ interior B).Nonempty := by
  have h : w ∈ closure (interior B) := by
    rw [hB.closure_interior_eq_closure_of_nonempty_interior hBi]
    exact subset_closure hw
  exact mem_closure_iff.1 h _ isOpen_interior hA

/-- A point of the line through `a` and `b`. -/
theorem exists_param {a b x : ℝ²} (hab : a ≠ b) (h : ori a b x = 0) : ∃ m : ℝ, x = (1 - m) • a + m • b := by
  have hn : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    have := cross_sub_J_pos hab
    rw [cross_sub_J, norm_sq_eq] at this
    simpa using this
  refine ⟨((x 0 - a 0) * (b 0 - a 0) + (x 1 - a 1) * (b 1 - a 1)) / ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), ?_⟩
  rw [ori_eq] at h
  apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp
  · linear_combination (-(b 1 - a 1)) * h
  · linear_combination (b 0 - a 0) * h

/-- `T` is the vertex set of the counterclockwise triangle `a b c`. -/
def TriOf (T : Finset ℝ²) (a b c : ℝ²) : Prop := (T : Set ℝ²) = {a, b, c} ∧ 0 < ori a b c

namespace TriOf

variable {T T' : Finset ℝ²} {a b c : ℝ²}

theorem mem_iff (h : TriOf T a b c) {t : ℝ²} : t ∈ T ↔ t = a ∨ t = b ∨ t = c := by
  rw [← Finset.mem_coe, h.1]
  rfl

theorem rotate (h : TriOf T a b c) : TriOf T b c a := by
  refine ⟨?_, by rw [ori_rotate]; exact h.2⟩
  rw [h.1]
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

theorem ha (h : TriOf T a b c) : a ∈ T := h.mem_iff.2 (Or.inl rfl)
theorem hb (h : TriOf T a b c) : b ∈ T := h.mem_iff.2 (Or.inr (Or.inl rfl))
theorem hc (h : TriOf T a b c) : c ∈ T := h.mem_iff.2 (Or.inr (Or.inr rfl))

theorem eq (h : TriOf T a b c) (h' : TriOf T' a b c) : T = T' := by
  apply Finset.coe_injective
  rw [h.1, h'.1]

theorem mem_hull (h : TriOf T a b c) {z : ℝ²} :
    z ∈ convexHull ℝ (T : Set ℝ²) ↔ 0 ≤ ori a b z ∧ 0 ≤ ori b c z ∧ 0 ≤ ori c a z := by
  rw [h.1]
  exact mem_convexHull_tri h.2

theorem mem_int (h : TriOf T a b c) {z : ℝ²} :
    z ∈ interior (convexHull ℝ (T : Set ℝ²)) ↔ 0 < ori a b z ∧ 0 < ori b c z ∧ 0 < ori c a z := by
  rw [h.1]
  exact mem_interior_tri h.2

theorem int_nonempty (h : TriOf T a b c) : (interior (convexHull ℝ (T : Set ℝ²))).Nonempty := by
  rw [h.1]
  exact interior_tri_nonempty h.2

theorem card (h : TriOf T a b c) : T.card = 3 := by
  classical
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have : T = {a, b, c} := by
    apply Finset.coe_injective
    rw [h.1]
    simp
  rw [this, Finset.card_eq_three]
  exact ⟨a, b, c, hab, hca.symm, hbc, rfl⟩

end TriOf

/-- The triple `{a, b, c}` as a finite set. -/
theorem exists_triOf_of_ori {a b c : ℝ²} (h : 0 < ori a b c) : ∃ T : Finset ℝ², TriOf T a b c := by
  classical
  exact ⟨{a, b, c}, by simp, h⟩

/-- Three points whose hull has inner points can be named counterclockwise, starting from any of them. -/
theorem exists_triOf {T : Finset ℝ²} (hc : T.card = 3) (hi : (interior (convexHull ℝ (T : Set ℝ²))).Nonempty) :
    ∃ a b c, TriOf T a b c := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
  have hne : ori a b c ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hi
    have hsub : ∀ w ∈ convexHull ℝ ((({a, b, c} : Finset ℝ²)) : Set ℝ²), 0 ≤ ori a b w ∧ ori a b w ≤ 0 := by
      intro w hw
      have h2 : convexHull ℝ ((({a, b, c} : Finset ℝ²)) : Set ℝ²) ⊆ {z | 0 ≤ ori a b z} ∩ {z | ori a b z ≤ 0} := by
        refine convexHull_min ?_ ((convex_ori_nonneg a b).inter (convex_ori_nonpos a b))
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · simp
        · simp
        · simp [h0]
      exact h2 hw
    have h1 := ori_pos_of_mem_interior hab (fun w hw => (hsub w hw).1) hz
    linarith [(hsub z (interior_subset hz)).2]
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨b, a, c, ?_, by rw [ori_swap]; linarith⟩
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    tauto
  · exact ⟨a, b, c, by simp, h⟩

theorem exists_triOf_first {T : Finset ℝ²} {a b c p : ℝ²} (h : TriOf T a b c) (hp : p ∈ T) : ∃ q r, TriOf T p q r := by
  rcases h.mem_iff.1 hp with rfl | rfl | rfl
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h.rotate⟩
  · exact ⟨_, _, h.rotate.rotate⟩

/-- Two corners are the ends of a directed edge, in one order or the other. -/
theorem exists_triOf_edge {T : Finset ℝ²} {a b c p q : ℝ²} (h : TriOf T a b c) (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) :
    ∃ r, TriOf T p q r ∨ TriOf T q p r := by
  obtain ⟨x, y, h1⟩ := exists_triOf_first h hp
  rcases h1.mem_iff.1 hq with rfl | rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨_, Or.inl h1⟩
  · exact ⟨_, Or.inr h1.rotate.rotate⟩

end

end E99Hoop
