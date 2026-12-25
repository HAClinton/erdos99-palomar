module

public import E99Hoop.Delaunay.Lattice

@[expose] public section

/-!
# Delaunay library 12: forms for the users, and examples (Lean push HDEL)

- `IsDelaunay.card_edge_eq_two`: an edge that isn't a side of the hull is in exactly two triangles, as a cardinality.
- `IsDelaunay.exists_across_of_cover`: inside a covered region every side has a triangle on each side.
- `IsDelaunay.card_meeting_le`: at most `8(r + 2)²` admissible triangles meet a disk of radius `r`.
- `unitLattice_cover`: every point of the plane is within 1 of a unit lattice.
Examples, so that no bundle of hypotheses is empty:
- `lattice_example`: a finite part of a unit lattice, a Delaunay triangulation of it, and the six unit triangles at a site; it uses
  `exists_region`, `IsDelaunay.region`, `Match` and `six_triangles` together.
- `short_sides_example`: the unit triangle fulfils all hypotheses of C1 (`IsDelaunay.admissible_of_short_sides`).
-/

open scoped EuclideanGeometry
open Real Set MeasureTheory

namespace E99Hoop

noncomputable section

namespace IsDelaunay

variable {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)}

open Classical in
/-- **An inner edge is in exactly two triangles.** -/
theorem card_edge_eq_two (h : IsDelaunay Y 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) {a b c : ℝ²} (h1 : TriOf T a b c)
    (hy : ∃ y ∈ convexHull ℝ (Y : Set ℝ²), ori a b y < 0) : (𝒯.filter fun S => a ∈ S ∧ b ∈ S).card = 2 := by
  obtain ⟨T', ⟨hT', hne, ha, hb⟩, hu⟩ := h.existsUnique_across hT h1 hy
  rw [Finset.card_eq_two]
  refine ⟨T, T', hne.symm, ?_⟩
  ext S
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hS, haS, hbS⟩
    by_cases hST : S = T
    · exact Or.inl hST
    · exact Or.inr (hu S ⟨hS, hST, haS, hbS⟩)
  · rintro (rfl | rfl)
    · exact ⟨hT, h1.ha, h1.hb⟩
    · exact ⟨hT', ha, hb⟩

/-- **L6 inside a covered region:** if every point within 1.1 of some point `z` of the side `a b` is within 1 of `Y`, the side isn't a side
of the hull, and a triangle lies across it. -/
theorem exists_across_of_cover (h : IsDelaunay Y 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) {a b c z : ℝ²} (h1 : TriOf T a b c)
    (hz : z ∈ segment ℝ a b) (hcov : ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ Y, dist x y ≤ 1) : ∃ T' ∈ 𝒯, ∃ d, TriOf T' b a d := by
  obtain ⟨hab, -, -⟩ := ne_of_ori_pos h1.2
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  refine h.exists_across hT h1 ⟨s • a + t • b + (-(1 / 20 / ‖b - a‖)) • J (b - a), ?_, ?_⟩
  · refine closedBall_subset_hull_of_cover hcov ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_J, norm_neg, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
  · rw [ori_add_smul, ori_comb2 _ _ _ _ hst, ori_left, ori_right, mul_zero, mul_zero, add_zero, zero_add, neg_mul]
    exact neg_neg_of_pos (mul_pos (by positivity) (cross_sub_J_pos hab))

/-- **Few triangles meet a disk.** -/
theorem card_meeting_le (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {z : ℝ²} {r : ℝ} (hr : 0 ≤ r) (hA : ∀ T ∈ 𝒮, AdmissibleF T)
    (hm : ∀ T ∈ 𝒮, (convexHull ℝ (T : Set ℝ²) ∩ Metric.closedBall z r).Nonempty) : (𝒮.card : ℝ) ≤ 8 * (r + 2) ^ 2 := by
  have h1 := h.card_mul_le h𝒮 (z := z) (R := r + 2) (by linarith) (fun T hT => (hA T hT).le_triVol) (by
    intro T hT t ht
    obtain ⟨x, hx, hxz⟩ := hm T hT
    have h2 := (hA T hT).dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 ht)) hx
    have h3 := Metric.mem_closedBall.1 hxz
    linarith [dist_triangle t x z])
  have h2 : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : π ≤ 3.15 := Real.pi_lt_d2.le
  have h4 : π * (r + 2) ^ 2 ≤ 3.15 * (r + 2) ^ 2 := by gcongr
  have h5 : (𝒮.card : ℝ) * (1.732 / 4) ≤ 𝒮.card * (√3 / 4) := by gcongr
  have h6 : 0 ≤ (r + 2) ^ 2 := sq_nonneg _
  linarith

end IsDelaunay

theorem ori_lat_pos (θ : ℝ) : 0 < ori 0 (e θ) (e (θ + π / 3)) := by
  rw [ori, sub_zero, sub_zero, cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]
  positivity

/-- Every point is within 1 of a site. -/
theorem unitLattice_cover (θ : ℝ) (o x : ℝ²) : ∃ s ∈ unitLattice θ o, dist x s ≤ 1 := by
  obtain ⟨hz, -⟩ := eq_bary (ori_lat_pos θ).ne' (x - o)
  set α := ori (e (θ + π / 3)) 0 (x - o) / ori 0 (e θ) (e (θ + π / 3))
  set β := ori 0 (e θ) (x - o) / ori 0 (e θ) (e (θ + π / 3))
  refine ⟨o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)), ⟨round α, round β, rfl⟩, ?_⟩
  have e1 : x - (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) =
      (α - round α) • e θ + (β - round β) • e (θ + π / 3) := by
    rw [← sub_sub, hz]
    module
  have h1 := abs_le.1 (abs_sub_round α)
  have h2 := abs_le.1 (abs_sub_round β)
  have h3 : dist x (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) ^ 2 ≤ 1 := by
    rw [dist_eq_norm, e1, norm_sq_lat]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
      sq_nonneg (α - round α - (β - round β))]
  exact (sq_le_one_iff₀ dist_nonneg).1 h3

/-- **Example: the unit lattice.** A finite part of it has a Delaunay triangulation, and at the site `a` it consists of the six unit
triangles. -/
theorem lattice_example (θ : ℝ) (a : ℝ²) : ∃ (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), (A : Set ℝ²) ⊆ unitLattice θ a ∧ IsDelaunay A 𝒯 ∧
    Match A θ a 0 ∧ ∀ k : ℕ, ∃ T ∈ 𝒯, TriOf T a (nbr θ a k) (nbr θ a (k + 1)) := by
  have hcov : ∀ z ∈ ({a} : Set ℝ²), ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ unitLattice θ a, dist x y ≤ 1 :=
    fun _ _ x _ => unitLattice_cover θ a x
  have hU : ({a} : Set ℝ²) ⊆ Metric.closedBall a 0 := by
    rintro x rfl
    simp
  obtain ⟨A, 𝒯, hA, h⟩ := exists_region (R := 3) (sep_unitLattice θ a) (singleton_nonempty a) hU (by norm_num) hcov
  have hreg := (h.region (sep_unitLattice θ a) hU (by norm_num) hcov hA).2
  have haA : a ∈ A := (hA a).2 ⟨self_mem_unitLattice θ a, by rw [dist_self]; norm_num⟩
  have hm : Match A θ a 0 :=
    ⟨by norm_num, fun y hy _ => ⟨y, ((hA y).1 hy).1, by rw [dist_self]⟩, fun x hx hd => ⟨x, (hA x).2 ⟨hx, by linarith⟩, by rw [dist_self]⟩⟩
  refine ⟨A, 𝒯, fun y hy => ((hA y).1 (Finset.mem_coe.1 hy)).1, h, hm, fun k => ?_⟩
  obtain ⟨T, hT, p, q, h1, h2, h3⟩ := h.six_triangles hm haA (by rw [dist_self]) (fun T hT haT =>
    (hreg T hT ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 haT), rfl⟩).1) k
  rw [dist_le_zero] at h2 h3
  rw [h2, h3] at h1
  exact ⟨T, hT, h1⟩

/-- **Example: the unit triangle** fulfils the hypotheses of C1. -/
theorem short_sides_example : ∃ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), IsDelaunay Y 𝒯 ∧ Y.Nonempty ∧ Sep (Y : Set ℝ²) ∧
    (∀ x ∈ frontier (convexHull ℝ (Y : Set ℝ²)), ∃ a ∈ Y, ∃ b ∈ Y, x ∈ segment ℝ a b ∧ dist a b ≤ 1) ∧
    ∀ x ∈ convexHull ℝ (Y : Set ℝ²), ∃ y ∈ Y, dist x y ≤ 1 := by
  obtain ⟨Y, hY⟩ := exists_triOf_of_ori (ori_lat_pos 0)
  obtain ⟨𝒯, h⟩ := exists_isDelaunay hY.int_nonempty
  have d1 : dist (0 : ℝ²) (e 0) = 1 := by rw [dist_zero_left, norm_e]
  have d2 : dist (0 : ℝ²) (e (0 + π / 3)) = 1 := by rw [dist_zero_left, norm_e]
  have d3 : dist (e 0) (e (0 + π / 3)) = 1 := by rw [dist_comm, dist_eq_norm, ← e_add_two_pi_div_three, norm_e]
  have hd : ∀ s ∈ Y, ∀ t ∈ Y, s ≠ t → dist s t = 1 := by
    intro s hs t ht hst
    rcases hY.mem_iff.1 hs with rfl | rfl | rfl <;> rcases hY.mem_iff.1 ht with rfl | rfl | rfl <;>
      first | exact absurd rfl hst | assumption | (rw [dist_comm]; assumption)
  have hd' : ∀ s ∈ Y, ∀ t ∈ Y, dist s t ≤ 1 := by
    intro s hs t ht
    by_cases hst : s = t
    · rw [hst, dist_self]
      norm_num
    · exact (hd s hs t ht hst).le
  refine ⟨Y, 𝒯, h, ⟨_, hY.ha⟩, fun s hs t ht hst => (hd s (Finset.mem_coe.1 hs) t (Finset.mem_coe.1 ht) hst).ge, ?_, ?_⟩
  · intro x hx
    have hxK := (Y.finite_toSet.isClosed_convexHull ℝ).frontier_subset hx
    by_cases hxY : x ∈ Y
    · exact ⟨x, hxY, x, hxY, left_mem_segment ℝ x x, hd' x hxY x hxY⟩
    · obtain ⟨p, q, r, l, h1, l0, l1, hl⟩ := hY.exists_edge hxK hx.2 hxY
      exact ⟨p, h1.ha, q, h1.hb, ⟨1 - l, l, by linarith, l0.le, by ring, hl.symm⟩, hd' p h1.ha q h1.hb⟩
  · intro x hx
    refine ⟨0, hY.ha, ?_⟩
    have : convexHull ℝ (Y : Set ℝ²) ⊆ Metric.closedBall 0 1 :=
      convexHull_min (fun t ht => hd' t (Finset.mem_coe.1 ht) 0 hY.ha) (convex_closedBall 0 1)
    exact this hx

end

end E99Hoop
