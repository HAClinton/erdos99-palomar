module

public import E99Hoop.Delaunay.Adm

@[expose] public section

/-!
# Delaunay library 10: a region inside a locally finite set; the triangle across a side (Lean push HDEL)

- `closedBall_subset_hull_of_cover`: if every point within 1.1 of `z` is within 1 of the finite set `A`, the disk of radius 1/20 round `z` lies in
  the hull of `A`.
- `IsDelaunay.region`: let `Y` be 1-separated (finite or not), `U` a set in the disk of radius `ρ` round `p`, every point within 1.1 of
  `U` within 1 of `Y`, and `𝒯` a Delaunay triangulation of the finite part `A` of `Y` within `R ≥ ρ + 3` of `p`. Then the triangles of `𝒯` that meet `U`
  are admissible, cover `U`, and their open circumdisks hold no point of `Y` (not only none of `A`).
- `exists_region`: such an `A` and `𝒯` exist.
- `IsDelaunay.opposite` (L11): two triangles on the two sides of an edge: the far corner is outside the circumdisk, and the two opposite angles
  add up to at most 180° (written with orientations and scalar products); `IsDelaunay.acute_across`: across the side opposite an obtuse angle
  the opposite angle is acute.
Degenerate case: if the far corner lies on the circle, the two angles add up to 180° exactly.
-/

open scoped EuclideanGeometry
open Real Set MeasureTheory

namespace E99Hoop

noncomputable section

theorem closedBall_subset_hull_of_cover {A : Finset ℝ²} {z : ℝ²} (hcov : ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ A, dist x y ≤ 1) :
    Metric.closedBall z (1 / 20) ⊆ convexHull ℝ (A : Set ℝ²) := by
  intro p hp
  rw [Metric.mem_closedBall] at hp
  by_contra hpK
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (A.finite_toSet.isClosed_convexHull ℝ) hpK
  obtain ⟨n, hn⟩ := exists_inner_eq f
  have hsub : ∀ a ∈ A, f a < f p := fun a ha => (hf a (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))).trans hu
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy, -⟩ := hcov z (by rw [dist_self]; norm_num)
    have := hsub y hy
    rw [hn, hn, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hN : 0 < ‖n‖ := norm_pos_iff.2 hn0
  set x := p + (21 / 20 / ‖n‖) • n with hx
  have h1 : dist x p = 21 / 20 := by
    rw [hx, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hN.ne']
  obtain ⟨y, hy, hd⟩ := hcov x (by linarith [dist_triangle x p z])
  have h2 : f x = f p + 21 / 20 * ‖n‖ := by
    rw [hx, map_add, map_smul, hn n, real_inner_self_eq_norm_sq, smul_eq_mul]
    field_simp
  have h3 : f x - f y ≤ ‖n‖ * 1 := by
    rw [← map_sub, hn]
    refine (real_inner_le_norm _ _).trans ?_
    rw [← dist_eq_norm]
    gcongr
  linarith [hsub y hy]

/-- Every point of the hull lies in a triangle. -/
theorem IsDelaunay.exists_mem {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) {z : ℝ²}
    (hz : z ∈ convexHull ℝ (Y : Set ℝ²)) : ∃ T ∈ 𝒯, z ∈ convexHull ℝ (T : Set ℝ²) := by
  rw [← h.cover] at hz
  obtain ⟨T, hT, hzT⟩ := mem_iUnion₂.1 hz
  exact ⟨T, hT, hzT⟩

/-- **A region of a locally finite set.** -/
theorem IsDelaunay.region {Y : Set ℝ²} (hs : Sep Y) {U : Set ℝ²} {p : ℝ²} {ρ R : ℝ} (hU : U ⊆ Metric.closedBall p ρ) (hR : ρ + 3 ≤ R)
    (hcov : ∀ z ∈ U, ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ Y, dist x y ≤ 1) {A : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}
    (hA : ∀ y, y ∈ A ↔ y ∈ Y ∧ dist y p ≤ R) (h : IsDelaunay A 𝒯) :
    (∀ z ∈ U, ∃ T ∈ 𝒯, z ∈ convexHull ℝ (T : Set ℝ²)) ∧
      ∀ T ∈ 𝒯, (convexHull ℝ (T : Set ℝ²) ∩ U).Nonempty →
        AdmissibleF T ∧ ∀ (c : ℝ²) (r : ℝ), (∀ t ∈ T, dist t c = r) → r ≤ 1 ∧ ∀ y ∈ Y, r ≤ dist y c := by
  have hcovA : ∀ z ∈ U, ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ A, dist x y ≤ 1 := by
    intro z hz x hx
    obtain ⟨y, hy, hd⟩ := hcov z hz x hx
    refine ⟨y, (hA y).2 ⟨hy, ?_⟩, hd⟩
    have h1 := Metric.mem_closedBall.1 (hU hz)
    have h2 := dist_triangle y x p
    have h3 := dist_triangle x z p
    rw [dist_comm] at hd
    linarith
  have hsA : Sep (A : Set ℝ²) := hs.mono fun y hy => ((hA y).1 (Finset.mem_coe.1 hy)).1
  refine ⟨fun z hz => h.exists_mem (closedBall_subset_hull_of_cover (hcovA z hz) (Metric.mem_closedBall_self (by norm_num))), ?_⟩
  rintro T hT ⟨z, hzT, hzU⟩
  obtain ⟨a, b, c, hT0⟩ := h.exists_triOf hT
  obtain ⟨O, r, hr, hO⟩ := hT0.circum
  have hr1 := (h.dtri hT).radius_le_one_of_cover hO hzT (hcovA z hzU)
  refine ⟨(h.dtri hT).admissible hsA hO hr1, fun c' r' h' => ?_⟩
  obtain ⟨rfl, rfl⟩ := hT0.circum_unique hO h'
  refine ⟨hr1, fun y hy => ?_⟩
  by_cases hyA : dist y p ≤ R
  · exact h.empty T hT O r hO y ((hA y).2 ⟨hy, hyA⟩)
  · have h1 := Metric.mem_closedBall.1 (hU hzU)
    have h2 : dist z O ≤ r := by
      have : convexHull ℝ (T : Set ℝ²) ⊆ Metric.closedBall O r :=
        convexHull_min (fun q hq => by rw [Metric.mem_closedBall]; exact (hO q hq).le) (convex_closedBall O r)
      exact this hzT
    have h3 := dist_triangle y O p
    have h4 := dist_triangle O z p
    rw [dist_comm O z] at h4
    linarith [not_le.1 hyA]

/-- The finite part and its triangulation exist. -/
theorem exists_region {Y : Set ℝ²} (hs : Sep Y) {U : Set ℝ²} (hne : U.Nonempty) {p : ℝ²} {ρ R : ℝ} (hU : U ⊆ Metric.closedBall p ρ)
    (hR : ρ + 3 ≤ R) (hcov : ∀ z ∈ U, ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ Y, dist x y ≤ 1) :
    ∃ (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), (∀ y, y ∈ A ↔ y ∈ Y ∧ dist y p ≤ R) ∧ IsDelaunay A 𝒯 := by
  have hfin := hs.finite_inter (U := Metric.closedBall p R) Metric.isBounded_closedBall
  have hA : ∀ y, y ∈ hfin.toFinset ↔ y ∈ Y ∧ dist y p ≤ R := by
    intro y
    rw [Set.Finite.mem_toFinset, mem_inter_iff, Metric.mem_closedBall]
  obtain ⟨z, hz⟩ := hne
  have hsub : Metric.closedBall z (1 / 20) ⊆ convexHull ℝ (hfin.toFinset : Set ℝ²) := by
    refine closedBall_subset_hull_of_cover fun x hx => ?_
    obtain ⟨y, hy, hd⟩ := hcov z hz x hx
    refine ⟨y, (hA y).2 ⟨hy, ?_⟩, hd⟩
    have h1 := Metric.mem_closedBall.1 (hU hz)
    have h2 := dist_triangle y x p
    have h3 := dist_triangle x z p
    rw [dist_comm] at hd
    linarith
  have hi : (interior (convexHull ℝ (hfin.toFinset : Set ℝ²))).Nonempty :=
    ⟨z, interior_mono hsub (interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (by norm_num)))⟩
  obtain ⟨𝒯, h⟩ := exists_isDelaunay hi
  exact ⟨_, 𝒯, hA, h⟩

/-- The power of `d` for the circle through `a`, `b`, `c`. -/
theorem power_eq {a b c d O : ℝ²} {r : ℝ} (ha : dist a O = r) (hb : dist b O = r) (hc : dist c O = r) :
    (dist d O ^ 2 - r ^ 2) * ori a b c = ori a b c * inner ℝ (a - d) (b - d) + ori b a d * inner ℝ (a - c) (b - c) := by
  have h1 : dist b O ^ 2 = dist a O ^ 2 := by rw [ha, hb]
  have h2 : dist c O ^ 2 = dist a O ^ 2 := by rw [ha, hc]
  rw [← ha]
  simp only [dist_sq_eq, ori_eq, inner_eq, PiLp.sub_apply] at *
  linear_combination ((d 0 - a 0) * (c 1 - a 1) - (d 1 - a 1) * (c 0 - a 0)) * h1
    + ((d 1 - a 1) * (b 0 - a 0) - (d 0 - a 0) * (b 1 - a 1)) * h2

/-- **L11.** The triangle across a side: its far corner is outside the circumdisk, and the opposite angles add up to at most 180°. -/
theorem IsDelaunay.opposite {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) {T T' : Finset ℝ²} (hT : T ∈ 𝒯) (hT' : T' ∈ 𝒯)
    {a b c d : ℝ²} (h1 : TriOf T a b c) (h2 : TriOf T' b a d) :
    (∀ (O : ℝ²) (r : ℝ), (∀ t ∈ T, dist t O = r) → r ≤ dist d O) ∧
      0 ≤ ori a b c * inner ℝ (a - d) (b - d) + ori b a d * inner ℝ (a - c) (b - c) := by
  have hdY : d ∈ Y := (h.dtri hT').sub h2.hc
  refine ⟨fun O r hO => h.empty T hT O r hO d hdY, ?_⟩
  obtain ⟨O, r, hr, hO⟩ := h1.circum
  rw [← power_eq (d := d) (hO a h1.ha) (hO b h1.hb) (hO c h1.hc)]
  have h3 := h.empty T hT O r hO d hdY
  refine mul_nonneg (sub_nonneg.2 ?_) h1.2.le
  gcongr

/-- Across the side opposite an obtuse angle the opposite angle is acute. -/
theorem IsDelaunay.acute_across {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) {T T' : Finset ℝ²} (hT : T ∈ 𝒯)
    (hT' : T' ∈ 𝒯) {a b c d : ℝ²} (h1 : TriOf T a b c) (h2 : TriOf T' b a d) (ho : inner ℝ (a - c) (b - c) < 0) :
    0 < inner ℝ (a - d) (b - d) := by
  have h3 := (h.opposite hT hT' h1 h2).2
  have h4 := mul_neg_of_pos_of_neg h2.2 ho
  exact pos_of_mul_pos_right (by linarith : 0 < ori a b c * inner ℝ (a - d) (b - d)) h1.2.le

end

end E99Hoop
