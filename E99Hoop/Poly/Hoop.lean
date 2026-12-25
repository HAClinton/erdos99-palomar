module

public import E99Hoop.Frame
public import E99Hoop.Delaunay.Tri
public import Erdos99Lean.HullFrontier

@[expose] public section

/-!
# The polygon of a bare hoop 1: the cyclic list of corners (Lean push HPOLY)

`Hoop A k v` is `Erdos99Lean.IsBareHoop A` with its data named: `k` corners `v i`, `i : ZMod k`, counterclockwise, all sides 1.
Main statements, for a bare hoop:
* `isBareHoop_iff`: a set is a bare hoop iff it has such data;
* `Hoop.turn_pos`: consecutive sides turn left;
* `Hoop.mem_hull_iff`, `Hoop.mem_interior_iff`: the hull is cut out by the lines of the sides; `Hoop.frontier_hull`: its boundary is the
  union of the sides;
* `Hoop.hullVertices_eq`, `Hoop.diamPoints_eq`, `Hoop.ccwHullSides_eq`: the corners are the extreme points of the hull and the diametral
  points of `A`; the sides are the Factory's counterclockwise hull sides;
* `Hoop.partner_inner_neg` ((P1) of Appendix C): with `w` a partner of the corner `v i`, every other point of the hull lies strictly behind
  `v i` in the direction `v i - w`; `Hoop.partner_corner`: `w` is a corner;
* `Hoop.card_le_pi_mul_diam` (C4 (b), upper half): `k ≤ π D`.

Credit: `mem_convexHull_of_depth_nonneg`, `frontier_subset_sides`, `polySucc`, `cornerPerimeter_le_pi_mul_diam` of `Erdos99Lean`;
`Erdos99.mem_hullVertices_of_diam`, `Erdos99.ccwHullSides` of the vendored Factory chain (Apache-2.0).
-/

open scoped EuclideanGeometry
open scoped Classical
open Real Set

namespace E99Hoop

/-- A bare hoop with its data: `k` corners `v i` in counterclockwise order. -/
structure Hoop (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) : Prop where
  sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q
  three : 3 ≤ k
  inj : Function.Injective v
  mem : ∀ i, v i ∈ A
  side : ∀ i, dist (v i) (v (i + 1)) = 1
  left : ∀ i, ∀ p ∈ A, p ≠ v i → p ≠ v (i + 1) → 0 < cross (v (i + 1) - v i) (p - v i)
  partner : ∀ i, ∃ p ∈ A, dist (v i) p = Metric.diam (A : Set ℝ²)
  only : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∃ i, (p = v i ∧ q = v (i + 1)) ∨ (q = v i ∧ p = v (i + 1))

theorem isBareHoop_iff {A : Finset ℝ²} : Erdos99Lean.IsBareHoop A ↔ ∃ k v, Hoop A k v := by
  constructor
  · rintro ⟨h1, k, hk, v, h2, h3, h4, h5, h6, h7⟩
    exact ⟨k, v, h1, hk, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨k, v, h⟩
    exact ⟨h.sep, k, h.three, v, h.inj, h.mem, h.side, h.left, h.partner, h.only⟩

/-- The corners as a finite set. -/
noncomputable def corners {k : ℕ} [NeZero k] (v : ZMod k → ℝ²) : Finset ℝ² := Finset.univ.image v

theorem mem_corners {k : ℕ} [NeZero k] {v : ZMod k → ℝ²} {x : ℝ²} : x ∈ corners v ↔ ∃ i, v i = x := by
  simp [corners]

namespace Hoop

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²}

theorem neZero (h : Hoop A k v) : NeZero k := ⟨by have := h.three; omega⟩

theorem two_ne (h : Hoop A k v) : (2 : ZMod k) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ZMod k) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd (by norm_num) h1
  have := h.three
  omega

theorem ne_succ (h : Hoop A k v) (i : ZMod k) : v i ≠ v (i + 1) := by
  intro h0
  have := h.side i
  rw [h0, dist_self] at this
  exact zero_ne_one this

theorem succ_succ_ne (h : Hoop A k v) (i : ZMod k) : v (i + 1 + 1) ≠ v i := by
  intro h0
  have h1 := h.inj h0
  apply h.two_ne
  have h2 : i + (1 + 1) = i + 0 := by rw [← add_assoc, h1, add_zero]
  rw [← one_add_one_eq_two]
  exact add_left_cancel h2

theorem norm_dir (h : Hoop A k v) (i : ZMod k) : ‖v (i + 1) - v i‖ = 1 := by
  rw [← dist_eq_norm, dist_comm]
  exact h.side i

theorem left_nonneg (h : Hoop A k v) (i : ZMod k) {p : ℝ²} (hp : p ∈ A) : 0 ≤ cross (v (i + 1) - v i) (p - v i) := by
  by_cases h1 : p = v i
  · rw [h1, sub_self]
    simp [cross]
  by_cases h2 : p = v (i + 1)
  · rw [h2, cross_self]
  exact (h.left i p hp h1 h2).le

/-- Consecutive sides turn left. -/
theorem turn_pos (h : Hoop A k v) (i : ZMod k) : 0 < cross (v (i + 1) - v i) (v (i + 1 + 1) - v (i + 1)) := by
  have h1 := h.left i (v (i + 1 + 1)) (h.mem _) (h.succ_succ_ne i) (h.ne_succ (i + 1)).symm
  have h2 : v (i + 1 + 1) - v i = (v (i + 1 + 1) - v (i + 1)) + (v (i + 1) - v i) := by abel
  rwa [h2, cross_add_right, cross_self, add_zero] at h1

theorem one_le_diam (h : Hoop A k v) : 1 ≤ Metric.diam (A : Set ℝ²) := by
  rw [← h.side 0]
  exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (h.mem _) (h.mem _)

theorem mem_hullVertices (h : Hoop A k v) (i : ZMod k) : v i ∈ Erdos99.hullVertices A := by
  obtain ⟨p, hp, hd⟩ := h.partner i
  refine Erdos99.mem_hullVertices_of_diam (h.mem i) hp ?_ hd
  intro h0
  rw [← h0, dist_self] at hd
  have := h.one_le_diam
  linarith

section Corners

variable [NeZero k]

theorem corners_subset (h : Hoop A k v) : corners v ⊆ A := by
  intro x hx
  obtain ⟨i, rfl⟩ := mem_corners.1 hx
  exact h.mem i

theorem card_corners (h : Hoop A k v) : (corners v).card = k := by
  rw [corners, Finset.card_image_of_injective _ h.inj, Finset.card_univ, ZMod.card]

theorem three_le_card (h : Hoop A k v) : 3 ≤ (corners v).card := by
  rw [h.card_corners]
  exact h.three

theorem inConvexPosition (h : Hoop A k v) : Erdos99Lean.InConvexPosition (corners v) := by
  intro x hx
  have hsub : convexHull ℝ (corners v : Set ℝ²) ⊆ convexHull ℝ (A : Set ℝ²) :=
    convexHull_mono (Finset.coe_subset.2 h.corners_subset)
  refine inter_extremePoints_subset_extremePoints_of_subset hsub ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 hx), ?_⟩
  obtain ⟨i, rfl⟩ := mem_corners.1 hx
  exact Erdos99.extreme_of_mem_hullVertices (h.mem_hullVertices i)

theorem isSide (h : Hoop A k v) (i : ZMod k) : Erdos99Lean.IsSide (corners v) (v i) (v (i + 1)) :=
  ⟨mem_corners.2 ⟨i, rfl⟩, mem_corners.2 ⟨i + 1, rfl⟩, h.ne_succ i, fun _ hc => h.left_nonneg i (h.corners_subset hc)⟩

theorem polySucc_eq (h : Hoop A k v) (i : ZMod k) : Erdos99Lean.polySucc (corners v) (v i) = v (i + 1) :=
  (Erdos99Lean.isSide_polySucc h.inConvexPosition h.three_le_card (mem_corners.2 ⟨i, rfl⟩)).succ_unique
    h.inConvexPosition (h.isSide i)

theorem edgeDir_eq (h : Hoop A k v) (i : ZMod k) : Erdos99Lean.edgeDir (corners v) (v i) = v (i + 1) - v i := by
  unfold Erdos99Lean.edgeDir Erdos99Lean.edgeLen
  rw [h.polySucc_eq, h.norm_dir, inv_one, one_smul]

theorem mem_hull_corners (h : Hoop A k v) {z : ℝ²} (hz : ∀ i, 0 ≤ cross (v (i + 1) - v i) (z - v i)) :
    z ∈ convexHull ℝ (corners v : Set ℝ²) := by
  apply Erdos99Lean.mem_convexHull_of_depth_nonneg h.inConvexPosition h.three_le_card
  intro c hc
  obtain ⟨i, rfl⟩ := mem_corners.1 hc
  rw [h.edgeDir_eq, Erdos99Lean.inner_rot_eq_det2]
  exact hz i

end Corners

theorem hull_left (h : Hoop A k v) (i : ZMod k) {z : ℝ²} (hz : z ∈ convexHull ℝ (A : Set ℝ²)) :
    0 ≤ cross (v (i + 1) - v i) (z - v i) := by
  have h1 := Erdos99Lean.le_inner_of_mem_convexHullR (u := J (v (i + 1) - v i)) (c := inner ℝ (J (v (i + 1) - v i)) (v i))
    (fun x hx => by
      have := h.left_nonneg i hx
      rw [← inner_J_left, inner_sub_right] at this
      linarith) hz
  rw [← inner_J_left, inner_sub_right]
  linarith

/-- The hull of a bare hoop is cut out by the lines of its sides. -/
theorem mem_hull_iff (h : Hoop A k v) {z : ℝ²} :
    z ∈ convexHull ℝ (A : Set ℝ²) ↔ ∀ i, 0 ≤ cross (v (i + 1) - v i) (z - v i) := by
  have := h.neZero
  exact ⟨fun hz i => h.hull_left i hz,
    fun hz => convexHull_mono (Finset.coe_subset.2 h.corners_subset) (h.mem_hull_corners hz)⟩

theorem hull_corners [NeZero k] (h : Hoop A k v) : convexHull ℝ (corners v : Set ℝ²) = convexHull ℝ (A : Set ℝ²) :=
  Subset.antisymm (convexHull_mono (Finset.coe_subset.2 h.corners_subset))
    fun _ hz => h.mem_hull_corners fun i => h.hull_left i hz

theorem mem_interior_iff (h : Hoop A k v) {z : ℝ²} :
    z ∈ interior (convexHull ℝ (A : Set ℝ²)) ↔ ∀ i, 0 < cross (v (i + 1) - v i) (z - v i) := by
  have := h.neZero
  constructor
  · intro hz i
    exact ori_pos_of_mem_interior (h.ne_succ i) (fun w hw => h.hull_left i hw) hz
  · intro hz
    have ho : IsOpen (⋂ i, {z | 0 < ori (v i) (v (i + 1)) z}) := isOpen_iInter_of_finite fun i => isOpen_ori_pos _ _
    refine interior_maximal ?_ ho (mem_iInter.2 hz)
    intro w hw
    exact h.mem_hull_iff.2 fun i => le_of_lt (mem_iInter.1 hw i)

/-- The boundary of the hull is the union of the sides. -/
theorem frontier_hull (h : Hoop A k v) {z : ℝ²} (hz : z ∈ frontier (convexHull ℝ (A : Set ℝ²))) :
    ∃ i, z ∈ segment ℝ (v i) (v (i + 1)) := by
  have := h.neZero
  rw [← h.hull_corners] at hz
  obtain ⟨a, ha, hza⟩ := Erdos99Lean.frontier_subset_sides h.inConvexPosition h.three_le_card hz
  obtain ⟨i, rfl⟩ := mem_corners.1 ha
  rw [h.polySucc_eq] at hza
  exact ⟨i, hza⟩

/-- The sides lie on the boundary. -/
theorem segment_subset_frontier (h : Hoop A k v) (i : ZMod k) :
    segment ℝ (v i) (v (i + 1)) ⊆ frontier (convexHull ℝ (A : Set ℝ²)) := by
  intro z hz
  have hmem := subset_convexHull ℝ (A : Set ℝ²)
  have hzK := (convex_convexHull ℝ (A : Set ℝ²)).segment_subset (hmem (h.mem i)) (hmem (h.mem (i + 1))) hz
  refine ⟨subset_closure hzK, fun hint => ?_⟩
  have h1 := h.mem_interior_iff.1 hint i
  obtain ⟨s, t, _, _, hst, rfl⟩ := hz
  have h2 := ori_comb2 (v i) (v (i + 1)) (v i) (v (i + 1)) hst
  rw [ori_left, ori_right] at h2
  have h3 : ori (v i) (v (i + 1)) (s • v i + t • v (i + 1)) = cross (v (i + 1) - v i) (s • v i + t • v (i + 1) - v i) := rfl
  rw [← h3, h2] at h1
  simp at h1

theorem hullVertices_eq (h : Hoop A k v) (x : ℝ²) : x ∈ Erdos99.hullVertices A ↔ ∃ i, v i = x := by
  have := h.neZero
  constructor
  · intro hx
    have h1 := Erdos99.extreme_of_mem_hullVertices hx
    rw [← h.hull_corners] at h1
    exact mem_corners.1 (Finset.mem_coe.1 (extremePoints_convexHull_subset h1))
  · rintro ⟨i, rfl⟩
    exact h.mem_hullVertices i

/-- (P1), second half: a partner of a corner is a corner. -/
theorem partner_corner (h : Hoop A k v) {i : ZMod k} {p : ℝ²} (hp : p ∈ A)
    (hd : dist (v i) p = Metric.diam (A : Set ℝ²)) : ∃ j, v j = p := by
  apply (h.hullVertices_eq p).1
  refine Erdos99.mem_hullVertices_of_diam hp (h.mem i) ?_ (by rw [dist_comm]; exact hd)
  intro h0
  rw [h0, dist_self] at hd
  have := h.one_le_diam
  linarith

/-- The diametral points are the corners. -/
theorem diamPoints_eq (h : Hoop A k v) (x : ℝ²) : x ∈ Erdos99Lean.diamPoints A ↔ ∃ i, v i = x := by
  unfold Erdos99Lean.diamPoints
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, q, hq, hd⟩
    apply (h.hullVertices_eq x).1
    refine Erdos99.mem_hullVertices_of_diam hx hq ?_ hd
    intro h0
    rw [h0, dist_self] at hd
    have := h.one_le_diam
    linarith
  · rintro ⟨i, rfl⟩
    exact ⟨h.mem i, h.partner i⟩

/-- The sides are the counterclockwise hull sides of the Factory. -/
theorem ccwHullSides_eq (h : Hoop A k v) (p : ℝ² × ℝ²) :
    p ∈ Erdos99.ccwHullSides A ↔ ∃ i, p = (v i, v (i + 1)) := by
  rw [Erdos99.mem_ccwHullSides]
  have hs : ∀ i, Erdos99.IsCcwHullSide A (v i) (v (i + 1)) := fun i =>
    ⟨h.mem_hullVertices i, h.mem_hullVertices (i + 1), h.ne_succ i, fun y hy => h.left_nonneg i hy⟩
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := (h.hullVertices_eq _).1 hp.1
    refine ⟨i, Prod.ext hi.symm ?_⟩
    rw [← hi] at hp
    exact hp.succ_unique (hs i)
  · rintro ⟨i, rfl⟩
    exact hs i

theorem dist_le_diam (_h : Hoop A k v) {x y : ℝ²} (hx : x ∈ convexHull ℝ (A : Set ℝ²)) (hy : y ∈ convexHull ℝ (A : Set ℝ²)) :
    dist x y ≤ Metric.diam (A : Set ℝ²) := by
  rw [← convexHull_diam]
  exact Metric.dist_le_diam_of_mem (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded hx hy

/-- (P1): the direction from a partner `p` to the corner `v i` is an outward normal at `v i` only. -/
theorem partner_inner_neg (h : Hoop A k v) {i : ZMod k} {p : ℝ²} (hp : p ∈ A)
    (hd : dist (v i) p = Metric.diam (A : Set ℝ²)) {x : ℝ²} (hx : x ∈ convexHull ℝ (A : Set ℝ²)) (hne : x ≠ v i) :
    inner ℝ (x - v i) (v i - p) < 0 := by
  have h1 := h.dist_le_diam hx (subset_convexHull ℝ _ (Finset.mem_coe.2 hp))
  rw [← hd, dist_eq_norm, dist_eq_norm] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [show x - p = (x - v i) + (v i - p) by abel, norm_add_sq_real] at h2
  have h3 : 0 < ‖x - v i‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h4 : 0 < ‖x - v i‖ ^ 2 := by positivity
  linarith

theorem cornerPerimeter_eq [NeZero k] (h : Hoop A k v) : Erdos99Lean.cornerPerimeter (corners v) = k := by
  unfold Erdos99Lean.cornerPerimeter
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)), Finset.sum_const, h.card_corners, nsmul_eq_mul, mul_one]
  intro a ha
  obtain ⟨i, rfl⟩ := mem_corners.1 ha
  rw [h.polySucc_eq, h.norm_dir]

/-- C4 (b), upper half: a bare hoop has at most `π D` sides. -/
theorem card_le_pi_mul_diam (h : Hoop A k v) : (k : ℝ) ≤ π * Metric.diam (A : Set ℝ²) := by
  have := h.neZero
  rw [← h.cornerPerimeter_eq]
  refine (Erdos99Lean.cornerPerimeter_le_pi_mul_diam h.inConvexPosition h.three_le_card).trans ?_
  exact mul_le_mul_of_nonneg_left (Metric.diam_mono (Finset.coe_subset.2 h.corners_subset) A.finite_toSet.isBounded) pi_pos.le

end Hoop

end E99Hoop
