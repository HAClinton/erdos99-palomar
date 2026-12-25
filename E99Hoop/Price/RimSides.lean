module

public import E99Hoop.Price.Coords
public import E99Hoop.Poly.Triangulated
public import E99Hoop.Poly.Polar

@[expose] public section

/-!
# The sides of a hoop over a window (Lean push HPRICE)

`A` is a bare hoop with corners `v i`. A window: the slab `{|pos| ≤ L, -D ≤ lvl ≤ -U}` lies in the hull.
* `Hoop.hp_exists_left`: every side of the hull is a side of one triangle of a Delaunay triangulation, on the left.
* `Hoop.hp_eq_side`: two points of `A` with the hull on the left of the line through them are the ends of a side.
* `Window.upper`: a point of the boundary over the window isn't below level `-U`; `Window.pos_lt`: along the upper boundary the position decreases;
  `Window.upper_of_pos_lt`: a side along which it decreases belongs to the upper boundary.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Price

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {𝒯 : Finset (Finset ℝ²)}

theorem mid_eq (a b : ℝ²) : midpoint ℝ a b = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b := by
  rw [midpoint_eq_smul_add, smul_add]
  norm_num

/-- A side of the hull is a side of a triangle of the triangulation. -/
theorem _root_.E99Hoop.Hoop.hp_exists_left (h : Hoop A k v) (hd : IsDelaunay A 𝒯) (i : ZMod k) : ∃ T ∈ 𝒯, ∃ d, TriOf T (v i) (v (i + 1)) d := by
  set m := midpoint ℝ (v i) (v (i + 1)) with hm
  have hseg : m ∈ segment ℝ (v i) (v (i + 1)) := midpoint_mem_segment _ _
  have hf := h.segment_subset_frontier i hseg
  have hK : IsClosed (convexHull ℝ (A : Set ℝ²)) := (A.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨T, hT, hmT⟩ := hd.exists_mem (hK.frontier_subset hf)
  have hTA : (T : Set ℝ²) ⊆ A := Finset.coe_subset.2 (hd.triple T hT).1
  obtain ⟨a, b, c, h0⟩ := hd.exists_triOf hT
  have hdm : dist m (v i) = 1 / 2 := by
    rw [hm, dist_midpoint_left, h.side i]
    norm_num
  have hmA : m ∉ T := by
    intro hmem
    have h1 := h.sep m (hTA (Finset.mem_coe.2 hmem)) (v i) (h.mem i) (fun h2 => by rw [h2, dist_self] at hdm; norm_num at hdm)
    rw [hdm] at h1
    norm_num at h1
  obtain ⟨p, q, r, l, h1, hl0, hl1, hx⟩ := h0.exists_edge hmT (fun hi => hf.2 (interior_mono (convexHull_mono hTA) hi)) hmA
  have hmem : ∀ {x}, x ∈ T → x ∈ A := fun hx => Finset.mem_coe.1 (hTA (Finset.mem_coe.2 hx))
  have o0 : ori (v i) (v (i + 1)) m = 0 := by
    rw [hm, mid_eq, ori_comb2 _ _ _ _ (by ring), ori_left, ori_right]
    ring
  have op : 0 ≤ ori (v i) (v (i + 1)) p := h.left_nonneg i (hmem h1.ha)
  have oq : 0 ≤ ori (v i) (v (i + 1)) q := h.left_nonneg i (hmem h1.hb)
  have or' : 0 ≤ ori (v i) (v (i + 1)) r := h.left_nonneg i (hmem h1.hc)
  rw [hx, ori_comb2 _ _ _ _ (by ring)] at o0
  have t1 : 0 ≤ (1 - l) * ori (v i) (v (i + 1)) p := mul_nonneg (by linarith) op
  have t2 : 0 ≤ l * ori (v i) (v (i + 1)) q := mul_nonneg hl0.le oq
  have p0 : ori (v i) (v (i + 1)) p = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) t1)).resolve_left (by linarith)
  have q0 : ori (v i) (v (i + 1)) q = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) t2)).resolve_left hl0.ne'
  have key : ∀ x ∈ A, ori (v i) (v (i + 1)) x = 0 → x = v i ∨ x = v (i + 1) := by
    intro x hx h2
    by_contra h3
    rw [not_or] at h3
    exact (h.left i x hx h3.1 h3.2).ne' h2
  have hpq := (ne_of_ori_pos h1.2).1
  rcases key p (hmem h1.ha) p0 with e1 | e1 <;> rcases key q (hmem h1.hb) q0 with e2 | e2
  · exact absurd (e1.trans e2.symm) hpq
  · exact ⟨T, hT, r, by rw [← e1, ← e2]; exact h1⟩
  · exfalso
    have h4 := h1.2
    rw [e1, e2, ori_swap] at h4
    linarith
  · exact absurd (e1.trans e2.symm) hpq

/-- Two points of `A` with all of `A` on the left are the ends of a side. -/
theorem _root_.E99Hoop.Hoop.hp_eq_side (h : Hoop A k v) {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hl : ∀ y ∈ convexHull ℝ (A : Set ℝ²), 0 ≤ ori a b y) : ∃ i, a = v i ∧ b = v (i + 1) := by
  have hsub := subset_convexHull ℝ (A : Set ℝ²)
  have hf : a ∈ frontier (convexHull ℝ (A : Set ℝ²)) := by
    refine ⟨subset_closure (hsub (Finset.mem_coe.2 ha)), fun hi => ?_⟩
    have := ori_pos_of_mem_interior hab hl hi
    rw [ori_left] at this
    exact lt_irrefl _ this
  obtain ⟨i, hi⟩ := h.corner_of_frontier ha hf
  refine ⟨i, hi.symm, ?_⟩
  by_contra hne
  have h1 := h.left i b hb (by rw [hi]; exact hab.symm) hne
  have h2 := hl _ (hsub (Finset.mem_coe.2 (h.mem (i + 1))))
  rw [← hi, ori, cross_swap] at h2
  linarith

/-- A window: the slab lies in the hull. -/
structure Window (A : Finset ℝ²) (z₀ : ℝ²) (φ L D U : ℝ) : Prop where
  sub : slab z₀ φ L (-D) (-U) ⊆ hull A
  lt : U + 4 ≤ D

theorem continuous_pos (z₀ : ℝ²) (φ : ℝ) : Continuous (pos z₀ φ) := by
  unfold pos
  fun_prop

theorem continuous_lvl (z₀ : ℝ²) (φ : ℝ) : Continuous (lvl z₀ φ) := by
  unfold lvl
  fun_prop

theorem cross_pos_lvl (z₀ : ℝ²) (φ : ℝ) (a b q : ℝ²) : cross (b - a) (q - a) =
    (pos z₀ φ b - pos z₀ φ a) * (lvl z₀ φ q - lvl z₀ φ a) - (lvl z₀ φ b - lvl z₀ φ a) * (pos z₀ φ q - pos z₀ φ a) := by
  simp only [pos_eq, lvl_eq, cross, PiLp.sub_apply]
  linear_combination (-(b 0 - a 0) * (q 1 - a 1) + (b 1 - a 1) * (q 0 - a 0)) * Real.sin_sq_add_cos_sq φ

namespace Window

variable {z₀ : ℝ²} {φ L D U : ℝ}

/-- The boundary over the window lies above it. -/
theorem upper (W : Window A z₀ φ L D U) {z : ℝ²} (hz : z ∈ frontier (hull A)) (h1 : |pos z₀ φ z| < L) (h2 : -D < lvl z₀ φ z) :
    -U ≤ lvl z₀ φ z := by
  by_contra h3
  rw [not_le] at h3
  have ho : IsOpen {z | |pos z₀ φ z| < L ∧ -D < lvl z₀ φ z ∧ lvl z₀ φ z < -U} :=
    (isOpen_lt (continuous_pos z₀ φ).abs continuous_const).inter
      ((isOpen_lt continuous_const (continuous_lvl z₀ φ)).inter (isOpen_lt (continuous_lvl z₀ φ) continuous_const))
  exact hz.2 (interior_maximal (show {z | |pos z₀ φ z| < L ∧ -D < lvl z₀ φ z ∧ lvl z₀ φ z < -U} ⊆ hull A from
    fun x hx => W.sub ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) ho ⟨h1, h2, h3⟩)

/-- Along the upper boundary the position decreases. -/
theorem pos_lt (W : Window A z₀ φ L D U) (h : Hoop A k v) (i : ZMod k) (h1 : |pos z₀ φ (v i)| ≤ L - 1) (h2 : -U ≤ lvl z₀ φ (v i)) :
    pos z₀ φ (v (i + 1)) < pos z₀ φ (v i) := by
  have hlt := W.lt
  have h3 := abs_le.1 h1
  set s := (U + D) / 2 with hs
  have key : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ (pos z₀ φ (v (i + 1)) - pos z₀ φ (v i)) * (-s - lvl z₀ φ (v i)) -
      (lvl z₀ φ (v (i + 1)) - lvl z₀ φ (v i)) * x := by
    intro x hx
    have hx' := abs_le.1 hx
    have h4 : pt z₀ φ (pos z₀ φ (v i) + x) (-s) ∈ hull A := by
      apply W.sub
      rw [mem_slab, pos_pt, lvl_pt]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have h5 := h.hull_left i h4
    rw [cross_pos_lvl z₀ φ, pos_pt, lvl_pt, add_sub_cancel_left] at h5
    exact h5
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  have h6 := dist_sq_pos_lvl z₀ φ (v (i + 1)) (v i)
  rw [dist_comm, h.side i, one_pow] at h6
  set a := pos z₀ φ (v (i + 1)) - pos z₀ φ (v i)
  set b := lvl z₀ φ (v (i + 1)) - lvl z₀ φ (v i)
  by_contra h7
  have ha : 0 ≤ a := by
    simp only [a]
    linarith
  have h8 : 0 < s + lvl z₀ φ (v i) := by linarith
  have h9 : 0 ≤ a * (s + lvl z₀ φ (v i)) := mul_nonneg ha h8.le
  have hb : b = 0 := by linarith
  have ha0 : a * (s + lvl z₀ φ (v i)) = 0 := by linarith
  have ha1 := (mul_eq_zero.1 ha0).resolve_right h8.ne'
  rw [ha1, hb] at h6
  norm_num at h6

/-- A side along which the position decreases belongs to the upper boundary. -/
theorem upper_of_pos_lt (W : Window A z₀ φ L D U) (h : Hoop A k v) (i : ZMod k) (h1 : |pos z₀ φ (v i)| ≤ L)
    (h2 : pos z₀ φ (v (i + 1)) < pos z₀ φ (v i)) : -U ≤ lvl z₀ φ (v i) := by
  by_contra h3
  rw [not_le] at h3
  have hlt := W.lt
  have h4 : pt z₀ φ (pos z₀ φ (v i)) (-U) ∈ hull A := by
    apply W.sub
    rw [mem_slab, pos_pt, lvl_pt]
    exact ⟨h1, by linarith, le_rfl⟩
  have h5 := h.hull_left i h4
  rw [cross_pos_lvl z₀ φ, pos_pt, lvl_pt, sub_self, mul_zero, sub_zero] at h5
  nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]

end Window

/-- The change of the position along a unit step. -/
theorem pos_add_e (z₀ : ℝ²) (φ β : ℝ) (z : ℝ²) : pos z₀ φ (z + e β) = pos z₀ φ z + Real.cos (β - φ) := by
  rw [pos, pos, add_sub_right_comm, inner_add_left, inner_e_e]

/-- An angle with negative cosine lies in `(π/2, 3π/2)` after full turns. -/
theorem exists_turn_of_cos_neg {x : ℝ} (hx : Real.cos x < 0) : ∃ l : ℤ, π / 2 < x + l * (2 * π) ∧ x + l * (2 * π) < 3 * π / 2 := by
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos (-(π / 2)) x
  have h2 : toIcoMod Real.two_pi_pos (-(π / 2)) x = x + (-toIcoDiv Real.two_pi_pos (-(π / 2)) x : ℤ) * (2 * π) := by
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  rw [h2] at h1
  have h5 := h1.2
  refine ⟨-toIcoDiv Real.two_pi_pos (-(π / 2)) x, ?_, by linarith⟩
  by_contra h3
  have h4 := Real.cos_nonneg_of_mem_Icc ⟨h1.1, not_lt.1 h3⟩
  rw [Real.cos_add_int_mul_two_pi] at h4
  linarith

end E99Hoop.Price
