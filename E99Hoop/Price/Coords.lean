module

public import E99Hoop.Cut.Statement

@[expose] public section

/-!
# Levels and positions, and triangles near the ends of a column (Lean push HPRICE)

`lvl z₀ φ`, `pos z₀ φ` (from `Cut/Statement.lean`) are the coordinates of a point in the frame `e φ`, `e (φ + 90°)` at `z₀`. Here: they are 1-Lipschitz,
they determine the distance, the picture turned by 180° changes both signs, and `⟨P, J (b - a)⟩` in these coordinates.
`card_near_le`: admissible triangles of a Delaunay triangulation that have a point within 8 of the piece `{pos = p₀, a ≤ lvl ≤ a + H}` number at most `C (H + 1)`.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Price

noncomputable section

variable {z₀ : ℝ²} {φ : ℝ}

theorem pos_eq (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : pos z₀ φ z = (z 0 - z₀ 0) * Real.cos φ + (z 1 - z₀ 1) * Real.sin φ := by
  simp only [pos, inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord]

theorem lvl_eq (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : lvl z₀ φ z = -(z 0 - z₀ 0) * Real.sin φ + (z 1 - z₀ 1) * Real.cos φ := by
  simp only [lvl, inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem dist_sq_pos_lvl (z₀ : ℝ²) (φ : ℝ) (a b : ℝ²) :
    dist a b ^ 2 = (pos z₀ φ a - pos z₀ φ b) ^ 2 + (lvl z₀ φ a - lvl z₀ φ b) ^ 2 := by
  rw [dist_sq_eq, pos_eq, pos_eq, lvl_eq, lvl_eq]
  linear_combination (-(a 0 - b 0) ^ 2 - (a 1 - b 1) ^ 2) * Real.sin_sq_add_cos_sq φ

theorem abs_pos_sub_le (z₀ : ℝ²) (φ : ℝ) (a b : ℝ²) : |pos z₀ φ a - pos z₀ φ b| ≤ dist a b := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_pos_lvl z₀ φ]
  nlinarith [sq_nonneg (lvl z₀ φ a - lvl z₀ φ b)]

theorem abs_lvl_sub_le (z₀ : ℝ²) (φ : ℝ) (a b : ℝ²) : |lvl z₀ φ a - lvl z₀ φ b| ≤ dist a b := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_pos_lvl z₀ φ]
  nlinarith [sq_nonneg (pos z₀ φ a - pos z₀ φ b)]

theorem dist_le_pos_lvl (z₀ : ℝ²) (φ : ℝ) (a b : ℝ²) : dist a b ≤ |pos z₀ φ a - pos z₀ φ b| + |lvl z₀ φ a - lvl z₀ φ b| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [dist_sq_pos_lvl z₀ φ, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (pos z₀ φ a - pos z₀ φ b)) (abs_nonneg (lvl z₀ φ a - lvl z₀ φ b))]

/-- The point with given coordinates. -/
def pt (z₀ : ℝ²) (φ x y : ℝ) : ℝ² := z₀ + (x • e φ + y • e (φ + π / 2))

theorem pos_pt (z₀ : ℝ²) (φ x y : ℝ) : pos z₀ φ (pt z₀ φ x y) = x := by
  rw [pos, pt, add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left, inner_e_e, inner_e_e, sub_self, add_sub_cancel_left,
    Real.cos_zero, Real.cos_pi_div_two]
  simp

theorem lvl_pt (z₀ : ℝ²) (φ x y : ℝ) : lvl z₀ φ (pt z₀ φ x y) = y := by
  rw [lvl, pt, add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left, inner_e_e, inner_e_e, sub_self,
    show φ - (φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_zero, Real.cos_pi_div_two]
  simp

theorem lvl_flip (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : lvl z₀ (φ + π) z = -lvl z₀ φ z := by
  rw [lvl_eq, lvl_eq, Real.sin_add_pi, Real.cos_add_pi]
  ring

theorem pos_flip (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : pos z₀ (φ + π) z = -pos z₀ φ z := by
  rw [pos_eq, pos_eq, Real.sin_add_pi, Real.cos_add_pi]
  ring

theorem slab_flip (z₀ : ℝ²) (φ l a c : ℝ) : slab z₀ (φ + π) l (-c) (-a) = slab z₀ φ l a c := by
  ext z
  rw [mem_slab, mem_slab, lvl_flip, pos_flip, abs_neg, neg_le_neg_iff, neg_le_neg_iff]
  tauto

theorem slab_mono {l a c l' a' c' : ℝ} (hl : l ≤ l') (ha : a' ≤ a) (hc : c ≤ c') : slab z₀ φ l a c ⊆ slab z₀ φ l' a' c' := by
  intro z hz
  rw [mem_slab] at hz ⊢
  exact ⟨hz.1.trans hl, ha.trans hz.2.1, hz.2.2.trans hc⟩

theorem _root_.E99Hoop.CleanOn.hp_mono {𝒯 : Finset (Finset ℝ²)} {U V : Set ℝ²} (h : CleanOn 𝒯 U) (hV : V ⊆ U) : CleanOn 𝒯 V :=
  ⟨fun T hT hm => h.1 T hT (hm.mono (Set.inter_subset_inter_right _ hV)), hV.trans h.2⟩

/-- `⟨P, J (b - a)⟩` in the coordinates of the line. -/
theorem inner_J_sub (z₀ : ℝ²) (φ : ℝ) (P a b : ℝ²) : (inner ℝ P (J (b - a)) : ℝ) =
    (pos z₀ φ b - pos z₀ φ a) * inner ℝ P (e (φ + π / 2)) - (lvl z₀ φ b - lvl z₀ φ a) * inner ℝ P (e φ) := by
  simp only [pos_eq, lvl_eq, inner_eq, PiLp.sub_apply, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  linear_combination (P 0 * (b 1 - a 1) - P 1 * (b 0 - a 0)) * Real.sin_sq_add_cos_sq φ

/-- The centroid lies in the hull. -/
theorem centroid_mem_hull {T : Finset ℝ²} (h : T.card = 3) : centroid T ∈ hull T := by
  have h1 : (T.centerMass (fun _ => (1 : ℝ)) id) ∈ convexHull ℝ (T : Set ℝ²) :=
    T.centerMass_mem_convexHull (fun _ _ => zero_le_one) (by rw [Finset.sum_const, h]; norm_num) fun i hi => Finset.mem_coe.2 hi
  rw [Finset.centerMass] at h1
  simpa [centroid, h] using h1

theorem abs_pos_sub_le_two {T : Finset ℝ²} (hA : AdmissibleF T) {x y : ℝ²} (hx : x ∈ hull T) (hy : y ∈ hull T) :
    |pos z₀ φ x - pos z₀ φ y| ≤ 2 := (abs_pos_sub_le _ _ _ _).trans (hA.dist_le_two_of_mem hx hy)

theorem abs_lvl_sub_le_two {T : Finset ℝ²} (hA : AdmissibleF T) {x y : ℝ²} (hx : x ∈ hull T) (hy : y ∈ hull T) :
    |lvl z₀ φ x - lvl z₀ φ y| ≤ 2 := (abs_lvl_sub_le _ _ _ _).trans (hA.dist_le_two_of_mem hx hy)

open Classical in
/-- **Triangles near a piece of a line across the column.** At most `8 · 18² · (H/8 + 2)` of them. -/
theorem card_near_le {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hA : ∀ T ∈ 𝒮, AdmissibleF T)
    (z₀ : ℝ²) (φ p₀ a H : ℝ) (hH : 0 ≤ H)
    (hm : ∀ T ∈ 𝒮, ∃ x ∈ hull T, |pos z₀ φ x - p₀| ≤ 8 ∧ a ≤ lvl z₀ φ x ∧ lvl z₀ φ x ≤ a + H) :
    (𝒮.card : ℝ) ≤ 2592 * (H / 8 + 1) := by
  set N := ⌊H / 8⌋₊ with hN
  have h1 : 𝒮 ⊆ (Finset.range (N + 1)).biUnion fun j =>
      𝒮.filter fun T => (convexHull ℝ (T : Set ℝ²) ∩ Metric.closedBall (pt z₀ φ p₀ (a + 8 * j)) 16).Nonempty := by
    intro T hT
    obtain ⟨x, hx, h2, h3, h4⟩ := hm T hT
    have h5 : 0 ≤ (lvl z₀ φ x - a) / 8 := by linarith
    have h6 := Nat.floor_le h5
    have h7 := Nat.lt_floor_add_one ((lvl z₀ φ x - a) / 8)
    refine Finset.mem_biUnion.2 ⟨⌊(lvl z₀ φ x - a) / 8⌋₊, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))),
      Finset.mem_filter.2 ⟨hT, x, hx, ?_⟩⟩
    rw [Metric.mem_closedBall]
    refine (dist_le_pos_lvl z₀ φ _ _).trans ?_
    rw [pos_pt, lvl_pt]
    have h8 : |lvl z₀ φ x - (a + 8 * (⌊(lvl z₀ φ x - a) / 8⌋₊ : ℝ))| ≤ 8 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have h2 : ∀ j ∈ Finset.range (N + 1), ((𝒮.filter fun T : Finset ℝ² => (convexHull ℝ (T : Set ℝ²) ∩
      Metric.closedBall (pt z₀ φ p₀ (a + 8 * j)) 16).Nonempty).card : ℝ) ≤ 2592 := by
    intro j _
    have := h.card_meeting_le ((Finset.filter_subset _ _).trans h𝒮) (z := pt z₀ φ p₀ (a + 8 * j)) (r := 16) (by norm_num)
      (fun T hT => hA T (Finset.mem_filter.1 hT).1) fun T hT => (Finset.mem_filter.1 hT).2
    linarith
  have h3 : (𝒮.card : ℝ) ≤ ∑ j ∈ Finset.range (N + 1), ((𝒮.filter fun T : Finset ℝ² => (convexHull ℝ (T : Set ℝ²) ∩
      Metric.closedBall (pt z₀ φ p₀ (a + 8 * j)) 16).Nonempty).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h4 := h3.trans (Finset.sum_le_sum h2)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  have h5 : (N : ℝ) ≤ H / 8 := Nat.floor_le (by positivity)
  push_cast at h4
  nlinarith

end

end E99Hoop.Price
