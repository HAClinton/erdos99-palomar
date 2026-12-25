module

public import E99Hoop.Rim.Statement
public import E99Hoop.Price.Coords
public import E99Hoop.Exchange.RimInside
public import E99Hoop.Delaunay.Adm

@[expose] public section

/-!
# Small geometry for the runs of the rim (Lean push HFLAT)

* `mem_of_under`: a point under a point of a convex set, and between two of its lower points, is in the set. The hull of a hoop near its rim is described by it, with the centre and two
  corners.
* `mem_sector`: the sector of `Statement.lean` by the signs of two cross products.
* `le_depth`, `depth_le`, `depth_lip`: the depth by a ball inside the hull, by a point outside, and its Lipschitz bound.
* `RimData.turn_le`: `n` consecutive sides turn by at most `(2n/D)(1 + 9/√D) + 2 · 3.3/D^(1/4)`; `RimData.next_le`: the turn at one corner.
* `exIn_mono'`: excess counted by centroids, for a triangulation into admissible triangles.

Used: `Price/Coords.lean` (push HPRICE), `Exchange/RimInside.lean` (push HEXCH), `Poly/Polar.lean` (push HPOLY).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace Rim

noncomputable section

/- ### Convex sets in the coordinates `pos`, `lvl` -/

theorem eq_of_pos_lvl {z₀ a b : ℝ²} {φ : ℝ} (h1 : pos z₀ φ a = pos z₀ φ b) (h2 : lvl z₀ φ a = lvl z₀ φ b) : a = b := by
  have h := Price.dist_sq_pos_lvl z₀ φ a b
  rw [h1, h2] at h
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, pow_eq_zero_iff, dist_eq_zero] at h
  exact h

theorem pos_comb (z₀ : ℝ²) (φ : ℝ) (a b : ℝ²) (t : ℝ) : pos z₀ φ ((1 - t) • a + t • b) = (1 - t) * pos z₀ φ a + t * pos z₀ φ b := by
  simp only [Price.pos_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem lvl_comb (z₀ : ℝ²) (φ : ℝ) (a b : ℝ²) (t : ℝ) : lvl z₀ φ ((1 - t) • a + t • b) = (1 - t) * lvl z₀ φ a + t * lvl z₀ φ b := by
  simp only [Price.lvl_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem comb_mem {K : Set ℝ²} (hK : Convex ℝ K) {a b : ℝ²} (ha : a ∈ K) (hb : b ∈ K) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) • a + t • b ∈ K :=
  hK ha hb (by linarith) h0 (by linarith)

/-- Between two positions there is a point of the segment at every position. -/
theorem exists_at_pos {K : Set ℝ²} (hK : Convex ℝ K) {z₀ a b : ℝ²} {φ x : ℝ} (ha : a ∈ K) (hb : b ∈ K) (h1 : pos z₀ φ a ≤ x) (h2 : x ≤ pos z₀ φ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) • a + t • b ∈ K ∧ pos z₀ φ ((1 - t) • a + t • b) = x := by
  rcases h1.eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, comb_mem hK ha hb le_rfl zero_le_one, by rw [pos_comb, h]; ring⟩
  · have h3 : 0 < pos z₀ φ b - pos z₀ φ a := by linarith
    have h4 : (x - pos z₀ φ a) / (pos z₀ φ b - pos z₀ φ a) ≤ 1 := by
      rw [div_le_one h3]
      linarith
    have h5 : 0 ≤ (x - pos z₀ φ a) / (pos z₀ φ b - pos z₀ φ a) := div_nonneg (by linarith) h3.le
    refine ⟨_, h5, h4, comb_mem hK ha hb h5 h4, ?_⟩
    rw [pos_comb]
    field_simp
    ring

/-- On a vertical line a convex set holds everything between two of its points. -/
theorem mem_of_between {K : Set ℝ²} (hK : Convex ℝ K) {z₀ a b z : ℝ²} {φ : ℝ} (ha : a ∈ K) (hb : b ∈ K) (h1 : pos z₀ φ a = pos z₀ φ z)
    (h2 : pos z₀ φ b = pos z₀ φ z) (h3 : lvl z₀ φ a ≤ lvl z₀ φ z) (h4 : lvl z₀ φ z ≤ lvl z₀ φ b) : z ∈ K := by
  rcases (h3.trans h4).eq_or_lt with h | h
  · rwa [eq_of_pos_lvl h1 (le_antisymm h3 (by rw [h]; exact h4))] at ha
  · have h5 : 0 < lvl z₀ φ b - lvl z₀ φ a := by linarith
    have h6 : (lvl z₀ φ z - lvl z₀ φ a) / (lvl z₀ φ b - lvl z₀ φ a) ≤ 1 := by
      rw [div_le_one h5]
      linarith
    have h7 : 0 ≤ (lvl z₀ φ z - lvl z₀ φ a) / (lvl z₀ φ b - lvl z₀ φ a) := div_nonneg (by linarith) h5.le
    have h8 := comb_mem hK ha hb h7 h6
    convert h8 using 1
    refine eq_of_pos_lvl (z₀ := z₀) (φ := φ) ?_ ?_
    · rw [pos_comb, h1, h2]
      ring
    · rw [lvl_comb]
      field_simp
      ring

/-- **Under the rim.** `O` is a far point below (the centre), `p`, `q` two points on the left and on the right (two corners), `w` a point over `z`. If the segments from `p` and from `q` to `O`,
at the same share `t` of the way, are below `z` and on its two sides, then `z` is in the convex set. -/
theorem mem_of_under {K : Set ℝ²} (hK : Convex ℝ K) {z₀ O p q w z : ℝ²} {φ t : ℝ} (hO : O ∈ K) (hp : p ∈ K) (hq : q ∈ K) (hw : w ∈ K) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hwz : pos z₀ φ w = pos z₀ φ z) (hzw : lvl z₀ φ z ≤ lvl z₀ φ w)
    (p1 : (1 - t) * pos z₀ φ p + t * pos z₀ φ O ≤ pos z₀ φ z) (p2 : (1 - t) * lvl z₀ φ p + t * lvl z₀ φ O ≤ lvl z₀ φ z)
    (q1 : pos z₀ φ z ≤ (1 - t) * pos z₀ φ q + t * pos z₀ φ O) (q2 : (1 - t) * lvl z₀ φ q + t * lvl z₀ φ O ≤ lvl z₀ φ z) : z ∈ K := by
  obtain ⟨s, s0, s1, hs, hsx⟩ := exists_at_pos (z₀ := z₀) (φ := φ) hK (comb_mem hK hp hO h0 h1) (comb_mem hK hq hO h0 h1) (x := pos z₀ φ z)
    (by rwa [pos_comb]) (by rwa [pos_comb])
  refine mem_of_between hK hs hw hsx hwz ?_ hzw
  rw [lvl_comb, lvl_comb, lvl_comb]
  nlinarith

/- ### Sectors -/

/-- A vector seen between two directions less than 180° apart. -/
theorem exists_angle {x y : ℝ} (hxy : x < y) (hy : y < x + π) {u : ℝ²} (h1 : 0 < cross (e x) u) (h2 : 0 ≤ cross u (e y)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ ψ : ℝ, x < ψ ∧ ψ ≤ y ∧ u = ρ • e ψ := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp [cross] at h1
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨β, -, hβ⟩ := exists_e_eq (v := ‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  have hu2 : ∀ k : ℤ, u = ‖u‖ • e (β + k * (2 * π)) := fun k => by
    rw [e_add_int_two_pi, ← hβ, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  obtain ⟨k, ⟨k1, k2⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc (Real.two_pi_pos) β x
  rw [zsmul_eq_mul] at k1 k2
  set ψ := β + k * (2 * π) with hψ
  have hu3 := hu2 k
  rw [hu3, cross_smul_right, cross_e_e] at h1
  rw [hu3, cross_smul_left, cross_e_e] at h2
  have s1 := pos_of_mul_pos_right h1 hn.le
  have s2 := nonneg_of_mul_nonneg_right h2 hn
  refine ⟨‖u‖, hn, ψ, k1, ?_, hu3⟩
  have h3 : ψ < x + π := by
    by_contra hc
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := ψ - x - 2 * π) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith
  by_contra hc
  have := Real.sin_neg_of_neg_of_neg_pi_lt (x := y - ψ) (by linarith) (by linarith)
  linarith

theorem mem_sector {o z : ℝ²} {x y : ℝ} (hxy : x < y) (hy : y < x + π) (h1 : 0 < cross (e x) (z - o)) (h2 : 0 ≤ cross (z - o) (e y)) : z ∈ sector o x y := by
  obtain ⟨ρ, hρ, ψ, h3, h4, h5⟩ := exists_angle hxy hy h1 h2
  exact ⟨ρ, hρ, ψ, h3, h4, by rw [← h5]; abel⟩

/-- The distance from a ray is at least the cross product with its direction. -/
theorem le_infDist_ray {o c z : ℝ²} {x r : ℝ} (hc : c - o = ‖c - o‖ • e x) (h : r ≤ |cross (e x) (z - o)|) : r ≤ Metric.infDist z (segment ℝ o c) := by
  refine (Metric.le_infDist ⟨o, left_mem_segment ℝ o c⟩).2 fun q hq => h.trans ?_
  obtain ⟨a, b, -, -, hab, rfl⟩ := hq
  have h1 : a • o + b • c - o = (b * ‖c - o‖) • e x := by
    rw [mul_smul, ← hc]
    obtain rfl : a = 1 - b := by linarith
    module
  have h2 : cross (e x) (z - o) = cross (e x) (z - (a • o + b • c)) := by
    rw [show z - o = (z - (a • o + b • c)) + (a • o + b • c - o) by abel, cross_add_right, h1, cross_smul_right, cross_self, mul_zero, add_zero]
  rw [h2, ← inner_J_left, J_e, dist_eq_norm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_e, one_mul]

/- ### Depth -/

variable {A : Finset ℝ²}

/-- A disk inside the hull bounds the depth of its centre from below. -/
theorem le_depth {z : ℝ²} {r : ℝ} (hA : (frontier (hull A)).Nonempty) (h : Metric.ball z r ⊆ hull A) : r ≤ depth A z := by
  refine (Metric.le_infDist hA).2 fun q hq => ?_
  by_contra hc
  rw [not_le, dist_comm] at hc
  have h1 : q ∈ interior (hull A) := interior_maximal h Metric.isOpen_ball hc
  exact hq.2 h1

/-- A point outside the hull bounds the depth of a point inside from above. -/
theorem depth_le {z w : ℝ²} (hz : z ∈ hull A) (hw : w ∉ hull A) : depth A z ≤ dist z w := by
  have hc : IsPreconnected (segment ℝ z w) := (convex_segment z w).isPreconnected
  obtain ⟨q, hq, hqf⟩ : ∃ q ∈ segment ℝ z w, q ∈ frontier (hull A) := by
    by_contra hcon
    push Not at hcon
    have hcl : IsClosed (hull A) := (Set.Finite.isCompact_convexHull ℝ A.finite_toSet).isClosed
    have key : ∀ y ∈ segment ℝ z w, y ∈ hull A → y ∈ interior (hull A) := fun y hy h1 => by
      by_contra h2
      exact hcon y hy ⟨subset_closure h1, h2⟩
    obtain ⟨y, -, h1, h2⟩ := hc (interior (hull A)) (hull A)ᶜ isOpen_interior hcl.isOpen_compl
      (fun y hy => by
        by_cases h1 : y ∈ hull A
        · exact Or.inl (key y hy h1)
        · exact Or.inr h1)
      ⟨z, left_mem_segment ℝ z w, key z (left_mem_segment ℝ z w) hz⟩ ⟨w, right_mem_segment ℝ z w, hw⟩
    exact h2 (interior_subset h1)
  refine (Metric.infDist_le_dist_of_mem hqf).trans ?_
  have := dist_add_dist_of_mem_segment hq
  linarith [dist_nonneg (x := q) (y := w)]

theorem depth_nonneg (z : ℝ²) : 0 ≤ depth A z := Metric.infDist_nonneg

theorem depth_lip (z w : ℝ²) : depth A z ≤ depth A w + dist z w := Metric.infDist_le_infDist_add_dist

/- ### The excess -/

theorem exIn_mono' {𝒯 : Finset (Finset ℝ²)} {Y : Finset ℝ²} (hd : IsDelaunay Y 𝒯) (ha : ∀ T ∈ 𝒯, AdmissibleF T) {U V : Set ℝ²}
    (h : ∀ z ∈ hull Y, z ∈ U → z ∈ V) : exIn 𝒯 U ≤ exIn 𝒯 V := by
  classical
  unfold exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) (fun T hT _ => (ha T (Finset.mem_filter.1 hT).1).exF_nonneg)
  rw [Finset.mem_filter] at hT ⊢
  have h1 := hd.triple T hT.1
  exact ⟨hT.1, h _ (convexHull_mono (Finset.coe_subset.2 h1.1) (Price.centroid_mem_hull h1.2.1)) hT.2⟩

theorem exIn_nonneg' {𝒯 : Finset (Finset ℝ²)} (ha : ∀ T ∈ 𝒯, AdmissibleF T) (U : Set ℝ²) : 0 ≤ exIn 𝒯 U := by
  classical
  exact Finset.sum_nonneg fun T hT => (ha T (Finset.mem_filter.1 hT).1).exF_nonneg

/- ### The hoop -/

namespace RimData

variable (H : RimData A)

theorem D_ge : 400 ≤ H.D := H.big

theorem c_mem (i : ℤ) : H.c i ∈ A := H.hoop.mem _

theorem c_mem_hull (i : ℤ) : H.c i ∈ hull A := subset_convexHull ℝ _ (Finset.mem_coe.2 (H.c_mem i))

theorem o_mem_hull : H.o ∈ hull A := Exchange.RimBlock.centre_mem H.round H.big

theorem c_step (i : ℤ) : H.c (i + 1) - H.c i = e (H.α i) := H.angles.dir i

theorem c_polar (i : ℤ) : H.c i - H.o = ‖H.c i - H.o‖ • e (H.φ i) := H.polar.polar i

theorem c_frontier (i : ℤ) : H.c i ∈ frontier (hull A) := H.hoop.segment_subset_frontier _ (left_mem_segment ℝ _ _)

include H in
theorem frontier_nonempty : (frontier (hull A)).Nonempty := ⟨_, H.c_frontier 0⟩

/-- The corners are at distance `D/2 ± 1.1 √D` from the centre. -/
theorem radius_bounds (i : ℤ) : H.D / 2 - 11 / 10 * √H.D ≤ ‖H.c i - H.o‖ ∧ ‖H.c i - H.o‖ ≤ H.D / 2 + 11 / 10 * √H.D := by
  rw [← dist_eq_norm]
  exact ⟨H.round.le_dist_frontier (H.c_frontier i), H.round.outer _ (H.c_mem_hull i)⟩

/-- The hull is on the left of the line of each side. -/
theorem side_normal (i : ℤ) {x y : ℝ²} (hx : x ∈ segment ℝ (H.c i) (H.c (i + 1))) (hy : y ∈ hull A) : inner ℝ (y - x) (e (H.α i - π / 2)) ≤ 0 :=
  H.hoop.normal_side_int H.angles i hx y hy

theorem α_mono : StrictMono H.α := H.angles.strictMono

theorem φ_mono : StrictMono H.φ := H.polar.strictMono H.big

/-- The polar angle of `n` sides. -/
theorem φ_sub_le (i : ℤ) (n : ℕ) : |H.φ (i + n) - H.φ i - 2 * n / H.D| ≤ 2 * n / H.D * (9 / √H.D) := by
  have hD : 0 < H.D := by linarith [H.D_ge]
  have h := H.polar.abs_sum_sub_le i n
  change |H.D / 2 * _ - _| ≤ _ * (9 / √H.D) at h
  have h1 : H.φ (i + n) - H.φ i - 2 * n / H.D = 2 / H.D * (H.D / 2 * (H.φ (i + n) - H.φ i) - n) := by
    field_simp
  rw [h1, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 2 / H.D * (n * (9 / √H.D)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The turn at a corner. -/
theorem next_le (i : ℤ) : H.α (i + 1) - H.α i ≤ 2 * (33 / 10 / √√H.D) := by
  have h1 := abs_le.1 (H.polar.near (i + 1))
  have h2 := abs_le.1 (H.polar.near_next i)
  change -(33 / 10 / √√H.D) ≤ _ ∧ _ ≤ 33 / 10 / √√H.D at h1 h2
  linarith [h1.1, h2.2]

/-- The turning from side `i` to side `i + n`. -/
theorem turn_le (i : ℤ) (n : ℕ) : H.α (i + n) - H.α i ≤ 2 * n / H.D * (1 + 9 / √H.D) + 2 * (33 / 10 / √√H.D) := by
  have h1 := abs_le.1 (H.polar.near (i + n))
  have h2 := abs_le.1 (H.polar.near i)
  change -(33 / 10 / √√H.D) ≤ _ ∧ _ ≤ 33 / 10 / √√H.D at h1 h2
  have h3 := (abs_le.1 (H.φ_sub_le i n)).2
  linarith [h1.1, h2.2]

end RimData

end

end Rim

end E99Hoop
