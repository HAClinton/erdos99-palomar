module

public import E99Hoop.ShortRun.Statement
public import E99Hoop.Rim.Hull

@[expose] public section

/-!
# A short piece of the rim is nearly straight (Lean push HRIM, helper C)

`flatWindow : FlatWindow`. Seen from the corner `a`, along the side `a`, with levels counted inwards:
* `Fl.Near H δ a N`: the directions of the sides and the polar angles of the corners from `a - 4N` to `a + 4N` are within `δ` of those of the side `a`, and `N` is small against `D`;
  `Fl.exists_near`: this holds for all runs with `N₀ ≤ N ≤ ρ₀ D`;
* `Near.fwd`, `Near.bwd`: the corners lie at the positions `±j` up to `δj`, at levels between 0 and `δj`;
* `Near.mem_hull`: points a little inside are in the hull (between two corners and a point beside the centre);
* `Near.depth_ge`, `Near.depth_le`: the depth is the level, up to `4δN`; `Near.cross_near`: the distance to an end radius is the difference of the positions, up to `12δN`.

Used: `Rim/Hull.lean` (push HFLAT: `turn_le`, `φ_sub_le`, `radius_bounds`, `mem_sector`, `le_infDist_ray`, `le_depth`, `depth_le`, `mem_of_between`, `exists_at_pos`), `Poly/Angles.lean`
(push HPOLY: `IsAngles.le_inner_chord`), `Price/Coords.lean` (push HPRICE). Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace ShortRun

open Rim Price

noncomputable section

namespace Fl

variable {A : Finset ℝ²} {H : RimData A} {δ : ℝ} {a : ℤ} {N : ℕ}

/-- Near the side `a` all sides have nearly its direction, all corners nearly its normal as polar angle. -/
structure Near (H : RimData A) (δ : ℝ) (a : ℤ) (N : ℕ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 100
  one : (1 : ℝ) ≤ N
  big : 1000 * (N : ℝ) ≤ H.D
  up : ∀ j : ℕ, j ≤ 4 * N → H.α (a + j) - H.α a ≤ δ
  down : ∀ j : ℕ, j ≤ 4 * N → H.α a - H.α (a - j) ≤ δ
  polar : ∀ j : ℕ, j ≤ 4 * N → |H.φ (a + j) - (H.α a - π / 2)| ≤ δ

theorem exists_near (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    ∃ ρ₀ > 0, ∃ N₀ : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ ρ₀ * H.D → Near H δ a N := by
  refine ⟨δ / 100, by positivity, (14 / δ) ^ 4 + 1, fun A H a N h1 h2 => ?_⟩
  have hD := H.D_ge
  have hN : (1 : ℝ) ≤ N := by linarith [show 0 ≤ (14 / δ) ^ 4 by positivity]
  have h3 : δ / 100 * H.D ≤ H.D / 1000 := by nlinarith
  have hDN : (14 / δ) ^ 4 ≤ H.D := by nlinarith
  obtain ⟨s1, s2⟩ := sqrt_facts hD
  have h4 : 14 / δ ≤ √√H.D := by
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    rw [← pow_mul]
    exact hDN
  have h5 : 33 / 10 / √√H.D ≤ δ / 4 := by
    have h6 : 0 < 14 / δ := by positivity
    rw [div_le_iff₀ (h6.trans_le h4)]
    have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ δ / 4)
    have h8 : δ / 4 * (14 / δ) = 14 / 4 := by field_simp
    linarith
  have h9 : 9 / √H.D ≤ 9 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) s1
  have hD0 : 0 < H.D := by linarith
  have key : ∀ (i : ℤ) (j : ℕ), j ≤ 4 * N → H.α (i + j) - H.α i ≤ 3 / 4 * δ := by
    intro i j hj
    have hj' : (j : ℝ) ≤ 4 * N := by exact_mod_cast hj
    have t1 := H.turn_le i j
    have t2 : 2 * (j : ℝ) / H.D ≤ 8 * δ / 100 := by
      rw [div_le_iff₀ hD0]
      linarith
    have t3 : 2 * (j : ℝ) / H.D * (1 + 9 / √H.D) ≤ 8 * δ / 100 * (1 + 9 / 20) := mul_le_mul t2 (by linarith) (by positivity) (by positivity)
    linarith
  refine ⟨hδ, hδ1, hN, by linarith, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · linarith [key a j hj]
  · have := key (a - j) j hj
    rw [sub_add_cancel] at this
    linarith
  · have h6 := abs_le.1 (H.polar.near (a + j))
    change -(33 / 10 / √√H.D) ≤ _ ∧ _ ≤ 33 / 10 / √√H.D at h6
    have h7 := key a j hj
    have h8 : H.α a ≤ H.α (a + j) := H.α_mono.monotone (by omega)
    rw [abs_le]
    constructor <;> linarith [h6.1, h6.2]

theorem cos_ge {x : ℝ} (hδ1 : δ ≤ 1 / 100) (hx : |x| ≤ δ) : 1 - δ ≤ Real.cos x := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := abs_nonneg x
  have h3 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  nlinarith

theorem abs_sin_le' {x : ℝ} (hx : |x| ≤ δ) : |Real.sin x| ≤ δ := Real.abs_sin_le_abs.trans hx

namespace Near

variable (h : Near H δ a N)

include h

/-- The corners after the corner `a`. -/
theorem fwd {j : ℕ} (hj : j ≤ 4 * N) : ((1 - δ) * j ≤ E99Hoop.pos (H.c a) (H.α a) (H.c (a + j)) ∧ E99Hoop.pos (H.c a) (H.α a) (H.c (a + j)) ≤ j) ∧
    0 ≤ lvl (H.c a) (H.α a) (H.c (a + j)) ∧ lvl (H.c a) (H.α a) (H.c (a + j)) ≤ δ * j := by
  have hr : ∀ i, a ≤ i → i < a + j → 0 ≤ H.α i - H.α a ∧ H.α i - H.α a ≤ δ := fun i h1 h2 => by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = a + m := ⟨(i - a).toNat, by omega⟩
    exact ⟨by linarith [H.α_mono.monotone (show a ≤ a + m by omega)], h.up m (by omega)⟩
  have hs : ∀ i, a ≤ i → i < a + j → 0 ≤ Real.sin (H.α i - H.α a) ∧ Real.sin (H.α i - H.α a) ≤ δ := fun i h1 h2 => by
    obtain ⟨h3, h4⟩ := hr i h1 h2
    have := h.le
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h3 (by linarith [Real.pi_gt_three]), (Real.sin_le h3).trans h4⟩
  have e1 := H.angles.le_inner_chord (e (H.α a)) (1 - δ) a j fun i h1 h2 => by
    rw [inner_e_e]
    exact cos_ge h.le (abs_le.2 ⟨by linarith [(hr i h1 h2).1, h.pos], (hr i h1 h2).2⟩)
  have e2 := H.angles.le_inner_chord (-e (H.α a)) (-1) a j fun i h1 h2 => by
    rw [inner_neg_right, inner_e_e]
    linarith [Real.cos_le_one (H.α i - H.α a)]
  have e3 := H.angles.le_inner_chord (e (H.α a + π / 2)) 0 a j fun i h1 h2 => by
    rw [inner_e_e, ← sub_sub, Real.cos_sub_pi_div_two]
    exact (hs i h1 h2).1
  have e4 := H.angles.le_inner_chord (-e (H.α a + π / 2)) (-δ) a j fun i h1 h2 => by
    rw [inner_neg_right, inner_e_e, ← sub_sub, Real.cos_sub_pi_div_two]
    linarith [(hs i h1 h2).2]
  rw [inner_neg_right] at e2 e4
  change _ ≤ E99Hoop.pos (H.c a) (H.α a) (H.c (a + j)) at e1
  change _ ≤ -E99Hoop.pos (H.c a) (H.α a) (H.c (a + j)) at e2
  change _ ≤ lvl (H.c a) (H.α a) (H.c (a + j)) at e3
  change _ ≤ -lvl (H.c a) (H.α a) (H.c (a + j)) at e4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The corners before the corner `a`. -/
theorem bwd {j : ℕ} (hj : j ≤ 4 * N) : E99Hoop.pos (H.c a) (H.α a) (H.c (a - j)) ≤ -((1 - δ) * j) ∧
    0 ≤ lvl (H.c a) (H.α a) (H.c (a - j)) ∧ lvl (H.c a) (H.α a) (H.c (a - j)) ≤ δ * j := by
  have hr : ∀ i, a - j ≤ i → i < a - j + j → -δ ≤ H.α i - H.α a ∧ H.α i - H.α a ≤ 0 := fun i h1 h2 => by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = a - m := ⟨(a - i).toNat, by omega⟩
    exact ⟨by linarith [h.down m (by omega)], by linarith [H.α_mono.monotone (show a - m ≤ a by omega)]⟩
  have hs : ∀ i, a - j ≤ i → i < a - j + j → Real.sin (H.α i - H.α a) ≤ 0 ∧ -δ ≤ Real.sin (H.α i - H.α a) := fun i h1 h2 => by
    obtain ⟨h3, h4⟩ := hr i h1 h2
    have := h.le
    exact ⟨Real.sin_nonpos_of_nonpos_of_neg_pi_le h4 (by linarith [Real.pi_gt_three]),
      (abs_le.1 (abs_sin_le' (abs_le.2 ⟨h3, by linarith [h.pos]⟩))).1⟩
  have e1 := H.angles.le_inner_chord (e (H.α a)) (1 - δ) (a - j) j fun i h1 h2 => by
    rw [inner_e_e]
    exact cos_ge h.le (abs_le.2 ⟨(hr i h1 h2).1, by linarith [(hr i h1 h2).2, h.pos]⟩)
  have e3 := H.angles.le_inner_chord (e (H.α a + π / 2)) (-δ) (a - j) j fun i h1 h2 => by
    rw [inner_e_e, ← sub_sub, Real.cos_sub_pi_div_two]
    exact (hs i h1 h2).2
  have e4 := H.angles.le_inner_chord (-e (H.α a + π / 2)) 0 (a - j) j fun i h1 h2 => by
    rw [inner_neg_right, inner_e_e, ← sub_sub, Real.cos_sub_pi_div_two]
    linarith [(hs i h1 h2).1]
  rw [sub_add_cancel] at e1 e3 e4
  have hn : ∀ u : ℝ², (inner ℝ (H.v (a : ZMod H.k) - H.v ((a - j : ℤ) : ZMod H.k)) u : ℝ) = -inner ℝ (H.c (a - j) - H.c a) u := fun u => by
    rw [← inner_neg_left, neg_sub]
    rfl
  rw [hn] at e1 e3 e4
  rw [inner_neg_right] at e4
  change _ ≤ -E99Hoop.pos (H.c a) (H.α a) (H.c (a - j)) at e1
  change _ ≤ -lvl (H.c a) (H.α a) (H.c (a - j)) at e3
  change _ ≤ - -lvl (H.c a) (H.α a) (H.c (a - j)) at e4
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The centre is far inside. -/
theorem centre : |E99Hoop.pos (H.c a) (H.α a) H.o| ≤ H.D / 100 ∧ 2 / 5 * H.D ≤ lvl (H.c a) (H.α a) H.o := by
  obtain ⟨s1, s2⟩ := sqrt_facts H.D_ge
  obtain ⟨r1, r2⟩ := H.radius_bounds a
  have hD := H.D_ge
  change 20 ≤ √H.D at s1
  change √H.D ^ 2 = H.D at s2
  have s3 : √H.D ≤ H.D / 20 := by nlinarith
  have hη := h.polar 0 (by omega)
  rw [Nat.cast_zero, add_zero] at hη
  have ho : H.o - H.c a = -(‖H.c a - H.o‖ • e (H.φ a)) := by rw [← H.c_polar a, neg_sub]
  have hr : 0 ≤ ‖H.c a - H.o‖ := norm_nonneg _
  have hle := h.le
  constructor
  · rw [E99Hoop.pos, ho, inner_neg_left, real_inner_smul_left, inner_e_e, abs_neg, abs_mul, abs_of_nonneg hr,
      show H.φ a - H.α a = (H.φ a - (H.α a - π / 2)) - π / 2 by ring, Real.cos_sub_pi_div_two]
    have := mul_le_mul_of_nonneg_left ((abs_sin_le' hη).trans hle) hr
    linarith
  · rw [lvl, ho, inner_neg_left, real_inner_smul_left, inner_e_e, show H.φ a - (H.α a + π / 2) = (H.φ a - (H.α a - π / 2)) - π by ring, Real.cos_sub_pi]
    have := mul_le_mul_of_nonneg_left (cos_ge h.le hη) hr
    have h2 : ‖H.c a - H.o‖ * (1 - 1 / 100) ≤ ‖H.c a - H.o‖ * (1 - δ) := mul_le_mul_of_nonneg_left (by linarith) hr
    linarith

omit h in
theorem convex_hull : Convex ℝ (hull A) := convex_convexHull ℝ _

omit h in
/-- The hull is above the line of the side `a`. -/
theorem lvl_nonneg {z : ℝ²} (hz : z ∈ hull A) : 0 ≤ lvl (H.c a) (H.α a) z := by
  have h1 := H.side_normal a (left_mem_segment ℝ _ _) hz
  rw [show H.α a - π / 2 = H.α a + π / 2 - π by ring, show e (H.α a + π / 2 - π) = -e (H.α a + π / 2) by rw [← neg_eq_iff_eq_neg, ← e_add_pi, sub_add_cancel],
    inner_neg_right] at h1
  change -lvl (H.c a) (H.α a) z ≤ 0 at h1
  linarith

/-- Points a little inside are in the hull. -/
theorem mem_hull {z : ℝ²} (h1 : -(2 * (N : ℝ)) ≤ E99Hoop.pos (H.c a) (H.α a) z) (h2 : E99Hoop.pos (H.c a) (H.α a) z ≤ 3 * N) (h3 : 4 * δ * N ≤ lvl (H.c a) (H.α a) z)
    (h4 : lvl (H.c a) (H.α a) z ≤ N) : z ∈ hull A := by
  have hN := h.one
  have hb := h.big
  have hδ := h.le
  have hδ0 := h.pos
  obtain ⟨p1, p2, p3⟩ := h.bwd (j := 3 * N) (by omega)
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := h.fwd (j := 4 * N) (by omega)
  obtain ⟨o1, o2⟩ := h.centre
  push_cast at p1 p2 p3 q1 q2 q3 q4
  have hδN : δ * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right hδ (by linarith)
  have hδN0 : 0 ≤ δ * N := by positivity
  obtain ⟨s, s0, s1, hs, hsx⟩ := exists_at_pos (z₀ := H.c a) (φ := H.α a) (x := E99Hoop.pos (H.c a) (H.α a) z) convex_hull (H.c_mem_hull (a - (3 * N : ℕ)))
    (H.c_mem_hull (a + (4 * N : ℕ))) (by push_cast; linarith) (by push_cast; linarith)
  have hw : pt (H.c a) (H.α a) (E99Hoop.pos (H.c a) (H.α a) z) (lvl (H.c a) (H.α a) H.o) ∈ hull A := by
    refine H.round.inside ?_
    rw [Metric.mem_closedBall]
    refine (dist_le_pos_lvl (H.c a) (H.α a) _ _).trans ?_
    rw [pos_pt, lvl_pt, sub_self, abs_zero, add_zero]
    change _ ≤ H.D / 2 - 11 / 10 * √H.D
    obtain ⟨t1, t2⟩ := sqrt_facts H.D_ge
    change 20 ≤ √H.D at t1
    change √H.D ^ 2 = H.D at t2
    have t3 : √H.D ≤ H.D / 20 := by nlinarith
    have t4 := abs_le.1 o1
    rw [abs_le]
    constructor <;> linarith [t4.1, t4.2]
  refine mem_of_between (z₀ := H.c a) (φ := H.α a) convex_hull hs hw hsx (pos_pt _ _ _ _) ?_ ?_
  · rw [lvl_comb]
    push_cast
    have e1 := mul_le_mul_of_nonneg_left (show lvl (H.c a) (H.α a) (H.c (a - 3 * N)) ≤ 4 * δ * N by linarith) (by linarith : 0 ≤ 1 - s)
    have e2 := mul_le_mul_of_nonneg_left (show lvl (H.c a) (H.α a) (H.c (a + 4 * N)) ≤ 4 * δ * N by linarith) s0
    linarith
  · rw [lvl_pt]
    linarith

/-- The depth is at least the level, up to `4δN`. -/
theorem depth_ge {z : ℝ²} (h1 : -(N : ℝ) ≤ E99Hoop.pos (H.c a) (H.α a) z) (h2 : E99Hoop.pos (H.c a) (H.α a) z ≤ 2 * N) (h4 : lvl (H.c a) (H.α a) z ≤ N / 2) :
    lvl (H.c a) (H.α a) z - 4 * δ * N ≤ depth A z := by
  refine le_depth H.frontier_nonempty fun y hy => ?_
  rw [Metric.mem_ball] at hy
  have h5 := abs_le.1 ((abs_pos_sub_le (H.c a) (H.α a) y z).trans hy.le)
  have h6 := abs_le.1 ((abs_lvl_sub_le (H.c a) (H.α a) y z).trans hy.le)
  have hδN : 0 ≤ 4 * δ * N := by have := h.pos; positivity
  exact h.mem_hull (by linarith [h5.1]) (by linarith [h5.2]) (by linarith [h6.1]) (by linarith [h6.2])

omit h in
/-- The depth is at most the level. -/
theorem depth_le_lvl {z : ℝ²} (hz : z ∈ hull A) : depth A z ≤ lvl (H.c a) (H.α a) z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (Rim.depth_le (w := pt (H.c a) (H.α a) (E99Hoop.pos (H.c a) (H.α a) z) (-ε)) hz fun hw => ?_).trans ?_
  · have := lvl_nonneg (H := H) (a := a) hw
    rw [lvl_pt] at this
    linarith
  · refine (dist_le_pos_lvl (H.c a) (H.α a) _ _).trans ?_
    have := lvl_nonneg (H := H) (a := a) hz
    rw [pos_pt, lvl_pt, sub_self, abs_zero, zero_add, sub_neg_eq_add, abs_of_nonneg (by linarith)]

omit h in
theorem inner_turn (w : ℝ²) (x η : ℝ) : (inner ℝ (e (x + η)) w : ℝ) = Real.cos η * inner ℝ w (e x) + Real.sin η * inner ℝ w (e (x + π / 2)) := by
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [Real.cos_add, Real.sin_add]
  ring

/-- The distance from the end radius at the corner `a + j` is the difference of the positions, up to `12δN`. -/
theorem cross_near {z : ℝ²} {j : ℕ} (hj : j ≤ 4 * N) (h1 : |E99Hoop.pos (H.c a) (H.α a) z| ≤ 2 * N) (h3 : 0 ≤ lvl (H.c a) (H.α a) z)
    (h4 : lvl (H.c a) (H.α a) z ≤ N / 2) : |cross (e (H.φ (a + j))) (z - H.o) - (E99Hoop.pos (H.c a) (H.α a) z - j)| ≤ 12 * δ * N := by
  have hj' : (j : ℝ) ≤ 4 * N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hN := h.one
  have hδ := h.le
  have hδ0 := h.pos
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := h.fwd hj
  have hη := h.polar j hj
  have h5 : cross (e (H.φ (a + j))) (z - H.o) = cross (e (H.φ (a + j))) (z - H.c (a + j)) := by
    rw [show z - H.o = (z - H.c (a + j)) + (H.c (a + j) - H.o) by abel, cross_add_right, H.c_polar, cross_smul_right, cross_self, mul_zero, add_zero]
  set η := H.φ (a + j) - (H.α a - π / 2) with hηd
  have h6 : cross (e (H.φ (a + j))) (z - H.c (a + j)) = Real.cos η * (E99Hoop.pos (H.c a) (H.α a) z - E99Hoop.pos (H.c a) (H.α a) (H.c (a + j))) +
      Real.sin η * (lvl (H.c a) (H.α a) z - lvl (H.c a) (H.α a) (H.c (a + j))) := by
    rw [← inner_J_left, J_e, show H.φ (a + j) + π / 2 = H.α a + η by rw [hηd]; ring, inner_turn]
    have hsub : ∀ u : ℝ², (inner ℝ (z - H.c (a + j)) u : ℝ) = inner ℝ (z - H.c a) u - inner ℝ (H.c (a + j) - H.c a) u := fun u => by
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
    rw [hsub, hsub]
    rfl
  rw [h5, h6]
  set P := E99Hoop.pos (H.c a) (H.α a) z
  set Pj := E99Hoop.pos (H.c a) (H.α a) (H.c (a + j))
  set L := lvl (H.c a) (H.α a) z
  set Lj := lvl (H.c a) (H.α a) (H.c (a + j))
  have hδj : δ * j ≤ 4 * δ * N := by nlinarith
  have hδN : δ * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right hδ (by linarith)
  have c1 := cos_ge hδ hη
  have c2 := Real.cos_le_one η
  have b1 := abs_le.1 h1
  have hX : |P - Pj| ≤ 6 * N := abs_le.2 ⟨by linarith [b1.1], by nlinarith [b1.2]⟩
  have hY : |L - Lj| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  have t1 : |(Real.cos η - 1) * (P - Pj)| ≤ δ * (6 * N) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hX (abs_nonneg _) hδ0.le
  have t2 : |Real.sin η * (L - Lj)| ≤ δ * N := by
    rw [abs_mul]
    exact mul_le_mul (abs_sin_le' hη) hY (abs_nonneg _) hδ0.le
  have t3 := abs_le.1 t1
  have t4 := abs_le.1 t2
  rw [abs_le]
  constructor <;> linarith [t3.1, t3.2, t4.1, t4.2]

/-- The column of the run `(a + u, v)` and the points far from its end radii. -/
theorem in_column {κ : ℝ} (hκ : 40 * δ ≤ κ) (hκN : 20 ≤ κ * N) {u v : ℕ} {z : ℝ²} (huv : u + v ≤ N) (h1 : u + κ * N ≤ E99Hoop.pos (H.c a) (H.α a) z)
    (h2 : E99Hoop.pos (H.c a) (H.α a) z ≤ u + v - κ * N) (h3 : 0 ≤ lvl (H.c a) (H.α a) z) (h4 : lvl (H.c a) (H.α a) z ≤ N / 2) :
    z ∈ sector H.o (H.φ (a + u)) (H.φ (a + u + v)) ∧ z ∈ H.ends (a + u) v := by
  have huv' : (u : ℝ) + v ≤ N := by exact_mod_cast huv
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have hv0 : (0 : ℝ) ≤ v := v.cast_nonneg
  have hN := h.one
  have hP : |E99Hoop.pos (H.c a) (H.α a) z| ≤ 2 * N := abs_le.2 ⟨by linarith, by linarith⟩
  have hδN : 40 * (δ * N) ≤ κ * N := by nlinarith
  have k1 := abs_le.1 (h.cross_near (j := u) (by omega) hP h3 h4)
  have k2 := abs_le.1 (h.cross_near (j := u + v) (by omega) hP h3 h4)
  have hcast : a + ((u + v : ℕ) : ℤ) = a + u + v := by push_cast; ring
  have p1 := abs_le.1 (h.polar u (by omega))
  have p2 := abs_le.1 (h.polar (u + v) (by omega))
  rw [hcast] at k2 p2
  push_cast at k2
  have hv : (0 : ℝ) < v := by linarith
  have hv1 : 0 < v := by exact_mod_cast hv
  have hδ := h.le
  have hpi := Real.pi_gt_three
  refine ⟨mem_sector (H.φ_mono (by omega)) (by linarith [p1.1, p2.2]) (by linarith [k1.1]) ?_, ?_, ?_⟩
  · rw [cross_swap]
    linarith [k2.2]
  · refine le_infDist_ray (H.c_polar _) ?_
    exact le_abs.2 (Or.inl (by linarith [k1.1]))
  · refine le_infDist_ray (H.c_polar _) ?_
    exact le_abs.2 (Or.inr (by linarith [k2.2]))

/-- All of `Flat` from `Near`. -/
theorem flat {κ : ℝ} (hκ : 40 * δ ≤ κ) (hκN : 20 ≤ κ * N) : Flat H κ a N := by
  have hN := h.one
  have hδ0 := h.pos
  have hδN : 40 * (δ * N) ≤ κ * N := by nlinarith
  have hδN0 : 0 ≤ δ * N := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v z huv h1 h2 h3 h4
    have huv' : (u : ℝ) + v ≤ N := by exact_mod_cast huv
    have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
    obtain ⟨c1, c2⟩ := h.in_column hκ hκN huv h1 h2 (by linarith) (by linarith)
    have hz : z ∈ hull A := h.mem_hull (by linarith) (by linarith) (by linarith) (by linarith)
    have d1 := h.depth_ge (z := z) (by linarith) (by linarith) (by linarith)
    have d2 := depth_le_lvl (H := H) (a := a) hz
    exact ⟨⟨hz, c1, by linarith, by linarith⟩, c2⟩
  · intro u v z y huv h1 h2 hz h3 h4 h5
    have d2 := depth_le_lvl (H := H) (a := a) hz
    exact ⟨hz, (h.in_column hκ hκN huv h1 h2 (lvl_nonneg hz) (by linarith)).1, depth_nonneg z, by linarith⟩
  · intro z hz _ _
    linarith [lvl_nonneg (H := H) (a := a) hz]
  · intro j hj
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := h.fwd (j := j) (by omega)
    have hδj : δ * j ≤ δ * N := mul_le_mul_of_nonneg_left hj' hδ0.le
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · intro j hj
    exact ⟨by linarith [H.α_mono.monotone (show a ≤ a + j by omega)], by linarith [h.up j (by omega)]⟩

end Near

end Fl

/-- **Runs that are short against `D` are nearly straight.** -/
theorem flatWindow : FlatWindow := by
  intro κ hκ hκ1
  obtain ⟨ρ₀, hρ, N₀, h⟩ := Fl.exists_near (δ := κ / 40) (by positivity) (by linarith)
  refine ⟨ρ₀, hρ, max N₀ (20 / κ), fun A H a N h1 h2 => ?_⟩
  refine (h A H a N ((le_max_left _ _).trans h1) h2).flat (by linarith) ?_
  have := (div_le_iff₀ hκ).1 ((le_max_right _ _).trans h1)
  linarith

end

end ShortRun

end E99Hoop
