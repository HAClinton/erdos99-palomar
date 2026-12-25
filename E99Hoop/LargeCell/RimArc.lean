module

public import E99Hoop.LargeCell.Base

@[expose] public section

/-!
# E99Hoop, Section 1: the sides of F over an arc (Lean push HLARGE, piece EQONE)

`eo_rimArc`: the sides of F whose midpoints lie over the arc from a to b add up to `R (e b - e a) + o(R)`.

* `eo_exists_exit`, `eo_exit_unique`: a convex polygon with the centre strictly to the left of all its sides has exactly one side that
  leaves the open half-plane to the right of the ray of `e c`; `eo_exit_near`: its ends are near `e c`.
* `eo_leave`, `eo_enter`: a counterclockwise step out of the cone crosses the ray of `e b`, a step into it the ray of `e a`.
* `eo_arc`: so the sum telescopes, with one boundary term at each ray.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_mem det2_pos_of_isSide IsLexMinimalOptimum core diamPoints
  IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

/- ### Plane -/

theorem eo_sub_apply (v w : ℝ²) (i : Fin 2) : (v - w) i = v i - w i := rfl

theorem eo_cs (c : ℝ) : Real.cos c * Real.cos c + Real.sin c * Real.sin c = 1 := by
  have := Real.sin_sq_add_cos_sq c
  linarith [sq (Real.sin c), sq (Real.cos c)]

theorem eo_inner_cross (v w : ℝ²) (c : ℝ) :
    inner ℝ w (e c) * cross v (e c) - inner ℝ v (e c) * cross w (e c) = cross v w := by
  simp only [inner_eq, cross, e_zero_coord, e_one_coord]
  linear_combination (v 0 * w 1 - v 1 * w 0) * eo_cs c

theorem eo_plucker (u z v w : ℝ²) : cross u z * cross v w = cross v z * cross u w - cross u v * cross w z := by
  simp only [cross]
  ring

theorem eo_cross_neg_right (v w : ℝ²) : cross v (-w) = -cross v w := by
  simp only [cross, PiLp.neg_apply]
  ring

theorem eo_abs_cross_le (v w : ℝ²) : |cross v w| ≤ ‖v‖ * ‖w‖ := abs_cross_le v w

/- ### The side that leaves a half-plane -/

section Exit

variable {X : Finset ℝ²} {o : ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
  (hpos : ∀ v w, IsSide X v w → 0 < cross (v - o) (w - o))
include hX h3 hpos

theorem eo_exists_exit (c : ℝ) (hne : ∃ v ∈ X, 0 < cross (v - o) (e c)) :
    ∃ v w, IsSide X v w ∧ 0 < cross (v - o) (e c) ∧ cross (w - o) (e c) ≤ 0 := by
  obtain ⟨v₀, hv₀, hg₀⟩ := hne
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (X.filter (fun v => 0 < cross (v - o) (e c)))
    (fun v => inner ℝ (v - o) (e c) / cross (v - o) (e c)) ⟨v₀, Finset.mem_filter.2 ⟨hv₀, hg₀⟩⟩
  obtain ⟨hvX, hv0⟩ := Finset.mem_filter.1 hv
  have hs := isSide_polySucc hX h3 hvX
  refine ⟨v, polySucc X v, hs, hv0, ?_⟩
  by_contra hw
  push Not at hw
  have h := hmax _ (Finset.mem_filter.2 ⟨hs.2.1, hw⟩)
  rw [div_le_div_iff₀ hw hv0] at h
  have := eo_inner_cross (v - o) (polySucc X v - o) c
  have := hpos _ _ hs
  linarith

theorem eo_exists_pos (c : ℝ) : ∃ v ∈ X, 0 < cross (v - o) (e c) := by
  by_contra hno
  push Not at hno
  obtain ⟨v₀, hv₀⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  have hs₀ := isSide_polySucc hX h3 hv₀
  have hne : ∃ v ∈ X, 0 < cross (v - o) (e (c + Real.pi)) := by
    by_contra hno'
    push Not at hno'
    have h0 : ∀ v ∈ X, cross (v - o) (e c) = 0 := fun v hv => by
      have h1 := hno v hv
      have h2 := hno' v hv
      rw [e_add_pi, eo_cross_neg_right] at h2
      linarith
    have := eo_inner_cross (v₀ - o) (polySucc X v₀ - o) c
    rw [h0 _ hv₀, h0 _ hs₀.2.1] at this
    have := hpos _ _ hs₀
    linarith
  obtain ⟨v, w, hs, h1, h2⟩ := eo_exists_exit hX h3 hpos (c + Real.pi) hne
  rw [e_add_pi, eo_cross_neg_right] at h1 h2
  have hw0 : cross (w - o) (e c) = 0 := le_antisymm (hno w hs.2.1) (by linarith)
  have hs' := isSide_polySucc hX h3 hs.2.1
  have h4 := eo_inner_cross (v - o) (w - o) c
  have h5 := eo_inner_cross (w - o) (polySucc X w - o) c
  have h6 := hpos _ _ hs
  have h7 := hpos _ _ hs'
  have h8 := hno _ hs'.2.1
  rw [hw0] at h4 h5
  nlinarith

omit hpos h3 in
theorem eo_exit_unique (c : ℝ) {v w v' w' : ℝ²} (hs : IsSide X v w) (hs' : IsSide X v' w')
    (h1 : 0 < cross (v - o) (e c)) (h2 : cross (w - o) (e c) ≤ 0) (h1' : 0 < cross (v' - o) (e c)) (h2' : cross (w' - o) (e c) ≤ 0) :
    v = v' ∧ w = w' := by
  have key : (-cross (w' - o) (e c) * Erdos99.det2 (w - v) (v' - v) + cross (v' - o) (e c) * Erdos99.det2 (w - v) (w' - v)) +
      (-cross (w - o) (e c) * Erdos99.det2 (w' - v') (v - v') + cross (v - o) (e c) * Erdos99.det2 (w' - v') (w - v')) = 0 := by
    simp only [cross, Erdos99.det2, eo_sub_apply]
    ring
  have a1 := hs.2.2.2 v' hs'.1
  have a2 := hs.2.2.2 w' hs'.2.1
  have a3 := hs'.2.2.2 v hs.1
  have b1 := mul_nonneg (neg_nonneg.2 h2') a1
  have b2 := mul_nonneg h1'.le a2
  have b3 := mul_nonneg (neg_nonneg.2 h2) a3
  have b4 := mul_nonneg h1.le (hs'.2.2.2 w hs.2.1)
  have hw : w' = w := by
    by_contra hne
    have hne' : w' ≠ v := by
      rintro rfl
      linarith
    have := mul_pos h1' (det2_pos_of_isSide hX hs hs'.2.1 hne' hne)
    linarith
  subst hw
  exact ⟨hs.pred_unique hX hs', rfl⟩

end Exit

/-- The ends of a short step that crosses the ray of `e c` near the circle are near `e c`. -/
theorem eo_exit_near {c κ : ℝ} {v w : ℝ²} (hv : |‖v‖ - 1| ≤ κ) (hd : ‖w - v‖ ≤ κ)
    (h1 : 0 < cross v (e c)) (h2 : cross w (e c) ≤ 0) (h : 0 < cross v w) : ‖v - e c‖ ≤ 3 * κ ∧ ‖w - e c‖ ≤ 4 * κ := by
  have hg : 0 < cross v (e c) - cross w (e c) := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = cross v (e c) / (cross v (e c) - cross w (e c)) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg h1.le hg.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hg]
    linarith
  have htg : t * (cross v (e c) - cross w (e c)) = cross v (e c) := by
    rw [ht, div_mul_cancel₀ _ hg.ne']
  obtain ⟨x, hx⟩ : ∃ x, x = v + t • (w - v) := ⟨_, rfl⟩
  have hxc : cross x (e c) = 0 := by
    have : cross x (e c) = cross v (e c) - t * (cross v (e c) - cross w (e c)) := by
      rw [hx]
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, eo_sub_apply, smul_eq_mul]
      ring
    rw [this, htg, sub_self]
  have hs : inner ℝ x (e c) * (cross v (e c) - cross w (e c)) = cross v w := by
    rw [← eo_inner_cross v w c]
    have : inner ℝ x (e c) = inner ℝ v (e c) + t * (inner ℝ w (e c) - inner ℝ v (e c)) := by
      rw [hx]
      simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, eo_sub_apply, smul_eq_mul]
      ring
    rw [this]
    linear_combination (inner ℝ w (e c) - inner ℝ v (e c)) * htg
  have hs0 : 0 < inner ℝ x (e c) := by
    by_contra hn
    push Not at hn
    nlinarith
  have hxe : x = inner ℝ x (e c) • e c := by
    have h0 : x 0 * Real.sin c - x 1 * Real.cos c = 0 := by simpa [cross] using hxc
    apply ext2
    · simp only [inner_eq, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord]
      linear_combination Real.sin c * h0 - x 0 * eo_cs c
    · simp only [inner_eq, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord]
      linear_combination -Real.cos c * h0 - x 1 * eo_cs c
  have hnx : ‖x‖ = inner ℝ x (e c) := by
    conv_lhs => rw [hxe]
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
  have hxv : ‖x - v‖ ≤ κ := by
    rw [hx, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hd
  have hxe' : ‖x - e c‖ = |‖x‖ - 1| := by
    have : x - e c = (‖x‖ - 1) • e c := by
      rw [sub_smul, one_smul, hnx, ← hxe]
    rw [this, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
  have h5 : |‖x‖ - ‖v‖| ≤ κ := (abs_norm_sub_norm_le x v).trans hxv
  have h6 : ‖x - e c‖ ≤ 2 * κ := by
    rw [hxe']
    rw [abs_le] at *
    constructor <;> linarith [h5.1, h5.2, hv.1, hv.2]
  have h7 : ‖v - e c‖ ≤ 3 * κ := by
    have : v - e c = (x - e c) - (x - v) := by abel
    rw [this]
    linarith [norm_sub_le (x - e c) (x - v)]
  refine ⟨h7, ?_⟩
  have : w - e c = (v - e c) + (w - v) := by abel
  rw [this]
  linarith [norm_add_le (v - e c) (w - v)]

/- ### Steps out of the cone and into it -/

theorem eo_cone_pos {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) : 0 < cross (e a) (e b) := by
  rw [cross_e_e]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

theorem eo_leave {a b : ℝ} (hS : 0 < cross (e a) (e b)) {v w : ℝ²} (h : 0 < cross v w) (hv : v ∈ cone a b) (hw : w ∉ cone a b) :
    cross w (e b) ≤ 0 := by
  by_contra hn
  push Not at hn
  have h1 : cross (e a) w < 0 := by
    by_contra h2
    push Not at h2
    exact hw ⟨h2, hn⟩
  have := eo_plucker (e a) (e b) v w
  nlinarith [mul_pos hS h, mul_nonneg hv.1 hn.le, mul_pos hv.2 (neg_pos.2 h1)]

theorem eo_enter {a b : ℝ} (hS : 0 < cross (e a) (e b)) {v w : ℝ²} (h : 0 < cross v w) (hv : v ∉ cone a b) (hw : w ∈ cone a b) :
    0 < cross v (e a) ∧ cross w (e a) ≤ 0 := by
  refine ⟨?_, by rw [cross_swap (e a) w]; linarith [hw.1]⟩
  rw [cross_swap (e a) v]
  by_contra hn
  have h1 : 0 ≤ cross (e a) v := by linarith
  have h2 : cross v (e b) ≤ 0 := by
    by_contra h2
    push Not at h2
    exact hv ⟨h1, h2⟩
  have := eo_plucker (e a) (e b) v w
  nlinarith [mul_pos hS h, mul_nonneg h1 hw.2.le, mul_nonneg (neg_nonneg.2 h2) hw.1]

theorem eo_ind_mem {K : Set ℝ²} {y : ℝ²} (h : y ∈ K) : ind K y = 1 := if_pos h
theorem eo_ind_not_mem {K : Set ℝ²} {y : ℝ²} (h : y ∉ K) : ind K y = 0 := if_neg h

/-- If the whole step stays away from both rays, the indicator is the same at both ends and at the midpoint. -/
theorem eo_ind_const {a b : ℝ} (hS : 0 < cross (e a) (e b)) {v w m : ℝ²} (h : 0 < cross v w) (hm : m = (1 / 2 : ℝ) • (v + w))
    (h1 : ¬ (0 < cross v (e b) ∧ cross w (e b) ≤ 0)) (h2 : ¬ (0 < cross v (e a) ∧ cross w (e a) ≤ 0)) :
    ind (cone a b) w = ind (cone a b) v ∧ ind (cone a b) m = ind (cone a b) v := by
  have hvm : 0 < cross v m := by
    have : cross v m = 1 / 2 * cross v w := by
      rw [hm, cross_smul_right, cross_add_right, cross_self, zero_add]
    rw [this]
    linarith
  have hmc : ∀ c, cross m (e c) = 1 / 2 * (cross v (e c) + cross w (e c)) := fun c => by
    rw [hm, cross_smul_left, cross_add_left]
  by_cases hv : v ∈ cone a b
  · have hw : w ∈ cone a b := by
      by_contra hw
      exact h1 ⟨hv.2, eo_leave hS h hv hw⟩
    have hm' : m ∈ cone a b := by
      by_contra hw
      have := eo_leave hS hvm hv hw
      rw [hmc] at this
      exact h1 ⟨hv.2, by linarith [hv.2]⟩
    rw [eo_ind_mem hv, eo_ind_mem hw, eo_ind_mem hm']
    exact ⟨rfl, rfl⟩
  · have hw : w ∉ cone a b := fun hw => h2 (eo_enter hS h hv hw)
    have hm' : m ∉ cone a b := fun hw => by
      have := eo_enter hS hvm hv hw
      rw [hmc] at this
      exact h2 ⟨this.1, by linarith [this.1, this.2]⟩
    rw [eo_ind_not_mem hv, eo_ind_not_mem hw, eo_ind_not_mem hm']
    exact ⟨rfl, rfl⟩

theorem eo_norm_ind_smul_le (K : Set ℝ²) (y v : ℝ²) : ‖ind K y • v‖ ≤ ‖v‖ := by
  unfold ind
  split_ifs
  · rw [one_smul]
  · rw [zero_smul, norm_zero]
    exact norm_nonneg _

/- ### The sum over a convex polygon near the circle -/

theorem eo_arc {X : Finset ℝ²} {o : ℝ²} {R κ a b : ℝ} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (hR : 0 < R)
    (hpos : ∀ v w, IsSide X v w → 0 < cross (v - o) (w - o)) (hrim : ∀ v ∈ X, |‖R⁻¹ • (v - o)‖ - 1| ≤ κ)
    (hsh : ∀ v w, IsSide X v w → dist v w ≤ κ * R) (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hκ : 4 * κ < cross (e a) (e b)) :
    ‖R⁻¹ • ∑ p ∈ ccwSides X, ind (cone a b) (place o R p) • edir p - (e b - e a)‖ ≤ 9 * κ := by
  have hS := eo_cone_pos hab hb
  obtain ⟨y, hy⟩ : ∃ y : ℝ² → ℝ², ∀ v, y v = R⁻¹ • (v - o) := ⟨_, fun _ => rfl⟩
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hyc : ∀ v c, cross (y v) (e c) = R⁻¹ * cross (v - o) (e c) := fun v c => by rw [hy, cross_smul_left]
  have hyp : ∀ v c, 0 < cross (v - o) (e c) ↔ 0 < cross (y v) (e c) := fun v c => by rw [hyc, mul_pos_iff_of_pos_left hRi]
  have hyn : ∀ v c, cross (v - o) (e c) ≤ 0 ↔ cross (y v) (e c) ≤ 0 := fun v c => by
    rw [← not_lt, ← not_lt, hyp]
  have hypos : ∀ v w, IsSide X v w → 0 < cross (y v) (y w) := fun v w hs => by
    rw [hy, hy, cross_smul_left, cross_smul_right]
    exact mul_pos hRi (mul_pos hRi (hpos v w hs))
  have hyd : ∀ v w, IsSide X v w → ‖y w - y v‖ ≤ κ := fun v w hs => by
    rw [hy, hy, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRi, ← dist_eq_norm, dist_comm,
      inv_mul_le_iff₀ hR, mul_comm]
    exact hsh v w hs
  have hyr : ∀ v ∈ X, |‖y v‖ - 1| ≤ κ := fun v hv => by rw [hy]; exact hrim v hv
  have hpl : ∀ p : ℝ² × ℝ², place o R p = (1 / 2 : ℝ) • (y p.1 + y p.2) := fun p => by
    rw [hy, hy, ← smul_add, smul_comm]
    unfold place midpt
    congr 1
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, eo_sub_apply, smul_eq_mul] <;> ring
  have hed : ∀ p : ℝ² × ℝ², R⁻¹ • edir p = y p.2 - y p.1 := fun p => by
    rw [hy, hy, ← smul_sub, sub_sub_sub_cancel_right]
    rfl
  obtain ⟨vb, wb, hsb, hb1, hb2⟩ := eo_exists_exit hX h3 hpos b (eo_exists_pos hX h3 hpos b)
  obtain ⟨va, wa, hsa, ha1, ha2⟩ := eo_exists_exit hX h3 hpos a (eo_exists_pos hX h3 hpos a)
  obtain ⟨nb1, nb2⟩ := eo_exit_near (hyr _ hsb.1) (hyd _ _ hsb) ((hyp _ _).1 hb1) ((hyn _ _).1 hb2) (hypos _ _ hsb)
  obtain ⟨na1, na2⟩ := eo_exit_near (hyr _ hsa.1) (hyd _ _ hsa) ((hyp _ _).1 ha1) ((hyn _ _).1 ha2) (hypos _ _ hsa)
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hyr _ hsa.1)
  -- the first corner of the side at `e b` is in the cone, its second corner isn't
  have ib1 : y vb ∈ cone a b := by
    refine ⟨?_, (hyp _ _).1 hb1⟩
    have h1 : cross (e a) (y vb) = cross (e a) (e b) + cross (e a) (y vb - e b) := by
      rw [← cross_add_right, add_sub_cancel]
    have h2 := abs_le.1 (eo_abs_cross_le (e a) (y vb - e b))
    rw [norm_e, one_mul] at h2
    linarith [h2.1]
  have ib2 : y wb ∉ cone a b := fun h => absurd h.2 (not_lt.2 ((hyn _ _).1 hb2))
  -- the first corner of the side at `e a` isn't in the cone, its second corner is
  have ia1 : y va ∉ cone a b := fun h => by
    have h1 := h.1
    have h2 := (hyp _ _).1 ha1
    rw [cross_swap] at h1
    linarith
  have ia2 : y wa ∈ cone a b := by
    refine ⟨by rw [cross_swap]; linarith [(hyn _ _).1 ha2], ?_⟩
    have h1 : cross (y wa) (e b) = cross (e a) (e b) + cross (y wa - e a) (e b) := by
      rw [← cross_add_left, add_sub_cancel]
    have h2 := abs_le.1 (eo_abs_cross_le (y wa - e a) (e b))
    rw [norm_e, mul_one] at h2
    linarith [h2.1]
  have hne : (vb, wb) ≠ (va, wa) := fun h => by
    have h1 : vb = va := congrArg Prod.fst h
    exact ia1 (h1 ▸ ib1)
  -- telescoping
  have htel : ∑ p ∈ ccwSides X, (ind (cone a b) (y p.2) • y p.2 - ind (cone a b) (y p.1) • y p.1) = 0 := by
    rw [Finset.sum_sub_distrib, sum_fst hX h3 (fun v => ind (cone a b) (y v) • y v),
      sum_snd hX h3 (fun v => ind (cone a b) (y v) • y v), sub_self]
  have hsum : R⁻¹ • ∑ p ∈ ccwSides X, ind (cone a b) (place o R p) • edir p =
      ∑ p ∈ ccwSides X, (ind (cone a b) (place o R p) • (y p.2 - y p.1) -
        (ind (cone a b) (y p.2) • y p.2 - ind (cone a b) (y p.1) • y p.1)) := by
    rw [Finset.sum_sub_distrib, htel, sub_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun p _ => by rw [smul_comm, hed])
  rw [hsum, Finset.sum_eq_add_of_mem (vb, wb) (va, wa) (mem_ccwSides.2 hsb) (mem_ccwSides.2 hsa) hne]
  · show ‖(ind (cone a b) (place o R (vb, wb)) • (y wb - y vb) - (ind (cone a b) (y wb) • y wb - ind (cone a b) (y vb) • y vb)) +
      (ind (cone a b) (place o R (va, wa)) • (y wa - y va) - (ind (cone a b) (y wa) • y wa - ind (cone a b) (y va) • y va)) -
      (e b - e a)‖ ≤ 9 * κ
    rw [eo_ind_mem ib1, eo_ind_not_mem ib2, eo_ind_not_mem ia1, eo_ind_mem ia2, one_smul, one_smul, zero_smul, zero_smul, zero_sub,
      sub_neg_eq_add, sub_zero]
    have n1 := (eo_norm_ind_smul_le (cone a b) (place o R (vb, wb)) (y wb - y vb)).trans (hyd _ _ hsb)
    have n2 := (eo_norm_ind_smul_le (cone a b) (place o R (va, wa)) (y wa - y va)).trans (hyd _ _ hsa)
    generalize ind (cone a b) (place o R (vb, wb)) • (y wb - y vb) = z1 at *
    generalize ind (cone a b) (place o R (va, wa)) • (y wa - y va) = z2 at *
    have : z1 + y vb + (z2 - y wa) - (e b - e a) = z1 + z2 + ((y vb - e b) - (y wa - e a)) := by abel
    rw [this]
    linarith [norm_add_le (z1 + z2) ((y vb - e b) - (y wa - e a)), norm_add_le z1 z2, norm_sub_le (y vb - e b) (y wa - e a)]
  · rintro ⟨v, w⟩ hp ⟨hpb, hpa⟩
    have hs : IsSide X v w := mem_ccwSides.1 hp
    obtain ⟨h1, h2⟩ := eo_ind_const hS (hypos _ _ hs) (hpl (v, w))
      (fun h => hpb (by
        obtain ⟨r1, r2⟩ := eo_exit_unique hX b hs hsb ((hyp _ _).2 h.1) ((hyn _ _).2 h.2) hb1 hb2
        rw [r1, r2]))
      (fun h => hpa (by
        obtain ⟨r1, r2⟩ := eo_exit_unique hX a hs hsa ((hyp _ _).2 h.1) ((hyn _ _).2 h.2) ha1 ha2
        rw [r1, r2]))
    show ind (cone a b) (place o R (v, w)) • (y w - y v) - (ind (cone a b) (y w) • y w - ind (cone a b) (y v) • y v) = 0
    rw [h1, h2, smul_sub, sub_self]

/- ### F -/

/-- The centre is strictly on the left of a short side of F. -/
theorem eo_cross_pos {A : Finset ℝ²} {o : ℝ²} {κ c : ℝ} (hr : RimRound A o κ c) (hκ : κ < 1) {v w : ℝ²} (hs : IsEdgeT A v w)
    (hd : dist v w ≤ c * Metric.diam (A : Set ℝ²)) (hv : v ≠ o) : 0 < cross (v - o) (w - o) := by
  have h1 := hr.dir v w hs hd v (left_mem_segment ℝ v w)
  have hne : v ≠ w := hs.2.2.1
  have hn : 0 < ‖v - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  have hu : ‖‖v - o‖⁻¹ • (v - o)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 : cross (v - o) (w - o) = ‖v - o‖ * (dist v w * cross (‖v - o‖⁻¹ • (v - o)) (sideDir v w)) := by
    rw [← cross_smul_right, dist_smul_sideDir hne, ← cross_smul_left, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    simp only [cross, eo_sub_apply]
    ring
  rw [h2]
  refine mul_pos hn (mul_pos (dist_pos.2 hne) ?_)
  rw [← inner_J_left]
  have h3 := @norm_sub_sq_real _ _ _ (sideDir v w) (J (‖v - o‖⁻¹ • (v - o)))
  rw [norm_J, hu, norm_sideDir hne, real_inner_comm] at h3
  have h4 : ‖sideDir v w - J (‖v - o‖⁻¹ • (v - o))‖ ^ 2 < 1 := by
    have := norm_nonneg (sideDir v w - J (‖v - o‖⁻¹ • (v - o)))
    nlinarith
  linarith

theorem eo_side_mem {A : Finset ℝ²} {v w : ℝ²} (hs : IsSide (diamPoints A) v w) : (v, w) ∈ edgesT A :=
  (ccwSides_diamPoints (A := A)) ▸ (mem_ccwSides (p := (v, w))).2 hs

theorem eo_rim_norm {o v : ℝ²} {R κ : ℝ} (hR : 0 < R) (h1 : (1 - κ) * R ≤ dist v o) (h2 : dist v o ≤ (1 + κ) * R) :
    |‖R⁻¹ • (v - o)‖ - 1| ≤ κ := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm, abs_le]
  have h3 : 1 - κ ≤ R⁻¹ * dist v o := by
    rw [le_inv_mul_iff₀ hR]
    linarith
  have h4 : R⁻¹ * dist v o ≤ 1 + κ := by
    rw [inv_mul_le_iff₀ hR]
    linarith
  constructor <;> linarith

theorem eo_side_pos {A : Finset ℝ²} {o : ℝ²} {R κ c : ℝ} (hR : 0 < R)
    (hD : Metric.diam (A : Set ℝ²) = 2 * R) (hκ1 : κ < 1) (hc : 0 < c) (hr : RimRound A o κ c) {v w : ℝ²}
    (hs : IsEdgeT A v w) (h1 : (1 - κ) * R ≤ dist v o) (h2 : dist v w ≤ c * R) : 0 < cross (v - o) (w - o) := by
  have h3 : dist v w ≤ c * Metric.diam (A : Set ℝ²) := by
    rw [hD]
    linarith [mul_pos hc hR]
  have h4 : v ≠ o := by
    intro h0
    rw [h0, dist_self] at h1
    linarith [mul_pos (sub_pos.2 hκ1) hR]
  exact eo_cross_pos hr hκ1 hs h3 h4

/-- `eo_arc` for the F of one optimum. -/
theorem eo_arc_F {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {o : ℝ²} {R κ c a b : ℝ} (hR : 0 < R)
    (hD : Metric.diam (A : Set ℝ²) = 2 * R) (hκ1 : κ < 1) (hc : 0 < c) (hr : RimRound A o κ c)
    (hco : ∀ v ∈ diamPoints A, (1 - κ) * R ≤ dist v o ∧ dist v o ≤ (1 + κ) * R)
    (hs1 : ∀ p ∈ edgesT A, dist p.1 p.2 ≤ κ * R) (hs2 : ∀ p ∈ edgesT A, dist p.1 p.2 ≤ c * R)
    (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hκ : 4 * κ < cross (e a) (e b)) :
    ‖R⁻¹ • ∑ p ∈ edgesT A, ind (cone a b) (place o R p) • edir p - (e b - e a)‖ ≤ 9 * κ := by
  have hrim : ∀ v ∈ diamPoints A, |‖R⁻¹ • (v - o)‖ - 1| ≤ κ := fun v hv => eo_rim_norm hR (hco v hv).1 (hco v hv).2
  have hpos : ∀ v w, IsSide (diamPoints A) v w → 0 < cross (v - o) (w - o) := fun v w hs =>
    eo_side_pos hR hD hκ1 hc hr (isSide_diamPoints_iff.1 hs) (hco v hs.1).1 (hs2 (v, w) (eo_side_mem hs))
  have hsh : ∀ v w, IsSide (diamPoints A) v w → dist v w ≤ κ * R := fun v w hs => hs1 (v, w) (eo_side_mem hs)
  rw [← ccwSides_diamPoints]
  exact eo_arc (inConvexPosition_diamPoints h) (three_le_diam h hn) hR hpos hrim hsh hab hb hκ

/-- **The sides of F over the arc from a to b.** -/
theorem eo_rimArc (S : LexSeq) (hF : ShortSides S) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) :
    Tendsto (fun k => (S.R k)⁻¹ • ∑ p ∈ edgesT (S.A k), ind (cone a b) (S.pl k p) • edir p) U (nhds (e b - e a)) := by
  have hS := eo_cone_pos hab hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨κ, hκ0, hκ1, hκ2, hκ3⟩ : ∃ κ > 0, κ ≤ ε / 10 ∧ κ ≤ cross (e a) (e b) / 5 ∧ κ ≤ 1 / 2 :=
    ⟨min (min (ε / 10) (cross (e a) (e b) / 5)) (1 / 2), lt_min (lt_min (by linarith) (by linarith)) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨c, hc, hround⟩ := S.round hκ0
  filter_upwards [hround, S.corner hκ0, hF κ hκ0, hF c hc] with k hr hco hs1 hs2
  have h := eo_arc_F (S.lex k) (S.three k) (S.R_pos k) (S.D_eq k) (by linarith) hc hr hco hs1 hs2 hab hb (by linarith)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt h (by linarith)

end E99Hoop.LargeC
