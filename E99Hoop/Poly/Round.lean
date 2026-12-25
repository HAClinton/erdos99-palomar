module

public import E99Hoop.Poly.Angles
public import E99Hoop.Poly.Runs
public import Erdos99Lean.S0a

@[expose] public section

/-!
# The polygon of a bare hoop 4: it is nearly a circle (Lean push HPOLY)

`D` is the diameter of `A`, `R = D / 2`, `D ≥ 400`.
* `RoundAt A o`: the hull of `A` lies in the disk of radius `R + 1.1 √D` round `o` and holds the disk of radius `R - 1.1 √D`.
* `Hoop.exists_roundAt` (**N1**): a bare hoop has such an `o` (the centre of its smallest disk) if that disk is small (`SmallDisk`).
  Every optimum has this: Bonnesen's inequality and the area bound of our Lean; that step is in the file `RoundOpt.lean`.
* `RoundAt.le_inner_normal`, `RoundAt.normal_near`, `RoundAt.angle_normal_le` (**N2**): an outward normal at a point `x` of the hull makes with
  `x - o` an angle of cosine at least `1 - 4.4 / √D`, so of at most `3.3 / D^(1/4)`.
* `Hoop.sharp_sides_le` (**N5** on the hoop): the sides of a run that lie in some run inside it turning by more than `K / R` per side number at
  most `3 (R / K)` times the turning of the whole run.
* `Hoop.round_hoop`: the interface "round hoop" of h4's RESULT.md, section 10, item 2.
`D^(1/4)` is written `√√D`.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

/-- The smallest disk round `A` has radius at most `D/2 + √(2D/√3)`. `Erdos99Lean.IsOptimal.s0a_hull_pos_bon_R` says this of every optimum
with `D > 0` (`E99Hoop.Poly.RoundOpt` puts it in). -/
def SmallDisk (A : Finset ℝ²) : Prop :=
  Erdos99Lean.hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ √(2 * Metric.diam (A : Set ℝ²) / √3)

/-- The hull of `A` is between the disks of radii `D/2 ± 1.1 √D` round `o`. -/
structure RoundAt (A : Finset ℝ²) (o : ℝ²) : Prop where
  outer : ∀ x ∈ convexHull ℝ (A : Set ℝ²), dist x o ≤ Metric.diam (A : Set ℝ²) / 2 + 11 / 10 * √(Metric.diam (A : Set ℝ²))
  inside : Metric.closedBall o (Metric.diam (A : Set ℝ²) / 2 - 11 / 10 * √(Metric.diam (A : Set ℝ²))) ⊆ convexHull ℝ (A : Set ℝ²)

/-- The centre of the smallest disk lies in the hull. -/
theorem hullCentre_mem {A : Finset ℝ²} (hA : A.Nonempty) (hR : 0 < Erdos99Lean.hullRadius A) :
    Erdos99Lean.hullCentre A ∈ convexHull ℝ (A : Set ℝ²) := by
  obtain ⟨-, -, hne, -, -, hball⟩ := Erdos99Lean.hull_facts hA
  set o := Erdos99Lean.hullCentre A
  set r := Erdos99Lean.hullRadius A with hr
  obtain ⟨q, hq, -, hvar⟩ := Erdos99Lean.exists_nearest hA o
  by_contra ho
  have hd : 0 < ‖o - q‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rintro h; rw [h] at ho; exact ho hq))
  have hsub : convexHull ℝ (A : Set ℝ²) ⊆ Metric.closedBall q √(r ^ 2 - ‖o - q‖ ^ 2) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    have h1 := Metric.mem_closedBall.1 (hball hz)
    rw [dist_eq_norm] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [show z - o = (z - q) - (o - q) by abel, norm_sub_sq_real] at h2
    have h3 := hvar z hz
    rw [real_inner_comm] at h3
    linarith
  have h1 : r ≤ √(r ^ 2 - ‖o - q‖ ^ 2) := Erdos99Lean.encRadius_le hne hsub
  have h2 : √(r ^ 2 - ‖o - q‖ ^ 2) < r := by
    rw [Real.sqrt_lt' hR]
    have : 0 < ‖o - q‖ ^ 2 := by positivity
    linarith
  linarith

/-- A closed ball round a point of a closed set, no nearer to the frontier than its radius, lies in the set. -/
theorem closedBall_subset_of_frontier {K : Set ℝ²} (hK : IsClosed K) {o : ℝ²} (ho : o ∈ K) {r : ℝ}
    (h : ∀ z ∈ frontier K, r ≤ dist z o) : Metric.closedBall o r ⊆ K := by
  intro p hp
  by_contra hpK
  have hcon : IsPreconnected (segment ℝ o p) := (convex_segment o p).isPreconnected
  obtain ⟨z, hz, hzf⟩ : ∃ z ∈ segment ℝ o p, z ∈ frontier K := by
    by_contra hno
    push Not at hno
    have hint : ∀ z ∈ segment ℝ o p, z ∈ K → z ∈ interior K := fun z hz hzK => by
      by_contra hzi
      exact hno z hz ⟨subset_closure hzK, hzi⟩
    obtain ⟨z, -, hz1, hz2⟩ := hcon (interior K) Kᶜ isOpen_interior hK.isOpen_compl
      (fun z hz => (em (z ∈ K)).imp (hint z hz) id) ⟨o, left_mem_segment ℝ o p, hint o (left_mem_segment ℝ o p) ho⟩
      ⟨p, right_mem_segment ℝ o p, hpK⟩
    exact hz2 (interior_subset hz1)
  have h1 := h z hzf
  have h2 : z ≠ p := fun h0 => hpK (h0 ▸ hK.frontier_subset hzf)
  have h3 := dist_add_dist_of_mem_segment hz
  have h4 := dist_pos.2 h2
  rw [Metric.mem_closedBall, dist_comm] at hp
  rw [dist_comm] at h1
  linarith

theorem sqrt_facts {D : ℝ} (hD : 400 ≤ D) : 20 ≤ √D ∧ √D ^ 2 = D := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith
  · exact Real.sq_sqrt (by linarith)

theorem bonnesen_number {D : ℝ} (hD : 400 ≤ D) : √(2 * D / √3) + 1 / 2 ≤ 11 / 10 * √D := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  have h3 : (1.7307 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : √(2 * D / √3) ≤ 1.075 * √D := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, h2, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α : ℤ → ℝ}

/-- **N1.** A bare hoop of diameter `D ≥ 400` with a small enough smallest disk is round up to `1.1 √D`. -/
theorem Hoop.exists_roundAt (h : Hoop A k v) (hA : SmallDisk A) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) :
    ∃ o, RoundAt A o := by
  have hne : A.Nonempty := ⟨v 0, h.mem 0⟩
  obtain ⟨hK, -, -, -, hsub, hball⟩ := Erdos99Lean.hull_facts hne
  have h1 : Erdos99Lean.hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ √(2 * Metric.diam (A : Set ℝ²) / √3) := hA
  have h2 := bonnesen_number hD
  have h3 := Erdos99Lean.hullRadius_ge hne
  have ho := hullCentre_mem hne (by linarith)
  set o := Erdos99Lean.hullCentre A
  set D := Metric.diam (A : Set ℝ²)
  have hout : ∀ x ∈ convexHull ℝ (A : Set ℝ²), dist x o ≤ Erdos99Lean.hullRadius A := fun x hx => Metric.mem_closedBall.1 (hball hx)
  have hcor : ∀ i, D - Erdos99Lean.hullRadius A ≤ dist (v i) o := by
    intro i
    obtain ⟨p, hp, hd⟩ := h.partner i
    have h4 := dist_triangle_right (v i) p o
    have h5 := hout p (hsub (Finset.mem_coe.2 hp))
    linarith
  refine ⟨o, fun x hx => (hout x hx).trans (by linarith), ?_⟩
  apply closedBall_subset_of_frontier hK.isClosed ho
  intro z hz
  obtain ⟨i, hi⟩ := h.frontier_hull hz
  have h4 := dist_add_dist_of_mem_segment hi
  rw [h.side i] at h4
  have h5 := hcor i
  have h6 := hcor (i + 1)
  have h7 := dist_triangle (v i) z o
  have h8 := dist_triangle_left (v (i + 1)) o z
  rcases le_total (dist (v i) z) (1 / 2) with h9 | h9 <;> linarith

namespace RoundAt

variable {o : ℝ²}

/-- **N2**, the inner product: an outward normal `ν` at the point `x` of the hull. -/
theorem le_inner_normal (h : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) {x ν : ℝ²} (hν : ‖ν‖ = 1)
    (hx : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - x) ν ≤ 0) :
    Metric.diam (A : Set ℝ²) / 2 - 11 / 10 * √(Metric.diam (A : Set ℝ²)) ≤ inner ℝ (x - o) ν := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  set D := Metric.diam (A : Set ℝ²)
  set r := D / 2 - 11 / 10 * √D with hr
  have hr0 : 0 ≤ r := by nlinarith
  have h3 := hx (o + r • ν) (h.inside (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]))
  rw [show o + r • ν - x = r • ν - (x - o) by abel, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν] at h3
  linarith

/-- The least angle with a given cosine: the numbers of N2. -/
theorem angle_small {D ξ : ℝ} (hD : 400 ≤ D) (hξ : |ξ| ≤ π)
    (hc : D / 2 - 11 / 10 * √D ≤ (D / 2 + 11 / 10 * √D) * Real.cos ξ) : |ξ| ≤ 33 / 10 / √√D := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  set s := √D
  have hs : 0 < s := by linarith
  -- in terms of `s`: `s - 2.2 ≤ (s + 2.2) cos ξ`
  have h3 : s - 11 / 5 ≤ (s + 11 / 5) * Real.cos ξ := by
    rw [← h2] at hc
    have : s * (s - 11 / 5) ≤ s * ((s + 11 / 5) * Real.cos ξ) := by linarith
    exact le_of_mul_le_mul_left this hs
  have hpi := Real.pi_pos
  have hpi2 : π ^ 2 ≤ 9.87 := by nlinarith [Real.pi_lt_d4]
  have h5 : Real.cos ξ ≤ 1 - 2 / π ^ 2 * ξ ^ 2 := Real.cos_le_one_sub_mul_cos_sq hξ
  have h6 : ξ ^ 2 ≤ 1 := by
    have h7 : 2 / 9.87 * ξ ^ 2 ≤ 2 / π ^ 2 * ξ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg ξ)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi2
    have h8 : Real.cos ξ ≤ 1 - 2 / 9.87 * ξ ^ 2 := by linarith
    have h9 : (s + 11 / 5) * (2 / 9.87 * ξ ^ 2) ≤ 22 / 5 := by nlinarith
    have h10 : (22.2 : ℝ) * (2 / 9.87 * ξ ^ 2) ≤ (s + 11 / 5) * (2 / 9.87 * ξ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have h7 : |ξ| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact h6
  have h8 := (abs_le.1 (Real.cos_bound h7)).2
  rw [show |ξ| ^ 4 = ξ ^ 2 * ξ ^ 2 by rw [← sq_abs ξ]; ring] at h8
  have h9 : ξ ^ 2 * (43 / 96) ≤ 22 / 5 / s := by
    have h10 : Real.cos ξ ≤ 1 - ξ ^ 2 * (43 / 96) := by nlinarith [sq_nonneg ξ]
    rw [le_div_iff₀ hs]
    nlinarith [sq_nonneg ξ]
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  rw [sq_abs, div_pow, Real.sq_sqrt hs.le]
  have h10 : (33 / 10 : ℝ) ^ 2 / s = 22 / 5 / s * (99 / 40) := by ring
  rw [h10]
  have : 0 ≤ 22 / 5 / s := by positivity
  linarith

/-- **N2** with directions: at a point `x` of the hull with the outward normal `e a`, `x - o` has a direction `φ` within `3.3 / D^(1/4)`
of `a`. -/
theorem normal_near (h : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) {x : ℝ²} (hxK : x ∈ convexHull ℝ (A : Set ℝ²)) {a : ℝ}
    (hx : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - x) (e a) ≤ 0) :
    ∃ φ, |φ - a| ≤ 33 / 10 / √√(Metric.diam (A : Set ℝ²)) ∧ x - o = ‖x - o‖ • e φ := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  have h3 := h.le_inner_normal hD (norm_e a) hx
  have h4 := h.outer x hxK
  rw [dist_eq_norm] at h4
  have h5 : 0 < ‖x - o‖ := by
    have h6 := real_inner_le_norm (x - o) (e a)
    rw [norm_e, mul_one] at h6
    nlinarith
  have hu : ‖‖x - o‖⁻¹ • (x - o)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h5.ne']
  obtain ⟨φ, h6, h7, h8⟩ := exists_e_eq_Ico hu (a - π)
  have h9 : x - o = ‖x - o‖ • e φ := by rw [← h8, smul_smul, mul_inv_cancel₀ h5.ne', one_smul]
  refine ⟨φ, ?_, h9⟩
  apply angle_small hD (by rw [abs_le]; constructor <;> linarith)
  rw [h9, real_inner_smul_left, inner_e_e] at h3
  have hcos : 0 < Real.cos (φ - a) := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos h5.le (not_lt.1 hneg)
    nlinarith
  exact h3.trans (mul_le_mul_of_nonneg_right h4 hcos.le)

/-- **N2** with Mathlib's angle. -/
theorem angle_normal_le (h : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) {x ν : ℝ²} (hxK : x ∈ convexHull ℝ (A : Set ℝ²))
    (hν : ‖ν‖ = 1) (hx : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - x) ν ≤ 0) :
    InnerProductGeometry.angle (x - o) ν ≤ 33 / 10 / √√(Metric.diam (A : Set ℝ²)) := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  have h3 := h.le_inner_normal hD hν hx
  have h4 := h.outer x hxK
  rw [dist_eq_norm] at h4
  have h5 := InnerProductGeometry.angle_nonneg (x - o) ν
  have h6 := InnerProductGeometry.angle_le_pi (x - o) ν
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hν, mul_one] at h3
  have hcos : 0 < Real.cos (InnerProductGeometry.angle (x - o) ν) := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (norm_nonneg (x - o))
    nlinarith
  have h7 := angle_small hD (by rwa [abs_of_nonneg h5]) (h3.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h4 hcos.le))
  rwa [abs_of_nonneg h5] at h7

/-- **N2** as a ratio. -/
theorem ratio_normal (h : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) {x ν : ℝ²} (hxK : x ∈ convexHull ℝ (A : Set ℝ²))
    (hν : ‖ν‖ = 1) (hx : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - x) ν ≤ 0) :
    (1 - 22 / 5 / √(Metric.diam (A : Set ℝ²))) * ‖x - o‖ ≤ inner ℝ ν (x - o) := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  have h3 := h.le_inner_normal hD hν hx
  have h4 := h.outer x hxK
  rw [dist_eq_norm] at h4
  rw [real_inner_comm]
  refine le_trans ?_ h3
  set s := √(Metric.diam (A : Set ℝ²))
  have hs : 0 < s := by linarith
  have h5 : 0 ≤ 1 - 22 / 5 / s := by
    rw [sub_nonneg, div_le_one hs]
    linarith
  refine (mul_le_mul_of_nonneg_left h4 h5).trans ?_
  rw [← h2]
  have h6 : (1 - 22 / 5 / s) * (s ^ 2 / 2 + 11 / 10 * s) = s ^ 2 / 2 - 11 / 10 * s - 121 / 25 := by
    field_simp
    ring
  rw [h6]
  linarith

/-- A boundary point is no nearer to `o` than `D/2 - 1.1 √D`. -/
theorem le_dist_frontier (h : RoundAt A o) {x : ℝ²} (hx : x ∈ frontier (convexHull ℝ (A : Set ℝ²))) :
    Metric.diam (A : Set ℝ²) / 2 - 11 / 10 * √(Metric.diam (A : Set ℝ²)) ≤ dist x o := by
  by_contra hlt
  exact hx.2 (interior_maximal (Metric.ball_subset_closedBall.trans h.inside) Metric.isOpen_ball (Metric.mem_ball.2 (not_le.1 hlt)))

end RoundAt

/-- The outward normal of side `i` is an outward normal at each of its points. -/
theorem Hoop.normal_side (h : Hoop A k v) {i : ZMod k} {x : ℝ²} (hx : x ∈ segment ℝ (v i) (v (i + 1))) :
    ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - x) (-J (v (i + 1) - v i)) ≤ 0 := by
  intro y hy
  have h1 := h.hull_left i hy
  have h2 : cross (v (i + 1) - v i) (x - v i) = 0 := by
    obtain ⟨s, t, _, _, hst, rfl⟩ := hx
    have h3 := ori_comb2 (v i) (v (i + 1)) (v i) (v (i + 1)) hst
    rw [ori_left, ori_right, mul_zero, mul_zero, add_zero] at h3
    exact h3
  rw [inner_neg_right, real_inner_comm, inner_J_left, show y - x = (y - v i) + (-1 : ℝ) • (x - v i) by module, cross_add_right,
    cross_smul_right, h2]
  linarith

theorem neg_J_e (a : ℝ) : -J (e a) = e (a - π / 2) := by
  apply ext2 <;> simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]

/-- **Round hoop** (the interface for Sections 2, 5, 6). -/
theorem Hoop.round_hoop (h : Hoop A k v) (hA : SmallDisk A) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) :
    ∃ o, RoundAt A o ∧
      (∀ i, |dist (v i) o - Metric.diam (A : Set ℝ²) / 2| ≤ 11 / 10 * √(Metric.diam (A : Set ℝ²))) ∧
      ∀ i, (1 - 22 / 5 / √(Metric.diam (A : Set ℝ²))) * ‖midpoint ℝ (v i) (v (i + 1)) - o‖ ≤
        inner ℝ (-J (v (i + 1) - v i)) (midpoint ℝ (v i) (v (i + 1)) - o) := by
  obtain ⟨o, ho⟩ := h.exists_roundAt hA hD
  refine ⟨o, ho, fun i => ?_, fun i => ?_⟩
  · have h1 := ho.outer (v i) (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem i)))
    have h2 := ho.le_dist_frontier (h.segment_subset_frontier i (left_mem_segment ℝ _ _))
    rw [abs_le]
    constructor <;> linarith
  · have hm := midpoint_mem_segment (𝕜 := ℝ) (v i) (v (i + 1))
    refine ho.ratio_normal hD ?_ (by rw [norm_neg, norm_J, h.norm_dir]) (h.normal_side hm)
    exact (convex_convexHull ℝ (A : Set ℝ²)).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem i)))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem (i + 1)))) hm

/-- **N5 on the hoop.** `R = D / 2`, `K > 0`. -/
theorem Hoop.sharp_sides_le (h : Hoop A k v) (hα : IsAngles k v α) {K : ℝ} (hK : 0 < K) {a b : ℤ} (hab : a ≤ b) :
    ((sharpSides α (K / (Metric.diam (A : Set ℝ²) / 2)) a b).card : ℝ) ≤
      3 * (Metric.diam (A : Set ℝ²) / 2 / K) * (α b - α a) := by
  have hR : 0 < Metric.diam (A : Set ℝ²) / 2 := by linarith [h.one_le_diam]
  set R := Metric.diam (A : Set ℝ²) / 2
  have h1 := card_sharp_le hα.strictMono.monotone (div_pos hK hR).le hab
  have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hR hK).le
  rw [← mul_assoc, div_mul_div_cancel₀ hK.ne', div_self hR.ne', one_mul] at h2
  linarith

end E99Hoop
