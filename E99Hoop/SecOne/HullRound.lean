module

public import Erdos99Lean.LBon4Main
public import Erdos99Lean.PolyPerimeter
public import Erdos99Lean.DiamBounds
public import E99Hoop.SecOne.Round
public import E99Hoop.SecOne.CellFace

@[expose] public section

/-!
# E99Hoop, Section 1: the hull of a large optimum is nearly round (Lean push HSECA, helper KROUND)

The text's Lemma 1.12 (K/R tends to the unit disk) and Lemma 1.17 (a), with explicit rates and no compactness.
`D = diam A`; the centre is `Erdos99Lean.hullCentre A`, the centre of the smallest disk that holds `conv A`.
Parts 1 to 3 need only `IsOptimal n A`; a lex-minimal optimum is one.

* `dist_centre_le`: every point of an optimum is within `D/2 + (2D/√3)^(1/2)` of the centre (Bonnesen's inequality).
* `nearRound_of_optimal`: if `δ ≤ 1/200` and `δ³ D ≥ 750`, the hull of A lies between the disks of radii `D/2 ∓ δD`;
  `nearRound_rpow`: so with the error `10 D^(2/3)` once `D ≥ 8·10⁹`.
* `norm_partner_le`: if `κ⁴ D ≥ 100`, the two ends of a diametral pair are opposite up to `κD`;
  `corner_dist`: each of them is at distance `(1/2 ∓ κ)D` from the centre.
* `side_dir_le`: at each point x of a side of F of length at most `κD`, the side has the direction of the circle about the
  centre at x, counterclockwise, up to `9κ`.
* `round_of_optimal`: these for one `κ` and one centre, if `κ⁴ D ≥ 750`. `exists_round`: the same in the form
  `for every ε there is an N`, with `c(ε) = ε/9`.
* `sum_sides_le`, `card_long_sides_le`: the sides of F have total length at most `πD`; at most `π/ε` are longer than `εD`.
* `card_sides_ball_le`: at most `2πs + 1` sides of a convex polygon with 1-separated corners start in a disk of radius s.
* `exists_diam_ge`: D tends to infinity.

Credit: the support bound from below (`Erdos99.exists_support_ge_sharp`) is the Factory's; the proof of
`card_corners_ball_le` follows its `card_hullVertices_ball_le` (`Reduction/Core04.lean`, Apache-2.0).
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsOptimal IsLexMinimalOptimum diamPoints hullCentre
  hullRadius)

namespace E99Hoop.SecOne

/- ### The outer disk -/

theorem bonnesenRHull_holds : Erdos99Lean.BonnesenRHull :=
  Erdos99Lean.bonnesenRHull_of_solid (Erdos99Lean.bonnesenRSolid_of_supportArea
    (Erdos99Lean.supportAreaBound_of_interior Erdos99Lean.supportAreaInterior_holds))

/-- Every point of an optimum is within `D/2 + (2D/√3)^(1/2)` of the centre. -/
theorem dist_centre_le {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set ℝ²))
    {x : ℝ²} (hx : x ∈ A) :
    dist x (hullCentre A) ≤ Metric.diam (A : Set ℝ²) / 2 + Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  obtain ⟨-, -, -, -, hsub, hball⟩ := Erdos99Lean.hull_facts (Erdos99Lean.nonempty_of_diam_pos hD)
  have h1 := Metric.mem_closedBall.1 (hball (hsub (Finset.mem_coe.2 hx)))
  have h2 := hA.s0a_hull_pos_bon_R bonnesenRHull_holds hD
  linarith

theorem two_div_sqrt_three_le {D : ℝ} (hD : 0 ≤ D) : 2 * D / Real.sqrt 3 ≤ 6 / 5 * D := by
  have hs : (5 : ℝ) / 3 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/- ### The inner disk -/

/-- A finite set with a point at height at least `r` in every direction about `o` has the disk of radius `r` in its hull. -/
theorem closedBall_subset_of_support {A : Finset ℝ²} {o : ℝ²} {r : ℝ}
    (h : ∀ ν : ℝ², ‖ν‖ = 1 → ∃ x ∈ A, r ≤ inner ℝ (x - o) ν) :
    Metric.closedBall o r ⊆ convexHull ℝ (A : Set ℝ²) := by
  intro p hp
  by_contra hcon
  have hcl : IsClosed (convexHull ℝ (A : Set ℝ²)) := (A.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hcon
  set m : ℝ² := (InnerProductSpace.toDual ℝ ℝ²).symm f with hm
  have hfm : ∀ y : ℝ², f y = inner ℝ y m := by
    intro y
    rw [real_inner_comm, hm, InnerProductSpace.toDual_symm_apply]
  have hr : ‖p - o‖ ≤ r := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.1 hp
  have hm0 : m ≠ 0 := by
    intro h0
    obtain ⟨x, hx, -⟩ := h (e 0) (norm_e 0)
    have h1 := hf x (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
    rw [hfm, h0, inner_zero_right] at h1
    rw [hfm, h0, inner_zero_right] at hu
    linarith
  have hn : 0 < ‖m‖ := norm_pos_iff.2 hm0
  obtain ⟨x, hx, hxr⟩ := h (‖m‖⁻¹ • m) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ hn] at hxr
  have h1 := hf x (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
  have h2 := real_inner_le_norm (p - o) m
  have h3 : ‖p - o‖ * ‖m‖ ≤ r * ‖m‖ := mul_le_mul_of_nonneg_right hr hn.le
  rw [hfm] at h1 hu
  rw [inner_sub_left] at hxr h2
  linarith

/-- A set with points at positive height in every direction isn't on a line. -/
theorem not_collinear_of_support {A : Finset ℝ²} {o : ℝ²} {r : ℝ} (hr : 0 < r)
    (h : ∀ ν : ℝ², ‖ν‖ = 1 → ∃ x ∈ A, r ≤ inner ℝ (x - o) ν) : ¬ Collinear ℝ (A : Set ℝ²) := by
  intro hc
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) (A : Set ℝ²)).1 hc
  obtain ⟨ν, hν, hvν⟩ : ∃ ν : ℝ², ‖ν‖ = 1 ∧ inner ℝ v ν = 0 := by
    by_cases h0 : v = 0
    · exact ⟨e 0, norm_e 0, by rw [h0, inner_zero_left]⟩
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖v‖⁻¹ • J v, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, norm_J, inv_mul_cancel₀ hn]
      · rw [real_inner_smul_right, inner_eq, J_zero_coord, J_one_coord]
        ring
  have hconst : ∀ x ∈ A, inner ℝ (x - o) ν = inner ℝ (p - o) ν := by
    intro x hx
    obtain ⟨t, ht⟩ := hv x (Finset.mem_coe.2 hx)
    have : x - o = t • v + (p - o) := by
      rw [ht, vadd_eq_add]
      abel
    rw [this, inner_add_left, real_inner_smul_left, hvν, mul_zero, zero_add]
  obtain ⟨x, hx, h1⟩ := h ν hν
  obtain ⟨y, hy, h2⟩ := h (-ν) (by rw [norm_neg, hν])
  rw [hconst x hx] at h1
  rw [inner_neg_right, hconst y hy] at h2
  linarith

/-- **Support from below:** an optimum with `δ³ D ≥ 750` reaches the height `D/2 - δD` in every direction. -/
theorem support_ge {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hD : 750 ≤ δ ^ 3 * Metric.diam (A : Set ℝ²)) {ν : ℝ²} (hν : ‖ν‖ = 1) :
    ∃ x ∈ A, Metric.diam (A : Set ℝ²) / 2 - δ * Metric.diam (A : Set ℝ²) ≤ inner ℝ (x - hullCentre A) ν := by
  set D := Metric.diam (A : Set ℝ²) with hDdef
  have hδ3 : 0 < δ ^ 3 := by positivity
  have hD0 : 0 < D := by
    by_contra hc
    push Not at hc
    nlinarith
  have hδ31 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
  have hD1 : 750 ≤ D := by nlinarith
  have hs : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
  have hs0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ0
  set η := δ * Real.sqrt δ / 25 with hη
  have hη0 : 0 < η := by positivity
  have hη2 : (η * D) ^ 2 = δ ^ 3 * D * D / 625 := by
    rw [hη]
    linear_combination (δ ^ 2 * D ^ 2 / 625) * hs
  have hη3 : 6 / 5 * D ≤ (η * D) ^ 2 := by
    rw [hη2]
    nlinarith
  have hηD : 1 ≤ η * D := by
    by_contra hc
    push Not at hc
    have h0 : 0 < η * D := by positivity
    nlinarith
  have hM : Real.sqrt (2 * D / Real.sqrt 3) ≤ η * D :=
    Real.sqrt_le_iff.2 ⟨by positivity, (two_div_sqrt_three_le hD0.le).trans hη3⟩
  have hlat : Real.pi * D ^ 2 / 4 ≤ A.card * (Real.sqrt 3 / 2) + 0 := by
    have h1 := pow_le_pow_left₀ hD0.le hA.diam_le_sharp 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ Real.pi_pos] at h1
    rw [hA.1]
    linarith
  exact Erdos99.exists_support_ge_sharp (X := A) (fun p hp q hq hpq => hA.2.1.1 p hp q hq hpq) hν hD0 hδ0 hδ1
    (le_of_eq hη) hηD (by positivity) hlat
    (fun x hx => (dist_centre_le hA hD0 hx).trans (by linarith))

/-- The corners of the hull of any finite set are in convex position. -/
theorem inConvexPosition_hullVertices (A : Finset ℝ²) : InConvexPosition (Erdos99.hullVertices A) := by
  intro x hx
  rw [Erdos99.convexHull_hullVertices]
  exact Erdos99.extreme_of_mem_hullVertices hx

/-- **Lemma 1.12, the shape, with a rate:** the hull of an optimum with `δ³ D ≥ 750` lies between the disks of radii
`D/2 - δD` and `D/2 + δD` about the centre. -/
theorem nearRound_of_optimal {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 200)
    (hD : 750 ≤ δ ^ 3 * Metric.diam (A : Set ℝ²)) :
    NearRound (Erdos99.hullVertices A) (hullCentre A) (Metric.diam (A : Set ℝ²) / 2)
      (δ * Metric.diam (A : Set ℝ²)) := by
  have hsup := fun (ν : ℝ²) (hν : ‖ν‖ = 1) => support_ge hA hδ0 (by linarith) hD hν
  set D := Metric.diam (A : Set ℝ²) with hDdef
  have hδ3 : 0 < δ ^ 3 := by positivity
  have hD0 : 0 < D := by
    by_contra hc
    push Not at hc
    nlinarith
  have hr : 0 < D / 2 - δ * D := by nlinarith
  refine ⟨inConvexPosition_hullVertices A, Erdos99.three_le_card_hullVertices (not_collinear_of_support hr hsup),
    by positivity, by nlinarith, by positivity, ?_, ?_⟩
  · rw [Erdos99.convexHull_hullVertices]
    exact closedBall_subset_of_support hsup
  · intro x hx
    refine (dist_centre_le hA hD0 (Erdos99.mem_of_mem_hullVertices hx)).trans ?_
    have hM : Real.sqrt (2 * D / Real.sqrt 3) ≤ δ * D := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (two_div_sqrt_three_le hD0.le).trans ?_⟩
      have h1 : δ ^ 3 * D ≤ δ ^ 2 * D := by
        have : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
        exact mul_le_mul_of_nonneg_right this hD0.le
      nlinarith
    linarith

/-- `NearRound` with a larger error. -/
theorem NearRound.mono {X : Finset ℝ²} {o : ℝ²} {R δ δ' : ℝ} (h : NearRound X o R δ) (h1 : δ ≤ δ') (h2 : 100 * δ' ≤ R) :
    NearRound X o R δ' :=
  ⟨h.conv, h.three, h.nonneg.trans h1, h2, h.pos,
    (Metric.closedBall_subset_closedBall (by linarith)).trans h.inner, fun x hx => (h.outer x hx).trans (by linarith)⟩

/-- The same with the explicit error `10 D^(2/3)`. -/
theorem nearRound_rpow {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) (hD : 8 * 10 ^ 9 ≤ Metric.diam (A : Set ℝ²)) :
    NearRound (Erdos99.hullVertices A) (hullCentre A) (Metric.diam (A : Set ℝ²) / 2)
      (10 * Metric.diam (A : Set ℝ²) ^ ((2 : ℝ) / 3)) := by
  set D := Metric.diam (A : Set ℝ²) with hDdef
  have hD0 : 0 < D := by linarith
  set t := D ^ ((1 : ℝ) / 3) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hD0 _
  have ht3 : t ^ 3 = D := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    norm_num
  have ht2 : D ^ ((2 : ℝ) / 3) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    norm_num
  have h2000 : 2000 ≤ t := by
    by_contra hc
    push Not at hc
    have : t ^ 3 < 2000 ^ 3 := pow_lt_pow_left₀ hc ht0.le (by norm_num)
    rw [ht3] at this
    linarith
  have h := nearRound_of_optimal hA (δ := 10 / t) (by positivity)
    (by rw [div_le_div_iff₀ ht0 (by norm_num)]; linarith)
    (by
      rw [← hDdef, ← ht3]
      have : (10 / t) ^ 3 * t ^ 3 = 1000 := by
        field_simp
        norm_num
      rw [this]
      norm_num)
  have e : 10 / t * D = 10 * D ^ ((2 : ℝ) / 3) := by
    rw [ht2, ← ht3]
    field_simp
  rw [← hDdef, e] at h
  exact h

/- ### Diametral pairs -/

/-- The two ends of a diametral pair are opposite about the centre up to `κD`, if `κ⁴ D ≥ 100`. -/
theorem norm_partner_le {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hD : 100 ≤ κ ^ 4 * Metric.diam (A : Set ℝ²)) {v w : ℝ²} (hv : v ∈ A) (hw : w ∈ A)
    (hvw : dist v w = Metric.diam (A : Set ℝ²)) :
    ‖(v - hullCentre A) + (w - hullCentre A)‖ ≤ κ * Metric.diam (A : Set ℝ²) := by
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hD0 : 0 < Metric.diam (A : Set ℝ²) := by
    by_contra hc
    push Not at hc
    nlinarith
  have h1 := dist_centre_le hA hD0 hv
  have h2 := dist_centre_le hA hD0 hw
  set D := Metric.diam (A : Set ℝ²) with hDdef
  set o := hullCentre A
  set M := Real.sqrt (2 * D / Real.sqrt 3) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 ≤ 6 / 5 * D := by
    rw [hM, Real.sq_sqrt (by positivity)]
    exact two_div_sqrt_three_le hD0.le
  have hκ2 : κ ^ 4 ≤ κ ^ 2 := pow_le_pow_of_le_one hκ0.le hκ1 (by norm_num)
  have hκD : 100 ≤ κ ^ 2 * D := hD.trans (mul_le_mul_of_nonneg_right hκ2 hD0.le)
  -- `M` is at most `κ² D / 9`
  have hM9 : 9 * M ≤ κ ^ 2 * D := by
    have h3 : (9 * M) ^ 2 ≤ (κ ^ 2 * D) ^ 2 := by
      have e : (κ ^ 2 * D) ^ 2 = κ ^ 4 * D * D := by ring
      rw [e]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h3
  rw [dist_eq_norm] at h1 h2 hvw
  have hpar := parallelogram_law_with_norm ℝ (v - o) (w - o)
  have e : v - o - (w - o) = v - w := by abel
  rw [e, hvw] at hpar
  have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h3 : ‖(v - o) + (w - o)‖ ^ 2 ≤ (κ * D) ^ 2 := by
    have h4 : M * D * 9 ≤ κ ^ 2 * D * D := by nlinarith
    have h5 : 100 * D ≤ κ ^ 2 * D * D := mul_le_mul_of_nonneg_right hκD hD0.le
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

/-- Each end of a diametral pair is at distance `(1/2 ∓ κ)D` from the centre. -/
theorem corner_dist {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hD : 100 ≤ κ ^ 4 * Metric.diam (A : Set ℝ²)) {v : ℝ²} (hv : v ∈ diamPoints A) :
    (1 / 2 - κ) * Metric.diam (A : Set ℝ²) ≤ dist v (hullCentre A) ∧
      dist v (hullCentre A) ≤ (1 / 2 + κ) * Metric.diam (A : Set ℝ²) := by
  obtain ⟨hvA, w, hw, hvw⟩ := Finset.mem_filter.1 hv
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hD0 : 0 < Metric.diam (A : Set ℝ²) := by
    by_contra hc
    push Not at hc
    nlinarith
  have h1 := dist_centre_le hA hD0 hvA
  have h2 := dist_centre_le hA hD0 hw
  have h3 := dist_triangle_right v w (hullCentre A)
  set D := Metric.diam (A : Set ℝ²) with hDdef
  have hκ2 : κ ^ 4 ≤ κ ^ 2 := pow_le_pow_of_le_one hκ0.le hκ1 (by norm_num)
  have hκD : 100 ≤ κ ^ 2 * D := hD.trans (mul_le_mul_of_nonneg_right hκ2 hD0.le)
  have hM : Real.sqrt (2 * D / Real.sqrt 3) ≤ κ * D :=
    Real.sqrt_le_iff.2 ⟨by positivity, (two_div_sqrt_three_le hD0.le).trans (by nlinarith)⟩
  constructor <;> linarith

/- ### The direction of a side -/

/-- A unit vector nearly orthogonal to `p`, on its left side, is near `J` of the direction of `p`. -/
theorem norm_sub_J_le {p u : ℝ²} {τ : ℝ} (hu : ‖u‖ = 1) (hp : 0 < ‖p‖) (hτ : 0 ≤ τ)
    (h1 : |inner ℝ p u| ≤ τ * ‖p‖) (h2 : 0 ≤ cross p u) : ‖u - J (‖p‖⁻¹ • p)‖ ≤ 3 / 2 * τ := by
  set q := ‖p‖⁻¹ • p with hq
  have hqn : ‖q‖ = 1 := by rw [hq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  have h3 : (inner ℝ q u) ^ 2 ≤ τ ^ 2 := by
    rw [hq, real_inner_smul_left, ← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_eq_div]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).2 h1) 2
  have h4 : 0 ≤ cross q u := by
    rw [hq, cross_smul_left]
    positivity
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  have hq2 : q 0 ^ 2 + q 1 ^ 2 = 1 := by rw [← norm_sq_eq, hqn, one_pow]
  have h5 : cross q u ^ 2 + (inner ℝ q u) ^ 2 = 1 := by
    rw [inner_eq, cross]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * hq2 + hu2
  have h6 : ‖u - J q‖ ^ 2 = 2 - 2 * cross q u := by
    rw [norm_sq_eq, cross]
    simp only [PiLp.sub_apply, J_zero_coord, J_one_coord]
    linear_combination hu2 + hq2
  have h7 : cross q u ≤ 1 := by nlinarith [sq_nonneg (inner ℝ q u)]
  have h8 : ‖u - J q‖ ^ 2 ≤ (3 / 2 * τ) ^ 2 := by
    rw [h6]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h8

/-- The points of an optimum lie within D of the partner `w'` of `w`: `w - w'` has inner product `≥ 0` with `w - v`. -/
theorem inner_partner_nonneg {A : Finset ℝ²} {v w w' : ℝ²} (hv : v ∈ A) (hw' : w' ∈ A)
    (hd : dist w w' = Metric.diam (A : Set ℝ²)) : 0 ≤ inner ℝ (w - w') (w - v) := by
  have h1 : dist v w' ≤ dist w w' := by
    rw [hd]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.2 hv) (Finset.mem_coe.2 hw')
  rw [dist_eq_norm, dist_eq_norm] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_sq_eq, norm_sq_eq] at h2
  rw [inner_eq]
  simp only [PiLp.sub_apply] at h2 ⊢
  nlinarith [sq_nonneg (w 0 - v 0), sq_nonneg (w 1 - v 1)]

/-- **Lemma 1.17 (a), the direction of a side:** if the ends of diametral pairs are opposite about `o` up to `κD` and at
distance at least `(1/2 - κ)D` from o, a side of F of length at most `κD` has at each of its points x the direction of the
circle about o, counterclockwise, up to `9κ`. -/
theorem side_dir_le {A : Finset ℝ²} {o : ℝ²} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 8)
    (hD : 0 < Metric.diam (A : Set ℝ²))
    (hopp : ∀ v ∈ A, ∀ w ∈ A, dist v w = Metric.diam (A : Set ℝ²) →
      ‖(v - o) + (w - o)‖ ≤ κ * Metric.diam (A : Set ℝ²))
    (hfar : ∀ v ∈ diamPoints A, (1 / 2 - κ) * Metric.diam (A : Set ℝ²) ≤ dist v o)
    {v w x : ℝ²} (hs : IsSide (diamPoints A) v w) (hvw : dist v w ≤ κ * Metric.diam (A : Set ℝ²))
    (hx : x ∈ segment ℝ v w) : ‖sideDir v w - J (‖x - o‖⁻¹ • (x - o))‖ ≤ 9 * κ := by
  set D := Metric.diam (A : Set ℝ²) with hDdef
  obtain ⟨hvA, v', hv', hvd⟩ := Finset.mem_filter.1 hs.1
  obtain ⟨hwA, w', hw', hwd⟩ := Finset.mem_filter.1 hs.2.1
  have hv'F : v' ∈ diamPoints A := Finset.mem_filter.2 ⟨hv', v, hvA, by rw [dist_comm]; exact hvd⟩
  set u := sideDir v w with hu
  have hu1 : ‖u‖ = 1 := norm_sideDir hs.2.2.1
  have hl : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hlu : w - v = dist v w • u := (dist_smul_sideDir hs.2.2.1).symm
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, v + t • (w - v) = x := by
    rw [segment_eq_image'] at hx
    exact hx
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu1, one_pow]
  -- the two ends
  have hv1 : inner ℝ (v - o) u ≤ κ * D / 2 := by
    have h1 := inner_partner_nonneg (v := w) hwA hv' hvd
    have e1 : v - w = (-dist v w) • u := by rw [neg_smul, ← hlu, neg_sub]
    rw [e1, real_inner_smul_right] at h1
    have h2 : inner ℝ (v - v') u ≤ 0 := by nlinarith
    have e2 : v - v' = (2 : ℝ) • (v - o) - ((v - o) + (v' - o)) := by
      rw [two_smul]
      abel
    rw [e2, inner_sub_left, real_inner_smul_left] at h2
    have h3 := real_inner_le_norm ((v - o) + (v' - o)) u
    rw [hu1, mul_one] at h3
    linarith [hopp v hvA v' hv' hvd]
  have hw1 : -(κ * D / 2) ≤ inner ℝ (w - o) u := by
    have h1 := inner_partner_nonneg (v := v) hvA hw' hwd
    rw [hlu, real_inner_smul_right] at h1
    have h2 : 0 ≤ inner ℝ (w - w') u := by
      by_contra hc
      push Not at hc
      nlinarith
    have e2 : w - w' = (2 : ℝ) • (w - o) - ((w - o) + (w' - o)) := by
      rw [two_smul]
      abel
    rw [e2, inner_sub_left, real_inner_smul_left] at h2
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm ((w - o) + (w' - o)) u)
    rw [hu1, mul_one] at h3
    linarith [hopp w hwA w' hw' hwd]
  have hwv : inner ℝ (w - o) u = inner ℝ (v - o) u + dist v w := by
    have e : w - o = (v - o) + dist v w • u := by
      rw [← hlu]
      abel
    rw [e, inner_add_left, real_inner_smul_left, huu, mul_one]
  have hxe : v + t • (w - v) - o = (v - o) + (t * dist v w) • u := by
    rw [mul_smul, ← hlu]
    abel
  have ht1 : 0 ≤ t * dist v w := mul_nonneg ht.1 hl.le
  have ht2 : t * dist v w ≤ dist v w := mul_le_of_le_one_left hl.le ht.2
  set p := v + t • (w - v) - o with hp
  have hpu : inner ℝ p u = inner ℝ (v - o) u + t * dist v w := by
    rw [hxe, inner_add_left, real_inner_smul_left, huu, mul_one]
  have hin : |inner ℝ p u| ≤ 3 / 2 * κ * D := by
    rw [abs_le, hpu]
    constructor <;> linarith
  -- the point is far from the centre
  have hpn : D / 4 ≤ ‖p‖ := by
    have h1 := hfar v hs.1
    rw [dist_eq_norm] at h1
    have e : v - o = p - (t * dist v w) • u := by
      rw [hxe]
      abel
    have h2 := norm_sub_le p ((t * dist v w) • u)
    rw [← e, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_nonneg ht1] at h2
    nlinarith
  have hcr : cross p u = cross (v - o) u := by
    rw [hxe, cross_add_left, cross_smul_left, cross_self, mul_zero, add_zero]
  -- the partner of `v` is on the left of the side
  have hc1 : -(κ * D / 2) ≤ cross p u := by
    have h1 : 0 ≤ cross (w - v) (v' - v) := hs.2.2.2 v' hv'F
    rw [hlu, cross_smul_left] at h1
    have h2 : 0 ≤ cross u (v' - v) := by
      by_contra hc
      push Not at hc
      nlinarith
    have e2 : cross u (v' - v) = 2 * cross (v - o) u + inner ℝ ((v - o) + (v' - o)) (-J u) * (-1) := by
      rw [inner_neg_J]
      simp only [cross, PiLp.sub_apply, PiLp.add_apply]
      ring
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm ((v - o) + (v' - o)) (-J u))
    rw [norm_neg, norm_J, hu1, mul_one] at h3
    rw [hcr]
    linarith [hopp v hvA v' hv' hvd]
  have hc2 : 0 ≤ cross p u := by
    by_contra hc
    push Not at hc
    have h1 := norm_sq_split p hu1
    rw [inner_neg_J] at h1
    have h2 : (cross p u) ^ 2 ≤ (κ * D / 2) ^ 2 := by nlinarith
    have h3 : (inner ℝ p u) ^ 2 ≤ (3 / 2 * κ * D) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hin 2
    have h4 := pow_le_pow_left₀ (by positivity) hpn 2
    have h5 : (κ * D) ^ 2 ≤ (D / 8) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    nlinarith [sq_pos_of_pos hD]
  have hfin := norm_sub_J_le hu1 (by linarith : 0 < ‖p‖) (by positivity : 0 ≤ 6 * κ)
    (hin.trans (by nlinarith)) hc2
  linarith

/- ### One centre for everything -/

/-- **Lemma 1.12 (shape) and the first paragraph of Lemma 1.17 (a), with a rate:** one centre for all, if `κ⁴ D ≥ 750`. -/
theorem round_of_optimal {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 200)
    (hD : 750 ≤ κ ^ 4 * Metric.diam (A : Set ℝ²)) :
    NearRound (Erdos99.hullVertices A) (hullCentre A) (Metric.diam (A : Set ℝ²) / 2)
        (κ * Metric.diam (A : Set ℝ²)) ∧
      (∀ v ∈ diamPoints A, (1 / 2 - κ) * Metric.diam (A : Set ℝ²) ≤ dist v (hullCentre A) ∧
        dist v (hullCentre A) ≤ (1 / 2 + κ) * Metric.diam (A : Set ℝ²)) ∧
      (∀ v ∈ A, ∀ w ∈ A, dist v w = Metric.diam (A : Set ℝ²) →
        ‖(v - hullCentre A) + (w - hullCentre A)‖ ≤ κ * Metric.diam (A : Set ℝ²)) ∧
      (∀ v w, IsSide (diamPoints A) v w → dist v w ≤ κ * Metric.diam (A : Set ℝ²) → ∀ x ∈ segment ℝ v w,
        ‖sideDir v w - J (‖x - hullCentre A‖⁻¹ • (x - hullCentre A))‖ ≤ 9 * κ) := by
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hD0 : 0 < Metric.diam (A : Set ℝ²) := by
    by_contra hc
    push Not at hc
    nlinarith
  have hκ3 : κ ^ 4 ≤ κ ^ 3 := pow_le_pow_of_le_one hκ0.le (by linarith) (by norm_num)
  have h100 : 100 ≤ κ ^ 4 * Metric.diam (A : Set ℝ²) := by linarith
  have h1 := fun v (hv : v ∈ diamPoints A) => corner_dist hA hκ0 (by linarith) h100 hv
  have h2 := fun v (hv : v ∈ A) w (hw : w ∈ A) (h : dist v w = Metric.diam (A : Set ℝ²)) =>
    norm_partner_le hA hκ0 (by linarith) h100 hv hw h
  exact ⟨nearRound_of_optimal hA hκ0 hκ1 (hD.trans (mul_le_mul_of_nonneg_right hκ3 hD0.le)), h1, h2,
    fun v w hs hvw x hx => side_dir_le hκ0.le (by linarith) hD0 h2 (fun v hv => (h1 v hv).1) hs hvw hx⟩

/-- **D tends to infinity.** -/
theorem exists_diam_ge (M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², IsOptimal n A → M ≤ Metric.diam (A : Set ℝ²) := by
  have hD : ∀ᶠ n : ℕ in Filter.atTop, M + 2 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
    have hc : (0 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by positivity
    have ht : Filter.Tendsto (fun n : ℕ => 2 * Real.sqrt 3 * (n : ℝ) / Real.pi) Filter.atTop Filter.atTop := by
      refine ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc).congr (fun n => ?_)
      ring
    exact (Real.tendsto_sqrt_atTop.comp ht).eventually_ge_atTop (M + 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hD
  refine ⟨N, fun n hn A hA => ?_⟩
  have h1 := hA.sqrt_sub_two_le_diam
  linarith [hN n hn]

/-- **The form with ε.** For `0 < ε ≤ 1/200` there are `c > 0` and `N` such that for every optimum A with `n ≥ N` points one
centre `o` has all of it: the hull is round up to `εD`; the corners of F are at distance `(1/2 ∓ ε)D`; diametral pairs are
opposite up to `εD`; a side of F of length at most `cD` has the counterclockwise direction of the circle up to `ε`. -/
theorem exists_round {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 200) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², IsOptimal n A → ∃ o : ℝ²,
      NearRound (Erdos99.hullVertices A) o (Metric.diam (A : Set ℝ²) / 2) (ε * Metric.diam (A : Set ℝ²)) ∧
      (∀ v ∈ diamPoints A, (1 / 2 - ε) * Metric.diam (A : Set ℝ²) ≤ dist v o ∧
        dist v o ≤ (1 / 2 + ε) * Metric.diam (A : Set ℝ²)) ∧
      (∀ v ∈ A, ∀ w ∈ A, dist v w = Metric.diam (A : Set ℝ²) →
        ‖(v - o) + (w - o)‖ ≤ ε * Metric.diam (A : Set ℝ²)) ∧
      (∀ v w, IsSide (diamPoints A) v w → dist v w ≤ c * Metric.diam (A : Set ℝ²) → ∀ x ∈ segment ℝ v w,
        ‖sideDir v w - J (‖x - o‖⁻¹ • (x - o))‖ ≤ ε) := by
  have hκ : 0 < ε / 9 := by positivity
  obtain ⟨N, hN⟩ := exists_diam_ge (750 / (ε / 9) ^ 4)
  refine ⟨ε / 9, hκ, N, fun n hn A hA => ⟨hullCentre A, ?_⟩⟩
  have h1 := hN n hn A hA
  rw [div_le_iff₀ (by positivity), mul_comm] at h1
  obtain ⟨a, b, c, d⟩ := round_of_optimal hA hκ (by linarith) h1
  have hD0 : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  have h2 : ε / 9 * Metric.diam (A : Set ℝ²) ≤ ε * Metric.diam (A : Set ℝ²) :=
    mul_le_mul_of_nonneg_right (by linarith) hD0
  refine ⟨a.mono h2 (by nlinarith), fun v hv => ⟨?_, ?_⟩, fun v hv w hw h => (c v hv w hw h).trans h2,
    fun v w hs hvw x hx => (d v w hs hvw x hx).trans (by linarith)⟩
  · linarith [(b v hv).1]
  · linarith [(b v hv).2]

/- ### The sides of F -/

/-- The sides of a convex polygon have total length at most π times its diameter. -/
theorem sum_ccwSides_dist_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    ∑ p ∈ ccwSides X, dist p.1 p.2 ≤ Real.pi * Metric.diam (X : Set ℝ²) := by
  rw [sum_ccwSides hX h3]
  refine le_trans (le_of_eq ?_) (Erdos99Lean.cornerPerimeter_le_pi_mul_diam hX h3)
  unfold Erdos99Lean.cornerPerimeter
  exact Finset.sum_congr rfl fun a _ => by rw [dist_comm, dist_eq_norm]

/-- The sides of F have total length at most `πD`. -/
theorem sum_sides_le {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) :
    ∑ p ∈ ccwSides (diamPoints A), dist p.1 p.2 ≤ Real.pi * Metric.diam (A : Set ℝ²) := by
  refine (sum_ccwSides_dist_le (inConvexPosition_diamPoints h) (h.three_le_card_diamPoints hn)).trans ?_
  exact mul_le_mul_of_nonneg_left (Metric.diam_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
    A.finite_toSet.isBounded) Real.pi_pos.le

/-- At most `π/ε` sides of F are longer than `εD`. -/
theorem card_long_sides_le {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (((ccwSides (diamPoints A)).filter (fun p => ε * Metric.diam (A : Set ℝ²) < dist p.1 p.2)).card : ℝ) ≤
      Real.pi / ε := by
  have h1 := sum_sides_le h hn
  set D := Metric.diam (A : Set ℝ²) with hDdef
  set S := (ccwSides (diamPoints A)).filter (fun p => ε * D < dist p.1 p.2) with hS
  have hD0 : 0 < D := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by have := h.three_le_card_diamPoints hn; omega : 0 < (diamPoints A).card)
    have hs := isSide_polySucc (inConvexPosition_diamPoints h) (h.three_le_card_diamPoints hn) hv
    refine lt_of_lt_of_le (dist_pos.2 hs.2.2.1) (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ?_ ?_)
    · exact Finset.mem_coe.2 (Finset.mem_filter.1 hs.1).1
    · exact Finset.mem_coe.2 (Finset.mem_filter.1 hs.2.1).1
  have h2 : (S.card : ℝ) * (ε * D) ≤ ∑ p ∈ ccwSides (diamPoints A), dist p.1 p.2 := by
    calc (S.card : ℝ) * (ε * D) = ∑ p ∈ S, ε * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, dist p.1 p.2 := Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => dist_nonneg
  rw [le_div_iff₀ hε]
  have h3 : (S.card : ℝ) * ε * D ≤ Real.pi * D := by linarith
  exact le_of_mul_le_mul_right h3 hD0

/-- At most `2πs + 1` corners of a convex polygon with 1-separated corners lie in a disk of radius s. -/
theorem card_corners_ball_le {X : Finset ℝ²} (hX : InConvexPosition X)
    (hsep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) (y : ℝ²) {s : ℝ} (hs : 0 ≤ s) :
    ((X.filter (fun x => dist x y ≤ s)).card : ℝ) ≤ 2 * Real.pi * s + 1 := by
  set Y := X.filter (fun x => dist x y ≤ s) with hY
  have hYX : Y ⊆ X := Finset.filter_subset _ _
  have hpi := Real.pi_pos
  by_cases h2 : 2 ≤ Y.card
  · have hYc : InConvexPosition Y := fun x hx =>
      inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (Finset.coe_subset.2 hYX))
        ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 hx), hX x (hYX hx)⟩
    have h1 := Erdos99.hullVertices_card_le_pi_mul_diam (X := Y)
      (fun p hp q hq hpq => hsep p (hYX hp) q (hYX hq) hpq) h2
    rw [Erdos99Lean.hullVertices_eq hYc] at h1
    have hd : Metric.diam (Y : Set ℝ²) ≤ 2 * s := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) fun p hp q hq => ?_
      have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
      have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
      linarith [dist_triangle_right p q y]
    have h3 : Real.pi * Metric.diam (Y : Set ℝ²) ≤ Real.pi * (2 * s) := mul_le_mul_of_nonneg_left hd hpi.le
    have h4 : (Y.card : ℝ) ≤ Real.pi * Metric.diam (Y : Set ℝ²) := h1
    linarith
  · have h3 : (Y.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : Y.card ≤ 1)
    have h4 : 0 ≤ 2 * Real.pi * s := by positivity
    linarith

/-- At most `2πs + 1` sides of such a polygon have their first corner in a disk of radius s. -/
theorem card_sides_ball_le {X : Finset ℝ²} (hX : InConvexPosition X)
    (hsep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) (y : ℝ²) {s : ℝ} (hs : 0 ≤ s) :
    (((ccwSides X).filter (fun p => dist p.1 y ≤ s)).card : ℝ) ≤ 2 * Real.pi * s + 1 := by
  refine le_trans ?_ (card_corners_ball_le hX hsep y hs)
  have h : ((ccwSides X).filter (fun p => dist p.1 y ≤ s)).card ≤ (X.filter (fun x => dist x y ≤ s)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_ccwSides.1 h1).1, h2⟩)
    · have h1 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
      have h2 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
      have h3 : p.1 = q.1 := hpq
      rw [← h3] at h2
      exact Prod.ext h3 (h1.succ_unique hX h2)
  exact_mod_cast h

/-- The same for the second corner. -/
theorem card_sides_ball_le' {X : Finset ℝ²} (hX : InConvexPosition X)
    (hsep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) (y : ℝ²) {s : ℝ} (hs : 0 ≤ s) :
    (((ccwSides X).filter (fun p => dist p.2 y ≤ s)).card : ℝ) ≤ 2 * Real.pi * s + 1 := by
  refine le_trans ?_ (card_corners_ball_le hX hsep y hs)
  have h : ((ccwSides X).filter (fun p => dist p.2 y ≤ s)).card ≤ (X.filter (fun x => dist x y ≤ s)).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_ccwSides.1 h1).2.1, h2⟩)
    · have h1 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
      have h2 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
      have h3 : p.2 = q.2 := hpq
      rw [← h3] at h2
      exact Prod.ext (h1.pred_unique hX h2) h3
  exact_mod_cast h

/-- For F itself: at most `2πs + 1` sides of F start in a disk of radius s. -/
theorem card_sides_diam_ball_le {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (y : ℝ²) {s : ℝ} (hs : 0 ≤ s) :
    (((ccwSides (diamPoints A)).filter (fun p => dist p.1 y ≤ s)).card : ℝ) ≤ 2 * Real.pi * s + 1 :=
  card_sides_ball_le (inConvexPosition_diamPoints h)
    (fun p hp q hq hpq => lex_sep h p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq) y hs

end E99Hoop.SecOne
