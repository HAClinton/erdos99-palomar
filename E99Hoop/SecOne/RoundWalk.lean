module

public import E99Hoop.SecOne.Round

@[expose] public section

/-!
# E99Hoop, Section 1.3.3: the walk around a nearly round polygon, with its angles (Lean push HSECA, helper ROUND)

`X`, `o`, `R`, `δ` as in `NearRound` (`E99Hoop.SecOne.Round`): disks of radii `R ∓ δ` about `o`, `100 δ ≤ R`.
The walk from a corner `a₀` is `i ↦ (polySucc X)^[i] a₀`, counterclockwise.

* `AngleWalk X o a₀ θ`: `θ i` is a polar angle about `o` of the corner number `i`; `θ` is strictly increasing, each step
  is `< π`, and `θ (i + X.card) = θ i + 2 π` (exactly one turn). `NearRound.exists_angleWalk`: it exists.
* `NearRound.step_lower`, `NearRound.step_upper` (1.18), for every side, with no bound on its length:
  `dist a b * (1 - 3 δ / R) ≤ R * (step of the angle) ≤ dist a b * (1 + 2 δ / R)`.
* `AngleWalk.abs_runLength_sub_le`: a run of sides has length `R * (its angle)` up to `4 δ * (its angle)`.
  `AngleWalk.abs_perimeter_sub_le`: the perimeter is `2 π R` up to `8 π δ`.
* `AngleWalk.abs_run_sub_le`, `NearRound.abs_card_sub_le`: with unit sides the number of sides of a run is
  `R * (its angle)` up to `4 δ * (its angle)`, and the number of corners is `2 π R` up to `8 π δ`.
* `NearRound.eq_of_same_direction`: two corners in the same direction from `o` are equal.
  `AngleWalk.exists_between`: every point `x ≠ o` has a polar angle in `[θ i, θ (i + 1))` for some `i < X.card`.
* `cap_of_normals`, `cap_of_frontier`, `NearRound.cap` (1.19): over a chord `x x'` of length 1 of a convex set between
  the two disks, `R ≥ 5`, every point of the set strictly on the outer side is within `2/3` of `x` or of `x'`. (Strictly:
  if the chord is part of a longer side, points of that side beyond `x` lie on the line of the chord and may be far.)
* `nearRound_regular`: an instance, the regular polygon with `N ≥ 32` corners.
-/

open scoped EuclideanGeometry
open Real
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_mem polySucc_iterate_mem polySucc_cycle
  polySucc_minimalPeriod iterate_card)

namespace E99Hoop.SecOne

/- ### Polar angles -/

theorem e_eq_iff {α β : ℝ} : e α = e β ↔ ∃ k : ℤ, α = β + k * (2 * π) := by
  constructor
  · intro h
    have hc : Real.cos α = Real.cos β := congrArg (fun v : ℝ² => v 0) h
    have hs : Real.sin α = Real.sin β := congrArg (fun v : ℝ² => v 1) h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact e_add_int_two_pi β k

theorem exists_polar {v : ℝ²} (hv : v ≠ 0) : ∃ φ, v = ‖v‖ • e φ := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  obtain ⟨φ, -, h⟩ := exists_e_eq (v := ‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  exact ⟨φ, by rw [← h, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩

theorem norm_mul_sq (v w : ℝ²) : (‖v‖ * ‖w‖) ^ 2 = (inner ℝ v w) ^ 2 + (cross v w) ^ 2 := by
  rw [mul_pow, norm_sq_eq, norm_sq_eq, inner_eq, cross]
  ring

/-- A unit vector `u` splits the scalar product: along `-J u` and along `u`. -/
theorem inner_split (v w : ℝ²) {u : ℝ²} (hu : ‖u‖ = 1) :
    inner ℝ v w = inner ℝ v (-J u) * inner ℝ w (-J u) + inner ℝ v u * inner ℝ w u := by
  have hn : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  rw [inner_neg_J, inner_neg_J, inner_eq v w, inner_eq v u, inner_eq w u, cross, cross]
  linear_combination (-(v 0 * w 0) - v 1 * w 1) * hn

/-- If `w` is counterclockwise from `v`, it is reached by a turn in `(0, π)`, from every polar angle of `v`. -/
theorem exists_turn {v w : ℝ²} (hc : 0 < cross v w) :
    ∃ D : ℝ, 0 < D ∧ D < π ∧ ∀ θ, v = ‖v‖ • e θ → w = ‖w‖ • e (θ + D) := by
  have hv : 0 < ‖v‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp [cross] at hc
  have hw : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp [cross] at hc
  have hvw := mul_pos hv hw
  have hsq := norm_mul_sq v w
  set z : ℝ² := !₂[inner ℝ v w / (‖v‖ * ‖w‖), cross v w / (‖v‖ * ‖w‖)] with hz
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by
      rw [norm_sq_eq]
      show (inner ℝ v w / (‖v‖ * ‖w‖)) ^ 2 + (cross v w / (‖v‖ * ‖w‖)) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_pos hvw 2).ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  obtain ⟨D, hD, hzD⟩ := exists_e_eq hz1
  have hC : inner ℝ v w / (‖v‖ * ‖w‖) = Real.cos D := congrArg (fun v : ℝ² => v 0) hzD
  have hS : cross v w / (‖v‖ * ‖w‖) = Real.sin D := congrArg (fun v : ℝ² => v 1) hzD
  have hSpos : 0 < Real.sin D := by rw [← hS]; exact div_pos hc hvw
  have hD0 : 0 < D := by
    by_contra h
    exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) hD.1.le) (not_le.2 hSpos)
  have hDpi : D < π := by
    rcases hD.2.lt_or_eq with h | h
    · exact h
    · rw [h, Real.sin_pi] at hSpos
      exact absurd hSpos (lt_irrefl _)
  refine ⟨D, hD0, hDpi, fun θ hθ => ?_⟩
  rw [div_eq_iff hvw.ne', inner_eq] at hC
  rw [div_eq_iff hvw.ne', cross] at hS
  have hN := norm_sq_eq v
  have h0 : v 0 = ‖v‖ * Real.cos θ := congrArg (fun v : ℝ² => v 0) hθ
  have h1 : v 1 = ‖v‖ * Real.sin θ := congrArg (fun v : ℝ² => v 1) hθ
  generalize ‖v‖ = N at *
  generalize ‖w‖ = M at *
  have hN2 : N ^ 2 ≠ 0 := (pow_pos hv 2).ne'
  rw [h0, h1] at hN hC hS
  apply ext2
  · rw [PiLp.smul_apply, e_zero_coord, smul_eq_mul, Real.cos_add]
    apply mul_left_cancel₀ hN2
    linear_combination w 0 * hN + N * Real.cos θ * hC - N * Real.sin θ * hS
  · rw [PiLp.smul_apply, e_one_coord, smul_eq_mul, Real.sin_add]
    apply mul_left_cancel₀ hN2
    linear_combination w 1 * hN + N * Real.sin θ * hC + N * Real.cos θ * hS

/-- A direction between two directions less than `π` apart is a nonnegative combination of them. -/
theorem e_between {α β φ : ℝ} (h1 : α ≤ φ) (h2 : φ ≤ β) (h3 : α < β) (h4 : β - α < π) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ e φ = s • e α + t • e β := by
  have hS : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h4
  refine ⟨Real.sin (β - φ) / Real.sin (β - α), Real.sin (φ - α) / Real.sin (β - α),
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hS.le,
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hS.le, ?_⟩
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hS.ne', Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hS.ne', Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring

/- ### Corners in the cone over a side -/

/-- The polar angles of the walk around the polygon with corner set `X` from the corner `a₀`, seen from `o`. -/
structure AngleWalk (X : Finset ℝ²) (o a₀ : ℝ²) (θ : ℕ → ℝ) : Prop where
  mono : StrictMono θ
  polar : ∀ i, (polySucc X)^[i] a₀ - o = dist ((polySucc X)^[i] a₀) o • e (θ i)
  turn : ∀ i, θ (i + X.card) = θ i + 2 * π
  step_lt : ∀ i, θ (i + 1) - θ i < π

namespace NearRound

variable {X : Finset ℝ²} {o : ℝ²} {R δ : ℝ}

/-- The only corners in the closed cone from `o` over a side are the ends of the side. -/
theorem eq_or_eq_of_cone (h : NearRound X o R δ) {a b c : ℝ²} (hs : IsSide X a b) (hc : c ∈ X) {s t : ℝ}
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hcone : c - o = s • (a - o) + t • (b - o)) : c = a ∨ c = b := by
  have hD := h.cross_pos hs
  have hl : 0 ≤ cross (b - a) (c - a) := hs.2.2.2 c hc
  have hceq : c = (1 - s - t) • o + s • a + t • b := by
    rw [← sub_add_cancel c o, hcone]
    module
  have hst : 0 ≤ 1 - s - t := by
    have h1 : cross (b - a) (c - a) = (1 - s - t) * cross (a - o) (b - o) := by
      rw [hceq]
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1] at hl
    exact nonneg_of_mul_nonneg_left hl hD
  have hoX : o ∈ convexHull ℝ (X : Set ℝ²) := h.inner (Metric.mem_closedBall_self h.sub_pos.le)
  have hsub : convexHull ℝ ({o, a, b} : Set ℝ²) ⊆ convexHull ℝ (X : Set ℝ²) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro y (rfl | rfl | rfl)
    · exact hoX
    · exact subset_convexHull ℝ _ hs.1
    · exact subset_convexHull ℝ _ hs.2.1
  have hmem : c ∈ convexHull ℝ ({o, a, b} : Set ℝ²) := by
    have hconv := convex_convexHull ℝ ({o, a, b} : Set ℝ²)
    have := hconv.sum_mem (t := Finset.univ) (w := ![1 - s - t, s, t]) (z := ![o, a, b])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (by intro i _; apply subset_convexHull ℝ _; fin_cases i <;> simp)
    rw [Fin.sum_univ_three] at this
    rw [hceq]
    simpa using this
  have hext := extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hmem, h.conv c hc⟩)
  rcases hext with h1 | h1 | h1
  · exfalso
    have := h.dist_corner_pos hc
    rw [h1, dist_self] at this
    exact lt_irrefl _ this
  · exact Or.inl h1
  · exact Or.inr h1

theorem eq_or_eq_of_angle (h : NearRound X o R δ) {a b c : ℝ²} (hs : IsSide X a b) (hc : c ∈ X) {α β φ : ℝ}
    (ha : a - o = dist a o • e α) (hb : b - o = dist b o • e β) (hcφ : c - o = dist c o • e φ)
    (h1 : α ≤ φ) (h2 : φ ≤ β) (h3 : α < β) (h4 : β - α < π) : c = a ∨ c = b := by
  obtain ⟨s, t, hs0, ht0, hst⟩ := e_between h1 h2 h3 h4
  have hra := h.dist_corner_pos hs.1
  have hrb := h.dist_corner_pos hs.2.1
  apply h.eq_or_eq_of_cone hs hc (s := dist c o * s / dist a o) (t := dist c o * t / dist b o)
    (by positivity) (by positivity)
  rw [hcφ, hst]
  conv_rhs => rw [ha, hb]
  rw [smul_smul, smul_smul, div_mul_cancel₀ _ hra.ne', div_mul_cancel₀ _ hrb.ne', smul_add, smul_smul, smul_smul]

/-- Two corners in the same direction from `o` are equal. -/
theorem eq_of_same_direction (h : NearRound X o R δ) {a c : ℝ²} (ha : a ∈ X) (hc : c ∈ X) {α : ℝ}
    (haα : a - o = dist a o • e α) (hcα : c - o = dist c o • e α) : a = c := by
  have hs := isSide_polySucc h.conv h.three ha
  have hra := h.dist_corner_pos ha
  rcases h.eq_or_eq_of_cone hs hc (s := dist c o / dist a o) (t := 0) (by positivity) le_rfl
    (by conv_rhs => rw [haα]
        rw [smul_smul, div_mul_cancel₀ _ hra.ne', zero_smul, add_zero, hcα]) with h1 | h1
  · exact h1.symm
  · exfalso
    have := h.cross_pos hs
    rw [← h1, haα, hcα, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero] at this
    exact lt_irrefl _ this

/- ### The walk -/

/-- **The walk with its angles.** From every corner; the angles add up to exactly one turn. -/
theorem exists_angleWalk (h : NearRound X o R δ) {a₀ : ℝ²} (ha₀ : a₀ ∈ X) : ∃ θ, AngleWalk X o a₀ θ := by
  have hstep : ∀ a ∈ X, ∃ D : ℝ, 0 < D ∧ D < π ∧ ∀ θ, a - o = dist a o • e θ →
      polySucc X a - o = dist (polySucc X a) o • e (θ + D) := by
    intro a ha
    obtain ⟨D, h1, h2, h3⟩ := exists_turn (h.cross_pos (isSide_polySucc h.conv h.three ha))
    refine ⟨D, h1, h2, ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact h3
  choose! D hD using hstep
  have hmem := polySucc_iterate_mem h.conv h.three ha₀
  obtain ⟨θ₀, hθ₀⟩ := exists_polar (v := a₀ - o) (by
    rw [← norm_pos_iff, ← dist_eq_norm]
    exact h.dist_corner_pos ha₀)
  rw [← dist_eq_norm] at hθ₀
  set f := polySucc X with hf
  obtain ⟨θ, hθ0, hθs⟩ : ∃ θ : ℕ → ℝ, θ 0 = θ₀ ∧ ∀ i, θ (i + 1) = θ i + D (f^[i] a₀) :=
    ⟨fun i => θ₀ + ∑ k ∈ Finset.range i, D (f^[k] a₀), by simp, fun i => by
      simp only [Finset.sum_range_succ]
      ring⟩
  have hpolar : ∀ i, f^[i] a₀ - o = dist (f^[i] a₀) o • e (θ i) := by
    intro i
    induction i with
    | zero => rw [hθ0]; exact hθ₀
    | succ i ih =>
      rw [Function.iterate_succ_apply', hθs]
      exact (hD _ (hmem i)).2.2 _ ih
  have hmono : StrictMono θ := strictMono_nat_of_lt_succ fun i => by
    rw [hθs]
    linarith [(hD _ (hmem i)).1]
  have hlt : ∀ i, θ (i + 1) - θ i < π := fun i => by
    rw [hθs]
    linarith [(hD _ (hmem i)).2.1]
  have hcard := iterate_card h.conv h.three ha₀
  have hshift : ∀ i, θ (i + X.card) = θ i + (θ X.card - θ 0) := by
    intro i
    induction i with
    | zero => rw [Nat.zero_add]; ring
    | succ i ih =>
      rw [show i + 1 + X.card = i + X.card + 1 by omega, hθs, ih, hθs, Function.iterate_add_apply, hcard]
      ring
  have hpos : 0 < X.card := by have := h.three; omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θ X.card = θ 0 + k * (2 * π) := by
    apply e_eq_iff.1
    have h1 := hpolar X.card
    rw [hcard] at h1
    have h2 := hpolar 0
    rw [Function.iterate_zero_apply] at h2
    exact smul_right_injective _ (h.dist_corner_pos ha₀).ne' (h1.symm.trans h2)
  have hpi := Real.pi_pos
  have hk1 : 0 < k := by
    have h1 := hmono hpos
    rw [hk] at h1
    have h2 : (0 : ℝ) < k := by
      by_contra hno
      nlinarith [not_lt.1 hno]
    exact_mod_cast h2
  have hk2 : k = 1 := by
    by_contra hne
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
    have hbig : θ 0 + 4 * π ≤ θ X.card := by rw [hk]; nlinarith
    classical
    have hex : ∃ j, θ 0 + 2 * π ≤ θ j := ⟨X.card, by linarith⟩
    obtain ⟨j, hj, hjmin⟩ : ∃ j, θ 0 + 2 * π ≤ θ j ∧ ∀ m < j, θ m < θ 0 + 2 * π :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_le.1 (Nat.find_min hex hm)⟩
    obtain _ | i := j
    · linarith
    have hi := hjmin i (Nat.lt_succ_self i)
    have hli := hlt i
    have hin : i + 1 < X.card := hmono.lt_iff_lt.1 (by linarith)
    have hmin := polySucc_minimalPeriod h.conv h.three ha₀
    have hno : ∀ m, 0 < m → m < X.card → f^[m] a₀ ≠ a₀ := fun m hm0 hm heq => by
      have := Function.IsPeriodicPt.minimalPeriod_le hm0 heq
      rw [hmin] at this
      omega
    have hside : IsSide X (f^[i] a₀) (f^[i + 1] a₀) := by
      rw [Function.iterate_succ_apply']
      exact isSide_polySucc h.conv h.three (hmem i)
    rcases h.eq_or_eq_of_angle hside ha₀ (φ := θ 0 + 2 * π) (hpolar i) (hpolar (i + 1))
      (by rw [e_add_two_pi]; exact hpolar 0) hi.le hj (hmono (Nat.lt_succ_self i)) hli with h1 | h1
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · linarith
      · exact hno i hi0 (by omega) h1.symm
    · exact hno (i + 1) (Nat.succ_pos i) hin h1.symm
  refine ⟨θ, hmono, hpolar, fun i => ?_, hlt⟩
  rw [hshift, hk, hk2]
  push_cast
  ring

/- ### Angle against length -/

theorem arctan_sub_le {x y : ℝ} (hxy : x ≤ y) : Real.arctan y - Real.arctan x ≤ y - x := by
  have h : Monotone fun t : ℝ => t - Real.arctan t := by
    apply monotone_of_deriv_nonneg (fun t => ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).differentiableAt)
    intro t
    have hd : HasDerivAt (fun t : ℝ => t - Real.arctan t) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    refine le_of_le_of_eq ?_ hd.deriv.symm
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [sq_nonneg t]
  have := h hxy
  simp only at this
  linarith

theorem step_lower (h : NearRound X o R δ) {a b : ℝ²} (hs : IsSide X a b) {α β : ℝ}
    (ha : a - o = dist a o • e α) (hb : b - o = dist b o • e β) (h1 : α < β) (_h2 : β - α < π) :
    dist a b * (1 - 3 * (δ / R)) ≤ R * (β - α) := by
  have hR := h.pos
  have hδ := h.nonneg
  have hc := h.le_cross hs
  rw [ha, hb, cross_smul_left, cross_smul_right, cross_e_e] at hc
  have hsin : Real.sin (β - α) ≤ β - α := Real.sin_le (by linarith)
  have hrr : dist a o * dist b o ≤ (R + δ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (h.outer a hs.1) (h.outer b hs.2.1) dist_nonneg (by positivity)
  have h3 : dist a o * (dist b o * Real.sin (β - α)) ≤ (R + δ) ^ 2 * (β - α) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans
      (mul_le_mul_of_nonneg_right hrr (by linarith))
  have h4 : (R - 3 * δ) * (R + δ) ^ 2 ≤ (R - δ) * R ^ 2 := by
    have : 0 ≤ R * δ ^ 2 := by positivity
    have : 0 ≤ δ ^ 3 := by positivity
    nlinarith
  have hl : 0 ≤ dist a b := dist_nonneg
  have h5 : dist a b * (R - 3 * δ) * (R + δ) ^ 2 ≤ R ^ 2 * (β - α) * (R + δ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hl, mul_le_mul_of_nonneg_left (hc.trans h3) (sq_nonneg R)]
  have h6 := le_of_mul_le_mul_right h5 (by positivity)
  have h7 : dist a b * (1 - 3 * (δ / R)) * R ≤ R * (β - α) * R := by
    have : dist a b * (1 - 3 * (δ / R)) * R = dist a b * (R - 3 * δ) := by field_simp
    rw [this]
    linarith
  exact le_of_mul_le_mul_right h7 hR

theorem step_upper (h : NearRound X o R δ) {a b : ℝ²} (hs : IsSide X a b) {α β : ℝ}
    (ha : a - o = dist a o • e α) (hb : b - o = dist b o • e β) (h1 : α < β) (h2 : β - α < π) :
    R * (β - α) ≤ dist a b * (1 + 2 * (δ / R)) := by
  have hR := h.pos
  have hδ := h.nonneg
  have hu := norm_sideDir hs.2.2.1
  have hp := h.le_inner_normal hs (left_mem_segment ℝ a b)
  have sa := norm_sq_split (a - o) hu
  have sb := norm_sq_split (b - o) hu
  rw [← dist_eq_norm] at sa sb
  have hnb := inner_normal_eq (o := o) (right_mem_segment ℝ a b)
  have hAB := inner_dir_sub (o := o) hs.2.2.1
  have hin : inner ℝ (a - o) (b - o) = inner ℝ (a - o) (-J (sideDir a b)) * inner ℝ (b - o) (-J (sideDir a b)) +
      inner ℝ (a - o) (sideDir a b) * inner ℝ (b - o) (sideDir a b) := inner_split _ _ hu
  have hcos : inner ℝ (a - o) (b - o) = dist a o * dist b o * Real.cos (β - α) := by
    rw [real_inner_comm]
    conv_lhs => rw [ha, hb]
    rw [real_inner_smul_left, real_inner_smul_right, inner_e_e]
    ring
  rw [hnb] at sb hin
  set p := inner ℝ (a - o) (-J (sideDir a b))
  set A := inner ℝ (a - o) (sideDir a b)
  set B := inner ℝ (b - o) (sideDir a b)
  have hp0 : 0 < p := h.sub_pos.trans_le hp
  have hl : 0 < dist a b := dist_pos.2 hs.2.2.1
  have hroot : ∀ (r C : ℝ), 0 ≤ r → r ^ 2 = p ^ 2 + C ^ 2 → r = p * √(1 + (C / p) ^ 2) := by
    intro r C hr hrC
    rw [← Real.sqrt_sq hr, hrC, show p ^ 2 + C ^ 2 = p ^ 2 * (1 + (C / p) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
  have hra := hroot _ A dist_nonneg sa
  have hrb := hroot _ B dist_nonneg sb
  have hxy : A / p < B / p := div_lt_div_of_pos_right (by linarith) hp0
  have hat := Real.arctan_strictMono hxy
  have hbounds : Real.arctan (B / p) - Real.arctan (A / p) < π := by
    linarith [Real.arctan_lt_pi_div_two (B / p), Real.neg_pi_div_two_lt_arctan (A / p)]
  have hsA : 0 < √(1 + (A / p) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsB : 0 < √(1 + (B / p) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcos2 : Real.cos (β - α) = Real.cos (Real.arctan (B / p) - Real.arctan (A / p)) := by
    have hrr : dist a o * dist b o ≠ 0 :=
      (mul_pos (h.dist_corner_pos hs.1) (h.dist_corner_pos hs.2.1)).ne'
    apply mul_left_cancel₀ hrr
    rw [← hcos, hin, Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan, hra, hrb]
    field_simp
  have heq := Real.injOn_cos ⟨by linarith, h2.le⟩ ⟨by linarith, hbounds.le⟩ hcos2
  have h3 := arctan_sub_le hxy.le
  rw [← heq, ← sub_div, hAB] at h3
  have h4 : (β - α) * (R - δ) ≤ dist a b := by
    rw [le_div_iff₀ hp0] at h3
    exact (mul_le_mul_of_nonneg_left hp (by linarith)).trans h3
  have h5 : R ≤ (1 + 2 * (δ / R)) * (R - δ) := by
    have h7 : δ / R * R = δ := div_mul_cancel₀ _ hR.ne'
    have h8 : δ / R ≤ 1 / 100 := by rw [div_le_iff₀ hR]; linarith [h.small]
    have h9 : 0 ≤ δ / R := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h8 hδ]
  have h6 : 0 ≤ 1 + 2 * (δ / R) := by positivity
  calc R * (β - α) ≤ (1 + 2 * (δ / R)) * (R - δ) * (β - α) := mul_le_mul_of_nonneg_right h5 (by linarith)
    _ = (1 + 2 * (δ / R)) * ((β - α) * (R - δ)) := by ring
    _ ≤ (1 + 2 * (δ / R)) * dist a b := mul_le_mul_of_nonneg_left h4 h6
    _ = dist a b * (1 + 2 * (δ / R)) := by ring

end NearRound

/-- The total length of the sides number `i, …, j - 1` of the walk from `a₀`. -/
noncomputable def runLength (X : Finset ℝ²) (a₀ : ℝ²) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, dist ((polySucc X)^[k] a₀) ((polySucc X)^[k + 1] a₀)

/-- A sum over one turn of the walk is the sum over the corners. -/
theorem sum_walk {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {a₀ : ℝ²} (ha₀ : a₀ ∈ X)
    {M : Type*} [AddCommMonoid M] (g : ℝ² → M) :
    ∑ k ∈ Finset.range X.card, g ((polySucc X)^[k] a₀) = ∑ a ∈ X, g a := by
  classical
  have hmin := polySucc_minimalPeriod hX h3 ha₀
  have hinj : Set.InjOn (fun k => (polySucc X)^[k] a₀) (Finset.range X.card : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < X.card := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' : j < X.card := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rw [← hmin] at hi' hj'
    exact Function.iterate_injOn_Iio_minimalPeriod hi' hj' hij
  have himg : (Finset.range X.card).image (fun k => (polySucc X)^[k] a₀) = X := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      exact polySucc_iterate_mem hX h3 ha₀ k
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

theorem runLength_unit {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {a₀ : ℝ²} (ha₀ : a₀ ∈ X) {i j : ℕ} (hij : i ≤ j) :
    runLength X a₀ i j = (j : ℝ) - i := by
  unfold runLength
  rw [Finset.sum_congr rfl fun k _ => ?_, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hij]
  rw [Function.iterate_succ_apply']
  exact hunit _ _ (isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 ha₀ k))

namespace AngleWalk

variable {X : Finset ℝ²} {o a₀ : ℝ²} {R δ : ℝ} {θ : ℕ → ℝ}

theorem isSide (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) (i : ℕ) :
    IsSide X ((polySucc X)^[i] a₀) ((polySucc X)^[i + 1] a₀) := by
  rw [Function.iterate_succ_apply']
  exact isSide_polySucc h.conv h.three (polySucc_iterate_mem h.conv h.three ha₀ i)

/-- (1.18) for one step of the walk. -/
theorem step (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) (i : ℕ) :
    dist ((polySucc X)^[i] a₀) ((polySucc X)^[i + 1] a₀) * (1 - 3 * (δ / R)) ≤ R * (θ (i + 1) - θ i) ∧
    R * (θ (i + 1) - θ i) ≤ dist ((polySucc X)^[i] a₀) ((polySucc X)^[i + 1] a₀) * (1 + 2 * (δ / R)) :=
  ⟨h.step_lower (isSide h ha₀ i) (w.polar i) (w.polar (i + 1)) (w.mono (Nat.lt_succ_self i)) (w.step_lt i),
    h.step_upper (isSide h ha₀ i) (w.polar i) (w.polar (i + 1)) (w.mono (Nat.lt_succ_self i)) (w.step_lt i)⟩

/-- (1.18) for a run of sides, relative form. -/
theorem run (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) {i j : ℕ} (hij : i ≤ j) :
    runLength X a₀ i j * (1 - 3 * (δ / R)) ≤ R * (θ j - θ i) ∧
    R * (θ j - θ i) ≤ runLength X a₀ i j * (1 + 2 * (δ / R)) := by
  unfold runLength
  rw [← Finset.sum_Ico_sub θ hij, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun k _ => (w.step h ha₀ k).1, Finset.sum_le_sum fun k _ => (w.step h ha₀ k).2⟩

/-- (1.18) for a run of sides: its length is `R` times its angle, up to `4 δ` times its angle. -/
theorem abs_runLength_sub_le (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) {i j : ℕ}
    (hij : i ≤ j) : |runLength X a₀ i j - R * (θ j - θ i)| ≤ 4 * δ * (θ j - θ i) := by
  have hR := h.pos
  have hδ := h.nonneg
  obtain ⟨h1, h2⟩ := w.run h ha₀ hij
  have hL : 0 ≤ runLength X a₀ i j := Finset.sum_nonneg fun k _ => dist_nonneg
  have hθ : 0 ≤ θ j - θ i := sub_nonneg.2 (w.mono.monotone hij)
  have ht0 : 0 ≤ δ / R := by positivity
  have ht1 : δ / R ≤ 1 / 100 := by rw [div_le_iff₀ hR]; linarith [h.small]
  have hδt : 4 * δ * (θ j - θ i) = 4 * (δ / R) * (R * (θ j - θ i)) := by field_simp
  rw [hδt]
  set S := R * (θ j - θ i)
  set L := runLength X a₀ i j
  set t := δ / R
  have h3 : L * ((1 - 3 * t) * (1 + 4 * t)) ≤ S * (1 + 4 * t) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : S * (1 - 4 * t) ≤ L * ((1 + 2 * t) * (1 - 4 * t)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have h5 : L * 1 ≤ L * ((1 - 3 * t) * (1 + 4 * t)) := mul_le_mul_of_nonneg_left (by nlinarith) hL
  have h6 : L * ((1 + 2 * t) * (1 - 4 * t)) ≤ L * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hL
  rw [abs_le]
  constructor <;> linarith

/-- The perimeter is `2 π R` up to `8 π δ`. -/
theorem abs_perimeter_sub_le (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) :
    |∑ a ∈ X, dist a (polySucc X a) - 2 * π * R| ≤ 8 * π * δ := by
  have h1 := w.abs_runLength_sub_le h ha₀ (Nat.zero_le X.card)
  have h2 := w.turn 0
  rw [Nat.zero_add] at h2
  have h3 : runLength X a₀ 0 X.card = ∑ a ∈ X, dist a (polySucc X a) := by
    rw [← sum_walk h.conv h.three ha₀ (fun a => dist a (polySucc X a))]
    unfold runLength
    rw [← Finset.range_eq_Ico]
    exact Finset.sum_congr rfl fun k _ => by rw [Function.iterate_succ_apply']
  rw [h2, h3, add_sub_cancel_left] at h1
  rw [show 2 * π * R = R * (2 * π) by ring, show 8 * π * δ = 4 * δ * (2 * π) by ring]
  exact h1

/-- With unit sides, a run of `j - i` sides has `j - i = R * (its angle)` up to `4 δ` times its angle. -/
theorem abs_run_sub_le (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {i j : ℕ} (hij : i ≤ j) :
    |((j : ℝ) - i) - R * (θ j - θ i)| ≤ 4 * δ * (θ j - θ i) := by
  rw [← runLength_unit h.conv h.three hunit ha₀ hij]
  exact w.abs_runLength_sub_le h ha₀ hij

/- ### Directions -/

/-- Corners of the walk with the same direction are equal. -/
theorem eq_of_e_eq (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) {i j : ℕ}
    (hij : e (θ i) = e (θ j)) : (polySucc X)^[i] a₀ = (polySucc X)^[j] a₀ := by
  have hj := w.polar j
  rw [← hij] at hj
  exact h.eq_of_same_direction (polySucc_iterate_mem h.conv h.three ha₀ i)
    (polySucc_iterate_mem h.conv h.three ha₀ j) (w.polar i) hj

/-- Every direction has an angle between two consecutive angles of the first turn of the walk. -/
theorem exists_between_angle (w : AngleWalk X o a₀ θ) (φ : ℝ) :
    ∃ i < X.card, ∃ ψ, e ψ = e φ ∧ θ i ≤ ψ ∧ ψ < θ (i + 1) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set ψ := toIcoMod hpi (θ 0) φ with hψ
  have hmem : ψ ∈ Set.Ico (θ 0) (θ 0 + 2 * π) := toIcoMod_mem_Ico hpi (θ 0) φ
  have he : e ψ = e φ := by
    apply e_eq_iff.2
    refine ⟨-toIcoDiv hpi (θ 0) φ, ?_⟩
    have h1 := toIcoMod_add_toIcoDiv_zsmul hpi (θ 0) φ
    rw [zsmul_eq_mul, ← hψ] at h1
    push_cast
    linarith
  have hturn := w.turn 0
  rw [Nat.zero_add] at hturn
  classical
  have hex : ∃ j, ψ < θ j := ⟨X.card, by rw [hturn]; exact hmem.2⟩
  obtain ⟨j, hj, hjmin⟩ : ∃ j, ψ < θ j ∧ ∀ m < j, θ m ≤ ψ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_lt.1 (Nat.find_min hex hm)⟩
  obtain _ | i := j
  · exact absurd hj (not_lt.2 hmem.1)
  have hi := hjmin i (Nat.lt_succ_self i)
  refine ⟨i, ?_, ψ, he, hi, hj⟩
  apply w.mono.lt_iff_lt.1
  rw [hturn]
  exact hi.trans_lt hmem.2

/-- Every point `x ≠ o` has a polar angle in `[θ i, θ (i + 1))` for some `i < X.card`. -/
theorem exists_between (w : AngleWalk X o a₀ θ) {x : ℝ²} (hx : x ≠ o) :
    ∃ i < X.card, ∃ ψ, x - o = dist x o • e ψ ∧ θ i ≤ ψ ∧ ψ < θ (i + 1) := by
  obtain ⟨φ, hφ⟩ := exists_polar (sub_ne_zero.2 hx)
  obtain ⟨i, hi, ψ, he, h1, h2⟩ := w.exists_between_angle φ
  refine ⟨i, hi, ψ, ?_, h1, h2⟩
  rw [he, dist_eq_norm]
  exact hφ

/-- Every corner is met in the first turn. -/
theorem exists_index (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) {c : ℝ²} (hc : c ∈ X) :
    ∃ i < X.card, (polySucc X)^[i] a₀ = c := by
  obtain ⟨i, hi⟩ := polySucc_cycle h.conv h.three ha₀ hc
  have hpos : 0 < X.card := by have := h.three; omega
  refine ⟨i % X.card, Nat.mod_lt _ hpos, ?_⟩
  rw [← polySucc_minimalPeriod h.conv h.three ha₀, Function.iterate_mod_minimalPeriod_eq]
  exact hi

end AngleWalk

/-- The perimeter of a nearly round polygon is `2 π R` up to `8 π δ`. -/
theorem NearRound.abs_perimeter_sub_le {X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : NearRound X o R δ) :
    |∑ a ∈ X, dist a (polySucc X a) - 2 * π * R| ≤ 8 * π * δ := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (show 0 < X.card by have := h.three; omega)
  obtain ⟨θ, w⟩ := h.exists_angleWalk ha₀
  exact w.abs_perimeter_sub_le h ha₀

/-- A nearly round polygon with unit sides has `2 π R` corners, up to `8 π δ`. -/
theorem NearRound.abs_card_sub_le {X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : NearRound X o R δ)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) : |(X.card : ℝ) - 2 * π * R| ≤ 8 * π * δ := by
  have h1 := h.abs_perimeter_sub_le
  rwa [Finset.sum_congr rfl fun a ha => hunit _ _ (isSide_polySucc h.conv h.three ha), Finset.sum_const,
    nsmul_eq_mul, mul_one] at h1

/- ### Caps over unit chords (1.19) -/

/-- A point with supporting unit normal `ν` of a set between the two disks: `x - o = R ν` up to `21/10 √(δ R)`. -/
theorem norm_sub_support_le {K : Set ℝ²} {o x ν : ℝ²} {R δ : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hsm : 100 * δ ≤ R)
    (hin : Metric.closedBall o (R - δ) ⊆ K) (hx : dist x o ≤ R + δ) (hν : ‖ν‖ = 1)
    (hsup : ∀ y ∈ K, inner ℝ (y - x) ν ≤ 0) : ‖x - o - R • ν‖ ≤ 21 / 10 * √(δ * R) := by
  have h1 : R - δ ≤ inner ℝ (x - o) ν := by
    have h2 := hsup (o + (R - δ) • ν) (hin (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]))
    have h3 : o + (R - δ) • ν - x = (R - δ) • ν - (x - o) := by abel
    rw [h3, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν] at h2
    linarith
  have hsq : ‖x - o - R • ν‖ ^ 2 ≤ (21 / 10 * √(δ * R)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, inner_smul_right, norm_smul, hν, mul_one,
      Real.norm_eq_abs, sq_abs, ← dist_eq_norm]
    have h3 : dist x o ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
    have h4 : R * (R - δ) ≤ R * inner ℝ (x - o) ν := mul_le_mul_of_nonneg_left h1 hR.le
    nlinarith [mul_le_mul_of_nonneg_left hsm hδ, mul_nonneg hδ hR.le]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The half of a flat cap next to one end of the chord: `z = y - x`, `t` the unit direction of the chord away from
`x`, `n = ∓J t` its outer normal; a unit normal `ν` at `x` that is nearly `n` keeps `y` close to `x`. -/
theorem cap_half {t n ν z : ℝ²} (ht : ‖t‖ = 1) (hn : n = -J t ∨ n = J t) (hν : ‖ν‖ = 1) (h1 : inner ℝ ν t ≤ 0)
    (h2 : -(31 / 50) ≤ inner ℝ ν t) (h3 : -(21 / 100) ≤ inner ℝ ν n) (hz : inner ℝ z ν ≤ 0) (hk : 0 < inner ℝ z n)
    (hs : inner ℝ z t ≤ 1 / 2) : ‖z‖ ≤ 2 / 3 := by
  have hsp : ∀ v w : ℝ², inner ℝ v w = inner ℝ v n * inner ℝ w n + inner ℝ v t * inner ℝ w t := by
    intro v w
    rw [inner_split v w ht]
    rcases hn with rfl | rfl
    · rfl
    · rw [inner_neg_right, inner_neg_right]
      ring
  have hz2 := hsp z z
  have hν2 := hsp ν ν
  rw [real_inner_self_eq_norm_sq] at hz2 hν2
  rw [hν] at hν2
  rw [hsp z ν] at hz
  generalize inner ℝ z n = k at *
  generalize inner ℝ z t = s at *
  generalize inner ℝ ν n = m at *
  generalize inner ℝ ν t = c at *
  have hm : 39 / 50 ≤ m := by
    by_contra hno
    push Not at hno
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hno.le),
      mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 h1)]
  have hkm : k * (39 / 50) ≤ k * m := mul_le_mul_of_nonneg_left hm hk.le
  have hs0 : 0 ≤ s := by
    by_contra hno
    push Not at hno
    have := mul_nonneg_of_nonpos_of_nonpos hno.le h1
    linarith
  have hsc : s * -(31 / 50) ≤ s * c := mul_le_mul_of_nonneg_left h2 hs0
  have hks : k ≤ 31 / 39 * s := by linarith
  have hk2 : k ^ 2 ≤ (31 / 39 * s) ^ 2 := pow_le_pow_left₀ hk.le hks 2
  have hs2 : s ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have : ‖z‖ ^ 2 ≤ (2 / 3) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this

/-- **(1.19), with the normals given.** `K` contains the disk of radius `R - δ` about `o`; `x`, `x'` lie in the disk of
radius `R + δ`, at distance 1, with supporting unit normals `ν`, `ν'` of `K`; `100 δ ≤ R`, `5 ≤ R`; `o` is on the left
of `x → x'` (or on the line). Then every point `y` of `K` strictly on the right is within `2/3` of `x` or of `x'`. -/
theorem cap_of_normals {K : Set ℝ²} {o x x' ν ν' y : ℝ²} {R δ : ℝ} (hδ : 0 ≤ δ) (hsm : 100 * δ ≤ R) (hR5 : 5 ≤ R)
    (hin : Metric.closedBall o (R - δ) ⊆ K) (hxK : x ∈ K) (hxK' : x' ∈ K)
    (hx : dist x o ≤ R + δ) (hx' : dist x' o ≤ R + δ) (hxx : dist x x' = 1)
    (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) (hsup : ∀ y ∈ K, inner ℝ (y - x) ν ≤ 0)
    (hsup' : ∀ y ∈ K, inner ℝ (y - x') ν' ≤ 0) (ho : 0 ≤ cross (x' - x) (o - x)) (hy : y ∈ K)
    (hout : cross (x' - x) (y - x) < 0) : dist y x ≤ 2 / 3 ∨ dist y x' ≤ 2 / 3 := by
  have hR : 0 < R := by linarith
  have hroot : √(δ * R) ≤ R / 10 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have e1 : ‖x - o - R • ν‖ ≤ 21 / 100 * R :=
    (norm_sub_support_le hδ hR hsm hin hx hν hsup).trans (by linarith)
  have e2 : ‖x' - o - R • ν'‖ ≤ 21 / 100 * R :=
    (norm_sub_support_le hδ hR hsm hin hx' hν' hsup').trans (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, t = x' - x := ⟨_, rfl⟩
  have ht1 : ‖t‖ = 1 := by rw [ht, ← dist_eq_norm, dist_comm, hxx]
  have htt : inner ℝ t t = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ht1, one_pow]
  have hJ1 : ‖-J t‖ = 1 := by rw [norm_neg, norm_J, ht1]
  rw [← ht] at ho hout
  -- the two normals are close to each other
  have hdiff : ‖ν' - ν‖ ≤ 31 / 50 := by
    have h1 : R • (ν' - ν) = t + (x - o - R • ν) - (x' - o - R • ν') := by
      rw [ht]
      module
    have h2 : ‖R • (ν' - ν)‖ ≤ 1 + 21 / 100 * R + 21 / 100 * R := by
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1.le e1)) e2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h2
    nlinarith
  have h1 : inner ℝ ν t ≤ (0 : ℝ) := by
    rw [real_inner_comm, ht]
    exact hsup x' hxK'
  have h1' : 0 ≤ (inner ℝ ν' t : ℝ) := by
    have h := hsup' x hxK
    rw [show x - x' = -t by rw [ht]; abel, inner_neg_left, real_inner_comm] at h
    linarith
  have hd := (abs_le.1 (abs_real_inner_le_norm (ν' - ν) t)).2
  rw [ht1, mul_one, inner_sub_left] at hd
  -- both normals point to the outer side of the chord
  have side : ∀ p μ : ℝ², 0 ≤ (inner ℝ (p - o) (-J t) : ℝ) → ‖p - o - R • μ‖ ≤ 21 / 100 * R →
      -(21 / 100) ≤ (inner ℝ μ (-J t) : ℝ) := by
    intro p μ hp he
    have h2 := (abs_le.1 (abs_real_inner_le_norm (p - o - R • μ) (-J t))).2
    rw [hJ1, mul_one, inner_sub_left, real_inner_smul_left] at h2
    have h3 : R * -(21 / 100) ≤ R * inner ℝ μ (-J t) := by linarith
    exact le_of_mul_le_mul_left h3 hR
  have hox : 0 ≤ (inner ℝ (x - o) (-J t) : ℝ) := by
    rw [inner_neg_J, show cross (x - o) t = cross t (o - x) by simp only [cross, PiLp.sub_apply]; ring]
    exact ho
  have hox' : 0 ≤ (inner ℝ (x' - o) (-J t) : ℝ) := by
    rw [show x' - o = (x - o) + t by rw [ht]; abel, inner_add_left, inner_neg_J t, cross_self, add_zero]
    exact hox
  have hk : 0 < (inner ℝ (y - x) (-J t) : ℝ) := by
    rw [inner_neg_J, cross_swap]
    linarith
  have hyx' : y - x' = (y - x) - t := by rw [ht]; abel
  have hk' : 0 < (inner ℝ (y - x') (-J t) : ℝ) := by
    rw [hyx', inner_sub_left, inner_neg_J t, cross_self, sub_zero]
    exact hk
  rcases le_total (inner ℝ (y - x) t : ℝ) (1 / 2) with hs | hs
  · left
    rw [dist_eq_norm]
    exact cap_half ht1 (Or.inl rfl) hν h1 (by linarith) (side x ν hox e1) (hsup y hy) hk hs
  · right
    rw [dist_eq_norm]
    refine cap_half (t := -t) (by rw [norm_neg, ht1]) (Or.inr (J_neg t).symm) hν' ?_ ?_ (side x' ν' hox' e2)
      (hsup' y hy) hk' ?_
    · rw [inner_neg_right]
      linarith
    · rw [inner_neg_right]
      linarith
    · rw [hyx', inner_neg_right, inner_sub_left, htt]
      linarith

/-- A supporting unit normal at a frontier point of a convex set with interior points. -/
theorem exists_support {K : Set ℝ²} (hK : Convex ℝ K) (hne : (interior K).Nonempty) {x : ℝ²}
    (hx : x ∈ frontier K) : ∃ ν : ℝ², ‖ν‖ = 1 ∧ ∀ y ∈ K, inner ℝ (y - x) ν ≤ (0 : ℝ) := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hx.2
  set v := (InnerProductSpace.toDual ℝ ℝ²).symm f with hv
  have hfv : ∀ y, f y = inner ℝ v y := fun y => (InnerProductSpace.toDual_symm_apply).symm
  have hv0 : v ≠ 0 := by
    intro h0
    obtain ⟨p, hp⟩ := hne
    have := hf p hp
    rw [hfv, hfv, h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], fun y hy => ?_⟩
  have hcl : y ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hy
  have hle : f y ≤ f x := by
    have hsub : closure (interior K) ⊆ {z | f z ≤ f x} :=
      closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
    exact hsub hcl
  rw [hfv, hfv] at hle
  rw [inner_smul_right, real_inner_comm, inner_sub_right]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hn.le) (by linarith)

/-- **(1.19) for a convex set** `K` between the disks of radii `R - δ` and `R + δ` about `o`, `100 δ ≤ R`, `5 ≤ R`, and
a chord of length 1 between two frontier points: the points of `K` strictly on the side of the chord away from `o` are
within `2/3` of one of its ends. -/
theorem cap_of_frontier {K : Set ℝ²} {o x x' y : ℝ²} {R δ : ℝ} (hK : Convex ℝ K) (hδ : 0 ≤ δ) (hsm : 100 * δ ≤ R)
    (hR5 : 5 ≤ R) (hin : Metric.closedBall o (R - δ) ⊆ K) (hout : K ⊆ Metric.closedBall o (R + δ))
    (hxK : x ∈ K) (hxK' : x' ∈ K) (hx : x ∈ frontier K) (hx' : x' ∈ frontier K) (hxx : dist x x' = 1)
    (ho : 0 ≤ cross (x' - x) (o - x)) (hy : y ∈ K) (hyo : cross (x' - x) (y - x) < 0) :
    dist y x ≤ 2 / 3 ∨ dist y x' ≤ 2 / 3 := by
  have hne : (interior K).Nonempty :=
    ⟨o, interior_mono hin (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by linarith)))⟩
  obtain ⟨ν, hν, hs⟩ := exists_support hK hne hx
  obtain ⟨ν', hν', hs'⟩ := exists_support hK hne hx'
  exact cap_of_normals hδ hsm hR5 hin hxK hxK' (hout hxK) (hout hxK') hxx hν hν' hs hs' ho hy hyo

/-- **(1.19) for a nearly round polygon** and two of its corners at distance 1 (a side or a chord): the points of the
polygon strictly on the side of `x → x'` away from `o` are within `2/3` of `x` or of `x'`. -/
theorem NearRound.cap {X : Finset ℝ²} {o x x' y : ℝ²} {R δ : ℝ} (h : NearRound X o R δ) (hR5 : 5 ≤ R)
    (hx : x ∈ X) (hx' : x' ∈ X) (hxx : dist x x' = 1) (ho : 0 ≤ cross (x' - x) (o - x))
    (hy : y ∈ convexHull ℝ (X : Set ℝ²)) (hyo : cross (x' - x) (y - x) < 0) :
    dist y x ≤ 2 / 3 ∨ dist y x' ≤ 2 / 3 := by
  have hsup : ∀ a ∈ X, ‖-J (sideDir a (polySucc X a))‖ = 1 ∧
      ∀ p ∈ convexHull ℝ (X : Set ℝ²), inner ℝ (p - a) (-J (sideDir a (polySucc X a))) ≤ (0 : ℝ) := by
    intro a ha
    have hs := isSide_polySucc h.conv h.three ha
    refine ⟨by rw [norm_neg, norm_J, norm_sideDir hs.2.2.1], fun p hp => ?_⟩
    have hc := cross_nonneg_of_mem_hull hs hp
    rw [← dist_smul_sideDir hs.2.2.1, cross_smul_left] at hc
    have hc' := nonneg_of_mul_nonneg_right hc (dist_pos.2 hs.2.2.1)
    rw [inner_neg_J, cross_swap]
    linarith
  exact cap_of_normals h.nonneg h.small hR5 h.inner (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hx')
    (h.outer x hx) (h.outer x' hx') hxx (hsup x hx).1 (hsup x' hx').1 (hsup x hx).2 (hsup x' hx').2 ho hy hyo

/- ### An instance: regular polygons -/

/-- The corners of the regular polygon with `N` corners on the circle of radius `r` about 0. -/
noncomputable def regular (N : ℕ) (r : ℝ) : Finset ℝ² :=
  (Finset.range N).image fun k : ℕ => r • e (2 * π * k / N)

/-- **`NearRound` is not empty:** the regular polygon with `N ≥ 32` corners on the circle of radius `r` is nearly round
about 0, with `δ = r (1 - cos (π / N))`. -/
theorem nearRound_regular {N : ℕ} (hN : 32 ≤ N) {r : ℝ} (hr : 0 < r) :
    NearRound (regular N r) 0 r (r * (1 - Real.cos (π / N))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hx0 : 0 ≤ π / N := by positivity
  have hx1 : π / N ≤ 1 / 10 := by
    rw [div_le_iff₀ hN0]
    linarith [Real.pi_lt_d2]
  have hcos : 1 - Real.cos (π / N) ≤ 1 / 100 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := π / N)
    nlinarith
  have hnorm : ∀ x ∈ regular N r, ‖x‖ = r := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hcard : (regular N r).card = N := by
    unfold regular
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < N := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' : j < N := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    obtain ⟨m, hm⟩ := e_eq_iff.1 (smul_right_injective _ hr.ne' hij)
    have h1 : (i : ℝ) = j + m * N := by
      field_simp at hm
      linarith
    have h2 : (i : ℤ) = j + m * N := by exact_mod_cast h1
    have h3 : m = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rw [h3] at h2
    omega
  refine ⟨?_, by rw [hcard]; omega, mul_nonneg hr.le (sub_nonneg.2 (Real.cos_le_one _)), by nlinarith, hr, ?_, ?_⟩
  · intro x hx
    have hsub : convexHull ℝ (regular N r : Set ℝ²) ⊆ Metric.closedBall 0 r :=
      convexHull_min (fun y hy => by rw [mem_closedBall_zero_iff, hnorm y hy]) (convex_closedBall _ _)
    apply inter_extremePoints_subset_extremePoints_of_subset hsub
    refine ⟨subset_convexHull ℝ _ hx, ?_⟩
    apply (strictConvex_closedBall ℝ (0 : ℝ²) r).sdiff_interior_subset_extremePoints
    rw [interior_closedBall _ hr.ne']
    exact ⟨by rw [mem_closedBall_zero_iff, hnorm x hx], by rw [mem_ball_zero_iff, hnorm x hx]; exact lt_irrefl _⟩
  · intro p hp
    rw [mem_closedBall_zero_iff] at hp
    by_contra hno
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (regular N r : Set ℝ²))
      ((regular N r).finite_toSet.isClosed_convexHull ℝ) hno
    set v := (InnerProductSpace.toDual ℝ ℝ²).symm f with hv
    have hfv : ∀ y, f y = inner ℝ v y := fun y => (InnerProductSpace.toDual_symm_apply).symm
    obtain ⟨φ, hφ⟩ : ∃ φ, v = ‖v‖ • e φ := by
      by_cases hv0 : v = 0
      · exact ⟨0, by rw [hv0, norm_zero, zero_smul]⟩
      · exact exists_polar hv0
    -- the corner nearest to the direction `φ`
    set k := round (φ * N / (2 * π)) with hk
    have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hNz)
    have hmN : m < N := by
      have := Int.emod_lt_of_pos k (show (0 : ℤ) < N by omega)
      omega
    have hkm : (k : ℝ) = m + N * (k / (N : ℤ) : ℤ) := by
      have := Int.emod_add_mul_ediv k N
      rw [hm] at this
      exact_mod_cast this.symm
    have hcorner : r • e (2 * π * k / N) ∈ regular N r := by
      refine Finset.mem_image.2 ⟨m, Finset.mem_range.2 hmN, ?_⟩
      show r • e (2 * π * m / N) = r • e (2 * π * k / N)
      congr 1
      apply e_eq_iff.2
      refine ⟨-(k / (N : ℤ)), ?_⟩
      rw [hkm]
      push_cast
      field_simp
      ring
    have hround : |φ - 2 * π * k / N| ≤ π / N := by
      have h3 := abs_sub_round (φ * N / (2 * π))
      rw [← hk] at h3
      have h4 : φ - 2 * π * k / N = 2 * π / N * (φ * N / (2 * π) - k) := by field_simp
      rw [h4, abs_mul, abs_of_pos (by positivity)]
      calc 2 * π / N * |φ * N / (2 * π) - k| ≤ 2 * π / N * (1 / 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = π / N := by ring
    have hcosle : Real.cos (π / N) ≤ Real.cos (φ - 2 * π * k / N) := by
      rw [← Real.cos_abs (φ - 2 * π * k / N)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) hround
    have h5 := h1 _ (subset_convexHull ℝ _ hcorner)
    have h6 : f (r • e (2 * π * k / N)) = ‖v‖ * (r * Real.cos (φ - 2 * π * k / N)) := by
      rw [hfv, inner_smul_right]
      conv_lhs => rw [hφ]
      rw [real_inner_smul_left, inner_e_e]
      ring
    have h7 : f p ≤ ‖v‖ * (r * Real.cos (π / N)) := by
      rw [hfv]
      refine (real_inner_le_norm v p).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      linarith
    have h8 : ‖v‖ * (r * Real.cos (π / N)) ≤ ‖v‖ * (r * Real.cos (φ - 2 * π * k / N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcosle hr.le) (norm_nonneg _)
    linarith
  · intro x hx
    rw [dist_zero_right, hnorm x hx]
    linarith [mul_nonneg hr.le (sub_nonneg.2 (Real.cos_le_one (π / N)))]

end E99Hoop.SecOne
