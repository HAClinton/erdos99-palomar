module

public import E99Hoop.Exchange.WindowSetup
public import E99Hoop.Exchange.RimInside
public import E99Hoop.Exchange.RimCover

@[expose] public section

/-!
# Windows and blocks of the rim (Lean push HEXCH, helper I)

`windowRim : WindowRim`. Everything is measured from the centre `o`: with `R` the radius, `wpos z = ⟨z - o, e (x - π/2)⟩` and `wlvl z + R = ⟨z - o, e x⟩`.
* `corner_near`: a point within `M` of the corner `v i` has, for a large diameter, `⟨z - o, e ψ⟩ = R cos (α i - π/2 - ψ)` up to `ε R`, for every `ψ`.
  With `ω = α i - π/2 - x` its position in the window is `-R sin ω` and its level `R (cos ω - 1)`, up to `ε R` (`near_wpos`, `near_wlvl`).
* `Cone`: what the kept points of a window fulfil; such a point is at distance ≥ 1 beyond every ray from `o` whose angle to `x` is between `ρ/2` and `π - ρ/2` (`Cone.one_le`).
* `rim_apart` (i), `rim_inside` (ii), `rim_count` (iii), `cone_apart` (iv).

Uses `Poly/Round.lean`, `Poly/Polar.lean`, `Poly/Hoop.lean` (push HPOLY), `RimInside.lean` (helper C) and `cov_norm_chord` of `RimCover.lean` (helper D).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α φ : ℤ → ℝ} {o : ℝ²}

namespace RimWin

/- ### Coordinates -/

theorem wpos_inner (A : Finset ℝ²) (o : ℝ²) (x : ℝ) (z : ℝ²) : wpos A o x z = inner ℝ (z - o) (e (x - π / 2)) := by
  rw [wpos, pos, ← sub_sub, inner_sub_left, real_inner_smul_left, inner_e_e, sub_sub_cancel, Real.cos_pi_div_two, mul_zero, sub_zero]

theorem wlvl_inner (A : Finset ℝ²) (o : ℝ²) (x : ℝ) (z : ℝ²) : wlvl A o x z + radius A = inner ℝ (z - o) (e x) := by
  rw [wlvl, lvl, ← sub_sub, inner_sub_left, real_inner_smul_left, sub_add_cancel, inner_e_e, sub_self, Real.cos_zero, mul_one, sub_add_cancel]

/-- Any direction in the coordinates of a window. -/
theorem inner_window (A : Finset ℝ²) (o : ℝ²) (x ψ : ℝ) (z : ℝ²) :
    inner ℝ (z - o) (e ψ) = wpos A o x z * Real.sin (x - ψ) + (wlvl A o x z + radius A) * Real.cos (x - ψ) := by
  have h := Real.sin_sq_add_cos_sq x
  rw [wpos_inner, wlvl_inner, Real.sin_sub, Real.cos_sub]
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  linear_combination (-((z - o) 0 * Real.cos ψ + (z - o) 1 * Real.sin ψ)) * h

theorem abs_inner_e_le (w : ℝ²) (ψ : ℝ) : |inner ℝ w (e ψ)| ≤ ‖w‖ := by
  have h := abs_real_inner_le_norm w (e ψ)
  rwa [norm_e, mul_one] at h

theorem abs_inner_sub_le (o p q : ℝ²) (ψ : ℝ) : |inner ℝ (p - o) (e ψ) - inner ℝ (q - o) (e ψ)| ≤ dist p q := by
  rw [← inner_sub_left, sub_sub_sub_cancel_right, dist_eq_norm]
  exact abs_inner_e_le _ _

/-- A vector is at most as long as the sum of its coordinates. -/
theorem norm_le_frame (γ : ℝ) (w : ℝ²) {a b : ℝ} (ha : |inner ℝ w (e γ)| ≤ a) (hb : |inner ℝ w (e (γ + π / 2))| ≤ b) : ‖w‖ ≤ a + b := by
  have h := Real.sin_sq_add_cos_sq γ
  have h1 : ‖w‖ ^ 2 = inner ℝ w (e γ) ^ 2 + inner ℝ w (e (γ + π / 2)) ^ 2 := by
    rw [norm_sq_eq]
    simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (-(w 0 ^ 2 + w 1 ^ 2)) * h
  have a0 := (abs_nonneg _).trans ha
  have b0 := (abs_nonneg _).trans hb
  have h2 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have h3 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  have h4 : ‖w‖ ^ 2 ≤ (a + b) ^ 2 := by
    rw [h1, add_sq]
    linarith [mul_nonneg a0 b0]
  exact (abs_le.1 (abs_le_of_sq_le_sq h4 (add_nonneg a0 b0))).2

/-- A constant is small against the radius for a large diameter. -/
theorem le_mul_radius {ε M : ℝ} (hε : 0 < ε) (hD : 2 * M / ε ≤ Metric.diam (A : Set ℝ²)) : M ≤ ε * radius A := by
  rw [div_le_iff₀ hε] at hD
  rw [radius]
  linarith

/-- **The points near a corner**, seen from the centre. -/
theorem corner_near {ε M : ℝ} (hε : 0 < ε) : ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (α : ℤ → ℝ) (o : ℝ²) (φ : ℤ → ℝ),
    Hoop A k v → RoundAt A o → IsPolar A v α o φ → D₀ ≤ Metric.diam (A : Set ℝ²) → ∀ (i : ℤ) (z : ℝ²), dist z (v (i : ZMod k)) ≤ M → ∀ ψ : ℝ,
      |inner ℝ (z - o) (e ψ) - radius A * Real.cos (α i - π / 2 - ψ)| ≤ ε * radius A := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨D₁, hD1, hD2⟩ := RimBlock.exists_diam hε3
  refine ⟨max D₁ (max (2 * M / (ε / 3)) ((33 / 5 / ε) ^ 2)), hD1.trans (le_max_left _ _), fun A k v α o φ h ho hφ hD i z hz ψ => ?_⟩
  have d1 := hD2 _ ((le_max_left _ _).trans hD)
  have d2 : M ≤ ε / 3 * radius A := le_mul_radius hε3 (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  have d3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  have d4 : 11 / 10 * √(Metric.diam (A : Set ℝ²)) ≤ ε / 3 * radius A := by
    have k1 : 33 / 5 / ε ≤ √(Metric.diam (A : Set ℝ²)) := Real.le_sqrt_of_sq_le d3
    rw [div_le_iff₀ hε] at k1
    have k2 := mul_le_mul_of_nonneg_right k1 (Real.sqrt_nonneg (Metric.diam (A : Set ℝ²)))
    have k3 := Real.mul_self_sqrt (Metric.diam_nonneg (s := (A : Set ℝ²)))
    rw [radius]
    linear_combination k2 / 6 + ε / 6 * k3
  have hR : 0 ≤ radius A := by
    rw [radius]
    linarith [Metric.diam_nonneg (s := (A : Set ℝ²))]
  have r1 : Metric.diam (A : Set ℝ²) / 2 - 11 / 10 * √(Metric.diam (A : Set ℝ²)) ≤ ‖v (i : ZMod k) - o‖ := by
    rw [← dist_eq_norm]
    exact ho.le_dist_frontier (h.segment_subset_frontier _ (left_mem_segment ℝ _ _))
  have r2 : ‖v (i : ZMod k) - o‖ ≤ Metric.diam (A : Set ℝ²) / 2 + 11 / 10 * √(Metric.diam (A : Set ℝ²)) := by
    rw [← dist_eq_norm]
    exact ho.outer _ (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem _)))
  have r3 : |‖v (i : ZMod k) - o‖ - radius A| ≤ ε / 3 * radius A := by
    rw [abs_le]
    rw [radius] at d4 ⊢
    constructor <;> linarith
  have e1 : inner ℝ (z - o) (e ψ) = inner ℝ (z - v (i : ZMod k)) (e ψ) + ‖v (i : ZMod k) - o‖ * Real.cos (φ i - ψ) := by
    have k1 : z - o = (z - v (i : ZMod k)) + (v (i : ZMod k) - o) := by abel
    rw [k1, inner_add_left]
    congr 1
    rw [hφ.polar i, real_inner_smul_left, inner_e_e, norm_smul, norm_e, norm_norm, mul_one]
  have e2 : |inner ℝ (z - v (i : ZMod k)) (e ψ)| ≤ ε / 3 * radius A := by
    refine (abs_inner_e_le _ _).trans ?_
    rw [← dist_eq_norm]
    exact hz.trans d2
  have e3 : |(‖v (i : ZMod k) - o‖ - radius A) * Real.cos (φ i - ψ)| ≤ ε / 3 * radius A := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans r3
  have e4 : |radius A * (Real.cos (φ i - ψ) - Real.cos (α i - π / 2 - ψ))| ≤ ε / 3 * radius A := by
    rw [abs_mul, abs_of_nonneg hR, mul_comm (ε / 3)]
    refine mul_le_mul_of_nonneg_left ?_ hR
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact (hφ.near i).trans d1
  rw [e1]
  have a2 := abs_le.1 e2
  have a3 := abs_le.1 e3
  have a4 := abs_le.1 e4
  rw [abs_le]
  constructor <;> linarith

/-- The position in the window of a point near a corner. -/
theorem near_wpos {ε a x : ℝ} {z : ℝ²} (h : ∀ ψ : ℝ, |inner ℝ (z - o) (e ψ) - radius A * Real.cos (a - π / 2 - ψ)| ≤ ε * radius A) :
    |wpos A o x z + radius A * Real.sin (a - π / 2 - x)| ≤ ε * radius A := by
  have h1 := h (x - π / 2)
  rwa [← wpos_inner A, show a - π / 2 - (x - π / 2) = a - π / 2 - x + π / 2 by ring, Real.cos_add_pi_div_two, mul_neg, sub_neg_eq_add] at h1

/-- The level in the window of a point near a corner. -/
theorem near_wlvl {ε a x : ℝ} {z : ℝ²} (h : ∀ ψ : ℝ, |inner ℝ (z - o) (e ψ) - radius A * Real.cos (a - π / 2 - ψ)| ≤ ε * radius A) :
    |wlvl A o x z + radius A - radius A * Real.cos (a - π / 2 - x)| ≤ ε * radius A := by
  rw [wlvl_inner]
  exact h x

/- ### Angles -/

/-- Reduction of an angle modulo `2π`. -/
theorem exists_reduced (ω : ℝ) : ∃ m : ℤ, |ω - 2 * π * m| ≤ π := by
  refine ⟨round (ω / (2 * π)), ?_⟩
  have h1 := abs_sub_round (ω / (2 * π))
  have h2 : ω - 2 * π * round (ω / (2 * π)) = 2 * π * (ω / (2 * π) - round (ω / (2 * π))) := by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * π)
  linarith

theorem sin_reduce (ω : ℝ) (m : ℤ) : Real.sin (ω - 2 * π * m) = Real.sin ω := by
  rw [mul_comm (2 * π)]
  exact Real.sin_sub_int_mul_two_pi ω m

theorem cos_reduce (ω : ℝ) (m : ℤ) : Real.cos (ω - 2 * π * m) = Real.cos ω := by
  rw [mul_comm (2 * π)]
  exact Real.cos_sub_int_mul_two_pi ω m

/-- The sine of half the width of a window. -/
theorem le_sin_half {ρ h : ℝ} (h1 : h ≤ 1 / 8) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) : ρ / 2 - h * ρ / 100 ≤ Real.sin (ρ / 2) := by
  have h2 := Real.sin_gt_sub_cube (x := ρ / 2) (by linarith)
  have h3 : ρ * ρ ≤ h / 10 * (1 / 80) := mul_le_mul ρ1 (by linarith) ρ0.le (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 ρ0.le
  have h5 : (ρ / 2) ^ 3 / 6 = ρ * ρ * ρ / 48 := by ring
  have h6 : 0 ≤ h * ρ := mul_nonneg (by linarith) ρ0.le
  rw [h5] at h2
  linarith

theorem le_sin {ρ t : ℝ} (ρ0 : 0 < ρ) (t1 : ρ / 2 ≤ t) (t2 : t ≤ π - ρ / 2) : Real.sin (ρ / 2) ≤ Real.sin t := by
  rcases le_total t (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h t1
  · rw [← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

/-- An angle away from `0` modulo `2π`, with a positive cosine. -/
theorem le_abs_sin {ρ ω : ℝ} (ρ0 : 0 < ρ) (hω : ∀ m : ℤ, ρ / 2 ≤ |ω - 2 * π * m|) (hc : 0 < Real.cos ω) : Real.sin (ρ / 2) ≤ |Real.sin ω| := by
  obtain ⟨m, hm⟩ := exists_reduced ω
  have h1 := hω m
  rw [← sin_reduce ω m, Real.abs_sin_eq_sin_abs_of_abs_le_pi hm]
  rw [← cos_reduce ω m, ← Real.cos_abs] at hc
  refine le_sin ρ0 h1 ?_
  by_contra hlt
  rw [not_le] at hlt
  have h2 : |ω - 2 * π * m| < π / 2 := by
    by_contra h3
    rw [not_lt] at h3
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le h3 (by linarith [pi_pos])]
  linarith

/- ### The cone of a window -/

/-- What the kept points of the window at `x` of width `ρ` fulfil. -/
def Cone (A : Finset ℝ²) (o : ℝ²) (S h ρ x : ℝ) (p : ℝ²) : Prop :=
  |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 ∧ -(4 * h * (radius A * ρ)) ≤ wlvl A o x p

/-- A point of the cone is at distance at least 1 from the rays from `o` at an angle `t ≥ ρ/2` to the axis. -/
theorem Cone.one_le {S h ρ x : ℝ} {p : ℝ²} (hp : Cone A o S h ρ x p) (h0 : 0 < h) (h1 : h ≤ 1 / 8) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) (hS0 : 0 ≤ S)
    (hS : S + 2 ≤ h * ρ / 10 * radius A) {c t : ℝ} (hc : |c| ≤ 1) (t1 : ρ / 2 ≤ t) (t2 : t ≤ π - ρ / 2) :
    1 ≤ (wlvl A o x p + radius A) * Real.sin t + wpos A o x p * c := by
  obtain ⟨p1, p2⟩ := hp
  have hh : 0 < h * ρ := mul_pos h0 ρ0
  have hR : 0 < radius A := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ h * ρ / 10) hcon
    linarith
  have s1 := (le_sin_half h1 ρ0 ρ1).trans (le_sin ρ0 t1 t2)
  have s2 : |wpos A o x p * c| ≤ radius A * ρ * (1 / 2 - h) + S + 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans p1
  have s3 := (abs_le.1 s2).1
  have hρ : ρ ≤ 1 / 80 := by linarith
  have u1 : h * ρ ≤ 1 / 640 := by
    calc h * ρ ≤ 1 / 8 * (1 / 80) := mul_le_mul h1 hρ ρ0.le (by norm_num)
      _ = _ := by norm_num
  have u2 : 0 ≤ ρ / 2 - h * ρ / 100 := by
    have := mul_le_mul_of_nonneg_right h1 ρ0.le
    linarith
  have u3 : radius A * (1 - 4 * (h * ρ)) * (ρ / 2 - h * ρ / 100) ≤ (wlvl A o x p + radius A) * Real.sin t :=
    mul_le_mul (by linarith) s1 u2 (by linarith [mul_le_mul_of_nonneg_left u1 hR.le])
  have u4 : ρ / 2 - 4 / 100 * (h * ρ) ≤ (1 - 4 * (h * ρ)) * (ρ / 2 - h * ρ / 100) := by
    have := mul_le_mul_of_nonneg_left hρ hh.le
    linarith [mul_nonneg hh.le hh.le]
  have u5 := mul_le_mul_of_nonneg_left u4 hR.le
  have u6 : 0 ≤ radius A * (h * ρ) := by positivity
  linarith

/-- Two cones whose axes are at an angle between `(ρ + ρ')/2` and `π/2`. -/
theorem cone_apart_aux {S h ρ ρ' x x' : ℝ} {p q : ℝ²} (hp : Cone A o S h ρ x p) (hq : Cone A o S h ρ' x' q) (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) (ρ0' : 0 < ρ') (ρ1' : ρ' ≤ h / 10) (hS0 : 0 ≤ S) (hS : S + 2 ≤ h * ρ / 10 * radius A)
    (hS' : S + 2 ≤ h * ρ' / 10 * radius A) (m : ℤ) (d1 : (ρ + ρ') / 2 ≤ x - x' - 2 * π * m) (d2 : x - x' - 2 * π * m ≤ π / 2) : 1 ≤ dist p q := by
  have hpi := Real.pi_gt_three
  have a1 := abs_inner_sub_le o p q (x - ρ / 2 + π / 2)
  have b1 := hp.one_le h0 h1 ρ0 ρ1 hS0 hS (c := -Real.cos (ρ / 2)) (t := ρ / 2) (by rw [abs_neg]; exact Real.abs_cos_le_one _) le_rfl (by linarith)
  have b2 := hq.one_le h0 h1 ρ0' ρ1' hS0 hS' (c := Real.cos (x - x' - 2 * π * m - ρ / 2)) (t := x - x' - 2 * π * m - ρ / 2)
    (Real.abs_cos_le_one _) (by linarith) (by linarith)
  have c1 : inner ℝ (p - o) (e (x - ρ / 2 + π / 2)) = (wlvl A o x p + radius A) * Real.sin (ρ / 2) + wpos A o x p * -Real.cos (ρ / 2) := by
    rw [inner_window A o x, show x - (x - ρ / 2 + π / 2) = ρ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
    ring
  have c2 : inner ℝ (q - o) (e (x - ρ / 2 + π / 2)) = -((wlvl A o x' q + radius A) * Real.sin (x - x' - 2 * π * m - ρ / 2) +
      wpos A o x' q * Real.cos (x - x' - 2 * π * m - ρ / 2)) := by
    have k1 : x' - (x - ρ / 2 + π / 2) = -(x - x' - 2 * π * m - ρ / 2 + π / 2) - 2 * π * m := by ring
    rw [inner_window A o x', k1, sin_reduce, cos_reduce, Real.sin_neg, Real.cos_neg, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring
  rw [c1, c2] at a1
  have a2 := (abs_le.1 a1).2
  linarith

/-- **(iv) Two windows that don't meet are apart.** -/
theorem cone_apart {S h ρ ρ' x x' : ℝ} {p q : ℝ²} (hp : Cone A o S h ρ x p) (hq : Cone A o S h ρ' x' q) (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) (ρ0' : 0 < ρ') (ρ1' : ρ' ≤ h / 10) (hS0 : 0 ≤ S) (hS : S + 2 ≤ h * ρ / 10 * radius A)
    (hS' : S + 2 ≤ h * ρ' / 10 * radius A) (hx : ∀ m : ℤ, (ρ + ρ') / 2 ≤ |x - x' - 2 * π * m|) : 1 ≤ dist p q := by
  have hpi := Real.pi_gt_three
  obtain ⟨m, hm⟩ := exists_reduced (x - x')
  have hxm := hx m
  rcases le_total |x - x' - 2 * π * m| (π / 2) with hn | hf
  · rcases le_total 0 (x - x' - 2 * π * m) with hs | hs
    · rw [abs_of_nonneg hs] at hxm hn
      exact cone_apart_aux hp hq h0 h1 ρ0 ρ1 ρ0' ρ1' hS0 hS hS' m hxm hn
    · rw [abs_of_nonpos hs] at hxm hn
      rw [dist_comm]
      refine cone_apart_aux hq hp h0 h1 ρ0' ρ1' ρ0 ρ1 hS0 hS' hS (-m) ?_ ?_ <;> push_cast <;> linarith
  · -- the axes are at an angle of 90° or more
    have hc : Real.cos (x - x') ≤ 0 := by
      rw [← cos_reduce _ m, ← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hf (by linarith)
    have hc' : Real.cos (x' - x) ≤ 0 := by rwa [← Real.cos_neg, neg_sub]
    have b1 := hp.one_le h0 h1 ρ0 ρ1 hS0 hS (c := -Real.sin (x - x')) (t := π / 2) (by rw [abs_neg]; exact Real.abs_sin_le_one _) (by linarith)
      (by linarith)
    have b2 := hq.one_le h0 h1 ρ0' ρ1' hS0 hS' (c := -Real.sin (x' - x)) (t := π / 2) (by rw [abs_neg]; exact Real.abs_sin_le_one _) (by linarith)
      (by linarith)
    have l1 := hp.one_le h0 h1 ρ0 ρ1 hS0 hS (c := 0) (t := π / 2) (by simp) (by linarith) (by linarith)
    have l2 := hq.one_le h0 h1 ρ0' ρ1' hS0 hS' (c := 0) (t := π / 2) (by simp) (by linarith) (by linarith)
    rw [Real.sin_pi_div_two, mul_one] at b1 b2 l1 l2
    rw [mul_zero, add_zero] at l1 l2
    have a1 := (abs_le.1 (abs_inner_sub_le o p q x)).2
    have a2 := (abs_le.1 (abs_inner_sub_le o p q x')).1
    rw [← wlvl_inner A o x p, inner_window A o x' x q] at a1
    rw [← wlvl_inner A o x' q, inner_window A o x x' p] at a2
    have n1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ wlvl A o x p + radius A) hc
    have n2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ wlvl A o x' q + radius A) hc'
    linarith

/- ### The blocks -/

/-- A point of a block is near its first corner. -/
theorem dist_corner_le {N j : ℕ} {B η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 8) (hB : 0 ≤ B) {p : ℝ²} (p1 : 1 ≤ bf v α N η j p 0) (p2 : bf v α N η j p 0 ≤ N - 1)
    (p3 : -B ≤ bf v α N η j p 1) (p4 : bf v α N η j p 1 ≤ 0) : dist p (bv v N j) ≤ N + B + 8 := by
  rw [RimBlock.bf_zero] at p1 p2
  rw [RimBlock.bf_one] at p3 p4
  rw [dist_eq_norm]
  have h := norm_le_frame (bd α N j) (p - bv v N j) (a := N) (b := B + 1) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  linarith

/-- **(i) A block off the window is apart from what is kept in it.** `a` is the direction of the first side of the block. -/
theorem rim_apart {S h ρ x a : ℝ} {p q : ℝ²} (h0 : 0 < h) (h1 : h ≤ 1 / 8) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10) (hS0 : 0 ≤ S)
    (hS : S + 2 ≤ h * ρ / 10 * radius A) (hp : ∀ ψ : ℝ, |inner ℝ (p - o) (e ψ) - radius A * Real.cos (a - π / 2 - ψ)| ≤ h * ρ / 10 * radius A)
    (ha : ∀ m : ℤ, ρ / 2 ≤ |a - π / 2 - x - 2 * π * m|) (hq : Cone A o S h ρ x q) : 1 ≤ dist p q := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q1, q2⟩ := hq
  have hh : 0 < h * ρ := mul_pos h0 ρ0
  have hR : 0 < radius A := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ h * ρ / 10) hcon
    linarith
  have u1 : h * ρ ≤ 1 / 640 := by
    calc h * ρ ≤ 1 / 8 * (1 / 80) := mul_le_mul h1 (by linarith) ρ0.le (by norm_num)
      _ = _ := by norm_num
  have u2 := mul_le_mul_of_nonneg_left u1 hR.le
  have a1 := abs_le.1 (abs_inner_sub_le o p q (x - π / 2))
  have a2 := abs_le.1 (abs_inner_sub_le o p q x)
  rw [← wpos_inner A, ← wpos_inner A] at a1
  rw [← wlvl_inner A, ← wlvl_inner A] at a2
  have b1 := abs_le.1 (near_wpos (x := x) hp)
  have b2 := abs_le.1 (near_wlvl (x := x) hp)
  have q3 := abs_le.1 q1
  have hc : 0 < Real.cos (a - π / 2 - x) := by
    have : 0 < radius A * Real.cos (a - π / 2 - x) := by linarith
    exact pos_of_mul_pos_right this hR.le
  have s1 := (le_sin_half h1 ρ0 ρ1).trans (le_abs_sin ρ0 ha hc)
  have s2 := mul_le_mul_of_nonneg_left s1 hR.le
  have s3 : radius A * |Real.sin (a - π / 2 - x)| ≤ radius A * ρ * (1 / 2 - h) + 2 * (h * ρ / 10 * radius A) := by
    rw [← abs_of_pos hR, ← abs_mul, abs_of_pos hR, abs_le]
    constructor <;> linarith
  have u3 : 0 < radius A * (h * ρ) := by positivity
  linarith

/-- **(ii) A block well inside the window lies in it, near the rim.** -/
theorem rim_inside {h ρ x a : ℝ} {z : ℝ²} (h0 : 0 < h) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ h / 10)
    (hz : ∀ ψ : ℝ, |inner ℝ (z - o) (e ψ) - radius A * Real.cos (a - π / 2 - ψ)| ≤ h * ρ / 10 * radius A)
    (ha : ∃ m : ℤ, |a - π / 2 - x - 2 * π * m| ≤ ρ * (1 / 2 - 2 * h)) :
    |wpos A o x z| ≤ radius A * ρ * (1 / 2 - h) ∧ -(h / 4 * (radius A * ρ)) ≤ wlvl A o x z := by
  obtain ⟨m, hm⟩ := ha
  have hR : 0 ≤ radius A := by
    rw [radius]
    linarith [Metric.diam_nonneg (s := (A : Set ℝ²))]
  have hh : 0 < h * ρ := mul_pos h0 ρ0
  have u3 : 0 ≤ radius A * (h * ρ) := by positivity
  have b1 := abs_le.1 (near_wpos (x := x) hz)
  have b2 := abs_le.1 (near_wlvl (x := x) hz)
  have s1 : |radius A * Real.sin (a - π / 2 - x)| ≤ radius A * (ρ * (1 / 2 - 2 * h)) := by
    rw [abs_mul, abs_of_nonneg hR, ← sin_reduce _ m]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hm) hR
  have s2 := abs_le.1 s1
  have c1 : 1 - h * ρ / 80 ≤ Real.cos (a - π / 2 - x) := by
    rw [← cos_reduce _ m]
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    have k1 : |a - π / 2 - x - 2 * π * m| ≤ ρ / 2 := by linarith
    have k2 := sq_le_sq' (abs_le.1 k1).1 (abs_le.1 k1).2
    have k3 := mul_le_mul_of_nonneg_right ρ1 ρ0.le
    linarith [sq ρ, div_pow ρ 2 2]
  have c2 := mul_le_mul_of_nonneg_left c1 hR
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · linarith

/-- **(iii) The sides of the blocks inside a window** are at most as many as the corners there. -/
theorem rim_count (h : Hoop A k v) (hα : IsAngles k v α) {N : ℕ} (hN : 0 < N) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < k / N) {G : Finset ℝ²}
    (hG : ∀ j ∈ J, ∀ z ∈ A, z ∈ frontier (hull A) → dist z (bv v N j) ≤ N → z ∈ G) : N * J.card ≤ G.card := by
  have hc : (J ×ˢ Finset.range N).card = N * J.card := by rw [Finset.card_product, Finset.card_range, mul_comm]
  rw [← hc]
  have hlt : ∀ j ∈ J, ∀ i < N, j * N + i < k := fun j hj i hi => by
    have h1 : (j + 1) * N ≤ k := (Nat.mul_le_mul_right N (hJ j hj)).trans (Nat.div_mul_le_self k N)
    have h2 : (j + 1) * N = j * N + N := Nat.succ_mul j N
    omega
  refine Finset.card_le_card_of_injOn (fun p => v ((p.1 * N + p.2 : ℕ) : ZMod k)) ?_ ?_
  · intro p hp
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    rw [Finset.mem_range] at p2
    refine Finset.mem_coe.2 (hG p.1 p1 _ (h.mem _) (h.segment_subset_frontier _ (left_mem_segment ℝ _ _)) ?_)
    have h1 := cov_norm_chord hα ((p.1 * N : ℕ) : ℤ) p.2
    have h2 : (((p.1 * N : ℕ) : ℤ) + (p.2 : ℤ) : ℤ) = ((p.1 * N + p.2 : ℕ) : ℤ) := by push_cast; ring
    rw [h2, Int.cast_natCast (R := ZMod k) (p.1 * N + p.2)] at h1
    rw [dist_eq_norm]
    refine le_trans h1 ?_
    exact_mod_cast p2.le
  · intro p hp q hq hpq
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    obtain ⟨q1, q2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hq)
    rw [Finset.mem_range] at p2 q2
    have h1 := h.inj hpq
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ p1 _ p2), Nat.mod_eq_of_lt (hlt _ q1 _ q2)] at h1
    have h3 : ∀ j i : ℕ, i < N → (j * N + i) / N = j := fun j i hi => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hi, Nat.zero_add]
    have h4 : p.1 = q.1 := by rw [← h3 p.1 p.2 p2, h1, h3 q.1 q.2 q2]
    rw [h4] at h1
    exact Prod.ext h4 (Nat.add_left_cancel h1)

end RimWin

open RimWin

/-- **Windows and blocks of the rim**: blocks off a window are apart from the points kept in it, blocks well inside lie in it near the rim and have at most as many sides as
there are corners, and two disjoint windows are apart. -/
theorem windowRim : WindowRim := by
  intro N B S h hN4 hB hS0 h0 h1 ρ ρ' ρ0 ρ1 ρ0' ρ1'
  have hε : 0 < h * ρ / 10 := by positivity
  have hε' : 0 < h * ρ' / 10 := by positivity
  obtain ⟨D₁, hD1, hD2⟩ := corner_near (M := N + B + 8) hε
  refine ⟨max D₁ (max (2 * (S + 2) / (h * ρ / 10)) (2 * (S + 2) / (h * ρ' / 10))), hD1.trans (le_max_left _ _), ?_⟩
  intro A k v α o φ hA hα ho hφ hD x
  have near : ∀ (j : ℕ) (z : ℝ²), dist z (bv v N j) ≤ N + B + 8 → ∀ ψ : ℝ,
      |inner ℝ (z - o) (e ψ) - radius A * Real.cos (bd α N j - π / 2 - ψ)| ≤ h * ρ / 10 * radius A := fun j z hz =>
    hD2 A k v α o φ hA ho hφ ((le_max_left _ _).trans hD) ((j * N : ℕ) : ℤ) z hz
  have hS : S + 2 ≤ h * ρ / 10 * radius A := le_mul_radius hε (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  have hS' : S + 2 ≤ h * ρ' / 10 * radius A := le_mul_radius hε' (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η hη0 hη j hj p q p1 p2 p3 p4 q1 q2
    exact rim_apart h0 h1 ρ0 ρ1 hS0 hS (near j p (dist_corner_le hη0 hη hB p1 p2 p3 p4)) hj ⟨q1, q2⟩
  · intro j hj z hz
    exact rim_inside h0 ρ0 ρ1 (near j z (by linarith)) hj
  · intro J hJ G hG
    refine rim_count hA hα (by omega) (fun j hj => (hJ j hj).1) fun j hj z hzA hzf hz => ?_
    obtain ⟨z1, z2⟩ := rim_inside (x := x) h0 ρ0 ρ1 (near j z (by linarith)) (hJ j hj).2
    exact hG z hzA hzf z1 z2
  · intro x' hx' p q p1 p2 q1 q2
    exact cone_apart ⟨p1, p2⟩ ⟨q1, q2⟩ h0 h1 ρ0 ρ1 ρ0' ρ1' hS0 hS hS' hx'

end

end Exchange

end E99Hoop
