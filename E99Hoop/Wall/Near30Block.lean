module

public import E99Hoop.Wall.Near30Rim

@[expose] public section

/-!
# Walls near 30°, part 5: one block

This takes the place of Lemma X3 (Section 9.1.1). The lattice is `unitLattice (π/6 + x) 0`, `x` small against the length `W` of a block and all depths (`Sm x R η`: `x R` is
small against `η`). Over the block `[c, c + W)` one takes the lattice at and below a line through a site `q`, and above it a finite set `U` (`Blk`).

* `rim_block`: `U` is the upper part of a rim structure of the right height, moved along the wall only; the lattice line is lower than the line of the rim structure
  by about `4η`, which makes up for the turn by `x`. Cost at most `c_* + 12η`.
* `bare_block`: `U` is empty, the line is the first one at depth about `2η` or more. Cost `C0 + gap + O(η)`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Near30

noncomputable section

/-- The tilt `x` is small against the size `R`. -/
structure Sm (x R η : ℝ) : Prop where
  half : 1 / 2 ≤ Real.cos x
  sin : |Real.sin x| * R ≤ η / 8
  cos : (1 - Real.cos x) * R ≤ η / 8
  abs : |x| * R ≤ η / 8

theorem sm_of {x R η : ℝ} (hη1 : η ≤ 1) (hR : 1 ≤ R) (hx : |x| ≤ η / (8 * R)) : Sm x R η := by
  have hR0 : 0 < R := by linarith
  have h1 : |x| * R ≤ η / 8 := by
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  have h0 := abs_nonneg x
  have h2 : |x| ≤ 1 / 8 := by nlinarith
  have h3 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h4 : x ^ 2 = |x| * |x| := by rw [← sq, sq_abs]
  have h5 : 1 - Real.cos x ≤ |x| := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, h1⟩
  · exact (mul_le_mul_of_nonneg_right Real.abs_sin_le_abs hR0.le).trans h1
  · exact (mul_le_mul_of_nonneg_right h5 hR0.le).trans h1

theorem cross_e (x : ℝ) (v : ℝ²) : cross (e x) v = Real.cos x * v 1 - Real.sin x * v 0 := by
  simp [cross]

/-- Heights seen along the lines and along the wall differ by little. -/
theorem Sm.height {x R η : ℝ} (h : Sm x R η) (hR : 1 ≤ R) {v : ℝ²} (h0 : |v 0| ≤ R) (h1 : |cross (e x) v| ≤ R) : |v 1 - cross (e x) v| ≤ η / 2 := by
  have hc := Real.cos_le_one x
  have h2 : |Real.sin x * v 0| ≤ η / 8 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans h.sin
  have hη : 0 ≤ η / 8 := (abs_nonneg _).trans h2
  have e1 := cross_e x v
  have e2 : Real.cos x * v 1 = cross (e x) v + Real.sin x * v 0 := by linarith
  have h3 : Real.cos x * |v 1| ≤ R + η / 8 := by
    rw [← abs_of_nonneg (show 0 ≤ Real.cos x by linarith [h.half]), ← abs_mul, e2]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have h4 : |v 1| ≤ 2 * R + η / 4 := by nlinarith [h.half, abs_nonneg (v 1)]
  have h5 : (1 - Real.cos x) * |v 1| ≤ (1 - Real.cos x) * (2 * R + η / 4) := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : (1 - Real.cos x) * η ≤ 1 / 2 * η := mul_le_mul_of_nonneg_right (by linarith [h.half]) (by linarith)
  have h7 : |(1 - Real.cos x) * v 1| ≤ 3 * η / 8 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - Real.cos x by linarith)]
    linarith [h.cos]
  have e3 : v 1 - cross (e x) v = (1 - Real.cos x) * v 1 + Real.sin x * v 0 := by linarith
  rw [e3]
  exact (abs_add_le _ _).trans (by linarith)

theorem Sm.low {x R η : ℝ} (h : Sm x R η) {v : ℝ²} (h0 : |v 0| ≤ R) (h1 : cross (e x) v ≤ 0) : v 1 ≤ η / 4 := by
  have h2 : |Real.sin x * v 0| ≤ η / 8 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans h.sin
  have hη : 0 ≤ η / 8 := (abs_nonneg _).trans h2
  have h3 := le_abs_self (Real.sin x * v 0)
  rw [cross_e] at h1
  nlinarith [h.half]

theorem Sm.up {x R η : ℝ} (h : Sm x R η) (hη : η ≤ 1) {v : ℝ²} (h0 : |v 0| ≤ R) (h1 : 1 / 2 ≤ cross (e x) v) : 0 ≤ v 1 := by
  have h2 : |Real.sin x * v 0| ≤ η / 8 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans h.sin
  have h3 := neg_abs_le (Real.sin x * v 0)
  rw [cross_e] at h1
  nlinarith [h.half]

/-- Every line has a site within 1 of every abscissa. -/
theorem line_site {x : ℝ} (hx : 1 / 2 ≤ Real.cos x) (o : ℝ²) (k : ℤ) (a : ℝ) :
    ∃ q ∈ unitLattice (π / 6 + x) o, cross (e x) (q - o) = k / 2 ∧ |q 0 - a| ≤ 1 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hr : 0 < √3 * Real.cos x := by positivity
  have hr2 : √3 * Real.cos x ≤ 2 := by nlinarith [Real.cos_le_one x]
  set p := o + (k : ℝ) • e (π / 6 + x) with hp
  set n := round ((a - p 0) / (√3 * Real.cos x)) with hn
  refine ⟨p + ((n : ℤ) : ℝ) • (√3 • e x), ?_, ?_, ?_⟩
  · refine add_mem_unitLattice ⟨k, 0, by rw [hp]; simp⟩ ?_
    rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem (along_mem x) n
  · rw [hp, add_assoc, add_sub_cancel_left, cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right, cross_dir, cross_self]
    ring
  · have h1 := abs_sub_round ((a - p 0) / (√3 * Real.cos x))
    rw [← hn] at h1
    have e1 : (p + ((n : ℤ) : ℝ) • (√3 • e x)) 0 - a = -((a - p 0) / (√3 * Real.cos x) - n) * (√3 * Real.cos x) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul]
      field_simp
      ring
    rw [e1, abs_mul, abs_neg, abs_of_pos hr]
    nlinarith

/-- **One block** over `[c, c + W)`: the lattice at and below the line through `q`, and the finite set `U` above it. -/
structure Blk (x T η c W : ℝ) (U : Set ℝ²) (q : ℝ²) : Prop where
  site : q ∈ unitLattice (π / 6 + x) 0
  qcol : c ≤ q 0 ∧ q 0 ≤ c + W
  qup : q 1 ≤ -η
  qlow : -T + η ≤ q 1
  fin : U.Finite
  ucol : ∀ u ∈ U, c + 1 ≤ u 0 ∧ u 0 ≤ c + W - 1
  udep : ∀ u ∈ U, -T ≤ u 1 ∧ u 1 ≤ 0
  sep : Sep U
  far : ∀ u ∈ U, ∀ p ∈ unitLattice (π / 6 + x) 0, cross (e x) (p - q) ≤ 0 → 1 ≤ dist u p

/-- The turn by `x` moves the vectors of length at most `R` by at most `η/8`. -/
theorem Sm.turn {x R η : ℝ} (h : Sm x R η) {v : ℝ²} (hv : ‖v‖ ≤ R) : ‖rot (-x) v - v‖ ≤ η / 8 := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hv (abs_nonneg x)).trans h.abs)
  refine le_of_sq_le_sq ?_ (by positivity)
  have e1 : ‖rot (-x) v - v‖ ^ 2 = (2 - 2 * Real.cos x) * ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp only [rot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq x
  rw [e1, mul_pow, sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem turn_mem {x : ℝ} {v : ℝ²} (hv : v ∈ latVec (π / 6 + x)) : rot (-x) v ∈ latVec (π / 6) := by
  obtain ⟨a, b, rfl⟩ := hv
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_smul, rot_smul, rot_e, rot_e, show π / 6 + x + -x = π / 6 by ring, show π / 6 + x + π / 3 + -x = π / 6 + π / 3 by ring]

theorem turn_one (x : ℝ) (v : ℝ²) : rot (-x) v 1 = cross (e x) v := by
  rw [cross_e]
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- **The cut**: a site `o' + v` of the exact lattice above the line of `o'`, and a site `q + w` of the turned lattice at or below the line of `q`, where `o'` stands
`δ` above `q`, `3η ≤ δ`: they are at distance at least 1. -/
theorem cut_far {x R η δ : ℝ} (h : Sm x R η) (hη : 0 < η) (hδ : 3 * η ≤ δ) {v w : ℝ²} (hv : v ∈ latVec (π / 6)) (hv0 : 0 < v 1)
    (hw : w ∈ latVec (π / 6 + x)) (hw0 : cross (e x) w ≤ 0) (hwR : ‖w‖ ≤ R) : 1 ≤ ‖v + !₂[0, δ] - w‖ := by
  set z := v - rot (-x) w with hz
  have hzm : z ∈ latVec (π / 6 + 0) := by
    rw [add_zero]
    exact sub_mem hv (turn_mem hw)
  have hz1 : 0 < z 1 := by
    rw [hz, PiLp.sub_apply, turn_one]
    linarith
  obtain ⟨k, hk⟩ := cross_latVec hzm
  rw [cross_e, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero] at hk
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℝ) < k := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast this
    exact_mod_cast this
  have hz0 : z ≠ 0 := fun h0 => by
    rw [h0] at hz1
    simp at hz1
  have hzn := one_le_norm_of_mem_latVec hzm hz0
  have h1 : 1 + δ / 4 ≤ ‖z + !₂[0, δ]‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h2 := norm_sq_eq z
    have h3 : (1 : ℝ) ≤ ‖z‖ ^ 2 := one_le_pow₀ hzn
    rw [norm_sq_eq]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  have h2 := h.turn hwR
  have e1 : z + !₂[0, δ] = (v + !₂[0, δ] - w) - (rot (-x) w - w) := by
    rw [hz]
    abel
  rw [e1] at h1
  have h3 := norm_sub_le (v + !₂[0, δ] - w) (rot (-x) w - w)
  linarith

theorem norm_le_coords {v : ℝ²} {A B : ℝ} (h0 : |v 0| ≤ A) (h1 : |v 1| ≤ B) : ‖v‖ ≤ A + B := by
  have a0 := abs_nonneg (v 0)
  have a1 := abs_nonneg (v 1)
  refine (?_ : ‖v‖ ≤ |v 0| + |v 1|).trans (add_le_add h0 h1)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq, ← sq_abs (v 0), ← sq_abs (v 1)]
  nlinarith

theorem abs_zero_le (v : ℝ²) : |v 0| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq]
  linarith [sq_nonneg (v 1)]

theorem abs_one_le (v : ℝ²) : |v 1| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq]
  linarith [sq_nonneg (v 0)]

/-- A point of a rim structure above its line, moved along the wall, against the turned lattice at and below the line of `q`, about `4η` lower. -/
theorem rim_far {x R η T N D' : ℝ} (hx : Sm x R η) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hD'T : D' + 1 ≤ T) (hR : N + T + 10 ≤ R) (hN : 1 ≤ N) {P' : Set ℝ²}
    {o' q t u p : ℝ²} (hP' : RimSet P' o' D') (hq : q ∈ unitLattice (π / 6 + x) 0) (hq1 : -η ≤ q 1 + D' + 4 * η) (hq2 : q 1 + D' + 4 * η ≤ η)
    (t0 : t 0 = q 0 - o' 0) (t1 : t 1 = 0) (h0 : u ∈ P') (h3 : -D' < u 1) (hu0 : |(u + t) 0 - q 0| ≤ N / 2 + 1)
    (hp : p ∈ unitLattice (π / 6 + x) 0) (hpq : cross (e x) (p - q) ≤ 0) : 1 ≤ dist (u + t) p := by
  by_contra hlt
  rw [not_le, dist_eq_norm] at hlt
  have hun := hP'.neg u h0
  have hu1 : |(u + t) 1 - q 1| ≤ T := by
    rw [PiLp.add_apply, t1, abs_le]
    constructor <;> linarith
  have huq : ‖u + t - q‖ ≤ N / 2 + 1 + T := norm_le_coords hu0 hu1
  have hpqR : ‖p - q‖ ≤ R := by
    have e1 : p - q = (u + t - q) - (u + t - p) := by abel
    rw [e1]
    exact (norm_sub_le _ _).trans (by linarith)
  have hp1 := hx.low ((abs_zero_le _).trans hpqR) hpq
  rw [PiLp.sub_apply] at hp1
  by_cases hcase : u 1 < -D' + 2
  · have huL : u ∈ unitLattice (π / 6) o' := (hP'.lat u hcase).1 h0
    have hv : u - o' ∈ latVec (π / 6) := sub_mem_latVec huL (self_mem_unitLattice _ _)
    have hw : p - q ∈ latVec (π / 6 + x) := sub_mem_latVec hp hq
    have h4 := cut_far hx hη (δ := -D' - q 1) (by linarith) hv (by rw [PiLp.sub_apply, hP'.height]; linarith) hw hpq hpqR
    have e1 : u - o' + !₂[0, -D' - q 1] - (p - q) = u + t - p := by
      apply ext2
      · simp only [PiLp.sub_apply, PiLp.add_apply, t0, Matrix.cons_val_zero]
        ring
      · simp only [PiLp.sub_apply, PiLp.add_apply, t1, hP'.height, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
    rw [e1] at h4
    linarith
  · rw [not_lt] at hcase
    have h4 := (le_abs_self _).trans (abs_one_le (u + t - p))
    rw [PiLp.sub_apply, PiLp.add_apply, t1] at h4
    linarith

/-- The site `q` of the turned lattice near the abscissa `a`, on the line at height about `-d`. -/
theorem q_height {x R η d a : ℝ} (hx : Sm x R η) (hR : 1 ≤ R) (hd0 : 0 ≤ d) (hd : d ≤ R) {q : ℝ²} (hqa : |q 0 - a| ≤ 1)
    (hq : cross (e x) q + a * Real.sin x = -d) : |q 1 + d| ≤ η / 2 := by
  have e1 : cross (e x) (q - !₂[a, 0]) = -d := by
    rw [cross_e] at hq ⊢
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have h1 := hx.height hR (v := q - !₂[a, 0]) (by
    simp only [PiLp.sub_apply, Matrix.cons_val_zero]
    exact hqa.trans hR) (by
    rw [e1, abs_neg, abs_of_nonneg hd0]
    exact hd)
  rw [e1] at h1
  simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  rwa [show q 1 + d = q 1 - 0 - -d by ring]

theorem rim_arith {N D j n n' η q1 cs : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hj : 0 ≤ j) (hcs : 0 ≤ cs) (hN : 1 ≤ N)
    (hcount : N * (D + C0 - cs - 4 * η) ≤ √3 / 2 * n) (h1 : n + j * (N - 1) ≤ n') (hq1 : -η ≤ q1 + (D + j * (√3 / 2)) + 4 * η)
    (hNη : 14 * (D + j + 3) + j ≤ N * η) : (N + 14) * (C0 - q1 + η) - √3 / 2 * n' ≤ (cs + 12 * η) * (N + 14) := by
  have h30 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ √3 / 2 by positivity)
  have h3 : j * (√3 / 2) ≤ j * 1 := mul_le_mul_of_nonneg_left (by linarith) hj
  have hC := C0_lt
  have e1 : √3 / 2 * (n + j * (N - 1)) = √3 / 2 * n + N * (j * (√3 / 2)) - j * (√3 / 2) := by ring
  rw [e1] at h2
  have h4 : (N + 14) * (C0 - q1 + η) ≤ (N + 14) * (C0 + (D + j * (√3 / 2)) + 6 * η) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : (N + 14) * (C0 + (D + j * (√3 / 2)) + 6 * η) =
      N * (D + C0 - cs - 4 * η) + N * (j * (√3 / 2)) + N * cs + 10 * (N * η) + 14 * (C0 + (D + j * (√3 / 2)) + 6 * η) := by ring
  have h6 : (cs + 12 * η) * (N + 14) = N * cs + 12 * (N * η) + 14 * cs + 168 * η := by ring
  have h7 : 0 ≤ N * η := by positivity
  rw [h6]
  linarith

/-- **A block of the second kind**: a rim structure of the right height over the lattice. -/
theorem rim_block {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hc0 : 0 ≤ cStar) : ∃ T : ℝ, 10 ≤ T ∧ ∀ M : ℝ, ∃ W : ℝ, M ≤ W ∧ 1 ≤ W ∧
    ∀ x R : ℝ, W + T + 10 ≤ R → Sm x R η → ∀ c : ℝ, ∃ (U : Set ℝ²) (q : ℝ²), Blk x T η c W U q ∧
      W * (C0 - q 1 + η) - √3 / 2 * U.ncard ≤ (cStar + 12 * η) * W := by
  have h30 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  obtain ⟨P, o, D, hP, hD, hlong⟩ := exists_rimSet hη
  obtain ⟨J, hJ⟩ := heights (show 0 < η / 2 by linarith)
  set T : ℝ := D + J + 10 with hT
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine ⟨T, by linarith, fun M => ?_⟩
  obtain ⟨s, N, hMN, hcount⟩ := hlong (max (max M 1) ((14 * (T + 2) + J) / η))
  have hN1 : 1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hMN
  have hNM : M ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hMN
  have hNη : 14 * (T + 2) + J ≤ N * η := by
    have := (le_max_right _ _).trans hMN
    rwa [div_le_iff₀ hη] at this
  refine ⟨N + 14, by linarith, by linarith, fun x R hR hx c => ?_⟩
  set a := c + (N + 14) / 2 with ha
  obtain ⟨j, hj, l, hl⟩ := hJ (a * Real.sin x + D + 4 * η)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  obtain ⟨P', o₀, hP', hcard⟩ := rows hP hD j
  set D' := D + j * (√3 / 2) with hD'
  have hD'3 : 3 ≤ D' := by
    have : 0 ≤ (j : ℝ) * (√3 / 2) := by positivity
    linarith
  have hD'T : D' ≤ D + J := by
    have : (j : ℝ) * (√3 / 2) ≤ j * 1 := mul_le_mul_of_nonneg_left (by linarith) hj0
    linarith
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  -- the site `q` of the turned lattice, `4η` lower than the line of the rim structure
  obtain ⟨q, hq, hql, hqa⟩ := line_site hx.half (0 : ℝ²) (-l) a
  rw [sub_zero] at hql
  push_cast at hql
  have hqh := q_height (d := -(-(l : ℝ) / 2 + a * Real.sin x)) hx (by linarith) (by linarith) (by linarith) hqa (by rw [hql]; ring)
  obtain ⟨hqa1, hqa2⟩ := abs_le.1 hqa
  obtain ⟨hq1, hq2⟩ := abs_le.1 hqh
  replace hq1 : -η ≤ q 1 + D' + 4 * η := by linarith
  replace hq2 : q 1 + D' + 4 * η ≤ η := by linarith
  -- a site of the rim structure's lattice on its line, near the middle of its stretch
  obtain ⟨o', ho', hol, hoa⟩ := line_site (x := 0) (by simp; norm_num) o₀ 0 (s + j / 2 + N / 2)
  rw [add_zero] at ho'
  obtain ⟨hoa1, hoa2⟩ := abs_le.1 hoa
  have ho1 : o' 1 = -D' := by
    rw [cross_e, Real.cos_zero, Real.sin_zero, PiLp.sub_apply, hP'.height] at hol
    push_cast at hol
    linarith
  have hP2 : RimSet P' o' D' := ⟨hP'.sep, hP'.neg, hP'.row, ho1, by rw [unitLattice_eq_of_mem ho']; exact hP'.lat⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ², t = !₂[q 0 - o' 0, 0] := ⟨_, rfl⟩
  have t0 : t 0 = q 0 - o' 0 := by rw [ht]; rfl
  have t1 : t 1 = 0 := by rw [ht]; rfl
  have hinj : Function.Injective fun p : ℝ² => p + t := fun p q h => add_right_cancel h
  refine ⟨(fun p => p + t) '' top P' D' (s + j / 2) N, q, ⟨hq, ⟨by linarith, by linarith⟩, by linarith, by linarith,
    (top_finite hP'.sep hP'.neg D' (s + j / 2) N).image _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, ⟨-, h1, h2, -⟩, rfl⟩
    rw [PiLp.add_apply, t0]
    constructor <;> linarith
  · rintro _ ⟨u, ⟨h0, -, -, h3⟩, rfl⟩
    rw [PiLp.add_apply, t1]
    have := hP'.neg u h0
    constructor <;> linarith
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ hne
    rw [dist_add_right]
    exact hP'.sep u hu.1 u' hu'.1 fun h => hne (by rw [h])
  · rintro _ ⟨u, ⟨h0, h1, h2, h3⟩, rfl⟩ p hp hpq
    refine rim_far (N := N) (T := T) hx hη hη1 (by linarith) (by linarith) hN1 hP2 hq hq1 hq2 t0 t1 h0 h3 ?_ hp hpq
    rw [PiLp.add_apply, t0, abs_le]
    constructor <;> linarith
  · rw [Set.ncard_image_of_injective _ hinj]
    exact rim_arith hη hη1 hj0 hc0 hN1 hcount (hcard s N (by linarith)) hq1 (by linarith)

/-- **A block of the first kind**: the bare lattice. The gap is `φ/2` up to `4η`, with `φ` the fractional part of a linear function of the middle of the block. -/
theorem bare_block {η x R T W : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hT : 10 ≤ T) (hW : 2 ≤ W) (hR : W + T + 10 ≤ R) (hx : Sm x R η) (c : ℝ) :
    ∃ q : ℝ², Blk x T η c W ∅ q ∧ -q 1 ≤ Int.fract (-(2 * (c + W / 2) * Real.sin x + 4 * η)) / 2 + 3 * η := by
  set a := c + W / 2 with ha
  set y := 2 * a * Real.sin x + 4 * η with hy
  have f0 := Int.fract_nonneg (-y)
  have f1 := Int.fract_lt_one (-y)
  have f2 := Int.floor_add_fract (-y)
  obtain ⟨q, hq, hql, hqa⟩ := line_site hx.half (0 : ℝ²) ⌊-y⌋ a
  rw [sub_zero] at hql
  obtain ⟨hqa1, hqa2⟩ := abs_le.1 hqa
  have h1 := q_height (d := Int.fract (-y) / 2 + 2 * η) hx (by linarith) (by linarith) (by linarith) hqa (by rw [hql]; linarith)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  exact ⟨q, ⟨hq, ⟨by linarith, by linarith⟩, by linarith, by linarith, Set.finite_empty, by simp, by simp, by intro p hp; simp at hp, by simp⟩, by linarith⟩

end

end E99Hoop.Near30
