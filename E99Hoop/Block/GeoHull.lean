module

public import E99Hoop.Block.GeoDefs
public import E99Hoop.Rim.Hull

@[expose] public section

/-!
# The corners near a run at the scale `√D`, and the hull there (Lean push HBLK, helper A)

* `Ge.near`: for large `n` all sides within `M √D` numbers of the last corner `o n` of the run have directions within `κ` of `φ + 180°`, their corners have polar angles near `φ + 90°`, and the corner `j`
  lies within `κ √D` of `o n + (a + N - j) • e φ`.
* `Ge.chain_abs`: a sequence of points whose steps are within `κ` of `u`.
* `hullLocal : HullLocal`.

Used: `Rim/Hull.lean` (push HFLAT: `mem_of_under`, `exists_at_pos`, `RimData.turn_le`, `radius_bounds`, `side_normal`), `Price/Coords.lean` (push HPRICE).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Ge

/- ### Vectors in a frame -/

theorem inner_frame (φ : ℝ) (v w : ℝ²) :
    (inner ℝ v w : ℝ) = inner ℝ v (e φ) * inner ℝ (e φ) w + inner ℝ v (e (φ + π / 2)) * inner ℝ (e (φ + π / 2)) w := by
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (-(v 0 * w 0) - v 1 * w 1) * Real.sin_sq_add_cos_sq φ

theorem abs_inner_e_le (v : ℝ²) (b : ℝ) : |(inner ℝ v (e b) : ℝ)| ≤ ‖v‖ := by
  have h := abs_real_inner_le_norm v (e b)
  rwa [norm_e, mul_one] at h

theorem inner_near {v : ℝ²} {a κ : ℝ} (h : ‖v - e a‖ ≤ κ) (b : ℝ) : |(inner ℝ (e b) v : ℝ) - Real.cos (b - a)| ≤ κ := by
  have h1 : (inner ℝ (e b) v : ℝ) - Real.cos (b - a) = inner ℝ (v - e a) (e b) := by
    rw [inner_sub_left, inner_e_e, real_inner_comm, ← Real.cos_neg (a - b), neg_sub]
  rw [h1]
  exact (abs_inner_e_le _ _).trans h

theorem pos_sub (z₀ : ℝ²) (φ : ℝ) (z w : ℝ²) : pos z₀ φ z - pos z₀ φ w = inner ℝ (z - w) (e φ) := by
  rw [pos, pos, ← inner_sub_left]
  congr 1
  abel

theorem lvl_sub (z₀ : ℝ²) (φ : ℝ) (z w : ℝ²) : lvl z₀ φ z - lvl z₀ φ w = inner ℝ (z - w) (e (φ + π / 2)) := by
  rw [lvl, lvl, ← inner_sub_left]
  congr 1
  abel

/-- A point near the axis of the frame. -/
theorem coords {z₀ z : ℝ²} {φ t r : ℝ} (h : ‖z - z₀ - t • e φ‖ ≤ r) : |pos z₀ φ z - t| ≤ r ∧ |lvl z₀ φ z| ≤ r := by
  constructor
  · have h1 : pos z₀ φ z - t = inner ℝ (z - z₀ - t • e φ) (e φ) := by
      rw [inner_sub_left, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one, pos]
    rw [h1]
    exact (abs_inner_e_le _ _).trans h
  · have h1 : lvl z₀ φ z = inner ℝ (z - z₀ - t • e φ) (e (φ + π / 2)) := by
      rw [inner_sub_left, real_inner_smul_left, inner_e_e, show φ - (φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, mul_zero, sub_zero, lvl]
    rw [h1]
    exact (abs_inner_e_le _ _).trans h

/- ### Steps of nearly one direction -/

theorem chain {f : ℤ → ℝ²} {u : ℝ²} {κ : ℝ} {p : ℤ} (m : ℕ) (h : ∀ j, p ≤ j → j < p + m → ‖f (j + 1) - f j - u‖ ≤ κ) :
    ‖f (p + m) - f p - (m : ℝ) • u‖ ≤ κ * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun j h2 h3 => h j h2 (by push_cast; omega)
    have h2 := h (p + m) (by omega) (by push_cast; omega)
    have h3 : f (p + (m + 1 : ℕ)) - f p - ((m + 1 : ℕ) : ℝ) • u = (f (p + m) - f p - (m : ℝ) • u) + (f (p + m + 1) - f (p + m) - u) := by
      rw [show (p + (m + 1 : ℕ) : ℤ) = p + m + 1 by push_cast; ring]
      push_cast
      module
    rw [h3]
    push_cast
    linarith [norm_add_le (f (p + m) - f p - (m : ℝ) • u) (f (p + m + 1) - f (p + m) - u)]

theorem chain_abs {f : ℤ → ℝ²} {u : ℝ²} {κ : ℝ} {p q : ℤ} (h : ∀ j, (p ≤ j ∧ j < q) ∨ (q ≤ j ∧ j < p) → ‖f (j + 1) - f j - u‖ ≤ κ) :
    ‖f q - f p - ((q : ℝ) - p) • u‖ ≤ κ * |(q : ℝ) - p| := by
  rcases le_total p q with hpq | hpq
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = p + m := ⟨(q - p).toNat, by omega⟩
    have h1 := chain m fun j h2 h3 => h j (Or.inl ⟨h2, h3⟩)
    have h2 : ((p + m : ℤ) : ℝ) - p = m := by push_cast; ring
    rw [h2, abs_of_nonneg (Nat.cast_nonneg m)]
    exact h1
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = q + m := ⟨(p - q).toNat, by omega⟩
    have h1 := chain m fun j h2 h3 => h j (Or.inr ⟨h2, h3⟩)
    have h2 : (q : ℝ) - ((q + m : ℤ) : ℝ) = -m := by push_cast; ring
    have h3 : f q - f (q + m) - (-(m : ℝ)) • u = -(f (q + m) - f q - (m : ℝ) • u) := by module
    rw [h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg m), h3, norm_neg]
    exact h1

/- ### The scale -/

variable (S : Runs)

theorem R_top : Tendsto S.R atTop atTop := Real.tendsto_sqrt_atTop.comp S.top

theorem ev_R (B : ℝ) : ∀ᶠ n in atTop, B ≤ S.R n := (R_top S).eventually_ge_atTop B

theorem R_ge (n : ℕ) : 20 ≤ S.R n := (sqrt_facts (S.H n).big).1

theorem R_pos (n : ℕ) : 0 < S.R n := by linarith [R_ge S n]

theorem R_sq (n : ℕ) : S.R n ^ 2 = (S.H n).D := (sqrt_facts (S.H n).big).2

/-- The number of sides of the run. -/
theorem ev_N {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ n in atTop, |(S.N n : ℝ) - S.lam * S.R n| ≤ κ * S.R n := by
  filter_upwards [(Metric.tendsto_nhds.1 S.len) κ hκ] with n hn
  have hR := R_pos S n
  rw [Real.dist_eq] at hn
  change |(S.N n : ℝ) / S.R n - S.lam| < κ at hn
  have h1 : (S.N n : ℝ) - S.lam * S.R n = ((S.N n : ℝ) / S.R n - S.lam) * S.R n := by field_simp
  rw [h1, abs_mul, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_right hn.le hR.le

/-- Two sides whose numbers differ by at most `X`. -/
theorem angle_le {A : Finset ℝ²} (H : Rim.RimData A) {i j : ℤ} {X : ℝ} (h : |(j : ℝ) - i| ≤ X) :
    |H.α j - H.α i| ≤ 4 * X / H.D + 2 * (33 / 10 / √√H.D) := by
  have key : ∀ (i : ℤ) (m : ℕ), (m : ℝ) ≤ X → |H.α (i + m) - H.α i| ≤ 4 * X / H.D + 2 * (33 / 10 / √√H.D) := by
    intro i m hm
    have h1 := H.turn_le i m
    have h2 : 0 ≤ H.α (i + m) - H.α i := sub_nonneg.2 (H.α_mono.monotone (by omega))
    have hD : 0 < H.D := by linarith [H.D_ge]
    have h3 : 9 / √H.D ≤ 1 := by
      have := (sqrt_facts H.big).1
      change 20 ≤ √H.D at this
      rw [div_le_one (by linarith)]
      linarith
    have h4 : 2 * (m : ℝ) / H.D * (1 + 9 / √H.D) ≤ 2 * X / H.D * 2 := by
      apply mul_le_mul _ (by linarith) (by positivity) (by have := (Nat.cast_nonneg m).trans hm; positivity)
      gcongr
    have h5 : 2 * X / H.D * 2 = 4 * X / H.D := by ring
    rw [abs_of_nonneg h2]
    linarith
  rcases le_total i j with hij | hij
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = i + m := ⟨(j - i).toNat, by omega⟩
    refine key i m ?_
    push_cast at h
    rwa [add_sub_cancel_left, Nat.abs_cast] at h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = j + m := ⟨(i - j).toNat, by omega⟩
    rw [abs_sub_comm]
    refine key j m ?_
    push_cast at h
    rwa [abs_sub_comm, add_sub_cancel_left, Nat.abs_cast] at h

theorem norm_e_half (x φ : ℝ) : ‖e (x - π / 2) - e (φ + π / 2)‖ = ‖e x + e φ‖ := by
  have h : e (x - π / 2) - e (φ + π / 2) = -J (e x + e φ) := by
    rw [J_add, J_e φ, ← neg_J_e]
    abel
  rw [h, norm_neg, norm_J]

/-- **The directions** of the sides near the side `i n`. -/
theorem near_dir {M κ : ℝ} (hκ : 0 < κ) : ∀ᶠ n in atTop, ∀ j : ℤ, |(j : ℝ) - S.i n| ≤ M * S.R n →
    ‖e ((S.H n).α j) + e S.φ‖ ≤ κ ∧ ‖e ((S.H n).φ j) - e (S.φ + π / 2)‖ ≤ κ := by
  have h3 : Tendsto (fun n => √(S.R n)) atTop atTop := Real.tendsto_sqrt_atTop.comp (R_top S)
  filter_upwards [ev_R S (16 * M / κ), h3.eventually_ge_atTop (27 / κ), (Metric.tendsto_nhds.1 S.dir) (κ / 4) (by positivity)] with n h1 h2 h4 j hj
  have hR := R_pos S n
  have h5 := angle_le (S.H n) hj
  rw [← R_sq S n] at h5
  have h6 : √√(S.R n ^ 2) = √(S.R n) := by rw [Real.sqrt_sq hR.le]
  rw [h6] at h5
  have hr : 0 < √(S.R n) := Real.sqrt_pos.2 hR
  have h7 : 4 * (M * S.R n) / S.R n ^ 2 ≤ κ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hκ] at h1
    nlinarith
  have h8 : 33 / 10 / √(S.R n) ≤ κ / 8 := by
    rw [div_le_iff₀ hr]
    rw [div_le_iff₀ hκ] at h2
    linarith
  have h9 : ‖e ((S.H n).α j) + e S.φ‖ ≤ 3 * κ / 4 := by
    rw [dist_eq_norm] at h4
    have k1 : e ((S.H n).α j) + e S.φ = -(e ((S.H n).α j + π) - e ((S.H n).α (S.i n) + π)) - (e ((S.H n).α (S.i n) + π) - e S.φ) := by
      rw [e_add_pi ((S.H n).α j)]
      abel
    have k2 := dist_e_le ((S.H n).α j + π) ((S.H n).α (S.i n) + π)
    rw [add_sub_add_right_eq_sub] at k2
    rw [k1]
    have k3 := norm_sub_le (-(e ((S.H n).α j + π) - e ((S.H n).α (S.i n) + π))) (e ((S.H n).α (S.i n) + π) - e S.φ)
    rw [norm_neg] at k3
    linarith
  refine ⟨by linarith, ?_⟩
  have k4 := (S.H n).polar.near j
  change |_ - _| ≤ 33 / 10 / √(S.R n) at k4
  have k5 := (dist_e_le ((S.H n).φ j) ((S.H n).α j - π / 2)).trans k4
  have k6 := norm_sub_le_norm_sub_add_norm_sub (e ((S.H n).φ j)) (e ((S.H n).α j - π / 2)) (e (S.φ + π / 2))
  rw [norm_e_half] at k6
  linarith

/-- **The corners near the run**, seen from its last corner. -/
theorem near {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) : ∀ᶠ n in atTop, ∀ j : ℤ, |(j : ℝ) - (S.a n + S.N n)| ≤ M * S.R n →
    ‖e ((S.H n).α j) + e S.φ‖ ≤ κ ∧ ‖e ((S.H n).φ j) - e (S.φ + π / 2)‖ ≤ κ ∧
    ‖(S.H n).c j - S.o n - ((S.a n + S.N n : ℝ) - j) • e S.φ‖ ≤ κ * S.R n := by
  have hκ' : 0 < min κ (κ / M) := lt_min hκ (by positivity)
  filter_upwards [near_dir S (M := M + S.lam + 1) hκ', ev_N S one_pos] with n h1 h2 j hj
  have hR := R_pos S n
  have hlo : (S.a n : ℝ) ≤ S.i n := by exact_mod_cast S.lo n
  have hhi : (S.i n : ℝ) < S.a n + S.N n := by exact_mod_cast S.hi n
  have h3 := (abs_le.1 h2).2
  have key : ∀ l : ℤ, |(l : ℝ) - (S.a n + S.N n)| ≤ M * S.R n → |(l : ℝ) - S.i n| ≤ (M + S.lam + 1) * S.R n := by
    intro l hl
    have h4 := abs_le.1 hl
    rw [abs_le]
    constructor <;> nlinarith [h4.1, h4.2]
  have h5 := h1 j (key j hj)
  refine ⟨h5.1.trans (min_le_left _ _), h5.2.trans (min_le_left _ _), ?_⟩
  have h6 := chain_abs (f := (S.H n).c) (u := -e S.φ) (κ := κ / M) (p := S.a n + S.N n) (q := j) fun l hl => by
    have h7 := abs_le.1 hj
    have h8 : |(l : ℝ) - (S.a n + S.N n)| ≤ M * S.R n := by
      rcases hl with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · have v1 : ((S.a n + S.N n : ℤ) : ℝ) ≤ l := by exact_mod_cast u1
        have v2 : (l : ℝ) < j := by exact_mod_cast u2
        push_cast at v1
        rw [abs_le]
        constructor <;> nlinarith [h7.2]
      · have v1 : (j : ℝ) ≤ l := by exact_mod_cast u1
        have v2 : (l : ℝ) < ((S.a n + S.N n : ℤ) : ℝ) := by exact_mod_cast u2
        push_cast at v2
        rw [abs_le]
        constructor <;> nlinarith [h7.1]
    rw [(S.H n).c_step, sub_neg_eq_add]
    exact (h1 l (key l h8)).1.trans (min_le_right _ _)
  have h9 : (S.H n).c j - S.o n - ((S.a n + S.N n : ℝ) - j) • e S.φ = (S.H n).c j - (S.H n).c (S.a n + S.N n) - ((j : ℝ) - ((S.a n + S.N n : ℤ) : ℝ)) • -e S.φ := by
    rw [Runs.o]
    push_cast
    module
  rw [h9]
  refine h6.trans ?_
  push_cast
  calc κ / M * |(j : ℝ) - (S.a n + S.N n)| ≤ κ / M * (M * S.R n) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = κ * S.R n := by field_simp

/-- The hull stays under the line. -/
theorem hull_under {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), |pos (S.o n) S.φ z| ≤ M * S.R n → lvl (S.o n) S.φ z ≤ ε * S.R n := by
  have hlam := S.lam_pos
  set B := M + S.lam + 2 with hB
  have hB0 : 0 < B := by positivity
  set κ := min (1 / 2) (ε / (1 + 2 * B)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ * (1 + 2 * B) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [near S (M := S.lam + 1) (by positivity) hκ0, ev_N S one_pos] with n h1 h2 z hz hp
  have hR := R_pos S n
  have hlo : (S.a n : ℝ) ≤ S.i n := by exact_mod_cast S.lo n
  have hhi : (S.i n : ℝ) < S.a n + S.N n := by exact_mod_cast S.hi n
  have h3 := (abs_le.1 h2).2
  obtain ⟨d1, -, d3⟩ := h1 (S.i n) (by rw [abs_le]; constructor <;> nlinarith)
  obtain ⟨c1, c2⟩ := coords d3
  have c3 := abs_le.1 c1
  have c4 := abs_le.1 c2
  have h4 := (S.H n).side_normal (S.i n) (left_mem_segment ℝ _ _) hz
  rw [← norm_e_half] at d1
  rw [inner_frame S.φ, ← pos_sub (S.o n), ← lvl_sub (S.o n)] at h4
  have h5 := abs_le.1 (inner_near d1 S.φ)
  have h6 := abs_le.1 (inner_near d1 (S.φ + π / 2))
  rw [show S.φ - (S.φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, sub_zero] at h5
  rw [sub_self, Real.cos_zero] at h6
  set x := (inner ℝ (e S.φ) (e ((S.H n).α (S.i n) - π / 2)) : ℝ)
  set y := (inner ℝ (e (S.φ + π / 2)) (e ((S.H n).α (S.i n) - π / 2)) : ℝ)
  set P := pos (S.o n) S.φ z - pos (S.o n) S.φ ((S.H n).c (S.i n)) with hP
  set Q := lvl (S.o n) S.φ z - lvl (S.o n) S.φ ((S.H n).c (S.i n)) with hQ
  have hp' := abs_le.1 hp
  have hκR : κ * S.R n ≤ 1 / 2 * S.R n := mul_le_mul_of_nonneg_right hκ1 hR.le
  have h7 : |P| ≤ B * S.R n := by
    rw [abs_le, hP, hB]
    constructor <;> nlinarith [c3.1, c3.2, hp'.1, hp'.2]
  have h8 : -(κ * (B * S.R n)) ≤ P * x := by
    have k1 : |P * x| ≤ B * S.R n * κ := by
      rw [abs_mul]
      exact mul_le_mul h7 (abs_le.2 h5) (abs_nonneg _) (by positivity)
    linarith [(abs_le.1 k1).1]
  have h9 : Q ≤ 2 * κ * (B * S.R n) := by
    by_contra hc
    rw [not_le] at hc
    have hQ0 : 0 < Q := lt_of_le_of_lt (by positivity) hc
    have k2 : Q * (1 / 2) ≤ Q * y := mul_le_mul_of_nonneg_left (by linarith [h6.1]) hQ0.le
    linarith
  have h10 := mul_le_mul_of_nonneg_right hκ2 hR.le
  linarith [c4.2]

/-- The point `z` under the line, between two far corners `p`, `q`, over the centre `O`. -/
theorem under_core {K : Set ℝ²} (hK : Convex ℝ K) {z₀ O p q z : ℝ²} {φ M ε κ R m : ℝ} (hM : 0 < M) (hR : 0 < R) (hκ0 : 0 < κ) (hκ2 : κ ≤ ε) (hκ3 : κ ≤ M / 4)
    (h3 : 88 * M ≤ R) (m1 : 3 * (M * R) ≤ m) (hO : O ∈ K) (hpK : p ∈ K) (hqK : q ∈ K) (p4 : |pos z₀ φ p - -m| ≤ κ * R) (p5 : |lvl z₀ φ p| ≤ κ * R)
    (q4 : |pos z₀ φ q - m| ≤ κ * R) (q5 : |lvl z₀ φ q| ≤ κ * R) (hOp : |pos z₀ φ O| ≤ 1 / 8 * R ^ 2) (hOl : lvl z₀ φ O ≤ -(1 / 4 * R ^ 2))
    (hp : |pos z₀ φ z| ≤ M * R) (hl1 : -(M * R) ≤ lvl z₀ φ z) (hl2 : lvl z₀ φ z ≤ -(ε * R)) : z ∈ K := by
  have p6 := abs_le.1 p4
  have q6 := abs_le.1 q4
  have p7 := abs_le.1 p5
  have q7 := abs_le.1 q5
  have hp' := abs_le.1 hp
  have hMR : 0 < M * R := by positivity
  have hκR : κ * R ≤ 1 / 4 * (M * R) := by
    have := mul_le_mul_of_nonneg_right hκ3 hR.le
    linarith
  have hκR0 : 0 < κ * R := by positivity
  have hκR' : κ * R ≤ ε * R := mul_le_mul_of_nonneg_right hκ2 hR.le
  obtain ⟨s, s0, s1, hs, hsx⟩ := Rim.exists_at_pos (z₀ := z₀) (φ := φ) (x := pos z₀ φ z) hK hpK hqK (by linarith [p6.2, hp'.1]) (by linarith [q6.1, hp'.2])
  have t0 : 0 ≤ 8 * M / R := by positivity
  have t1 : 8 * M / R ≤ 1 / 11 := by
    rw [div_le_iff₀ hR]
    linarith
  have t2 : 8 * M / R * (R ^ 2) = 8 * (M * R) := by field_simp
  set t := 8 * M / R
  have t3 : |t * pos z₀ φ O| ≤ M * R := by
    rw [abs_mul, abs_of_nonneg t0]
    have := mul_le_mul_of_nonneg_left hOp t0
    linarith
  have t4 := abs_le.1 t3
  have t5 : t * lvl z₀ φ O ≤ -(2 * (M * R)) := by
    have := mul_le_mul_of_nonneg_left hOl t0
    linarith
  have ht : 0 ≤ 1 - t := by linarith
  have up : ∀ x : ℝ, |x| ≤ κ * R → (1 - t) * x ≤ κ * R := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 ht
    have h2 := mul_nonneg t0 hκR0.le
    linarith
  refine Rim.mem_of_under (z₀ := z₀) (φ := φ) (t := t) hK hO hpK hqK hs t0 (by linarith) hsx ?_ ?_ ?_ ?_ ?_
  · rw [Rim.lvl_comb]
    have k1 := mul_le_mul_of_nonneg_left p7.1 (by linarith : 0 ≤ 1 - s)
    have k2 := mul_le_mul_of_nonneg_left q7.1 s0
    linarith
  · have k1 : pos z₀ φ p ≤ -(11 / 4 * (M * R)) := by linarith [p6.2]
    have k2 := mul_le_mul_of_nonneg_left k1 ht
    have k3 := mul_le_mul_of_nonneg_right t1 hMR.le
    linarith [t4.2, hp'.1]
  · linarith [up _ p5]
  · have k1 : 11 / 4 * (M * R) ≤ pos z₀ φ q := by linarith [q6.1]
    have k2 := mul_le_mul_of_nonneg_left k1 ht
    have k3 := mul_le_mul_of_nonneg_right t1 hMR.le
    linarith [t4.1, hp'.2]
  · linarith [up _ q5]

/-- The centre lies far below the rim. -/
theorem centre_low {n : ℕ} {κ : ℝ} (hκ : κ ≤ 1 / 8) (b2 : ‖e ((S.H n).φ (S.a n + S.N n)) - e (S.φ + π / 2)‖ ≤ κ) :
    |pos (S.o n) S.φ (S.H n).o| ≤ 1 / 8 * S.R n ^ 2 ∧ lvl (S.o n) S.φ (S.H n).o ≤ -(1 / 4 * S.R n ^ 2) := by
  have hR20 := R_ge S n
  have hrad := (S.H n).radius_bounds (S.a n + S.N n)
  change (S.H n).D / 2 - 11 / 10 * S.R n ≤ _ ∧ _ ≤ (S.H n).D / 2 + 11 / 10 * S.R n at hrad
  rw [← R_sq S n] at hrad
  have hpol := (S.H n).c_polar (S.a n + S.N n)
  set r := ‖(S.H n).c (S.a n + S.N n) - (S.H n).o‖
  set R := S.R n
  have r1 : r ≤ R ^ 2 := by nlinarith [hrad.2]
  have r2 : 2 / 5 * R ^ 2 ≤ r := by nlinarith [hrad.1]
  have r0 : 0 ≤ r := norm_nonneg _
  have hO : (S.H n).o - S.o n = -(r • e ((S.H n).φ (S.a n + S.N n))) := by
    rw [← hpol, Runs.o]
    abel
  have b3 := inner_near b2 S.φ
  have b4 := abs_le.1 (inner_near b2 (S.φ + π / 2))
  rw [show S.φ - (S.φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, sub_zero] at b3
  rw [sub_self, Real.cos_zero] at b4
  constructor
  · rw [pos, hO, inner_neg_left, real_inner_smul_left, real_inner_comm, abs_neg, abs_mul, abs_of_nonneg r0, mul_comm]
    exact mul_le_mul (b3.trans hκ) r1 r0 (by norm_num)
  · rw [lvl, hO, inner_neg_left, real_inner_smul_left, real_inner_comm]
    have h1 := mul_le_mul_of_nonneg_left (by linarith [b4.1] : 7 / 8 ≤ (inner ℝ (e (S.φ + π / 2)) (e ((S.H n).φ (S.a n + S.N n))) : ℝ)) r0
    have h2 := sq_nonneg R
    linarith

/-- The half plane under the line is in the hull. -/
theorem under_hull {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z : ℝ², |pos (S.o n) S.φ z| ≤ M * S.R n → -(M * S.R n) ≤ lvl (S.o n) S.φ z →
    lvl (S.o n) S.φ z ≤ -(ε * S.R n) → z ∈ hull (S.A n) := by
  obtain ⟨κ, hκ0, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ κ ≤ ε ∧ κ ≤ M / 4 :=
    ⟨min (1 / 8) (min ε (M / 4)), lt_min (by norm_num) (lt_min hε (by positivity)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  filter_upwards [near S (M := 4 * M) (by positivity) hκ0, ev_R S (1 / M), ev_R S (88 * M)] with n h1 h2 h3 z hp hl1 hl2
  have hR := R_pos S n
  rw [div_le_iff₀ hM] at h2
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, 3 * (M * S.R n) ≤ m ∧ (m : ℝ) < 3 * (M * S.R n) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  obtain ⟨-, -, p3⟩ := h1 (S.a n + S.N n + m) (by push_cast; rw [add_sub_cancel_left, Nat.abs_cast]; linarith)
  obtain ⟨-, -, q3⟩ := h1 (S.a n + S.N n - m) (by push_cast; rw [sub_sub_cancel_left, abs_neg, Nat.abs_cast]; linarith)
  obtain ⟨-, b2, -⟩ := h1 (S.a n + S.N n) (by push_cast; rw [sub_self, abs_zero]; positivity)
  obtain ⟨p4, p5⟩ := coords p3
  obtain ⟨q4, q5⟩ := coords q3
  push_cast at p4 q4
  rw [show (S.a n + S.N n : ℝ) - (S.a n + S.N n + m) = -m by ring] at p4
  rw [show (S.a n + S.N n : ℝ) - (S.a n + S.N n - m) = m by ring] at q4
  obtain ⟨o1, o2⟩ := centre_low S hκ1 b2
  exact under_core (convex_convexHull ℝ _) hM hR hκ0 hκ2 hκ3 h3 m1 (S.H n).o_mem_hull ((S.H n).c_mem_hull _) ((S.H n).c_mem_hull _) p4 p5 q4 q5 o1 o2 hp hl1 hl2

end Ge

/-- **The hull is nearly a half plane** on windows of any fixed length at the scale `√D`. -/
theorem hullLocal : HullLocal := by
  intro S M ε hM hε
  filter_upwards [Ge.hull_under S hM hε, Ge.under_hull S hM hε] with n h1 h2 z hz
  exact ⟨h2 z hz, fun h => h1 z h hz⟩

end

end E99Hoop.Block
