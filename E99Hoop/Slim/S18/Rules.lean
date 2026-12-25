module

public import E99Hoop.Slim.S04.LevelStmt
public import E99Hoop.Slim.S01.Spline

@[expose] public section

/-!
# The rules of the level design

`rule_two`, `rule_one`, `rule_zero`: the rows `rowsOf j` govern the cell `[j, j + 1]` (S04's `Rule`). The fourth derivative is bounded only between
the nodes, so Rolle is kept local (`zero_in`).

* `lagr`: the cubic through the values at `0, 1, 2, 3`; `lagr_at`: its error `|s(s-1)(s-2)(s-3)|/24·M`; `diff_at`: the fourth difference on five nodes;
* `cell_two`, `cell_one`, `cell_zero`: the three kinds of cells as means of the control values.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

/- ### Rolle, the cubic through four nodes, the fourth difference -/

/-- Five zeros give a zero of the fourth derivative strictly between them. -/
theorem zero_in {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) {a b c d f : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdf : d < f) (ha : F a = 0) (hb : F b = 0) (hc : F c = 0) (hd : F d = 0) (hf : F f = 0) : ∃ x : ℝ, a < x ∧ x < f ∧ F4 x = 0 := by
  obtain ⟨p1, i1, u1, z1⟩ := TurnH.rolle h.d1 hab ha hb
  obtain ⟨p2, l2, u2, z2⟩ := TurnH.rolle h.d1 hbc hb hc
  obtain ⟨p3, l3, u3, z3⟩ := TurnH.rolle h.d1 hcd hc hd
  obtain ⟨p4, l4, j4, z4⟩ := TurnH.rolle h.d1 hdf hd hf
  obtain ⟨q1, i2, v1, y1⟩ := TurnH.rolle h.d2 (u1.trans l2) z1 z2
  obtain ⟨q2, m2, v2, y2⟩ := TurnH.rolle h.d2 (u2.trans l3) z2 z3
  obtain ⟨q3, m3, j3, y3⟩ := TurnH.rolle h.d2 (u3.trans l4) z3 z4
  obtain ⟨r1, i3, w1, x1⟩ := TurnH.rolle h.d3 (v1.trans m2) y1 y2
  obtain ⟨r2, n2, j2, x2⟩ := TurnH.rolle h.d3 (v2.trans m3) y2 y3
  obtain ⟨x, i4, j1, hx⟩ := TurnH.rolle h.d4 (w1.trans n2) x1 x2
  exact ⟨x, i1.trans (i2.trans (i3.trans i4)), j1.trans (j2.trans (j3.trans j4)), hx⟩

/-- The cubic with the values `a, b, c, d` at `0, 1, 2, 3`. -/
def lagr (a b c d s : ℝ) : ℝ :=
  a + (-11 * a / 6 + 3 * b - 3 * c / 2 + d / 3) * s + (a - 5 * b / 2 + 2 * c - d / 2) * s ^ 2 + (-a + 3 * b - 3 * c + d) / 6 * s ^ 3

/-- The error of the cubic through `0, 1, 2, 3` on the first two cells. -/
theorem lagr_err {g G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 3 → |G4 s| ≤ M) {s : ℝ}
    (h0 : 0 ≤ s) (h2 : s ≤ 2) : g s ≤ lagr (g 0) (g 1) (g 2) (g 3) s + |s * (s - 1) * (s - 2) * (s - 3)| / 24 * M := by
  have hn : 0 ≤ |s * (s - 1) * (s - 2) * (s - 3)| / 24 * M := mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num)) hM0
  rcases h0.eq_or_lt with rfl | h0
  · have k : lagr (g 0) (g 1) (g 2) (g 3) 0 = g 0 := by rw [lagr]; ring
    linarith only [k, hn]
  rcases eq_or_ne s 1 with rfl | h1
  · have k : lagr (g 0) (g 1) (g 2) (g 3) 1 = g 1 := by rw [lagr]; ring
    linarith only [k, hn]
  rcases h2.eq_or_lt with rfl | h2
  · have k : lagr (g 0) (g 1) (g 2) (g 3) 2 = g 2 := by rw [lagr]; ring
    linarith only [k, hn]
  have hw : s * (s - 1) * (s - 2) * (s - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h0.ne' (sub_ne_zero.2 h1)) (sub_ne_zero.2 h2.ne)) (sub_ne_zero.2 (by linarith : s < 3).ne)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, g s - lagr (g 0) (g 1) (g 2) (g 3) s = K * (s * (s - 1) * (s - 2) * (s - 3)) :=
    ⟨(g s - lagr (g 0) (g 1) (g 2) (g 3) s) / (s * (s - 1) * (s - 2) * (s - 3)), (div_mul_cancel₀ _ hw).symm⟩
  generalize ha : g 0 = a at *
  generalize hb : g 1 = b at *
  generalize hc : g 2 = c at *
  generalize hd : g 3 = d at *
  have hq := h.add (TurnH.chain4_poly (-a) (-(-11 * a / 6 + 3 * b - 3 * c / 2 + d / 3) + 6 * K) (-(a - 5 * b / 2 + 2 * c - d / 2) - 11 * K)
    (-((-a + 3 * b - 3 * c + d) / 6) + 6 * K) (-K))
  obtain ⟨x, x0, x3, hx⟩ : ∃ x : ℝ, 0 < x ∧ x < 3 ∧ G4 x + 24 * -K = 0 := by
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · exact zero_in hq (a := 0) (b := s) (c := 1) (d := 2) (f := 3) h0 h1 (by norm_num) (by norm_num) (by rw [ha]; ring)
        (by rw [lagr] at hK; linear_combination hK) (by rw [hb]; ring) (by rw [hc]; ring) (by rw [hd]; ring)
    · exact zero_in hq (a := 0) (b := 1) (c := s) (d := 2) (f := 3) (by norm_num) h1 h2 (by norm_num) (by rw [ha]; ring) (by rw [hb]; ring)
        (by rw [lagr] at hK; linear_combination hK) (by rw [hc]; ring) (by rw [hd]; ring)
  have h4 := hM x x0.le x3.le
  have h5 : |K| ≤ M / 24 := by
    rw [abs_le] at h4 ⊢
    constructor
    · linarith only [h4.1, hx]
    · linarith only [h4.2, hx]
  have h6 : K * (s * (s - 1) * (s - 2) * (s - 3)) ≤ |K| * |s * (s - 1) * (s - 2) * (s - 3)| := (le_abs_self _).trans_eq (abs_mul _ _)
  have h7 := mul_le_mul_of_nonneg_right h5 (abs_nonneg (s * (s - 1) * (s - 2) * (s - 3)))
  linarith only [hK, h6, h7]

/-- The fourth difference on the nodes `0, …, 4`. -/
theorem diff_err {g G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 4 → |G4 s| ≤ M) :
    g 0 - 4 * g 1 + 6 * g 2 - 4 * g 3 + g 4 ≤ M := by
  generalize ha : g 0 = a
  generalize hb : g 1 = b
  generalize hc : g 2 = c
  generalize hd : g 3 = d
  generalize hf : g 4 = f
  obtain ⟨K, hK⟩ : ∃ K : ℝ, f = 24 * K - (a - 4 * b + 6 * c - 4 * d) := ⟨(a - 4 * b + 6 * c - 4 * d + f) / 24, by ring⟩
  have hq := h.add (TurnH.chain4_poly (-a) (-(-11 * a / 6 + 3 * b - 3 * c / 2 + d / 3) + 6 * K) (-(a - 5 * b / 2 + 2 * c - d / 2) - 11 * K)
    (-((-a + 3 * b - 3 * c + d) / 6) + 6 * K) (-K))
  obtain ⟨x, x0, x4, hx⟩ : ∃ x : ℝ, 0 < x ∧ x < 4 ∧ G4 x + 24 * -K = 0 :=
    zero_in hq (a := 0) (b := 1) (c := 2) (d := 3) (f := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha]; ring)
      (by rw [hb]; ring) (by rw [hc]; ring) (by rw [hd]; ring) (by rw [hf, hK]; ring)
  have h4 := (le_abs_self _).trans (hM x x0.le x4.le)
  linarith only [h4, hx, hK]

/-- `lagr_err` with the nodes `x₀, x₀ + 1, x₀ + 2, x₀ + 3`. -/
theorem lagr_at {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM0 : 0 ≤ M) {x₀ x₁ x₂ x₃ z : ℝ} (e1 : x₁ = x₀ + 1)
    (e2 : x₂ = x₀ + 2) (e3 : x₃ = x₀ + 3) (hM : ∀ y : ℝ, x₀ ≤ y → y ≤ x₃ → |F4 y| ≤ M) (h0 : x₀ ≤ z) (h2 : z ≤ x₂) :
    f z ≤ lagr (f x₀) (f x₁) (f x₂) (f x₃) (z - x₀) + |(z - x₀) * (z - x₀ - 1) * (z - x₀ - 2) * (z - x₀ - 3)| / 24 * M := by
  subst e1 e2 e3
  have k := lagr_err (h.comp_lin x₀ 1) hM0 (fun t t0 t3 => by
    simpa only [one_pow, one_mul] using hM (x₀ + t) (by linarith only [t0]) (by linarith only [t3])) (s := z - x₀) (by linarith only [h0])
    (by linarith only [h2])
  have ez : x₀ + (z - x₀) = z := by ring
  simp only [one_mul, add_zero, ez] at k
  exact k

/-- `diff_err` with the nodes `x₀, …, x₀ + 4`. -/
theorem diff_at {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} {x₀ x₁ x₂ x₃ x₄ : ℝ} (e1 : x₁ = x₀ + 1) (e2 : x₂ = x₀ + 2)
    (e3 : x₃ = x₀ + 3) (e4 : x₄ = x₀ + 4) (hM : ∀ y : ℝ, x₀ ≤ y → y ≤ x₄ → |F4 y| ≤ M) :
    f x₀ - 4 * f x₁ + 6 * f x₂ - 4 * f x₃ + f x₄ ≤ M := by
  subst e1 e2 e3 e4
  have k := diff_err (h.comp_lin x₀ 1) (M := M) (fun t t0 t4 => by
    simpa only [one_pow, one_mul] using hM (x₀ + t) (by linarith only [t0]) (by linarith only [t4]))
  simp only [one_mul, add_zero] at k
  exact k

/- ### The three kinds of cells -/

/-- An inner cell `[x₂, x₃]`: the control values of its four nodes. -/
theorem cell_two {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM0 : 0 ≤ M) {x₀ x₁ x₂ x₃ x₄ x₅ z t : ℝ} (e1 : x₁ = x₀ + 1)
    (e2 : x₂ = x₀ + 2) (e3 : x₃ = x₀ + 3) (e4 : x₄ = x₀ + 4) (e5 : x₅ = x₀ + 5) (hM : ∀ y : ℝ, x₀ ≤ y → y ≤ x₅ → |F4 y| ≤ M) (h0 : x₂ ≤ z)
    (h1 : z ≤ x₃) (c0 : f x₁ - (f x₂ - 2 * f x₁ + f x₀) / 6 ≤ t) (c1 : f x₂ - (f x₃ - 2 * f x₂ + f x₁) / 6 ≤ t)
    (c2 : f x₃ - (f x₄ - 2 * f x₃ + f x₂) / 6 ≤ t) (c3 : f x₄ - (f x₅ - 2 * f x₄ + f x₃) / 6 ≤ t) : f z ≤ t + 35 / 1152 * M := by
  have k := lagr_at h hM0 (x₀ := x₁) (x₁ := x₂) (x₂ := x₃) (x₃ := x₄) (z := z) (by linarith only [e1, e2]) (by linarith only [e1, e3])
    (by linarith only [e1, e4]) (fun y a b => hM y (by linarith only [e1, a]) (by linarith only [e4, e5, b])) (by linarith only [e1, e2, h0]) h1
  have d0 := diff_at h e1 e2 e3 e4 (fun y a b => hM y a (by linarith only [e4, e5, b]))
  have d1 := diff_at h (x₀ := x₁) (x₁ := x₂) (x₂ := x₃) (x₃ := x₄) (x₄ := x₅) (by linarith only [e1, e2]) (by linarith only [e1, e3])
    (by linarith only [e1, e4]) (by linarith only [e1, e5]) (fun y a b => hM y (by linarith only [e1, a]) b)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = z - x₂ := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith only [hu, h0]
  have u1 : 0 ≤ 1 - u := by linarith only [hu, h1, e2, e3]
  rw [show z - x₁ = 1 + u by linarith only [hu, e1, e2]] at k
  have ew : |(1 + u) * (1 + u - 1) * (1 + u - 2) * (1 + u - 3)| = (u + 1) * u * (1 - u) * (2 - u) := by
    rw [show (1 + u) * (1 + u - 1) * (1 + u - 2) * (1 + u - 3) = (u + 1) * u * (1 - u) * (2 - u) by ring]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [u0]) u0) u1) (by linarith only [u1]))
  rw [ew] at k
  generalize f x₀ = v₀ at *
  generalize f x₁ = v₁ at *
  generalize f x₂ = v₂ at *
  generalize f x₃ = v₃ at *
  generalize f x₄ = v₄ at *
  generalize f x₅ = v₅ at *
  have a0 := mul_le_mul_of_nonneg_left c0 (S01.bw0_nonneg (by linarith only [u1] : u ≤ 1))
  have a1 := mul_le_mul_of_nonneg_left c1 (S01.bw1_nonneg u0 (by linarith only [u1] : u ≤ 1))
  have a2 := mul_le_mul_of_nonneg_left c2 (S01.bw2_nonneg u0 (by linarith only [u1] : u ≤ 1))
  have a3 := mul_le_mul_of_nonneg_left c3 (S01.bw3_nonneg u0)
  have b0 := mul_le_mul_of_nonneg_left d0 (pow_nonneg u1 3)
  have b1 := mul_le_mul_of_nonneg_left d1 (pow_nonneg u0 3)
  have es : S01.bw0 u * t + S01.bw1 u * t + S01.bw2 u * t + S01.bw3 u * t = t := by linear_combination t * S01.bw_sum u
  have e : S01.bw0 u * (v₁ - (v₂ - 2 * v₁ + v₀) / 6) + S01.bw1 u * (v₂ - (v₃ - 2 * v₂ + v₁) / 6) + S01.bw2 u * (v₃ - (v₄ - 2 * v₃ + v₂) / 6) +
      S01.bw3 u * (v₄ - (v₅ - 2 * v₄ + v₃) / 6) = lagr v₁ v₂ v₃ v₄ (1 + u) -
        ((1 - u) ^ 3 * (v₀ - 4 * v₁ + 6 * v₂ - 4 * v₃ + v₄) + u ^ 3 * (v₁ - 4 * v₂ + 6 * v₃ - 4 * v₄ + v₅)) / 36 := by
    simp only [S01.bw0, S01.bw1, S01.bw2, S01.bw3, lagr]
    ring
  have hq : ((1 - u) ^ 3 + u ^ 3) / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24 ≤ 35 / 1152 := by
    have q1 : 35 / 1152 - (((1 - u) ^ 3 + u ^ 3) / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24) = (u - 1 / 2) ^ 2 * (1 / 4 + u * (1 - u)) / 24 := by ring
    have q2 : 0 ≤ (u - 1 / 2) ^ 2 * (1 / 4 + u * (1 - u)) / 24 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (by norm_num) (mul_nonneg u0 u1))) (by norm_num)
    linarith only [q1, q2]
  have hr := mul_le_mul_of_nonneg_right hq hM0
  linarith only [k, a0, a1, a2, a3, b0, b1, es, e, hr]

/-- The second cell `[1, 2]` of the range: the control value at `1/3` and those of the nodes `1, 2, 3`. -/
theorem cell_one {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM0 : 0 ≤ M) {z t : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → y ≤ 4 → |F4 y| ≤ M) (h0 : 1 ≤ z) (h1 : z ≤ 2) (c0 : (7 * f 0 + 18 * f 1 - 9 * f 2 + 2 * f 3) / 18 ≤ t)
    (c1 : f 1 - (f 2 - 2 * f 1 + f 0) / 6 ≤ t) (c2 : f 2 - (f 3 - 2 * f 2 + f 1) / 6 ≤ t) (c3 : f 3 - (f 4 - 2 * f 3 + f 2) / 6 ≤ t) :
    f z ≤ t + 35 / 1152 * M := by
  have k := lagr_err h hM0 (fun y a b => hM y a (by linarith only [b])) (by linarith only [h0]) h1
  have d0 := diff_err h hM
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = z - 1 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith only [hu, h0]
  have u1 : 0 ≤ 1 - u := by linarith only [hu, h1]
  have ew : |z * (z - 1) * (z - 2) * (z - 3)| = (u + 1) * u * (1 - u) * (2 - u) := by
    rw [show z * (z - 1) * (z - 2) * (z - 3) = (u + 1) * u * (1 - u) * (2 - u) by rw [hu]; ring]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [u0]) u0) u1) (by linarith only [u1]))
  have el : lagr (f 0) (f 1) (f 2) (f 3) z = lagr (f 0) (f 1) (f 2) (f 3) (1 + u) := by rw [show 1 + u = z by linarith only [hu]]
  rw [ew, el] at k
  generalize f 0 = v₀ at *
  generalize f 1 = v₁ at *
  generalize f 2 = v₂ at *
  generalize f 3 = v₃ at *
  generalize f 4 = v₄ at *
  have w1 : 0 ≤ (7 * u ^ 3 - 15 * u ^ 2 + 3 * u + 7) / 12 := by
    have q : (7 * u ^ 3 - 15 * u ^ 2 + 3 * u + 7) / 12 = (2 + (1 - u) * (5 + u + 7 * (u * (1 - u)))) / 12 := by ring
    rw [q]
    positivity
  have a0 := mul_le_mul_of_nonneg_left c0 (div_nonneg (pow_nonneg u1 3) (by norm_num : (0 : ℝ) ≤ 4))
  have a1 := mul_le_mul_of_nonneg_left c1 w1
  have a2 := mul_le_mul_of_nonneg_left c2 (S01.bw2_nonneg u0 (by linarith only [u1] : u ≤ 1))
  have a3 := mul_le_mul_of_nonneg_left c3 (S01.bw3_nonneg u0)
  have b0 := mul_le_mul_of_nonneg_left d0 (pow_nonneg u0 3)
  have es : (1 - u) ^ 3 / 4 * t + (7 * u ^ 3 - 15 * u ^ 2 + 3 * u + 7) / 12 * t + S01.bw2 u * t + S01.bw3 u * t = t := by
    simp only [S01.bw2, S01.bw3]
    ring
  have e : (1 - u) ^ 3 / 4 * ((7 * v₀ + 18 * v₁ - 9 * v₂ + 2 * v₃) / 18) + (7 * u ^ 3 - 15 * u ^ 2 + 3 * u + 7) / 12 * (v₁ - (v₂ - 2 * v₁ + v₀) / 6) +
      S01.bw2 u * (v₂ - (v₃ - 2 * v₂ + v₁) / 6) + S01.bw3 u * (v₃ - (v₄ - 2 * v₃ + v₂) / 6) = lagr v₀ v₁ v₂ v₃ (1 + u) -
        u ^ 3 * (v₀ - 4 * v₁ + 6 * v₂ - 4 * v₃ + v₄) / 36 := by
    simp only [S01.bw2, S01.bw3, lagr]
    ring
  have hq : u ^ 3 / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24 ≤ 35 / 1152 := by
    have q1 : 35 / 1152 - (u ^ 3 / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24) =
        (5 * ((3 / 5 - u) ^ 2 * (1 / 5 + (1 - u))) + 11 / 400 + 3 * ((1 - u) ^ 3 * u)) / 72 := by ring
    have q2 : 0 ≤ (5 * ((3 / 5 - u) ^ 2 * (1 / 5 + (1 - u))) + 11 / 400 + 3 * ((1 - u) ^ 3 * u)) / 72 := by positivity
    linarith only [q1, q2]
  have hr := mul_le_mul_of_nonneg_right hq hM0
  linarith only [k, a0, a1, a2, a3, b0, es, e, hr]

/-- The first cell `[0, 1]` of the range: the value at `0`, the control value at `1/3` and those of the nodes `1, 2`. -/
theorem cell_zero {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM0 : 0 ≤ M) {z t : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → y ≤ 3 → |F4 y| ≤ M) (h0 : 0 ≤ z) (h1 : z ≤ 1) (c0 : f 0 ≤ t) (c1 : (7 * f 0 + 18 * f 1 - 9 * f 2 + 2 * f 3) / 18 ≤ t)
    (c2 : f 1 - (f 2 - 2 * f 1 + f 0) / 6 ≤ t) (c3 : f 2 - (f 3 - 2 * f 2 + f 1) / 6 ≤ t) : f z ≤ t + 1 / 24 * M := by
  have k := lagr_err h hM0 hM h0 (by linarith only [h1])
  have z1 : 0 ≤ 1 - z := by linarith only [h1]
  have ew : |z * (z - 1) * (z - 2) * (z - 3)| ≤ 1 := by
    rw [show z * (z - 1) * (z - 2) * (z - 3) = -(1 - (z * (3 - z) - 1) ^ 2) by ring, abs_neg, abs_of_nonneg]
    · linarith only [sq_nonneg (z * (3 - z) - 1)]
    · rw [show 1 - (z * (3 - z) - 1) ^ 2 = z * (1 - z) * (1 + (1 - z)) * (2 + (1 - z)) by ring]
      positivity
  have hr := mul_le_mul_of_nonneg_right ew hM0
  generalize f 0 = v₀ at *
  generalize f 1 = v₁ at *
  generalize f 2 = v₂ at *
  generalize f 3 = v₃ at *
  have w1 : 0 ≤ z * (7 * z ^ 2 - 18 * z + 12) / 4 := by
    rw [show z * (7 * z ^ 2 - 18 * z + 12) / 4 = z * (1 + (1 - z) * (4 + 7 * (1 - z))) / 4 by ring]
    positivity
  have w2 : 0 ≤ z ^ 2 * (18 - 11 * z) / 12 := by
    rw [show z ^ 2 * (18 - 11 * z) / 12 = z ^ 2 * (7 + 11 * (1 - z)) / 12 by ring]
    positivity
  have a0 := mul_le_mul_of_nonneg_left c0 (pow_nonneg z1 3)
  have a1 := mul_le_mul_of_nonneg_left c1 w1
  have a2 := mul_le_mul_of_nonneg_left c2 w2
  have a3 := mul_le_mul_of_nonneg_left c3 (div_nonneg (pow_nonneg h0 3) (by norm_num : (0 : ℝ) ≤ 6))
  have es : (1 - z) ^ 3 * t + z * (7 * z ^ 2 - 18 * z + 12) / 4 * t + z ^ 2 * (18 - 11 * z) / 12 * t + z ^ 3 / 6 * t = t := by ring
  have e : (1 - z) ^ 3 * v₀ + z * (7 * z ^ 2 - 18 * z + 12) / 4 * ((7 * v₀ + 18 * v₁ - 9 * v₂ + 2 * v₃) / 18) +
      z ^ 2 * (18 - 11 * z) / 12 * (v₁ - (v₂ - 2 * v₁ + v₀) / 6) + z ^ 3 / 6 * (v₂ - (v₃ - 2 * v₂ + v₁) / 6) = lagr v₀ v₁ v₂ v₃ z := by
    rw [lagr]
    ring
  linarith only [k, a0, a1, a2, a3, es, e, hr]

/- ### The rows -/

theorem ctl_app (i : ℤ) (f : ℤ → ℝ) : (Row.ctl i).app f = f i - (f (i + 1) - 2 * f i + f (i - 1)) / 6 := by
  simp only [Row.app, Row.ctl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem clamp_app (f : ℤ → ℝ) : Row.clamp.app f = (7 * f 0 + 18 * f 1 - 9 * f 2 + 2 * f 3) / 18 := by
  simp only [Row.app, Row.clamp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem raw_app (i : ℤ) (f : ℤ → ℝ) : (Row.raw i).app f = f i := by
  simp only [Row.app, Row.raw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem ctl_le {f : ℝ → ℝ} {t : ℝ} {i : ℤ} (h : ((Row.ctl i).app fun k : ℤ => f (k : ℝ)) ≤ t) {a b c : ℝ} (ha : a = (i : ℝ) - 1) (hb : b = (i : ℝ))
    (hc : c = (i : ℝ) + 1) : f b - (f c - 2 * f b + f a) / 6 ≤ t := by
  rw [ctl_app] at h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one] at h
  rw [ha, hb, hc]
  exact h

theorem clamp_le {f : ℝ → ℝ} {t : ℝ} (h : (Row.clamp.app fun k : ℤ => f (k : ℝ)) ≤ t) : (7 * f 0 + 18 * f 1 - 9 * f 2 + 2 * f 3) / 18 ≤ t := by
  rw [clamp_app] at h
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h
  exact h

theorem raw_le {f : ℝ → ℝ} {t : ℝ} (h : ((Row.raw 0).app fun k : ℤ => f (k : ℝ)) ≤ t) : f 0 ≤ t := by
  rw [raw_app] at h
  simp only [Int.cast_zero] at h
  exact h

theorem ctl_nodes {i lo hi : ℤ} (h0 : lo ≤ i - 1) (h1 : i + 1 ≤ hi) : ∀ z ∈ (Row.ctl i).l, lo ≤ z.1 ∧ z.1 ≤ hi := by
  intro z hz
  simp only [Row.ctl, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨h0, by show i - 1 ≤ hi; omega⟩
  · exact ⟨by show lo ≤ i; omega, by show i ≤ hi; omega⟩
  · exact ⟨by show lo ≤ i + 1; omega, h1⟩

theorem clamp_nodes {hi : ℤ} (h1 : 3 ≤ hi) : ∀ z ∈ Row.clamp.l, 0 ≤ z.1 ∧ z.1 ≤ hi := by
  intro z hz
  simp only [Row.clamp, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨le_refl 0, by show (0 : ℤ) ≤ hi; omega⟩
  · exact ⟨by show (0 : ℤ) ≤ 1; omega, by show (1 : ℤ) ≤ hi; omega⟩
  · exact ⟨by show (0 : ℤ) ≤ 2; omega, by show (2 : ℤ) ≤ hi; omega⟩
  · exact ⟨by show (0 : ℤ) ≤ 3; omega, h1⟩

theorem raw_nodes {i lo hi : ℤ} (h0 : lo ≤ i) (h1 : i ≤ hi) : ∀ z ∈ (Row.raw i).l, lo ≤ z.1 ∧ z.1 ≤ hi := by
  intro z hz
  simp only [Row.raw, List.mem_cons, List.not_mem_nil, or_false] at hz
  subst hz
  exact ⟨h0, h1⟩

theorem ctl_norm (i : ℤ) {ν : ℝ} (h : 5 / 3 ≤ ν) : ((Row.ctl i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * ((Row.ctl i).D : ℝ) := by
  have e1 : ((Row.ctl i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum = 10 := by norm_num [Row.ctl]
  have e2 : ((Row.ctl i).D : ℝ) = 6 := by norm_num [Row.ctl]
  rw [e1, e2]
  linarith only [h]

theorem clamp_norm {ν : ℝ} (h : 2 ≤ ν) : (Row.clamp.l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * (Row.clamp.D : ℝ) := by
  have e1 : (Row.clamp.l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum = 36 := by norm_num [Row.clamp]
  have e2 : (Row.clamp.D : ℝ) = 18 := by norm_num [Row.clamp]
  rw [e1, e2]
  linarith only [h]

theorem raw_norm (i : ℤ) {ν : ℝ} (h : 1 ≤ ν) : ((Row.raw i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * ((Row.raw i).D : ℝ) := by
  have e1 : ((Row.raw i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum = 1 := by norm_num [Row.raw]
  have e2 : ((Row.raw i).D : ℝ) = 1 := by norm_num [Row.raw]
  rw [e1, e2]
  linarith only [h]

theorem ctl_pos (i : ℤ) : 0 < (Row.ctl i).D := by norm_num [Row.ctl]
theorem clamp_pos : 0 < Row.clamp.D := by norm_num [Row.clamp]
theorem raw_pos (i : ℤ) : 0 < (Row.raw i).D := by norm_num [Row.raw]

/-- A property of the four rows of a list. -/
theorem all_four {P : Row → Prop} {a b c d : Row} (ha : P a) (hb : P b) (hc : P c) (hd : P d) : ∀ r ∈ [a, b, c, d], P r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> assumption

/- ### The rules -/

/-- **The rule of an inner cell** `[j, j + 1]`, `j ≥ 2`. -/
theorem rule_two (j : ℕ) (hj : 2 ≤ j) : Rule (rowsOf j) (j : ℝ) ((j : ℝ) + 1) (35 / 1152) (5 / 3) ((j : ℤ) - 2) ((j : ℤ) + 3) := by
  have er : rowsOf j = [Row.ctl ((j : ℤ) - 1), Row.ctl (j : ℤ), Row.ctl ((j : ℤ) + 1), Row.ctl ((j : ℤ) + 2)] := by
    rw [rowsOf, if_neg (by omega), if_neg (by omega)]
  rw [er]
  refine ⟨all_four (ctl_pos _) (ctl_pos _) (ctl_pos _) (ctl_pos _),
    all_four (ctl_nodes (by omega) (by omega)) (ctl_nodes (by omega) (by omega)) (ctl_nodes (by omega) (by omega)) (ctl_nodes (by omega) (by omega)), ?_,
    all_four (ctl_norm _ le_rfl) (ctl_norm _ le_rfl) (ctl_norm _ le_rfl) (ctl_norm _ le_rfl), ?_⟩
  · constructor <;> push_cast <;> linarith
  · intro f F1 F2 F3 F4 M t h hM0 hM hr z h0 h1
    exact cell_two h hM0 (x₀ := (j : ℝ) - 2) (x₁ := (j : ℝ) - 1) (x₂ := (j : ℝ)) (x₃ := (j : ℝ) + 1) (x₄ := (j : ℝ) + 2) (x₅ := (j : ℝ) + 3)
      (by ring) (by ring) (by ring) (by ring) (by ring) (fun y a b => hM y (by push_cast; exact a) (by push_cast; exact b)) h0 h1
      (ctl_le (hr (Row.ctl ((j : ℤ) - 1)) (by simp)) (by push_cast <;> ring) (by push_cast <;> ring) (by push_cast <;> ring))
      (ctl_le (hr (Row.ctl (j : ℤ)) (by simp)) (by push_cast <;> ring) (by push_cast <;> ring) (by push_cast <;> ring))
      (ctl_le (hr (Row.ctl ((j : ℤ) + 1)) (by simp)) (by push_cast <;> ring) (by push_cast <;> ring) (by push_cast <;> ring))
      (ctl_le (hr (Row.ctl ((j : ℤ) + 2)) (by simp)) (by push_cast <;> ring) (by push_cast <;> ring) (by push_cast <;> ring))

/-- **The rule of the second cell** `[1, 2]`. -/
theorem rule_one : Rule (rowsOf 1) 1 2 (35 / 1152) 2 0 4 := by
  have er : rowsOf 1 = [Row.clamp, Row.ctl 1, Row.ctl 2, Row.ctl 3] := by rw [rowsOf, if_neg (by norm_num), if_pos rfl]
  rw [er]
  refine ⟨all_four clamp_pos (ctl_pos _) (ctl_pos _) (ctl_pos _),
    all_four (clamp_nodes (by norm_num)) (ctl_nodes (by norm_num) (by norm_num)) (ctl_nodes (by norm_num) (by norm_num))
      (ctl_nodes (by norm_num) (by norm_num)), by norm_num,
    all_four (clamp_norm le_rfl) (ctl_norm _ (by norm_num)) (ctl_norm _ (by norm_num)) (ctl_norm _ (by norm_num)), ?_⟩
  intro f F1 F2 F3 F4 M t h hM0 hM hr z h0 h1
  exact cell_one h hM0 (fun y a b => hM y (by push_cast; exact a) (by push_cast; exact b)) h0 h1 (clamp_le (hr Row.clamp (by simp)))
    (ctl_le (hr (Row.ctl 1) (by simp)) (by norm_num) (by norm_num) (by norm_num))
    (ctl_le (hr (Row.ctl 2) (by simp)) (by norm_num) (by norm_num) (by norm_num))
    (ctl_le (hr (Row.ctl 3) (by simp)) (by norm_num) (by norm_num) (by norm_num))

/-- **The rule of the first cell** `[0, 1]`. -/
theorem rule_zero : Rule (rowsOf 0) 0 1 (1 / 24) 2 0 3 := by
  have er : rowsOf 0 = [Row.raw 0, Row.clamp, Row.ctl 1, Row.ctl 2] := by rw [rowsOf, if_pos rfl]
  rw [er]
  refine ⟨all_four (raw_pos _) clamp_pos (ctl_pos _) (ctl_pos _),
    all_four (raw_nodes (by norm_num) (by norm_num)) (clamp_nodes (by norm_num)) (ctl_nodes (by norm_num) (by norm_num))
      (ctl_nodes (by norm_num) (by norm_num)), by norm_num,
    all_four (raw_norm _ (by norm_num)) (clamp_norm le_rfl) (ctl_norm _ (by norm_num)) (ctl_norm _ (by norm_num)), ?_⟩
  intro f F1 F2 F3 F4 M t h hM0 hM hr z h0 h1
  exact cell_zero h hM0 (fun y a b => hM y (by push_cast; exact a) (by push_cast; exact b)) h0 h1 (raw_le (hr (Row.raw 0) (by simp)))
    (clamp_le (hr Row.clamp (by simp))) (ctl_le (hr (Row.ctl 1) (by simp)) (by norm_num) (by norm_num) (by norm_num))
    (ctl_le (hr (Row.ctl 2) (by simp)) (by norm_num) (by norm_num) (by norm_num))

end

end E99Hoop.Slim.S18
