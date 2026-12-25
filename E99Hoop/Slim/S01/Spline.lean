module

public import E99Hoop.Sound.Turn

@[expose] public section

/-!
# One test a node: the control values of the cubic B-spline (for S04's difference tests)

For a function of one variable with `|f''''| ≤ M` and its values `v j = f (ω₀ + η j)` on a grid, the *control value* of a node is
`ctl (v (j-1)) (v j) (v (j+1)) = v j - (v (j+1) - 2 v j + v (j-1))/6`: the value less a sixth of the second difference. It is linear in `f`.

* `cubic_error_factor`: `TurnH.cubic_error` of `E99Hoop/Sound` with its factor kept: `f ≤ (the cubic through four nodes) + u(1-u)(1+u)(2-u)/24·M`;
* `fourth_diff_le`: the fourth difference of `f` is at most `M` (unit step);
* `spline_unit`: `f(u) ≤ Σ w_m(u)·c_m + (1/36 + (u(1-u))²/24)·M`, `w_m` the four B-spline weights of the cell, `c_m` the control values of
  the nodes `-1, 0, 1, 2`; `spline_unit_le`: so `f ≤ t + 35/1152·M` on the cell if the four control values are at most `t`;
* `spline_cell`, `spline_cell_le`: the same from the cell alone, `f ≤ t + 3/128·M` if the two node values and the two control values of
  the cell's ends are at most `t`;
* **`le_of_splineLE`**: if EVERY control value of the grid is at most `t`, then `f ≤ t + 35/1152·η⁴·M` everywhere (one test a node);
* **`le_of_cellLE`**: if every node value and every control value is at most `t`, then `f ≤ t + 3/128·η⁴·M` everywhere.

The constants: `35/1152 = .0304` and `3/128 = .0234`. The route (the cubic through the four nodes is the spline of its own control values,
which differ from those of `f` at the two outer nodes by a sixth of a fourth difference) is S04's; `Chain4`, `chain4_poly`,
`Chain4.exists_zero`, `cub` and the proof of `cubic_error` are those of `E99Hoop/Sound`.
-/

open Real

namespace E99Hoop.Slim.S01

noncomputable section

/- ### The weights and the control value -/

/-- The weights of the uniform cubic B-spline in the cell `0 ≤ u ≤ 1`, at the nodes `-1, 0, 1, 2`. -/
def bw0 (u : ℝ) : ℝ := (1 - u) ^ 3 / 6
/-- The weight of the node `0`. -/
def bw1 (u : ℝ) : ℝ := (3 * u ^ 3 - 6 * u ^ 2 + 4) / 6
/-- The weight of the node `1`. -/
def bw2 (u : ℝ) : ℝ := (-3 * u ^ 3 + 3 * u ^ 2 + 3 * u + 1) / 6
/-- The weight of the node `2`. -/
def bw3 (u : ℝ) : ℝ := u ^ 3 / 6

/-- The control value of a node with the value `b` between the values `a` and `c`: `b` less a sixth of the second difference. -/
def ctl (a b c : ℝ) : ℝ := b - (c - 2 * b + a) / 6

theorem bw_sum (u : ℝ) : bw0 u + bw1 u + bw2 u + bw3 u = 1 := by
  simp only [bw0, bw1, bw2, bw3]
  ring

theorem bw0_nonneg {u : ℝ} (h1 : u ≤ 1) : 0 ≤ bw0 u := by
  rw [bw0]
  exact div_nonneg (pow_nonneg (by linarith) 3) (by norm_num)

theorem bw3_nonneg {u : ℝ} (h0 : 0 ≤ u) : 0 ≤ bw3 u := by
  rw [bw3]
  exact div_nonneg (pow_nonneg h0 3) (by norm_num)

theorem bw1_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ bw1 u := by
  have h2 : 0 ≤ (1 - u) * (1 + u * (1 - u)) := mul_nonneg (by linarith) (add_nonneg zero_le_one (mul_nonneg h0 (by linarith)))
  have e : 3 * u ^ 3 - 6 * u ^ 2 + 4 = 1 + 3 * ((1 - u) * (1 + u * (1 - u))) := by ring
  rw [bw1, e]
  exact div_nonneg (by linarith) (by norm_num)

theorem bw2_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ bw2 u := by
  have h2 : 0 ≤ u * (1 + u * (1 - u)) := mul_nonneg h0 (add_nonneg zero_le_one (mul_nonneg h0 (by linarith)))
  have e : -3 * u ^ 3 + 3 * u ^ 2 + 3 * u + 1 = 1 + 3 * (u * (1 + u * (1 - u))) := by ring
  rw [bw2, e]
  exact div_nonneg (by linarith) (by norm_num)

/- ### The cubic through four nodes, and the fourth difference -/

/-- **The error of the cubic through the nodes `-1, 0, 1, 2`, with its factor** (`TurnH.cubic_error` before its last cut). -/
theorem cubic_error_factor {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    g u ≤ Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u + (u + 1) * u * (1 - u) * (2 - u) / 24 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases h0.eq_or_lt with rfl | h0
  · rw [Sound.TurnH.cub]
    linarith
  rcases h1.eq_or_lt with rfl | h1
  · rw [Sound.TurnH.cub]
    linarith
  have hw : 0 < (u + 1) * u * (1 - u) * (2 - u) :=
    mul_pos (mul_pos (mul_pos (by linarith) h0) (by linarith)) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, g u - Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u = K * ((u + 1) * u * (1 - u) * (2 - u)) :=
    ⟨(g u - Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u) / ((u + 1) * u * (1 - u) * (2 - u)), (div_mul_cancel₀ _ hw.ne').symm⟩
  generalize hm : g (-1) = m at *
  generalize ha : g 0 = a at *
  generalize hb : g 1 = b at *
  generalize hd : g 2 = d at *
  have hc := h.add (Sound.TurnH.chain4_poly (-a) (-(-m / 3 - a / 2 + b - d / 6) - 2 * K) (-(m / 2 - a + b / 2) + K)
    (-(d / 6 - b / 2 + a / 2 - m / 6) + 2 * K) (-K))
  obtain ⟨x, hx⟩ := hc.exists_zero (a := -1) (b := 0) (c := u) (d := 1) (f := 2) (by norm_num) h0 h1 (by norm_num)
    (by rw [hm]; ring) (by rw [ha]; ring) (by rw [Sound.TurnH.cub] at hK; linear_combination hK) (by rw [hb]; ring) (by rw [hd]; ring)
  have h3 : K ≤ M / 24 := by
    have h4 := (le_abs_self _).trans (hM x)
    linarith
  have h8 : K * ((u + 1) * u * (1 - u) * (2 - u)) ≤ M / 24 * ((u + 1) * u * (1 - u) * (2 - u)) := mul_le_mul_of_nonneg_right h3 hw.le
  linarith

/-- **The fourth difference** of a function with `|g''''| ≤ M` is at most `M` (unit step, nodes `-2, …, 2`). -/
theorem fourth_diff_le {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) :
    |g (-2) - 4 * g (-1) + 6 * g 0 - 4 * g 1 + g 2| ≤ M := by
  generalize hm2 : g (-2) = m2
  generalize hm : g (-1) = m
  generalize ha : g 0 = a
  generalize hb : g 1 = b
  generalize hd : g 2 = d
  have hc := h.add (Sound.TurnH.chain4_poly (-a) (-((-d + 8 * b - 8 * m + m2) / 12)) (-((-d + 16 * b - 30 * a + 16 * m - m2) / 24))
    (-((d - 2 * b + 2 * m - m2) / 12)) (-((m2 - 4 * m + 6 * a - 4 * b + d) / 24)))
  obtain ⟨x, hx⟩ := hc.exists_zero (a := -2) (b := -1) (c := 0) (d := 1) (f := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hm2]; ring) (by rw [hm]; ring) (by rw [ha]; ring) (by rw [hb]; ring) (by rw [hd]; ring)
  have h4 := hM x
  have e : m2 - 4 * m + 6 * a - 4 * b + d = G4 x := by linarith
  rw [e]
  exact h4

/- ### One cell, unit step -/

/-- **The spline of the control values with the sharp error** (unit step): the four control values of the nodes `-1, 0, 1, 2`. -/
theorem spline_unit {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    g u ≤ bw0 u * ctl (g (-2)) (g (-1)) (g 0) + bw1 u * ctl (g (-1)) (g 0) (g 1) + bw2 u * ctl (g 0) (g 1) (g 2) +
      bw3 u * ctl (g 1) (g 2) (g 3) + (1 / 36 + (u * (1 - u)) ^ 2 / 24) * M := by
  have k := cubic_error_factor h hM h0 h1
  have d0 := fourth_diff_le h hM
  have d1 : |g (-1) - 4 * g 0 + 6 * g 1 - 4 * g 2 + g 3| ≤ M := by
    have d := fourth_diff_le (h.comp_lin 1 1) (M := M) (fun s => by simpa using hM (1 + 1 * s))
    convert d using 2
    norm_num
  have e : bw0 u * ctl (g (-2)) (g (-1)) (g 0) + bw1 u * ctl (g (-1)) (g 0) (g 1) + bw2 u * ctl (g 0) (g 1) (g 2) +
      bw3 u * ctl (g 1) (g 2) (g 3) = Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u -
        ((1 - u) ^ 3 * (g (-2) - 4 * g (-1) + 6 * g 0 - 4 * g 1 + g 2) + u ^ 3 * (g (-1) - 4 * g 0 + 6 * g 1 - 4 * g 2 + g 3)) / 36 := by
    simp only [bw0, bw1, bw2, bw3, ctl, Sound.TurnH.cub]
    ring
  have b0 : (1 - u) ^ 3 * (g (-2) - 4 * g (-1) + 6 * g 0 - 4 * g 1 + g 2) ≤ (1 - u) ^ 3 * M :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans d0) (pow_nonneg (by linarith) 3)
  have b1 : u ^ 3 * (g (-1) - 4 * g 0 + 6 * g 1 - 4 * g 2 + g 3) ≤ u ^ 3 * M :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans d1) (pow_nonneg h0 3)
  have e2 : ((1 - u) ^ 3 * M + u ^ 3 * M) / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24 * M = (1 / 36 + (u * (1 - u)) ^ 2 / 24) * M := by
    ring
  rw [e]
  linarith

/-- **One test a node** (unit step): if the four control values of the nodes round a cell are at most `t`, so is `g` on the cell, up to
`35/1152·M`. -/
theorem spline_unit_le {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) {t : ℝ} (c0 : ctl (g (-2)) (g (-1)) (g 0) ≤ t) (c1 : ctl (g (-1)) (g 0) (g 1) ≤ t)
    (c2 : ctl (g 0) (g 1) (g 2) ≤ t) (c3 : ctl (g 1) (g 2) (g 3) ≤ t) : g u ≤ t + 35 / 1152 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have k := spline_unit h hM h0 h1
  have e0 := mul_le_mul_of_nonneg_left c0 (bw0_nonneg h1)
  have e1 := mul_le_mul_of_nonneg_left c1 (bw1_nonneg h0 h1)
  have e2 := mul_le_mul_of_nonneg_left c2 (bw2_nonneg h0 h1)
  have e3 := mul_le_mul_of_nonneg_left c3 (bw3_nonneg h0)
  have es : bw0 u * t + bw1 u * t + bw2 u * t + bw3 u * t = t := by linear_combination t * bw_sum u
  have h2 : 0 ≤ u * (1 - u) := mul_nonneg h0 (by linarith)
  have h3 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hq : (u * (1 - u)) ^ 2 ≤ 1 / 16 := by
    rw [sq]
    calc u * (1 - u) * (u * (1 - u)) ≤ 1 / 4 * (1 / 4) := mul_le_mul h3 h3 h2 (by norm_num)
      _ = 1 / 16 := by norm_num
  have hb : (1 / 36 + (u * (1 - u)) ^ 2 / 24) * M ≤ 35 / 1152 * M := mul_le_mul_of_nonneg_right (by linarith) hM0
  linarith

/-- **The cell alone** (unit step): the cubic through the nodes `-1, 0, 1, 2` is a mean of the two node values and the two control values
of the cell's ends. -/
theorem spline_cell {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    g u ≤ (1 - u) ^ 3 * g 0 + (1 - u) * u * (2 - u) * ctl (g (-1)) (g 0) (g 1) + u ^ 3 * g 1 +
      u * (1 - u) * (1 + u) * ctl (g 0) (g 1) (g 2) + (u + 1) * u * (1 - u) * (2 - u) / 24 * M := by
  have k := cubic_error_factor h hM h0 h1
  have e : Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u = (1 - u) ^ 3 * g 0 + (1 - u) * u * (2 - u) * ctl (g (-1)) (g 0) (g 1) +
      u ^ 3 * g 1 + u * (1 - u) * (1 + u) * ctl (g 0) (g 1) (g 2) := by
    simp only [ctl, Sound.TurnH.cub]
    ring
  rw [e] at k
  exact k

/-- The cell alone: if the two node values and the two control values of the cell's ends are at most `t`, so is `g` on the cell, up to
`3/128·M`. -/
theorem spline_cell_le {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) {t : ℝ} (a0 : g 0 ≤ t) (a1 : g 1 ≤ t) (c0 : ctl (g (-1)) (g 0) (g 1) ≤ t)
    (c1 : ctl (g 0) (g 1) (g 2) ≤ t) : g u ≤ t + 3 / 128 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have s0 : 0 ≤ 1 - u := by linarith
  have k := spline_cell h hM h0 h1
  have e0 := mul_le_mul_of_nonneg_left a0 (pow_nonneg s0 3)
  have e1 := mul_le_mul_of_nonneg_left c0 (mul_nonneg (mul_nonneg s0 h0) (by linarith : (0 : ℝ) ≤ 2 - u))
  have e2 := mul_le_mul_of_nonneg_left a1 (pow_nonneg h0 3)
  have e3 := mul_le_mul_of_nonneg_left c1 (mul_nonneg (mul_nonneg h0 s0) (by linarith : (0 : ℝ) ≤ 1 + u))
  have es : (1 - u) ^ 3 * t + (1 - u) * u * (2 - u) * t + u ^ 3 * t + u * (1 - u) * (1 + u) * t = t := by ring
  have h5 : (u + 1) * u * (1 - u) * (2 - u) ≤ 9 / 16 := by
    have h6 : (u + 1) * u * (1 - u) * (2 - u) = 9 / 16 - (u - 1 / 2) ^ 2 * (5 / 2 - (u - 1 / 2) ^ 2) := by ring
    have h7 : (u - 1 / 2) ^ 2 ≤ 1 := by nlinarith
    rw [h6]
    nlinarith [mul_nonneg (sq_nonneg (u - 1 / 2)) (by linarith : (0 : ℝ) ≤ 5 / 2 - (u - 1 / 2) ^ 2)]
  have hb : (u + 1) * u * (1 - u) * (2 - u) / 24 * M ≤ 3 / 128 * M := mul_le_mul_of_nonneg_right (by linarith) hM0
  linarith

/- ### A whole grid, any step -/

/-- Every control value of the grid values `v` is at most `t`. -/
def SplineLE (v : ℤ → ℝ) (t : ℝ) : Prop := ∀ j : ℤ, ctl (v (j - 1)) (v j) (v (j + 1)) ≤ t

/-- Every value and every control value of the grid values `v` is at most `t`. -/
def CellLE (v : ℤ → ℝ) (t : ℝ) : Prop := ∀ j : ℤ, v j ≤ t ∧ ctl (v (j - 1)) (v j) (v (j + 1)) ≤ t

/-- **From the control values of a grid to every point:** one test a node, the loss `35/1152·η⁴·M`. -/
theorem le_of_splineLE {f F1 F2 F3 F4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM : ∀ s : ℝ, |F4 s| ≤ M) (ω₀ t : ℝ) {η : ℝ}
    (hη : 0 < η) (hc : SplineLE (fun j : ℤ => f (ω₀ + η * (j : ℝ))) t) (ω : ℝ) : f ω ≤ t + 35 / 1152 * η ^ 4 * M := by
  have hc' : ∀ j : ℤ, ctl (f (ω₀ + η * ((j - 1 : ℤ) : ℝ))) (f (ω₀ + η * (j : ℝ))) (f (ω₀ + η * ((j + 1 : ℤ) : ℝ))) ≤ t := hc
  set j : ℤ := ⌊(ω - ω₀) / η⌋ with hj
  set u : ℝ := (ω - ω₀) / η - (j : ℝ) with hu
  have h0 : 0 ≤ u := by rw [hu]; linarith [Int.floor_le ((ω - ω₀) / η)]
  have h1 : u ≤ 1 := by rw [hu]; linarith [Int.lt_floor_add_one ((ω - ω₀) / η)]
  have hω : ω₀ + η * (j : ℝ) + η * u = ω := by
    rw [hu]
    field_simp
    ring
  have hg := h.comp_lin (ω₀ + η * (j : ℝ)) η
  have hM' : ∀ s : ℝ, |η ^ 4 * F4 (ω₀ + η * (j : ℝ) + η * s)| ≤ η ^ 4 * M := fun s => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < η ^ 4)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have c0 : ctl (f (ω₀ + η * (j : ℝ) + η * (-2))) (f (ω₀ + η * (j : ℝ) + η * (-1))) (f (ω₀ + η * (j : ℝ) + η * 0)) ≤ t := by
    convert hc' (j - 1) using 3 <;> push_cast <;> ring
  have c1 : ctl (f (ω₀ + η * (j : ℝ) + η * (-1))) (f (ω₀ + η * (j : ℝ) + η * 0)) (f (ω₀ + η * (j : ℝ) + η * 1)) ≤ t := by
    convert hc' j using 3 <;> push_cast <;> ring
  have c2 : ctl (f (ω₀ + η * (j : ℝ) + η * 0)) (f (ω₀ + η * (j : ℝ) + η * 1)) (f (ω₀ + η * (j : ℝ) + η * 2)) ≤ t := by
    convert hc' (j + 1) using 3 <;> push_cast <;> ring
  have c3 : ctl (f (ω₀ + η * (j : ℝ) + η * 1)) (f (ω₀ + η * (j : ℝ) + η * 2)) (f (ω₀ + η * (j : ℝ) + η * 3)) ≤ t := by
    convert hc' (j + 2) using 3 <;> push_cast <;> ring
  have k := spline_unit_le hg hM' h0 h1 c0 c1 c2 c3
  simp only [hω] at k
  linarith

/-- **From the values and control values of a grid to every point,** with the smaller loss `3/128·η⁴·M`. -/
theorem le_of_cellLE {f F1 F2 F3 F4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM : ∀ s : ℝ, |F4 s| ≤ M) (ω₀ t : ℝ) {η : ℝ}
    (hη : 0 < η) (hc : CellLE (fun j : ℤ => f (ω₀ + η * (j : ℝ))) t) (ω : ℝ) : f ω ≤ t + 3 / 128 * η ^ 4 * M := by
  have hv : ∀ j : ℤ, f (ω₀ + η * (j : ℝ)) ≤ t := fun j => (hc j).1
  have hc' : ∀ j : ℤ, ctl (f (ω₀ + η * ((j - 1 : ℤ) : ℝ))) (f (ω₀ + η * (j : ℝ))) (f (ω₀ + η * ((j + 1 : ℤ) : ℝ))) ≤ t := fun j => (hc j).2
  set j : ℤ := ⌊(ω - ω₀) / η⌋ with hj
  set u : ℝ := (ω - ω₀) / η - (j : ℝ) with hu
  have h0 : 0 ≤ u := by rw [hu]; linarith [Int.floor_le ((ω - ω₀) / η)]
  have h1 : u ≤ 1 := by rw [hu]; linarith [Int.lt_floor_add_one ((ω - ω₀) / η)]
  have hω : ω₀ + η * (j : ℝ) + η * u = ω := by
    rw [hu]
    field_simp
    ring
  have hg := h.comp_lin (ω₀ + η * (j : ℝ)) η
  have hM' : ∀ s : ℝ, |η ^ 4 * F4 (ω₀ + η * (j : ℝ) + η * s)| ≤ η ^ 4 * M := fun s => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < η ^ 4)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have a0 : f (ω₀ + η * (j : ℝ) + η * 0) ≤ t := by
    convert hv j using 2
    ring
  have a1 : f (ω₀ + η * (j : ℝ) + η * 1) ≤ t := by
    convert hv (j + 1) using 2
    push_cast
    ring
  have c0 : ctl (f (ω₀ + η * (j : ℝ) + η * (-1))) (f (ω₀ + η * (j : ℝ) + η * 0)) (f (ω₀ + η * (j : ℝ) + η * 1)) ≤ t := by
    convert hc' j using 3 <;> push_cast <;> ring
  have c1 : ctl (f (ω₀ + η * (j : ℝ) + η * 0)) (f (ω₀ + η * (j : ℝ) + η * 1)) (f (ω₀ + η * (j : ℝ) + η * 2)) ≤ t := by
    convert hc' (j + 1) using 3 <;> push_cast <;> ring
  have k := spline_cell_le hg hM' h0 h1 a0 a1 c0 c1
  simp only [hω] at k
  linarith

end

end E99Hoop.Slim.S01
