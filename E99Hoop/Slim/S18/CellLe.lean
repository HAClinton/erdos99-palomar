module

public import E99Hoop.Slim.S04.LevelStmt

@[expose] public section

/-!
# The level design: the tensor step

* `lf_*`: sums, multiples and linear changes of the variable of functions with a local bound of the fourth derivative (`LocalFour`);
* `row_lf`: a row applied to a family of such functions; `app_comm`, `app_three`: rows in different directions commute;
* `fL_lf_x`, `fL_lf_y`: `fL` in one corner, the other fixed: only two of the three sides move;
* `cell_core`: from the tests to the control values in the turn at a real point `(x, y)`; `cellLe`: `CellLe` from `FLStmt`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

/- ### Local bounds of the fourth derivative -/

theorem lf_const (c p q : ℝ) : LocalFour (fun _ : ℝ => c) p q 0 :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    ⟨fun s => hasDerivAt_const s c, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0⟩,
    fun _ _ _ => abs_zero.le⟩

theorem lf_add {f g : ℝ → ℝ} {p q M N : ℝ} (hf : LocalFour f p q M) (hg : LocalFour g p q N) :
    LocalFour (fun s : ℝ => f s + g s) p q (M + N) := by
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hf
  obtain ⟨G1, G2, G3, G4, hG, bG⟩ := hg
  exact ⟨fun s => F1 s + G1 s, fun s => F2 s + G2 s, fun s => F3 s + G3 s, fun s => F4 s + G4 s, hF.add hG,
    fun s h0 h1 => (abs_add_le (F4 s) (G4 s)).trans (add_le_add (bF s h0 h1) (bG s h0 h1))⟩

theorem lf_smul {f : ℝ → ℝ} {p q M : ℝ} (hf : LocalFour f p q M) (c : ℝ) : LocalFour (fun s : ℝ => c * f s) p q (|c| * M) := by
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hf
  refine ⟨fun s => c * F1 s, fun s => c * F2 s, fun s => c * F3 s, fun s => c * F4 s, hF.const_mul c, fun s h0 h1 => ?_⟩
  show |c * F4 s| ≤ |c| * M
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bF s h0 h1) (abs_nonneg c)

theorem lf_mono {f : ℝ → ℝ} {p q M N : ℝ} (hf : LocalFour f p q M) (h : M ≤ N) : LocalFour f p q N := by
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hf
  exact ⟨F1, F2, F3, F4, hF, fun s h0 h1 => (bF s h0 h1).trans h⟩

theorem lf_congr {f g : ℝ → ℝ} {p q M : ℝ} (hf : LocalFour f p q M) (h : ∀ s : ℝ, g s = f s) : LocalFour g p q M := by
  rw [show g = f from funext h]
  exact hf

/-- The variable replaced by a linear function of it. -/
theorem lf_lin {f : ℝ → ℝ} {p q M : ℝ} (hf : LocalFour f p q M) (c₀ c₁ : ℝ) {p' q' : ℝ}
    (h : ∀ s : ℝ, p' ≤ s → s ≤ q' → p ≤ c₀ + c₁ * s ∧ c₀ + c₁ * s ≤ q) : LocalFour (fun s : ℝ => f (c₀ + c₁ * s)) p' q' (c₁ ^ 4 * M) := by
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hf
  refine ⟨fun s => c₁ * F1 (c₀ + c₁ * s), fun s => c₁ ^ 2 * F2 (c₀ + c₁ * s), fun s => c₁ ^ 3 * F3 (c₀ + c₁ * s),
    fun s => c₁ ^ 4 * F4 (c₀ + c₁ * s), hF.comp_lin c₀ c₁, fun s h0 h1 => ?_⟩
  have h4 : 0 ≤ c₁ ^ 4 := by positivity
  show |c₁ ^ 4 * F4 (c₀ + c₁ * s)| ≤ c₁ ^ 4 * M
  rw [abs_mul, abs_of_nonneg h4]
  exact mul_le_mul_of_nonneg_left (bF _ (h s h0 h1).1 (h s h0 h1).2) h4

/- ### Rows -/

theorem lf_sum (f : ℤ → ℝ → ℝ) {p q M : ℝ} (l : List (ℤ × ℤ)) (h : ∀ z ∈ l, LocalFour (f z.1) p q M) :
    LocalFour (fun s : ℝ => (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 s).sum) p q ((l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum * M) := by
  induction l with
  | nil => exact lf_mono (lf_congr (lf_const 0 p q) fun s => by simp) (by simp)
  | cons a l ih =>
    have h1 := lf_smul (h a (by simp)) (a.2 : ℝ)
    have h2 := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine lf_mono (lf_congr (lf_add h1 h2) fun s => ?_) (le_of_eq ?_)
    · simp only [List.map_cons, List.sum_cons]
    · simp only [List.map_cons, List.sum_cons]
      ring

/-- **A row applied to a family of functions.** -/
theorem row_lf (r : Row) (hD : 0 < r.D) (f : ℤ → ℝ → ℝ) {p q M ν : ℝ} (hM : 0 ≤ M)
    (hν : (r.l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * (r.D : ℝ)) (h : ∀ z ∈ r.l, LocalFour (f z.1) p q M) :
    LocalFour (fun s : ℝ => r.app fun i : ℤ => f i s) p q (ν * M) := by
  have hD' : (0 : ℝ) < (r.D : ℝ) := by exact_mod_cast hD
  refine lf_mono (lf_congr (lf_smul (lf_sum f r.l h) (1 / (r.D : ℝ))) fun s => ?_) ?_
  · show (r.l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 s).sum / (r.D : ℝ) = 1 / (r.D : ℝ) * (r.l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 s).sum
    ring
  · rw [abs_of_pos (one_div_pos.2 hD')]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((div_le_iff₀ hD').2 hν) hM)
    ring

theorem sum_lin (l : List (ℤ × ℤ)) (c : ℝ) (a b : ℤ → ℝ) : (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * (c * a z.1 + b z.1)).sum =
    c * (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * a z.1).sum + (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * b z.1).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem app_lin (r : Row) (c : ℝ) (a b : ℤ → ℝ) : (r.app fun i : ℤ => c * a i + b i) = c * r.app a + r.app b := by
  simp only [Row.app, sum_lin]
  ring

theorem app_zero (r : Row) : (r.app fun _ : ℤ => (0 : ℝ)) = 0 := by simp [Row.app]

theorem app_div (r : Row) (c : ℝ) (a : ℤ → ℝ) : (r.app fun i : ℤ => a i / c) = r.app a / c := by
  have h := app_lin r (1 / c) a fun _ : ℤ => (0 : ℝ)
  rw [app_zero] at h
  rw [show (fun i : ℤ => a i / c) = fun i : ℤ => 1 / c * a i + 0 from funext fun i => by ring, h]
  ring

theorem sum_app (l : List (ℤ × ℤ)) (s : Row) (f : ℤ → ℤ → ℝ) : (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * s.app fun j : ℤ => f z.1 j).sum =
    s.app fun j : ℤ => (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 j).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (app_zero s).symm
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (app_lin s (x.2 : ℝ) (fun j : ℤ => f x.1 j) fun j : ℤ => (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 j).sum).symm

/-- **Two rows commute.** -/
theorem app_comm (r s : Row) (f : ℤ → ℤ → ℝ) : (r.app fun i : ℤ => s.app fun j : ℤ => f i j) = s.app fun j : ℤ => r.app fun i : ℤ => f i j := by
  have h1 : (r.app fun i : ℤ => s.app fun j : ℤ => f i j) = (s.app fun j : ℤ => (r.l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 j).sum) / (r.D : ℝ) :=
    congrArg (fun v : ℝ => v / (r.D : ℝ)) (sum_app r.l s f)
  exact h1.trans (app_div s (r.D : ℝ) fun j : ℤ => (r.l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 j).sum).symm

theorem app_three (c ρ σ : Row) (f : ℤ → ℤ → ℤ → ℝ) : (σ.app fun k : ℤ => ρ.app fun j : ℤ => c.app fun i : ℤ => f i j k) =
    c.app fun i : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ => f i j k :=
  calc (σ.app fun k : ℤ => ρ.app fun j : ℤ => c.app fun i : ℤ => f i j k)
      = ρ.app fun j : ℤ => σ.app fun k : ℤ => c.app fun i : ℤ => f i j k := app_comm σ ρ fun k j : ℤ => c.app fun i : ℤ => f i j k
    _ = ρ.app fun j : ℤ => c.app fun i : ℤ => σ.app fun k : ℤ => f i j k :=
        congrArg (Row.app ρ) (funext fun j : ℤ => app_comm σ c fun k i : ℤ => f i j k)
    _ = c.app fun i : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ => f i j k := app_comm ρ c fun j i : ℤ => σ.app fun k : ℤ => f i j k

theorem cellCtl_pos (i : ℤ) : 0 < (Row.ctl i).D := by
  show 0 < 6
  norm_num

theorem cellCtl_norm (i : ℤ) : ((Row.ctl i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ 5 / 3 * ((Row.ctl i).D : ℝ) := by
  simp only [Row.ctl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem cellCtl_app (i : ℤ) (f : ℤ → ℝ) : (Row.ctl i).app f = E99Hoop.Slim.S01.ctl (f (i - 1)) (f i) (f (i + 1)) := by
  simp only [Row.app, Row.ctl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E99Hoop.Slim.S01.ctl]
  push_cast
  ring

/- ### `fL` in one corner -/

/-- In `x`, at a fixed turn and a fixed `y`: the far side and the side `Q → T` move. -/
theorem fL_lf_x {ws : List WaveCoef} {O : ℝ²} {α d M₁ M₃ lx hx ly hy : ℝ} (hd : 0 ≤ d)
    (h1 : SideFour ws O (circR α) (2 * α + d * min lx ly) (2 * α + d * max hx hy) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - d * (hx + hy)) (2 * π - 4 * α - d * (lx + ly)) M₃) (T : ℝ) {y : ℝ} (y0 : ly ≤ y) (y1 : y ≤ hy) :
    LocalFour (fun x : ℝ => fL ws O α T (d * x) (d * y)) lx hx (d ^ 4 * (M₁ + M₃)) := by
  obtain ⟨-, h1v⟩ := h1
  obtain ⟨h3u, -⟩ := h3
  have m0 := mul_le_mul_of_nonneg_left y0 hd
  have m1 := mul_le_mul_of_nonneg_left y1 hd
  have a : LocalFour (fun s : ℝ => Gs ws O (circR α) (T - 2 * α + -d * s) T) lx hx ((-d) ^ 4 * M₁) := by
    refine lf_lin (h1v T) (T - 2 * α) (-d) fun s s0 s1 => ?_
    have k0 := mul_le_mul_of_nonneg_left ((min_le_left lx ly).trans s0) hd
    have k1 := mul_le_mul_of_nonneg_left (s1.trans (le_max_left hx hy)) hd
    constructor <;> linarith only [k0, k1]
  have b : LocalFour (fun s : ℝ => Gs ws O (circR α) (T + 2 * α + d * y) (T - 2 * α + 2 * π + -d * s)) lx hx ((-d) ^ 4 * M₃) := by
    refine lf_lin (h3u (T + 2 * α + d * y)) (T - 2 * α + 2 * π) (-d) fun s s0 s1 => ?_
    have k0 := mul_le_mul_of_nonneg_left s0 hd
    have k1 := mul_le_mul_of_nonneg_left s1 hd
    constructor <;> linarith only [k0, k1, m0, m1]
  have c := lf_add (lf_add (lf_const (Gs ws O (circR α) T (T + 2 * α + d * y)) lx hx) b) a
  have e : ∀ s : ℝ, fL ws O α T (d * s) (d * y) = Gs ws O (circR α) T (T + 2 * α + d * y) +
      Gs ws O (circR α) (T + 2 * α + d * y) (T - 2 * α + 2 * π + -d * s) + Gs ws O (circR α) (T - 2 * α + -d * s) T := by
    intro s
    rw [fL, show T - 2 * α - d * s + 2 * π = T - 2 * α + 2 * π + -d * s by ring, show T - 2 * α - d * s = T - 2 * α + -d * s by ring]
  exact lf_mono (lf_congr c e) (le_of_eq (by ring))

/-- In `y`, at a fixed turn and a fixed `x`: the side `T → P` and the far side move. -/
theorem fL_lf_y {ws : List WaveCoef} {O : ℝ²} {α d M₁ M₃ lx hx ly hy : ℝ} (hd : 0 ≤ d)
    (h1 : SideFour ws O (circR α) (2 * α + d * min lx ly) (2 * α + d * max hx hy) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - d * (hx + hy)) (2 * π - 4 * α - d * (lx + ly)) M₃) (T : ℝ) {x : ℝ} (x0 : lx ≤ x) (x1 : x ≤ hx) :
    LocalFour (fun y : ℝ => fL ws O α T (d * x) (d * y)) ly hy (d ^ 4 * (M₁ + M₃)) := by
  obtain ⟨h1u, -⟩ := h1
  obtain ⟨-, h3v⟩ := h3
  have m0 := mul_le_mul_of_nonneg_left x0 hd
  have m1 := mul_le_mul_of_nonneg_left x1 hd
  have a : LocalFour (fun s : ℝ => Gs ws O (circR α) T (T + 2 * α + d * s)) ly hy (d ^ 4 * M₁) := by
    refine lf_lin (h1u T) (T + 2 * α) d fun s s0 s1 => ?_
    have k0 := mul_le_mul_of_nonneg_left ((min_le_right lx ly).trans s0) hd
    have k1 := mul_le_mul_of_nonneg_left (s1.trans (le_max_right hx hy)) hd
    constructor <;> linarith only [k0, k1]
  have b : LocalFour (fun s : ℝ => Gs ws O (circR α) (T + 2 * α + d * s) (T - 2 * α - d * x + 2 * π)) ly hy (d ^ 4 * M₃) := by
    refine lf_lin (h3v (T - 2 * α - d * x + 2 * π)) (T + 2 * α) d fun s s0 s1 => ?_
    have k0 := mul_le_mul_of_nonneg_left s0 hd
    have k1 := mul_le_mul_of_nonneg_left s1 hd
    constructor <;> linarith only [k0, k1, m0, m1]
  have c := lf_add (lf_add a b) (lf_const (Gs ws O (circR α) (T - 2 * α - d * x) T) ly hy)
  exact lf_mono (lf_congr c fun s => rfl) (le_of_eq (by ring))

/- ### The tensor step -/

/-- **From the tests to a real point `(x, y)`**, for the control values in the turn. -/
theorem cell_core {ws : List WaveCoef} {O : ℝ²} {α ω₀ η d m M₁ M₃ : ℝ} {rx ry : List Row} {p q Kx νx p' q' Ky νy : ℝ} {lx hx ly hy : ℤ}
    (Rx : Rule rx p q Kx νx lx hx) (Ry : Rule ry p' q' Ky νy ly hy) (hν : 0 ≤ νx) (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃) (hd : 0 ≤ d)
    (h1 : SideFour ws O (circR α) (2 * α + d * min (lx : ℝ) (ly : ℝ)) (2 * α + d * max (hx : ℝ) (hy : ℝ)) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - d * ((hx : ℝ) + (hy : ℝ))) (2 * π - 4 * α - d * ((lx : ℝ) + (ly : ℝ))) M₃)
    (ht : ∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, ((Row.ctl t).app fun i : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ =>
      fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * (k : ℝ))) ≤ -m)
    {x y : ℝ} (x0 : p ≤ x) (x1 : x ≤ q) (y0 : p' ≤ y) (y1 : y ≤ q') (t : ℤ) :
    ((Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * x) (d * y)) ≤ -m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃) := by
  have hM : 0 ≤ d ^ 4 * (M₁ + M₃) := by positivity
  have hM' : 0 ≤ 5 / 3 * (d ^ 4 * (M₁ + M₃)) := by positivity
  have hM'' : 0 ≤ νx * (5 / 3 * (d ^ 4 * (M₁ + M₃))) := mul_nonneg hν hM'
  have y0' : (ly : ℝ) ≤ y := Ry.inside.1.trans y0
  have y1' : y ≤ (hy : ℝ) := y1.trans Ry.inside.2
  -- in `y`, on the nodes in `x`
  have hY : ∀ ρ ∈ rx, (ρ.app fun j : ℤ => (Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * y)) ≤
      -m + Ky * (νx * (5 / 3 * (d ^ 4 * (M₁ + M₃)))) := by
    intro ρ hρ
    have hl : LocalFour (fun y' : ℝ => ρ.app fun j : ℤ => (Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * y'))
        (ly : ℝ) (hy : ℝ) (νx * (5 / 3 * (d ^ 4 * (M₁ + M₃)))) := by
      refine row_lf ρ (Rx.pos ρ hρ) (fun (j : ℤ) (y' : ℝ) => (Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * y'))
        hM' (Rx.norm ρ hρ) fun z hz => ?_
      have z0 : (lx : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast (Rx.nodes ρ hρ z hz).1
      have z1 : (z.1 : ℝ) ≤ (hx : ℝ) := by exact_mod_cast (Rx.nodes ρ hρ z hz).2
      exact row_lf (Row.ctl t) (cellCtl_pos t) (fun (i : ℤ) (y' : ℝ) => fL ws O α (ω₀ + η * (i : ℝ)) (d * (z.1 : ℝ)) (d * y')) hM (cellCtl_norm t)
        fun w _ => fL_lf_y hd h1 h3 (ω₀ + η * (w.1 : ℝ)) z0 z1
    obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hl
    refine Ry.le _ F1 F2 F3 F4 _ (-m) hF hM'' bF (fun σ hσ => ?_) y y0 y1
    exact (app_three (Row.ctl t) ρ σ fun i j k : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * (k : ℝ))).trans_le (ht ρ hρ σ hσ t)
  -- in `x`
  have hl : LocalFour (fun x' : ℝ => (Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * x') (d * y)) (lx : ℝ) (hx : ℝ)
      (5 / 3 * (d ^ 4 * (M₁ + M₃))) :=
    row_lf (Row.ctl t) (cellCtl_pos t) (fun (i : ℤ) (x' : ℝ) => fL ws O α (ω₀ + η * (i : ℝ)) (d * x') (d * y)) hM (cellCtl_norm t)
      fun w _ => fL_lf_x hd h1 h3 (ω₀ + η * (w.1 : ℝ)) y0' y1'
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hl
  refine (Rx.le _ F1 F2 F3 F4 _ _ hF hM' bF hY x x0 x1).trans (le_of_eq ?_)
  ring

/-- **The analysis of one rectangle** (`CellLe`), from the sum of the three sides (`FLStmt`). -/
theorem cellLe (hFL : FLStmt) : CellLe := by
  intro ws C hF α O ω₀ m M₁ M₃ n g rx ry p q Kx νx p' q' Ky νy lx hx ly hy hn Rx Ry _ hν _ hM₁ hM₃ d h1 h3 ht t x y x0 x1 y0 y1 hs
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hη : 0 < 2 * π / (n : ℝ) := by positivity
  have hd : 0 ≤ d := by
    show 0 ≤ 2 * ang g
    rw [ang]
    positivity
  have core : ∀ i : ℤ, ((Row.ctl i).app fun i' : ℤ => fL ws O α (ω₀ + 2 * π / (n : ℝ) * (i' : ℝ)) (d * x) (d * y)) ≤
      -m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃) := fun i => cell_core Rx Ry hν hM₁ hM₃ hd h1 h3 ht x0 x1 y0 y1 i
  clear_value d
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := TurnH.circSum_turn hF O hs
  have e : ∀ ω : ℝ, fL ws O α ω (d * x) (d * y) = circSum (tablePhi ws) O (2 * α + d * y + 1 * ω) α (α + d * x / 2)
      (π - (α + d * x / 2) - (α + d * y / 2)) + -excess α (α + d * x / 2) (α + d * y / 2) := by
    intro ω
    have h := hFL ws O α (d * x / 2) (d * y / 2) ω hs
    rw [show 2 * (d * x / 2) = d * x by ring, show 2 * (d * y / 2) = d * y by ring] at h
    rw [h, show ω + 2 * α + d * y = 2 * α + d * y + 1 * ω by ring, sub_eq_add_neg]
  have h0 : TurnH.Chain4 (fun _ : ℝ => -excess α (α + d * x / 2) (α + d * y / 2)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => (0 : ℝ)) :=
    ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0⟩
  have hc2 := ((hc.comp_lin (2 * α + d * y) 1).add h0).congr e
  have hb2 : ∀ s : ℝ, |1 ^ 4 * F4 (2 * α + d * y + 1 * s) + 0| ≤ C.d4tot (circR α) := by
    intro s
    rw [show (1 : ℝ) ^ 4 * F4 (2 * α + d * y + 1 * s) + 0 = F4 (2 * α + d * y + 1 * s) by ring]
    exact hb _
  have hsp : E99Hoop.Slim.S01.SplineLE (fun j : ℤ => fL ws O α (ω₀ + 2 * π / (n : ℝ) * (j : ℝ)) (d * x) (d * y))
      (-m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃)) := by
    intro j
    have k := core j
    rw [cellCtl_app] at k
    exact k
  refine (E99Hoop.Slim.S01.le_of_splineLE hc2 hb2 ω₀ _ hη hsp t).trans (le_of_eq ?_)
  rw [errL]
  ring

end

end E99Hoop.Slim.S18
