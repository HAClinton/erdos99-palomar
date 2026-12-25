module

public import E99Hoop.Slim.S18.DStmt

@[expose] public section

/-!
# The fourth derivative of one unit step along any path (D1 of `SideFourStmt`)

* `chain4_mul`: Leibniz' rule for `Chain4`; `chain4_comp`: the chain rule; `chain4_E`: `E_k` along a path;
* `norm_four`: the triangle inequality for the fourth derivative of `W(β(s))·E(y(s))`;
* `wave_quart`, `step_quart`: one wave, a table, with the sums over the waves at the direction itself (`qS`);
* **`quartStmt : QuartStmt`**.

`wave_turn` of `E99Hoop/Sound/Fourth.lean` is the case of a rigid turn; its proof is the model.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

/-- Leibniz' rule up to the fourth derivative. -/
theorem chain4_mul {U U1 U2 U3 U4 G G1 G2 G3 G4 : ℝ → ℂ} (hU : TurnH.Chain4 U U1 U2 U3 U4) (hG : TurnH.Chain4 G G1 G2 G3 G4) :
    TurnH.Chain4 (fun s : ℝ => U s * G s) (fun s : ℝ => U1 s * G s + U s * G1 s) (fun s : ℝ => U2 s * G s + 2 * (U1 s * G1 s) + U s * G2 s)
      (fun s : ℝ => U3 s * G s + 3 * (U2 s * G1 s) + 3 * (U1 s * G2 s) + U s * G3 s)
      (fun s : ℝ => U4 s * G s + 4 * (U3 s * G1 s) + 6 * (U2 s * G2 s) + 4 * (U1 s * G3 s) + U s * G4 s) := by
  refine ⟨fun s => (hU.d1 s).mul (hG.d1 s), fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine (((hU.d2 s).mul (hG.d1 s)).add ((hU.d1 s).mul (hG.d2 s))).congr_deriv ?_
    ring
  · refine ((((hU.d3 s).mul (hG.d1 s)).add (((hU.d2 s).mul (hG.d2 s)).const_mul 2)).add ((hU.d1 s).mul (hG.d3 s))).congr_deriv ?_
    ring
  · refine (((((hU.d4 s).mul (hG.d1 s)).add (((hU.d3 s).mul (hG.d2 s)).const_mul 3)).add (((hU.d2 s).mul (hG.d3 s)).const_mul 3)).add
      ((hU.d1 s).mul (hG.d4 s))).congr_deriv ?_
    ring

/-- The chain rule up to the fourth derivative; `f 0, f 1, …` are the derivatives of `f 0`. -/
theorem chain4_comp {f : ℕ → ℝ → ℂ} (hf : ∀ (j : ℕ) (t : ℝ), HasDerivAt (f j) (f (j + 1) t) t) {β β1 β2 β3 β4 : ℝ → ℝ}
    (hβ : TurnH.Chain4 β β1 β2 β3 β4) :
    TurnH.Chain4 (fun s : ℝ => f 0 (β s)) (fun s : ℝ => (β1 s : ℂ) * f 1 (β s))
      (fun s : ℝ => (β1 s : ℂ) * (β1 s : ℂ) * f 2 (β s) + (β2 s : ℂ) * f 1 (β s))
      (fun s : ℝ => (β1 s : ℂ) * (β1 s : ℂ) * (β1 s : ℂ) * f 3 (β s) + 3 * ((β1 s : ℂ) * (β2 s : ℂ) * f 2 (β s)) + (β3 s : ℂ) * f 1 (β s))
      (fun s : ℝ => (β1 s : ℂ) * (β1 s : ℂ) * (β1 s : ℂ) * (β1 s : ℂ) * f 4 (β s) + 6 * ((β1 s : ℂ) * (β1 s : ℂ) * (β2 s : ℂ) * f 3 (β s)) +
        (3 * ((β2 s : ℂ) * (β2 s : ℂ)) + 4 * ((β1 s : ℂ) * (β3 s : ℂ))) * f 2 (β s) + (β4 s : ℂ) * f 1 (β s)) := by
  have key : ∀ (j : ℕ) (s : ℝ), HasDerivAt (fun x : ℝ => f j (β x)) ((β1 s : ℂ) * f (j + 1) (β s)) s := fun j s =>
    ((hf j (β s)).scomp s (hβ.d1 s)).congr_deriv Complex.real_smul
  have v0 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => f 0 (β x)) ((β1 s : ℂ) * f 1 (β s)) s := key 0
  have v1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => f 1 (β x)) ((β1 s : ℂ) * f 2 (β s)) s := key 1
  have v2 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => f 2 (β x)) ((β1 s : ℂ) * f 3 (β s)) s := key 2
  have v3 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => f 3 (β x)) ((β1 s : ℂ) * f 4 (β s)) s := key 3
  have b1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (β1 x : ℂ)) (β2 s : ℂ) s := fun s => (hβ.d2 s).ofReal_comp
  have b2 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (β2 x : ℂ)) (β3 s : ℂ) s := fun s => (hβ.d3 s).ofReal_comp
  have b3 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (β3 x : ℂ)) (β4 s : ℂ) s := fun s => (hβ.d4 s).ofReal_comp
  refine ⟨v0, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine ((b1 s).mul (v1 s)).congr_deriv ?_
    ring
  · refine ((((b1 s).mul (b1 s)).mul (v2 s)).add ((b2 s).mul (v1 s))).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  · refine (((((b1 s).mul (b1 s)).mul (b1 s)).mul (v3 s)).add ((((b1 s).mul (b2 s)).mul (v2 s)).const_mul 3) |>.add ((b3 s).mul (v1 s))).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring

/-- `E_k` along a path. -/
theorem chain4_E (w : WaveCoef) {y y1 y2 y3 y4 : ℝ → ℝ²} (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    TurnH.Chain4 (fun s : ℝ => w.E (y s)) (fun s : ℝ => w.E (y s) * TurnH.D w.k (y1 s))
      (fun s : ℝ => w.E (y s) * (TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) + TurnH.D w.k (y2 s)))
      (fun s : ℝ => w.E (y s) * (TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) +
        3 * (TurnH.D w.k (y1 s) * TurnH.D w.k (y2 s)) + TurnH.D w.k (y3 s)))
      (fun s : ℝ => w.E (y s) * (TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) +
        6 * (TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) * TurnH.D w.k (y2 s)) + 3 * (TurnH.D w.k (y2 s) * TurnH.D w.k (y2 s)) +
        4 * (TurnH.D w.k (y1 s) * TurnH.D w.k (y3 s)) + TurnH.D w.k (y4 s))) := by
  have g : ∀ s : ℝ, HasDerivAt (fun x : ℝ => w.E (y x)) (w.E (y s) * TurnH.D w.k (y1 s)) s := fun s => (TurnH.hasDerivAt_D w.k (hy.d1 s)).cexp
  have a1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => TurnH.D w.k (y1 x)) (TurnH.D w.k (y2 s)) s := fun s => TurnH.hasDerivAt_D w.k (hy.d2 s)
  have a2 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => TurnH.D w.k (y2 x)) (TurnH.D w.k (y3 s)) s := fun s => TurnH.hasDerivAt_D w.k (hy.d3 s)
  have a3 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => TurnH.D w.k (y3 x)) (TurnH.D w.k (y4 s)) s := fun s => TurnH.hasDerivAt_D w.k (hy.d4 s)
  refine ⟨g, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine ((g s).mul (a1 s)).congr_deriv ?_
    ring
  · refine ((g s).mul (((a1 s).mul (a1 s)).add (a2 s))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  · refine ((g s).mul ((((a1 s).mul (a1 s)).mul (a1 s)).add (((a1 s).mul (a2 s)).const_mul 3) |>.add (a3 s))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply]
    ring

theorem chain4_re {F F1 F2 F3 F4 : ℝ → ℂ} (h : TurnH.Chain4 F F1 F2 F3 F4) :
    TurnH.Chain4 (fun s : ℝ => (F s).re) (fun s : ℝ => (F1 s).re) (fun s : ℝ => (F2 s).re) (fun s : ℝ => (F3 s).re) (fun s : ℝ => (F4 s).re) :=
  ⟨fun s => hasDerivAt_re (h.d1 s), fun s => hasDerivAt_re (h.d2 s), fun s => hasDerivAt_re (h.d3 s), fun s => hasDerivAt_re (h.d4 s)⟩

/-- The size of the fourth derivative: `b_j` the derivatives of the direction, `v_j` those of the wave's factor, `a_j` those of the exponent. -/
theorem norm_four {g v0 v1 v2 v3 v4 b1 b2 b3 b4 a1 a2 a3 a4 : ℂ} {T1 T2 T3 T4 X1 X2 X3 X4 : ℝ} (hg : ‖g‖ ≤ 1) (h1 : ‖b1‖ ≤ T1) (h2 : ‖b2‖ ≤ T2)
    (h3 : ‖b3‖ ≤ T3) (h4 : ‖b4‖ ≤ T4) (k1 : ‖a1‖ ≤ X1) (k2 : ‖a2‖ ≤ X2) (k3 : ‖a3‖ ≤ X3) (k4 : ‖a4‖ ≤ X4) :
    ‖(b1 * b1 * b1 * b1 * v4 + 6 * (b1 * b1 * b2 * v3) + (3 * (b2 * b2) + 4 * (b1 * b3)) * v2 + b4 * v1) * g +
        4 * ((b1 * b1 * b1 * v3 + 3 * (b1 * b2 * v2) + b3 * v1) * (g * a1)) + 6 * ((b1 * b1 * v2 + b2 * v1) * (g * (a1 * a1 + a2))) +
        4 * (b1 * v1 * (g * (a1 * a1 * a1 + 3 * (a1 * a2) + a3))) +
        v0 * (g * (a1 * a1 * a1 * a1 + 6 * (a1 * a1 * a2) + 3 * (a2 * a2) + 4 * (a1 * a3) + a4))‖ ≤
      (T1 * T1 * T1 * T1 * ‖v4‖ + 6 * (T1 * T1 * T2 * ‖v3‖) + (3 * (T2 * T2) + 4 * (T1 * T3)) * ‖v2‖ + T4 * ‖v1‖) * 1 +
        4 * ((T1 * T1 * T1 * ‖v3‖ + 3 * (T1 * T2 * ‖v2‖) + T3 * ‖v1‖) * (1 * X1)) + 6 * ((T1 * T1 * ‖v2‖ + T2 * ‖v1‖) * (1 * (X1 * X1 + X2))) +
        4 * (T1 * ‖v1‖ * (1 * (X1 * X1 * X1 + 3 * (X1 * X2) + X3))) +
        ‖v0‖ * (1 * (X1 * X1 * X1 * X1 + 6 * (X1 * X1 * X2) + 3 * (X2 * X2) + 4 * (X1 * X3) + X4)) := by
  have mm : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x * y‖ ≤ p * q := fun hx hy => by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have pp : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x + y‖ ≤ p + q := fun hx hy => (norm_add_le _ _).trans (add_le_add hx hy)
  have n3 : ‖(3 : ℂ)‖ ≤ 3 := by simp
  have n4 : ‖(4 : ℂ)‖ ≤ 4 := by simp
  have n6 : ‖(6 : ℂ)‖ ≤ 6 := by simp
  have r : ∀ x : ℂ, ‖x‖ ≤ ‖x‖ := fun _ => le_rfl
  refine pp (pp (pp (pp (mm ?_ hg) (mm n4 (mm ?_ (mm hg k1)))) (mm n6 (mm ?_ (mm hg ?_)))) (mm n4 (mm (mm h1 (r v1)) (mm hg ?_)))) (mm (r v0) (mm hg ?_))
  · exact pp (pp (pp (mm (mm (mm (mm h1 h1) h1) h1) (r v4)) (mm n6 (mm (mm (mm h1 h1) h2) (r v3))))
      (mm (pp (mm n3 (mm h2 h2)) (mm n4 (mm h1 h3))) (r v2))) (mm h4 (r v1))
  · exact pp (pp (mm (mm (mm h1 h1) h1) (r v3)) (mm n3 (mm (mm h1 h2) (r v2)))) (mm h3 (r v1))
  · exact pp (mm (mm h1 h1) (r v2)) (mm h2 (r v1))
  · exact pp (mm k1 k1) k2
  · exact pp (pp (mm (mm k1 k1) k1) (mm n3 (mm k1 k2))) k3
  · exact pp (pp (pp (pp (mm (mm (mm k1 k1) k1) k1) (mm n6 (mm (mm k1 k1) k2))) (mm n3 (mm k2 k2))) (mm n4 (mm k1 k3))) k4

/-- The shape of `quart`, with the sums `N j i` over the waves in the place of the constants. -/
def qS (N : ℕ → ℕ → ℝ) (T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ) : ℝ :=
  N 4 0 * T1 ^ 4 + 6 * N 3 0 * T1 ^ 2 * T2 + N 2 0 * (3 * T2 ^ 2 + 4 * T1 * T3) + N 1 0 * T4 +
    4 * Z1 * (N 3 1 * T1 ^ 3 + 3 * N 2 1 * T1 * T2 + N 1 1 * T3) +
    6 * (T1 ^ 2 * (N 2 2 * Z1 ^ 2 + N 2 1 * Z2) + T2 * (N 1 2 * Z1 ^ 2 + N 1 1 * Z2)) +
    4 * T1 * (N 1 3 * Z1 ^ 3 + 3 * N 1 2 * Z1 * Z2 + N 1 1 * Z3) +
    (N 0 4 * Z1 ^ 4 + 6 * N 0 3 * Z1 ^ 2 * Z2 + N 0 2 * (3 * Z2 ^ 2 + 4 * Z1 * Z3) + N 0 1 * Z4)

/-- One wave of a step along a path. -/
theorem wave_quart (w : WaveCoef) {β β1 β2 β3 β4 : ℝ → ℝ} {y y1 y2 y3 y4 : ℝ → ℝ²} (hβ : TurnH.Chain4 β β1 β2 β3 β4) (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => (w.W (e (β s)) * w.E (y s)).re) F1 F2 F3 F4 ∧
      ∀ s T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → |β4 s| ≤ T4 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 →
        2 * ‖y3 s‖ ≤ Z3 → 2 * ‖y4 s‖ ≤ Z4 →
        |F4 s| ≤ qS (fun j i : ℕ => (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (wt w) (β s)‖) T1 T2 T3 T4 Z1 Z2 Z3 Z4 := by
  have hW := chain4_comp (f := fun j : ℕ => iteratedDeriv j (wt w)) (hasDerivAt_wt w) hβ
  refine ⟨_, _, _, _, (chain4_re (chain4_mul hW (chain4_E w hy))).congr fun s => ?_, fun s T1 T2 T3 T4 Z1 Z2 Z3 Z4 h1 h2 h3 h4 k1 k2 k3 k4 => ?_⟩
  · rw [iteratedDeriv_zero]
    rfl
  · have hK : 0 ≤ π * ‖w.k‖ := mul_nonneg Real.pi_pos.le (norm_nonneg _)
    have c : ∀ {x T : ℝ}, |x| ≤ T → ‖(x : ℂ)‖ ≤ T := fun h => by rwa [Complex.norm_real, Real.norm_eq_abs]
    have a : ∀ {v : ℝ²} {Z : ℝ}, 2 * ‖v‖ ≤ Z → ‖TurnH.D w.k v‖ ≤ π * ‖w.k‖ * Z := fun {v Z} h => by
      refine (TurnH.norm_D_le _ _).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hK))
      ring
    refine (Complex.abs_re_le_norm _).trans ((norm_four (w.norm_E _).le (c h1) (c h2) (c h3) (c h4) (a k1) (a k2) (a k3) (a k4)).trans (le_of_eq ?_))
    simp only [qS]
    ring

/-- A step of a table along a path. -/
theorem step_quart (ws : List WaveCoef) {β β1 β2 β3 β4 : ℝ → ℝ} {y y1 y2 y3 y4 : ℝ → ℝ²} (hβ : TurnH.Chain4 β β1 β2 β3 β4)
    (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (β s) (y s)) F1 F2 F3 F4 ∧
      ∀ s T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → |β4 s| ≤ T4 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 →
        2 * ‖y3 s‖ ≤ Z3 → 2 * ‖y4 s‖ ≤ Z4 → |F4 s| ≤ qS (fun j i : ℕ => derivSum ws j i (β s)) T1 T2 T3 T4 Z1 Z2 Z3 Z4 := by
  induction ws with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ⟨fun s => ?_, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0,
      fun s => hasDerivAt_const s 0⟩, fun s T1 T2 T3 T4 Z1 Z2 Z3 Z4 _ _ _ _ _ _ _ _ => by simp [qS, derivSum]⟩
    simpa [stepU] using hasDerivAt_const s (0 : ℝ)
  | cons w ws ih =>
    obtain ⟨F1, F2, F3, F4, hF, hb⟩ := ih
    obtain ⟨G1, G2, G3, G4, hG, hg⟩ := wave_quart w hβ hy
    refine ⟨_, _, _, _, by simpa only [stepU, List.map_cons, List.sum_cons] using hG.add hF, fun s T1 T2 T3 T4 Z1 Z2 Z3 Z4 h1 h2 h3 h4 k1 k2 k3 k4 => ?_⟩
    refine (abs_add_le _ _).trans ((add_le_add (hg s _ _ _ _ _ _ _ _ h1 h2 h3 h4 k1 k2 k3 k4) (hb s _ _ _ _ _ _ _ _ h1 h2 h3 h4 k1 k2 k3 k4)).trans
      (le_of_eq ?_))
    simp only [qS, derivSum_eq, List.map_cons, List.sum_cons]
    ring

theorem iw_nonneg : 0 ≤ iw := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two Real.pi_pos.le)

/-- `π‖k‖ ≥ 2π/√3` trades a power of `π‖k‖` for `iw`. -/
theorem derivSum_iw {ws : List WaveCoef} (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (j : ℕ) (t : ℝ) : derivSum ws j 0 t ≤ iw * derivSum ws j 1 t := by
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h2 : iw * (π * (2 / √3)) = 1 := by
    calc iw * (π * (2 / √3)) = √3 / √3 * (π / π) := by
          rw [iw]
          ring
      _ = 1 := by rw [div_self h3.ne', div_self hpi.ne', mul_one]
  rw [derivSum_eq, derivSum_eq, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun w hw => ?_
  have h1 : 1 ≤ iw * (π * ‖w.k‖) := by
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk w hw) hpi.le) iw_nonneg
  rw [pow_zero, one_mul, pow_one, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- **D1.** -/
theorem quartStmt : QuartStmt := by
  intro ws C hF hk β β1 β2 β3 β4 y y1 y2 y3 y4 hβ hy
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := step_quart ws hβ hy
  refine ⟨F1, F2, F3, F4, hc, fun s T1 T2 T3 T4 Z1 Z2 Z3 Z4 h1 h2 h3 h4 k1 k2 k3 k4 => (hb s _ _ _ _ _ _ _ _ h1 h2 h3 h4 k1 k2 k3 k4).trans ?_⟩
  have t1 : 0 ≤ T1 := (abs_nonneg _).trans h1
  have t2 : 0 ≤ T2 := (abs_nonneg _).trans h2
  have t3 : 0 ≤ T3 := (abs_nonneg _).trans h3
  have t4 : 0 ≤ T4 := (abs_nonneg _).trans h4
  have z1 : 0 ≤ Z1 := (mul_nonneg zero_le_two (norm_nonneg _)).trans k1
  have z2 : 0 ≤ Z2 := (mul_nonneg zero_le_two (norm_nonneg _)).trans k2
  have z3 : 0 ≤ Z3 := (mul_nonneg zero_le_two (norm_nonneg _)).trans k3
  have z4 : 0 ≤ Z4 := (mul_nonneg zero_le_two (norm_nonneg _)).trans k4
  have c30 : derivSum ws 3 0 (β s) ≤ iw * C.c31 := (derivSum_iw hk 3 _).trans (mul_le_mul_of_nonneg_left (hF.k31 _) iw_nonneg)
  have c20 : derivSum ws 2 0 (β s) ≤ iw * C.c21 := (derivSum_iw hk 2 _).trans (mul_le_mul_of_nonneg_left (hF.k21 _) iw_nonneg)
  have c10 : derivSum ws 1 0 (β s) ≤ iw * C.c11 := (derivSum_iw hk 1 _).trans (mul_le_mul_of_nonneg_left (hF.k11 _) iw_nonneg)
  have c40 := hF.k40 (β s)
  have c31 := hF.k31 (β s)
  have c22 := hF.k22 (β s)
  have c21 := hF.k21 (β s)
  have c13 := hF.k13 (β s)
  have c12 := hF.k12 (β s)
  have c11 := hF.k11 (β s)
  have c04 := hF.k04 (β s)
  have c03 := hF.k03 (β s)
  have c02 := hF.k02 (β s)
  have c01 := hF.k01 (β s)
  simp only [qS, quart]
  gcongr

end

end E99Hoop.Slim.S18
