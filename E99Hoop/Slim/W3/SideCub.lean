module

public import E99Hoop.Slim.W3.Stmt
public import E99Hoop.Slim.S18.Quart
public import E99Hoop.Slim.S18.SideFour

@[expose] public section

/-!
# One side along a path in third order

* `norm_three`, `wave_cub`, `step_cub`: the third derivative of one wave, of one step of a table (the models: `norm_four`, `wave_quart`, `step_quart` of `S18/Quart.lean`);
* `pair_cub`: the two steps of one direction together, by the parallelogram law for the speeds of their midpoints;
* `chain_mid`: the midpoint `m - h(s)·e(φ₀ + p s)`;
* **`sideCub : SideCubStmt`**.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S18

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

/- ### One wave, one step -/

/-- The size of the third derivative: `b_j` the derivatives of the direction, `v_j` those of the wave's factor, `a_j` those of the exponent. -/
theorem norm_three {g v0 v1 v2 v3 b1 b2 b3 a1 a2 a3 : ℂ} {T1 T2 T3 X1 X2 X3 : ℝ} (hg : ‖g‖ ≤ 1) (h1 : ‖b1‖ ≤ T1) (h2 : ‖b2‖ ≤ T2)
    (h3 : ‖b3‖ ≤ T3) (k1 : ‖a1‖ ≤ X1) (k2 : ‖a2‖ ≤ X2) (k3 : ‖a3‖ ≤ X3) :
    ‖(b1 * b1 * b1 * v3 + 3 * (b1 * b2 * v2) + b3 * v1) * g + 3 * ((b1 * b1 * v2 + b2 * v1) * (g * a1)) +
        3 * (b1 * v1 * (g * (a1 * a1 + a2))) + v0 * (g * (a1 * a1 * a1 + 3 * (a1 * a2) + a3))‖ ≤
      (T1 * T1 * T1 * ‖v3‖ + 3 * (T1 * T2 * ‖v2‖) + T3 * ‖v1‖) * 1 + 3 * ((T1 * T1 * ‖v2‖ + T2 * ‖v1‖) * (1 * X1)) +
        3 * (T1 * ‖v1‖ * (1 * (X1 * X1 + X2))) + ‖v0‖ * (1 * (X1 * X1 * X1 + 3 * (X1 * X2) + X3)) := by
  have mm : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x * y‖ ≤ p * q := fun hx hy => by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have pp : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x + y‖ ≤ p + q := fun hx hy => (norm_add_le _ _).trans (add_le_add hx hy)
  have n3 : ‖(3 : ℂ)‖ ≤ 3 := by simp
  have r : ∀ x : ℂ, ‖x‖ ≤ ‖x‖ := fun _ => le_rfl
  refine pp (pp (pp (mm ?_ hg) (mm n3 (mm ?_ (mm hg k1)))) (mm n3 (mm (mm h1 (r v1)) (mm hg ?_)))) (mm (r v0) (mm hg ?_))
  · exact pp (pp (mm (mm (mm h1 h1) h1) (r v3)) (mm n3 (mm (mm h1 h2) (r v2)))) (mm h3 (r v1))
  · exact pp (mm (mm h1 h1) (r v2)) (mm h2 (r v1))
  · exact pp (mm k1 k1) k2
  · exact pp (pp (mm (mm k1 k1) k1) (mm n3 (mm k1 k2))) k3

/-- The third derivative of a step, with the sums `N j i` over the waves in the place of the constants. -/
def cS (N : ℕ → ℕ → ℝ) (T1 T2 T3 Z1 Z2 Z3 : ℝ) : ℝ :=
  N 3 0 * T1 ^ 3 + 3 * N 2 0 * T1 * T2 + N 1 0 * T3 + 3 * Z1 * (N 2 1 * T1 ^ 2 + N 1 1 * T2) + 3 * T1 * (N 1 2 * Z1 ^ 2 + N 1 1 * Z2) +
    (N 0 3 * Z1 ^ 3 + 3 * N 0 2 * Z1 * Z2 + N 0 1 * Z3)

/-- The same with the nine constants. -/
def cK (K : K3 ℝ) (T1 T2 T3 Z1 Z2 Z3 : ℝ) : ℝ :=
  K.c30 * T1 ^ 3 + 3 * K.c20 * T1 * T2 + K.c10 * T3 + 3 * Z1 * (K.c21 * T1 ^ 2 + K.c11 * T2) + 3 * T1 * (K.c12 * Z1 ^ 2 + K.c11 * Z2) +
    (K.c03 * Z1 ^ 3 + 3 * K.c02 * Z1 * Z2 + K.c01 * Z3)

/-- One wave of a step along a path. -/
theorem wave_cub (w : WaveCoef) {β β1 β2 β3 β4 : ℝ → ℝ} {y y1 y2 y3 y4 : ℝ → ℝ²} (hβ : TurnH.Chain4 β β1 β2 β3 β4) (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => (w.W (e (β s)) * w.E (y s)).re) F1 F2 F3 F4 ∧
      ∀ s T1 T2 T3 Z1 Z2 Z3 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 → 2 * ‖y3 s‖ ≤ Z3 →
        |F3 s| ≤ cS (fun j i : ℕ => (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (wt w) (β s)‖) T1 T2 T3 Z1 Z2 Z3 := by
  have hW := chain4_comp (f := fun j : ℕ => iteratedDeriv j (wt w)) (hasDerivAt_wt w) hβ
  refine ⟨_, _, _, _, (chain4_re (chain4_mul hW (chain4_E w hy))).congr fun s => ?_, fun s T1 T2 T3 Z1 Z2 Z3 h1 h2 h3 k1 k2 k3 => ?_⟩
  · rw [iteratedDeriv_zero]
    rfl
  · have hK : 0 ≤ π * ‖w.k‖ := mul_nonneg Real.pi_pos.le (norm_nonneg _)
    have c : ∀ {x T : ℝ}, |x| ≤ T → ‖(x : ℂ)‖ ≤ T := fun h => by rwa [Complex.norm_real, Real.norm_eq_abs]
    have a : ∀ {v : ℝ²} {Z : ℝ}, 2 * ‖v‖ ≤ Z → ‖TurnH.D w.k v‖ ≤ π * ‖w.k‖ * Z := fun {v Z} h => by
      refine (TurnH.norm_D_le _ _).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hK))
      ring
    refine (Complex.abs_re_le_norm _).trans ((norm_three (w.norm_E _).le (c h1) (c h2) (c h3) (a k1) (a k2) (a k3)).trans (le_of_eq ?_))
    simp only [cS]
    ring

/-- A step of a table along a path. -/
theorem step_cub (ws : List WaveCoef) {β β1 β2 β3 β4 : ℝ → ℝ} {y y1 y2 y3 y4 : ℝ → ℝ²} (hβ : TurnH.Chain4 β β1 β2 β3 β4)
    (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (β s) (y s)) F1 F2 F3 F4 ∧
      ∀ s T1 T2 T3 Z1 Z2 Z3 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 → 2 * ‖y3 s‖ ≤ Z3 →
        |F3 s| ≤ cS (fun j i : ℕ => derivSum ws j i (β s)) T1 T2 T3 Z1 Z2 Z3 := by
  induction ws with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ⟨fun s => ?_, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0,
      fun s => hasDerivAt_const s 0⟩, fun s T1 T2 T3 Z1 Z2 Z3 _ _ _ _ _ _ => by simp [cS, derivSum]⟩
    simpa [stepU] using hasDerivAt_const s (0 : ℝ)
  | cons w ws ih =>
    obtain ⟨F1, F2, F3, F4, hF, hb⟩ := ih
    obtain ⟨G1, G2, G3, G4, hG, hg⟩ := wave_cub w hβ hy
    refine ⟨_, _, _, _, by simpa only [stepU, List.map_cons, List.sum_cons] using hG.add hF, fun s T1 T2 T3 Z1 Z2 Z3 h1 h2 h3 k1 k2 k3 => ?_⟩
    refine (abs_add_le _ _).trans ((add_le_add (hg s _ _ _ _ _ _ h1 h2 h3 k1 k2 k3) (hb s _ _ _ _ _ _ h1 h2 h3 k1 k2 k3)).trans (le_of_eq ?_))
    simp only [cS, derivSum_eq, List.map_cons, List.sum_cons]
    ring

/-- The nine constants are `≥ 0`. -/
theorem Three.nonneg {ws : List WaveCoef} {K : K3 ℝ} (h : Three ws K) :
    0 ≤ K.c30 ∧ 0 ≤ K.c21 ∧ 0 ≤ K.c12 ∧ 0 ≤ K.c03 ∧ 0 ≤ K.c20 ∧ 0 ≤ K.c11 ∧ 0 ≤ K.c02 ∧ 0 ≤ K.c10 ∧ 0 ≤ K.c01 :=
  ⟨(derivSum_nonneg ws 3 0 0).trans (h.k30 0), (derivSum_nonneg ws 2 1 0).trans (h.k21 0), (derivSum_nonneg ws 1 2 0).trans (h.k12 0),
    (derivSum_nonneg ws 0 3 0).trans (h.k03 0), (derivSum_nonneg ws 2 0 0).trans (h.k20 0), (derivSum_nonneg ws 1 1 0).trans (h.k11 0),
    (derivSum_nonneg ws 0 2 0).trans (h.k02 0), (derivSum_nonneg ws 1 0 0).trans (h.k10 0), (derivSum_nonneg ws 0 1 0).trans (h.k01 0)⟩

theorem cS_le {ws : List WaveCoef} {K : K3 ℝ} (h : Three ws K) (t : ℝ) {T1 T2 T3 Z1 Z2 Z3 : ℝ} (t1 : 0 ≤ T1) (t2 : 0 ≤ T2) (t3 : 0 ≤ T3)
    (z1 : 0 ≤ Z1) (z2 : 0 ≤ Z2) (z3 : 0 ≤ Z3) : cS (fun j i : ℕ => derivSum ws j i t) T1 T2 T3 Z1 Z2 Z3 ≤ cK K T1 T2 T3 Z1 Z2 Z3 := by
  have c30 := h.k30 t
  have c21 := h.k21 t
  have c12 := h.k12 t
  have c03 := h.k03 t
  have c20 := h.k20 t
  have c11 := h.k11 t
  have c02 := h.k02 t
  have c10 := h.k10 t
  have c01 := h.k01 t
  simp only [cS, cK]
  gcongr

/- ### The two steps of one direction -/

/-- The parallelogram law for the two midpoints. -/
theorem two_speeds (u v : ℝ²) {a b r : ℝ} (ha : 0 ≤ a) (hu : 4 * ‖u‖ ^ 2 ≤ a ^ 2) (hv : ‖v‖ ≤ b) (hr : 0 ≤ r) (hab : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    let P := 2 * ‖u + (-(1 / 2) : ℝ) • v‖
    let Q := 2 * ‖u + (1 / 2 : ℝ) • v‖
    P + Q ≤ 2 * r ∧ P ^ 2 + Q ^ 2 ≤ 2 * r ^ 2 ∧ P ^ 3 + Q ^ 3 ≤ (a + b) * (2 * r ^ 2) := by
  intro P Q
  have hP : 0 ≤ P := mul_nonneg zero_le_two (norm_nonneg _)
  have hQ : 0 ≤ Q := mul_nonneg zero_le_two (norm_nonneg _)
  have hb : 0 ≤ b := (norm_nonneg _).trans hv
  have hu1 : 2 * ‖u‖ ≤ a := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith only [hu]) ha)
  have hvb : ‖v‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hn : ‖(1 / 2 : ℝ) • v‖ = 1 / 2 * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have eP : P = 2 * ‖u - (1 / 2 : ℝ) • v‖ := by
    show 2 * ‖u + (-(1 / 2) : ℝ) • v‖ = _
    rw [neg_smul, ← sub_eq_add_neg]
  have h1 := parallelogram_law_with_norm ℝ u ((1 / 2 : ℝ) • v)
  rw [hn] at h1
  have h2 : P ^ 2 + Q ^ 2 = 2 * (4 * ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [eP]
    show (2 * ‖u - (1 / 2 : ℝ) • v‖) ^ 2 + (2 * ‖u + (1 / 2 : ℝ) • v‖) ^ 2 = _
    linear_combination 4 * h1
  have h3 : P ^ 2 + Q ^ 2 ≤ 2 * r ^ 2 := by linarith only [h2, hu, hvb, hab]
  have hP1 : P ≤ a + b := by
    have h := norm_sub_le u ((1 / 2 : ℝ) • v)
    rw [hn] at h
    rw [eP]
    linarith only [h, hu1, hv]
  have hQ1 : Q ≤ a + b := by
    have h := norm_add_le u ((1 / 2 : ℝ) • v)
    rw [hn] at h
    show 2 * ‖u + (1 / 2 : ℝ) • v‖ ≤ a + b
    linarith only [h, hu1, hv]
  refine ⟨(le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg zero_le_two hr)), h3, ?_⟩
  · have h4 := sq_nonneg (P - Q)
    linarith only [h3, h4]
  · have k1 := mul_le_mul_of_nonneg_left hP1 (sq_nonneg P)
    have k2 := mul_le_mul_of_nonneg_left hQ1 (sq_nonneg Q)
    have k3 := mul_le_mul_of_nonneg_left h3 (add_nonneg ha hb)
    linarith only [k1, k2, k3]

/-- The arithmetic of the two steps. -/
theorem pair_arith {ws : List WaveCoef} {K : K3 ℝ} (hK : Three ws K) {T b a r e2 e3 C2 C3 P Q : ℝ} (hT : 0 ≤ T) (he2 : 0 ≤ e2) (hC2 : 0 ≤ C2)
    (h1 : P + Q ≤ 2 * r) (h2 : P ^ 2 + Q ^ 2 ≤ 2 * r ^ 2) (h3 : P ^ 3 + Q ^ 3 ≤ (a + b) * (2 * r ^ 2)) :
    cK K T e2 e3 P (2 * C2 + ej2 b e2) (2 * C3 + ej3 b e2 e3) + cK K T e2 e3 Q (2 * C2 + ej2 b e2) (2 * C3 + ej3 b e2 e3) ≤ pr K T b a r e2 e3 C2 C3 := by
  obtain ⟨-, c21, c12, c03, -, c11, c02, -, -⟩ := hK.nonneg
  have m1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * K.c21 * T ^ 2)
  have m2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * K.c12 * T)
  have m3 := mul_le_mul_of_nonneg_left h3 c03
  have m4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * K.c11 * e2)
  have m5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * K.c02 * (2 * C2 + (b ^ 2 + e2)))
  simp only [cK, pr, ej2, ej3]
  linarith only [m1, m2, m3, m4, m5]

theorem n_mid {κ : ℝ} (hκ : |κ| = 1 / 2) {u v : ℝ²} {x y : ℝ} (hu : ‖u‖ ≤ x) (hv : ‖v‖ ≤ y) : 2 * ‖u + κ • v‖ ≤ 2 * x + y := by
  have h := norm_add_le u (κ • v)
  rw [norm_smul, Real.norm_eq_abs, hκ] at h
  linarith only [h, hu, hv]

/-- **The two steps of the direction `α`**, midpoints `c ∓ e(β)/2`. -/
theorem pair_cub {ws : List WaveCoef} {K : K3 ℝ} (hK : Three ws K) {α α1 α2 α3 α4 β β1 β2 β3 β4 : ℝ → ℝ} {c c1 c2 c3 c4 : ℝ → ℝ²}
    (hα : TurnH.Chain4 α α1 α2 α3 α4) (hβ : TurnH.Chain4 β β1 β2 β3 β4) (hc : TurnH.Chain4 c c1 c2 c3 c4) :
    ∃ S1 S2 S3 S4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (α s) (c s + (-(1 / 2) : ℝ) • e (β s)) + stepU ws (α s) (c s + (1 / 2 : ℝ) • e (β s)))
      S1 S2 S3 S4 ∧ ∀ s T b a r e2 e3 C2 C3 : ℝ, |α1 s| ≤ T → |β1 s| ≤ b → |α2 s| ≤ e2 → |β2 s| ≤ e2 → |α3 s| ≤ e3 → |β3 s| ≤ e3 → 0 ≤ a →
        4 * ‖c1 s‖ ^ 2 ≤ a ^ 2 → ‖c2 s‖ ≤ C2 → ‖c3 s‖ ≤ C3 → 0 ≤ r → a ^ 2 + b ^ 2 ≤ r ^ 2 → |S3 s| ≤ pr K T b a r e2 e3 C2 C3 := by
  obtain ⟨E1, E2, E3, E4, hE, bE⟩ := ePath _ _ _ _ _ hβ
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := step_cub ws hα (hc.add (chain_smul hE (-(1 / 2))))
  obtain ⟨G1, G2, G3, G4, hG, bG⟩ := step_cub ws hα (hc.add (chain_smul hE (1 / 2)))
  refine ⟨_, _, _, _, hF.add hG, fun s T b a r e2 e3 C2 C3 h1 k1 h2 k2 h3 k3 ha hu hC2 hC3 hr hab => ?_⟩
  obtain ⟨n1, n2, n3, -⟩ := bE s b e2 e3 _ k1 k2 k3 le_rfl
  have i1 : |(-(1 / 2) : ℝ)| = 1 / 2 := by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have i2 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  obtain ⟨s1, s2, s3⟩ := two_speeds (c1 s) (E1 s) ha hu n1 hr hab
  have T0 : 0 ≤ T := (abs_nonneg _).trans h1
  have e20 : 0 ≤ e2 := (abs_nonneg _).trans h2
  have e30 : 0 ≤ e3 := (abs_nonneg _).trans h3
  have b0 : 0 ≤ b := (abs_nonneg _).trans k1
  have C20 : 0 ≤ C2 := (norm_nonneg _).trans hC2
  have C30 : 0 ≤ C3 := (norm_nonneg _).trans hC3
  have Y2 : 0 ≤ 2 * C2 + ej2 b e2 := by
    rw [ej2]
    positivity
  have Y3 : 0 ≤ 2 * C3 + ej3 b e2 e3 := by
    rw [ej3]
    positivity
  have q1 := (bF s T e2 e3 _ _ _ h1 h2 h3 le_rfl (n_mid i1 hC2 n2) (n_mid i1 hC3 n3)).trans
    (cS_le hK _ T0 e20 e30 (mul_nonneg zero_le_two (norm_nonneg _)) Y2 Y3)
  have q2 := (bG s T e2 e3 _ _ _ h1 h2 h3 le_rfl (n_mid i2 hC2 n2) (n_mid i2 hC3 n3)).trans
    (cS_le hK _ T0 e20 e30 (mul_nonneg zero_le_two (norm_nonneg _)) Y2 Y3)
  exact (abs_add_le _ _).trans ((add_le_add q1 q2).trans (pair_arith hK T0 e20 C20 s1 s2 s3))

/- ### The midpoint -/

/-- One derivative in the turning frame. -/
theorem hd_frame {a b : ℝ → ℝ} {a' b' s : ℝ} (φ₀ p : ℝ) (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun x : ℝ => a x • e (φ₀ + p * x) + b x • J (e (φ₀ + p * x)))
      ((a' - b s * p) • e (φ₀ + p * s) + (b' + a s * p) • J (e (φ₀ + p * s))) s := by
  have hβ := TurnH.hasDerivAt_lin φ₀ p s
  have h1 := (hasDerivAt_e (φ₀ + p * s)).scomp s hβ
  have h2 := (hasDerivAt_J_e (φ₀ + p * s)).scomp s hβ
  refine ((ha.smul h1).add (hb.smul h2)).congr_deriv ?_
  simp only [Function.comp_apply]
  module

theorem n_frame (x y θ : ℝ) : ‖x • e θ + y • J (e θ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_J_self, norm_e_mul, norm_Je_mul, sq_abs, sq_abs]
  simp

theorem n_frame_le (x y θ : ℝ) {A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : ‖x • e θ + y • J (e θ)‖ ≤ A + B := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_e_mul, norm_Je_mul]
  exact add_le_add hx hy

/-- **The midpoint along the path.** -/
theorem chain_mid (m : ℝ²) (φ₀ p : ℝ) {h h1 h2 h3 h4 : ℝ → ℝ} (hh : TurnH.Chain4 h h1 h2 h3 h4) :
    ∃ c1 c2 c3 c4 : ℝ → ℝ², TurnH.Chain4 (fun s : ℝ => m - h s • e (φ₀ + p * s)) c1 c2 c3 c4 ∧ ∀ s : ℝ,
      ‖c1 s‖ ^ 2 = h1 s ^ 2 + (h s * p) ^ 2 ∧ ‖c2 s‖ ≤ |h2 s| + 2 * |h1 s| * |p| + |h s| * p ^ 2 ∧
        ‖c3 s‖ ≤ |h3 s| + 3 * |h2 s| * |p| + 3 * |h1 s| * p ^ 2 + |h s| * |p| ^ 3 := by
  refine ⟨fun s => (-h1 s) • e (φ₀ + p * s) + (-(h s * p)) • J (e (φ₀ + p * s)),
    fun s => (-h2 s + h s * p ^ 2) • e (φ₀ + p * s) + (-(2 * h1 s * p)) • J (e (φ₀ + p * s)),
    fun s => (-h3 s + 3 * h1 s * p ^ 2) • e (φ₀ + p * s) + (-(3 * h2 s * p) + h s * p ^ 3) • J (e (φ₀ + p * s)),
    fun s => (-h4 s + 6 * h2 s * p ^ 2 - h s * p ^ 4) • e (φ₀ + p * s) + (-(4 * h3 s * p) + 4 * h1 s * p ^ 3) • J (e (φ₀ + p * s)),
    ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩, fun s => ⟨?_, ?_, ?_⟩⟩
  · have k := ((hh.d1 s).smul ((hasDerivAt_e (φ₀ + p * s)).scomp s (TurnH.hasDerivAt_lin φ₀ p s))).const_sub m
    refine k.congr_deriv ?_
    simp only [Function.comp_apply]
    module
  · refine (hd_frame φ₀ p (hh.d2 s).neg ((hh.d1 s).mul_const p).neg).congr_deriv ?_
    simp only [Pi.neg_apply]
    module
  · refine (hd_frame φ₀ p ((hh.d3 s).neg.add ((hh.d1 s).mul_const (p ^ 2))) (((hh.d2 s).const_mul 2).mul_const p).neg).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply]
    module
  · refine (hd_frame φ₀ p ((hh.d4 s).neg.add (((hh.d2 s).const_mul 3).mul_const (p ^ 2)))
      ((((hh.d3 s).const_mul 3).mul_const p).neg.add ((hh.d1 s).mul_const (p ^ 3)))).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply]
    module
  · rw [n_frame]
    ring
  · refine (n_frame_le _ _ _ (A := |h2 s| + |h s| * p ^ 2) (B := 2 * |h1 s| * |p|) ((abs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)).trans (le_of_eq ?_)
    · rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg p)]
    · rw [abs_neg, abs_mul, abs_mul, abs_two]
    · ring
  · have a3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
    refine (n_frame_le _ _ _ (A := |h3 s| + 3 * |h1 s| * p ^ 2) (B := 3 * |h2 s| * |p| + |h s| * |p| ^ 3) ((abs_add_le _ _).trans (le_of_eq ?_))
      ((abs_add_le _ _).trans (le_of_eq ?_))).trans (le_of_eq ?_)
    · rw [abs_neg, abs_mul, abs_mul, a3, abs_of_nonneg (sq_nonneg p)]
    · rw [abs_neg, abs_mul, abs_mul, abs_mul, a3, abs_pow]
    · ring

/- ### The side -/

/-- **A side along a path, in third order** (`SideCubStmt`). -/
theorem sideCub : SideCubStmt := by
  intro ws K hK m φ₀ p θ₀ τ h h1 h2 h3 h4 B B1 B2 B3 B4 hh hB
  obtain ⟨c1, c2, c3, c4, hc, bc⟩ := chain_mid m φ₀ p hh
  have hP : TurnH.Chain4 (fun s : ℝ => θ₀ + τ * s + B s) (fun s : ℝ => τ + B1 s) B2 B3 B4 :=
    ⟨fun s => (TurnH.hasDerivAt_lin θ₀ τ s).add (hB.d1 s), fun s => (hB.d2 s).const_add τ, hB.d3, hB.d4⟩
  have hM : TurnH.Chain4 (fun s : ℝ => θ₀ + τ * s - B s) (fun s : ℝ => τ - B1 s) (fun s : ℝ => -B2 s) (fun s : ℝ => -B3 s) (fun s : ℝ => -B4 s) :=
    ⟨fun s => (TurnH.hasDerivAt_lin θ₀ τ s).sub (hB.d1 s), fun s => (hB.d2 s).const_sub τ, fun s => (hB.d3 s).neg, fun s => (hB.d4 s).neg⟩
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := pair_cub hK hP hM hc
  obtain ⟨G1, G2, G3, G4, hG, bG⟩ := pair_cub hK hM hP hc
  refine ⟨_, _, _, _, ((hF.add hG).const_mul (1 / 2)).congr fun s => ?_, fun s Tp Tm e2 e3 a C2 C3 rp rm t1 t2 k2 k3 ha hu hC2 hC3 hp hp2 hm hm2 => ?_⟩
  · have g : ∀ u v : ℝ², u - (1 / 2 : ℝ) • v = u + (-(1 / 2) : ℝ) • v := fun u v => by rw [neg_smul, sub_eq_add_neg]
    rw [sideVal, g _ (e (θ₀ + τ * s - B s)), g _ (e (θ₀ + τ * s + B s))]
    ring
  · obtain ⟨n1, n2, n3⟩ := bc s
    have k2' : |-B2 s| ≤ e2 := (abs_neg _).le.trans k2
    have k3' : |-B3 s| ≤ e3 := (abs_neg _).le.trans k3
    have r1 := abs_le.1 (bF s Tp Tm a rp e2 e3 C2 C3 t1 t2 k2 k2' k3 k3' ha (by rw [n1]; exact hu) (n2.trans hC2) (n3.trans hC3) hp hp2)
    have r2 := abs_le.1 (bG s Tm Tp a rm e2 e3 C2 C3 t2 t1 k2' k2 k3' k3 ha (by rw [n1]; exact hu) (n2.trans hC2) (n3.trans hC3) hm hm2)
    show |1 / 2 * (F3 s + G3 s)| ≤ _
    exact abs_le.2 ⟨by linarith only [r1.1, r2.1], by linarith only [r1.2, r2.2]⟩

end

end E99Hoop.Slim.W3
