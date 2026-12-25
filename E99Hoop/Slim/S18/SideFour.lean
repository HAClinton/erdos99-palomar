module

public import E99Hoop.Slim.S18.DStmt

@[expose] public section

/-!
# The level design: a side in one of its ends

* `ePath`: `EPathStmt`, four derivatives of `e(β(s))` and their bounds;
* `fourSt`: the four steps of a side seen from a fixed end `X`; `side_end`, `side_arc`: its fourth derivative is at most `sideQ`;
* `gs_left`, `gs_right`: `Gs` as `fourSt` from the end `u`, from the end `v`;
* `sideFour`: `SideFourStmt`, from the step along a path (`QuartStmt`) and the derivatives of `arccos(R·sin A)` (`ArcStmt`).
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

/- ### `e` along a path -/

theorem hd_comb {a b β : ℝ → ℝ} {a' b' β' s : ℝ} (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hβ : HasDerivAt β β' s) :
    HasDerivAt (fun x : ℝ => a x • J (e (β x)) - b x • e (β x)) ((a' - b s * β') • J (e (β s)) - (b' + a s * β') • e (β s)) s := by
  have h1 := (hasDerivAt_e (β s)).scomp s hβ
  have h2 := (hasDerivAt_J_e (β s)).scomp s hβ
  refine ((ha.smul h2).sub (hb.smul h1)).congr_deriv ?_
  simp only [Function.comp_apply]
  module

theorem n_comb (a b θ : ℝ) {x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) : ‖a • J (e θ) - b • e θ‖ ≤ x + y := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_Je_mul, norm_e_mul]
  exact add_le_add ha hb

theorem ej_bounds (θ x1 x2 x3 x4 v b2 b3 b4 : ℝ) (h1 : |x1| ≤ v) (h2 : |x2| ≤ b2) (h3 : |x3| ≤ b3) (h4 : |x4| ≤ b4) :
    ‖x1 • J (e θ)‖ ≤ ej1 v ∧ ‖x2 • J (e θ) - (x1 ^ 2) • e θ‖ ≤ ej2 v b2 ∧
      ‖(x3 - x1 ^ 3) • J (e θ) - (3 * x1 * x2) • e θ‖ ≤ ej3 v b2 b3 ∧
      ‖(x4 - 6 * x1 ^ 2 * x2) • J (e θ) - (3 * x2 ^ 2 + 4 * x1 * x3 - x1 ^ 4) • e θ‖ ≤ ej4 v b2 b3 b4 := by
  have hv : 0 ≤ v := (abs_nonneg _).trans h1
  have p : ∀ n : ℕ, |x1 ^ n| ≤ v ^ n := fun n => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 n
  have p2 := p 2
  have p3 := abs_le.1 (p 3)
  have p4 := abs_le.1 (p 4)
  have q2 : |x2 ^ 2| ≤ b2 ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have p12 : |x1 * x2| ≤ v * b2 := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hv
  have p112 : |x1 ^ 2 * x2| ≤ v ^ 2 * b2 := by
    rw [abs_mul]
    exact mul_le_mul p2 h2 (abs_nonneg _) (by positivity)
  have p13 : |x1 * x3| ≤ v * b3 := by
    rw [abs_mul]
    exact mul_le_mul h1 h3 (abs_nonneg _) hv
  have k3 := abs_le.1 h3
  have k4 := abs_le.1 h4
  have m2 := abs_le.1 q2
  have m12 := abs_le.1 p12
  have m112 := abs_le.1 p112
  have m13 := abs_le.1 p13
  refine ⟨(norm_Je_mul _ _).le.trans h1, (n_comb _ _ θ h2 p2).trans (le_of_eq ?_), ?_, ?_⟩
  · rw [ej2]
    ring
  · refine (n_comb _ _ θ (x := b3 + v ^ 3) (y := 3 * (v * b2)) (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)).trans (le_of_eq ?_)
    · linarith only [k3.1, p3.2]
    · linarith only [k3.2, p3.1]
    · linarith only [m12.1]
    · linarith only [m12.2]
    · rw [ej3]
      ring
  · refine (n_comb _ _ θ (x := b4 + 6 * (v ^ 2 * b2)) (y := 3 * b2 ^ 2 + 4 * (v * b3) + v ^ 4) (abs_le.2 ⟨?_, ?_⟩)
      (abs_le.2 ⟨?_, ?_⟩)).trans (le_of_eq ?_)
    · linarith only [k4.1, m112.2]
    · linarith only [k4.2, m112.1]
    · linarith only [m2.1, m13.1, p4.2]
    · linarith only [m2.2, m13.2, p4.1]
    · rw [ej4]
      ring

/-- **`e(β(s))` along a path.** -/
theorem ePath : EPathStmt := by
  intro β β1 β2 β3 β4 h
  have hsq : ∀ s : ℝ, HasDerivAt (fun x : ℝ => β1 x ^ 2) (2 * β1 s * β2 s) s := fun s => ((h.d2 s).pow 2).congr_deriv (by norm_num)
  have hcu : ∀ s : ℝ, HasDerivAt (fun x : ℝ => β1 x ^ 3) (3 * β1 s ^ 2 * β2 s) s := fun s => ((h.d2 s).pow 3).congr_deriv (by norm_num)
  have h3 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => β3 x - β1 x ^ 3) (β4 s - 3 * β1 s ^ 2 * β2 s) s := fun s => (h.d4 s).sub (hcu s)
  have h12 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => 3 * β1 x * β2 x) (3 * β2 s * β2 s + 3 * β1 s * β3 s) s :=
    fun s => ((h.d2 s).const_mul 3).mul (h.d3 s)
  refine ⟨fun s => β1 s • J (e (β s)), fun s => β2 s • J (e (β s)) - (β1 s ^ 2) • e (β s),
    fun s => (β3 s - β1 s ^ 3) • J (e (β s)) - (3 * β1 s * β2 s) • e (β s),
    fun s => (β4 s - 6 * β1 s ^ 2 * β2 s) • J (e (β s)) - (3 * β2 s ^ 2 + 4 * β1 s * β3 s - β1 s ^ 4) • e (β s),
    ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩, fun s v b2 b3 b4 k1 k2 k3 k4 => ej_bounds _ _ _ _ _ _ _ _ _ k1 k2 k3 k4⟩
  · exact (hasDerivAt_e (β s)).scomp s (h.d1 s)
  · refine ((h.d2 s).smul ((hasDerivAt_J_e (β s)).scomp s (h.d1 s))).congr_deriv ?_
    simp only [Function.comp_apply]
    module
  · refine (hd_comb (h.d3 s) (hsq s) (h.d1 s)).congr_deriv ?_
    module
  · refine (hd_comb (h3 s) (h12 s) (h.d1 s)).congr_deriv ?_
    module

/- ### Four steps from a fixed end -/

theorem chain_smul {F F1 F2 F3 F4 : ℝ → ℝ²} (h : TurnH.Chain4 F F1 F2 F3 F4) (c : ℝ) : TurnH.Chain4 (fun s : ℝ => c • F s)
    (fun s : ℝ => c • F1 s) (fun s : ℝ => c • F2 s) (fun s : ℝ => c • F3 s) (fun s : ℝ => c • F4 s) :=
  ⟨fun s => (h.d1 s).const_smul c, fun s => (h.d2 s).const_smul c, fun s => (h.d3 s).const_smul c, fun s => (h.d4 s).const_smul c⟩

theorem chain_from {F F1 F2 F3 F4 : ℝ → ℝ²} (h : TurnH.Chain4 F F1 F2 F3 F4) (X : ℝ²) (c : ℝ) : TurnH.Chain4 (fun s : ℝ => X + c • F s)
    (fun s : ℝ => c • F1 s) (fun s : ℝ => c • F2 s) (fun s : ℝ => c • F3 s) (fun s : ℝ => c • F4 s) :=
  ⟨fun s => ((h.d1 s).const_smul c).const_add X, fun s => (h.d2 s).const_smul c, fun s => (h.d3 s).const_smul c,
    fun s => (h.d4 s).const_smul c⟩

theorem n_one {σ : ℝ} (hσ : |σ| = 1) {v : ℝ²} {a : ℝ} (h : ‖v‖ ≤ a) : 2 * ‖σ • ((1 / 2 : ℝ) • v)‖ ≤ a := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hσ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [h]

theorem n_two {σ : ℝ} (hσ : |σ| = 1) {u v : ℝ²} {a b : ℝ} (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ a) : 2 * ‖σ • (u + (1 / 2 : ℝ) • v)‖ ≤ 2 * b + a := by
  have h := norm_add_le u ((1 / 2 : ℝ) • v)
  rw [norm_smul (1 / 2 : ℝ) v, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  rw [norm_smul, Real.norm_eq_abs, hσ]
  linarith only [h, hu, hv]

/-- A side by its four steps, directions `p`, `q`, seen from the end `X`; `σ = 1` from the first end, `σ = -1` from the second. -/
def fourSt (ws : List WaveCoef) (X : ℝ²) (σ p q : ℝ) : ℝ :=
  (stepU ws p (X + σ • ((1 / 2 : ℝ) • e p)) + stepU ws q (X + σ • ((1 / 2 : ℝ) • e q)) +
    stepU ws p (X + σ • (e q + (1 / 2 : ℝ) • e p)) + stepU ws q (X + σ • (e p + (1 / 2 : ℝ) • e q))) / 2

theorem side_end {ws : List WaveCoef} {C : StepConst} (hQ : QuartStmt) (hF : FourBounds ws C) (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (X : ℝ²) (σ : ℝ)
    (hσ : |σ| = 1) {p p1 p2 p3 p4 q q1 q2 q3 q4 : ℝ → ℝ} (hp : TurnH.Chain4 p p1 p2 p3 p4) (hq : TurnH.Chain4 q q1 q2 q3 q4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => fourSt ws X σ (p s) (q s)) F1 F2 F3 F4 ∧ ∀ s v w b2 b3 b4 : ℝ, |p1 s| ≤ v → |q1 s| ≤ w →
      |p2 s| ≤ b2 → |q2 s| ≤ b2 → |p3 s| ≤ b3 → |q3 s| ≤ b3 → |p4 s| ≤ b4 → |q4 s| ≤ b4 → |F4 s| ≤ sideQ C v w b2 b3 b4 := by
  obtain ⟨P1, P2, P3, P4, hP, bP⟩ := ePath p p1 p2 p3 p4 hp
  obtain ⟨Q1, Q2, Q3, Q4, hQ', bQ⟩ := ePath q q1 q2 q3 q4 hq
  obtain ⟨a1, a2, a3, a4, ha, ba⟩ := hQ ws C hF hk _ _ _ _ _ _ _ _ _ _ hp (chain_from (chain_smul hP (1 / 2)) X σ)
  obtain ⟨b1, b2, b3, b4, hb, bb⟩ := hQ ws C hF hk _ _ _ _ _ _ _ _ _ _ hq (chain_from (chain_smul hQ' (1 / 2)) X σ)
  obtain ⟨c1, c2, c3, c4, hc, bc⟩ := hQ ws C hF hk _ _ _ _ _ _ _ _ _ _ hp (chain_from (hQ'.add (chain_smul hP (1 / 2))) X σ)
  obtain ⟨d1, d2, d3, d4, hd, bd⟩ := hQ ws C hF hk _ _ _ _ _ _ _ _ _ _ hq (chain_from (hP.add (chain_smul hQ' (1 / 2))) X σ)
  refine ⟨_, _, _, _, ((((ha.add hb).add hc).add hd).const_mul (1 / 2)).congr fun s => ?_, fun s v w k2 k3 k4 u1 v1 u2 v2 u3 v3 u4 v4 => ?_⟩
  · rw [fourSt]
    ring
  · obtain ⟨x1, x2, x3, x4⟩ := bP s v k2 k3 k4 u1 u2 u3 u4
    obtain ⟨y1, y2, y3, y4⟩ := bQ s w k2 k3 k4 v1 v2 v3 v4
    have r1 := abs_le.1 (ba s v k2 k3 k4 _ _ _ _ u1 u2 u3 u4 (n_one hσ x1) (n_one hσ x2) (n_one hσ x3) (n_one hσ x4))
    have r2 := abs_le.1 (bb s w k2 k3 k4 _ _ _ _ v1 v2 v3 v4 (n_one hσ y1) (n_one hσ y2) (n_one hσ y3) (n_one hσ y4))
    have r3 := abs_le.1 (bc s v k2 k3 k4 _ _ _ _ u1 u2 u3 u4 (n_two hσ y1 x1) (n_two hσ y2 x2) (n_two hσ y3 x3) (n_two hσ y4 x4))
    have r4 := abs_le.1 (bd s w k2 k3 k4 _ _ _ _ v1 v2 v3 v4 (n_two hσ x1 y1) (n_two hσ x2 y2) (n_two hσ x3 y3) (n_two hσ x4 y4))
    rw [sideQ]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [r1.1, r2.1, r3.1, r4.1]
    · linarith only [r1.2, r2.2, r3.2, r4.2]

theorem sideQ_symm (C : StepConst) (v w b2 b3 b4 : ℝ) : sideQ C v w b2 b3 b4 = sideQ C w v b2 b3 b4 := by
  rw [sideQ, sideQ]
  ring

/-- The two directions are `c₀ + κA ± B(A)`. -/
theorem side_arc {ws : List WaveCoef} {C : StepConst} (hQ : QuartStmt) (hF : FourBounds ws C) (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (X : ℝ²) (σ : ℝ)
    (hσ : |σ| = 1) (c₀ κ : ℝ) {B B1 B2 B3 B4 : ℝ → ℝ} (hB : TurnH.Chain4 B B1 B2 B3 B4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun A : ℝ => fourSt ws X σ (c₀ + κ * A + B A) (c₀ + κ * A - B A)) F1 F2 F3 F4 ∧
      ∀ A v w b2 b3 b4 : ℝ, |κ + B1 A| ≤ v → |κ - B1 A| ≤ w → |B2 A| ≤ b2 → |B3 A| ≤ b3 → |B4 A| ≤ b4 → |F4 A| ≤ sideQ C v w b2 b3 b4 := by
  have hp : TurnH.Chain4 (fun A : ℝ => c₀ + κ * A + B A) (fun A : ℝ => κ + B1 A) B2 B3 B4 :=
    ⟨fun s => (TurnH.hasDerivAt_lin c₀ κ s).add (hB.d1 s), fun s => (hB.d2 s).const_add κ, hB.d3, hB.d4⟩
  have hq : TurnH.Chain4 (fun A : ℝ => c₀ + κ * A - B A) (fun A : ℝ => κ - B1 A) (fun A : ℝ => -B2 A) (fun A : ℝ => -B3 A) (fun A : ℝ => -B4 A) :=
    ⟨fun s => (TurnH.hasDerivAt_lin c₀ κ s).sub (hB.d1 s), fun s => (hB.d2 s).const_sub κ, fun s => (hB.d3 s).neg, fun s => (hB.d4 s).neg⟩
  obtain ⟨F1, F2, F3, F4, h, b⟩ := side_end hQ hF hk X σ hσ hp hq
  exact ⟨F1, F2, F3, F4, h, fun A v w b2 b3 b4 k1 k1' k2 k3 k4 =>
    b A v w b2 b3 b4 k1 k1' k2 ((abs_neg _).le.trans k2) k3 ((abs_neg _).le.trans k3) k4 ((abs_neg _).le.trans k4)⟩

/- ### `Gs` from its ends -/

theorem mid_left (O : ℝ²) {R A B : ℝ} (ψ : ℝ) (hc : Real.cos B = R * Real.sin A) : O + (R * Real.cos A) • e ψ =
    O + R • e (ψ - A) + (1 / 2 : ℝ) • (e (ψ + π / 2 + B) + e (ψ + π / 2 - B)) := by
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    linear_combination Real.sin ψ * hc
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    linear_combination -Real.cos ψ * hc

theorem mid_right (O : ℝ²) {R A B : ℝ} (ψ : ℝ) (hc : Real.cos B = R * Real.sin A) : O + (R * Real.cos A) • e ψ =
    O + R • e (ψ + A) - (1 / 2 : ℝ) • (e (ψ + π / 2 + B) + e (ψ + π / 2 - B)) := by
  apply ext2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination -Real.sin ψ * hc
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination Real.cos ψ * hc

theorem sideVal_left (ws : List WaveCoef) {m X : ℝ²} {t B : ℝ} (h : m = X + (1 / 2 : ℝ) • (e (t + B) + e (t - B))) :
    sideVal ws m t B = fourSt ws X 1 (t + B) (t - B) := by
  have h1 : m - (1 / 2 : ℝ) • e (t - B) = X + (1 : ℝ) • ((1 / 2 : ℝ) • e (t + B)) := by rw [h]; module
  have h2 : m + (1 / 2 : ℝ) • e (t - B) = X + (1 : ℝ) • (e (t - B) + (1 / 2 : ℝ) • e (t + B)) := by rw [h]; module
  have h3 : m - (1 / 2 : ℝ) • e (t + B) = X + (1 : ℝ) • ((1 / 2 : ℝ) • e (t - B)) := by rw [h]; module
  have h4 : m + (1 / 2 : ℝ) • e (t + B) = X + (1 : ℝ) • (e (t + B) + (1 / 2 : ℝ) • e (t - B)) := by rw [h]; module
  rw [sideVal, fourSt, h1, h2, h3, h4]
  ring

theorem sideVal_right (ws : List WaveCoef) {m X : ℝ²} {t B : ℝ} (h : m = X - (1 / 2 : ℝ) • (e (t + B) + e (t - B))) :
    sideVal ws m t B = fourSt ws X (-1) (t + B) (t - B) := by
  have h1 : m - (1 / 2 : ℝ) • e (t - B) = X + (-1 : ℝ) • (e (t - B) + (1 / 2 : ℝ) • e (t + B)) := by rw [h]; module
  have h2 : m + (1 / 2 : ℝ) • e (t - B) = X + (-1 : ℝ) • ((1 / 2 : ℝ) • e (t + B)) := by rw [h]; module
  have h3 : m - (1 / 2 : ℝ) • e (t + B) = X + (-1 : ℝ) • (e (t + B) + (1 / 2 : ℝ) • e (t - B)) := by rw [h]; module
  have h4 : m + (1 / 2 : ℝ) • e (t + B) = X + (-1 : ℝ) • ((1 / 2 : ℝ) • e (t - B)) := by rw [h]; module
  rw [sideVal, fourSt, h1, h2, h3, h4]
  ring

theorem cos_Bs {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (A : ℝ) : Real.cos (Bs R A) = R * Real.sin A := by
  rw [Bs]
  split_ifs with h
  · have h1 : |R * Real.sin A| ≤ 1 := by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_one₀ hR1 (abs_nonneg _) (Real.abs_sin_le_one A)
    exact Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2
  · rw [Real.cos_pi_div_two_sub, le_antisymm hR1 (not_lt.1 h), one_mul]

theorem gs_left (ws : List WaveCoef) (O : ℝ²) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (u v A : ℝ) (hA : A = (v - u) / 2) : Gs ws O R u v =
    fourSt ws (O + R • e u) 1 (u + π / 2 + 1 * A + Bs R A) (u + π / 2 + 1 * A - Bs R A) - R ^ 2 / 2 * Real.sin (v - u) + √3 / 12 := by
  have hm := mid_left O (u + A) (cos_Bs hR hR1 A)
  rw [add_sub_cancel_right u A] at hm
  rw [Gs, ← hA, show (u + v) / 2 = u + A by rw [hA]; ring, sideVal_left ws hm, show u + A + π / 2 = u + π / 2 + 1 * A by ring]

theorem gs_right (ws : List WaveCoef) (O : ℝ²) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (u v A : ℝ) (hA : A = (v - u) / 2) : Gs ws O R u v =
    fourSt ws (O + R • e v) (-1) (v + π / 2 + -1 * A + Bs R A) (v + π / 2 + -1 * A - Bs R A) - R ^ 2 / 2 * Real.sin (v - u) + √3 / 12 := by
  have hm := mid_right O (v - A) (cos_Bs hR hR1 A)
  rw [sub_add_cancel v A] at hm
  rw [Gs, ← hA, show (u + v) / 2 = v - A by rw [hA]; ring, sideVal_right ws hm, show v - A + π / 2 = v + π / 2 + -1 * A by ring]

/- ### The numbers -/

theorem chain_sin : TurnH.Chain4 (fun s : ℝ => Real.sin s) (fun s : ℝ => Real.cos s) (fun s : ℝ => -Real.sin s) (fun s : ℝ => -Real.cos s)
    (fun s : ℝ => Real.sin s) :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, fun s => (Real.hasDerivAt_sin s).neg, fun s => (Real.hasDerivAt_cos s).neg.congr_deriv (neg_neg _)⟩

theorem finish {S S1 S2 S3 S4 G : ℝ → ℝ} (hS : TurnH.Chain4 S S1 S2 S3 S4) (R k a₀ c₁ b₀ τ : ℝ) (hc : c₁ ^ 4 = 1 / 16) (hτ : τ ^ 4 = 1)
    (hG : ∀ s : ℝ, G s = S (a₀ + c₁ * s) - R ^ 2 / 2 * Real.sin (b₀ + τ * s) + k) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 G F1 F2 F3 F4 ∧ ∀ s N : ℝ, |S4 (a₀ + c₁ * s)| ≤ N → |F4 s| ≤ N / 16 + R ^ 2 / 2 := by
  have h1 := hS.comp_lin a₀ c₁
  have h2 := (chain_sin.comp_lin b₀ τ).const_mul (-(R ^ 2 / 2))
  have h3 : TurnH.Chain4 (fun _ : ℝ => k) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) :=
    ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _⟩
  refine ⟨_, _, _, _, ((h1.add h2).add h3).congr fun s => ?_, fun s N hN => ?_⟩
  · show G s = S (a₀ + c₁ * s) + -(R ^ 2 / 2) * Real.sin (b₀ + τ * s) + k
    rw [hG s]
    ring
  · show |c₁ ^ 4 * S4 (a₀ + c₁ * s) + -(R ^ 2 / 2) * (τ ^ 4 * Real.sin (b₀ + τ * s)) + 0| ≤ N / 16 + R ^ 2 / 2
    have h5 : 0 ≤ R ^ 2 / 2 := by positivity
    have h6 : |R ^ 2 / 2 * Real.sin (b₀ + τ * s)| ≤ R ^ 2 / 2 := by
      rw [abs_mul, abs_of_nonneg h5]
      exact mul_le_of_le_one_right h5 (Real.abs_sin_le_one _)
    have h7 := abs_le.1 h6
    have h8 := abs_le.1 hN
    rw [hc, hτ]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [h7.2, h8.1]
    · linarith only [h7.1, h8.2]

/-- `B` and its numbers, for `R < 1` and for `R = 1`. -/
theorem arcB (hA : ArcStmt) {C : StepConst} {R A₀ A₁ M : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hM : SideLe C R A₀ A₁ M) :
    ∃ B1 B2 B3 B4 : ℝ → ℝ, TurnH.Chain4 (Bs R) B1 B2 B3 B4 ∧ ∀ A : ℝ, A₀ ≤ A → A ≤ A₁ → ∃ v w b2 b3 b4 : ℝ, |1 + B1 A| ≤ v ∧ |1 - B1 A| ≤ w ∧
      |B2 A| ≤ b2 ∧ |B3 A| ≤ b3 ∧ |B4 A| ≤ b4 ∧ sideQ C v w b2 b3 b4 / 16 + R ^ 2 / 2 ≤ M := by
  rw [SideLe] at hM
  by_cases h : R < 1
  · rw [if_pos h] at hM
    have e1 : Bs R = fun A : ℝ => Real.arccos (R * Real.sin A) := funext fun A => if_pos h
    rw [e1]
    refine ⟨arc1 R, arc2 R, arc3 R, arc4 R, hA R hR h, fun A h0 h1 => ⟨|1 - arh R A|, |1 + arh R A|, (1 - R ^ 2) * |aco R A| / asi R A ^ 3,
      (1 - R ^ 2) * |arh R A| * (1 + 2 * aco R A ^ 2) / asi R A ^ 4, |arc4 R A|, ?_, ?_, ?_, ?_, le_rfl, hM A h0 h1⟩⟩
    all_goals
      have hk : 0 ≤ 1 - R ^ 2 := by nlinarith only [hR, h]
      have hs : 0 ≤ asi R A := Real.sqrt_nonneg _
      have hp : 0 ≤ 1 + 2 * aco R A ^ 2 := by positivity
      refine le_of_eq ?_
    · rw [arc1, ← sub_eq_add_neg]
    · rw [arc1, sub_neg_eq_add]
    · rw [arc2, abs_div, abs_mul, abs_of_nonneg hk, abs_of_nonneg (pow_nonneg hs 3)]
    · rw [arc3, abs_div, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hp, abs_of_nonneg (pow_nonneg hs 4)]
  · rw [if_neg h] at hM
    have e1 : Bs R = fun A : ℝ => π / 2 - A := funext fun A => if_neg h
    have e2 : R = 1 := le_antisymm hR1 (not_lt.1 h)
    rw [e1]
    refine ⟨fun _ => -1, fun _ => 0, fun _ => 0, fun _ => 0, ⟨fun s => (hasDerivAt_id' s).const_sub (π / 2), fun s => hasDerivAt_const s _,
      fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _⟩, fun A _ _ => ⟨0, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_⟩⟩
    rw [e2, one_pow]
    exact hM

/-- **The fourth derivative of a side in one of its ends** (`SideFourStmt`). -/
theorem sideFour (hQ : QuartStmt) (hA : ArcStmt) : SideFourStmt := by
  intro ws C hF hk O R A₀ A₁ M hR hR1 hM
  obtain ⟨B1, B2, B3, B4, hB, hb⟩ := arcB hA hR hR1 hM
  refine ⟨fun u => ?_, fun v => ?_⟩
  · obtain ⟨S1, S2, S3, S4, hS, bS⟩ := side_arc hQ hF hk (O + R • e u) 1 abs_one (u + π / 2) 1 hB
    obtain ⟨F1, F2, F3, F4, hF', bF⟩ := finish (G := fun v : ℝ => Gs ws O R u v) hS R (√3 / 12) (-u / 2) (1 / 2) (-u) 1 (by norm_num) (by norm_num)
      fun v => (gs_left ws O hR hR1 u v (-u / 2 + 1 / 2 * v) (by ring)).trans (by rw [show v - u = -u + 1 * v by ring])
    refine ⟨F1, F2, F3, F4, hF', fun s h1 h2 => ?_⟩
    obtain ⟨v, w, b2, b3, b4, k1, k1', k2, k3, k4, kM⟩ := hb (-u / 2 + 1 / 2 * s) (by linarith only [h1]) (by linarith only [h2])
    exact (bF s _ (bS _ v w b2 b3 b4 k1 k1' k2 k3 k4)).trans kM
  · obtain ⟨S1, S2, S3, S4, hS, bS⟩ := side_arc hQ hF hk (O + R • e v) (-1) (by norm_num) (v + π / 2) (-1) hB
    obtain ⟨F1, F2, F3, F4, hF', bF⟩ := finish (G := fun u : ℝ => Gs ws O R u v) hS R (√3 / 12) (v / 2) (-1 / 2) v (-1) (by norm_num) (by norm_num)
      fun u => (gs_right ws O hR hR1 u v (v / 2 + -1 / 2 * u) (by ring)).trans (by rw [show v - u = v + -1 * u by ring])
    refine ⟨F1, F2, F3, F4, hF', fun s h1 h2 => ?_⟩
    obtain ⟨x, w, b2, b3, b4, k1, k1', k2, k3, k4, kM⟩ := hb (v / 2 + -1 / 2 * s) (by linarith only [h2]) (by linarith only [h1])
    have j1 : |-1 + B1 (v / 2 + -1 / 2 * s)| ≤ w := by
      rw [← abs_neg]
      refine le_trans (le_of_eq (congrArg abs ?_)) k1'
      ring
    have j2 : |-1 - B1 (v / 2 + -1 / 2 * s)| ≤ x := by
      rw [← abs_neg]
      refine le_trans (le_of_eq (congrArg abs ?_)) k1
      ring
    rw [sideQ_symm] at kM
    exact (bF s _ (bS _ w x b2 b3 b4 j1 j2 k2 k3 k4)).trans kM

end

end E99Hoop.Slim.S18
