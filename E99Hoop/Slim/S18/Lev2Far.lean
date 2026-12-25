module

public import E99Hoop.Slim.S18.Lev2Stmt
public import E99Hoop.Slim.S18.Quart
public import E99Hoop.Slim.S18.SideFour
public import E99Hoop.Slim.S18.CellLe

@[expose] public section

/-!
# Version two of the level design: the far side in the level (K3)

The far side goes from the angle `t + 2a + 2b₂` to `t - 2a - 2b₁ + 2π`: its direction is fixed, its midpoint `O - mF s a 0 • e ψ` moves on a fixed ray (`s = b₁ + b₂`, `ψ = t + π + b₂ - b₁`)
and its steps turn with `± B'`, `cos B = cF s a 0`.

* `far_step`: one of its four steps along any paths `B`, `N` (`N` the midpoint on the ray): the fourth derivative is at most S04's `quart`, with the exact first speed of the midpoint;
* `gs_far`: `Gs` in the level; `sideVal_far`: its four steps;
* **`levFar : LevFarStmt`**, from `ExtendStmt`, `ArcPathStmt`, `LevelChainsStmt`; **`levelFour : LevelFourStmt`**, from the short sides and the far one.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

namespace Far

/- ### Chains -/

theorem chain_cadd {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) (c : ℝ) : TurnH.Chain4 (fun s : ℝ => c + F s) F1 F2 F3 F4 :=
  ⟨fun s => (h.d1 s).const_add c, h.d2, h.d3, h.d4⟩

theorem chain_vadd {F F1 F2 F3 F4 : ℝ → ℝ²} (h : TurnH.Chain4 F F1 F2 F3 F4) (X : ℝ²) : TurnH.Chain4 (fun s : ℝ => X + F s) F1 F2 F3 F4 :=
  ⟨fun s => (h.d1 s).const_add X, h.d2, h.d3, h.d4⟩

/-- A point on a fixed ray. -/
theorem chain_ray {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) (v : ℝ²) : TurnH.Chain4 (fun s : ℝ => (-F s) • v) (fun s : ℝ => (-F1 s) • v)
    (fun s : ℝ => (-F2 s) • v) (fun s : ℝ => (-F3 s) • v) (fun s : ℝ => (-F4 s) • v) :=
  ⟨fun s => (h.d1 s).neg.smul_const v, fun s => (h.d2 s).neg.smul_const v, fun s => (h.d3 s).neg.smul_const v, fun s => (h.d4 s).neg.smul_const v⟩

/-- Leibniz' rule for two real functions. -/
theorem chain_prod {F F1 F2 F3 F4 G G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) (k : TurnH.Chain4 G G1 G2 G3 G4) :
    TurnH.Chain4 (fun s : ℝ => F s * G s) (fun s : ℝ => F1 s * G s + F s * G1 s) (fun s : ℝ => F2 s * G s + 2 * (F1 s * G1 s) + F s * G2 s)
      (fun s : ℝ => F3 s * G s + 3 * (F2 s * G1 s) + 3 * (F1 s * G2 s) + F s * G3 s)
      (fun s : ℝ => F4 s * G s + 4 * (F3 s * G1 s) + 6 * (F2 s * G2 s) + 4 * (F1 s * G3 s) + F s * G4 s) := by
  refine ⟨fun s => (h.d1 s).mul (k.d1 s), fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine (((h.d2 s).mul (k.d1 s)).add ((h.d1 s).mul (k.d2 s))).congr_deriv ?_
    ring
  · refine ((((h.d3 s).mul (k.d1 s)).add (((h.d2 s).mul (k.d2 s)).const_mul 2)).add ((h.d1 s).mul (k.d3 s))).congr_deriv ?_
    ring
  · refine (((((h.d4 s).mul (k.d1 s)).add (((h.d3 s).mul (k.d2 s)).const_mul 3)).add (((h.d2 s).mul (k.d3 s)).const_mul 3)).add ((h.d1 s).mul (k.d4 s))).congr_deriv ?_
    ring

theorem prod4_le (c m : ℕ → ℝ) : |c 4 * m 0 + 4 * (c 3 * m 1) + 6 * (c 2 * m 2) + 4 * (c 1 * m 3) + c 0 * m 4| ≤ prod4 c m := by
  have h0 := abs_le.1 (le_refl |c 4 * m 0|)
  have h1 := abs_le.1 (le_refl |c 3 * m 1|)
  have h2 := abs_le.1 (le_refl |c 2 * m 2|)
  have h3 := abs_le.1 (le_refl |c 1 * m 3|)
  have h4 := abs_le.1 (le_refl |c 0 * m 4|)
  rw [prod4]
  exact abs_le.2 ⟨by linarith only [h0.1, h1.1, h2.1, h3.1, h4.1], by linarith only [h0.2, h1.2, h2.2, h3.2, h4.2]⟩

/- ### One step -/

theorem J_far (ψ θ : ℝ) : J (e (ψ + π / 2 + θ)) = -e (ψ + θ) := by
  rw [show ψ + π / 2 + θ = ψ + θ + π / 2 by ring]
  apply ext2
  · show -Real.sin (ψ + θ + π / 2) = -Real.cos (ψ + θ)
    rw [Real.sin_add_pi_div_two]
  · show Real.cos (ψ + θ + π / 2) = -Real.sin (ψ + θ)
    rw [Real.cos_add_pi_div_two]

/-- The exact speed of the midpoint of a step. -/
theorem speed (ψ B n b Z : ℝ) {κ σ : ℝ} (hκ : κ = 1 ∨ κ = -1) (hσ : σ = 1 ∨ σ = -1) (hZ : 4 * n ^ 2 + b ^ 2 + 4 * (κ * σ) * n * b * Real.cos B = Z) :
    2 * ‖(-n) • e ψ + (σ * (1 / 2)) • ((κ * b) • J (e (ψ + π / 2 + κ * B)))‖ ≤ √Z := by
  have h1 : (-n) • e ψ + (σ * (1 / 2)) • ((κ * b) • J (e (ψ + π / 2 + κ * B))) = (-n) • e ψ + (-(σ * (1 / 2) * (κ * b))) • e (ψ + κ * B) := by
    rw [J_far]
    module
  have hc : Real.cos (ψ - (ψ + κ * B)) = Real.cos B := by
    rcases hκ with rfl | rfl
    · rw [show ψ - (ψ + 1 * B) = -B by ring, Real.cos_neg]
    · rw [show ψ - (ψ + -1 * B) = B by ring]
  have h2 : ‖(-n) • e ψ + (-(σ * (1 / 2) * (κ * b))) • e (ψ + κ * B)‖ ^ 2 = Z / 4 := by
    rw [norm_add_sq_real, norm_e_mul, norm_e_mul, sq_abs, sq_abs, inner_smul_left, inner_smul_right, inner_e_e, hc, ← hZ]
    simp only [conj_trivial]
    rcases hσ with rfl | rfl <;> rcases hκ with rfl | rfl <;> ring
  rw [h1]
  refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
  rw [mul_pow, h2]
  ring

theorem abs_pm {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) (x : ℝ) : |κ * x| = |x| := by
  rcases hκ with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]

theorem n_far (ψ n σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {v : ℝ²} {a : ℝ} (h : ‖v‖ ≤ a) : 2 * ‖(-n) • e ψ + (σ * (1 / 2)) • v‖ ≤ 2 * |n| + a := by
  have h1 := norm_add_le ((-n) • e ψ) ((σ * (1 / 2)) • v)
  rw [norm_e_mul, abs_neg, norm_smul, Real.norm_eq_abs, abs_pm hσ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  linarith only [h, h1]

/-- **One step of the far side** along any paths: direction `ψ + 90° + κB`, midpoint `O - N•e ψ + (σ/2)•e(ψ + 90° + κ'B)`, `κ' = -κ`. -/
theorem far_step {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (O : ℝ²) (ψ : ℝ) {κ κ' σ : ℝ}
    (hκ : κ = 1 ∨ κ = -1) (hκ' : κ' = 1 ∨ κ' = -1) (hσ : σ = 1 ∨ σ = -1) {B B1 B2 B3 B4 N N1 N2 N3 N4 : ℝ → ℝ}
    (hB : TurnH.Chain4 B B1 B2 B3 B4) (hN : TurnH.Chain4 N N1 N2 N3 N4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun a : ℝ => stepU ws (ψ + π / 2 + κ * B a) (O + ((-N a) • e ψ + (σ * (1 / 2)) • e (ψ + π / 2 + κ' * B a)))) F1 F2 F3 F4 ∧
      ∀ a x2 x3 x4 Z : ℝ, |B2 a| ≤ x2 → |B3 a| ≤ x3 → |B4 a| ≤ x4 → 4 * N1 a ^ 2 + B1 a ^ 2 + 4 * (κ' * σ) * N1 a * B1 a * Real.cos (B a) = Z →
        |F4 a| ≤ quart C |B1 a| x2 x3 x4 (√Z) (2 * |N2 a| + ej2 |B1 a| x2) (2 * |N3 a| + ej3 |B1 a| x2 x3) (2 * |N4 a| + ej4 |B1 a| x2 x3 x4) := by
  have hp := chain_cadd (hB.const_mul κ) (ψ + π / 2)
  have hq := chain_cadd (hB.const_mul κ') (ψ + π / 2)
  obtain ⟨E1, E2, E3, E4, hE, bE⟩ := ePath _ _ _ _ _ hq
  have e1 : ∀ a : ℝ, E1 a = (κ' * B1 a) • J (e (ψ + π / 2 + κ' * B a)) := by
    intro a
    have h := (hasDerivAt_e (ψ + π / 2 + κ' * B a)).scomp a (hq.d1 a)
    exact (hE.d1 a).unique h
  have hy := chain_vadd ((chain_ray hN (e ψ)).add (chain_smul hE (σ * (1 / 2)))) O
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := quartStmt ws C hF hk _ _ _ _ _ _ _ _ _ _ hp hy
  refine ⟨F1, F2, F3, F4, hc, fun a x2 x3 x4 Z k2 k3 k4 hZ => ?_⟩
  obtain ⟨-, n2, n3, n4⟩ := bE a |B1 a| x2 x3 x4 (abs_pm hκ' _).le ((abs_pm hκ' _).le.trans k2) ((abs_pm hκ' _).le.trans k3) ((abs_pm hκ' _).le.trans k4)
  refine hb a _ _ _ _ _ _ _ _ (abs_pm hκ _).le ((abs_pm hκ _).le.trans k2) ((abs_pm hκ _).le.trans k3) ((abs_pm hκ _).le.trans k4) ?_
    (n_far ψ (N2 a) σ hσ n2) (n_far ψ (N3 a) σ hσ n3) (n_far ψ (N4 a) σ hσ n4)
  show 2 * ‖(-N1 a) • e ψ + (σ * (1 / 2)) • E1 a‖ ≤ √Z
  rw [e1]
  exact speed ψ (B a) (N1 a) (B1 a) Z hκ' hσ hZ

/- ### The side by its steps -/

theorem sideVal_far (ws : List WaveCoef) (O v : ℝ²) (τ B n : ℝ) : sideVal ws (O + (-n) • v) τ B =
    1 / 2 * (stepU ws (τ + 1 * B) (O + ((-n) • v + (-1 * (1 / 2) : ℝ) • e (τ + -1 * B))) + stepU ws (τ + 1 * B) (O + ((-n) • v + (1 * (1 / 2) : ℝ) • e (τ + -1 * B))) +
      stepU ws (τ + -1 * B) (O + ((-n) • v + (-1 * (1 / 2) : ℝ) • e (τ + 1 * B))) + stepU ws (τ + -1 * B) (O + ((-n) • v + (1 * (1 / 2) : ℝ) • e (τ + 1 * B)))) := by
  have e1 : τ + 1 * B = τ + B := by ring
  have e2 : τ + -1 * B = τ - B := by ring
  have h1 : ∀ w : ℝ², O + ((-n) • v + (-1 * (1 / 2) : ℝ) • w) = O + (-n) • v - (1 / 2 : ℝ) • w := fun w => by module
  have h2 : ∀ w : ℝ², O + ((-n) • v + (1 * (1 / 2) : ℝ) • w) = O + (-n) • v + (1 / 2 : ℝ) • w := fun w => by module
  rw [e1, e2, h1, h1, h2, h2, sideVal]
  ring

/-- `Gs` of the far side in the level. -/
theorem gs_far (ws : List WaveCoef) (O : ℝ²) {R c m a s ψ t b₁ b₂ : ℝ} (hR : R < 1) (hc : R * Real.sin (2 * a + s) = c) (hm : R * Real.cos (2 * a + s) = m)
    (hs : s = b₁ + b₂) (hψ : ψ = t + π + (b₂ - b₁)) :
    Gs ws O R (t + 2 * a + 2 * b₂) (t - 2 * a - 2 * b₁ + 2 * π) = sideVal ws (O + (-m) • e ψ) (ψ + π / 2) (Real.arccos c) + c * m + √3 / 12 := by
  have eA : (t - 2 * a - 2 * b₁ + 2 * π - (t + 2 * a + 2 * b₂)) / 2 = π - (2 * a + s) := by rw [hs]; ring
  have eM : (t + 2 * a + 2 * b₂ + (t - 2 * a - 2 * b₁ + 2 * π)) / 2 = ψ := by rw [hψ]; ring
  have eD : t - 2 * a - 2 * b₁ + 2 * π - (t + 2 * a + 2 * b₂) = 2 * (π - (2 * a + s)) := by rw [hs]; ring
  have eB : Bs R (π - (2 * a + s)) = Real.arccos c := by rw [Bs, if_pos hR, Real.sin_pi_sub, hc]
  have eC : R * Real.cos (π - (2 * a + s)) = -m := by rw [Real.cos_pi_sub, ← hm]; ring
  have eS : R ^ 2 / 2 * Real.sin (2 * (π - (2 * a + s))) = -(c * m) := by
    rw [Real.sin_two_mul, Real.cos_pi_sub, Real.sin_pi_sub, ← hc, ← hm]
    ring
  rw [Gs, eA, eM, eD, eB, eC, eS]
  ring

/-- `0 < circR a < 1` above `30°`. -/
theorem circR_lt {a : ℝ} (h0 : π / 6 < a) (h1 : a ≤ π / 2) : 0 < Real.sin a ∧ 0 < circR a ∧ circR a < 1 := by
  have hpi := Real.pi_pos
  have h2 : 1 / 2 < Real.sin a := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [hpi]) h1 h0
  have h3 : 0 < 2 * Real.sin a := by linarith only [h2]
  refine ⟨by linarith only [h2], ?_, ?_⟩
  · rw [circR]
    exact one_div_pos.2 h3
  · rw [circR, div_lt_one h3]
    linarith only [h2]

theorem onFour_add {f g : ℝ → ℝ} {p q M N : ℝ} (hf : OnFour f p q M) (hg : OnFour g p q N) : OnFour (fun s : ℝ => f s + g s) p q (M + N) := by
  obtain ⟨F, eF, hF⟩ := hf
  obtain ⟨G, eG, hG⟩ := hg
  refine ⟨fun s => F s + G s, fun s h0 h1 => ?_, lf_add hF hG⟩
  show F s + G s = f s + g s
  rw [eF s h0 h1, eG s h0 h1]

end Far

open Far

/-- **The far side in the level** (`LevFarStmt`). -/
theorem levFar (hE : ExtendStmt) (hA : ArcPathStmt) (hL : LevelChainsStmt) : LevFarStmt := by
  intro ws C hF hk O t b₁ b₂ p q M hp hpq hq hM
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = b₁ + b₂ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = t + π + (b₂ - b₁) := ⟨_, rfl⟩
  rw [← hs] at hM
  have hR : ∀ a : ℝ, p ≤ a → a ≤ q → 0 < Real.sin a ∧ 0 < circR a ∧ circR a < 1 := fun a h0 h1 => circR_lt (hp.trans_le h0) (h1.trans hq)
  obtain ⟨hL1, hL2⟩ := hL
  obtain ⟨-, -, hcm⟩ := hL1 p q fun a h0 h1 => (hR a h0 h1).1
  obtain ⟨hc, hm⟩ := hcm s
  have hv : ∀ a : ℝ, p ≤ a → a ≤ q → circR a * Real.sin (2 * a + s) = cF s a 0 ∧ circR a * Real.cos (2 * a + s) = mF s a 0 := fun a h0 h1 =>
    (hL2 a (hR a h0 h1).1).2 s
  have h1c : ∀ a : ℝ, p ≤ a → a ≤ q → |cF s a 0| < 1 := by
    intro a h0 h1
    obtain ⟨-, r0, r1⟩ := hR a h0 h1
    rw [← (hv a h0 h1).1, abs_mul, abs_of_pos r0]
    exact (mul_le_of_le_one_right r0.le (Real.abs_sin_le_one _)).trans_lt r1
  obtain ⟨B2, B3, B4, hB, bB⟩ := hA p q (cF s) hc h1c
  obtain ⟨G, G1, G2, G3, G4, cG, eG⟩ := hE p q _ _ _ _ _ hpq hB
  obtain ⟨K, K1, K2, K3, K4, cK, eK⟩ := hE p q _ _ _ _ _ hpq hc
  obtain ⟨N, N1, N2, N3, N4, cN, eN⟩ := hE p q _ _ _ _ _ hpq hm
  have hP : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hQ : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  obtain ⟨a1, a2, a3, a4, ca, ba⟩ := far_step hF hk O ψ (κ := 1) (κ' := -1) (σ := -1) hP hQ hQ cG cN
  obtain ⟨b1, b2, b3, b4, cb, bb⟩ := far_step hF hk O ψ (κ := 1) (κ' := -1) (σ := 1) hP hQ hP cG cN
  obtain ⟨c1, c2, c3, c4, cc, bc⟩ := far_step hF hk O ψ (κ := -1) (κ' := 1) (σ := -1) hQ hP hQ cG cN
  obtain ⟨d1, d2, d3, d4, cd, bd⟩ := far_step hF hk O ψ (κ := -1) (κ' := 1) (σ := 1) hQ hP hP cG cN
  have h3 : TurnH.Chain4 (fun _ : ℝ => √3 / 12) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) :=
    ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _⟩
  have hall := ((((((ca.add cb).add cc).add cd).const_mul (1 / 2)).add (chain_prod cK cN)).add h3)
  refine ⟨_, fun a h0 h1 => ?_, _, _, _, _, hall, fun a h0 h1 => ?_⟩
  · obtain ⟨v1, v2⟩ := hv a h0 h1
    have g1 : G a = Real.arccos (cF s a 0) := (eG a h0 h1).1
    have g2 : N a = mF s a 0 := (eN a h0 h1).1
    have g3 : K a = cF s a 0 := (eK a h0 h1).1
    show _ = Gs ws O (circR a) (t + 2 * a + 2 * b₂) (t - 2 * a - 2 * b₁ + 2 * π)
    rw [gs_far ws O (hR a h0 h1).2.2 v1 v2 hs hψ, sideVal_far, ← g1, ← g2, ← g3]
  · obtain ⟨g0, g1, g2, g3, g4⟩ := eG a h0 h1
    obtain ⟨n0, n1, n2, n3, n4⟩ := eN a h0 h1
    obtain ⟨k0, k1, k2, k3, k4⟩ := eK a h0 h1
    obtain ⟨x2, x3, x4⟩ := bB a h0 h1
    have hcos : Real.cos (G a) = cF s a 0 := by
      have h := abs_lt.1 (h1c a h0 h1)
      rw [g0]
      exact Real.cos_arccos h.1.le h.2.le
    rw [← g2] at x2
    rw [← g3] at x3
    rw [← g4] at x4
    have r1 := ba a _ _ _ (4 * mF s a 1 ^ 2 + aB (cF s a) 1 ^ 2 + 4 * mF s a 1 * aB (cF s a) 1 * cF s a 0) x2 x3 x4 (by rw [hcos, n1, g1]; ring)
    have r2 := bb a _ _ _ (4 * mF s a 1 ^ 2 + aB (cF s a) 1 ^ 2 - 4 * mF s a 1 * aB (cF s a) 1 * cF s a 0) x2 x3 x4 (by rw [hcos, n1, g1]; ring)
    have r3 := bc a _ _ _ (4 * mF s a 1 ^ 2 + aB (cF s a) 1 ^ 2 - 4 * mF s a 1 * aB (cF s a) 1 * cF s a 0) x2 x3 x4 (by rw [hcos, n1, g1]; ring)
    have r4 := bd a _ _ _ (4 * mF s a 1 ^ 2 + aB (cF s a) 1 ^ 2 + 4 * mF s a 1 * aB (cF s a) 1 * cF s a 0) x2 x3 x4 (by rw [hcos, n1, g1]; ring)
    rw [g1, n2, n3, n4] at r1 r2 r3 r4
    have r5 := abs_le.1 (prod4_le (cF s a) (mF s a))
    have kM := hM a h0 h1
    simp only [levF] at kM
    have j1 := abs_le.1 r1
    have j2 := abs_le.1 r2
    have j3 := abs_le.1 r3
    have j4 := abs_le.1 r4
    show |1 / 2 * (a4 a + b4 a + c4 a + d4 a) + (K4 a * N a + 4 * (K3 a * N1 a) + 6 * (K2 a * N2 a) + 4 * (K1 a * N3 a) + K a * N4 a) + 0| ≤ M
    rw [k0, k1, k2, k3, k4, n0, n1, n2, n3, n4]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [kM, j1.1, j2.1, j3.1, j4.1, r5.1]
    · linarith only [kM, j1.2, j2.2, j3.2, j4.2, r5.2]

/-- **`fL` in the level** (`LevelFourStmt`), from the short sides and the far one. -/
theorem levelFour (h2 : LevShortStmt) (h3 : LevFarStmt) : LevelFourStmt := by
  intro ws C hF hk O t b₁ b₂ p q M₁ M₂ M₃ hp hpq hq hM
  have s1 := (h2 ws C hF hk O t b₂ p q M₁ hp hpq hq fun a h0 h1 => (hM a h0 h1).1).1
  have s2 := h3 ws C hF hk O t b₁ b₂ p q M₂ hp hpq hq fun a h0 h1 => (hM a h0 h1).2.1
  have s3 := (h2 ws C hF hk O t b₁ p q M₃ hp hpq hq fun a h0 h1 => (hM a h0 h1).2.2).2
  exact onFour_add (onFour_add s1 s2) s3

end

end E99Hoop.Slim.S18
