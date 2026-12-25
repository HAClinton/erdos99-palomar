module

public import E99Hoop.Cert.CornerForm
public import E99Hoop.Sound.Turn

@[expose] public section

/-!
# The 4-point interpolation and the error of the arcs (push PAIRCERT, helper E)

* `ChBounds.four`: the eleven constants as `FourBounds`;
* `sumW_lag4`: the interpolated sum is the cubic `TurnH.cub` through four values of `γ ↦ sumW ws gw γ z = stepU ws γ (z + e(γ)/2)`;
* `lag4_err`: its error is at most `(3/128)(2π/N)⁴ d4(1/2)`, by `TurnH.cubic_error` from both sides;
* `sumW_lip`: the function has the Lipschitz constant `D1`;
* `interpStage : InterpStage`: twelve values, each with one error of both kinds, times `1/2`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

theorem ChBounds.four {ws : List WaveCoef} {C : StepConst} {D1 : ℝ} (h : ChBounds ws C D1) : Sound.FourBounds ws C :=
  ⟨h.k40, h.k31, h.k22, h.k21, h.k13, h.k12, h.k11, h.k04, h.k03, h.k02, h.k01⟩

/- ### The interpolation -/

theorem lag4_eq (N : ℕ) (g : ℝ → ℂ) (β : ℝ) (i x : ℝ) (hi : i = (⌊β * N / (2 * π)⌋ : ℝ)) (hx : x = β * N / (2 * π) - i) :
    lag4 N g β = ((-(x * (1 - x) * (2 - x) / 6) : ℝ) : ℂ) * g (2 * π * (i - 1) / N) + (((1 + x) * (1 - x) * (2 - x) / 2 : ℝ) : ℂ) * g (2 * π * i / N) +
      (((1 + x) * x * (2 - x) / 2 : ℝ) : ℂ) * g (2 * π * (i + 1) / N) + ((-((1 + x) * x * (1 - x) / 6) : ℝ) : ℂ) * g (2 * π * (i + 2) / N) := by
  subst hi
  subst hx
  rfl

/-- The interpolated sum is a cubic through four values of the sum. -/
theorem sumW_lag4 (ws : List WaveCoef) (N : ℕ) (β : ℝ) (z : ℝ²) (i x : ℝ) (hi : i = (⌊β * N / (2 * π)⌋ : ℝ)) (hx : x = β * N / (2 * π) - i) :
    sumW ws (fun w : WaveCoef => lag4 N (gw w)) β z = Sound.TurnH.cub (sumW ws gw (2 * π * (i - 1) / N) z) (sumW ws gw (2 * π * i / N) z)
      (sumW ws gw (2 * π * (i + 1) / N) z) (sumW ws gw (2 * π * (i + 2) / N) z) x := by
  induction ws with
  | nil => simp [sumW, Sound.TurnH.cub]
  | cons w ws ih =>
    have h : (lag4 N (gw w) β * w.E z).re = Sound.TurnH.cub (gw w (2 * π * (i - 1) / N) * w.E z).re (gw w (2 * π * i / N) * w.E z).re
        (gw w (2 * π * (i + 1) / N) * w.E z).re (gw w (2 * π * (i + 2) / N) * w.E z).re x := by
      rw [lag4_eq N (gw w) β i x hi hx]
      simp only [add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul, Sound.TurnH.cub]
      ring
    simp only [sumW_cons]
    rw [ih, h]
    simp only [Sound.TurnH.cub]
    ring

/-- `γ ↦ sumW ws gw γ z` has four derivatives, the fourth at most `d4(1/2)`. -/
theorem sumW_chain {ws : List WaveCoef} {C : StepConst} (hF : Sound.FourBounds ws C) (z : ℝ²) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Sound.TurnH.Chain4 (fun γ : ℝ => sumW ws gw γ z) F1 F2 F3 F4 ∧ ∀ s : ℝ, |F4 s| ≤ C.d4 (1 / 2) := by
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := Sound.TurnH.stepU_chain hF z 0 0 (σ := 1) (τ := 1) (r := 1 / 2) (by simp) (by simp) (by norm_num)
  refine ⟨F1, F2, F3, F4, hc.congr fun s => ?_, hb⟩
  rw [sumW_gw, zero_add, one_mul]

/-- **The error of the interpolation.** -/
theorem lag4_err {ws : List WaveCoef} {C : StepConst} (hF : Sound.FourBounds ws C) {N : ℕ} (hN : 0 < N) (β : ℝ) (z : ℝ²) :
    |sumW ws (fun w : WaveCoef => lag4 N (gw w)) β z - sumW ws gw β z| ≤ 3 / 128 * (2 * π / N) ^ 4 * C.d4 (1 / 2) := by
  have hpi := Real.pi_pos
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = (⌊β * N / (2 * π)⌋ : ℝ) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = β * N / (2 * π) - i := ⟨_, rfl⟩
  have h0 : 0 ≤ x := by rw [hx, hi]; linarith [Int.floor_le (β * N / (2 * π))]
  have h1 : x ≤ 1 := by rw [hx, hi]; linarith [Int.lt_floor_add_one (β * N / (2 * π))]
  rw [sumW_lag4 ws N β z i x hi hx]
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := sumW_chain hF z
  have hg := hc.comp_lin (2 * π * i / N) (2 * π / N)
  have hM : ∀ s : ℝ, |(2 * π / (N : ℝ)) ^ 4 * F4 (2 * π * i / N + 2 * π / N * s)| ≤ (2 * π / (N : ℝ)) ^ 4 * C.d4 (1 / 2) := by
    intro s
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * π / (N : ℝ)) ^ 4)]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  have hM' : ∀ s : ℝ, |-1 * ((2 * π / (N : ℝ)) ^ 4 * F4 (2 * π * i / N + 2 * π / N * s))| ≤ (2 * π / (N : ℝ)) ^ 4 * C.d4 (1 / 2) := by
    intro s
    rw [neg_one_mul, abs_neg]
    exact hM s
  have k1 := Sound.TurnH.cubic_error hg hM h0 h1
  have k2 := Sound.TurnH.cubic_error (hg.const_mul (-1)) hM' h0 h1
  have eβ : 2 * π * i / N + 2 * π / N * x = β := by
    rw [hx]
    field_simp
    ring
  have em : 2 * π * i / N + 2 * π / N * (-1) = 2 * π * (i - 1) / N := by ring
  have ea : 2 * π * i / N + 2 * π / N * 0 = 2 * π * i / N := by ring
  have eb : 2 * π * i / N + 2 * π / N * 1 = 2 * π * (i + 1) / N := by ring
  have ed : 2 * π * i / N + 2 * π / N * 2 = 2 * π * (i + 2) / N := by ring
  simp only [eβ, em, ea, eb, ed] at k1 k2
  rw [abs_le]
  simp only [Sound.TurnH.cub] at k1 k2 ⊢
  constructor <;> linarith

/- ### The Lipschitz constant -/

theorem sumW_deriv (ws : List WaveCoef) (z : ℝ²) : ∃ F1 : ℝ → ℝ, (∀ s : ℝ, HasDerivAt (fun γ : ℝ => sumW ws gw γ z) (F1 s) s) ∧
    ∀ s : ℝ, |F1 s| ≤ derivSum ws 1 0 s + derivSum ws 0 1 s := by
  induction ws with
  | nil => exact ⟨fun _ => 0, fun s => by simpa [sumW] using hasDerivAt_const s (0 : ℝ), fun s => by simp [derivSum]⟩
  | cons w ws ih =>
    obtain ⟨F1, hF, hb⟩ := ih
    have dZ : ∀ s : ℝ, HasDerivAt (fun x : ℝ => z + (1 / 2 : ℝ) • e x) ((1 / 2 : ℝ) • J (e s)) s := fun s =>
      ((Sound.hasDerivAt_e s).const_smul (1 / 2 : ℝ)).const_add z
    have dE : ∀ s : ℝ, HasDerivAt (fun x : ℝ => w.E (z + (1 / 2 : ℝ) • e x))
        (w.E (z + (1 / 2 : ℝ) • e s) * Sound.TurnH.D w.k ((1 / 2 : ℝ) • J (e s))) s := fun s => (Sound.TurnH.hasDerivAt_D w.k (dZ s)).cexp
    have dW : ∀ s : ℝ, HasDerivAt (Sound.wt w) (iteratedDeriv 1 (Sound.wt w) s) s := fun s => by
      have := Sound.hasDerivAt_wt w 0 s
      rwa [iteratedDeriv_zero] at this
    have hG : ∀ γ : ℝ, (gw w γ * w.E z).re = (Sound.wt w γ * w.E (z + (1 / 2 : ℝ) • e γ)).re := fun γ => by
      rw [gw, Sound.wt, w.E_add, mul_assoc, mul_comm (w.E z)]
    refine ⟨fun s => (iteratedDeriv 1 (Sound.wt w) s * w.E (z + (1 / 2 : ℝ) • e s) +
      Sound.wt w s * (w.E (z + (1 / 2 : ℝ) • e s) * Sound.TurnH.D w.k ((1 / 2 : ℝ) • J (e s)))).re + F1 s, fun s => ?_, fun s => ?_⟩
    · have h1 := (Sound.hasDerivAt_re ((dW s).mul (dE s))).add (hF s)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp only [sumW_cons, hG]
      rfl
    · have hD : ‖Sound.TurnH.D w.k ((1 / 2 : ℝ) • J (e s))‖ ≤ π * ‖w.k‖ := by
        refine (Sound.TurnH.norm_D_le _ _).trans (le_of_eq ?_)
        rw [Sound.norm_Je_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        ring
      have h2 : |(iteratedDeriv 1 (Sound.wt w) s * w.E (z + (1 / 2 : ℝ) • e s) +
          Sound.wt w s * (w.E (z + (1 / 2 : ℝ) • e s) * Sound.TurnH.D w.k ((1 / 2 : ℝ) • J (e s)))).re| ≤
          ‖iteratedDeriv 1 (Sound.wt w) s‖ + π * ‖w.k‖ * ‖Sound.wt w s‖ := by
        refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        · rw [norm_mul, w.norm_E, mul_one]
        · rw [norm_mul, norm_mul, w.norm_E, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      refine (abs_add_le _ _).trans ((add_le_add h2 (hb s)).trans (le_of_eq ?_))
      simp only [Sound.derivSum_eq, List.map_cons, List.sum_cons, iteratedDeriv_zero, pow_zero, pow_one, one_mul]
      ring

theorem sumW_lip {ws : List WaveCoef} {C : StepConst} {D1 : ℝ} (h : ChBounds ws C D1) (z : ℝ²) (β γ : ℝ) :
    |sumW ws gw β z - sumW ws gw γ z| ≤ D1 * |β - γ| := by
  obtain ⟨F1, hF, hb⟩ := sumW_deriv ws z
  have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ => sumW ws gw x z) (f' := F1) (C := D1) (s := Set.univ) (x := γ)
    (y := β) (fun x _ => (hF x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact (hb x).trans (h.first x)) (Set.mem_univ _) (Set.mem_univ _)
  simpa only [Real.norm_eq_abs] using k

/- ### All corners -/

/-- One value: interpolated, and at a slightly wrong direction. -/
theorem value_err {ws : List WaveCoef} {C : StepConst} {D1 : ℝ} (h : ChBounds ws C D1) (hD : 0 ≤ D1) {N : ℕ} (hN : 0 < N) (z : ℝ²) {β γ δ : ℝ}
    (hβ : |β - γ| ≤ δ) : |sumW ws (fun w : WaveCoef => lag4 N (gw w)) β z - sumW ws gw γ z| ≤ 3 / 128 * (2 * π / N) ^ 4 * C.d4 (1 / 2) + D1 * δ := by
  have h1 := lag4_err h.four hN β z
  have h2 := (sumW_lip h z β γ).trans (mul_le_mul_of_nonneg_left hβ hD)
  have h3 := abs_add_le (sumW ws (fun w : WaveCoef => lag4 N (gw w)) β z - sumW ws gw β z) (sumW ws gw β z - sumW ws gw γ z)
  rw [sub_add_sub_cancel] at h3
  linarith

theorem corner4_err {ws : List WaveCoef} {C : StepConst} {D1 : ℝ} (h : ChBounds ws C D1) (hD : 0 ≤ D1) {N : ℕ} (hN : 0 < N) (z : ℝ²)
    (θ Al Ac : ℝ) {Bl Bl' Bc Bc' δ : ℝ} (hl : |Bl - Bl'| ≤ δ) (hc : |Bc - Bc'| ≤ δ) :
    |corner4 ws (fun w : WaveCoef => lag4 N (gw w)) z θ Al Bl Ac Bc - corner4 ws gw z θ Al Bl' Ac Bc'| ≤
      4 * (3 / 128 * (2 * π / N) ^ 4 * C.d4 (1 / 2) + D1 * δ) := by
  have k1 := value_err h hD hN z (β := θ + Al + π / 2 + Bl) (γ := θ + Al + π / 2 + Bl') (δ := δ) (by rwa [add_sub_add_left_eq_sub])
  have k2 := value_err h hD hN z (β := θ + Al + π / 2 - Bl) (γ := θ + Al + π / 2 - Bl') (δ := δ) (by rwa [sub_sub_sub_cancel_left, abs_sub_comm])
  have k3 := value_err h hD hN z (β := θ + 3 * π / 2 - Ac + Bc) (γ := θ + 3 * π / 2 - Ac + Bc') (δ := δ) (by rwa [add_sub_add_left_eq_sub])
  have k4 := value_err h hD hN z (β := θ + 3 * π / 2 - Ac - Bc) (γ := θ + 3 * π / 2 - Ac - Bc') (δ := δ)
    (by rwa [sub_sub_sub_cancel_left, abs_sub_comm])
  rw [corner4, corner4]
  rw [abs_le] at k1 k2 k3 k4 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]

/-- A double sum over a list of lists as a sum over the joined list. -/
theorem sum_groups (Ws : List (List WaveCoef)) (F : WaveCoef → ℝ) (d : WaveCoef) :
    ∑ p ∈ Finset.range Ws.length, ∑ i ∈ Finset.range (Ws.getD p []).length, F ((Ws.getD p []).getD i d) = (Ws.flatten.map F).sum := by
  have h1 : ∀ g : List WaveCoef, ∑ i ∈ Finset.range g.length, F (g.getD i d) = (g.map F).sum := by
    intro g
    induction g with
    | nil => simp
    | cons w g ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
  induction Ws with
  | nil => simp
  | cons g Ws ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.flatten_cons, List.map_append, List.sum_append, ← ih, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, h1]

theorem Par.nn_pos (P : Par) : 0 < P.nn := by
  rw [Par.nn]
  positivity

/-- `Vreal` as a sum over the joined list. -/
theorem Vreal_eq (P : Par) (Ws : List (List WaveCoef)) (hW : Ws.length = 5) (a : ℕ) (s : Shape) (σ : ℤ) (x y j : ℕ) :
    Vreal P Ws a s σ x y j = (Ws.flatten.map fun w : WaveCoef => (w.E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
      cornerX' w (lag4 P.nn (gw w)) (2 * π * j / P.n) (circR (π / 6 + ang a)) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)).re).sum := by
  rw [← sum_groups Ws _ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩, hW]
  rfl

/-- **Stage 4.** -/
theorem interpStage : InterpStage := by
  intro P Ws C D1 a offs s δ _ hW hC _ _ hs h1 h2 h3 σ x y j _
  have hD : 0 ≤ D1 := (add_nonneg (Sound.derivSum_nonneg _ 1 0 0) (Sound.derivSum_nonneg _ 0 1 0)).trans (hC.first 0)
  rw [Vreal_eq P Ws hW.1, cornerSum Ws.flatten (fun w : WaveCoef => lag4 P.nn (gw w)), circSum_corner4 Ws.flatten _ _ _ _ _ _ hs]
  generalize Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b1)) = B₁ at *
  generalize Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b2)) = B₂ at *
  generalize Real.arccos (circR (π / 6 + ang a) * Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2))) = B₃ at *
  generalize π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2) = A₃ at *
  generalize π / 6 + ang a + ang s.b1 = A₁ at *
  generalize π / 6 + ang a + ang s.b2 = A₂ at *
  generalize circR (π / 6 + ang a) = R at *
  generalize (σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3) = O
  generalize 2 * π * (j : ℝ) / (P.n : ℝ) = ω
  have k1 := corner4_err hC hD P.nn_pos (O + R • e ω) ω A₃ A₂ h3 h2
  have k2 := corner4_err hC hD P.nn_pos (O + R • e (ω + 2 * A₃)) (ω + 2 * A₃) A₁ A₃ h1 h3
  have k3 := corner4_err hC hD P.nn_pos (O + R • e (ω + 2 * A₃ + 2 * A₁)) (ω + 2 * A₃ + 2 * A₁) A₂ A₁ h2 h1
  rw [abs_le] at k1 k2 k3 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

end

end E99Hoop.PairCert
