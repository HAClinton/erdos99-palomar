module

public import E99Hoop.Sound.Consts

@[expose] public section

/-!
# The fourth derivative of one step that turns rigidly (push HSOUND, helper TURN; `cert/CERT_READY.md`, 9)

* `TurnH.Chain4 F F1 F2 F3 F4`: four derivatives on the whole line; `Chain4.iteratedDeriv_four`;
* `stepU_turn`: a step whose direction and midpoint turn with speed 1, the midpoint on a circle with radius `r`, has a fourth derivative at most `d4 r`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

namespace TurnH

/-- `F` has the four derivatives `F1, …, F4` everywhere. -/
structure Chain4 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F F1 F2 F3 F4 : ℝ → G) : Prop where
  d1 : ∀ s : ℝ, HasDerivAt F (F1 s) s
  d2 : ∀ s : ℝ, HasDerivAt F1 (F2 s) s
  d3 : ∀ s : ℝ, HasDerivAt F2 (F3 s) s
  d4 : ∀ s : ℝ, HasDerivAt F3 (F4 s) s

theorem Chain4.iteratedDeriv_four {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F F1 F2 F3 F4 : ℝ → G} (h : Chain4 F F1 F2 F3 F4) :
    iteratedDeriv 4 F = F4 := by
  have e1 : deriv F = F1 := funext fun s => (h.d1 s).deriv
  have e2 : deriv F1 = F2 := funext fun s => (h.d2 s).deriv
  have e3 : deriv F2 = F3 := funext fun s => (h.d3 s).deriv
  have e4 : deriv F3 = F4 := funext fun s => (h.d4 s).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero, e1, e2, e3, e4]

theorem Chain4.add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F F1 F2 F3 F4 H H1 H2 H3 H4 : ℝ → G} (h : Chain4 F F1 F2 F3 F4)
    (k : Chain4 H H1 H2 H3 H4) : Chain4 (fun s : ℝ => F s + H s) (fun s : ℝ => F1 s + H1 s) (fun s : ℝ => F2 s + H2 s)
      (fun s : ℝ => F3 s + H3 s) (fun s : ℝ => F4 s + H4 s) :=
  ⟨fun s => (h.d1 s).add (k.d1 s), fun s => (h.d2 s).add (k.d2 s), fun s => (h.d3 s).add (k.d3 s), fun s => (h.d4 s).add (k.d4 s)⟩

/-- `2πi⟨k, y⟩`. -/
def D (k y : ℝ²) : ℂ := ((2 * π * inner ℝ k y : ℝ) : ℂ) * Complex.I

theorem D_neg (k y : ℝ²) : D k (-y) = -D k y := by
  rw [D, D, inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul]

theorem norm_D_le (k y : ℝ²) : ‖D k y‖ ≤ 2 * (π * ‖k‖) * ‖y‖ := abs_two_pi_inner_le k y

theorem hasDerivAt_D (k : ℝ²) {Z : ℝ → ℝ²} {z : ℝ²} {s : ℝ} (h : HasDerivAt Z z s) : HasDerivAt (fun x : ℝ => D k (Z x)) (D k z) s := by
  have h1 : HasDerivAt (fun x : ℝ => inner ℝ k (Z x)) (inner ℝ k z) s := by
    simpa using (hasDerivAt_const s k).inner ℝ h
  exact ((h1.const_mul (2 * π)).ofReal_comp).mul_const Complex.I

theorem hasDerivAt_lin (c₀ c₁ s : ℝ) : HasDerivAt (fun x : ℝ => c₀ + c₁ * x) c₁ s := by
  simpa using ((hasDerivAt_id s).const_mul c₁).const_add c₀

/-- The function `w_k` along a line of directions. -/
theorem hasDerivAt_wt_lin (w : WaveCoef) (t₀ σ : ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => ((σ ^ j : ℝ) : ℂ) * iteratedDeriv j (wt w) (t₀ + σ * x))
      (((σ ^ (j + 1) : ℝ) : ℂ) * iteratedDeriv (j + 1) (wt w) (t₀ + σ * s)) s := by
  have h := ((hasDerivAt_wt w j (t₀ + σ * s)).scomp s (hasDerivAt_lin t₀ σ s)).const_mul ((σ ^ j : ℝ) : ℂ)
  refine h.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- One wave of a turning step: the four derivatives, and the bound of the fourth. -/
theorem wave_turn (w : WaveCoef) (m : ℝ²) (t₀ φ : ℝ) {σ τ r : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1) (hr : 0 ≤ r) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => (w.W (e (t₀ + σ * s)) * w.E (m + r • e (φ + τ * s))).re) F1 F2 F3 F4 ∧ ∀ s : ℝ, |F4 s| ≤
      (π * ‖w.k‖) ^ 0 * ‖iteratedDeriv 4 (wt w) (t₀ + σ * s)‖ +
      4 * (2 * r) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 3 (wt w) (t₀ + σ * s)‖) +
      6 * ((2 * r) ^ 2 * ((π * ‖w.k‖) ^ 2 * ‖iteratedDeriv 2 (wt w) (t₀ + σ * s)‖) +
        (2 * r) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 2 (wt w) (t₀ + σ * s)‖)) +
      4 * ((2 * r) ^ 3 * ((π * ‖w.k‖) ^ 3 * ‖iteratedDeriv 1 (wt w) (t₀ + σ * s)‖) +
        3 * (2 * r) ^ 2 * ((π * ‖w.k‖) ^ 2 * ‖iteratedDeriv 1 (wt w) (t₀ + σ * s)‖) +
        (2 * r) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 1 (wt w) (t₀ + σ * s)‖)) +
      ((2 * r) ^ 4 * ((π * ‖w.k‖) ^ 4 * ‖iteratedDeriv 0 (wt w) (t₀ + σ * s)‖) +
        6 * (2 * r) ^ 3 * ((π * ‖w.k‖) ^ 3 * ‖iteratedDeriv 0 (wt w) (t₀ + σ * s)‖) +
        7 * (2 * r) ^ 2 * ((π * ‖w.k‖) ^ 2 * ‖iteratedDeriv 0 (wt w) (t₀ + σ * s)‖) +
        (2 * r) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 0 (wt w) (t₀ + σ * s)‖)) := by
  have hττ : τ * τ = 1 := by rw [← abs_mul_abs_self, hτ, one_mul]
  -- the direction
  set U : ℕ → ℝ → ℂ := fun j x => ((σ ^ j : ℝ) : ℂ) * iteratedDeriv j (wt w) (t₀ + σ * x) with hU
  have dU : ∀ (j : ℕ) (s : ℝ), HasDerivAt (U j) (U (j + 1) s) s := fun j s => hasDerivAt_wt_lin w t₀ σ j s
  have nU : ∀ (j : ℕ) (s : ℝ), ‖U j s‖ = ‖iteratedDeriv j (wt w) (t₀ + σ * s)‖ := by
    intro j s
    rw [hU]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, hσ, one_pow, one_mul]
  -- the midpoint
  set G : ℝ → ℂ := fun x => w.E (m + r • e (φ + τ * x)) with hG
  set A : ℝ → ℂ := fun x => D w.k ((r * τ) • J (e (φ + τ * x))) with hA
  set B : ℝ → ℂ := fun x => D w.k (-(r • e (φ + τ * x))) with hB
  have dZ : ∀ s : ℝ, HasDerivAt (fun x : ℝ => r • e (φ + τ * x)) ((r * τ) • J (e (φ + τ * s))) s := by
    intro s
    refine (((hasDerivAt_e (φ + τ * s)).scomp s (hasDerivAt_lin φ τ s)).const_smul r).congr_deriv ?_
    rw [smul_smul]
  have dG : ∀ s : ℝ, HasDerivAt G (G s * A s) s := fun s => (hasDerivAt_D w.k ((dZ s).const_add m)).cexp
  have dA : ∀ s : ℝ, HasDerivAt A (B s) s := by
    intro s
    refine hasDerivAt_D w.k ((((hasDerivAt_J_e (φ + τ * s)).scomp s (hasDerivAt_lin φ τ s)).const_smul (r * τ)).congr_deriv ?_)
    rw [smul_smul, mul_assoc, hττ, mul_one, smul_neg]
  have dB : ∀ s : ℝ, HasDerivAt B (-A s) s := by
    intro s
    refine (hasDerivAt_D w.k (dZ s).neg).congr_deriv ?_
    rw [D_neg]
  have nG : ∀ s : ℝ, ‖G s‖ = 1 := fun s => w.norm_E _
  have nA : ∀ s : ℝ, ‖A s‖ ≤ 2 * r * (π * ‖w.k‖) := by
    intro s
    refine (norm_D_le _ _).trans (le_of_eq ?_)
    rw [norm_Je_mul, abs_mul, hτ, abs_of_nonneg hr]
    ring
  have nB : ∀ s : ℝ, ‖B s‖ ≤ 2 * r * (π * ‖w.k‖) := by
    intro s
    refine (norm_D_le _ _).trans (le_of_eq ?_)
    rw [norm_neg, norm_e_mul, abs_of_nonneg hr]
    ring
  -- the derivatives of the midpoint's factor
  set G2 : ℝ → ℂ := fun x => G x * (A x * A x + B x) with hG2
  set G3 : ℝ → ℂ := fun x => G x * (A x * A x * A x + 3 * (A x * B x) - A x) with hG3
  set G4 : ℝ → ℂ := fun x => G x * (A x * A x * A x * A x + 6 * (A x * A x * B x) + 3 * (B x * B x) - 4 * (A x * A x) - B x) with hG4
  have d1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => G x * A x) (G2 s) s := by
    intro s
    refine ((dG s).mul (dA s)).congr_deriv ?_
    rw [hG2]
    ring
  have d2 : ∀ s : ℝ, HasDerivAt G2 (G3 s) s := by
    intro s
    refine ((dG s).mul (((dA s).mul (dA s)).add (dB s))).congr_deriv ?_
    rw [hG3]
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  have d3 : ∀ s : ℝ, HasDerivAt G3 (G4 s) s := by
    intro s
    refine ((dG s).mul (((((dA s).mul (dA s)).mul (dA s)).add (((dA s).mul (dB s)).const_mul 3)).sub (dA s))).congr_deriv ?_
    rw [hG4]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  refine ⟨fun s => (U 1 s * G s + U 0 s * (G s * A s)).re,
    fun s => (U 2 s * G s + 2 * (U 1 s * (G s * A s)) + U 0 s * G2 s).re,
    fun s => (U 3 s * G s + 3 * (U 2 s * (G s * A s)) + 3 * (U 1 s * G2 s) + U 0 s * G3 s).re,
    fun s => (U 4 s * G s + 4 * (U 3 s * (G s * A s)) + 6 * (U 2 s * G2 s) + 4 * (U 1 s * G3 s) + U 0 s * G4 s).re,
    ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩, fun s => ?_⟩
  · have h := hasDerivAt_re ((dU 0 s).mul (dG s))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [hU, hG, Pi.mul_apply, pow_zero, Complex.ofReal_one, one_mul, iteratedDeriv_zero]
    rfl
  · refine hasDerivAt_re ((((dU 1 s).mul (dG s)).add ((dU 0 s).mul (d1 s))).congr_deriv ?_)
    ring
  · refine hasDerivAt_re (((((dU 2 s).mul (dG s)).add (((dU 1 s).mul (d1 s)).const_mul 2)).add ((dU 0 s).mul (d2 s))).congr_deriv ?_)
    ring
  · refine hasDerivAt_re ((((((dU 3 s).mul (dG s)).add (((dU 2 s).mul (d1 s)).const_mul 3)).add (((dU 1 s).mul (d2 s)).const_mul 3)).add
      ((dU 0 s).mul (d3 s))).congr_deriv ?_)
    ring
  · refine (Complex.abs_re_le_norm _).trans ?_
    have a0 := nG s
    have a1 := nA s
    have a2 := nB s
    rw [← nU 0 s, ← nU 1 s, ← nU 2 s, ← nU 3 s, ← nU 4 s]
    have hK : 0 ≤ π * ‖w.k‖ := by have := Real.pi_pos; positivity
    simp only [hG2, hG3, hG4]
    generalize U 0 s = u0
    generalize U 1 s = u1
    generalize U 2 s = u2
    generalize U 3 s = u3
    generalize U 4 s = u4
    generalize G s = g at *
    generalize A s = a at *
    generalize B s = b at *
    generalize π * ‖w.k‖ = K at *
    generalize hx : 2 * r * K = x at *
    have hx0 : 0 ≤ x := by rw [← hx]; positivity
    have aa : ‖a * a‖ ≤ x ^ 2 := by rw [norm_mul, sq]; gcongr
    have ab : ‖a * b‖ ≤ x ^ 2 := by rw [norm_mul, sq]; gcongr
    have bb : ‖b * b‖ ≤ x ^ 2 := by rw [norm_mul, sq]; gcongr
    have aaa : ‖a * a * a‖ ≤ x ^ 3 := by rw [norm_mul, pow_succ]; gcongr
    have aab : ‖a * a * b‖ ≤ x ^ 3 := by rw [norm_mul, pow_succ]; gcongr
    have aaaa : ‖a * a * a * a‖ ≤ x ^ 4 := by rw [norm_mul, pow_succ]; gcongr
    have n3 : ‖(3 : ℂ)‖ = 3 := by simp
    have n4 : ‖(4 : ℂ)‖ = 4 := by simp
    have n6 : ‖(6 : ℂ)‖ = 6 := by simp
    have p2 : ‖a * a + b‖ ≤ x ^ 2 + x := (norm_add_le _ _).trans (add_le_add aa a2)
    have p3 : ‖a * a * a + 3 * (a * b) - a‖ ≤ x ^ 3 + 3 * x ^ 2 + x := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add aaa ?_)) a1)
      rw [norm_mul, n3]
      linarith
    have p4 : ‖a * a * a * a + 6 * (a * a * b) + 3 * (b * b) - 4 * (a * a) - b‖ ≤ x ^ 4 + 6 * x ^ 3 + 3 * x ^ 2 + 4 * x ^ 2 + x := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add aaaa ?_)) ?_)) ?_)) a2)
      · rw [norm_mul, n6]
        linarith
      · rw [norm_mul, n3]
        linarith
      · rw [norm_mul, n4]
        linarith
    have q0 : ‖u4 * g‖ ≤ ‖u4‖ := by rw [norm_mul, a0, mul_one]
    have q1 : ‖4 * (u3 * (g * a))‖ ≤ 4 * (‖u3‖ * x) := by
      rw [norm_mul, norm_mul, norm_mul, a0, one_mul, n4]
      gcongr
    have q2 : ‖6 * (u2 * (g * (a * a + b)))‖ ≤ 6 * (‖u2‖ * (x ^ 2 + x)) := by
      rw [norm_mul, norm_mul, norm_mul, a0, one_mul, n6]
      gcongr
    have q3 : ‖4 * (u1 * (g * (a * a * a + 3 * (a * b) - a)))‖ ≤ 4 * (‖u1‖ * (x ^ 3 + 3 * x ^ 2 + x)) := by
      rw [norm_mul, norm_mul, norm_mul, a0, one_mul, n4]
      gcongr
    have q4 : ‖u0 * (g * (a * a * a * a + 6 * (a * a * b) + 3 * (b * b) - 4 * (a * a) - b))‖ ≤
        ‖u0‖ * (x ^ 4 + 6 * x ^ 3 + 3 * x ^ 2 + 4 * x ^ 2 + x) := by
      rw [norm_mul, norm_mul, a0, one_mul]
      gcongr
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add q0 q1)) q2)) q3)) q4).trans (le_of_eq ?_))
    rw [← hx]
    ring

/-- A turning step of a table: the four derivatives. -/
theorem stepU_chain {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (m : ℝ²) (t₀ φ : ℝ) {σ τ r : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1)
    (hr : 0 ≤ r) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => stepU ws (t₀ + σ * s) (m + r • e (φ + τ * s))) F1 F2 F3 F4 ∧ ∀ s : ℝ, |F4 s| ≤ C.d4 r := by
  have key : ∀ ws : List WaveCoef, ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => stepU ws (t₀ + σ * s) (m + r • e (φ + τ * s))) F1 F2 F3 F4 ∧
      ∀ s : ℝ, |F4 s| ≤ derivSum ws 4 0 (t₀ + σ * s) + 4 * (2 * r) * derivSum ws 3 1 (t₀ + σ * s) +
        6 * ((2 * r) ^ 2 * derivSum ws 2 2 (t₀ + σ * s) + (2 * r) * derivSum ws 2 1 (t₀ + σ * s)) +
        4 * ((2 * r) ^ 3 * derivSum ws 1 3 (t₀ + σ * s) + 3 * (2 * r) ^ 2 * derivSum ws 1 2 (t₀ + σ * s) +
          (2 * r) * derivSum ws 1 1 (t₀ + σ * s)) +
        ((2 * r) ^ 4 * derivSum ws 0 4 (t₀ + σ * s) + 6 * (2 * r) ^ 3 * derivSum ws 0 3 (t₀ + σ * s) +
          7 * (2 * r) ^ 2 * derivSum ws 0 2 (t₀ + σ * s) + (2 * r) * derivSum ws 0 1 (t₀ + σ * s)) := by
    intro ws
    induction ws with
    | nil =>
      refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ⟨fun s => ?_, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0,
        fun s => hasDerivAt_const s 0⟩, fun s => by simp [derivSum]⟩
      simpa [stepU] using hasDerivAt_const s (0 : ℝ)
    | cons w ws ih =>
      obtain ⟨F1, F2, F3, F4, hF, hb⟩ := ih
      obtain ⟨G1, G2, G3, G4, hG, hg⟩ := wave_turn w m t₀ φ hσ hτ hr
      refine ⟨_, _, _, _, by simpa only [stepU, List.map_cons, List.sum_cons] using hG.add hF, fun s => ?_⟩
      refine (abs_add_le _ _).trans ((add_le_add (hg s) (hb s)).trans (le_of_eq ?_))
      simp only [derivSum_eq, List.map_cons, List.sum_cons]
      ring
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := key ws
  refine ⟨F1, F2, F3, F4, hc, fun s => (hb s).trans ?_⟩
  rw [StepConst.d4]
  gcongr
  · exact hF.k40 _
  · exact hF.k31 _
  · exact hF.k22 _
  · exact hF.k21 _
  · exact hF.k13 _
  · exact hF.k12 _
  · exact hF.k11 _
  · exact hF.k04 _
  · exact hF.k03 _
  · exact hF.k02 _
  · exact hF.k01 _

theorem contDiff_E (w : WaveCoef) {n : WithTop ℕ∞} : ContDiff ℝ n w.E := by
  have h1 : ContDiff ℝ n fun z : ℝ² => ((2 * π * inner ℝ w.k z : ℝ) : ℂ) :=
    contDiff_ofReal'.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))
  exact (h1.mul contDiff_const).cexp

theorem contDiff_stepU (ws : List WaveCoef) {n : WithTop ℕ∞} {T : ℝ → ℝ} {Y : ℝ → ℝ²} (hT : ContDiff ℝ n T) (hY : ContDiff ℝ n Y) :
    ContDiff ℝ n fun s : ℝ => stepU ws (T s) (Y s) := by
  induction ws with
  | nil => simpa [stepU] using contDiff_const
  | cons w ws ih =>
    have h1 : ContDiff ℝ n fun s : ℝ => (w.W (e (T s)) * w.E (Y s)).re :=
      Complex.reCLM.contDiff.comp (((contDiff_wt w).comp hT).mul ((contDiff_E w).comp hY))
    simpa only [stepU, List.map_cons, List.sum_cons] using h1.add ih

end TurnH

/-- One step whose direction and midpoint turn with speed 1, in either sense. -/
theorem stepU_turn {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (m : ℝ²) (t₀ φ : ℝ) {σ τ r : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1) (hr : 0 ≤ r) :
    ContDiff ℝ 4 (fun s : ℝ => stepU ws (t₀ + σ * s) (m + r • e (φ + τ * s))) ∧
      ∀ s : ℝ, |iteratedDeriv 4 (fun s : ℝ => stepU ws (t₀ + σ * s) (m + r • e (φ + τ * s))) s| ≤ C.d4 r := by
  constructor
  · have h1 : ContDiff ℝ 4 fun s : ℝ => e (φ + τ * s) := contDiff_e.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have h2 : ContDiff ℝ 4 fun s : ℝ => r • e (φ + τ * s) := h1.const_smul r
    exact TurnH.contDiff_stepU ws (contDiff_const.add (contDiff_const.mul contDiff_id)) (contDiff_const.add h2)
  · obtain ⟨F1, F2, F3, F4, hc, hb⟩ := TurnH.stepU_chain hF m t₀ φ hσ hτ hr
    rw [hc.iteratedDeriv_four]
    exact hb

end

end E99Hoop.Sound
