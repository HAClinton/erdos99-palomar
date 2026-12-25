module

public import E99Hoop.Slim.S04.Tip5Def
public import E99Hoop.Slim.S18.Quart

@[expose] public section

/-!
# The fourth derivative of a turning step changes slowly with the step

A step with the direction `β + t` and the midpoint `O + rot t z`:

* `W4`, `S4`: its fourth derivative in `t`, written out; `step_chain`: that it is;
* `wave_lip`, `norm_dP`, `step_lip`: the derivative of `S4` along the segment from `(β, z)` to `(β + β', z + z')` and its size;
* `step_diff`: `|S4(β, z) - S4(β', z')| ≤ |β - β'|·qB + 2‖z - z'‖·qZ`;
* **`side_chain`, `side_diff`**: the same for a side (`Near`).
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04.Tip5

noncomputable section

namespace Step_

/- ### Rotations -/

theorem J_rot (t : ℝ) (z : ℝ²) : J (rot t z) = rot t (J z) := by simp only [rot, J_add, J_smul]

theorem rot_hd (z : ℝ²) (t : ℝ) : HasDerivAt (fun s : ℝ => rot s z) (J (rot t z)) t := by
  have h : HasDerivAt (fun s : ℝ => Real.cos s • z + Real.sin s • J z) (-Real.sin t • z + Real.cos t • J z) t :=
    ((Real.hasDerivAt_cos t).smul_const z).add ((Real.hasDerivAt_sin t).smul_const (J z))
  refine HasDerivAt.congr_deriv (f := fun s : ℝ => rot s z) h ?_
  simp only [rot, J_add, J_smul, J_J]
  module

theorem Jrot_hd (z : ℝ²) (t : ℝ) : HasDerivAt (fun s : ℝ => J (rot s z)) (-rot t z) t := by
  have e1 : (fun s : ℝ => J (rot s z)) = fun s : ℝ => rot s (J z) := funext fun s => J_rot s z
  rw [e1]
  refine (rot_hd (J z) t).congr_deriv ?_
  rw [← J_rot, J_J]

/-- The midpoint of a turning step. -/
theorem chain_mid (O z : ℝ²) : TurnH.Chain4 (fun s : ℝ => O + rot s z) (fun s : ℝ => J (rot s z)) (fun s : ℝ => -rot s z) (fun s : ℝ => -J (rot s z))
    (fun s : ℝ => rot s z) :=
  ⟨fun s => (rot_hd z s).const_add O, fun s => Jrot_hd z s, fun s => (rot_hd z s).neg, fun s => (Jrot_hd z s).neg.congr_deriv (neg_neg _)⟩

/- ### One wave -/

/-- The fourth derivative of `U·G`: `u_j` the derivatives of `U`, `g` the value of `G = exp`, `a`, `b` the first two derivatives of the exponent
(the third is `-a`, the fourth `-b`). -/
def P4 (u0 u1 u2 u3 u4 g a b : ℂ) : ℂ :=
  u4 * g + 4 * (u3 * (g * a)) + 6 * (u2 * (g * (a * a + b))) + 4 * (u1 * (g * (a * a * a + 3 * (a * b) - a))) +
    u0 * (g * (a * a * a * a + 6 * (a * a * b) + 3 * (b * b) - 4 * (a * a) - b))

/-- The derivative of `P4` along a line: `β'` the speed of the direction, `c'` the logarithmic derivative of `g`, `a'`, `b'` those of `a`, `b`. -/
def dP (β' u0 u1 u2 u3 u4 u5 g a b c' a' b' : ℂ) : ℂ :=
  β' * P4 u1 u2 u3 u4 u5 g a b +
    (u4 * (g * c') + 4 * (u3 * (g * (c' * a + a'))) + 6 * (u2 * (g * (c' * (a * a + b) + (a' * a + a * a' + b')))) +
      4 * (u1 * (g * (c' * (a * a * a + 3 * (a * b) - a) + (a' * a * a + a * a' * a + a * a * a' + 3 * (a' * b + a * b') - a')))) +
      u0 * (g * (c' * (a * a * a * a + 6 * (a * a * b) + 3 * (b * b) - 4 * (a * a) - b) +
        (4 * (a * a * a * a') + 6 * ((a' * a + a * a') * b + a * a * b') + 3 * (b' * b + b * b') - 4 * (a' * a + a * a') - b'))))

/-- The fourth derivative of one wave of a step. -/
def W4 (w : WaveCoef) (O : ℝ²) (β : ℝ) (z : ℝ²) (t : ℝ) : ℂ :=
  P4 (iteratedDeriv 0 (wt w) (t + β)) (iteratedDeriv 1 (wt w) (t + β)) (iteratedDeriv 2 (wt w) (t + β)) (iteratedDeriv 3 (wt w) (t + β))
    (iteratedDeriv 4 (wt w) (t + β)) (w.E (O + rot t z)) (TurnH.D w.k (J (rot t z))) (TurnH.D w.k (-rot t z))

/-- The fourth derivative of a step. -/
def S4 (ws : List WaveCoef) (O : ℝ²) (β : ℝ) (z : ℝ²) (t : ℝ) : ℝ := (ws.map fun w : WaveCoef => (W4 w O β z t).re).sum

theorem wave_chain (w : WaveCoef) (O : ℝ²) (β : ℝ) (z : ℝ²) :
    ∃ F1 F2 F3 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => (w.W (e (s + β)) * w.E (O + rot s z)).re) F1 F2 F3 (fun s : ℝ => (W4 w O β z s).re) := by
  have k : ∀ (j : ℕ) (s : ℝ), HasDerivAt (fun x : ℝ => iteratedDeriv j (wt w) (x + β)) (iteratedDeriv (j + 1) (wt w) (s + β)) s :=
    fun j s => (hasDerivAt_wt w j (s + β)).comp_add_const s β
  have hU : TurnH.Chain4 (fun s : ℝ => iteratedDeriv 0 (wt w) (s + β)) (fun s : ℝ => iteratedDeriv 1 (wt w) (s + β))
      (fun s : ℝ => iteratedDeriv 2 (wt w) (s + β)) (fun s : ℝ => iteratedDeriv 3 (wt w) (s + β)) (fun s : ℝ => iteratedDeriv 4 (wt w) (s + β)) :=
    ⟨k 0, k 1, k 2, k 3⟩
  have h := (S18.chain4_re (S18.chain4_mul hU (S18.chain4_E w (chain_mid O z)))).congr (H := fun s : ℝ => (w.W (e (s + β)) * w.E (O + rot s z)).re)
    fun s => by
      rw [iteratedDeriv_zero]
      rfl
  refine ⟨_, _, _, h.d1, h.d2, h.d3, fun s => (h.d4 s).congr_deriv (congrArg Complex.re ?_)⟩
  simp only [W4, P4, TurnH.D_neg]
  ring

theorem step_chain (ws : List WaveCoef) (O : ℝ²) (β : ℝ) (z : ℝ²) :
    ∃ F1 F2 F3 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (s + β) (O + rot s z)) F1 F2 F3 (S4 ws O β z) := by
  induction ws with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun s => ?_, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0, fun s => ?_⟩
    · simpa [stepU] using hasDerivAt_const s (0 : ℝ)
    · simpa [S4] using hasDerivAt_const s (0 : ℝ)
  | cons w ws ih =>
    obtain ⟨F1, F2, F3, hF⟩ := ih
    obtain ⟨G1, G2, G3, hG⟩ := wave_chain w O β z
    have h := hG.add hF
    refine ⟨_, _, _, fun s => ?_, h.d2, h.d3, fun s => ?_⟩
    · simpa only [stepU, List.map_cons, List.sum_cons] using h.d1 s
    · simpa only [S4, List.map_cons, List.sum_cons] using h.d4 s

/- ### Along a segment of steps -/

theorem lin_hd (v v' : ℝ²) (l : ℝ) : HasDerivAt (fun x : ℝ => v + x • v') v' l :=
  (((hasDerivAt_id' l).smul_const v').const_add v).congr_deriv (one_smul ℝ v')

theorem P4_hd {U0 U1 U2 U3 U4 G A B : ℝ → ℂ} {β' u5 c' a' b' : ℂ} {l : ℝ} (h0 : HasDerivAt U0 (β' * U1 l) l) (h1 : HasDerivAt U1 (β' * U2 l) l)
    (h2 : HasDerivAt U2 (β' * U3 l) l) (h3 : HasDerivAt U3 (β' * U4 l) l) (h4 : HasDerivAt U4 (β' * u5) l) (hG : HasDerivAt G (G l * c') l)
    (hA : HasDerivAt A a' l) (hB : HasDerivAt B b' l) :
    HasDerivAt (fun x : ℝ => P4 (U0 x) (U1 x) (U2 x) (U3 x) (U4 x) (G x) (A x) (B x))
      (dP β' (U0 l) (U1 l) (U2 l) (U3 l) (U4 l) u5 (G l) (A l) (B l) c' a' b') l := by
  have aa := hA.mul hA
  have ab := hA.mul hB
  have t4 := h4.mul hG
  have t3 := (h3.mul (hG.mul hA)).const_mul 4
  have t2 := (h2.mul (hG.mul (aa.add hB))).const_mul 6
  have t1 := (h1.mul (hG.mul (((aa.mul hA).add (ab.const_mul 3)).sub hA))).const_mul 4
  have t0 := h0.mul (hG.mul (((((aa.mul hA).mul hA).add ((aa.mul hB).const_mul 6)).add ((hB.mul hB).const_mul 3)).sub (aa.const_mul 4) |>.sub hB))
  refine HasDerivAt.congr_deriv (f := fun x : ℝ => P4 (U0 x) (U1 x) (U2 x) (U3 x) (U4 x) (G x) (A x) (B x)) ((((t4.add t3).add t2).add t1).add t0) ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, dP, P4]
  ring

/-- One wave along a segment of steps. -/
theorem wave_lip (w : WaveCoef) (O : ℝ²) (t β β' : ℝ) (z z' : ℝ²) (l : ℝ) :
    HasDerivAt (fun x : ℝ => W4 w O (β + β' * x) (z + x • z') t)
      (dP (β' : ℂ) (iteratedDeriv 0 (wt w) (t + (β + β' * l))) (iteratedDeriv 1 (wt w) (t + (β + β' * l))) (iteratedDeriv 2 (wt w) (t + (β + β' * l)))
        (iteratedDeriv 3 (wt w) (t + (β + β' * l))) (iteratedDeriv 4 (wt w) (t + (β + β' * l))) (iteratedDeriv 5 (wt w) (t + (β + β' * l)))
        (w.E (O + rot t (z + l • z'))) (TurnH.D w.k (J (rot t (z + l • z')))) (TurnH.D w.k (-rot t (z + l • z')))
        (TurnH.D w.k (rot t z')) (TurnH.D w.k (J (rot t z'))) (TurnH.D w.k (-rot t z'))) l := by
  have k : ∀ j : ℕ, HasDerivAt (fun x : ℝ => iteratedDeriv j (wt w) (t + (β + β' * x))) ((β' : ℂ) * iteratedDeriv (j + 1) (wt w) (t + (β + β' * l))) l := by
    intro j
    have a : HasDerivAt (fun x : ℝ => t + (β + β' * x)) β' l := (TurnH.hasDerivAt_lin β β' l).const_add t
    have h := (hasDerivAt_wt w j (t + (β + β' * l))).scomp l a
    exact h.congr_deriv Complex.real_smul
  have r : ∀ x : ℝ, rot t (z + x • z') = rot t z + x • rot t z' := fun x => by rw [rot_add, rot_smul]
  have g1 : HasDerivAt (fun x : ℝ => O + rot t (z + x • z')) (rot t z') l := by
    simp only [r]
    exact (lin_hd (rot t z) (rot t z') l).const_add O
  have g2 : HasDerivAt (fun x : ℝ => J (rot t (z + x • z'))) (J (rot t z')) l := by
    simp only [r, J_add, J_smul]
    exact lin_hd _ _ l
  have g3 : HasDerivAt (fun x : ℝ => -rot t (z + x • z')) (-rot t z') l := by
    simp only [r]
    exact (lin_hd (rot t z) (rot t z') l).neg
  have hG : HasDerivAt (fun x : ℝ => w.E (O + rot t (z + x • z'))) (w.E (O + rot t (z + l • z')) * TurnH.D w.k (rot t z')) l :=
    (TurnH.hasDerivAt_D w.k g1).cexp
  exact P4_hd (k 0) (k 1) (k 2) (k 3) (k 4) hG (TurnH.hasDerivAt_D w.k g2) (TurnH.hasDerivAt_D w.k g3)

/-- The size of `dP`. -/
theorem norm_dP {β' u0 u1 u2 u3 u4 u5 g a b c' a' b' : ℂ} {T x y : ℝ} (hβ : ‖β'‖ ≤ T) (hg : ‖g‖ ≤ 1) (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ x) (hc : ‖c'‖ ≤ y)
    (ha' : ‖a'‖ ≤ y) (hb' : ‖b'‖ ≤ y) :
    ‖dP β' u0 u1 u2 u3 u4 u5 g a b c' a' b'‖ ≤
      T * (‖u5‖ + 4 * (‖u4‖ * x) + 6 * (‖u3‖ * (x ^ 2 + x)) + 4 * (‖u2‖ * (x ^ 3 + 3 * x ^ 2 + x)) + ‖u1‖ * (x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 + x)) +
        y * (‖u4‖ + 4 * (‖u3‖ * (1 + x)) + 6 * (‖u2‖ * (1 + 3 * x + x ^ 2)) + 4 * (‖u1‖ * (1 + 7 * x + 6 * x ^ 2 + x ^ 3)) +
          ‖u0‖ * (1 + 15 * x + 25 * x ^ 2 + 10 * x ^ 3 + x ^ 4)) := by
  have mm : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x * y‖ ≤ p * q := fun hx hy => by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have pp : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x + y‖ ≤ p + q := fun hx hy => (norm_add_le _ _).trans (add_le_add hx hy)
  have ss : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x - y‖ ≤ p + q := fun hx hy => (norm_sub_le _ _).trans (add_le_add hx hy)
  have n3 : ‖(3 : ℂ)‖ ≤ 3 := by simp
  have n4 : ‖(4 : ℂ)‖ ≤ 4 := by simp
  have n6 : ‖(6 : ℂ)‖ ≤ 6 := by simp
  have r : ∀ v : ℂ, ‖v‖ ≤ ‖v‖ := fun _ => le_rfl
  have aa := mm ha ha
  have q2 := pp aa hb
  have q3 := ss (pp (mm aa ha) (mm n3 (mm ha hb))) ha
  have q4 := ss (ss (pp (pp (mm (mm aa ha) ha) (mm n6 (mm aa hb))) (mm n3 (mm hb hb))) (mm n4 aa)) hb
  have da := pp (mm ha' ha) (mm ha ha')
  have d2 := pp da hb'
  have d3 := ss (pp (pp (pp (mm (mm ha' ha) ha) (mm (mm ha ha') ha)) (mm aa ha')) (mm n3 (pp (mm ha' hb) (mm ha hb')))) ha'
  have d4 := ss (ss (pp (pp (mm n4 (mm (mm aa ha) ha')) (mm n6 (pp (mm da hb) (mm aa hb')))) (mm n3 (pp (mm hb' hb) (mm hb hb')))) (mm n4 da)) hb'
  have z1 : ‖P4 u1 u2 u3 u4 u5 g a b‖ ≤ _ :=
    pp (pp (pp (pp (mm (r u5) hg) (mm n4 (mm (r u4) (mm hg ha)))) (mm n6 (mm (r u3) (mm hg q2)))) (mm n4 (mm (r u2) (mm hg q3)))) (mm (r u1) (mm hg q4))
  have z2 := pp (pp (pp (pp (mm (r u4) (mm hg hc)) (mm n4 (mm (r u3) (mm hg (pp (mm hc ha) ha'))))) (mm n6 (mm (r u2) (mm hg (pp (mm hc q2) d2)))))
    (mm n4 (mm (r u1) (mm hg (pp (mm hc q3) d3))))) (mm (r u0) (mm hg (pp (mm hc q4) d4)))
  refine (pp (mm hβ z1) z2).trans (le_of_eq ?_)
  ring

/-- `T·qB + Y·qZ` with the sums over the waves in the place of the constants. -/
def qT (N : ℕ → ℕ → ℝ) (T Y Z : ℝ) : ℝ :=
  T * (N 5 0 + 4 * (Z * N 4 1) + 6 * (Z ^ 2 * N 3 2 + Z * N 3 1) + 4 * (Z ^ 3 * N 2 3 + 3 * Z ^ 2 * N 2 2 + Z * N 2 1) +
      (Z ^ 4 * N 1 4 + 6 * Z ^ 3 * N 1 3 + 7 * Z ^ 2 * N 1 2 + Z * N 1 1)) +
    Y * (N 4 1 + 4 * (N 3 1 + Z * N 3 2) + 6 * (N 2 1 + 3 * Z * N 2 2 + Z ^ 2 * N 2 3) + 4 * (N 1 1 + 7 * Z * N 1 2 + 6 * Z ^ 2 * N 1 3 + Z ^ 3 * N 1 4) +
      (N 0 1 + 15 * Z * N 0 2 + 25 * Z ^ 2 * N 0 3 + 10 * Z ^ 3 * N 0 4 + Z ^ 4 * N 0 5))

/-- A table along a segment of steps. -/
theorem step_lip (ws : List WaveCoef) (O : ℝ²) (t β β' : ℝ) (z z' : ℝ²) (l : ℝ) {T Y Z : ℝ} (hT : |β'| ≤ T) (hY : 2 * ‖z'‖ ≤ Y) (hZ : 2 * ‖z + l • z'‖ ≤ Z) :
    ∃ f' : ℝ, HasDerivAt (fun x : ℝ => S4 ws O (β + β' * x) (z + x • z') t) f' l ∧ |f'| ≤ qT (fun j i : ℕ => derivSum ws j i (t + (β + β' * l))) T Y Z := by
  induction ws with
  | nil => exact ⟨0, by simpa [S4] using hasDerivAt_const l (0 : ℝ), by simp [qT, derivSum]⟩
  | cons w ws ih =>
    obtain ⟨f', h1, h2⟩ := ih
    have k := hasDerivAt_re (wave_lip w O t β β' z z' l)
    have ef : (fun x : ℝ => S4 (w :: ws) O (β + β' * x) (z + x • z') t) =
        (fun x : ℝ => (W4 w O (β + β' * x) (z + x • z') t).re) + fun x : ℝ => S4 ws O (β + β' * x) (z + x • z') t :=
      funext fun x => by simp only [S4, List.map_cons, List.sum_cons, Pi.add_apply]
    rw [ef]
    refine ⟨_, k.add h1, ?_⟩
    have hK : 0 ≤ π * ‖w.k‖ := mul_nonneg Real.pi_pos.le (norm_nonneg _)
    have d : ∀ {v v₀ : ℝ²} {X : ℝ}, ‖v‖ = ‖v₀‖ → 2 * ‖v₀‖ ≤ X → ‖TurnH.D w.k v‖ ≤ π * ‖w.k‖ * X := fun {v v₀ X} e h => by
      refine (TurnH.norm_D_le _ _).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hK))
      rw [e]
      ring
    have n1 : ∀ v : ℝ², ‖J (rot t v)‖ = ‖v‖ := fun v => by rw [norm_J, norm_rot]
    have n2 : ∀ v : ℝ², ‖-rot t v‖ = ‖v‖ := fun v => by rw [norm_neg, norm_rot]
    have hβ : ‖(β' : ℂ)‖ ≤ T := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have q := (Complex.abs_re_le_norm _).trans (norm_dP (u0 := iteratedDeriv 0 (wt w) (t + (β + β' * l))) (u1 := iteratedDeriv 1 (wt w) (t + (β + β' * l)))
      (u2 := iteratedDeriv 2 (wt w) (t + (β + β' * l))) (u3 := iteratedDeriv 3 (wt w) (t + (β + β' * l)))
      (u4 := iteratedDeriv 4 (wt w) (t + (β + β' * l))) (u5 := iteratedDeriv 5 (wt w) (t + (β + β' * l))) hβ (w.norm_E (O + rot t (z + l • z'))).le
      (d (n1 (z + l • z')) hZ) (d (n2 (z + l • z')) hZ) (d (norm_rot t z') hY) (d (n1 z') hY) (d (n2 z') hY))
    refine (abs_add_le _ _).trans ((add_le_add q h2).trans (le_of_eq ?_))
    simp only [qT, derivSum_eq, List.map_cons, List.sum_cons]
    ring

/-- **Two steps.** -/
theorem step_diff {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (hF : FourBounds ws C) (h5 : FiveBounds ws C5) (O : ℝ²) (t β β₀ : ℝ) (z z₀ : ℝ²)
    {T Y Z : ℝ} (hT : |β - β₀| ≤ T) (hY : 2 * ‖z - z₀‖ ≤ Y) (hZ : 2 * ‖z‖ ≤ Z) (hZ₀ : 2 * ‖z₀‖ ≤ Z) :
    |S4 ws O β z t - S4 ws O β₀ z₀ t| ≤ T * qB C C5 Z + Y * qZ C C5 Z := by
  have T0 : 0 ≤ T := (abs_nonneg _).trans hT
  have Y0 : 0 ≤ Y := (mul_nonneg zero_le_two (norm_nonneg _)).trans hY
  have Z0 : 0 ≤ Z := (mul_nonneg zero_le_two (norm_nonneg _)).trans hZ
  have key : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∃ f' : ℝ, HasDerivAt (fun x : ℝ => S4 ws O (β₀ + (β - β₀) * x) (z₀ + x • (z - z₀)) t) f' l ∧
      |f'| ≤ T * qB C C5 Z + Y * qZ C C5 Z := by
    intro l hl
    have hz : 2 * ‖z₀ + l • (z - z₀)‖ ≤ Z := by
      have e1 : z₀ + l • (z - z₀) = (1 - l) • z₀ + l • z := by module
      have l0 := hl.1
      have l1 : 0 ≤ 1 - l := by linarith only [hl.2]
      have h1 := norm_add_le ((1 - l) • z₀) (l • z)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg l0, abs_of_nonneg l1] at h1
      rw [e1]
      have h2 := mul_le_mul_of_nonneg_left hZ₀ l1
      have h3 := mul_le_mul_of_nonneg_left hZ l0
      linarith only [h1, h2, h3]
    obtain ⟨f', h1, h2⟩ := step_lip ws O t β₀ (β - β₀) z₀ (z - z₀) l hT hY hz
    refine ⟨f', h1, h2.trans ?_⟩
    have c50 := h5.k50 (t + (β₀ + (β - β₀) * l))
    have c41 := h5.k41 (t + (β₀ + (β - β₀) * l))
    have c32 := h5.k32 (t + (β₀ + (β - β₀) * l))
    have c23 := h5.k23 (t + (β₀ + (β - β₀) * l))
    have c14 := h5.k14 (t + (β₀ + (β - β₀) * l))
    have c05 := h5.k05 (t + (β₀ + (β - β₀) * l))
    have c31 := hF.k31 (t + (β₀ + (β - β₀) * l))
    have c22 := hF.k22 (t + (β₀ + (β - β₀) * l))
    have c21 := hF.k21 (t + (β₀ + (β - β₀) * l))
    have c13 := hF.k13 (t + (β₀ + (β - β₀) * l))
    have c12 := hF.k12 (t + (β₀ + (β - β₀) * l))
    have c11 := hF.k11 (t + (β₀ + (β - β₀) * l))
    have c04 := hF.k04 (t + (β₀ + (β - β₀) * l))
    have c03 := hF.k03 (t + (β₀ + (β - β₀) * l))
    have c02 := hF.k02 (t + (β₀ + (β - β₀) * l))
    have c01 := hF.k01 (t + (β₀ + (β - β₀) * l))
    simp only [qT, qB, qZ]
    gcongr
  choose! f' h1 h2 using key
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun x : ℝ => S4 ws O (β₀ + (β - β₀) * x) (z₀ + x • (z - z₀)) t) (f' := f')
    (fun x hx => (h1 x hx).hasDerivWithinAt) fun x hx => by
      rw [Real.norm_eq_abs]
      exact h2 x ⟨hx.1, hx.2.le⟩
  rw [Real.norm_eq_abs] at h
  have e1 : β₀ + (β - β₀) * 1 = β := by ring
  have e2 : z₀ + (1 : ℝ) • (z - z₀) = z := by module
  have e3 : β₀ + (β - β₀) * 0 = β₀ := by ring
  have e4 : z₀ + (0 : ℝ) • (z - z₀) = z₀ := by module
  simp only [e1, e2, e3, e4] at h
  exact h

/- ### A side -/

/-- The fourth derivative of a side in the turn. -/
def D4 (ws : List WaveCoef) (O m : ℝ²) (δ B t : ℝ) : ℝ :=
  1 / 2 * (S4 ws O (δ + B) (m - (1 / 2 : ℝ) • e (δ - B)) t + S4 ws O (δ + B) (m + (1 / 2 : ℝ) • e (δ - B)) t +
    S4 ws O (δ - B) (m - (1 / 2 : ℝ) • e (δ + B)) t + S4 ws O (δ - B) (m + (1 / 2 : ℝ) • e (δ + B)) t)

theorem side_chain (ws : List WaveCoef) (O m : ℝ²) (δ B : ℝ) :
    ∃ F1 F2 F3 : ℝ → ℝ, TurnH.Chain4 (sideT ws O m δ B) F1 F2 F3 (D4 ws O m δ B) := by
  obtain ⟨a1, a2, a3, ha⟩ := step_chain ws O (δ + B) (m - (1 / 2 : ℝ) • e (δ - B))
  obtain ⟨b1, b2, b3, hb⟩ := step_chain ws O (δ + B) (m + (1 / 2 : ℝ) • e (δ - B))
  obtain ⟨c1, c2, c3, hc⟩ := step_chain ws O (δ - B) (m - (1 / 2 : ℝ) • e (δ + B))
  obtain ⟨d1, d2, d3, hd⟩ := step_chain ws O (δ - B) (m + (1 / 2 : ℝ) • e (δ + B))
  refine ⟨_, _, _, (((((ha.add hb).add hc).add hd).const_mul (1 / 2)).congr fun s => ?_)⟩
  have m1 : ∀ x : ℝ, O + rot s (m - (1 / 2 : ℝ) • e x) = O + rot s m - (1 / 2 : ℝ) • e (s + x) := fun x => by
    rw [rot_sub, rot_smul, rot_e, add_comm x s, add_sub_assoc]
  have m2 : ∀ x : ℝ, O + rot s (m + (1 / 2 : ℝ) • e x) = O + rot s m + (1 / 2 : ℝ) • e (s + x) := fun x => by
    rw [rot_add, rot_smul, rot_e, add_comm x s, add_assoc]
  simp only [m1, m2, sideT, sideVal, add_sub_assoc, add_assoc]
  ring

theorem norm_e_sub_le (α β : ℝ) : ‖e α - e β‖ ≤ |α - β| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sub_sq_real, norm_e, norm_e, inner_e_e]
  have := Real.one_sub_sq_div_two_le_cos (x := α - β)
  linarith

/-- **Two sides near each other.** -/
theorem side_diff {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (hF : FourBounds ws C) (h5 : FiveBounds ws C5) (O : ℝ²) (t : ℝ)
    {Z₁ Z₂ δ B δ' B' u w : ℝ} {m m' : ℝ²} (h : Near Z₁ Z₂ m δ B m' δ' B' u w) :
    |D4 ws O m δ B t - D4 ws O m' δ' B' t| ≤ u * (qB C C5 Z₁ + qB C C5 Z₂) + w * (qZ C C5 Z₁ + qZ C C5 Z₂) := by
  obtain ⟨hu, hw, hr⟩ := h
  have x1 := abs_le.1 (le_refl |δ - δ'|)
  have x2 := abs_le.1 (le_refl |B - B'|)
  have p1 : |(δ + B) - (δ' + B')| ≤ u := abs_le.2 ⟨by linarith only [x1.1, x2.1, hu], by linarith only [x1.2, x2.2, hu]⟩
  have p2 : |(δ - B) - (δ' - B')| ≤ u := abs_le.2 ⟨by linarith only [x1.1, x2.2, hu], by linarith only [x1.2, x2.1, hu]⟩
  have s1 : ∀ x y : ℝ, |x - y| ≤ u → 2 * ‖(m - (1 / 2 : ℝ) • e x) - (m' - (1 / 2 : ℝ) • e y)‖ ≤ w := by
    intro x y hxy
    have e1 : (m - (1 / 2 : ℝ) • e x) - (m' - (1 / 2 : ℝ) • e y) = (m - m') - (1 / 2 : ℝ) • (e x - e y) := by module
    have k := norm_sub_le (m - m') ((1 / 2 : ℝ) • (e x - e y))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at k
    rw [e1]
    linarith only [k, norm_e_sub_le x y, hxy, hw]
  have s2 : ∀ x y : ℝ, |x - y| ≤ u → 2 * ‖(m + (1 / 2 : ℝ) • e x) - (m' + (1 / 2 : ℝ) • e y)‖ ≤ w := by
    intro x y hxy
    have e1 : (m + (1 / 2 : ℝ) • e x) - (m' + (1 / 2 : ℝ) • e y) = (m - m') + (1 / 2 : ℝ) • (e x - e y) := by module
    have k := norm_add_le (m - m') ((1 / 2 : ℝ) • (e x - e y))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at k
    rw [e1]
    linarith only [k, norm_e_sub_le x y, hxy, hw]
  have key : ∀ P Q : ℝ, Rad m δ B P Q → Rad m' δ' B' P Q →
      |D4 ws O m δ B t - D4 ws O m' δ' B' t| ≤ u * (qB C C5 P + qB C C5 Q) + w * (qZ C C5 P + qZ C C5 Q) := by
    intro P Q ⟨r1, r2, r3, r4⟩ ⟨r1', r2', r3', r4'⟩
    have a1 := abs_le.1 (step_diff hF h5 O t _ _ _ _ p1 (s1 _ _ p2) r1 r1')
    have a2 := abs_le.1 (step_diff hF h5 O t _ _ _ _ p1 (s2 _ _ p2) r2 r2')
    have a3 := abs_le.1 (step_diff hF h5 O t _ _ _ _ p2 (s1 _ _ p1) r3 r3')
    have a4 := abs_le.1 (step_diff hF h5 O t _ _ _ _ p2 (s2 _ _ p1) r4 r4')
    rw [D4, D4]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [a1.1, a2.1, a3.1, a4.1]
    · linarith only [a1.2, a2.2, a3.2, a4.2]
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key _ _ h1 h2
  · refine (key _ _ h1 h2).trans (le_of_eq ?_)
    ring

end Step_

end

end E99Hoop.Slim.S04.Tip5
