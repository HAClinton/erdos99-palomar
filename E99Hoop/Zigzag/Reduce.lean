module

public import E99Hoop.Zigzag.Supply
public import E99Hoop.Zigzag.ReduceCone

@[expose] public section

/-!
# Lemma 6.4 from the wall built of two windows (Lean push HZIG, helper C)

**`sawtoothWall_of : 0 < b → ZigzagWall' → PriceBounds b → SawtoothWall`.**

* `isWindow_near`: a window at the tilt `t` is a window at every tilt within `η/ℓ` of `t`, with `2η` in place of `η`.
* `at_index`: at almost all indices, any two windows whose normals add up to the vertical cost at least the floor `W`, less the error of `ZigzagWall'`.
* `one_term`: the bound for the single normal `e_y`. A window with a normal near `e_y` is paired with one for a direction at 60° on the other side, with a small weight.
* `two_term`: the bound for two independent normals: normals near them have nearly the same weights (Cramer).
* The bound of the weights: `one_term` bounds `W` by an absolute constant `C'`, so two terms that cost less than `W` have weights `≤ 2C'/b`.
-/

open scoped EuclideanGeometry Topology
open Real Filter

namespace E99Hoop

namespace Zigzag

noncomputable section

namespace Rd

variable {S : Para}

/-- A window at the tilt `t` is a window at every tilt near `t`, with twice the `η`. -/
theorem isWindow_near {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {φ ℓ h η t τ : ℝ} (H : IsWindow Y 𝒯 φ ℓ h η t) (hη : 0 ≤ η) (hh : 0 ≤ h) (hℓ : 0 < ℓ)
    (hτ : |τ - t| ≤ η / ℓ) : IsWindow Y 𝒯 φ ℓ h (2 * η) τ := by
  have h1 : 2 * η / ℓ = η / ℓ + η / ℓ := by ring
  have h2 : 0 ≤ η / ℓ := by positivity
  have h3 : η * h * ℓ ^ 2 ≤ 2 * η * h * ℓ ^ 2 := by
    have : 0 ≤ η * h * ℓ ^ 2 := by positivity
    linarith
  refine ⟨H.sep, H.del, H.clean, ?_, ?_⟩
  · obtain ⟨θ, o, h4, h5⟩ := H.up
    exact ⟨θ, o, by linarith, h5.mono subset_rfl (by linarith) h3⟩
  · obtain ⟨θ, o, h4, h5⟩ := H.low
    refine ⟨θ, o, ?_, h5.mono subset_rfl (by linarith) h3⟩
    have h6 := tiltDist_triangle θ t τ
    have h7 := tiltDist_le_abs t τ
    rw [abs_sub_comm] at h7
    linarith

/-- What `ZigzagWall'` gives for one bound `M` of the weights and one accuracy `η`. -/
def TwoWindows (M C τ₀ η L₀ r : ℝ) : Prop :=
  ∀ (τ h : ℝ) (Y Y' : Finset ℝ²) (𝒯 𝒯' : Finset (Finset ℝ²)) (φ φ' ℓ ℓ' lam lam' : ℝ), |τ - τ₀| ≤ r → 0 < h → h ≤ η →
      1 ≤ ℓ → 1 ≤ ℓ' → L₀ ≤ h * ℓ → L₀ ≤ h * ℓ' → IsWindow Y 𝒯 φ ℓ h η τ → IsWindow Y' 𝒯' φ' ℓ' h η τ →
      0 ≤ lam → 0 ≤ lam' → lam + lam' ≤ M → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * (windowEx 𝒯 φ ℓ h / ℓ) + lam' * (windowEx 𝒯' φ' ℓ' h / ℓ') + C * √η

/-- Two windows at the index `n` whose normals add up to the vertical, with weights of sum at most `M`, cost at least `W - K`. -/
def Core (S : Para) (M K W : ℝ) : Prop :=
  ∀ᶠ n in (S.𝒰 : Filter ℕ), ∀ α α' c c' lam lam' : ℝ, S.Win n α c → S.Win n α' c' → 0 ≤ lam → 0 ≤ lam' → lam + lam' ≤ M →
    lam • e (α + π / 2) + lam' • e (α' + π / 2) = e (π / 2) → W ≤ lam * c + lam' * c' + K

theorem at_index {τ₀ η₁ L₀ r M C W : ℝ} (hr : 0 < r) (hS : S.Ok τ₀ η₁ L₀ (r / 2)) (hz : TwoWindows M C τ₀ (2 * S.η) L₀ r) (hW : S.Floor W) :
    Core S M (C * √(2 * S.η)) W := by
  have hη := hS.η_pos
  filter_upwards [hW, hS.tilt, hS.H_top.eventually_ge_atTop (max 1 (2 * S.B / r))] with n ⟨τ, h1, h2⟩ h3 h4
  have hH1 : 1 ≤ S.H n := (le_max_left _ _).trans h4
  have hH : 0 < S.H n := by linarith
  have h5 : S.B / S.H n ≤ r / 2 := by
    have h6 := (le_max_right _ _).trans h4
    rw [div_le_iff₀ hr] at h6
    rw [div_le_iff₀ hH]
    linarith
  have h7 : |τ - τ₀| ≤ r := by
    have h8 := abs_sub_le τ (S.t n) τ₀
    linarith
  have key : ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ * (1 + S.B) ≤ S.η * S.H n → |τ - S.t n| ≤ S.η / ℓ := by
    intro ℓ hℓ h9
    refine h1.trans ?_
    rw [div_le_div_iff₀ hH (by linarith)]
    nlinarith
  rintro α α' c c' lam lam' ⟨Y, 𝒯, ℓ, a1, a2, a3, a4, a5⟩ ⟨Y', 𝒯', ℓ', b1, b2, b3, b4, b5⟩ hl hl' hM hs
  have hℓ : 0 < ℓ := by linarith
  have hℓ' : 0 < ℓ' := by linarith
  have h10 := hz τ S.h Y Y' 𝒯 𝒯' α α' ℓ ℓ' lam lam' h7 hS.h_pos (by linarith [hS.h_le]) a1 b1 (hS.L_ge.trans a2) (hS.L_ge.trans b2)
    (isWindow_near a4 hη.le hS.h_pos.le hℓ (key ℓ a1 a3)) (isWindow_near b4 hη.le hS.h_pos.le hℓ' (key ℓ' b1 b3)) hl hl' hM hs
  have h11 : windowEx 𝒯 α ℓ S.h / ℓ ≤ c := (div_le_iff₀ hℓ).2 a5
  have h12 : windowEx 𝒯' α' ℓ' S.h / ℓ' ≤ c' := (div_le_iff₀ hℓ').2 b5
  have h13 := mul_le_mul_of_nonneg_left h11 hl
  have h14 := mul_le_mul_of_nonneg_left h12 hl'
  linarith

theorem abs_coord_le (v w : ℝ²) : |v 0 - w 0| ≤ dist v w ∧ |v 1 - w 1| ≤ dist v w := by
  have h := dist_sq_eq v w
  constructor <;> refine abs_le_of_sq_le_sq ?_ dist_nonneg
  · nlinarith [sq_nonneg (v 1 - w 1)]
  · nlinarith [sq_nonneg (v 0 - w 0)]

/-- **One term**: the price of the normal `e_y` is at least the floor. `c₂` bounds the prices of the two directions at 60° from `e_y`. -/
theorem one_term {K W c₁ c₂ : ℝ} (hcore : Core S 3 K W) (h1 : S.Supplied (e (π / 2)) c₁) (h2 : S.Supplied (e (π / 2 + π / 3)) c₂)
    (h3 : S.Supplied (e (π / 2 - π / 3)) c₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) : W ≤ c₁ + K := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 10) (δ / (10 * (c₁ + c₂ + 1))) := ⟨_, rfl⟩
  have hD : 0 < 10 * (c₁ + c₂ + 1) := by positivity
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 10 := hε ▸ min_le_left _ _
  have hε2 : ε * (10 * (c₁ + c₂ + 1)) ≤ δ := (le_div_iff₀ hD).1 (hε ▸ min_le_right _ _)
  obtain ⟨n, hn, ⟨α, a1, a2⟩, ⟨β, b1, b2⟩, γ, g1, g2⟩ :=
    (Filter.Eventually.and hcore ((h1 ε hε0).and ((h2 ε hε0).and (h3 ε hε0)))).exists
  have s3 : (17 / 10 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  -- the coordinates of the three normals
  obtain ⟨a3, a4⟩ := abs_coord_le (e (α + π / 2)) (e (π / 2))
  obtain ⟨b3, b4⟩ := abs_coord_le (e (β + π / 2)) (e (π / 2 + π / 3))
  obtain ⟨g3, g4⟩ := abs_coord_le (e (γ + π / 2)) (e (π / 2 - π / 3))
  have k1 : e (π / 2) 0 = 0 := by simp
  have k2 : e (π / 2) 1 = 1 := by simp
  have k3 : e (π / 2 + π / 3) 0 = -(√3 / 2) := by
    rw [e_zero_coord, add_comm, Real.cos_add_pi_div_two, Real.sin_pi_div_three]
  have k4 : e (π / 2 + π / 3) 1 = 1 / 2 := by
    rw [e_one_coord, add_comm, Real.sin_add_pi_div_two, Real.cos_pi_div_three]
  have k5 : e (π / 2 - π / 3) 0 = √3 / 2 := by
    rw [e_zero_coord, Real.cos_pi_div_two_sub, Real.sin_pi_div_three]
  have k6 : e (π / 2 - π / 3) 1 = 1 / 2 := by
    rw [e_one_coord, Real.sin_pi_div_two_sub, Real.cos_pi_div_three]
  rw [k1] at a3
  rw [k2] at a4
  rw [k3] at b3
  rw [k4] at b4
  rw [k5] at g3
  rw [k6] at g4
  obtain ⟨a5, a6⟩ := abs_le.1 (a3.trans a1)
  obtain ⟨a7, a8⟩ := abs_le.1 (a4.trans a1)
  obtain ⟨b5, b6⟩ := abs_le.1 (b3.trans b1)
  obtain ⟨b7, b8⟩ := abs_le.1 (b4.trans b1)
  obtain ⟨g5, g6⟩ := abs_le.1 (g3.trans g1)
  obtain ⟨g7, g8⟩ := abs_le.1 (g4.trans g1)
  -- the end is the same on both sides
  have fin : ∀ (α' l₁ l₂ : ℝ), S.Win n α' (c₂ + ε) → 0 ≤ l₁ → 0 ≤ l₂ → l₁ ≤ 1 + 2 * ε → l₂ ≤ 4 * ε →
      l₁ • e (α + π / 2) + l₂ • e (α' + π / 2) = e (π / 2) → W ≤ c₁ + K + δ := by
    intro α' l₁ l₂ hw q1 q2 q3 q4 q5
    have q6 := hn α α' (c₁ + ε) (c₂ + ε) l₁ l₂ a2 hw q1 q2 (by linarith) q5
    have q7 : l₁ * (c₁ + ε) ≤ (1 + 2 * ε) * (c₁ + ε) := mul_le_mul_of_nonneg_right q3 (by linarith)
    have q8 : l₂ * (c₂ + ε) ≤ 4 * ε * (c₂ + ε) := mul_le_mul_of_nonneg_right q4 (by linarith)
    have q9 : ε * ε ≤ ε * (1 / 10) := mul_le_mul_of_nonneg_left hε1 hε0.le
    have q10 : 0 ≤ ε * c₁ := mul_nonneg hε0.le hc₁
    have q11 : 0 ≤ ε * c₂ := mul_nonneg hε0.le hc₂
    have q12 : (1 + 2 * ε) * (c₁ + ε) = c₁ + ε + 2 * (ε * c₁) + 2 * (ε * ε) := by ring
    have q13 : 4 * ε * (c₂ + ε) = 4 * (ε * c₂) + 4 * (ε * ε) := by ring
    have q14 : ε * (10 * (c₁ + c₂ + 1)) = 10 * (ε * c₁) + 10 * (ε * c₂) + 10 * ε := by ring
    rw [q12] at q7
    rw [q13] at q8
    rw [q14] at hε2
    linarith
  rcases le_total 0 (e (α + π / 2) 0) with hx | hx
  · obtain ⟨l₁, l₂, q1, q2, q3, q4, q5, q6⟩ := one_plane (A := e (α + π / 2) 0) (c := e (α + π / 2) 1) (p := e (β + π / 2) 0) (q := e (β + π / 2) 1)
      hε0 hε1 hx (by linarith) (by linarith) (by linarith) (by linarith)
    refine fin β l₁ l₂ b2 q1 q2 q3 q4 (ext2 ?_ ?_)
    · rw [k1]
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using q5
    · rw [k2]
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using q6
  · obtain ⟨l₁, l₂, q1, q2, q3, q4, q5, q6⟩ := one_plane (A := -e (α + π / 2) 0) (c := e (α + π / 2) 1) (p := -e (γ + π / 2) 0) (q := e (γ + π / 2) 1)
      hε0 hε1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine fin γ l₁ l₂ g2 q1 q2 q3 q4 (ext2 ?_ ?_)
    · rw [k1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · rw [k2]
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using q6

theorem continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → ℝ²} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => cross (f x) (g x) := by
  unfold cross
  fun_prop

/-- **Two terms**: two independent normals with positive weights that add up to the vertical cost at least the floor. -/
theorem two_term {M K W c₁ c₂ a b : ℝ} {ν₁ ν₂ : ℝ²} (hcore : Core S M K W) (h1 : S.Supplied ν₁ c₁) (h2 : S.Supplied ν₂ c₂) (ha : 0 < a) (hb : 0 < b)
    (hM : a + b < M) (hD : cross ν₁ ν₂ ≠ 0) (hs : a • ν₁ + b • ν₂ = e (π / 2)) : W ≤ a * c₁ + b * c₂ + K := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let D : (ℝ² × ℝ²) × ℝ → ℝ := fun x => cross x.1.1 x.1.2
  let A : (ℝ² × ℝ²) × ℝ → ℝ := fun x => cross (e (π / 2)) x.1.2 / D x
  let B : (ℝ² × ℝ²) × ℝ → ℝ := fun x => cross x.1.1 (e (π / 2)) / D x
  let x₀ : (ℝ² × ℝ²) × ℝ := ((ν₁, ν₂), 0)
  have cD : ContinuousAt D x₀ := (continuous_cross (by fun_prop) (by fun_prop)).continuousAt
  have cA : ContinuousAt A x₀ := ContinuousAt.div (continuous_cross (by fun_prop) (by fun_prop)).continuousAt cD hD
  have cB : ContinuousAt B x₀ := ContinuousAt.div (continuous_cross (by fun_prop) (by fun_prop)).continuousAt cD hD
  have eA : A x₀ = a := by
    show cross (e (π / 2)) ν₂ / cross ν₁ ν₂ = a
    rw [← hs, cross_add_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, add_zero, mul_div_assoc, div_self hD, mul_one]
  have eB : B x₀ = b := by
    show cross ν₁ (e (π / 2)) / cross ν₁ ν₂ = b
    rw [← hs, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add, mul_div_assoc, div_self hD, mul_one]
  have cF : ContinuousAt (fun x => A x * (c₁ + x.2) + B x * (c₂ + x.2)) x₀ :=
    (cA.mul (continuous_const.add continuous_snd).continuousAt).add (cB.mul (continuous_const.add continuous_snd).continuousAt)
  have eF : A x₀ * (c₁ + x₀.2) + B x₀ * (c₂ + x₀.2) = a * c₁ + b * c₂ := by
    rw [eA, eB]
    show a * (c₁ + 0) + b * (c₂ + 0) = _
    rw [add_zero, add_zero]
  have v1 : ∀ᶠ x in 𝓝 x₀, D x ≠ 0 := cD.eventually_ne hD
  have v2 : ∀ᶠ x in 𝓝 x₀, 0 < A x := cA.eventually_const_lt (by rw [eA]; exact ha)
  have v3 : ∀ᶠ x in 𝓝 x₀, 0 < B x := cB.eventually_const_lt (by rw [eB]; exact hb)
  have v4 : ∀ᶠ x in 𝓝 x₀, A x + B x < M := (cA.add cB).eventually_lt_const (by show A x₀ + B x₀ < M; rw [eA, eB]; exact hM)
  have v5 : ∀ᶠ x in 𝓝 x₀, A x * (c₁ + x.2) + B x * (c₂ + x.2) < a * c₁ + b * c₂ + δ := cF.eventually_lt_const (lt_of_eq_of_lt eF (by linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (v1.and (v2.and (v3.and (v4.and v5))))
  obtain ⟨n, hn, ⟨α, a1, a2⟩, β, b1, b2⟩ :=
    (Filter.Eventually.and hcore ((h1 (ρ / 2) (by linarith)).and (h2 (ρ / 2) (by linarith)))).exists
  have hx : dist (((e (α + π / 2), e (β + π / 2)), ρ / 2) : (ℝ² × ℝ²) × ℝ) x₀ < ρ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt (max_lt (by show dist (e (α + π / 2)) ν₁ < ρ; linarith) (by show dist (e (β + π / 2)) ν₂ < ρ; linarith)) ?_
    show dist (ρ / 2) 0 < ρ
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨w1, w2, w3, w4, w5⟩ := hball hx
  obtain ⟨x, hx'⟩ : ∃ x : (ℝ² × ℝ²) × ℝ, x = ((e (α + π / 2), e (β + π / 2)), ρ / 2) := ⟨_, rfl⟩
  rw [← hx'] at w1 w2 w3 w4 w5
  have hsum : A x • e (α + π / 2) + B x • e (β + π / 2) = e (π / 2) := by
    have h3 := cramer (e (π / 2)) (e (α + π / 2)) (e (β + π / 2))
    have h4 : D x = cross (e (α + π / 2)) (e (β + π / 2)) := by rw [hx']
    have h5 : A x = cross (e (π / 2)) (e (β + π / 2)) * (D x)⁻¹ := by rw [hx']; rfl
    have h6 : B x = cross (e (α + π / 2)) (e (π / 2)) * (D x)⁻¹ := by rw [hx']; rfl
    rw [← h4] at h3
    rw [h5, h6, mul_comm _ (D x)⁻¹, mul_comm _ (D x)⁻¹, mul_smul, mul_smul, ← smul_add, ← h3, smul_smul, inv_mul_cancel₀ w1, one_smul]
  have h7 := hn α β (c₁ + ρ / 2) (c₂ + ρ / 2) (A x) (B x) a2 b2 w2.le w3.le w4.le hsum
  have h8 : x.2 = ρ / 2 := by rw [hx']
  rw [h8] at w5
  linarith

/-- **Lemma 6.4** from the wall built of two windows and the bounds of the price. -/
theorem _root_.E99Hoop.Zigzag.sawtoothWall_of {b : ℝ} (hb : 0 < b) (hz : ZigzagWall') (hp : PriceBounds b) : SawtoothWall := by
  obtain ⟨ηp, hηp, Cp, hp⟩ := hp
  obtain ⟨ηa, hηa, Ca, hza⟩ := hz 3
  obtain ⟨C', hC'⟩ : ∃ C', C' = |Cp| + 2 * |Ca| := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨ηb, hηb, Cb, hzb⟩ := hz (2 * C' / b + 1)
  refine ⟨min (min ηp 1) (min (ηa / 2) (ηb / 2)), by positivity, 2 * |Ca| + 2 * |Cb|, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  have e1 : η ≤ ηp := hη1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ 1 := hη1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ ηa / 2 := hη1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ ηb / 2 := hη1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Lp, rp, hrp, hp⟩ := hp τ₀ hτ₀ η hη e1
  obtain ⟨La, ra, hra, hza⟩ := hza τ₀ hτ₀ (2 * η) (by linarith) (by linarith)
  obtain ⟨Lb, rb, hrb, hzb⟩ := hzb τ₀ hτ₀ (2 * η) (by linarith) (by linarith)
  refine ⟨max Lp (max La Lb), min rp (min (ra / 2) (rb / 2)), by positivity, fun S hSη hS W m lam ν hW hlam hν hs => ?_⟩
  have hSp : S.Ok τ₀ ηp Lp rp := Ok.mono hS ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _) (min_le_left _ _)
  have hSa : S.Ok τ₀ ηp La (ra / 2) := Ok.mono hS ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
  have hSb : S.Ok τ₀ ηp Lb (rb / 2) := Ok.mono hS ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  have hP := hp S hSη hSp
  have coreA : Core S 3 (Ca * √(2 * S.η)) W := at_index hra hSa (by rw [hSη]; exact hza) hW
  have coreB : Core S (2 * C' / b + 1) (Cb * √(2 * S.η)) W := at_index hrb hSb (by rw [hSη]; exact hzb) hW
  rw [hSη] at coreA coreB
  -- the errors
  have hsq : √(2 * η) ≤ 2 * √η := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hη.le]
    linarith
  have hη0 : 0 ≤ √η := Real.sqrt_nonneg _
  have hη2 : √η ≤ 1 := Real.sqrt_le_one.2 e2
  have herr : ∀ C : ℝ, C * √(2 * η) ≤ 2 * |C| * √η := fun C => by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg (2 * η))
    have h2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg C)
    linarith
  have hpos : ∀ v : ℝ², ‖v‖ = 1 → 0 < S.price v := fun v hv => by linarith [(hP v hv).2.1]
  have hle : ∀ v : ℝ², ‖v‖ = 1 → S.Supplied v |Cp| := fun v hv => Supplied.mono (hP v hv).1 ((hP v hv).2.2.trans (le_abs_self _))
  -- one term
  have h1 : W ≤ S.price (e (π / 2)) + 2 * |Ca| * √η := by
    have h2 := one_term coreA (hP _ (norm_e _)).1 (hle _ (norm_e _)) (hle _ (norm_e _)) (hpos _ (norm_e _)).le (abs_nonneg _)
    linarith [herr Ca]
  have hWC : W ≤ C' := by
    have h2 := (hP _ (norm_e (π / 2))).2.2.trans (le_abs_self Cp)
    have h3 : 2 * |Ca| * √η ≤ 2 * |Ca| * 1 := mul_le_mul_of_nonneg_left hη2 (by positivity)
    rw [hC']
    linarith
  have g1 : 0 ≤ |Ca| * √η := by positivity
  have g2 : 0 ≤ |Cb| * √η := by positivity
  have g3 : (2 * |Ca| + 2 * |Cb|) * √η = 2 * (|Ca| * √η) + 2 * (|Cb| * √η) := by ring
  rw [g3]
  rcases two_terms (φ := fun i => S.price (ν i)) hlam (fun i => hpos _ (hν i)) hν hs with ⟨i, h2, h3⟩ | ⟨i, j, a, c, ha, hc, h2, h3, h4⟩
  · simp only [h2] at h3
    linarith
  · by_cases h5 : W ≤ ∑ i, lam i * S.price (ν i)
    · linarith
    · push Not at h5
      have h6 := mul_le_mul_of_nonneg_left (hP _ (hν i)).2.1 ha.le
      have h7 := mul_le_mul_of_nonneg_left (hP _ (hν j)).2.1 hc.le
      have h8 : a + c ≤ 2 * C' / b := by
        rw [le_div_iff₀ hb]
        linarith
      have h9 := two_term coreB (hP _ (hν i)).1 (hP _ (hν j)).1 ha hc (by linarith) h2 h3
      linarith [herr Cb]

end Rd

end

end Zigzag

end E99Hoop
