module

public import E99Hoop.Slim.W3.RayPath
public import E99Hoop.Slim.W3.Half
public import E99Hoop.Slim.W3.ThreeTab
public import E99Hoop.Slim.S04.Ray

@[expose] public section

/-!
# The unit triangle by rays

* `rnU`: the numbers of all rays from the unit triangle that end on the level `60° - θw` in the box `b₁ ∈ θ[u₀, u₁]`, `b₂ ∈ θ[v₀, v₁]`; `unit_box`: those rays;
* `BT`, `unitT`: a tree of cuts of the box of the outer level; a leaf `l k` asks for a record on its box at the outer level and one on the shrunken box at the inner level, with
  the margins `(2 - k/64)²L` and `(k/64)²L·w₀/w₁`; everything is computed in `ℚ`;
* **`unit_step`**: from `Ray_.Top` at `w₀` to `Ray_.Top` at `w₁`; `unitS`, `cov_of_unitS`: several steps, the innermost shapes by `Ray_.raysT` (second order).
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

/- ### The numbers -/

/-- At most `√(1 - U²)`, for any guess `r > 0`. -/
def slow {F : Type} [Field F] (r U : F) : F := (1 - U ^ 2) / ((r + (1 - U ^ 2) / r) / 2)

theorem slow_ok {r U : ℝ} (hr : 0 < r) (h : U ^ 2 < 1) : 0 < slow r U ∧ slow r U ^ 2 ≤ 1 - U ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - U ^ 2 := ⟨_, rfl⟩
  have q0 : 0 < q := by linarith
  have e : slow r U = q / ((r + q / r) / 2) := by rw [slow, hq]
  have h1 : 0 < (r + q / r) / 2 := by positivity
  have h3 : r * (q / r) = q := by field_simp
  have h2 : q ≤ ((r + q / r) / 2) ^ 2 := by nlinarith only [h3, sq_nonneg (r - q / r)]
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e, div_pow, div_le_iff₀ (by positivity), ← hq, pow_two q]
  exact mul_le_mul_of_nonneg_left h2 q0.le

/-- A side near the unit triangle, with its own `S`. -/
def sU {F : Type} [Field F] (W b g : F) : SB F := sideU (slow (866 / 1000) (sideU 1 W b g).U) W b g

/-- The numbers of the rays that end in a box of the level `60° - θw`. -/
def rnU {F : Type} [Field F] [LinearOrder F] (θ w u₀ u₁ v₀ v₁ : F) : RN F where
  n1 := sU (θ * w) (θ * u₁) (θ * (3 * w - u₀))
  n2 := sU (θ * w) (θ * v₁) (θ * (3 * w - v₀))
  n3 := sU (θ * w) (θ * (3 * w - u₀ - v₀)) (θ * (u₁ + v₁))
  q1 := θ * max |u₀ - w| |u₁ - w|
  q2 := θ * max |v₀ - w| |v₁ - w|
  q3 := θ * max |u₀ + v₀ - 2 * w| |u₁ + v₁ - 2 * w|
  l3 := θ * (3 * w - u₀ - v₀) / 3
  t1p := θ * max |w - v₁ - u₁ / 3| |w - v₀ - u₀ / 3|
  t1m := θ * max |w - v₁ + u₀ / 3| |w - v₀ + u₁ / 3|
  t2p := θ * max |u₀ - w - v₁ / 3| |u₁ - w - v₀ / 3|
  t2m := θ * max |u₀ - w + v₀ / 3| |u₁ - w + v₁ / 3|

/- ### A box of rays -/

theorem SideBd.congr {f g : ℝ → ℝ} {n : SB ℝ} {b : ℝ} (h : SideBd f n b) (e : ∀ s : ℝ, g s = f s) : SideBd g n b := by rwa [show g = f from funext e]

theorem lin_le {t θ' θ c₀ c₁ : ℝ} (h0 : 0 ≤ θ') (hθ : θ' ≤ θ) (h1 : θ' * c₀ ≤ t) (h2 : t ≤ θ' * c₁) : |t| ≤ θ * max |c₀| |c₁| := by
  have h3 := abs_le_max_abs_abs h1 h2
  rw [abs_mul, abs_mul, abs_of_nonneg h0, ← mul_max_of_nonneg _ _ h0] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right hθ (le_max_of_le_left (abs_nonneg _)))

theorem excess_unit : excess (π / 3) (π / 3) (π / 3) = 0 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [excess, circR_sixty, show π - π / 3 - π / 3 = π / 3 by ring, Real.sin_pi_div_three, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linear_combination (√3 / 12) * h3

theorem sU_ok {W b g w β γ : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ W) (h2 : 0 ≤ β) (h3 : β ≤ b) (h4 : 0 ≤ γ) (h5 : γ ≤ g) (h6 : 3 * w = β + γ) (hW : W ≤ 1 / 25)
    (hU : (sideU 1 W b g).U < 1) : SideBd (fun s : ℝ => circR (π / 3 + -w * s) * Real.sin (π / 3 + (β - w) * s)) (sU W b g) (-(β / 3)) := by
  have hW0 : 0 ≤ W := h0.trans h1
  have hb0 : 0 ≤ b := h2.trans h3
  have hg0 : 0 ≤ g := h4.trans h5
  have hU0 : 0 ≤ (sideU 1 W b g).U := by
    simp only [sideU, mkSB]
    positivity
  obtain ⟨s0, s1⟩ := slow_ok (r := 866 / 1000) (by norm_num) (show (sideU 1 W b g).U ^ 2 < 1 by nlinarith)
  exact (sideU_ok (slow (866 / 1000) (sideU 1 W b g).U) W b g w β γ h0 h1 h2 h3 h4 h5 h6 hW s0 s1).congr fun s => by
    rw [show π / 3 + -w * s = π / 3 - w * s by ring]

/-- **All rays from the unit triangle into a box of a level.** -/
theorem unit_box {ws : List WaveCoef} {K : K3 ℝ} (hK : Three ws K) {θ' θ w u₀ u₁ v₀ v₁ β₁ β₂ : ℝ} (h0' : 0 < θ') (hθ : θ' ≤ θ) (hw0 : 0 ≤ w) (hW : θ * w ≤ 1 / 25)
    (hu0 : 0 ≤ u₀) (hv0 : 0 ≤ v₀) (y0 : θ' * u₀ ≤ β₁) (y1 : β₁ ≤ θ' * u₁) (z0 : θ' * v₀ ≤ β₂) (z1 : β₂ ≤ θ' * v₁) (hs : β₁ + β₂ ≤ 3 * (θ' * w))
    (hU1 : (sideU 1 (θ * w) (θ * u₁) (θ * (3 * w - u₀))).U < 1) (hU2 : (sideU 1 (θ * w) (θ * v₁) (θ * (3 * w - v₀))).U < 1)
    (hU3 : (sideU 1 (θ * w) (θ * (3 * w - u₀ - v₀)) (θ * (u₁ + v₁))).U < 1) {l m₀ m₁ κ L : ℝ} (l0 : 0 < l) (l1 : l < 1)
    (hL : (1 - l) ^ 2 / 24 * rayP K (rnU θ w u₀ u₁ v₀ v₁) ≤ L) (e0 : κ ^ 2 * L * l ≤ m₀) (e1 : (2 - κ) ^ 2 * L ≤ m₁)
    (c0 : Claim (tablePhi ws) (π / 3 + -(θ' * w) * l) (π / 3 + (β₁ - θ' * w) * l) (π / 3 + (β₂ - θ' * w) * l) m₀)
    (c1 : Claim (tablePhi ws) (π / 3 + -(θ' * w) * 1) (π / 3 + (β₁ - θ' * w) * 1) (π / 3 + (β₂ - θ' * w) * 1) m₁) {s : ℝ} (s0 : l ≤ s) (s1 : s ≤ 1) :
    Claim (tablePhi ws) (π / 3 + -(θ' * w) * s) (π / 3 + (β₁ - θ' * w) * s) (π / 3 + (β₂ - θ' * w) * s) 0 := by
  have hpi := Real.pi_gt_three
  have h0 : 0 ≤ θ' := h0'.le
  have b1 : 0 ≤ β₁ := (mul_nonneg h0 hu0).trans y0
  have b2 : 0 ≤ β₂ := (mul_nonneg h0 hv0).trans z0
  have w0 : 0 ≤ θ' * w := mul_nonneg h0 hw0
  have w1 : θ' * w ≤ θ * w := mul_le_mul_of_nonneg_right hθ hw0
  have hθ0 : 0 ≤ θ := h0.trans hθ
  have up : ∀ {x c : ℝ}, x ≤ θ' * c → 0 ≤ x → x ≤ θ * c := fun {x c} i1 i2 => by
    have hc : 0 ≤ c := by
      by_contra hc
      have := mul_neg_of_pos_of_neg h0' (not_le.1 hc)
      linarith
    exact i1.trans (mul_le_mul_of_nonneg_right hθ hc)
  obtain ⟨β₃, hβ⟩ : ∃ β₃ : ℝ, β₃ = 3 * (θ' * w) - β₁ - β₂ := ⟨_, rfl⟩
  have b3 : 0 ≤ β₃ := by linarith
  have t1 := sU_ok (γ := β₂ + β₃) w0 w1 b1 (up y1 b1) (by linarith) (up (c := 3 * w - u₀) (by linarith) (by linarith)) (by linarith) hW hU1
  have t2 := sU_ok (γ := β₁ + β₃) w0 w1 b2 (up z1 b2) (by linarith) (up (c := 3 * w - v₀) (by linarith) (by linarith)) (by linarith) hW hU2
  have t3 := sU_ok (γ := β₁ + β₂) w0 w1 b3 (up (c := 3 * w - u₀ - v₀) (by linarith) b3) (by linarith) (up (c := u₁ + v₁) (by linarith) (by linarith)) (by linarith) hW hU3
  have hok : (rnU θ w u₀ u₁ v₀ v₁).Ok (β₁ - θ' * w) (β₂ - θ' * w) (-(β₁ / 3)) (-(β₂ / 3)) (-(β₃ / 3)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · show |-(β₃ / 3)| ≤ θ * (3 * w - u₀ - v₀) / 3
      rw [abs_neg, abs_of_nonneg (by linarith)]
      have := up (c := 3 * w - u₀ - v₀) (by linarith) b3
      linarith
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
  have hw25 : θ' * w ≤ 1 / 25 := w1.trans hW
  have pos : ∀ {β t : ℝ}, 0 ≤ β → β ≤ 3 * (θ' * w) → 0 ≤ t → t ≤ 1 → 0 < Real.sin (π / 3 + (β - θ' * w) * t) := fun {β t} i0 i1 i2 i3 => by
    have k1 : -(θ' * w) ≤ (β - θ' * w) * t := by nlinarith
    have k2 : (β - θ' * w) * t ≤ 2 * (θ' * w) := by nlinarith
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hR : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < circR (π / 3 + -(θ' * w) * t) := fun {t} i2 i3 => by
    have k := pos (β := 0) le_rfl (by linarith) i2 i3
    rw [zero_sub] at k
    rw [circR]
    positivity
  refine ray_claim hK t1 t2 (t3.congr fun t => ?_) hok (fun t i0 i1 => ⟨mul_pos (hR i0 i1) (pos b1 (by linarith) i0 i1), mul_pos (hR i0 i1) (pos b2 (by linarith) i0 i1), ?_⟩)
    (fun O ω => ?_) l0 l1 hL e0 e1 c0 c1 s0 s1
  · rw [show π - (π / 3 + (β₁ - θ' * w) * t) - (π / 3 + (β₂ - θ' * w) * t) = π / 3 + (β₃ - θ' * w) * t by rw [hβ]; ring]
  · rw [show π - (π / 3 + (β₁ - θ' * w) * t) - (π / 3 + (β₂ - θ' * w) * t) = π / 3 + (β₃ - θ' * w) * t by rw [hβ]; ring]
    exact mul_pos (hR i0 i1) (pos b3 (by linarith) i0 i1)
  · rw [Tip5.Geo_.circ_unit, excess_unit]

end

end E99Hoop.Slim.W3
