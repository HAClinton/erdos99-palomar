module

public import Erdos99Lean.LBon3Core

@[expose] public section

/-!
# Lean push LBON3: Wirtinger's inequality with zero ends (milestone 2)

Rows proposed (the registry holds the reviewed verdict): none. A step toward `BonnesenRCentred`
(`LBon3Core.lean`); it moves no registry row.

Plain-word statements:

* `hasDerivAt_cotScaled`: the derivative of `y ↦ μ·cos(μy − m)/sin(μy − m)` at a point where
  `sin(μx − m) ≠ 0` is `−(μ² + (μ·cot(μx − m))²)`.
* `wirtinger_scaled`: let `g` be continuous on `[a, b]`, differentiable with derivative `g'` off a countable set of
  `(a, b)`, with `g'` and `g'²` interval integrable, and `g(a) = g(b) = 0`; let `0 < μ` with `μ(b − a) < π`. Then
  `μ² ∫_a^b g² ≤ ∫_a^b g'²`. Proof: with `k(x) = μ cot(μx − m)`, `m = μ(a + b)/2 − π/2` (so `sin(μx − m) > 0` on
  `[a, b]`), `g'² − μ²g² = (g' − g k)² + (g² k)'`, and `g² k` vanishes at both ends.
* **`wirtinger_zero_ends`**: the same hypotheses with `b − a ≤ π` (the gap `π` included) give
  `∫_a^b g² ≤ ∫_a^b g'²` (let `μ` tend to `1` from below).

Credits: the classical proof of Wirtinger's inequality by the cotangent completion of the square (Hardy, Littlewood
and Pólya, Inequalities, §7.7).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Erdos99Lean

theorem hasDerivAt_cotScaled (μ m x : ℝ) (hx : Real.sin (μ * x - m) ≠ 0) :
    HasDerivAt (fun y => μ * (Real.cos (μ * y - m) / Real.sin (μ * y - m)))
      (-(μ ^ 2 + (μ * (Real.cos (μ * x - m) / Real.sin (μ * x - m))) ^ 2)) x := by
  have h1 : HasDerivAt (fun y => μ * y - m) (μ * 1) x := ((hasDerivAt_id x).const_mul μ).sub_const m
  have hc : HasDerivAt (fun y => Real.cos (μ * y - m)) (-Real.sin (μ * x - m) * (μ * 1)) x := h1.cos
  have hs : HasDerivAt (fun y => Real.sin (μ * y - m)) (Real.cos (μ * x - m) * (μ * 1)) x := h1.sin
  have h := (hc.div hs hx).const_mul μ
  refine h.congr_deriv ?_
  have e : Real.sin (μ * x - m) ^ 2 / Real.sin (μ * x - m) ^ 2 = 1 := div_self (pow_ne_zero 2 hx)
  linear_combination (-μ ^ 2) * e

theorem wirtinger_scaled {g g' : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hπ : μ * (b - a) < Real.pi)
    {s : Set ℝ} (hs : s.Countable) (hc : ContinuousOn g (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b \ s, HasDerivAt g (g' x) x)
    (hi1 : IntervalIntegrable g' MeasureTheory.volume a b)
    (hi2 : IntervalIntegrable (fun x => g' x ^ 2) MeasureTheory.volume a b)
    (ha : g a = 0) (hb : g b = 0) :
    μ ^ 2 * ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
  set m : ℝ := μ * ((a + b) / 2) - Real.pi / 2 with hmdef
  have hsin : ∀ x ∈ Set.Icc a b, 0 < Real.sin (μ * x - m) := by
    intro x hx
    have h1 : μ * a ≤ μ * x := mul_le_mul_of_nonneg_left hx.1 hμ.le
    have h2 : μ * x ≤ μ * b := mul_le_mul_of_nonneg_left hx.2 hμ.le
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hmdef]
      nlinarith
    · rw [hmdef]
      nlinarith
  set k : ℝ → ℝ := fun y => μ * (Real.cos (μ * y - m) / Real.sin (μ * y - m)) with hkdef
  have hcont : Continuous (fun y : ℝ => μ * y - m) := (continuous_const.mul continuous_id).sub continuous_const
  have hkc : ContinuousOn k (Set.Icc a b) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div
    · exact (Real.continuous_cos.comp hcont).continuousOn
    · exact (Real.continuous_sin.comp hcont).continuousOn
    · intro x hx
      exact (hsin x hx).ne'
  set F' : ℝ → ℝ := fun x => 2 * g x * g' x * k x - g x ^ 2 * (μ ^ 2 + k x ^ 2) with hF'
  have hFd : ∀ x ∈ Set.Ioo a b \ s, HasDerivAt (fun y => g y * g y * k y) (F' x) x := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx.1
    have hg := hd x hx
    have hk : HasDerivAt k (-(μ ^ 2 + k x ^ 2)) x := hasDerivAt_cotScaled μ m x (hsin x hxI).ne'
    have h := (hg.mul hg).mul hk
    have e : (g' x * g x + g x * g' x) * k x + (g * g) x * -(μ ^ 2 + k x ^ 2) = F' x := by
      show _ = 2 * g x * g' x * k x - g x ^ 2 * (μ ^ 2 + k x ^ 2)
      rw [Pi.mul_apply]
      ring
    exact h.congr_deriv e
  have hFc : ContinuousOn (fun y => g y * g y * k y) (Set.Icc a b) := (hc.mul hc).mul hkc
  have hgk_c : ContinuousOn (fun x => 2 * g x * k x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_const.mul hc).mul hkc
  have hF'i : IntervalIntegrable F' MeasureTheory.volume a b := by
    have h1 : IntervalIntegrable (fun x => g' x * (2 * g x * k x)) MeasureTheory.volume a b :=
      hi1.mul_continuousOn hgk_c
    have h2 : IntervalIntegrable (fun x => g x ^ 2 * (μ ^ 2 + k x ^ 2)) MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact (hc.pow 2).mul (continuousOn_const.add (hkc.pow 2))
    have h3 := h1.sub h2
    convert h3 using 1
    funext x
    show 2 * g x * g' x * k x - g x ^ 2 * (μ ^ 2 + k x ^ 2) = _
    ring
  have hFTC := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun y => g y * g y * k y) F' hab hs
    hFc hFd hF'i
  simp only [ha, hb, zero_mul, sub_self] at hFTC
  have hg2i : IntervalIntegrable (fun x => μ ^ 2 * g x ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul (hc.pow 2)
  have hD : IntervalIntegrable (fun x => g' x ^ 2 - μ ^ 2 * g x ^ 2) MeasureTheory.volume a b := hi2.sub hg2i
  have hsplit : ∫ x in a..b, (g' x ^ 2 - μ ^ 2 * g x ^ 2) =
      (∫ x in a..b, ((g' x ^ 2 - μ ^ 2 * g x ^ 2) - F' x)) + ∫ x in a..b, F' x := by
    rw [← intervalIntegral.integral_add (hD.sub hF'i) hF'i]
    congr 1
    funext x
    ring
  have hnn : 0 ≤ ∫ x in a..b, ((g' x ^ 2 - μ ^ 2 * g x ^ 2) - F' x) := by
    apply intervalIntegral.integral_nonneg hab
    intro x _
    have e : (g' x ^ 2 - μ ^ 2 * g x ^ 2) - F' x = (g' x - g x * k x) ^ 2 := by
      show (g' x ^ 2 - μ ^ 2 * g x ^ 2) - (2 * g x * g' x * k x - g x ^ 2 * (μ ^ 2 + k x ^ 2)) = _
      ring
    rw [e]
    exact sq_nonneg _
  rw [intervalIntegral.integral_sub hi2 hg2i, intervalIntegral.integral_const_mul] at hsplit
  linarith

theorem wirtinger_zero_ends {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hπ : b - a ≤ Real.pi)
    {s : Set ℝ} (hs : s.Countable) (hc : ContinuousOn g (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b \ s, HasDerivAt g (g' x) x)
    (hi1 : IntervalIntegrable g' MeasureTheory.volume a b)
    (hi2 : IntervalIntegrable (fun x => g' x ^ 2) MeasureTheory.volume a b)
    (ha : g a = 0) (hb : g b = 0) :
    ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
  have hJ : 0 ≤ ∫ x in a..b, g' x ^ 2 := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have key : ∀ μ : ℝ, 0 < μ → μ < 1 → μ ^ 2 * ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
    intro μ hμ0 hμ1
    have h1 : μ * (b - a) ≤ μ * Real.pi := mul_le_mul_of_nonneg_left hπ hμ0.le
    have h2 : μ * Real.pi < Real.pi := mul_lt_of_lt_one_left Real.pi_pos hμ1
    exact wirtinger_scaled hab hμ0 (by linarith) hs hc hd hi1 hi2 ha hb
  by_contra hlt
  push_neg at hlt
  set I := ∫ x in a..b, g x ^ 2 with hI
  set J := ∫ x in a..b, g' x ^ 2 with hJdef
  have hIpos : 0 < I := lt_of_le_of_lt hJ hlt
  set t := J / I with ht
  have htI : J = t * I := by rw [ht, div_mul_cancel₀ J hIpos.ne']
  have ht0 : 0 ≤ t := div_nonneg hJ hIpos.le
  have ht1 : t < 1 := (div_lt_one hIpos).2 hlt
  have hμ := key ((1 + t) / 2) (by linarith) (by linarith)
  have hsq : 0 < (1 - t) ^ 2 := pow_pos (by linarith) 2
  have hlt2 : t < ((1 + t) / 2) ^ 2 := by nlinarith
  have hlt3 : t * I < ((1 + t) / 2) ^ 2 * I := mul_lt_mul_of_pos_right hlt2 hIpos
  linarith

end Erdos99Lean
