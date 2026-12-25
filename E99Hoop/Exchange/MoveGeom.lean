module

public import E99Hoop.Exchange.WindowSetup
public import E99Hoop.Cut.CountAbove

@[expose] public section

/-!
# The kept points, slid and lowered: plane geometry at the rim (Lean push HEXCH, helper H)

`H` is a convex set between the disks of radius `R - E` and `R + E` about `o`; positions and levels are measured from `z₀ = o + R n`, `n = e (φ + 90°)`.

* `Mv.shift_mem`: a point of `H` in the window, moved by a vector `u` that is bounded and points down by a fixed amount, lies in the interior of `H`. No sides are needed: the
  moved point lies between the old one and a point of the inner disk.
* `Mv.lvl_ge`: a point near the rim in the window has nearly level 0.
* `Mv.layer`: what `H`, lifted by `ξ`, has outside `H` over a column of width `2 b` has area at most `2 b ξ` (a comparison of measures).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

namespace Mv

/-- The inner product in the frame of direction `φ`. -/
theorem inner_frame (φ : ℝ) (a b : ℝ²) :
    inner ℝ a b = inner ℝ a (e φ) * inner ℝ b (e φ) + inner ℝ a (e (φ + π / 2)) * inner ℝ b (e (φ + π / 2)) := by
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (-(a 0 * b 0 + a 1 * b 1)) * Real.sin_sq_add_cos_sq φ

theorem inner_e_perp (φ : ℝ) : (inner ℝ (e φ) (e (φ + π / 2)) : ℝ) = 0 := by
  rw [inner_e_e, show φ - (φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]

theorem inner_e_perp' (φ : ℝ) : (inner ℝ (e (φ + π / 2)) (e φ) : ℝ) = 0 := by
  rw [real_inner_comm, inner_e_perp]

theorem inner_e_self (φ : ℝ) : (inner ℝ (e φ) (e φ) : ℝ) = 1 := by
  rw [inner_e_e, sub_self, Real.cos_zero]

section Rim

variable {H : Set ℝ²} {o : ℝ²} {φ R E : ℝ}

theorem inner_pos (z : ℝ²) : (inner ℝ (z - o) (e φ) : ℝ) = pos (o + R • e (φ + π / 2)) φ z := by
  rw [pos, show z - o = (z - (o + R • e (φ + π / 2))) + R • e (φ + π / 2) by abel, inner_add_left, real_inner_smul_left, inner_e_perp', mul_zero, add_zero]

theorem inner_lvl (z : ℝ²) : (inner ℝ (z - o) (e (φ + π / 2)) : ℝ) = R + lvl (o + R • e (φ + π / 2)) φ z := by
  rw [lvl, show z - o = (z - (o + R • e (φ + π / 2))) + R • e (φ + π / 2) by abel, inner_add_left, real_inner_smul_left, inner_e_self, mul_one, add_comm]

theorem dist_sq_frame (z : ℝ²) :
    dist z o ^ 2 = pos (o + R • e (φ + π / 2)) φ z ^ 2 + (R + lvl (o + R • e (φ + π / 2)) φ z) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_frame φ, inner_pos (R := R), inner_lvl (R := R)]
  ring

/-- The levels in the outer disk are at most `E`. -/
theorem lvl_le {z : ℝ²} (h : dist z o ≤ R + E) : lvl (o + R • e (φ + π / 2)) φ z ≤ E := by
  have h1 := dist_sq_frame (R := R) (φ := φ) (o := o) z
  have h2 : (R + lvl (o + R • e (φ + π / 2)) φ z) ^ 2 ≤ dist z o ^ 2 := by
    rw [h1]
    linarith [sq_nonneg (pos (o + R • e (φ + π / 2)) φ z)]
  have h3 := abs_le_of_sq_le_sq h2 dist_nonneg
  linarith [(abs_le.1 h3).2]

/-- A point of the window at distance at least `R - E` from `o` has nearly level 0. -/
theorem lvl_ge {z : ℝ²} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (hR : 0 < R) (hE : E ≤ R / 2) (h : R - E ≤ dist z o)
    (hp : |pos (o + R • e (φ + π / 2)) φ z| ≤ R * ρ) (hl : -R ≤ lvl (o + R • e (φ + π / 2)) φ z) : -(E + 2 * R * ρ ^ 2) ≤ lvl (o + R • e (φ + π / 2)) φ z := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 := dist_sq_frame (R := R) (φ := φ) (o := o) z
  set P := pos (o + R • e (φ + π / 2)) φ z
  set L := lvl (o + R • e (φ + π / 2)) φ z
  have h2 : P ^ 2 ≤ (R * ρ) ^ 2 := sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
  have h3 : (R - E) ^ 2 ≤ dist z o ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  have h4 : (R + L) ^ 2 ≤ (R - E - 2 * R * ρ ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h7 : R + L < R - E - 2 * R * ρ ^ 2 := by linarith
  have h8 : 0 < R - E - 2 * R * ρ ^ 2 := by linarith
  rcases hρ.eq_or_lt with h0 | h0
  · have h9 : (R + L) ^ 2 < (R - E - 2 * R * ρ ^ 2) ^ 2 := pow_lt_pow_left₀ h7 (by linarith) two_ne_zero
    rw [← h0] at h2 h9
    nlinarith
  · have h5 : 0 < R ^ 2 * ρ ^ 2 := by positivity
    have h6 : ρ ^ 2 ≤ 1 / 4 := by nlinarith
    have h10 : R ^ 2 * ρ ^ 2 * ρ ^ 2 ≤ R ^ 2 * ρ ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left h6 h5.le
    have h11 : R / 2 * (R * ρ ^ 2) ≤ (R - E) * (R * ρ ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h12 : (R - E) ^ 2 ≤ (R * ρ) ^ 2 + (R - E - 2 * R * ρ ^ 2) ^ 2 := by linarith
    nlinarith

/-- **A point of the window, moved by a bounded vector that points down, lies in the interior.** -/
theorem shift_mem (hH : Convex ℝ H) (hin : Metric.closedBall o (R - E) ⊆ H) (hout : ∀ z ∈ H, dist z o ≤ R + E) {S δ ρ : ℝ} (hS : 0 ≤ S) (hδ : 0 < δ)
    (hρS : ρ * (S + 1) ≤ δ / 8) (hR : 0 < R) (hE0 : 0 ≤ E) (hE : 300 * (S + 2) ^ 2 * E ≤ δ ^ 2 * R) (hER : E ≤ R) (hR1 : 8 * (S + 2) ^ 2 ≤ δ * R) {z u : ℝ²} (hz : z ∈ H)
    (hp : |pos (o + R • e (φ + π / 2)) φ z| ≤ R * ρ) (hl : -(R / 2) ≤ lvl (o + R • e (φ + π / 2)) φ z)
    (hu0 : |inner ℝ u (e φ)| ≤ S + 1) (hu1 : inner ℝ u (e (φ + π / 2)) ≤ -(δ / 2)) (hu : ‖u‖ ≤ S + 2) : z + u ∈ interior H := by
  set K := 8 * (S + 2) ^ 2 / δ with hK
  have hS2 : 0 < (S + 2) ^ 2 := by positivity
  have hK0 : 0 < K := by positivity
  have hKR : K ≤ R := (div_le_iff₀ hδ).2 (by linarith)
  set s := K / R with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hR).2 hKR
  set c := R / K with hc
  have hc0 : 0 < c := by positivity
  have hsc : s * c = 1 := by
    rw [hs, hc]
    field_simp
  have hcS : c * (S + 2) ^ 2 = R * δ / 8 := by
    rw [hc, hK]
    field_simp
  set q := z + c • u with hq
  -- the product of the place and the move
  have hX : (inner ℝ (z - o) u : ℝ) ≤ -(R * δ / 8) := by
    rw [inner_frame φ, inner_pos (R := R), inner_lvl (R := R)]
    set P := pos (o + R • e (φ + π / 2)) φ z
    set L := lvl (o + R • e (φ + π / 2)) φ z
    have h1 : P * inner ℝ u (e φ) ≤ R * ρ * (S + 1) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hp hu0 (abs_nonneg _) ((abs_nonneg _).trans hp)
    have h2 : (R + L) * inner ℝ u (e (φ + π / 2)) ≤ (R + L) * -(δ / 2) := mul_le_mul_of_nonneg_left hu1 (by linarith)
    have h3 : R / 2 * (δ / 2) ≤ (R + L) * (δ / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : R * (ρ * (S + 1)) ≤ R * (δ / 8) := mul_le_mul_of_nonneg_left hρS hR.le
    linarith
  have hqo : dist q o < R - E := by
    have h0 : 0 ≤ R - E := by linarith
    refine lt_of_pow_lt_pow_left₀ 2 h0 ?_
    have e1 : q - o = (z - o) + c • u := by
      rw [hq]
      abel
    rw [dist_eq_norm, e1, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, mul_pow]
    have h1 : ‖z - o‖ ^ 2 ≤ (R + E) ^ 2 := by
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hout z hz) 2
    have h2 : ‖u‖ ^ 2 ≤ (S + 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h3 : c ^ 2 * ‖u‖ ^ 2 ≤ c * (R * δ / 8) := by
      rw [← hcS, sq c, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc0.le) hc0.le
    have h4 : c * inner ℝ (z - o) u ≤ c * -(R * δ / 8) := mul_le_mul_of_nonneg_left hX hc0.le
    have h5 : 4 * R * E < c * (R * δ / 8) := by
      have h6 : c * (S + 2) ^ 2 * (R * δ / 8) = (R * δ / 8) * (R * δ / 8) := by rw [hcS]
      have h7 : 4 * R * E * (S + 2) ^ 2 < c * (R * δ / 8) * (S + 2) ^ 2 := by
        have h8 : c * (R * δ / 8) * (S + 2) ^ 2 = R * (δ ^ 2 * R) / 64 := by
          linear_combination h6
        rw [h8]
        rcases hE0.eq_or_lt with h9 | h9
        · rw [← h9]
          have : 0 < R * (δ ^ 2 * R) := by positivity
          linarith
        · have h10 : R * (300 * (S + 2) ^ 2 * E) ≤ R * (δ ^ 2 * R) := mul_le_mul_of_nonneg_left hE hR.le
          have h11 : 0 < R * ((S + 2) ^ 2 * E) := by positivity
          linarith
      exact lt_of_mul_lt_mul_right h7 hS2.le
    linarith
  have hqi : q ∈ interior H := by
    refine interior_mono hin ?_
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball.2 hqo)
  have e2 : z + u = (1 - s) • z + s • q := by
    rw [hq, smul_add, smul_smul, hsc, one_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  rw [e2]
  exact hH.combo_closure_interior_mem_interior (subset_closure hz) hqi (by linarith) hs0 (by ring)

end Rim

/-- The part of `H`, lifted by `ξ`, that isn't in `H`, over the column of half width `b` above the level `l₀`. -/
def lay (H : Set ℝ²) (z₀ : ℝ²) (φ ξ b l₀ : ℝ) : Set ℝ² :=
  {z | z ∉ H ∧ z - ξ • e (φ + π / 2) ∈ H ∧ |pos z₀ φ z| ≤ b ∧ l₀ ≤ lvl z₀ φ z}

/-- **The layer above `H`** has area at most its width times `ξ`, if `H`, lowered by `ξ`, stays in `H` over the column. -/
theorem layer {H : Set ℝ²} (hm : MeasurableSet H) (hf : volume H ≠ ⊤) (z₀ : ℝ²) (φ : ℝ) {ξ b : ℝ} (l₀ : ℝ) (hξ : 0 ≤ ξ) (hb : 0 ≤ b)
    (hdown : ∀ z ∈ H, |pos z₀ φ z| ≤ b → l₀ ≤ lvl z₀ φ z → z - ξ • e (φ + π / 2) ∈ H) :
    volume (lay H z₀ φ ξ b l₀) ≤ ENNReal.ofReal (2 * b * ξ) := by
  set n := e (φ + π / 2) with hn
  have hps : ∀ z, pos z₀ φ (z - ξ • n) = pos z₀ φ z := fun z => by
    rw [sub_eq_add_neg, pos_add, inner_neg_left, real_inner_smul_left, hn, inner_e_perp', mul_zero, neg_zero, add_zero]
  have hlv : ∀ z, lvl z₀ φ (z - ξ • n) = lvl z₀ φ z - ξ := fun z => by
    rw [sub_eq_add_neg, lvl_add, inner_neg_left, real_inner_smul_left, hn, inner_e_self, mul_one, ← sub_eq_add_neg]
  set U : Set ℝ² := {z | z ∈ H ∧ |pos z₀ φ z| ≤ b ∧ l₀ - ξ ≤ lvl z₀ φ z} with hU
  set V : Set ℝ² := {z | z ∈ H ∧ |pos z₀ φ z| ≤ b ∧ l₀ ≤ lvl z₀ φ z} with hV
  have hVm : MeasurableSet V :=
    hm.inter ((measurableSet_le (continuous_pos z₀ φ).abs.measurable measurable_const).inter (measurableSet_le measurable_const (continuous_lvl z₀ φ).measurable))
  have hVf : volume V ≠ ⊤ := measure_ne_top_of_subset (fun z hz => hz.1) hf
  have h1 : lay H z₀ φ ξ b l₀ ∪ V ⊆ (fun z => z + -(ξ • n)) ⁻¹' U := by
    rintro z (⟨-, g2, g3, g4⟩ | ⟨g1, g2, g3⟩)
    · rw [Set.mem_preimage, ← sub_eq_add_neg]
      refine ⟨g2, ?_, ?_⟩
      · rwa [hps]
      · rw [hlv]
        linarith
    · rw [Set.mem_preimage, ← sub_eq_add_neg]
      refine ⟨hdown z g1 g2 g3, ?_, ?_⟩
      · rwa [hps]
      · rw [hlv]
        linarith
  have h2 : Disjoint (lay H z₀ φ ξ b l₀) V := Set.disjoint_left.2 fun z g1 g2 => g1.1 g2.1
  have h3 : volume (lay H z₀ φ ξ b l₀) + volume V ≤ volume U := by
    rw [← measure_union h2 hVm, ← measure_preimage_add_right volume (-(ξ • n)) U]
    exact measure_mono h1
  have h4 : U ⊆ {z | (-b ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ b) ∧ l₀ - ξ ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ l₀} ∪ V := by
    rintro z ⟨g1, g2, g3⟩
    rcases le_total l₀ (lvl z₀ φ z) with g4 | g4
    · exact Or.inr ⟨g1, g2, g4⟩
    · exact Or.inl ⟨abs_le.1 g2, g3, g4⟩
  have h5 := h3.trans ((measure_mono h4).trans (measure_union_le _ _))
  rw [rect_area z₀ φ (by linarith) (by linarith)] at h5
  refine (ENNReal.le_of_add_le_add_right hVf h5).trans (le_of_eq ?_)
  congr 1
  ring

end Mv

end

end Exchange

end E99Hoop
