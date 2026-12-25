module

public import E99Hoop.Sound.Arc
public import E99Hoop.Sound.CoverBase

@[expose] public section

/-!
# The b-lines: `lineBLemma` (push HSOUND, helper LINEB)

`α` and `A₂` are fixed, `A₁ = s` varies, `A₃ = 180° - s - A₂` (`cert/CERT_READY.md`, 3 and 4). The turn `ω` is fixed, so only the corner between the
sides 1 and 3 runs on the circle; the centre moves by minus half of it. Then the midpoints of the sides 1 and 3 stand still, their directions
turn with speed 1, and side 2 moves rigidly with speed `R` and acceleration `2R`.

* `bPath`: `B` with `cos B = R·sin A` along `A = a + σs`, `σ = ±1`, and the cost of such a side, for `R < 1` and for `R = 1`;
* `half_sum`: the midpoint of a chord; `excess_eq`: the excess along the line;
* `lineBLemma`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

namespace LineBH

/-- What `R < 1` adds to the cost `4·s0` of a side with a resting midpoint. -/
def K (C : StepConst) (R : ℝ) : ℝ := if R < 1 then max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0

theorem boundB_eq (C : StepConst) (R : ℝ) :
    boundB C R = 2 * (4 * C.s0 + K C R) + 8 * C.a02 * R ^ 2 + 8 * C.a01 * R := by
  rw [boundB, K]
  split_ifs <;> ring

theorem cost_le {s0 l0 a11 u q b : ℝ} (hl : 0 ≤ l0) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hb : b ≤ q * (1 / u)) :
    s0 * (2 * (1 + (1 - q))) + 4 * a11 * q + l0 * b ≤ 4 * s0 + max 0 (l0 / u - (2 * s0 - 4 * a11)) := by
  have h1 := mul_le_mul_of_nonneg_left hb hl
  have h4 := mul_le_mul_of_nonneg_left (le_max_right 0 (l0 / u - (2 * s0 - 4 * a11))) hq0
  have h5 := mul_le_mul_of_nonneg_right hq1 (le_max_left 0 (l0 / u - (2 * s0 - 4 * a11)))
  have h6 : l0 * (q * (1 / u)) = q * (l0 / u) := by ring
  rw [h6] at h1
  linarith

/-- `B` with `cos B = R·sin A` along `A = a + σs`, and the cost of a side with a resting midpoint whose direction turns with speed 1. -/
theorem bPath {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {R : ℝ} (h0 : 0 < R) (h1 : R ≤ 1) (a σ : ℝ) (hσ : σ ^ 2 = 1) :
    ∃ B B1 B2 : ℝ → ℝ, Path2 Set.univ B B1 B2 ∧
      (∀ s : ℝ, 0 < a + σ * s → a + σ * s < π → |B s| < π / 2 ∧ Real.cos (B s) = R * Real.sin (a + σ * s)) ∧
      ∀ s : ℝ, C.s0 * (2 * (1 + B1 s ^ 2)) + 4 * C.a11 * |1 - B1 s ^ 2| + C.l0 * |B2 s| ≤ 4 * C.s0 + K C R := by
  obtain ⟨-, hl, -⟩ := Tree_.s0_nonneg hC
  rcases h1.lt_or_eq with h | h
  · have hc := ((Path2.lin (I := Set.univ) a σ).sin).const_smul R
    have hsq : ∀ s : ℝ, (R * Real.sin (a + σ * s)) ^ 2 ≤ R ^ 2 := fun s => by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg R) (Real.sin_sq_le_one _)
    have hR : 0 < 1 - R ^ 2 := by nlinarith
    have hlt : ∀ s ∈ (Set.univ : Set ℝ), |R • Real.sin (a + σ * s)| < 1 := fun s _ => by
      rw [smul_eq_mul, ← sq_lt_one_iff_abs_lt_one]
      linarith [hsq s]
    refine ⟨_, _, _, arccos_path hc hlt, fun s p0 p1 => ?_, fun s => ?_⟩
    · have hp : 0 < R * Real.sin (a + σ * s) := mul_pos h0 (Real.sin_pos_of_pos_of_lt_pi p0 p1)
      have h2 := abs_lt.1 (hlt s trivial)
      simp only [smul_eq_mul] at h2 ⊢
      refine ⟨?_, Real.cos_arccos h2.1.le h2.2.le⟩
      rw [abs_of_nonneg (Real.arccos_nonneg _)]
      exact Real.arccos_lt_pi_div_two.2 hp
    · have h2 := hsq s
      have h3 := Real.sin_sq_add_cos_sq (a + σ * s)
      have h4 : |R * Real.sin (a + σ * s)| ≤ 1 := by
        have := hlt s trivial
        rw [smul_eq_mul] at this
        exact this.le
      simp only [smul_eq_mul, zero_mul, zero_sub]
      generalize Real.sin (a + σ * s) = S at *
      generalize Real.cos (a + σ * s) = c at *
      have hv : 0 < 1 - (R * S) ^ 2 := by linarith
      have hr : 0 < √(1 - (R * S) ^ 2) := Real.sqrt_pos.2 hv
      have hu : 0 < √(1 - R ^ 2) := Real.sqrt_pos.2 hR
      have hur : √(1 - R ^ 2) ≤ √(1 - (R * S) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have e1 : (R * (σ * c)) ^ 2 / (1 - (R * S) ^ 2) = 1 - (1 - R ^ 2) / (1 - (R * S) ^ 2) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hv.ne']
        linear_combination (R ^ 2 * c ^ 2) * hσ + R ^ 2 * h3
      have q0 : 0 ≤ (1 - R ^ 2) / (1 - (R * S) ^ 2) := by positivity
      have q1 : (1 - R ^ 2) / (1 - (R * S) ^ 2) ≤ 1 := by
        rw [div_le_one hv]
        linarith
      have e2 : (-(R * (σ * c) / √(1 - (R * S) ^ 2))) ^ 2 = 1 - (1 - R ^ 2) / (1 - (R * S) ^ 2) := by
        rw [neg_sq, div_pow, Real.sq_sqrt hv.le, e1]
      rw [e2, e1, K, if_pos h]
      generalize (1 - R ^ 2) / (1 - (R * S) ^ 2) = q at *
      have e3 : -((R * -(σ ^ 2 * S) + R * S * (1 - q)) / √(1 - (R * S) ^ 2)) = q * (R * S / √(1 - (R * S) ^ 2)) := by
        rw [hσ]
        ring
      rw [e3, sub_sub_cancel, abs_of_nonneg q0]
      refine cost_le hl q0 q1 ?_
      rw [abs_mul, abs_of_nonneg q0, abs_div, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one h4 hu hur) q0
  · subst h
    refine ⟨_, _, _, Path2.lin (a - π / 2) σ, fun s p0 p1 => ⟨?_, ?_⟩, fun s => ?_⟩
    · rw [abs_lt]
      constructor <;> linarith
    · rw [show a - π / 2 + σ * s = a + σ * s - π / 2 by ring, Real.cos_sub_pi_div_two, one_mul]
    · simp only [hσ, K, lt_irrefl, if_false, sub_self, abs_zero, mul_zero, add_zero]
      linarith

/-- The midpoint of the chord between the angles `θ` and `θ + 2A`. -/
theorem half_sum (R θ A : ℝ) : (R * Real.cos A) • e (θ + A) = (R / 2) • (e θ + e (θ + 2 * A)) := by
  have key : ∀ φ : ℝ, (R * Real.cos A) • e φ = (R / 2) • (e (φ - A) + e (φ + A)) := by
    intro φ
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.sin_add]
      ring
  have h := key (θ + A)
  rwa [show θ + A - A = θ by ring, show θ + A + A = θ + 2 * A by ring] at h

/-- The excess along the line, as one cosine. -/
theorem excess_eq (α A₂ s : ℝ) : excess α s A₂ =
    (circR α ^ 2 * Real.sin A₂) • Real.cos (A₂ - π + 2 * s) + (circR α ^ 2 * Real.sin A₂ * Real.cos A₂ - √3 / 4) := by
  have h1 : Real.sin (π - s - A₂) = Real.sin (s + A₂) := by rw [show π - s - A₂ = π - (s + A₂) by ring, Real.sin_pi_sub]
  have h2 : Real.cos (A₂ - π + 2 * s) = -(Real.cos s * Real.cos (s + A₂) - Real.sin s * Real.sin (s + A₂)) := by
    rw [show A₂ - π + 2 * s = s + (s + A₂) - π by ring, Real.cos_sub_pi, Real.cos_add s (s + A₂)]
  have h3 : Real.cos A₂ = Real.cos (s + A₂) * Real.cos s + Real.sin (s + A₂) * Real.sin s := by
    rw [← Real.cos_sub, add_sub_cancel_left]
  rw [excess, h1, h2, smul_eq_mul]
  linear_combination (-(circR α ^ 2 * Real.sin A₂)) * h3

/-- The centre at the parameter `s`: it moves by minus half of the way of the corner between the sides 1 and 3, and is `O` at `s = x`. -/
def ctr (R ω A₂ x : ℝ) (O : ℝ²) (s : ℝ) : ℝ² :=
  O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (-(R / 2)) • e (ω + 2 * (π - A₂) + -2 * s)

theorem ctr_self (R ω A₂ x : ℝ) (O : ℝ²) : ctr R ω A₂ x O x = O := by
  rw [ctr, show ω + 2 * (π - A₂) + -2 * x = ω + 2 * (π - x - A₂) by ring]
  module

/-- **`F - ex` along a b-line** has two derivatives, the second at least `-boundB`. -/
theorem line_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {α A₂ p q : ℝ} (hα : π / 6 ≤ α) (hp : α ≤ p) (hpq : p < q)
    (hA : α ≤ A₂) (hq : q + A₂ + α ≤ π) (O : ℝ²) (ω x : ℝ) :
    ∃ S S1 S2 : ℝ → ℝ, Path2 Set.univ S S1 S2 ∧
      (∀ s : ℝ, p ≤ s → s ≤ q → S s = circSum (tablePhi ws) (ctr (circR α) ω A₂ x O s) ω α s (π - s - A₂) - excess α s A₂) ∧
      ∀ s ∈ Set.Ioo p q, -boundB C (circR α) ≤ S2 s := by
  have hpi := Real.pi_pos
  have shape : ∀ s : ℝ, p ≤ s → s ≤ q → AngleShape α s A₂ (π - s - A₂) := fun s h0 h1 =>
    ⟨hα, by linarith, hA, by linarith, by ring⟩
  obtain ⟨hα3, -, hR0, hR1, -⟩ := (shape p le_rfl hpq.le).basic
  obtain ⟨-, ⟨d0, d1⟩, -⟩ := (shape p le_rfl hpq.le).side
  obtain ⟨-, -, vb2, cb2⟩ := arccos_side d0 d1
  generalize hRR : circR α = R at *
  obtain ⟨b3, b31, b32, pb3, vb3, kb3⟩ := bPath hC hR0 hR1 (π - A₂) (-1) (by norm_num)
  obtain ⟨b1, b11, b12, pb1, vb1, kb1⟩ := bPath hC hR0 hR1 0 1 (by norm_num)
  have hO := ((Path2.const (I := Set.univ) (O + (R / 2) • e (ω + 2 * (π - x - A₂)))).add
    (((Path2.lin (I := Set.univ) (ω + 2 * (π - A₂)) (-2)).e).const_smul (-(R / 2)))).add
    (Path2.const ((R * Real.cos A₂) • e (ω + 2 * (π - A₂) + A₂)))
  obtain ⟨F1, F2, hF, -, bF⟩ := sideVal_path hC
    (Path2.const (I := Set.univ) (O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (R / 2) • e ω)) (Path2.lin (ω + π - A₂ + π / 2) (-1)) pb3
  obtain ⟨G1, G2, hG, -, bG⟩ := sideVal_path hC
    (Path2.const (I := Set.univ) (O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (R / 2) • e (ω + 2 * (π - A₂))))
    (Path2.lin (ω + 2 * (π - A₂) + π / 2) (-1)) pb1
  obtain ⟨H1, H2, hH, bH, -⟩ := sideVal_path hC hO
    (Path2.const (I := Set.univ) (ω + 2 * (π - A₂) + A₂ + π / 2)) (Path2.const (Real.arccos (R * Real.sin A₂)))
  have hX := (((Path2.lin (I := Set.univ) (A₂ - π) 2).cos).const_smul (R ^ 2 * Real.sin A₂)).add
    (Path2.const (R ^ 2 * Real.sin A₂ * Real.cos A₂ - √3 / 4))
  refine ⟨_, _, _, ((hF.add hG).add hH).sub hX, fun s h0 h1 => ?_, fun s hs => ?_⟩
  · have w3 := vb3 s (by linarith) (by linarith)
    have w1 := vb1 s (by linarith) (by linarith)
    rw [show π - A₂ + -1 * s = π - s - A₂ by ring, ← hRR] at w3
    rw [show 0 + 1 * s = s by ring, ← hRR] at w1
    rw [← hRR] at vb2 cb2
    rw [excess_eq, circSum_sides ws _ ω α (by ring : s + A₂ + (π - s - A₂) = π) w1.1 vb2 w3.1 w1.2 cb2 w3.2, hRR,
      half_sum R ω (π - s - A₂), half_sum R (ω + 2 * (π - s - A₂)) s, show ω + 2 * (π - s - A₂) + 2 * s = ω + 2 * (π - A₂) by ring,
      show ω + 2 * (π - s - A₂) = ω + 2 * (π - A₂) + -2 * s by ring,
      show ω + (π - s - A₂) + π / 2 = ω + π - A₂ + π / 2 + -1 * s by ring,
      show ω + 2 * (π - A₂) + -2 * s + s + π / 2 = ω + 2 * (π - A₂) + π / 2 + -1 * s by ring]
    have k3 : ctr R ω A₂ x O s + (R / 2) • (e ω + e (ω + 2 * (π - A₂) + -2 * s)) =
        O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (R / 2) • e ω := by
      rw [ctr]
      module
    have k1 : ctr R ω A₂ x O s + (R / 2) • (e (ω + 2 * (π - A₂) + -2 * s) + e (ω + 2 * (π - A₂))) =
        O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (R / 2) • e (ω + 2 * (π - A₂)) := by
      rw [ctr]
      module
    rw [k3, k1]
    rfl
  · have f := bF s rfl
    have g := bG s rfl
    have h := bH s
    have f' := kb3 s
    have g' := kb1 s
    have n1 : ‖(0 : ℝ²) + -(R / 2) • (-2 : ℝ) • J (e (ω + 2 * (π - A₂) + -2 * s)) + 0‖ = R := by
      rw [zero_add, add_zero, smul_smul, norm_Je_mul, show -(R / 2) * -2 = R by ring, abs_of_pos hR0]
    have n2 : ‖(0 : ℝ²) + -(R / 2) • ((0 : ℝ) • J (e (ω + 2 * (π - A₂) + -2 * s)) - (-2 : ℝ) ^ 2 • e (ω + 2 * (π - A₂) + -2 * s)) + 0‖ =
        2 * R := by
      rw [zero_add, add_zero, zero_smul, zero_sub, smul_neg, norm_neg, smul_smul, norm_e_mul, show -(R / 2) * (-2) ^ 2 = -(2 * R) by ring,
        abs_neg, abs_of_pos (by linarith)]
    simp only [n1, n2] at h
    simp only [neg_one_sq, norm_zero, mul_zero, add_zero] at f g
    have h' : |H2 s| ≤ 8 * C.a02 * R ^ 2 + 8 * C.a01 * R := h.trans (le_of_eq (by simp; ring))
    have f1 := (abs_le.1 (f.trans f')).1
    have g1 := (abs_le.1 (g.trans g')).1
    have h1 := (abs_le.1 h').1
    have hsin : 0 ≤ Real.sin A₂ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hcos : Real.cos (A₂ - π + 2 * s) ≥ 0 :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hex : 0 ≤ R ^ 2 * Real.sin A₂ * Real.cos (A₂ - π + 2 * s) := by positivity
    rw [boundB_eq]
    simp only [smul_eq_mul]
    linarith

end LineBH

open LineBH

/-- **The b-lines.** -/
theorem lineBLemma {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : LineBLemma ws C := by
  intro α A₂ p q m₀ m₁ hα hp hpq hA hq c0 c1 x hx0 hx1 O ω
  obtain ⟨S, S1, S2, hS, val, low⟩ := line_path hC hα hp hpq hA hq O ω x
  have main := Path2.le_interp hpq (fun s _ => (hS.d1 s trivial).continuousAt.continuousWithinAt) (hS.mono (Set.subset_univ _)) low x hx0 hx1
  have hw : 0 < q - p := by linarith
  have e0 : S p ≤ -m₀ := by
    rw [val p le_rfl hpq.le]
    linarith [c0 (ctr (circR α) ω A₂ x O p) ω]
  have e1 : S q ≤ -m₁ := by
    rw [val q hpq.le le_rfl]
    linarith [c1 (ctr (circR α) ω A₂ x O q) ω]
  have ex := val x hx0 hx1
  rw [ctr_self] at ex
  have h2 : ((q - x) * S p + (x - p) * S q) / (q - p) ≤ -(((q - x) * m₀ + (x - p) * m₁) / (q - p)) := by
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ hw.le
    have a0 := mul_le_mul_of_nonneg_left e0 (by linarith : 0 ≤ q - x)
    have a1 := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ x - p)
    linarith
  linarith

end

end E99Hoop.Sound
