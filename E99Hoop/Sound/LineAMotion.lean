module

public import E99Hoop.Sound.Arc

@[expose] public section

/-!
# The a-lines: a short side in motion, and the excess (push HSOUND, helper LINEA)

* `short_side`: a side whose direction turns with speed 1 while its midpoint runs on `m₃ ± d(s)·e(…)`, a direction that also turns with speed 1:
  the second derivative is at most `sideCost`;
* `excess_path`: the second derivative of `2·c·d·sin(s + 2a)`, and its upper bound in `boundA`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.LineAH

noncomputable section

theorem norm_frame (x y t : ℝ) : ‖x • e t + y • J (e t)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, J_zero_coord, J_one_coord]
  linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq t

/-- The arithmetic: the bound of `sideVal_path` grows with its ingredients into `sideCost`. -/
theorem cost_le {C : StepConst} (h0 : 0 ≤ C.s0) (hl : 0 ≤ C.l0) (h11 : 0 ≤ C.a11) (h02 : 0 ≤ C.a02) (h01 : 0 ≤ C.a01)
    {c c1 c2 d d1 d2 c' H K D H' K' n1 n2 : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (hc' : 0 < 1 - c' ^ 2) (hH : |c1| ≤ H) (hk : 0 ≤ c2) (hK : c2 ≤ K)
    (hd : 0 ≤ d) (hD : d ≤ D) (hH' : |d1| ≤ H') (hk' : 0 ≤ d2) (hK' : d2 ≤ K') (e1 : n1 ^ 2 = d ^ 2 + d1 ^ 2)
    (e2 : n2 ^ 2 = (d2 - d) ^ 2 + 4 * d1 ^ 2) :
    C.s0 * (2 * (1 + (-(c1 / √(1 - c ^ 2))) ^ 2)) + 8 * C.a02 * n1 ^ 2 +
      4 * C.a11 * √(2 * (1 + (-(c1 / √(1 - c ^ 2))) ^ 2) * (2 * n1 ^ 2 + 2 * (1 + (-(c1 / √(1 - c ^ 2))) ^ 2) / 4)) +
      C.l0 * |-((c2 + c * (c1 ^ 2 / (1 - c ^ 2))) / √(1 - c ^ 2))| + 4 * C.a01 * n2 ≤ sideCost C c' H K D H' K' := by
  have g : 1 - c' ^ 2 ≤ 1 - c ^ 2 := by nlinarith
  have g0 : 0 < 1 - c ^ 2 := lt_of_lt_of_le hc' g
  have r0 : 0 < √(1 - c' ^ 2) := Real.sqrt_pos.2 hc'
  have r1 : √(1 - c' ^ 2) ≤ √(1 - c ^ 2) := Real.sqrt_le_sqrt g
  have s1 : c1 ^ 2 ≤ H ^ 2 := by
    rw [← sq_abs]
    gcongr
  have s2 : d1 ^ 2 ≤ H' ^ 2 := by
    rw [← sq_abs]
    gcongr
  have hK0 : 0 ≤ K := hk.trans hK
  have hc0 : 0 ≤ c' := hc.trans hcc
  have hε : c1 ^ 2 / (1 - c ^ 2) ≤ H ^ 2 / (1 - c' ^ 2) := by gcongr
  have hε0 : 0 ≤ c1 ^ 2 / (1 - c ^ 2) := by positivity
  have b1 : (-(c1 / √(1 - c ^ 2))) ^ 2 = c1 ^ 2 / (1 - c ^ 2) := by rw [neg_sq, div_pow, Real.sq_sqrt g0.le]
  have b2 : |-((c2 + c * (c1 ^ 2 / (1 - c ^ 2))) / √(1 - c ^ 2))| ≤ (K + c' * (H ^ 2 / (1 - c' ^ 2))) / √(1 - c' ^ 2) := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    gcongr
  have v1 : n1 ^ 2 ≤ D ^ 2 + H' ^ 2 := by
    rw [e1]
    gcongr
  have v2 : n2 ≤ √(max D K' ^ 2 + 4 * H' ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [e2]
    have h5 : (d2 - d) ^ 2 ≤ max D K' ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · linarith [le_max_left D K']
      · linarith [le_max_right D K']
    linarith
  rw [b1]
  simp only [sideCost]
  generalize c1 ^ 2 / (1 - c ^ 2) = ε at *
  generalize H ^ 2 / (1 - c' ^ 2) = ε' at *
  have hn := sq_nonneg n1
  have hε1 : 0 ≤ ε' := hε0.trans hε
  gcongr

/-- **A short side in motion.** -/
theorem short_side {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m₃ : ℝ²) {ρ σ τ : ℝ} (hρ : ρ ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hτ : τ ^ 2 = 1) (t₀ θ₀ : ℝ) {I : Set ℝ} {c c1 c2 d d1 d2 : ℝ → ℝ} (hc : Path2 I c c1 c2) (hd : Path2 I d d1 d2) {c' H K D H' K' : ℝ}
    (hc' : 0 < 1 - c' ^ 2) (h1 : ∀ s ∈ I, 0 ≤ c s ∧ c s ≤ c') (h2 : ∀ s ∈ I, |c1 s| ≤ H) (h3 : ∀ s ∈ I, 0 ≤ c2 s ∧ c2 s ≤ K)
    (k1 : ∀ s ∈ I, 0 ≤ d s ∧ d s ≤ D) (k2 : ∀ s ∈ I, |d1 s| ≤ H') (k3 : ∀ s ∈ I, 0 ≤ d2 s ∧ d2 s ≤ K') :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => sideVal ws (m₃ + (ρ * d s) • e (θ₀ + τ * s)) (t₀ + σ * s) (Real.arccos (c s))) F1 F2 ∧
      ∀ s ∈ I, |F2 s| ≤ sideCost C c' H K D H' K' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := StepBounds.nonneg hC
  have hs0 : 0 ≤ C.s0 := by rw [StepConst.s0]; positivity
  have hl0 : 0 ≤ C.l0 := by rw [StepConst.l0]; positivity
  have hB := arccos_path hc fun s hs => by
    obtain ⟨h5, h6⟩ := h1 s hs
    refine (sq_lt_one_iff_abs_lt_one (c s)).1 ?_
    nlinarith
  have hm := (Path2.const (I := I) m₃).add ((hd.const_smul ρ).smul (Path2.e (Path2.lin (I := I) θ₀ τ)))
  obtain ⟨F1, F2, hF, hb, -⟩ := sideVal_path hC hm (Path2.lin (I := I) t₀ σ) hB
  refine ⟨F1, F2, hF.congr' fun s => rfl, fun s hs => (hb s).trans ?_⟩
  have e1 : ‖(0 : ℝ²) + ((ρ • d s) • τ • J (e (θ₀ + τ * s)) + (ρ • d1 s) • e (θ₀ + τ * s))‖ ^ 2 = d s ^ 2 + d1 s ^ 2 := by
    rw [zero_add, add_comm, smul_smul, norm_frame]
    simp only [smul_eq_mul]
    linear_combination (d1 s ^ 2 + d s ^ 2 * τ ^ 2) * hρ + d s ^ 2 * hτ
  have e2 : ‖(0 : ℝ²) + ((ρ • d s) • ((0 : ℝ) • J (e (θ₀ + τ * s)) - τ ^ 2 • e (θ₀ + τ * s)) + (2 * ρ • d1 s) • τ • J (e (θ₀ + τ * s)) +
      (ρ • d2 s) • e (θ₀ + τ * s))‖ ^ 2 = (d2 s - d s) ^ 2 + 4 * d1 s ^ 2 := by
    have e3 : (0 : ℝ²) + ((ρ • d s) • ((0 : ℝ) • J (e (θ₀ + τ * s)) - τ ^ 2 • e (θ₀ + τ * s)) + (2 * ρ • d1 s) • τ • J (e (θ₀ + τ * s)) +
        (ρ • d2 s) • e (θ₀ + τ * s)) = (ρ * (d2 s - d s)) • e (θ₀ + τ * s) + (2 * ρ * d1 s * τ) • J (e (θ₀ + τ * s)) := by
      rw [hτ]
      simp only [smul_eq_mul]
      module
    rw [e3, norm_frame]
    linear_combination ((d2 s - d s) ^ 2 + 4 * d1 s ^ 2 * τ ^ 2) * hρ + 4 * d1 s ^ 2 * hτ
  have key := cost_le hs0 hl0 n3 n4 n5 (h1 s hs).1 (h1 s hs).2 hc' (h2 s hs) (h3 s hs).1 (h3 s hs).2 (k1 s hs).1 (k1 s hs).2 (k2 s hs)
    (k3 s hs).1 (k3 s hs).2 e1 e2
  rw [hσ]
  exact key

/-- **The excess in motion:** half lengths `c`, `d` with `c' = -h`, `d' = -k`. -/
theorem excess_path (s : ℝ) {I : Set ℝ} {c h c2 d k d2 : ℝ → ℝ} (hc : Path2 I c (fun a : ℝ => -h a) c2) (hd : Path2 I d (fun a : ℝ => -k a) d2)
    {c' H K D H' K' μ : ℝ} (h1 : ∀ a ∈ I, 0 ≤ c a ∧ c a ≤ c') (h2 : ∀ a ∈ I, 0 ≤ h a ∧ h a ≤ H) (h3 : ∀ a ∈ I, 0 ≤ c2 a ∧ c2 a ≤ K)
    (k1 : ∀ a ∈ I, 0 ≤ d a ∧ d a ≤ D) (k2 : ∀ a ∈ I, 0 ≤ k a ∧ k a ≤ H') (k3 : ∀ a ∈ I, 0 ≤ d2 a ∧ d2 a ≤ K')
    (hs : ∀ a ∈ I, 0 ≤ Real.sin (s + 2 * a)) (hμ : ∀ a ∈ I, μ ≤ Real.cos (s + 2 * a)) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun a : ℝ => 2 * (c a * d a * Real.sin (s + 2 * a)) - √3 / 4) F1 F2 ∧
      ∀ a ∈ I, F2 a ≤ 2 * (K * D + 2 * H * H' + c' * K') + 8 * (H * D + c' * H') * max 0 (-μ) := by
  have hp := (((hc.mul hd).mul (Path2.sin (Path2.lin (I := I) s 2))).const_smul 2).sub (Path2.const (I := I) (√3 / 4))
  refine ⟨_, _, hp.congr' fun a => rfl, fun a ha => ?_⟩
  obtain ⟨a1, a2⟩ := h1 a ha
  obtain ⟨a3, a4⟩ := h2 a ha
  obtain ⟨a5, a6⟩ := h3 a ha
  obtain ⟨b1, b2⟩ := k1 a ha
  obtain ⟨b3, b4⟩ := k2 a ha
  obtain ⟨b5, b6⟩ := k3 a ha
  have s0 := hs a ha
  have s1 := Real.sin_le_one (s + 2 * a)
  have hm : -Real.cos (s + 2 * a) ≤ max 0 (-μ) := (neg_le_neg (hμ a ha)).trans (le_max_right _ _)
  have hm0 : 0 ≤ max 0 (-μ) := le_max_left _ _
  simp only [smul_eq_mul]
  generalize Real.sin (s + 2 * a) = S at *
  generalize Real.cos (s + 2 * a) = X at *
  generalize max 0 (-μ) = Y at *
  have c0 := a1.trans a2
  have c1 := a3.trans a4
  have c2' := a5.trans a6
  have d0 := b1.trans b2
  have d1 := b3.trans b4
  have d2' := b5.trans b6
  have z1 : (c2 a * d a + 2 * h a * k a + c a * d2 a) * S ≤ (K * D + 2 * H * H' + c' * K') * 1 := by gcongr
  have z2 : (h a * d a + c a * k a) * -X ≤ (H * D + c' * H') * Y :=
    (mul_le_mul_of_nonneg_left hm (by positivity)).trans (by gcongr)
  have z3 : 0 ≤ c a * d a * S := by positivity
  linarith

end

end E99Hoop.Sound.LineAH
