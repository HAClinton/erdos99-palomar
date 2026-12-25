module

public import E99Hoop.Lattice.Start
public import E99Hoop.Lattice.Explicit

@[expose] public section

/-!
# One lattice on a clean disk: the induction over scales, and D2 on a tenth of the disk (`LDTWO:SCALES`, `LDTWO:D2`; Lean push HD2)

- `good_scale`: there are absolute `c`, `C` such that for `ε ≤ 1`, if the triangulation is clean on `B(x, R)`, `R ≥ C/ε`, and the excess on `B(x, t)` is at most
  `cε²t` for all `1 ≤ t ≤ R`, then some unit lattice fits on its net of size `R` round `x` with errors that add up to at most `εR²`.
  The start is at `R ≈ c₇/κ`, `κ = c₉ε`; each step enlarges `R` by the factor 1.01 and resets the error to `Cκ`.
- `coreD2`: with a centre that is good at all scales, Theorem D2 on the disk of a tenth of the radius, `ϑ = c(σε)²`, `H₀ = C/(σε)`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

theorem GoodOn.mono {Y : Set ℝ²} {θ : ℝ} {o : ℝ²} {A : Finset ℝ²} {m m' : ℝ} (h : GoodOn Y θ o A m) (hm : m ≤ m') : GoodOn Y θ o A m' :=
  let ⟨D, h1, h2⟩ := h
  ⟨D, h1, h2.trans hm⟩

/-- **The induction over scales.** -/
theorem good_scale : ∃ c > 0, ∃ C' > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ R : ℝ, C' / ε ≤ R → ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (x : ℝ²),
    Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
    CleanOn 𝒯 (Metric.closedBall x R) → (∀ t, 1 ≤ t → t ≤ R → exMeet 𝒯 (Metric.closedBall x t) ≤ c * ε ^ 2 * t) →
    ∃ (θ : ℝ) (o : ℝ²), GoodOn Y θ o (net θ x R) (ε * R ^ 2) := by
  obtain ⟨ε₁, hε₁, Λ₁, hΛ₁, hconc⟩ := conc_step
  obtain ⟨Λ₂, hΛ₂, Ca, hCa, hstart⟩ := start_fit
  set c₇ : ℝ := min 1 (ε₁ / (Ca + 1)) with hc₇
  have c0 : 0 < c₇ := by positivity
  have c1 : c₇ ≤ 1 := min_le_left _ _
  have c2 : Ca * c₇ ≤ ε₁ := by
    have h1 : c₇ ≤ ε₁ / (Ca + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨C, κ₀, hC, hκ₀, hstep⟩ := hconc (2 / c₇) (by rw [le_div_iff₀ c0]; linarith)
  obtain ⟨c₉, hc₉, j1, j2, j3, j4⟩ : ∃ c₉ > 0, c₉ ≤ κ₀ ∧ c₉ ≤ ε₁ / (C + 1) ∧ c₉ ≤ 1 / (C + 1) ∧ c₉ ≤ c₇ / 4000 :=
    ⟨min κ₀ (min (ε₁ / (C + 1)) (min (1 / (C + 1)) (c₇ / 4000))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  rw [le_div_iff₀ (by positivity)] at j2 j3
  refine ⟨c₉ ^ 2 / (Λ₁ + Λ₂), by positivity, c₇ / c₉, by positivity, ?_⟩
  intro ε hε hε1
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = c₉ * ε := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have k0 : κ ≤ c₉ := by
    rw [hκdef]
    exact mul_le_of_le_one_right hc₉.le hε1
  have k1 : κ ≤ κ₀ := k0.trans j1
  have k2 : C * κ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_left k0 hC
    linarith
  have k3 : C * κ ≤ ε := by
    calc C * κ = C * c₉ * ε := by rw [hκdef]; ring
      _ ≤ 1 * ε := by
        have : C * c₉ ≤ 1 := by linarith
        gcongr
      _ = ε := one_mul _
  have k4 : κ ≤ c₇ / 4000 := k0.trans j4
  set a : ℝ := c₇ / κ with ha
  have ha4 : 4000 ≤ a := by
    rw [ha, le_div_iff₀ hκ]
    linarith
  have haκ : κ * a = c₇ := by rw [ha]; field_simp
  intro R hR Y 𝒯 x hY hD hcl hex
  have hR' : a ≤ R := by
    refine le_trans (le_of_eq ?_) hR
    rw [ha, hκdef, div_div]
  -- the hypotheses at a smaller scale
  have hcls : ∀ r ≤ R, CleanOn 𝒯 (Metric.closedBall x r) := fun r hr => WB.CleanOn.mono hcl (Metric.closedBall_subset_closedBall hr)
  have hexs : ∀ r, 1 ≤ r → r ≤ R → (Λ₁ + Λ₂) * exMeet 𝒯 (Metric.closedBall x r) ≤ κ ^ 2 * r := fun r h1 hr => by
    have := mul_le_mul_of_nonneg_left (hex r h1 hr) (show 0 ≤ Λ₁ + Λ₂ by positivity)
    refine this.trans (le_of_eq ?_)
    rw [hκdef]
    field_simp
  have hx1 : ∀ r, 1 ≤ r → r ≤ R → Λ₁ * exMeet 𝒯 (Metric.closedBall x r) ≤ κ ^ 2 * r := fun r h1 hr => by
    have h2 := exMeet_nonneg (hcls r hr)
    have := hexs r h1 hr
    have := mul_nonneg hΛ₂.le h2
    linarith
  have hx2 : ∀ r, 1 ≤ r → r ≤ R → Λ₂ * exMeet 𝒯 (Metric.closedBall x r) ≤ κ ^ 2 * r := fun r h1 hr => by
    have h2 := exMeet_nonneg (hcls r hr)
    have := hexs r h1 hr
    have := mul_nonneg hΛ₁.le h2
    linarith
  -- one step from r to s = 1.01 r
  have step : ∀ s, a ≤ s → s ≤ R → (∃ (θ : ℝ) (o : ℝ²), GoodOn Y θ o (net θ x (100 / 101 * s)) (ε₁ * (100 / 101 * s) ^ 2)) →
      ∃ (θ : ℝ) (o : ℝ²), GoodOn Y θ o (net θ x s) (C * κ * s ^ 2) := by
    rintro s hs hsR ⟨θ, o, hg⟩
    have hs0 : 0 < s := by linarith
    obtain ⟨θ', o', h⟩ := hstep κ (100 / 101 * s) s hκ k1 (by
      have h1 : c₇ ≤ κ * s := by
        rw [← haκ]
        gcongr
      calc (1 : ℝ) ≤ 2 / c₇ * (100 / 101 * c₇) := by field_simp; norm_num
        _ ≤ 2 / c₇ * (100 / 101 * (κ * s)) := by gcongr
        _ = _ := by ring) (by linarith) hs0.le (by linarith) Y 𝒯 x θ o hY hD (hcls _ (by linarith)) (hx1 _ (by linarith) (by linarith)) hg
    refine ⟨θ', o', h.mono ?_⟩
    have h1 : (100 / 101 * s) ^ 2 ≤ s ^ 2 := by
      have : 100 / 101 * s ≤ s := by linarith
      gcongr
    calc C * (κ * (100 / 101 * s) ^ 2) ≤ C * (κ * s ^ 2) := by gcongr
      _ = _ := by ring
  have claim : ∀ k : ℕ, ∀ r, a / 2 ≤ r → r ≤ (101 / 100 : ℝ) ^ k * a → r ≤ R → ∃ (θ : ℝ) (o : ℝ²), GoodOn Y θ o (net θ x r) (ε₁ * r ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro r h1 h2 h3
      rw [pow_zero, one_mul] at h2
      have hr0 : 0 < r := by linarith
      obtain ⟨θ, o, h⟩ := hstart r (κ ^ 2 * r) (by linarith) (by positivity) Y 𝒯 x hY hD (hcls r h3) (hx2 r (by linarith) h3)
      refine ⟨θ, o, h.mono ?_⟩
      have h4 : κ * r ≤ c₇ := by
        rw [← haκ]
        gcongr
      have h5 : (κ * r) ^ 2 ≤ c₇ := by
        calc (κ * r) ^ 2 ≤ c₇ ^ 2 := by gcongr
          _ ≤ c₇ := by nlinarith
      calc Ca * (κ ^ 2 * r * r) * r ^ 2 = Ca * (κ * r) ^ 2 * r ^ 2 := by ring
        _ ≤ Ca * c₇ * r ^ 2 := by gcongr
        _ ≤ ε₁ * r ^ 2 := by gcongr
    | succ k ih =>
      intro r h1 h2 h3
      by_cases h4 : r ≤ (101 / 100 : ℝ) ^ k * a
      · exact ih r h1 h4 h3
      · rw [not_le] at h4
        have h5 : a ≤ r := by
          refine le_trans ?_ h4.le
          exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
        have h6 : 100 / 101 * r ≤ (101 / 100 : ℝ) ^ k * a := by
          rw [pow_succ] at h2
          linarith
        obtain ⟨θ, o, h⟩ := step r h5 h3 (ih (100 / 101 * r) (by linarith) h6 (by linarith))
        exact ⟨θ, o, h.mono (by gcongr)⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / a) (show (1 : ℝ) < 101 / 100 by norm_num)
  have hk' : R ≤ (101 / 100 : ℝ) ^ k * a := by
    rw [div_lt_iff₀ (by linarith)] at hk
    exact hk.le
  obtain ⟨θ, o, h⟩ := step R hR' le_rfl (claim k (100 / 101 * R) (by linarith) (by linarith) (by linarith))
  exact ⟨θ, o, h.mono (by gcongr)⟩

/-- **Theorem D2 on the disk of a tenth of the radius.** -/
theorem coreD2 : CoreD2Explicit := by
  obtain ⟨Cf, hCf, hfits⟩ := fitsOfGood
  obtain ⟨c₀, hc₀, H₁, hcentre⟩ := goodCentre
  obtain ⟨cg, hcg, Cg, hCg, hgood⟩ := good_scale
  refine ⟨c₀ * (cg / (Cf + 1) ^ 2), by positivity, |H₁| + 100 + 5 / 2 * (Cg * (Cf + 1)), by positivity, ?_⟩
  intro σ ε hσ hσ1 hε hε1 Y 𝒯 c H hH hY hD hcl hex
  have hs0 : 0 < σ * ε := by positivity
  have hs1 : σ * ε ≤ 1 := mul_le_one₀ hσ1 hε.le hε1
  have hs2 : 1 ≤ 1 / (σ * ε) := by rwa [le_div_iff₀ hs0, one_mul]
  have e1 : (|H₁| + 100 + 5 / 2 * (Cg * (Cf + 1))) / (σ * ε) = (|H₁| + 100) * (1 / (σ * ε)) + 5 / 2 * (Cg / (σ * ε / (Cf + 1))) := by field_simp
  have h0 : |H₁| + 100 ≤ (|H₁| + 100) * (1 / (σ * ε)) := le_mul_of_one_le_right (by positivity) hs2
  have hp : 0 < Cg / (σ * ε / (Cf + 1)) := by positivity
  rw [e1] at hH
  have h1 : H₁ ≤ H := by linarith [le_abs_self H₁]
  have h2 : 100 ≤ H := by linarith [abs_nonneg H₁]
  have h3 : 5 / 2 * (Cg / (σ * ε / (Cf + 1))) ≤ H := by linarith [abs_nonneg H₁]
  have h1' : σ * ε / (Cf + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨x, hx, hxt⟩ := hcentre Y 𝒯 c H (cg * (σ * ε / (Cf + 1)) ^ 2) (c₀ * (cg / (Cf + 1) ^ 2) * (σ * ε) ^ 2) h1 (by positivity) (by positivity)
    (le_of_eq (by field_simp)) hD hcl hex
  have hsub : Metric.closedBall x (2 / 5 * H) ⊆ Metric.closedBall c H := Metric.closedBall_subset_closedBall' (by linarith)
  obtain ⟨θ, o, hg⟩ := hgood (σ * ε / (Cf + 1)) (by positivity) h1' (2 / 5 * H) (by linarith) Y 𝒯 x hY hD (WB.CleanOn.mono hcl hsub) (fun t ht1 ht2 => hxt t ht1 (by linarith))
  have hF := hfits Y θ θ o x (2 / 5 * H) (3 / 20 * H) _ σ hY hσ (by linarith) hg
  refine ⟨θ, o, hF.mono (Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)) le_rfl ?_⟩
  rw [div_le_iff₀ hσ]
  have h4 : Cf / (Cf + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc Cf * (σ * ε / (Cf + 1) * (2 / 5 * H) ^ 2) = Cf / (Cf + 1) * (4 / 25 * (σ * ε * H ^ 2)) := by ring
    _ ≤ 1 * (4 / 25 * (σ * ε * H ^ 2)) := by gcongr
    _ ≤ ε * H ^ 2 * σ := by
      have : 0 ≤ σ * ε * H ^ 2 := by positivity
      linarith

end

end E99Hoop.Lat
