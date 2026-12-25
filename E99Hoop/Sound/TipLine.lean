module

public import E99Hoop.Sound.TipMotion

@[expose] public section

/-!
# Lines from the unit triangle: `TipLineLemma` (push HSOUND, helper TIP; `cert/CERT_READY.md`, 8 and 3)

Side 3 keeps its direction `ψ + 90°` and its midpoint `m`; the midpoints of sides 1 and 2 are then `m - c₂·e(ψ + A₁ - 90°)` and
`m - c₁·e(ψ - A₂ + 90°)` (`circSum_moved`). `tipLineLemma`: the walk from the unit triangle (`claim_unit`, margin 0) to `σ₁`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

namespace TipH

theorem mid_one (m : ℝ²) (R ψ A₁ A₂ : ℝ) :
    m - (R * Real.cos (π - A₁ - A₂)) • e ψ + (R * Real.cos A₁) • e (ψ + (π - A₂)) = m - (R * Real.sin A₂) • e (ψ + A₁ - π / 2) := by
  rw [show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.cos_pi_sub, show ψ + (π - A₂) = ψ - A₂ + π by ring, e_add_pi]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add, Real.cos_sub, Real.sin_add]
    ring
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add, Real.sin_sub, Real.sin_add]
    ring

theorem mid_two (m : ℝ²) (R ψ A₁ A₂ : ℝ) :
    m - (R * Real.cos (π - A₁ - A₂)) • e ψ + (R * Real.cos A₂) • e (ψ + (π + A₁)) = m - (R * Real.sin A₁) • e (ψ - A₂ + π / 2) := by
  rw [show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.cos_pi_sub, show ψ + (π + A₁) = ψ + A₁ + π by ring, e_add_pi]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add, Real.sin_sub, Real.cos_sub]
    ring
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add, Real.sin_add, Real.sin_sub, Real.cos_sub]
    ring

/-- The sum round the triangle, seen from the midpoint of side 3. -/
theorem circSum_moved (ws : List WaveCoef) (m : ℝ²) (ψ : ℝ) {α A₁ A₂ B₁ B₂ B₃ : ℝ}
    (h1 : |B₁| < π / 2) (h2 : |B₂| < π / 2) (h3 : |B₃| < π / 2) (c1 : Real.cos B₁ = circR α * Real.sin A₁)
    (c2 : Real.cos B₂ = circR α * Real.sin A₂) (c3 : Real.cos B₃ = circR α * Real.sin (π - A₁ - A₂)) :
    circSum (tablePhi ws) (m - (circR α * Real.cos (π - A₁ - A₂)) • e ψ) (ψ - (π - A₁ - A₂)) α A₁ (π - A₁ - A₂) =
      sideVal ws m (ψ + π / 2) B₃ + sideVal ws (m - (circR α * Real.sin A₂) • e (ψ + A₁ - π / 2)) (ψ + (π - A₂) + π / 2) B₁ +
        sideVal ws (m - (circR α * Real.sin A₁) • e (ψ - A₂ + π / 2)) (ψ + (π + A₁) + π / 2) B₂ := by
  rw [circSum_sides ws _ _ α (by ring : A₁ + A₂ + (π - A₁ - A₂) = π) h1 h2 h3 c1 c2 c3, ← mid_one, ← mid_two,
    show ψ - (π - A₁ - A₂) + (π - A₁ - A₂) = ψ by ring,
    show ψ - (π - A₁ - A₂) + 2 * (π - A₁ - A₂) + A₁ = ψ + (π - A₂) by ring,
    show ψ - (π - A₁ - A₂) + 2 * (π - A₁ - A₂) + 2 * A₁ + A₂ = ψ + (π + A₁) by ring, sub_add_cancel]

/-- `F - ex` along the motion. -/
def walk (ws : List WaveCoef) (m : ℝ²) (ψ t₁ t₂ s : ℝ) : ℝ :=
  sideVal ws m (ψ + π / 2) (Real.arccos (hc (1 - t₁ - t₂) s)) +
    sideVal ws (m - hc t₂ s • e (ψ + π / 3 - π / 2 + (t₁ - 1 / 3) * s)) (ψ + π - π / 3 + π / 2 + -(t₂ - 1 / 3) * s) (Real.arccos (hc t₁ s)) +
    sideVal ws (m - hc t₁ s • e (ψ - π / 3 + π / 2 + -(t₂ - 1 / 3) * s)) (ψ + π + π / 3 + π / 2 + (t₁ - 1 / 3) * s) (Real.arccos (hc t₂ s)) -
    (2 * (hc t₁ s * hc t₂ s * Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s)) - √3 / 4)

theorem walk_eq (ws : List WaveCoef) (m : ℝ²) (ψ : ℝ) {t₁ t₂ s : ℝ} (hs : s ∈ Ip) (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h3 : t₁ + t₂ ≤ 1) :
    circSum (tablePhi ws) (m - (circR (π / 3 - s / 3) * Real.cos (π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂))) • e ψ)
        (ψ - (π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂))) (π / 3 - s / 3) (π / 3 - s / 3 + s * t₁)
        (π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂)) -
      excess (π / 3 - s / 3) (π / 3 - s / 3 + s * t₁) (π / 3 - s / 3 + s * t₂) = walk ws m ψ t₁ t₂ s := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |Real.arccos (hc t s)| < π / 2 ∧ Real.cos (Real.arccos (hc t s)) = hc t s := by
    intro t t0 t1
    obtain ⟨⟨c0, c1⟩, -⟩ := rate_bounds hs t0 t1
    exact (arccos_side (by linarith) (by linarith)).2.2
  obtain ⟨a1, b1⟩ := key t₁ h1 (by linarith)
  obtain ⟨a2, b2⟩ := key t₂ h2 (by linarith)
  obtain ⟨a3, b3⟩ := key (1 - t₁ - t₂) (by linarith) (by linarith)
  have e3 : π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂) = π / 3 - s / 3 + s * (1 - t₁ - t₂) := by ring
  rw [circSum_moved ws m ψ a1 a2 a3 (by rw [b1, hc_eq hs]) (by rw [b2, hc_eq hs]) (by rw [b3, e3, hc_eq hs]), hc_eq hs, hc_eq hs, walk]
  have x1 : excess (π / 3 - s / 3) (π / 3 - s / 3 + s * t₁) (π / 3 - s / 3 + s * t₂) =
      2 * (hc t₁ s * hc t₂ s * Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s)) - √3 / 4 := by
    rw [excess, ← hc_eq hs t₁, ← hc_eq hs t₂, show π - (π / 3 - s / 3 + s * t₁) - (π / 3 - s / 3 + s * t₂) =
      π / 3 + (2 / 3 - t₁ - t₂) * s by ring]
    ring
  rw [x1, show ψ + (π / 3 - s / 3 + s * t₁) - π / 2 = ψ + π / 3 - π / 2 + (t₁ - 1 / 3) * s by ring,
    show ψ + (π - (π / 3 - s / 3 + s * t₂)) + π / 2 = ψ + π - π / 3 + π / 2 + -(t₂ - 1 / 3) * s by ring,
    show ψ - (π / 3 - s / 3 + s * t₂) + π / 2 = ψ - π / 3 + π / 2 + -(t₂ - 1 / 3) * s by ring,
    show ψ + (π + (π / 3 - s / 3 + s * t₁)) + π / 2 = ψ + π + π / 3 + π / 2 + (t₁ - 1 / 3) * s by ring]

/-- The second derivative along the motion. -/
theorem walk_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m : ℝ²) (ψ : ℝ) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (h23 : t₂ ≤ 1 - t₁ - t₂) : ∃ S1 S2 : ℝ → ℝ, Path2 Ip (walk ws m ψ t₁ t₂) S1 S2 ∧ ∀ s ∈ Ip, -boundTip C ≤ S2 s := by
  obtain ⟨h0, hl, h11, h02, h01⟩ := const_nonneg hC
  have h2 : 0 ≤ t₂ := h1.trans h12
  obtain ⟨F1, F2, hF, bF⟩ := fixed_side hC m (ψ + π / 2) (by linarith : 0 ≤ 1 - t₁ - t₂) (by linarith)
  obtain ⟨G1, G2, hG, bG⟩ := moving_side hC m (ψ + π / 3 - π / 2) (t₁ - 1 / 3) (ψ + π - π / 3 + π / 2) (-(t₂ - 1 / 3)) h1 (by linarith) h2
    (by linarith)
  obtain ⟨H1, H2, hH, bH⟩ := moving_side hC m (ψ - π / 3 + π / 2) (-(t₂ - 1 / 3)) (ψ + π + π / 3 + π / 2) (t₁ - 1 / 3) h2 (by linarith) h1
    (by linarith)
  obtain ⟨E1, E2, hE, bE⟩ := area_path h1 h12 h23
  refine ⟨_, _, ((hF.add hG).add hH).sub hE, fun s hs => ?_⟩
  have k1 := (abs_le.1 (bF s hs)).1
  have k2 := (abs_le.1 (bG s hs)).1
  have k3 := (abs_le.1 (bH s hs)).1
  have k4 := bE s hs
  have k5 := total_le h0 hl h11 h02 h01 h1 h12 h23
  linarith

end TipH

open TipH in
/-- **Lines from the unit triangle.** -/
theorem tipLineLemma {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : TipLineLemma ws C := by
  intro σ₁ t₁ t₂ m hσ hσ1 h1 h12 h23 hm σ s0 s1 O ω
  have h2 : 0 ≤ t₂ := h1.trans h12
  have h3 : t₁ + t₂ ≤ 1 := by linarith
  have hsub : ∀ s ∈ Set.Icc 0 σ₁, s ∈ Ip := fun s hs => ⟨hs.1, hs.2.trans hσ1⟩
  have hs : σ ∈ Ip := hsub σ ⟨s0, s1⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = π - (π / 3 - σ / 3 + σ * t₁) - (π / 3 - σ / 3 + σ * t₂) := ⟨_, rfl⟩
  -- the fixed direction and the fixed midpoint
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = ω + A := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ², M = O + (circR (π / 3 - σ / 3) * Real.cos A) • e ψ := ⟨_, rfl⟩
  obtain ⟨S1, S2, hS, bS⟩ := walk_path hC M ψ h1 h12 h23
  have hcont : ContinuousOn (walk ws M ψ t₁ t₂) (Set.Icc 0 σ₁) := fun s hs' =>
    (hS.d1 s (hsub s hs')).continuousAt.continuousWithinAt
  have h := Path2.le_interp hσ hcont (hS.mono fun s hs' => hsub s (Set.Ioo_subset_Icc_self hs'))
    (fun s hs' => bS s (hsub s (Set.Ioo_subset_Icc_self hs'))) σ s0 s1
  -- the ends
  have w0 : walk ws M ψ t₁ t₂ 0 ≤ 0 := by
    have hu : Claim (tablePhi ws) (π / 3 - 0 / 3) (π / 3 - 0 / 3 + 0 * t₁) (π / 3 - 0 / 3 + 0 * t₂) 0 := by
      rw [zero_div, sub_zero, zero_mul, zero_mul, add_zero]
      exact claim_unit ws
    rw [← walk_eq ws M ψ (hsub 0 ⟨le_refl 0, hσ.le⟩) h1 h2 h3]
    linarith [hu (M - (circR (π / 3 - 0 / 3) * Real.cos (π - (π / 3 - 0 / 3 + 0 * t₁) - (π / 3 - 0 / 3 + 0 * t₂))) • e ψ)
      (ψ - (π - (π / 3 - 0 / 3 + 0 * t₁) - (π / 3 - 0 / 3 + 0 * t₂)))]
  have w1 : walk ws M ψ t₁ t₂ σ₁ ≤ -m := by
    rw [← walk_eq ws M ψ (hsub σ₁ ⟨hσ.le, le_refl σ₁⟩) h1 h2 h3]
    linarith [hm (M - (circR (π / 3 - σ₁ / 3) * Real.cos (π - (π / 3 - σ₁ / 3 + σ₁ * t₁) - (π / 3 - σ₁ / 3 + σ₁ * t₂))) • e ψ)
      (ψ - (π - (π / 3 - σ₁ / 3 + σ₁ * t₁) - (π / 3 - σ₁ / 3 + σ₁ * t₂)))]
  have w2 := walk_eq ws M ψ hs h1 h2 h3
  rw [← hA] at w2 ⊢
  rw [show M - (circR (π / 3 - σ / 3) * Real.cos A) • e ψ = O by rw [hM, add_sub_cancel_right], show ψ - A = ω by rw [hψ]; ring] at w2
  have h4 : ((σ₁ - σ) * walk ws M ψ t₁ t₂ 0 + (σ - 0) * walk ws M ψ t₁ t₂ σ₁) / (σ₁ - 0) ≤ -(σ / σ₁ * m) := by
    rw [sub_zero, sub_zero, div_le_iff₀ hσ]
    have k1 := mul_nonneg (sub_nonneg.2 s1) (neg_nonneg.2 w0)
    have k2 := mul_le_mul_of_nonneg_left w1 s0
    have k3 : -(σ / σ₁ * m) * σ₁ = -(σ * m) := by
      field_simp
    rw [k3]
    linarith
  rw [sub_zero] at h
  rw [sub_zero] at h4
  linarith

end

end E99Hoop.Sound
