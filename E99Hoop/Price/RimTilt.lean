module

public import E99Hoop.Price.RimSides
public import E99Hoop.Interfaces.WallFacts
public import E99Hoop.Limit.RimDens

@[expose] public section

/-!
# The rim near a point of the circle (Lean push HPRICE)

* `side_tilt`: a side of the hull near `o + R e(α)` has nearly the direction `α + 90°`, if the hull contains the disk of radius `(1 - ε)R` round `o`.
* `inner_mass_zero`: at almost every angle the mass of the open disk in `B̄(e α, r)` is `o(r)`.
* `ae_tilt_ne`: at almost every angle the rim isn't parallel to a row of any class.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Price

/-- A turn whose cosine is close to 1 is small modulo 60°. -/
theorem tilt_small_of_cos {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ} (hx : 1 - τ ^ 2 / 5 ≤ Real.cos x) : tiltDist x 0 ≤ τ := by
  have h1 := toIocMod_mem_Ioc Real.two_pi_pos (-π) x
  have h2 : toIocMod Real.two_pi_pos (-π) x = x + (-toIocDiv Real.two_pi_pos (-π) x : ℤ) * (2 * π) := by
    rw [toIocMod, zsmul_eq_mul]
    push_cast
    ring
  rw [h2] at h1
  set l := -toIocDiv Real.two_pi_pos (-π) x
  have h3 : tiltDist x 0 = tiltDist (x + l * (2 * π)) 0 := by
    rw [← tiltDist_add_int x 0 (6 * l)]
    congr 1
    push_cast
    ring
  have h4 : |x + l * (2 * π)| ≤ π := abs_le.2 ⟨h1.1.le, by linarith [h1.2]⟩
  have h5 := Real.cos_le_one_sub_mul_cos_sq h4
  rw [Real.cos_add_int_mul_two_pi] at h5
  rw [h3]
  refine (tiltDist_le_abs _ _).trans ?_
  rw [sub_zero]
  refine abs_le_of_sq_le_sq ?_ hτ
  have hπ : π ^ 2 ≤ 10 := by nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  have h6 : 2 / π ^ 2 * (x + l * (2 * π)) ^ 2 ≤ τ ^ 2 / 5 := by linarith
  have h7 : (x + l * (2 * π)) ^ 2 = π ^ 2 / 2 * (2 / π ^ 2 * (x + l * (2 * π)) ^ 2) := by
    have := Real.pi_pos
    field_simp
  rw [h7]
  calc π ^ 2 / 2 * (2 / π ^ 2 * (x + l * (2 * π)) ^ 2) ≤ π ^ 2 / 2 * (τ ^ 2 / 5) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ 10 / 2 * (τ ^ 2 / 5) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = τ ^ 2 := by ring

theorem abs_cross_le (v w : ℝ²) : |cross v w| ≤ ‖v‖ * ‖w‖ := by
  rw [← inner_J_left, ← norm_J v]
  exact abs_real_inner_le_norm _ _

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²}

/-- The side `(v i, v (i + 1))` with the direction `γ`, seen from a corner `p` of it near `o + R e(α)`. -/
theorem side_tilt_aux (h : Hoop A k v) {o p : ℝ²} {R ε δ α γ τ : ℝ} (hR : 0 < R) (hε : ε ≤ 1) (hin : Metric.closedBall o ((1 - ε) * R) ⊆ hull A) (i : ZMod k)
    (hγ : v (i + 1) - v i = e γ) (hp : p = v i ∨ p = v (i + 1)) (hd : dist p (o + R • e α) ≤ δ * R) (hτ : 0 ≤ τ) (hs : ε + δ ≤ τ ^ 2 / 5) :
    tiltDist γ (α + π / 2) ≤ τ := by
  have h1 : o - ((1 - ε) * R) • J (e γ) ∈ hull A := by
    apply hin
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_J, norm_e, mul_one,
      Real.norm_of_nonneg (mul_nonneg (by linarith) hR.le)]
  have h2 := h.hull_left i h1
  rw [hγ] at h2
  have hJJ : cross (e γ) (J (e γ)) = 1 := by
    rw [J_e, cross_e_e, add_sub_cancel_left, Real.sin_pi_div_two]
  have hcp : cross (e γ) (p - v i) = 0 := by
    rcases hp with rfl | rfl
    · rw [sub_self]
      simp [cross]
    · rw [hγ, cross_self]
  -- the corner lies at height at least `(1 - ε) R` over the parallel through `o`
  have e1 : o - ((1 - ε) * R) • J (e γ) - v i = (-((1 - ε) * R)) • J (e γ) + ((p - v i) + ((-R) • e α + (-1 : ℝ) • (p - (o + R • e α)))) := by module
  rw [e1, cross_add_right, cross_add_right, cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right, hJJ, hcp, cross_e_e] at h2
  have h3 := abs_cross_le (e γ) (p - (o + R • e α))
  rw [norm_e, one_mul, ← dist_eq_norm] at h3
  have h4 := (abs_le.1 (h3.trans hd)).1
  have h5 : (1 - ε - δ) * R ≤ -Real.sin (α - γ) * R := by linarith
  have h6 := le_of_mul_le_mul_right h5 hR
  have h7 : tiltDist γ (α + π / 2) = tiltDist (γ - (α + π / 2)) 0 := by rw [tiltDist, tiltDist, sub_zero]
  rw [h7]
  refine tilt_small_of_cos hτ ?_
  rw [show γ - (α + π / 2) = -(α - γ) - π / 2 by ring, Real.cos_sub_pi_div_two, Real.sin_neg]
  linarith

/-- **The directions of the sides near a point of the rim.** -/
theorem side_tilt (h : Hoop A k v) {o p : ℝ²} {R ε δ α β τ : ℝ} (hR : 0 < R) (hε : ε ≤ 1) (hin : Metric.closedBall o ((1 - ε) * R) ⊆ hull A) (hpA : p ∈ A)
    (hqA : p + e β ∈ A) (hd : dist p (o + R • e α) ≤ δ * R) (hτ : 0 ≤ τ) (hs : ε + δ ≤ τ ^ 2 / 5) : tiltDist β (α + π / 2) ≤ τ := by
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h.only p hpA (p + e β) hqA (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_e])
  · exact side_tilt_aux h hR hε hin i (by rw [← h2, ← h1, add_sub_cancel_left]) (Or.inl h1) hd hτ hs
  · have h3 := side_tilt_aux h hR hε hin i (γ := β + π) (by rw [← h2, ← h1, sub_add_cancel_left, e_add_pi]) (Or.inr h2) hd hτ hs
    have h4 := tiltDist_add_int β (α + π / 2) 3
    rw [show β + ((3 : ℤ) : ℝ) * (π / 3) = β + π by push_cast; ring] at h4
    rwa [h4] at h3

/-- **The open disk has density 0 at almost every point of the circle.** -/
theorem inner_mass_zero (μ : Measure ℝ²) [IsFiniteMeasure μ] : ∀ᵐ α,
    Tendsto (fun r : ℝ => (μ.restrict (Metric.ball 0 1)).real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
  have hsing : (μ.restrict (Metric.ball (0 : ℝ²) 1)).MutuallySingular arcLen := by
    refine ⟨(Metric.ball (0 : ℝ²) 1)ᶜ, Metric.isOpen_ball.measurableSet.compl, ?_, ?_⟩
    · rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl, Set.compl_inter_self, measure_empty]
    · rw [compl_compl, arcLen, Measure.map_apply continuous_e.measurable Metric.isOpen_ball.measurableSet]
      convert measure_empty (μ := volume.restrict turn)
      ext α
      simp
  have h1 := Limit.tendsto_rim_density (μ.restrict (Metric.ball (0 : ℝ²) 1))
  have h2 : ∀ᵐ α ∂(volume.restrict turn), (μ.restrict (Metric.ball (0 : ℝ²) 1)).rnDeriv arcLen (e α) = 0 :=
    ae_of_ae_map continuous_e.measurable.aemeasurable (hsing.rnDeriv_ae_eq_zero)
  refine Limit.ae_of_ae_turn (p := fun x => Tendsto (fun r : ℝ => (μ.restrict (Metric.ball 0 1)).real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 0)) ?_
  filter_upwards [h1, h2] with α h1 h2
  rwa [h2, ENNReal.toReal_zero] at h1

/-- At almost every angle the tilt against no class is 0. -/
theorem ae_tilt_ne {ι : Type} [Countable ι] (θ : ι → ℝ) : ∀ᵐ α : ℝ, ∀ i, 0 < tiltDist (α + π / 2) (θ i) := by
  rw [ae_all_iff]
  intro i
  have h1 : {α : ℝ | tiltDist α (θ i - π / 2) = 0}.Countable := countable_tiltDist_zero _
  filter_upwards [h1.ae_notMem volume] with α hα
  refine lt_of_le_of_ne (tiltDist_nonneg _ _) fun h2 => hα ?_
  have h3 : tiltDist (α + π / 2) (θ i) = tiltDist α (θ i - π / 2) := by
    rw [tiltDist, tiltDist]
    congr 2
    ring
  change tiltDist α (θ i - π / 2) = 0
  rw [← h3, ← h2]

end E99Hoop.Price
