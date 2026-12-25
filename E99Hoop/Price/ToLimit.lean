module

public import E99Hoop.Price.Coords
public import E99Hoop.Price.CollarStatement

@[expose] public section

/-!
# From finite windows to the limit measure: what both prices share (Lean push HPRICE)

* `scaled_subset`: a scaled slab lies in the scaled disk.
* `exIn_lt`: the excess counted in a scaled slab is less than `(μ(disk) + η) R` for large `n`.
* `mass_ge`: from the finite prices for all large `n` to `(b - 3Kh) ρ ≤ M`.
* `density_ge`: from this at all small scales, for every `h`, to `b ≤` density.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Price

noncomputable section

theorem pos_scale {R : ℝ} (hR : R ≠ 0) (o x z : ℝ²) (φ : ℝ) : pos (o + R • x) φ z = R * pos x φ (R⁻¹ • (z - o)) := by
  have h : z - (o + R • x) = R • (R⁻¹ • (z - o) - x) := by
    rw [smul_sub, smul_inv_smul₀ hR]
    abel
  rw [pos, pos, h, real_inner_smul_left]

theorem lvl_scale {R : ℝ} (hR : R ≠ 0) (o x z : ℝ²) (φ : ℝ) : lvl (o + R • x) φ z = R * lvl x φ (R⁻¹ • (z - o)) := by
  have h : z - (o + R • x) = R • (R⁻¹ • (z - o) - x) := by
    rw [smul_sub, smul_inv_smul₀ hR]
    abel
  rw [lvl, lvl, h, real_inner_smul_left]

theorem pos_self (x : ℝ²) (φ : ℝ) : pos x φ x = 0 := by simp [pos]
theorem lvl_self (x : ℝ²) (φ : ℝ) : lvl x φ x = 0 := by simp [lvl]

theorem mem_ball_of_slab {x z : ℝ²} {φ l a c k s : ℝ} (hz : z ∈ slab x φ l a c) (ha : -k ≤ a) (hc : c ≤ k) (hs : l + k ≤ s) :
    z ∈ Metric.closedBall x s := by
  rw [mem_slab] at hz
  have h := dist_le_pos_lvl x φ z x
  rw [pos_self, lvl_self, sub_zero, sub_zero] at h
  have h1 : |lvl x φ z| ≤ k := abs_le.2 ⟨by linarith, by linarith⟩
  rw [Metric.mem_closedBall]
  linarith

/-- A slab round `o + R x` lies in the scaled disk. -/
theorem scaled_subset {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {n : ℕ} {x : ℝ²} {φ l a c k s : ℝ} (ha : -k ≤ a) (hc : c ≤ k)
    (hs : l + k ≤ radius (A n) * s) : slab (o n + radius (A n) • x) φ l a c ⊆ Limit.bigDisk A o n x s := fun _ hz =>
  mem_ball_of_slab hz ha hc hs

theorem exIn_le_exMeet {𝒯 : Finset (Finset ℝ²)} {U V : Set ℝ²} (hUV : U ⊆ V) (hadm : ∀ T ∈ 𝒯, AdmissibleF T) (h3 : ∀ T ∈ 𝒯, T.card = 3) :
    exIn 𝒯 U ≤ exMeet 𝒯 V := by
  classical
  unfold exIn exMeet
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  exact Finset.mem_filter.2 ⟨h1, _, centroid_mem_hull (h3 T h1), hUV h2⟩

/-- The excess in a scaled slab. -/
theorem exIn_lt {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ]
    (h : Limit.LimData A o tri μ) {x : ℝ²} {φ s : ℝ} (hs : 0 ≤ s) {l a c : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hsub : ∀ᶠ n in atTop, slab (o n + radius (A n) • x) φ (l n) (a n) (c n) ⊆ Limit.bigDisk A o n x s) :
    ∀ᶠ n in atTop, exIn (tri n) (slab (o n + radius (A n) • x) φ (l n) (a n) (c n)) ≤ (μ.real (Metric.closedBall x s) + η) * radius (A n) := by
  filter_upwards [hsub, h.exMeet_lt (y := x) hs hη] with n h1 h2
  exact (exIn_le_exMeet h1 (h.adm n) fun T hT => ((h.del n).triple T hT).2.1).trans h2.le

/-- **From the finite prices to the mass.** `t` stands for `1/ω` or `1/ζ`; `σ ≤ h`, and the misfit is `h²(Rρ)²`. -/
theorem mass_ge {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {b C M h ρ σ : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hσ0 : 0 ≤ σ) (hσ : σ ≤ h)
    (hfin : ∀ η > 0, ∀ᶠ n in atTop, ∃ t : ℝ, 0 ≤ t ∧ t ≤ η * R n ∧
      b * (R n * ρ) - C * (t + σ * (R n * ρ) + h ^ 2 * (R n * ρ) ^ 2 / (h * (R n * ρ)) + h * (R n * ρ) + 1) ≤ (M + η) * R n) :
    (b - 3 * |C| * h) * ρ ≤ M := by
  have hC := abs_nonneg C
  refine le_of_forall_pos_le_add fun η' hη' => ?_
  obtain ⟨η, hη, hη2⟩ : ∃ η > 0, (1 + 2 * |C|) * η ≤ η' := ⟨η' / (1 + 2 * |C|), by positivity, le_of_eq (by field_simp)⟩
  obtain ⟨n, ⟨t, ht0, ht, h1⟩, h2, h3⟩ := ((hfin η hη).and ((hR.eventually_gt_atTop 0).and (hR.eventually_ge_atTop (1 / η)))).exists
  set r := R n
  have h4 : 1 ≤ η * r := by
    rw [div_le_iff₀ hη] at h3
    linarith
  have hrρ : 0 < r * ρ := mul_pos h2 hρ
  have h5 : h ^ 2 * (r * ρ) ^ 2 / (h * (r * ρ)) = h * (r * ρ) := by field_simp
  rw [h5] at h1
  have h6 : σ * (r * ρ) ≤ h * (r * ρ) := mul_le_mul_of_nonneg_right hσ hrρ.le
  have h7 : 0 ≤ σ * (r * ρ) := mul_nonneg hσ0 hrρ.le
  have h8 : 0 ≤ h * (r * ρ) := by positivity
  have h9 : C * (t + σ * (r * ρ) + h * (r * ρ) + h * (r * ρ) + 1) ≤ |C| * (2 * (η * r) + 3 * (h * (r * ρ))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have h10 : ((b - 3 * |C| * h) * ρ) * r ≤ (M + (1 + 2 * |C|) * η) * r := by linarith
  have h11 := le_of_mul_le_mul_right h10 h2
  linarith

theorem tendsto_mul_nhdsGT {k : ℝ} (hk : 0 < k) : Tendsto (fun ρ : ℝ => k * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun ρ : ℝ => k * ρ) (𝓝 0) (𝓝 (k * 0)) := tendsto_id.const_mul k
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact mul_pos hk hρ

/-- **From the masses at all small scales to the density.** -/
theorem density_ge {g : ℝ → ℝ} {D b K k : ℝ} (hk : 0 ≤ k) (hlim : Tendsto (fun r => g r / (2 * r)) (𝓝[>] 0) (𝓝 D))
    (h : ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (b - K * h) * ρ ≤ g ((1 / 2 + k * h) * ρ)) : b ≤ D := by
  have key : ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → b - K * h ≤ D * (1 + 2 * (k * h)) := by
    intro h' h0 h1
    have hs : 0 < 1 / 2 + k * h' := by positivity
    have h2 := hlim.comp (tendsto_mul_nhdsGT hs)
    have h3 : (b - K * h') / (1 + 2 * (k * h')) ≤ D := by
      refine ge_of_tendsto h2 ?_
      filter_upwards [h h' h0 h1, self_mem_nhdsWithin] with ρ h4 hρ
      have hρ : 0 < ρ := hρ
      rw [Function.comp_apply, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + 2 * (k * h') by positivity)]
    rwa [div_le_iff₀ (by positivity)] at h3
  have h1 : Tendsto (fun h' : ℝ => b - K * h') (𝓝[>] 0) (𝓝 (b - K * 0)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h' : ℝ => D * (1 + 2 * (k * h'))) (𝓝[>] 0) (𝓝 (D * (1 + 2 * (k * 0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with h' hh
    exact key h' hh.1 hh.2)
  simpa using h3

end

end E99Hoop.Price
