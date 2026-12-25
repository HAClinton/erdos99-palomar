module

public import E99Hoop.ShortRun.Assembly
public import E99Hoop.Rim.StripGeom

@[expose] public section

/-!
# Case (T) of 6.7, part 1: runs inside a run (Lean push HRIM)

* `Lg.band_sub`: the column of a run inside a run; `Lg.band_disj`: the columns of runs one after the other are disjoint;
* `Lg.ends_sub`: a point of the hull in the column of a run inside `(a, N)` and at distance `≥ 10` from the end radii of the inner run is so from those of `(a, N)`:
  the segment to an outer radius crosses the inner one. So a lattice that fits a strip of `(a, N)` fits it over every run inside (`Lg.fits_sub`);
* `Lg.sum_exIn_le`: the excess over disjoint sets adds up; `Lg.level_sum_le`: over sets that meet each point at most `C` times;
* `Lg.share_add`, `Lg.sum_share_le`: the exceptional sides of disjoint runs.

Used: `Rim/Hull.lean`, `Rim/StripGeom.lean` (push HFLAT), `Poly/Polar.lean` (push HPOLY).
Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace ShortRun

namespace Lg

open Rim Price

noncomputable section

variable {A : Finset ℝ²} (H : RimData A)

theorem band_sub {a a' : ℤ} {N N' : ℕ} (h1 : a ≤ a') (h2 : a' + N' ≤ a + N) {lo hi lo' hi' : ℝ} (h3 : lo' ≤ lo) (h4 : hi ≤ hi') :
    H.band a' N' lo hi ⊆ H.band a N lo' hi' := by
  rintro z ⟨hz, ⟨ρ, hρ, ψ, h5, h6, h7⟩, h8, h9⟩
  exact ⟨hz, ⟨ρ, hρ, ψ, (H.φ_mono.monotone h1).trans_lt h5, h6.trans (H.φ_mono.monotone h2), h7⟩, h3.trans h8, h9.trans h4⟩

theorem angle_lt_one {a b : ℤ} (hab : a ≤ b) (h : (b : ℝ) - a ≤ H.D / 100) : H.φ b - H.φ a < 1 := by
  have h1 := (St.angle_bounds H hab).2
  have hD := St.D_pos H
  refine h1.trans_lt ?_
  rw [div_lt_one hD]
  linarith

theorem band_disj {a a' b : ℤ} {N N' : ℕ} (h0 : a + N ≤ a') (h1 : a' + N' ≤ b) (hb : (b : ℝ) - a ≤ H.D / 100) {lo hi lo' hi' : ℝ} {z : ℝ²}
    (hz : z ∈ H.band a N lo hi) : z ∉ H.band a' N' lo' hi' := by
  rintro ⟨-, ⟨ρ', hρ', ψ', h2, h3, h4⟩, -⟩
  obtain ⟨-, ⟨ρ, hρ, ψ, h5, h6, h7⟩, -⟩ := hz
  have hlt := angle_lt_one H (show a ≤ b by omega) hb
  have g1 := H.φ_mono.monotone h0
  have g2 := H.φ_mono.monotone h1
  have h8 : ρ • e ψ = ρ' • e ψ' := add_left_cancel (h7.symm.trans h4)
  have h9 := congrArg norm h8
  rw [norm_smul, norm_smul, norm_e, norm_e, mul_one, mul_one, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hρ'.le] at h9
  rw [h9] at h8
  have h10 := eq_of_e_eq (smul_right_injective ℝ² hρ'.ne' h8) (by
    rw [abs_lt]
    have := Real.pi_gt_three
    constructor <;> linarith)
  linarith

/-- On the radius of a corner nothing of the hull lies beyond the corner. -/
theorem mem_radius {i : ℤ} {t : ℝ} (ht : 0 ≤ t) (h : H.o + t • e (H.φ i) ∈ hull A) : H.o + t • e (H.φ i) ∈ segment ℝ H.o (H.c i) := by
  have hc := H.c_polar i
  set R := ‖H.c i - H.o‖ with hR
  have hD := H.D_ge
  have hR0 : 0 < R := by have := St.radius_lo H i; linarith
  have hci : H.c i = H.o + R • e (H.φ i) := by rw [← hc]; abel
  by_cases htR : t ≤ R
  · refine (segment_eq_image' ℝ H.o (H.c i)).symm ▸ ⟨t / R, ⟨by positivity, (div_le_one hR0).2 htR⟩, ?_⟩
    simp only
    rw [hc, smul_smul, div_mul_cancel₀ _ hR0.ne']
  · rw [not_le] at htR
    exfalso
    have hint : H.o ∈ interior (hull A) := by
      refine mem_interior.2 ⟨Metric.ball H.o (445 / 1000 * H.D), Metric.ball_subset_closedBall.trans (St.ball_o H), Metric.isOpen_ball, ?_⟩
      exact Metric.mem_ball_self (by linarith)
    have hseg : H.c i ∈ openSegment ℝ H.o (H.o + t • e (H.φ i)) := by
      have ht0 : 0 < t := hR0.trans htR
      rw [openSegment_eq_image']
      refine ⟨R / t, ⟨by positivity, (div_lt_one ht0).2 htR⟩, ?_⟩
      simp only
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht0.ne', ← hci]
    have h1 := (convex_convexHull ℝ (A : Set ℝ²)).openSegment_interior_self_subset_interior hint h hseg
    exact (H.c_frontier i).2 h1

/-- The way from a point of the hull to the radius of a corner crosses the radii between. -/
theorem infDist_radius_ge {i j : ℤ} {z : ℝ²} {ρ ψ r : ℝ} (hz : z ∈ hull A) (hρ : 0 < ρ) (hzψ : z = H.o + ρ • e ψ)
    (hord : (H.φ i ≤ H.φ j ∧ H.φ j ≤ ψ ∧ ψ < H.φ i + 1) ∨ (ψ ≤ H.φ j ∧ H.φ j ≤ H.φ i ∧ H.φ i < ψ + 1))
    (h : r ≤ Metric.infDist z (segment ℝ H.o (H.c j))) : r ≤ Metric.infDist z (segment ℝ H.o (H.c i)) := by
  have hne : (segment ℝ H.o (H.c i)).Nonempty := ⟨_, left_mem_segment ℝ _ _⟩
  refine (Metric.le_infDist hne).2 fun w hw => ?_
  have hwK : w ∈ hull A := (convex_convexHull ℝ (A : Set ℝ²)).segment_subset H.o_mem_hull (H.c_mem_hull i) hw
  obtain ⟨s, hs, hws⟩ : ∃ s : ℝ, 0 ≤ s ∧ w = H.o + s • e (H.φ i) := by
    rw [segment_eq_image'] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    refine ⟨θ * ‖H.c i - H.o‖, mul_nonneg hθ.1 (norm_nonneg _), ?_⟩
    simp only
    rw [mul_smul, ← H.c_polar i]
  -- a point of the segment from z to w on the radius j
  suffices hq : ∃ q ∈ segment ℝ H.o (H.c j), q ∈ segment ℝ z w by
    obtain ⟨q, hq1, hq2⟩ := hq
    refine h.trans ((Metric.infDist_le_dist_of_mem hq1).trans ?_)
    have h1 := dist_add_dist_of_mem_segment hq2
    have h2 := dist_nonneg (x := q) (y := w)
    linarith
  rcases hs.eq_or_lt with hs0 | hs0
  · refine ⟨w, ?_, right_mem_segment ℝ _ _⟩
    rw [hws, ← hs0, zero_smul, add_zero]
    exact left_mem_segment ℝ _ _
  have hpi := Real.pi_gt_three
  -- the weights
  obtain ⟨x, y, u, hx, hy, hu, hxy, hcomb⟩ : ∃ x y u : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ u ∧ 0 < x + y ∧ u • e (H.φ j) = x • e (H.φ i) + y • e ψ := by
    rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have h4 := sin_smul_e (H.φ i) ψ (H.φ j)
      rcases (h1.trans h2).eq_or_lt with h5 | h5
      · refine ⟨1, 0, 1, zero_le_one, le_rfl, zero_le_one, by norm_num, ?_⟩
        rw [zero_smul, add_zero, show H.φ j = H.φ i by linarith]
      have a1 : 0 ≤ Real.sin (ψ - H.φ j) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have a2 : 0 ≤ Real.sin (H.φ j - H.φ i) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      refine ⟨_, _, _, a1, a2, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), ?_, h4⟩
      by_contra hcon
      have b1 : Real.sin (ψ - H.φ j) = 0 := by linarith
      have b2 : Real.sin (H.φ j - H.φ i) = 0 := by linarith
      rcases h2.eq_or_lt with h6 | h6
      · exact absurd b2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      · exact absurd b1 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · have h4 := sin_smul_e ψ (H.φ i) (H.φ j)
      rcases (h1.trans h2).eq_or_lt with h5 | h5
      · refine ⟨1, 0, 1, zero_le_one, le_rfl, zero_le_one, by norm_num, ?_⟩
        rw [zero_smul, add_zero, show H.φ j = H.φ i by linarith]
      have a1 : 0 ≤ Real.sin (H.φ i - H.φ j) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have a2 : 0 ≤ Real.sin (H.φ j - ψ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      refine ⟨_, _, _, a2, a1, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), ?_, h4.trans (add_comm _ _)⟩
      by_contra hcon
      have b1 : Real.sin (H.φ i - H.φ j) = 0 := by linarith
      have b2 : Real.sin (H.φ j - ψ) = 0 := by linarith
      rcases h2.eq_or_lt with h6 | h6
      · exact absurd b2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      · exact absurd b1 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  set k := x / s + y / ρ with hk
  have hk0 : 0 < k := by
    rcases hx.eq_or_lt with h1 | h1
    · have : 0 < y := by linarith
      positivity
    · positivity
  have hq : H.o + (u / k) • e (H.φ j) = (y / ρ / k) • z + (x / s / k) • w := by
    have h1 : (y / ρ / k) + (x / s / k) = 1 := by rw [← add_div, add_comm, ← hk, div_self hk0.ne']
    have h2 : (u / k) • e (H.φ j) = (x / k) • e (H.φ i) + (y / k) • e ψ := by
      rw [div_eq_inv_mul, mul_smul, hcomb, smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]
    rw [hzψ, hws, smul_add, smul_add, smul_smul, smul_smul, h2]
    have h3 : y / ρ / k * ρ = y / k := by field_simp
    have h4 : x / s / k * s = x / k := by field_simp
    rw [h3, h4]
    calc H.o + ((x / k) • e (H.φ i) + (y / k) • e ψ) = (1 : ℝ) • H.o + ((x / k) • e (H.φ i) + (y / k) • e ψ) := by rw [one_smul]
      _ = (y / ρ / k + x / s / k) • H.o + ((x / k) • e (H.φ i) + (y / k) • e ψ) := by rw [h1]
      _ = _ := by module
  have hqseg : H.o + (u / k) • e (H.φ j) ∈ segment ℝ z w := by
    rw [hq]
    refine ⟨y / ρ / k, x / s / k, by positivity, by positivity, ?_, rfl⟩
    rw [← add_div, add_comm, ← hk, div_self hk0.ne']
  exact ⟨_, mem_radius H (by positivity) ((convex_convexHull ℝ (A : Set ℝ²)).segment_subset hz hwK hqseg), hqseg⟩

theorem ends_sub {a a' : ℤ} {N N' : ℕ} (h1 : a ≤ a') (h2 : a' + N' ≤ a + N) (hN : (N : ℝ) ≤ H.D / 100) {lo hi : ℝ} {z : ℝ²} (hz : z ∈ H.band a' N' lo hi)
    (hz' : z ∈ H.ends a' N') : z ∈ H.ends a N := by
  obtain ⟨hzK, ⟨ρ, hρ, ψ, h3, h4, h5⟩, -⟩ := hz
  have hlt := angle_lt_one H (show a ≤ a + N by omega) (by push_cast; linarith)
  have g1 := H.φ_mono.monotone h1
  have g2 := H.φ_mono.monotone h2
  exact ⟨infDist_radius_ge H hzK hρ h5 (Or.inl ⟨g1, h3.le, by linarith⟩) hz'.1, infDist_radius_ge H hzK hρ h5 (Or.inr ⟨h4, g2, by linarith⟩) hz'.2⟩

/-- A lattice that fits a strip of a run fits it over every run inside. -/
theorem fits_sub {a a' : ℤ} {N N' : ℕ} (h1 : a ≤ a') (h2 : a' + N' ≤ a + N) (hN : (N : ℝ) ≤ H.D / 100) {lo hi lo' hi' σ m σ' m' θ : ℝ} {p : ℝ²} (h3 : lo' ≤ lo)
    (h4 : hi ≤ hi') (hσ : σ ≤ σ') (hm : m ≤ m') (h : Fits (unitLattice θ p) (A : Set ℝ²) (H.band a N lo' hi' ∩ H.ends a N) σ m) :
    Fits (unitLattice θ p) (A : Set ℝ²) (H.band a' N' lo hi ∩ H.ends a' N') σ' m' :=
  h.mono (fun _ hz => ⟨band_sub H h1 h2 h3 h4 hz.1, ends_sub H h1 h2 hN hz.1 hz.2⟩) hσ hm

/- ### Sums of excess -/

theorem exIn_mono (H : RimData A) {U V : Set ℝ²} (h : U ⊆ V) : exIn H.tri U ≤ exIn H.tri V :=
  E99Hoop.exIn_mono h fun T hT _ => (H.adm T hT).exF_nonneg

theorem exIn_nonneg (H : RimData A) (U : Set ℝ²) : 0 ≤ exIn H.tri U := exIn_nonneg' H.adm U

/-- Sets that meet each point at most `C` times. -/
theorem level_sum_le (H : RimData A) {κ : Type*} (s : Finset κ) (U : κ → Set ℝ²) (V : Set ℝ²) (C : ℕ) (hU : ∀ i ∈ s, U i ⊆ V)
    (hC : ∀ (z : ℝ²) (t : Finset κ), t ⊆ s → (∀ i ∈ t, z ∈ U i) → t.card ≤ C) : ∑ i ∈ s, exIn H.tri (U i) ≤ C * exIn H.tri V := by
  classical
  unfold exIn
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  have h0 := (H.adm T hT).exF_nonneg
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hV : centroid T ∈ V
  · rw [if_pos hV]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hC (centroid T) _ (Finset.filter_subset _ _) fun i hi => (Finset.mem_filter.1 hi).2)) h0
  · rw [if_neg hV, Finset.filter_eq_empty_iff.2 fun i hi h => hV (hU i hi h)]
    simp

/-- The excess over disjoint sets adds up. -/
theorem sum_exIn_le (H : RimData A) {κ : Type*} (s : Finset κ) (U : κ → Set ℝ²) (V : Set ℝ²) (hU : ∀ i ∈ s, U i ⊆ V)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z ∈ U i, z ∉ U j) : ∑ i ∈ s, exIn H.tri (U i) ≤ exIn H.tri V := by
  have h := level_sum_le H s U V 1 hU fun z t ht hz => Finset.card_le_one.2 fun i hi j hj => by
    by_contra hij
    exact hd i (ht hi) j (ht hj) hij z (hz i hi) (hz j hj)
  simpa using h

/-- Two disjoint sets. -/
theorem exIn_add_le (H : RimData A) {U V W : Set ℝ²} (hd : ∀ z ∈ U, z ∉ V) (hU : U ⊆ W) (hV : V ⊆ W) : exIn H.tri U + exIn H.tri V ≤ exIn H.tri W := by
  have h := sum_exIn_le H (Finset.univ : Finset (Fin 2)) ![U, V] W (fun i _ => by fin_cases i <;> simp [hU, hV]) (fun i _ j _ hij z hz => by
    fin_cases i <;> fin_cases j <;> simp at hij hz ⊢
    · exact hd z hz
    · exact fun h => hd z h hz)
  simpa using h

/- ### Exceptional sides -/

theorem sum_share_le (V : Finset ℤ) {κ : Type*} (s : Finset κ) (b : κ → ℤ) (n : κ → ℕ) (a : ℤ) (N : ℕ) (h1 : ∀ i ∈ s, a ≤ b i ∧ b i + n i ≤ a + N)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i + n i ≤ b j ∨ b j + n j ≤ b i) : ∑ i ∈ s, share V (b i) (n i) ≤ share V a N := by
  classical
  unfold share
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 ?_
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun j hj => ?_
    obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.1 hj
    rw [Finset.mem_filter] at hj ⊢
    have := h1 i hi
    exact ⟨hj.1, by omega, by omega⟩
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_filter] at hx hx'
    have := hd i hi j hj hij
    omega

end

end Lg

end ShortRun

end E99Hoop
