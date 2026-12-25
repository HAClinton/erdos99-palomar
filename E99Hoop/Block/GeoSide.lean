module

public import E99Hoop.Block.GeoColumn

@[expose] public section

/-!
# The unit distances near the rim over a run (Lean push HBLK, helper A)

* `Ge.turn_in`: the directions of two sides of the run differ by at most `|K| (lam + 1) / √D`.
* `Ge.index`: a corner in the sector of the run has a number `j` with `a < j ≤ a + N`.
* `sideDir : SideDir`, with the constant `|K| (lam + 1)`.

Used: `Poly/Hoop.lean` (`Hoop.only`), `Poly/Polar.lean` (`shift_int`) of push HPOLY.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Ge

variable (S : Runs)

/-- The constant of the turning of the sides of the run. -/
def K₁ : ℝ := |S.K| * (S.lam + 1)

theorem K₁_nonneg : 0 ≤ K₁ S := mul_nonneg (abs_nonneg _) (by linarith [S.lam_pos])

/-- **The sides of the run** have nearly one direction. -/
theorem turn_in : ∀ᶠ n in atTop, ∀ j l : ℤ, S.a n ≤ j → j < S.a n + S.N n → S.a n ≤ l → l < S.a n + S.N n →
    |(S.H n).α j - (S.H n).α l| ≤ K₁ S / S.R n := by
  filter_upwards [ev_N S one_pos] with n h1 j l j1 j2 l1 l2
  have hR := R_pos S n
  have h2 : (S.N n : ℝ) ≤ (S.lam + 1) * S.R n := by linarith [(abs_le.1 h1).2]
  have hm := (S.H n).α_mono.monotone
  have h3 : |(S.H n).α j - (S.H n).α l| ≤ (S.H n).turn (S.a n) (S.N n) := by
    have m1 := hm j1
    have m2 := hm l1
    have m3 := hm (show j ≤ S.a n + S.N n - 1 by omega)
    have m4 := hm (show l ≤ S.a n + S.N n - 1 by omega)
    rw [Rim.RimData.turn, abs_le]
    constructor <;> linarith
  refine (h3.trans (S.turn n)).trans ?_
  rw [← R_sq S n, div_le_div_iff₀ (by positivity) hR]
  have h4 : S.K * S.N n ≤ |S.K| * ((S.lam + 1) * S.R n) := mul_le_mul (le_abs_self _) h2 (Nat.cast_nonneg _) (abs_nonneg _)
  calc S.K * S.N n * S.R n ≤ |S.K| * ((S.lam + 1) * S.R n) * S.R n := mul_le_mul_of_nonneg_right h4 hR.le
    _ = K₁ S * S.R n ^ 2 := by rw [K₁]; ring

/-- Directions that agree up to 180° have tilt 0. -/
theorem tilt_zero {γ α : ℝ} {m : ℤ} (h : γ - α = m * π) : tiltDist γ α = 0 := by
  rw [tiltDist, h, norm_eq_zero, AddCircle.coe_eq_zero_iff]
  refine ⟨3 * m, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  ring

theorem tilt_of_e {γ α : ℝ} (h : e γ = e α) : tiltDist γ α = 0 := by
  have h1 : Real.cos (γ - α) = 1 := by rw [← inner_e_e, h, real_inner_self_eq_norm_sq, norm_e, one_pow]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h1
  refine tilt_zero (m := 2 * m) ?_
  push_cast
  linarith

theorem tilt_of_neg_e {γ α : ℝ} (h : e γ = -e α) : tiltDist γ α = 0 := by
  rw [← e_add_pi] at h
  have h1 := tiltDist_triangle γ (α + π) α
  have h2 : tiltDist (α + π) α = 0 := tilt_zero (m := 1) (by push_cast; ring)
  rw [tilt_of_e h, h2] at h1
  linarith [tiltDist_nonneg γ α]

theorem c_period {A : Finset ℝ²} (H : Rim.RimData A) (j m : ℤ) : H.c (j + H.k * m) = H.c j := by
  unfold Rim.RimData.c
  congr 1
  push_cast
  simp

/-- **A corner in the sector of the run** is one of its corners. -/
theorem index {A : Finset ℝ²} (H : Rim.RimData A) {a b j : ℤ} (h : H.c j ∈ Rim.sector H.o (H.φ a) (H.φ b)) : ∃ m : ℤ, a < j + H.k * m ∧ j + H.k * m ≤ b := by
  obtain ⟨ρ, hρ, ψ, h1, h2, h3⟩ := h
  have h4 : H.c j - H.o = ρ • e ψ := by rw [h3]; abel
  have h5 : ‖H.c j - H.o‖ = ρ := by rw [h4, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have h6 := H.c_polar j
  rw [h5, h4] at h6
  have h7 : e ψ = e (H.φ j) := smul_right_injective _ hρ.ne' h6
  have h8 : Real.cos (ψ - H.φ j) = 1 := by rw [← inner_e_e, h7, real_inner_self_eq_norm_sq, norm_e, one_pow]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h8
  have h9 : H.φ (j + H.k * m) = ψ := by
    rw [shift_int H.polar.period]
    linarith
  exact ⟨m, H.φ_mono.lt_iff_lt.1 (by rw [h9]; exact h1), H.φ_mono.le_iff_le.1 (by rw [h9]; exact h2)⟩

/-- A unit distance in the hoop is a side. -/
theorem side_of {A : Finset ℝ²} (H : Rim.RimData A) {q : ℝ²} {γ : ℝ} (h1 : q ∈ A) (h2 : q + e γ ∈ A) :
    ∃ j : ℤ, (q = H.c j ∧ e γ = e (H.α j)) ∨ (q = H.c (j + 1) ∧ e γ = -e (H.α j)) := by
  have h3 : dist q (q + e γ) = 1 := by rw [dist_self_add_right, norm_e]
  obtain ⟨i, hi⟩ := H.hoop.only q h1 _ h2 h3
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
  have h4 : H.v ((j : ZMod H.k) + 1) = H.c (j + 1) := by
    unfold Rim.RimData.c
    push_cast
    rfl
  rw [h4] at hi
  change (q = H.c j ∧ _) ∨ (_ = H.c j ∧ _) at hi
  refine ⟨j, hi.imp ?_ ?_⟩
  · rintro ⟨u1, u2⟩
    refine ⟨u1, ?_⟩
    rw [← H.c_step, ← u2, ← u1]
    abel
  · rintro ⟨u1, u2⟩
    refine ⟨u2, ?_⟩
    rw [← H.c_step, ← u2, ← u1]
    abel

end Ge

/-- **The unit distances in the hoop near the rim over the run** are its sides, with the directions of the sides. -/
theorem sideDir : SideDir := by
  intro S
  refine ⟨Ge.K₁ S, Ge.K₁_nonneg S, fun M ε hM hε => ?_⟩
  filter_upwards [Ge.in_column S hM hε, Ge.turn_in S] with n h1 h2 q hq γ hγ p1 p2 l1
  have hR := Ge.R_pos S n
  have hq' : q ∈ hull (S.A n) := subset_convexHull ℝ _ (Finset.mem_coe.2 hq)
  obtain ⟨h3, -⟩ := h1 q hq' p1 p2 l1
  have key : ∀ j : ℤ, S.a n ≤ j → j < S.a n + S.N n → tiltDist γ ((S.H n).α j) = 0 → S.R n * tiltDist γ (S.β n) ≤ Ge.K₁ S := by
    intro j j1 j2 hj
    have k1 := tiltDist_triangle γ ((S.H n).α j) (S.β n)
    have k2 := (tiltDist_le_abs ((S.H n).α j) (S.β n)).trans (h2 j (S.i n) j1 j2 (S.lo n) (S.hi n))
    rw [hj, zero_add] at k1
    have k3 := (le_div_iff₀ hR).1 (k1.trans k2)
    linarith
  obtain ⟨j, ⟨u1, u2⟩ | ⟨u1, u2⟩⟩ := Ge.side_of (S.H n) hq hγ
  · rw [u1] at h3
    obtain ⟨m, m1, m2⟩ := Ge.index (S.H n) h3
    have m3 : j + (S.H n).k * m ≠ S.a n + S.N n := by
      intro h0
      have v1 : q = S.o n := by rw [u1, ← Ge.c_period _ j m, h0]; rfl
      rw [v1, pos, sub_self, inner_zero_left] at p1
      have : 0 < ε * S.R n := by positivity
      linarith
    refine key _ m1.le (lt_of_le_of_ne m2 m3) (Ge.tilt_of_e ?_)
    rw [u2, shift_int (S.H n).angles.period, show 2 * π * (m : ℝ) = m * (2 * π) by ring, e_add_int_two_pi]
  · rw [u1] at h3
    obtain ⟨m, m1, m2⟩ := Ge.index (S.H n) h3
    refine key (j + (S.H n).k * m) (by omega) (by omega) (Ge.tilt_of_neg_e ?_)
    rw [u2, shift_int (S.H n).angles.period, show 2 * π * (m : ℝ) = m * (2 * π) by ring, e_add_int_two_pi]

end

end E99Hoop.Block
