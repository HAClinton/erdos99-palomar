module

public import E99Hoop.Rim.StripLattice

@[expose] public section

/-!
# (6.1), part 3: the lattice of a clean run (Lean push HFLAT, helper D)

`runLattice : RunLattice`, both claims of (6.1) of the text: every clean run has a lattice that fits its strip, and the directions of any two such lattices differ by at
most `η/(2N)`. The first claim is `stripLattice` for the depths `ιN` to `2ιN`. For the second, the disk of radius `ιN/4` round the point at depth about `1.7 ιN` under the
middle corner lies in the strip, so Theorem D5 (`latticeUnique`, push HD2) applies on it.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

noncomputable section

open St

/-- A disk of radius `ιN/4` in the strip of a run, away from the end radii. -/
theorem St.disk_in_strip {A : Finset ℝ²} (H : RimData A) {ι : ℝ} (h0 : 0 < ι) (h1 : ι ≤ 1 / 100) (a : ℤ) {N : ℕ} (hN : 200 ≤ N) (hND : (N : ℝ) ≤ H.D / 1000) :
    ∃ c : ℝ², Metric.closedBall c (ι * N / 4) ⊆ H.band a N (ι * N) (2 * ι * N) ∩ H.ends a N := by
  have hD := D_pos H
  have hN' : (200 : ℝ) ≤ N := by exact_mod_cast hN
  have g1 : ι * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right h1 (by linarith)
  have g0 : 0 < ι * N := by positivity
  have g2 : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := Nat.cast_div_le
  have g3 : (N : ℝ) / 2 - 1 ≤ ((N / 2 : ℕ) : ℝ) := by
    have : N ≤ 2 * (N / 2) + 1 := by omega
    have : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have e1 : (((a + (N / 2 : ℕ) : ℤ)) : ℝ) = a + ((N / 2 : ℕ) : ℝ) := by push_cast; rfl
  refine ⟨W H (a + (N / 2 : ℕ)) (17 / 10 * (ι * N)), fun z hz => ?_⟩
  have hz' := Metric.mem_closedBall.1 hz
  constructor
  · refine mem_band_W H (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ (by linarith) (by linarith) ?_ hz'
    · rw [e1]
      linarith
    · rw [e1]
      linarith
    · exact ball_W H _ (by linarith) (by linarith [radius_lo H (a + (N / 2 : ℕ))]) (Metric.closedBall_subset_closedBall (by linarith) hz)
  · refine mem_ends_W H (by linarith) (by linarith) (by linarith) ?_ ?_ hz'
    · rw [e1]
      linarith
    · rw [e1]
      linarith

/-- **(6.1).** -/
theorem runLattice : RunLattice := by
  obtain ⟨σa, hσa, Ha, C, huniq⟩ := latticeUnique
  obtain ⟨c₁, hc0, hc1, hc2, hc3⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ c₁ ≤ σa ∧ 8 * |C| * c₁ ≤ 1 := by
    have h0 : 0 < 8 * (|C| + 1) := by positivity
    refine ⟨min 1 (min σa (1 / (8 * (|C| + 1)))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h1 : min 1 (min σa (1 / (8 * (|C| + 1)))) ≤ 1 / (8 * (|C| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ h0] at h1
    have h2 : 0 < min 1 (min σa (1 / (8 * (|C| + 1)))) := by positivity
    linarith
  refine ⟨c₁, hc0, hc1, fun ι hι hι' η hη hη' => ?_⟩
  have hσ : 0 < c₁ * ι * η := by positivity
  obtain ⟨ϑ, hϑ, N₀, hstrip⟩ := stripLattice ι (2 * ι) hι (by linarith) (by linarith) (c₁ * ι * η) hσ (c₁ * ι * η * ι ^ 2) (by positivity)
  refine ⟨ϑ, hϑ, max N₀ (max 200 (4 * Ha / ι)), fun A H a N hN hND => ⟨fun hcl => ?_, fun θ θ' p p' hf hf' => ?_⟩⟩
  · have h1 : 3 / 2 * (2 * ι) * (N : ℝ) = 3 * ι * N := by ring
    have h2 := hstrip A H a N ((le_max_left _ _).trans hN) hND
    rw [h1] at h2
    exact h2 hcl
  · have h200 : (200 : ℝ) ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hNpos : (0 : ℝ) < N := by linarith
    have hHa : Ha ≤ ι * N / 4 := by
      have := (div_le_iff₀ hι).1 (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
      linarith
    obtain ⟨c, hc⟩ := disk_in_strip H hι hι' a (by exact_mod_cast h200) hND
    have hιη : ι * η ≤ 1 / 10000 := by
      have := mul_le_mul hι' hη'.le hη.le (by norm_num)
      linarith
    have hσ1 : c₁ * ι * η ≤ 1 / 10000 := by
      rw [mul_assoc]
      have := mul_le_mul hc1 hιη (by positivity) zero_le_one
      linarith
    have hσ2 : c₁ * ι * η ≤ σa := by
      rw [mul_assoc]
      have := mul_le_mul_of_nonneg_left (hιη.trans (by norm_num : (1 : ℝ) / 10000 ≤ 1)) hc0.le
      linarith
    have hm : c₁ * ι * η * ι ^ 2 * (N : ℝ) ^ 2 ≤ (ι * N / 4) ^ 2 / 100 := by
      have := mul_le_mul_of_nonneg_right hσ1 (sq_nonneg (ι * N))
      nlinarith [sq_nonneg (ι * N)]
    have h1 := huniq A c (ι * N / 4) (c₁ * ι * η) θ θ' p p' hHa (by positivity) hσ.le hσ2 H.hoop.sep (hf.mono hc le_rfl hm) (hf'.mono hc le_rfl hm)
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : C * c₁ ≤ |C| * c₁ := mul_le_mul_of_nonneg_right (le_abs_self C) hc0.le
    have h3 := mul_le_mul_of_nonneg_right (show 8 * (C * c₁) ≤ 1 by linarith) (show 0 ≤ ι * η * N by positivity)
    linarith

end

end Rim

end E99Hoop
