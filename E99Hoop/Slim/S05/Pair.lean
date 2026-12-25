module

public import E99Hoop.Wave.Exists

@[expose] public section

/-!
# Corollary 3.6 for any two tables and any floor

`E99Hoop/Wave/Exists.lean` proves `ExistsWave 0.2044` from (C) for the two tables of the text. Nothing in that proof is special to
those tables: here it is stated once for any two lists of waves, any two lengths and any floor `b`.

* `wavesR_of`, `wavesA_of`: a table with (C) whose vector is `pR • e (π / 2)` (across the rows), resp. `pA • e 0` (along a row), in every
  frame and for each of its six row directions;
* `twelve_of`: the twelve directions for any two lengths: with a split `d₀` between 0 and 30 degrees, `b ≤ pA (1 - d₀²/2)` and
  `b ≤ pR (1 - (π/6 - d₀)²/2)` are enough;
* `existsWave_of_pair`: **from (C) for two tables with these vectors, `ExistsWave b`**;
* `existsWave_old`: the instance of the text's two tables and `b = .2044`, by the general theorem (a check that it loses nothing).

This is Corollary 3.6 of the written proof with the numbers left open.
The proofs are those of `E99Hoop/Wave/Exists.lean`, with the numerals replaced by hypotheses.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Slim.S05

noncomputable section

/-- A table with (C) whose vector is `pR • e (π / 2)`, in every frame. -/
theorem wavesR_of (T : List WaveCoef) (pR : ℝ) (hP : tableP T = pR • e (π / 2)) (hC : CondC (tablePhi T)) :
    ∃ C : ℝ, ∀ (θ : ℝ) (o : ℝ²) (j : ℤ),
      Wave θ o (turnPhi (θ + j * (π / 3)) o (tablePhi T)) (pR • e (θ + j * (π / 3) + π / 2)) C := by
  obtain ⟨C, hT⟩ := exists_preWave_table T
  refine ⟨C, fun θ o j => Wave.turn_sixty j ?_⟩
  have h := hT.toWave hC (θ + j * (π / 3)) o
  rwa [hP, rot_smul, rot_e, add_comm (π / 2)] at h

/-- A table with (C) whose vector is `pA • e 0`, in every frame. -/
theorem wavesA_of (T : List WaveCoef) (pA : ℝ) (hP : tableP T = pA • e 0) (hC : CondC (tablePhi T)) :
    ∃ C : ℝ, ∀ (θ : ℝ) (o : ℝ²) (j : ℤ),
      Wave θ o (turnPhi (θ + j * (π / 3)) o (tablePhi T)) (pA • e (θ + j * (π / 3))) C := by
  obtain ⟨C, hT⟩ := exists_preWave_table T
  refine ⟨C, fun θ o j => Wave.turn_sixty j ?_⟩
  have h := hT.toWave hC (θ + j * (π / 3)) o
  rwa [hP, rot_smul, rot_e, zero_add] at h

/-- The twelve directions, for any two lengths: every angle `x` is within `d₀` of a multiple of 60°, or within `π/6 - d₀` of 30° plus one. -/
theorem twelve_of {pA pR b d₀ : ℝ} (hA : 0 ≤ pA) (hR : 0 ≤ pR) (h0 : 0 ≤ d₀) (h6 : d₀ ≤ π / 6)
    (hbA : b ≤ pA * (1 - d₀ ^ 2 / 2)) (hbR : b ≤ pR * (1 - (π / 6 - d₀) ^ 2 / 2)) (x : ℝ) :
    (∃ j : ℤ, b ≤ pA * Real.cos (j * (π / 3) - x)) ∨ ∃ j : ℤ, b ≤ pR * Real.cos (j * (π / 3) + π / 2 - x) := by
  obtain ⟨n, hn⟩ := E99Hoop.exists_near x
  have hd6 := tiltDist_le_pi_div_six x 0
  have hd0 := tiltDist_nonneg x 0
  generalize tiltDist x 0 = d at *
  rcases le_total d d₀ with hd | hd
  · left
    refine ⟨n, ?_⟩
    rw [show (n : ℝ) * (π / 3) - x = -(x - n * (π / 3)) by ring, Real.cos_neg, ← Real.cos_abs, hn]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := d)
    have h2 : 1 - d₀ ^ 2 / 2 ≤ Real.cos d := by nlinarith [mul_nonneg (sub_nonneg.2 hd) (add_nonneg h0 hd0)]
    exact hbA.trans (mul_le_mul_of_nonneg_left h2 hA)
  · right
    have h1 := Real.one_sub_sq_div_two_le_cos (x := π / 6 - d)
    have h2 : 1 - (π / 6 - d₀) ^ 2 / 2 ≤ Real.cos (π / 6 - d) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hd) (add_nonneg (sub_nonneg.2 hd6) (sub_nonneg.2 h6))]
    have h3 : b ≤ pR * Real.cos (π / 6 - d) := hbR.trans (mul_le_mul_of_nonneg_left h2 hR)
    rcases abs_cases (x - n * (π / 3)) with ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨n - 1, ?_⟩
      rw [show ((n - 1 : ℤ) : ℝ) * (π / 3) + π / 2 - x = π / 6 - d by push_cast; linarith]
      exact h3
    · refine ⟨n - 2, ?_⟩
      rw [show ((n - 2 : ℤ) : ℝ) * (π / 3) + π / 2 - x = -(π / 6 - d) by push_cast; linarith, Real.cos_neg]
      exact h3

/-- **Corollary 3.6 with Proposition 3.3 for any two tables:** from (C) for a table with the vector `pR • e (π / 2)` and one with the
vector `pA • e 0`, whose twelve images reach `b` in every direction, a wave function with flux `≥ b` across every unit vector, for
every unit lattice as frame, all with one constant. -/
theorem existsWave_of_pair (TR TA : List WaveCoef) (pR pA b : ℝ) (hPR : tableP TR = pR • e (π / 2)) (hPA : tableP TA = pA • e 0)
    (h12 : ∀ x : ℝ, (∃ j : ℤ, b ≤ pA * Real.cos (j * (π / 3) - x)) ∨ ∃ j : ℤ, b ≤ pR * Real.cos (j * (π / 3) + π / 2 - x))
    (hR : CondC (tablePhi TR)) (hA : CondC (tablePhi TA)) : ExistsWave b := by
  obtain ⟨C, hC⟩ := wavesR_of TR pR hPR hR
  obtain ⟨D, hD⟩ := wavesA_of TA pA hPA hA
  refine ⟨max C D, fun θ o ν hν => ?_⟩
  obtain ⟨φ, -, rfl⟩ := exists_e_eq hν
  rcases h12 (φ - θ) with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨_, _, (hD θ o j).mono (le_max_right _ _), ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + j * (π / 3) - φ = j * (π / 3) - (φ - θ) by ring]
    exact hj
  · refine ⟨_, _, (hC θ o j).mono (le_max_left _ _), ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + j * (π / 3) + π / 2 - φ = j * (π / 3) + π / 2 - (φ - θ) by ring]
    exact hj

/-- The same with the split of `twelve_of` in the place of the twelve directions. -/
theorem existsWave_of_pair_split (TR TA : List WaveCoef) {pR pA b d₀ : ℝ} (hPR : tableP TR = pR • e (π / 2))
    (hPA : tableP TA = pA • e 0) (hA0 : 0 ≤ pA) (hR0 : 0 ≤ pR) (h0 : 0 ≤ d₀) (h6 : d₀ ≤ π / 6)
    (hbA : b ≤ pA * (1 - d₀ ^ 2 / 2)) (hbR : b ≤ pR * (1 - (π / 6 - d₀) ^ 2 / 2))
    (hR : CondC (tablePhi TR)) (hA : CondC (tablePhi TA)) : ExistsWave b :=
  existsWave_of_pair TR TA pR pA b hPR hPA (twelve_of hA0 hR0 h0 h6 hbA hbR) hR hA

/-- The text's two tables and `b = .2044` again, by the general theorem. -/
theorem existsWave_old (hR : CondC phiR) (hA : CondC phiA) : ExistsWave 0.2044 :=
  existsWave_of_pair _ _ pR pA 0.2044 tableP_R tableP_A twelve_directions hR hA

end

end E99Hoop.Slim.S05
