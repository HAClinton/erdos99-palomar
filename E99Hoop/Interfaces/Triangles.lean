module

public import E99Hoop.Interfaces.Wave
public import Erdos99Lean.BandSplit

@[expose] public section

/-!
# Admissible triangles have excess at least 0; the zero wave

`ex_nonneg`: the area of an admissible triangle is at least `√3/4` (from `Erdos99Lean.BandSplit.ex_nonneg`, same definitions).
`wave_zero`, `existsWave_zero`: the zero function fulfils every field of `Wave`, so the fields don't contradict one another, and `ExistsWave 0` holds.
`admissible_unit`: the unit triangle is admissible, with excess 0.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

theorem ex_nonneg {p q r : ℝ²} (h : Admissible p q r) : 0 ≤ ex p q r := by
  obtain ⟨h1, h2, h3, c, ρ, hρ, hp, hq, hr⟩ := h
  refine Erdos99Lean.BandSplit.ex_nonneg ![p, q, r] ⟨?_, c, ρ, hρ, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · exact h1
    · show 1 ≤ dist p r
      rwa [dist_comm]
    · show 1 ≤ dist q p
      rwa [dist_comm]
    · exact h2
    · exact h3
    · show 1 ≤ dist r q
      rwa [dist_comm]
  · intro i
    rw [dist_comm]
    fin_cases i
    · exact hp
    · exact hq
    · exact hr

theorem wave_zero (θ : ℝ) (o : ℝ²) : Wave θ o (fun _ _ => 0) 0 0 where
  odd := by simp
  bdd := by simp
  lip := by simp
  cond := fun p q r h _ => by simpa using ex_nonneg h
  frame := by simp
  turned := fun _ _ _ => ⟨fun _ => 0, by simp, by simp⟩
  chain := by simp

theorem existsWave_zero : ExistsWave 0 :=
  ⟨0, fun θ o ν _ => ⟨fun _ _ => 0, 0, wave_zero θ o, by simp⟩⟩

theorem admissible_unit : Admissible 0 (e 0) (e (π / 3)) := by
  have h12 : dist (e 0) (e (π / 3)) = 1 := by
    have h := dist_sq_eq (e 0) (e (π / 3))
    simp only [e_zero_coord, e_one_coord, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
    have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have : dist (e 0) (e (π / 3)) ^ 2 = 1 := by rw [h]; linear_combination h3 / 4
    exact (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).1 this
  have h1 : dist (0 : ℝ²) (e 0) = 1 := by rw [dist_zero_left, norm_e]
  have h2 : dist (e (π / 3)) (0 : ℝ²) = 1 := by rw [dist_zero_right, norm_e]
  have hs : (√3 / 3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 ≤ √3 / 3 := by positivity
  have hle : √3 / 3 ≤ 1 := by nlinarith
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine ⟨h1.ge, h12.ge, h2.ge, !₂[1 / 2, √3 / 6], √3 / 3, hle, ?_, ?_, ?_⟩ <;>
    · rw [← sq_eq_sq₀ dist_nonneg hs0, dist_sq_eq, hs]
      simp [Real.cos_pi_div_three, Real.sin_pi_div_three]
      first | linear_combination h3 / 36 | linear_combination h3 / 9

end E99Hoop
