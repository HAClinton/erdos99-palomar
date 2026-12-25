module

public import E99Hoop.Poly.RoundOpt
public import E99Hoop.Poly.Triangulated
public import E99Hoop.Interfaces.HoopLimit

@[expose] public section

/-!
# The polygon of a bare hoop 7: along a sequence of hoops (Lean push HPOLY)

`HoopSeq.exists_round_tri`: for bare hoops that are minimal optima with diameters → ∞ there are centres `o n` and Delaunay triangulations `tri n`
with the fields `del` and `round` of `HoopLimit` (push HBASE), all triangles admissible, `0 ≤ Ex ≤ (√3/4)(2πR + 2)`, `R` half the diameter.
So the scaled excess has bounded total mass, and Section 2 can start from here.
-/

open scoped EuclideanGeometry
open Real Set Filter Topology MeasureTheory

namespace E99Hoop

theorem HoopSeq.exists_round_tri {A : ℕ → Finset ℝ²} (hA : HoopSeq A) :
    ∃ (o : ℕ → ℝ²) (tri : ℕ → Finset (Finset ℝ²)), (∀ n, IsDelaunay (A n) (tri n)) ∧
      (∀ n, ∀ T ∈ tri n, AdmissibleF T) ∧
      (∀ n, 0 ≤ Ex (tri n) ∧ Ex (tri n) ≤ √3 / 4 * (2 * π * radius (A n) + 2)) ∧
      (∀ n, 400 ≤ Metric.diam (A n : Set ℝ²) → RoundAt (A n) (o n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, Metric.closedBall (o n) ((1 - ε) * radius (A n)) ⊆ convexHull ℝ (A n : Set ℝ²) ∧
        convexHull ℝ (A n : Set ℝ²) ⊆ Metric.closedBall (o n) ((1 + ε) * radius (A n)) := by
  have h1 : ∀ n, ∃ 𝒯, IsDelaunay (A n) 𝒯 ∧ (∀ T ∈ 𝒯, AdmissibleF T) ∧
      0 ≤ Ex 𝒯 ∧ Ex 𝒯 ≤ √3 / 4 * (2 * π * radius (A n) + 2) := by
    intro n
    obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
    obtain ⟨𝒯, h2, h3, -, -, h4, h5⟩ := h.triangulated (hA.opt n)
    refine ⟨𝒯, h2, h3, h4, h5.trans (le_of_eq ?_)⟩
    rw [radius]
    ring
  have h2 : ∀ n, ∃ o, 400 ≤ Metric.diam (A n : Set ℝ²) → RoundAt (A n) o := by
    intro n
    by_cases hD : 400 ≤ Metric.diam (A n : Set ℝ²)
    · obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
      obtain ⟨o, ho⟩ := h.exists_roundAt_opt (hA.opt n).1 hD
      exact ⟨o, fun _ => ho⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose tri t1 t2 t3 using h1
  choose o ho using h2
  refine ⟨o, tri, t1, t2, t3, ho, fun ε hε => ?_⟩
  filter_upwards [hA.diam.eventually_ge_atTop 400, (Real.tendsto_sqrt_atTop.comp hA.diam).eventually_ge_atTop (11 / 5 / ε)] with n hn hn'
  have hr := ho n hn
  obtain ⟨-, hs⟩ := sqrt_facts hn
  have h3 : 11 / 10 * √(Metric.diam (A n : Set ℝ²)) ≤ ε * radius (A n) := by
    rw [Function.comp_apply, div_le_iff₀ hε] at hn'
    have h4 := mul_le_mul_of_nonneg_right hn' (Real.sqrt_nonneg (Metric.diam (A n : Set ℝ²)))
    have h5 : √(Metric.diam (A n : Set ℝ²)) * ε * √(Metric.diam (A n : Set ℝ²)) = ε * Metric.diam (A n : Set ℝ²) := by
      rw [mul_right_comm, ← sq, hs, mul_comm]
    rw [radius]
    linarith
  constructor
  · refine (Metric.closedBall_subset_closedBall ?_).trans hr.inside
    rw [radius] at h3 ⊢
    linarith
  · intro x hx
    have h4 := hr.outer x hx
    rw [Metric.mem_closedBall]
    rw [radius] at h3 ⊢
    linarith

end E99Hoop
