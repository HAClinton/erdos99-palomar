module

public import Erdos99Lean.LBon4Fan

@[expose] public section

/-! # Lean push LBON4: the fan triangles cover the hull, and the area bound for a fan partition

Rows proposed (the registry holds the reviewed verdict): none. This module proves the support-function
area bound for every finite set that has a fan partition and the origin inside its hull; the
existence of a fan partition is the remaining step toward `SupportAreaInterior` (LBon3Shift).

Plain-word statements:
- `chain_pos`: if positivity of a sequence passes from each index below m to the next, then
  positivity at index a gives positivity at every b with a at most b at most m.
- `exists_turn`: a sequence on 0..m with equal end values that is positive somewhere below m and
  negative somewhere below m has an index j below m where it is positive and the next value is not.
- `coord_angleOf`: a nonzero point has coordinates its length times cos and sin of its angle.
- `IsFanPartition.cover`: if the origin is interior to the hull of A, every point of the hull lies in
  one of the fan triangles with corners the origin, c j and c (j+1).
- `IsFanPartition.planeArea_le`: if the origin is interior to the hull of A and A has a fan partition,
  the area of the hull is at most one half of the integral over the circle of the support function
  squared minus its derivative squared.

Credits: LBON3 (`inner_angleOf`, `hullSupp`), LBon4Tri (`volume_fanTri_le`, `mem_fanTri`),
LBon4Fan (`IsFanPartition`, `integral_eq_sum_det`, `det_nonneg`); Mathlib (`measure_biUnion_finset_le`,
`ENNReal.toReal_le_of_le_ofReal`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Real Filter Topology MeasureTheory

theorem chain_pos {g : ℕ → ℝ} {m : ℕ} (hstep : ∀ j < m, 0 < g j → 0 < g (j + 1)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ m) (ha : 0 < g a) : 0 < g b := by
  induction b, hab using Nat.le_induction with
  | base => exact ha
  | succ b hab ih => exact hstep b (by omega) (ih (by omega))

theorem exists_turn {g : ℕ → ℝ} {m : ℕ} (hgm : g m = g 0) {j₁ j₂ : ℕ} (h1 : j₁ < m) (h2 : j₂ < m)
    (hpos : 0 < g j₁) (hneg : g j₂ < 0) : ∃ j < m, 0 < g j ∧ g (j + 1) ≤ 0 := by
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  have hm : 0 < g m := chain_pos hno h1.le le_rfl hpos
  rw [hgm] at hm
  have := chain_pos hno (Nat.zero_le j₂) h2.le hm
  linarith

theorem coord_angleOf {x : ℝ²} (hx : x ≠ 0) :
    x 0 = ‖x‖ * Real.cos (angleOf x) ∧ x 1 = ‖x‖ * Real.sin (angleOf x) := by
  constructor
  · have h := inner_angleOf hx 0
    simp only [Erdos99.inner_unitVec, Real.cos_zero, Real.sin_zero, zero_sub, Real.cos_neg,
      mul_one, mul_zero, add_zero] at h
    exact h
  · have h := inner_angleOf hx (π / 2)
    simp only [Erdos99.inner_unitVec, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi_div_two_sub, mul_one, mul_zero, zero_add] at h
    exact h

namespace IsFanPartition

variable {A : Finset ℝ²} {m : ℕ} {s : ℕ → ℝ} {c : ℕ → ℝ²}

theorem cover (P : IsFanPartition A m s c)
    (h0 : (0 : ℝ²) ∈ interior (convexHull ℝ (A : Set ℝ²))) {x : ℝ²}
    (hx : x ∈ convexHull ℝ (A : Set ℝ²)) : ∃ j < m, x ∈ fanTri (c j) (c (j + 1)) := by
  by_cases hxz : x = 0
  · refine ⟨0, P.one_le, mem_fanTri le_rfl le_rfl (by norm_num) ?_⟩
    rw [hxz, zero_smul, zero_smul, add_zero]
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hxz
  obtain ⟨hx0, hx1⟩ := coord_angleOf hxz
  have hD1 : ∀ p : ℝ², p 0 * x 1 - p 1 * x 0 =
      ‖x‖ * inner ℝ p (Erdos99.unitVec (angleOf x - π / 2)) := by
    intro p
    rw [Erdos99.inner_unitVec, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hx0, hx1]
    ring
  have hD2 : ∀ p : ℝ², p 0 * x 1 - p 1 * x 0 =
      -‖x‖ * inner ℝ p (Erdos99.unitVec (angleOf x + π / 2)) := by
    intro p
    rw [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hx0, hx1]
    ring
  obtain ⟨j₁, hj₁, hs₁⟩ := P.exists_support (angleOf x - π / 2)
  obtain ⟨j₂, hj₂, hs₂⟩ := P.exists_support (angleOf x + π / 2)
  have hg1 : 0 < c j₁ 0 * x 1 - c j₁ 1 * x 0 := by
    rw [hD1, hs₁]
    exact mul_pos hr (hullSupp_pos h0 _)
  have hg2 : c j₂ 0 * x 1 - c j₂ 1 * x 0 < 0 := by
    rw [hD2, hs₂, neg_mul]
    have := mul_pos hr (hullSupp_pos h0 (angleOf x + π / 2))
    linarith
  have hgm : (fun k => c k 0 * x 1 - c k 1 * x 0) m = (fun k => c k 0 * x 1 - c k 1 * x 0) 0 := by
    show c m 0 * x 1 - c m 1 * x 0 = c 0 0 * x 1 - c 0 1 * x 0
    rw [P.c_last]
  obtain ⟨j, hj, hpj, hqj⟩ :=
    exists_turn (g := fun k => c k 0 * x 1 - c k 1 * x 0) hgm hj₁ hj₂ hg1 hg2
  have hp : 0 < c j 0 * x 1 - c j 1 * x 0 := hpj
  have hq : c (j + 1) 0 * x 1 - c (j + 1) 1 * x 0 ≤ 0 := hqj
  have hσ := hullSupp_pos h0 (s (j + 1))
  have hΔ : 0 < c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0 := by
    rcases (P.det_nonneg h0 hj).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [P.det_eq hj] at heq
      have hdiff : inner ℝ (c (j + 1)) (Erdos99.unitVec (s (j + 1) + π / 2)) -
          inner ℝ (c j) (Erdos99.unitVec (s (j + 1) + π / 2)) = 0 := by
        rcases mul_eq_zero.1 heq.symm with h | h
        · linarith
        · exact h
      have hpq : c j = c (j + 1) := eq_of_inner_eq_two (P.inner_eq_next hj) (by linarith)
      rw [hpq] at hp
      linarith
  have hΔne := hΔ.ne'
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (x 0 * c (j + 1) 1 - x 1 * c (j + 1) 0) /
      (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (c j 0 * x 1 - c j 1 * x 0) /
      (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by
    rw [hα]
    apply div_nonneg _ hΔ.le
    linarith
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact (div_pos hp hΔ).le
  have e0 : x 0 = (α • c j + β • c (j + 1)) 0 := by
    rw [hα, hβ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔne]
    ring
  have e1 : x 1 = (α • c j + β • c (j + 1)) 1 := by
    rw [hα, hβ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔne]
    ring
  have hxeq : x = α • c j + β • c (j + 1) := by
    refine PiLp.ext (fun i => ?_)
    fin_cases i
    · exact e0
    · exact e1
  have hin := inner_le_hullSupp hx (s (j + 1))
  rw [hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← P.inner_eq_next hj,
    P.supp j hj (s (j + 1)) ⟨(P.s_lt j hj).le, le_rfl⟩] at hin
  have hαβ : α + β ≤ 1 := by nlinarith
  exact ⟨j, hj, mem_fanTri hα0 hβ0 hαβ hxeq⟩

theorem planeArea_le (P : IsFanPartition A m s c)
    (h0 : (0 : ℝ²) ∈ interior (convexHull ℝ (A : Set ℝ²))) :
    planeArea (convexHull ℝ (A : Set ℝ²)) ≤
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) := by
  rw [P.integral_eq_sum_det]
  have hsub : convexHull ℝ (A : Set ℝ²) ⊆ ⋃ j ∈ Finset.range m, fanTri (c j) (c (j + 1)) := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := P.cover h0 hx
    exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hxj⟩
  have hnn : ∀ j ∈ Finset.range m, 0 ≤ c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0 :=
    fun j hj => P.det_nonneg h0 (Finset.mem_range.1 hj)
  have hvol : volume (convexHull ℝ (A : Set ℝ²)) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range m, (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0)) / 2) := by
    calc volume (convexHull ℝ (A : Set ℝ²))
        ≤ volume (⋃ j ∈ Finset.range m, fanTri (c j) (c (j + 1))) := measure_mono hsub
      _ ≤ ∑ j ∈ Finset.range m, volume (fanTri (c j) (c (j + 1))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range m,
            ENNReal.ofReal (|c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0| / 2) :=
          Finset.sum_le_sum (fun j _ => volume_fanTri_le _ _)
      _ = ∑ j ∈ Finset.range m,
            ENNReal.ofReal ((c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) / 2) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [abs_of_nonneg (hnn j hj)]
      _ = ENNReal.ofReal
            ((∑ j ∈ Finset.range m, (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0)) / 2) := by
          rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg
            (fun j hj => div_nonneg (hnn j hj) zero_le_two)]
  have hb : 0 ≤ (∑ j ∈ Finset.range m, (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0)) / 2 :=
    div_nonneg (Finset.sum_nonneg hnn) zero_le_two
  have h := ENNReal.toReal_le_of_le_ofReal hb hvol
  unfold planeArea
  linarith

end IsFanPartition

end Erdos99Lean
