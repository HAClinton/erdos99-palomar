module

public import Erdos99Lean.LBon2Core

@[expose] public section

/-!
# Lean push LBON3: Bonnesen's circumradius inequality, milestone 1 (translation to a centred disc)

Rows proposed (the registry holds the reviewed verdict): none. This file is a step toward `BonnesenRSolid`
(`LBon2Core.lean`), the classical inequality `area ≤ L·R − πR²` (Bonnesen 1921, circumradius form) that the G3(o)
chain names; it moves no registry row.

Plain-word statements:

* `isBounded_vadd`: a translate of a bounded set is bounded.
* `planeArea_vadd`: translating a set does not change its area.
* `supportFn_vadd`: for a bounded non-empty `K`, the support function of `d + K` in direction `u` is
  `h_K(u) + ⟨d, u⟩`.
* `convexPerimeter_vadd`: translating a bounded non-empty set does not change its perimeter (the integral of the
  support function over a full turn; the added term `⟨d, u(θ)⟩` integrates to zero).
* `encRadius_vadd`: translating a set does not change the radius of its smallest enclosing closed disc.
* `bonnesenRAt_vadd`: so the inequality `BonnesenRAt` holds at `d + K` exactly when it holds at `K`.
* `BonnesenRCentred` (a named statement, what is left): `BonnesenRAt` at the hull of every finite set whose hull has
  an interior point and lies in the closed disc of radius `encRadius` centred at the origin.
* `coe_image_vadd`: the image of a finite set under `x ↦ d + x`, as a set, is the translate `d + A`.
* **`bonnesenRSolid_of_centred`**: `BonnesenRCentred` implies `BonnesenRSolid` (translate by minus the centre of a
  smallest enclosing disc).

Credits: the translation facts are standard; the support function and perimeter definitions are LC4's
(`ConvexPerimeter.lean`), the enclosing disc is `Centre.lean`'s, `BonnesenRSolid` is LBON2's.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry
open scoped Classical
open scoped Pointwise

namespace Erdos99Lean

theorem isBounded_vadd {K : Set ℝ²} (hK : Bornology.IsBounded K) (d : ℝ²) : Bornology.IsBounded (d +ᵥ K) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ²)).1 hK
  refine (Metric.isBounded_closedBall (x := d) (r := r)).subset ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
  have h1 := Metric.mem_closedBall.1 (hr hx)
  rw [dist_zero_right] at h1
  rw [Metric.mem_closedBall, vadd_eq_add, dist_eq_norm, add_sub_cancel_left]
  exact h1

theorem planeArea_vadd (d : ℝ²) (K : Set ℝ²) : planeArea (d +ᵥ K) = planeArea K := by
  unfold planeArea
  rw [MeasureTheory.measure_vadd]

theorem supportFn_vadd {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) (d u : ℝ²) :
    supportFn (d +ᵥ K) u = supportFn K u + inner ℝ d u := by
  have hne' : (d +ᵥ K).Nonempty := hne.vadd_set
  have hK' : Bornology.IsBounded (d +ᵥ K) := isBounded_vadd hK d
  apply le_antisymm
  · apply supportFn_le hne'
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
    rw [vadd_eq_add, inner_add_left]
    have h1 := inner_le_supportFn hK hx u
    linarith
  · have h2 : supportFn K u ≤ supportFn (d +ᵥ K) u - inner ℝ d u := by
      apply supportFn_le hne
      intro x hx
      have h3 := inner_le_supportFn hK' (Set.vadd_mem_vadd_set (a := d) hx) u
      rw [vadd_eq_add, inner_add_left] at h3
      linarith
    linarith

theorem convexPerimeter_vadd {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) (d : ℝ²) :
    convexPerimeter (d +ᵥ K) = convexPerimeter K := by
  unfold convexPerimeter
  have e : ∀ θ : ℝ, supportFn (d +ᵥ K) (Erdos99.unitVec θ) =
      supportFn K (Erdos99.unitVec θ) + (d 0 * Real.cos θ + d 1 * Real.sin θ) := by
    intro θ
    rw [supportFn_vadd hne hK, Erdos99.inner_unitVec]
  simp only [e]
  have hi0 : IntervalIntegrable (fun θ : ℝ => supportFn K (Erdos99.unitVec θ)) MeasureTheory.volume 0
      (2 * Real.pi) :=
    ((continuous_supportFn hne hK).comp continuous_unitVec).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun θ : ℝ => d 0 * Real.cos θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => d 1 * Real.sin θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi0 (hi1.add hi2), intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos, integral_sin]
  simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_zero, Real.cos_two_pi]
  ring

theorem encRadius_vadd (K : Set ℝ²) (d : ℝ²) : encRadius (d +ᵥ K) = encRadius K := by
  unfold encRadius
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨-d + c, fun x hx => ?_⟩
    have h1 := Metric.mem_closedBall.1 (hc (Set.vadd_mem_vadd_set (a := d) hx))
    rw [vadd_eq_add] at h1
    rw [Metric.mem_closedBall]
    have e : dist x (-d + c) = dist (d + x) c := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    rw [e]
    exact h1
  · rintro ⟨c, hc⟩
    refine ⟨d + c, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
    have h1 := Metric.mem_closedBall.1 (hc hx)
    rw [Metric.mem_closedBall, vadd_eq_add, dist_add_left]
    exact h1

theorem bonnesenRAt_vadd {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) (d : ℝ²) :
    BonnesenRAt (d +ᵥ K) ↔ BonnesenRAt K := by
  unfold BonnesenRAt
  rw [planeArea_vadd, convexPerimeter_vadd hne hK, encRadius_vadd]

/-- **What is left after milestone 1:** Bonnesen's circumradius inequality at the hull of a finite set whose hull has
an interior point and lies in the closed disc of radius `encRadius` about the origin. -/
def BonnesenRCentred : Prop :=
  ∀ A : Finset ℝ², (interior (convexHull ℝ (A : Set ℝ²))).Nonempty →
    convexHull ℝ (A : Set ℝ²) ⊆ Metric.closedBall 0 (encRadius (convexHull ℝ (A : Set ℝ²))) →
    BonnesenRAt (convexHull ℝ (A : Set ℝ²))

theorem coe_image_vadd (A : Finset ℝ²) (d : ℝ²) :
    ((A.image (fun x => d +ᵥ x) : Finset ℝ²) : Set ℝ²) = d +ᵥ (A : Set ℝ²) := by
  rw [Finset.coe_image]
  rfl

/-- **Milestone 1:** the centred statement gives `BonnesenRSolid`. -/
theorem bonnesenRSolid_of_centred (h : BonnesenRCentred) : BonnesenRSolid := by
  intro A hA
  have hAne : A.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    subst h0
    simp at hA
  have hKc : IsCompact (convexHull ℝ (A : Set ℝ²)) :=
    A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKne : (convexHull ℝ (A : Set ℝ²)).Nonempty := (Finset.coe_nonempty.2 hAne).convexHull
  set K := convexHull ℝ (A : Set ℝ²) with hKdef
  set d : ℝ² := -encCentre K with hd
  have hK' : convexHull ℝ ((A.image (fun x => d +ᵥ x) : Finset ℝ²) : Set ℝ²) = d +ᵥ K := by
    rw [coe_image_vadd, convexHull_vadd]
  have h1 := h (A.image (fun x => d +ᵥ x)) (by rw [hK', interior_vadd]; exact hA.vadd_set)
  have h2 : convexHull ℝ ((A.image (fun x => d +ᵥ x) : Finset ℝ²) : Set ℝ²) ⊆
      Metric.closedBall 0 (encRadius (convexHull ℝ ((A.image (fun x => d +ᵥ x) : Finset ℝ²) : Set ℝ²))) := by
    rw [hK', encRadius_vadd]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
    have h3 := Metric.mem_closedBall.1 (encCentre_spec hKc hKne hx)
    rw [dist_eq_norm] at h3
    rw [Metric.mem_closedBall, dist_zero_right, vadd_eq_add]
    have e : d + x = x - encCentre K := by
      rw [hd]
      abel
    rw [e]
    exact h3
  have h4 := h1 h2
  rw [hK'] at h4
  exact (bonnesenRAt_vadd hKne hKc.isBounded d).1 h4

end Erdos99Lean
