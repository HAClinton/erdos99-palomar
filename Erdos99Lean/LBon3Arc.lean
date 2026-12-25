module

public import Erdos99Lean.LBon3Shift

@[expose] public section

/-!
# Lean push LBON3: the two local identities of the polygon area formula (milestone 7)

Rows proposed (the registry holds the reviewed verdict): none. It moves no registry row; it proves the two
local identities a proof of `SupportAreaInterior` (`LBon3Shift.lean`) is built from: the integral over one arc
of directions on which one vertex `v` is the support point, and the area of the fan triangle at a tie direction.

Plain-word statements:

* **`integral_arc`**: for every point `v` and angles `a`, `b`,
  `∫ₐᵇ (⟨v, u(θ)⟩² − ⟨v, u(θ + π/2)⟩²) dθ = ⟨v, u(a)⟩⟨v, u(a + π/2)⟩ − ⟨v, u(b)⟩⟨v, u(b + π/2)⟩`.
* **`det_eq_of_inner_eq`**: if two points `p`, `q` have the same support value `h = ⟨p, u(θ)⟩ = ⟨q, u(θ)⟩`
  in the direction `u(θ)`, then `p₀q₁ − p₁q₀ = h · (⟨q, u(θ + π/2)⟩ − ⟨p, u(θ + π/2)⟩)`, so the fan triangle
  `0, p, q` has area `h · ℓ / 2` with `ℓ` the edge length along `u(θ + π/2)`.

Credits: standard (the fundamental theorem of calculus; a two-by-two determinant).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Real Filter Topology MeasureTheory

theorem integral_arc (v : ℝ²) (a b : ℝ) :
    ∫ θ in a..b, (inner ℝ v (Erdos99.unitVec θ) ^ 2 - inner ℝ v (Erdos99.unitVec (θ + π / 2)) ^ 2) =
      inner ℝ v (Erdos99.unitVec a) * inner ℝ v (Erdos99.unitVec (a + π / 2)) -
        inner ℝ v (Erdos99.unitVec b) * inner ℝ v (Erdos99.unitVec (b + π / 2)) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => -(inner ℝ v (Erdos99.unitVec y) * inner ℝ v (Erdos99.unitVec (y + π / 2))))
        (inner ℝ v (Erdos99.unitVec x) ^ 2 - inner ℝ v (Erdos99.unitVec (x + π / 2)) ^ 2) x := by
    intro x _
    have h := ((hasDerivAt_innerUnit v x).mul (hasDerivAt_innerUnit_perp v x)).neg
    refine h.congr_deriv ?_
    ring
  have c1 : Continuous fun θ : ℝ => inner ℝ v (Erdos99.unitVec θ) :=
    continuous_const.inner continuous_unitVec
  have c2 : Continuous fun θ : ℝ => inner ℝ v (Erdos99.unitVec (θ + π / 2)) :=
    continuous_const.inner (continuous_unitVec.comp (continuous_add_const (π / 2)))
  have hint := ((c1.pow 2).sub (c2.pow 2)).intervalIntegrable (μ := volume) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

theorem det_eq_of_inner_eq (p q : ℝ²) (θ : ℝ)
    (hpq : inner ℝ p (Erdos99.unitVec θ) = inner ℝ q (Erdos99.unitVec θ)) :
    p 0 * q 1 - p 1 * q 0 =
      inner ℝ p (Erdos99.unitVec θ) *
        (inner ℝ q (Erdos99.unitVec (θ + π / 2)) - inner ℝ p (Erdos99.unitVec (θ + π / 2))) := by
  simp only [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hpq ⊢
  linear_combination (-(p 0 * q 1 - p 1 * q 0)) * Real.cos_sq_add_sin_sq θ +
    (p 0 * -Real.sin θ + p 1 * Real.cos θ) * hpq

end Erdos99Lean
