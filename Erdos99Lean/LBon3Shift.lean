module

public import Erdos99Lean.LBon3Main

@[expose] public section

/-!
# Lean push LBON3: the support-area bound needs only hulls with the origin inside (milestone 6)

Rows proposed (the registry holds the reviewed verdict): none. It moves no registry row; it reduces
`SupportAreaBound` (`LBon3Main.lean`) to the case `SupportAreaInterior`, where the origin is an interior point of
the hull (the case a fan-of-triangles proof of the polygon area formula starts from).

Plain-word statements:

* `SupportAreaInterior` (def, what is left): `SupportAreaBound` for the hulls whose interior contains the origin.
* **`hasDerivAt_innerUnit`**, **`hasDerivAt_innerUnit_perp`**: `θ ↦ ⟨d, u(θ)⟩` has derivative `⟨d, u(θ + π/2)⟩`,
  and that one has derivative `−⟨d, u(θ)⟩`.
* **`hullSupp_image_vadd`**: translating the points by `d` adds `⟨d, u(θ)⟩` to the support function.
* **`deriv_hullSupp_image_vadd`**: off the tie set, the derivative gains `⟨d, u(θ + π/2)⟩`.
* **`continuous_hullSupp`**: the support function of the hull of a nonempty finite set is continuous in `θ`.
* **`integral_cross_eq_zero`**: `∫₀^{2π} (h·c − h'·c') = 0` for `c = ⟨d, u⟩` (integration by parts over a period).
* **`integral_innerUnit_sq_sub`**: `∫₀^{2π} (c² − c'²) = 0`.
* **`supportAreaRhs_image_vadd`**: `∫₀^{2π} (h² − h'²)` does not change when the points are translated.
* **`supportAreaBound_of_interior`**: `SupportAreaInterior → SupportAreaBound`.
* **`bonnesenRSolid_of_supportAreaInterior`**: `SupportAreaInterior → BonnesenRSolid`.

Credits: standard (the support function of a translate; integration by parts over a period).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Real Filter Topology MeasureTheory
open scoped Pointwise

def SupportAreaInterior : Prop :=
  ∀ A : Finset ℝ², (0 : ℝ²) ∈ interior (convexHull ℝ (A : Set ℝ²)) →
    planeArea (convexHull ℝ (A : Set ℝ²)) ≤
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2)

theorem hasDerivAt_innerUnit (d : ℝ²) (θ : ℝ) :
    HasDerivAt (fun y => inner ℝ d (Erdos99.unitVec y)) (inner ℝ d (Erdos99.unitVec (θ + π / 2))) θ := by
  have h1 := ((Real.hasDerivAt_cos θ).const_mul (d 0)).add ((Real.hasDerivAt_sin θ).const_mul (d 1))
  have hval : d 0 * -Real.sin θ + d 1 * Real.cos θ = inner ℝ d (Erdos99.unitVec (θ + π / 2)) := by
    rw [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [← hval]
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp only [Erdos99.inner_unitVec, Pi.add_apply]

theorem hasDerivAt_innerUnit_perp (d : ℝ²) (θ : ℝ) :
    HasDerivAt (fun y => inner ℝ d (Erdos99.unitVec (y + π / 2))) (-inner ℝ d (Erdos99.unitVec θ)) θ := by
  have h := (hasDerivAt_innerUnit d (θ + π / 2)).comp_add_const θ (π / 2)
  have hval : inner ℝ d (Erdos99.unitVec (θ + π / 2 + π / 2)) = -inner ℝ d (Erdos99.unitVec θ) := by
    rw [add_assoc, add_halves, Erdos99.inner_unitVec, Erdos99.inner_unitVec, Real.cos_add_pi, Real.sin_add_pi]
    ring
  rw [hval] at h
  exact h

theorem hullSupp_image_vadd {A : Finset ℝ²} (hA : A.Nonempty) (d : ℝ²) (θ : ℝ) :
    hullSupp (A.image (fun x => d +ᵥ x)) θ = hullSupp A θ + inner ℝ d (Erdos99.unitVec θ) := by
  obtain ⟨a, ha⟩ := hA
  have hne : (convexHull ℝ (A : Set ℝ²)).Nonempty := ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 ha)⟩
  have hb : Bornology.IsBounded (convexHull ℝ (A : Set ℝ²)) :=
    isBounded_convexHull.2 A.finite_toSet.isBounded
  rw [hullSupp, hullSupp, coe_image_vadd, convexHull_vadd, supportFn_vadd hne hb]

theorem deriv_hullSupp_image_vadd {A : Finset ℝ²} (hA : A.Nonempty) (d : ℝ²) {θ : ℝ} (hθ : θ ∉ tieSet A) :
    deriv (hullSupp (A.image (fun x => d +ᵥ x))) θ =
      deriv (hullSupp A) θ + inner ℝ d (Erdos99.unitVec (θ + π / 2)) := by
  obtain ⟨a, -, h⟩ := hasDerivAt_hullSupp hA hθ
  have hfun : hullSupp (A.image (fun x => d +ᵥ x)) =
      fun y => hullSupp A y + inner ℝ d (Erdos99.unitVec y) :=
    funext (hullSupp_image_vadd hA d)
  have h2 : HasDerivAt (fun y => hullSupp A y + inner ℝ d (Erdos99.unitVec y))
      (inner ℝ a (Erdos99.unitVec (θ + π / 2)) + inner ℝ d (Erdos99.unitVec (θ + π / 2))) θ :=
    h.add (hasDerivAt_innerUnit d θ)
  rw [hfun, h2.deriv, h.deriv]

theorem continuous_hullSupp {A : Finset ℝ²} (hA : A.Nonempty) : Continuous (hullSupp A) := by
  obtain ⟨a, ha⟩ := hA
  have hne : (convexHull ℝ (A : Set ℝ²)).Nonempty := ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 ha)⟩
  have hb : Bornology.IsBounded (convexHull ℝ (A : Set ℝ²)) :=
    isBounded_convexHull.2 A.finite_toSet.isBounded
  exact (continuous_supportFn hne hb).comp continuous_unitVec

theorem integral_cross_eq_zero {A : Finset ℝ²} (hA : A.Nonempty) (d : ℝ²) :
    ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ * inner ℝ d (Erdos99.unitVec θ) -
      deriv (hullSupp A) θ * inner ℝ d (Erdos99.unitVec (θ + π / 2))) = 0 := by
  have hpi := Real.pi_pos
  have hcont := continuous_hullSupp hA
  have hc : Continuous fun y => inner ℝ d (Erdos99.unitVec y) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit d y).continuousAt
  have hc' : Continuous fun y => inner ℝ d (Erdos99.unitVec (y + π / 2)) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit_perp d y).continuousAt
  have hd1 := (intervalIntegrable_deriv_hullSupp hA 0 (2 * π)).1
  have hI : IntervalIntegrable (fun y => deriv (hullSupp A) y * inner ℝ d (Erdos99.unitVec (y + π / 2)) +
      hullSupp A y * -inner ℝ d (Erdos99.unitVec y)) volume 0 (2 * π) :=
    (hd1.mul_continuousOn hc'.continuousOn).add ((hcont.mul hc.neg).intervalIntegrable _ _)
  have hF := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun y => hullSupp A y * inner ℝ d (Erdos99.unitVec (y + π / 2)))
    (fun y => deriv (hullSupp A) y * inner ℝ d (Erdos99.unitVec (y + π / 2)) +
      hullSupp A y * -inner ℝ d (Erdos99.unitVec y))
    (by linarith) (tieSet_countable A) (hcont.mul hc').continuousOn
    (fun y hy => by
      obtain ⟨a, -, h⟩ := hasDerivAt_hullSupp hA hy.2
      rw [h.deriv]
      exact h.mul (hasDerivAt_innerUnit_perp d y)) hI
  have hper : hullSupp A (2 * π) = hullSupp A 0 := by
    have := hullSupp_periodic A 0
    rwa [zero_add] at this
  have hper2 : inner ℝ d (Erdos99.unitVec (2 * π + π / 2)) = inner ℝ d (Erdos99.unitVec (0 + π / 2)) := by
    rw [zero_add, add_comm, Erdos99.inner_unitVec, Erdos99.inner_unitVec, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  rw [hper, hper2, sub_self] at hF
  have hfun : (fun θ => hullSupp A θ * inner ℝ d (Erdos99.unitVec θ) -
      deriv (hullSupp A) θ * inner ℝ d (Erdos99.unitVec (θ + π / 2))) =
      fun θ => -(deriv (hullSupp A) θ * inner ℝ d (Erdos99.unitVec (θ + π / 2)) +
        hullSupp A θ * -inner ℝ d (Erdos99.unitVec θ)) := by
    funext θ
    ring
  rw [hfun, intervalIntegral.integral_neg, hF, neg_zero]

theorem integral_innerUnit_sq_sub (d : ℝ²) :
    ∫ θ in (0 : ℝ)..(2 * π), (inner ℝ d (Erdos99.unitVec θ) ^ 2 -
      inner ℝ d (Erdos99.unitVec (θ + π / 2)) ^ 2) = 0 := by
  have hc : Continuous fun y => inner ℝ d (Erdos99.unitVec y) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit d y).continuousAt
  have hc' : Continuous fun y => inner ℝ d (Erdos99.unitVec (y + π / 2)) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit_perp d y).continuousAt
  have hG := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => inner ℝ d (Erdos99.unitVec y) * inner ℝ d (Erdos99.unitVec (y + π / 2)))
    (f' := fun y => inner ℝ d (Erdos99.unitVec (y + π / 2)) * inner ℝ d (Erdos99.unitVec (y + π / 2)) +
      inner ℝ d (Erdos99.unitVec y) * -inner ℝ d (Erdos99.unitVec y))
    (a := 0) (b := 2 * π)
    (fun y _ => (hasDerivAt_innerUnit d y).mul (hasDerivAt_innerUnit_perp d y))
    (((hc'.mul hc').add (hc.mul hc.neg)).intervalIntegrable _ _)
  have hp1 : inner ℝ d (Erdos99.unitVec (2 * π)) = inner ℝ d (Erdos99.unitVec 0) := by
    rw [Erdos99.inner_unitVec, Erdos99.inner_unitVec, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero,
      Real.sin_zero]
  have hp2 : inner ℝ d (Erdos99.unitVec (2 * π + π / 2)) = inner ℝ d (Erdos99.unitVec (0 + π / 2)) := by
    rw [zero_add, add_comm, Erdos99.inner_unitVec, Erdos99.inner_unitVec, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  rw [hp1, hp2, sub_self] at hG
  have hfun : (fun θ => inner ℝ d (Erdos99.unitVec θ) ^ 2 - inner ℝ d (Erdos99.unitVec (θ + π / 2)) ^ 2) =
      fun θ => -(inner ℝ d (Erdos99.unitVec (θ + π / 2)) * inner ℝ d (Erdos99.unitVec (θ + π / 2)) +
        inner ℝ d (Erdos99.unitVec θ) * -inner ℝ d (Erdos99.unitVec θ)) := by
    funext θ
    ring
  rw [hfun, intervalIntegral.integral_neg, hG, neg_zero]

theorem supportAreaRhs_image_vadd {A : Finset ℝ²} (hA : A.Nonempty) (d : ℝ²) :
    ∫ θ in (0 : ℝ)..(2 * π), (hullSupp (A.image (fun x => d +ᵥ x)) θ ^ 2 -
        deriv (hullSupp (A.image (fun x => d +ᵥ x))) θ ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) := by
  have hcont := continuous_hullSupp hA
  have hc : Continuous fun y => inner ℝ d (Erdos99.unitVec y) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit d y).continuousAt
  have hc' : Continuous fun y => inner ℝ d (Erdos99.unitVec (y + π / 2)) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit_perp d y).continuousAt
  obtain ⟨hd1, hd2⟩ := intervalIntegrable_deriv_hullSupp hA 0 (2 * π)
  have I1 : IntervalIntegrable (fun y => hullSupp A y ^ 2 - deriv (hullSupp A) y ^ 2) volume 0 (2 * π) :=
    ((hcont.pow 2).intervalIntegrable _ _).sub hd2
  have I2 : IntervalIntegrable (fun y => 2 * (hullSupp A y * inner ℝ d (Erdos99.unitVec y) -
      deriv (hullSupp A) y * inner ℝ d (Erdos99.unitVec (y + π / 2)))) volume 0 (2 * π) :=
    (((hcont.mul hc).intervalIntegrable _ _).sub (hd1.mul_continuousOn hc'.continuousOn)).const_mul 2
  have I3 : IntervalIntegrable (fun y => inner ℝ d (Erdos99.unitVec y) ^ 2 -
      inner ℝ d (Erdos99.unitVec (y + π / 2)) ^ 2) volume 0 (2 * π) :=
    ((hc.pow 2).sub (hc'.pow 2)).intervalIntegrable _ _
  have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc (0 : ℝ) (2 * π) →
      hullSupp (A.image (fun x => d +ᵥ x)) y ^ 2 - deriv (hullSupp (A.image (fun x => d +ᵥ x))) y ^ 2 =
        ((hullSupp A y ^ 2 - deriv (hullSupp A) y ^ 2) +
          2 * (hullSupp A y * inner ℝ d (Erdos99.unitVec y) -
            deriv (hullSupp A) y * inner ℝ d (Erdos99.unitVec (y + π / 2)))) +
          (inner ℝ d (Erdos99.unitVec y) ^ 2 - inner ℝ d (Erdos99.unitVec (y + π / 2)) ^ 2) := by
    filter_upwards [(tieSet_countable A).ae_notMem volume] with y hy _
    rw [hullSupp_image_vadd hA d y, deriv_hullSupp_image_vadd hA d hy]
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add (I1.add I2) I3,
    intervalIntegral.integral_add I1 I2, intervalIntegral.integral_const_mul, integral_cross_eq_zero hA d,
    integral_innerUnit_sq_sub d]
  ring

theorem supportAreaBound_of_interior (h : SupportAreaInterior) : SupportAreaBound := by
  intro A hint
  obtain ⟨x, hx⟩ := hint
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hx
  have hK' : convexHull ℝ ((A.image (fun y => (-x) +ᵥ y) : Finset ℝ²) : Set ℝ²) =
      (-x) +ᵥ convexHull ℝ (A : Set ℝ²) := by
    rw [coe_image_vadd, convexHull_vadd]
  have h0 : (0 : ℝ²) ∈ interior (convexHull ℝ ((A.image (fun y => (-x) +ᵥ y) : Finset ℝ²) : Set ℝ²)) := by
    rw [hK', interior_vadd]
    have e : (0 : ℝ²) = (-x) +ᵥ x := by
      rw [vadd_eq_add, neg_add_cancel]
    rw [e]
    exact Set.vadd_mem_vadd_set hx
  have hmain := h _ h0
  rw [hK', planeArea_vadd, supportAreaRhs_image_vadd hA] at hmain
  exact hmain

theorem bonnesenRSolid_of_supportAreaInterior (h : SupportAreaInterior) : BonnesenRSolid :=
  bonnesenRSolid_of_supportArea (supportAreaBound_of_interior h)

end Erdos99Lean
