module

public import Erdos99Lean.LBon3Angle

@[expose] public section

/-!
# Lean push LBON3: regularity of the support function of a polygon (milestone 3)

Rows proposed (the registry holds the reviewed verdict): none. A step toward `BonnesenRCentred`
(`LBon3Core.lean`); it moves no registry row.

Plain-word statements:

* `hullSupp A θ` (def): the support function of the convex hull of the finite set `A` in the direction
  `(cos θ, sin θ)`. `tieSet A` (def): the angles at which two distinct points of `A` have equal projections.
* **`supportFn_hull_eq_sup'`**: the support function of the hull of a non-empty finite set is the largest
  projection of a point of the set.
* **`tieSet_countable`**: the tie set is countable (each pair of distinct points ties only at the angles
  `φ + (2k + 1)π/2`).
* **`hasDerivAt_hullSupp`**: off the tie set, `hullSupp A` has a derivative at `θ`, namely the projection of some
  point `a ∈ A` on the direction `θ + π/2`.
* **`abs_deriv_hullSupp_le`**: off the tie set, the derivative is at most the largest norm of a point of `A`.
* **`intervalIntegrable_deriv_hullSupp`**: the derivative of `hullSupp A` and its square are interval integrable
  on every interval.

Credits: classical.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Real Filter Topology MeasureTheory

noncomputable def hullSupp (A : Finset ℝ²) (θ : ℝ) : ℝ :=
  supportFn (convexHull ℝ (A : Set ℝ²)) (Erdos99.unitVec θ)

noncomputable def tieSet (A : Finset ℝ²) : Set ℝ :=
  {θ | ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ inner ℝ (a - b) (Erdos99.unitVec θ) = 0}

theorem supportFn_hull_eq_sup' {A : Finset ℝ²} (hA : A.Nonempty) (u : ℝ²) :
    supportFn (convexHull ℝ (A : Set ℝ²)) u = A.sup' hA (fun a => inner ℝ a u) := by
  apply le_antisymm
  · have ⟨a, ha⟩ := hA
    apply supportFn_le ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 ha)⟩
    have hlin : IsLinearMap ℝ (fun x : ℝ² => inner ℝ x u) :=
      ⟨fun x y => inner_add_left x y u, fun c x => real_inner_smul_left x u c⟩
    have hsub : convexHull ℝ (A : Set ℝ²) ⊆ {w | inner ℝ w u ≤ A.sup' hA (fun a => inner ℝ a u)} :=
      convexHull_min (fun b hb => Finset.le_sup' (fun a => inner ℝ a u) (Finset.mem_coe.1 hb))
        (convex_halfSpace_le hlin _)
    exact fun x hx => hsub hx
  · obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup' hA (fun a => inner ℝ a u)
    rw [hbeq]
    exact inner_le_supportFn (isBounded_convexHull.2 A.finite_toSet.isBounded)
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) u

theorem tieSet_countable (A : Finset ℝ²) : (tieSet A).Countable := by
  have hsub : tieSet A ⊆ ⋃ d ∈ (((A ×ˢ A).image (fun p : ℝ² × ℝ² => p.1 - p.2) : Finset ℝ²) : Set ℝ²),
      Set.range (fun k : ℤ => angleOf d + (2 * (k : ℝ) + 1) * π / 2) := by
    rintro θ ⟨a, ha, b, hb, hab, h0⟩
    have hd : a - b ≠ 0 := sub_ne_zero.2 hab
    rw [inner_angleOf hd] at h0
    have hc : Real.cos (θ - angleOf (a - b)) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (norm_ne_zero_iff.2 hd)
      · exact h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨a - b, Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩), k,
      by linarith⟩
  exact Set.Countable.mono hsub ((Finset.countable_toSet _).biUnion fun d _ => Set.countable_range _)

theorem hasDerivAt_hullSupp {A : Finset ℝ²} (hA : A.Nonempty) {θ : ℝ} (hθ : θ ∉ tieSet A) :
    ∃ a ∈ A, HasDerivAt (hullSupp A) (inner ℝ a (Erdos99.unitVec (θ + π / 2))) θ := by
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup' hA (fun b => inner ℝ b (Erdos99.unitVec θ))
  refine ⟨a, ha, ?_⟩
  have hev : ∀ b ∈ A, ∀ᶠ y in 𝓝 θ, inner ℝ b (Erdos99.unitVec y) ≤ inner ℝ a (Erdos99.unitVec y) := by
    intro b hb
    by_cases hba : b = a
    · subst hba
      exact Filter.Eventually.of_forall fun y => le_rfl
    · have hle : inner ℝ b (Erdos99.unitVec θ) ≤ inner ℝ a (Erdos99.unitVec θ) := by
        rw [← haeq]
        exact Finset.le_sup' (fun b => inner ℝ b (Erdos99.unitVec θ)) hb
      have hne : inner ℝ b (Erdos99.unitVec θ) ≠ inner ℝ a (Erdos99.unitVec θ) := by
        intro heq
        apply hθ
        refine ⟨a, ha, b, hb, Ne.symm hba, ?_⟩
        rw [inner_sub_left, heq, sub_self]
      have hpos : 0 < inner ℝ a (Erdos99.unitVec θ) - inner ℝ b (Erdos99.unitVec θ) :=
        sub_pos.2 (lt_of_le_of_ne hle hne)
      have hc : Continuous fun y => inner ℝ a (Erdos99.unitVec y) - inner ℝ b (Erdos99.unitVec y) :=
        (continuous_const.inner continuous_unitVec).sub (continuous_const.inner continuous_unitVec)
      filter_upwards [(hc.tendsto θ).eventually (lt_mem_nhds hpos)] with y hy
      linarith
  have hall := (Filter.eventually_all_finset A).2 hev
  have heq : (fun y => inner ℝ a (Erdos99.unitVec y)) =ᶠ[𝓝 θ] hullSupp A := by
    filter_upwards [hall] with y hy
    rw [hullSupp, supportFn_hull_eq_sup' hA]
    exact le_antisymm (Finset.le_sup' (fun b => inner ℝ b (Erdos99.unitVec y)) ha)
      (Finset.sup'_le hA _ hy)
  have hd : HasDerivAt (fun y => inner ℝ a (Erdos99.unitVec y))
      (a 0 * -Real.sin θ + a 1 * Real.cos θ) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul (a 0)).add ((Real.hasDerivAt_sin θ).const_mul (a 1))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Erdos99.inner_unitVec, Pi.add_apply]
  have hval : a 0 * -Real.sin θ + a 1 * Real.cos θ = inner ℝ a (Erdos99.unitVec (θ + π / 2)) := by
    rw [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [← hval]
  exact hd.congr_of_eventuallyEq heq.symm

theorem abs_deriv_hullSupp_le {A : Finset ℝ²} (hA : A.Nonempty) {θ : ℝ} (hθ : θ ∉ tieSet A) :
    |deriv (hullSupp A) θ| ≤ A.sup' hA (fun a => ‖a‖) := by
  obtain ⟨a, ha, hd⟩ := hasDerivAt_hullSupp hA hθ
  rw [hd.deriv]
  have h1 := abs_real_inner_le_norm a (Erdos99.unitVec (θ + π / 2))
  rw [Erdos99.norm_unitVec, mul_one] at h1
  exact h1.trans (Finset.le_sup' (fun a => ‖a‖) ha)

theorem intervalIntegrable_deriv_hullSupp {A : Finset ℝ²} (hA : A.Nonempty) (p q : ℝ) :
    IntervalIntegrable (deriv (hullSupp A)) volume p q ∧
      IntervalIntegrable (fun θ => deriv (hullSupp A) θ ^ 2) volume p q := by
  set B := A.sup' hA (fun a => ‖a‖)
  have hae : ∀ᵐ θ ∂volume, |deriv (hullSupp A) θ| ≤ B := by
    filter_upwards [(tieSet_countable A).ae_notMem volume] with θ hθ
    exact abs_deriv_hullSupp_le hA hθ
  have hm : Measurable (deriv (hullSupp A)) := measurable_deriv _
  have hae1 : ∀ᵐ θ ∂volume, ‖deriv (hullSupp A) θ‖ ≤ B := by
    filter_upwards [hae] with θ hθ
    rwa [Real.norm_eq_abs]
  have hae2 : ∀ᵐ θ ∂volume, ‖deriv (hullSupp A) θ ^ 2‖ ≤ B ^ 2 := by
    filter_upwards [hae] with θ hθ
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_restrict_of_ae hae1)
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_restrict_of_ae hae1)
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne (hm.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_ae hae2)
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne (hm.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_ae hae2)

end Erdos99Lean
