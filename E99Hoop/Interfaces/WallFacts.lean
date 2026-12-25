module

public import E99Hoop.Interfaces.Walls

@[expose] public section

/-!
# Small facts on `w`, `eRim`, `tiltDist`

`w` and `eRim` have period 60° (`w_periodic`, `eRim_periodic`); `tiltDist` is continuous; `exists_offset`: a tilt at distance `x` from `β` modulo 60° is `β ± x` up
to a multiple of 60°.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

theorem w_periodic : Function.Periodic w (π / 3) := by
  intro τ
  simp only [w, wallCosts, unitLattice_add_pi_div_three]

theorem eRim_periodic : Function.Periodic eRim (π / 3) := by
  intro τ
  simp only [eRim, rimCosts, unitLattice_add_pi_div_three]

theorem continuous_tiltDist (β : ℝ) : Continuous fun α => tiltDist α β := by
  unfold tiltDist
  exact continuous_norm.comp ((AddCircle.continuous_mk' (π / 3)).comp (continuous_id.sub continuous_const))

theorem exists_offset (α β : ℝ) : ∃ (x : ℝ) (k : ℤ), α = β + x + k * (π / 3) ∧ tiltDist α β = |x| := by
  refine ⟨α - β - round ((π / 3)⁻¹ * (α - β)) * (π / 3), round ((π / 3)⁻¹ * (α - β)), by ring, ?_⟩
  rw [tiltDist, AddCircle.norm_eq]

theorem tiltDist_add_int (α β : ℝ) (k : ℤ) : tiltDist (α + k * (π / 3)) β = tiltDist α β := by
  unfold tiltDist
  congr 1
  rw [show α + k * (π / 3) - β = (α - β) + k * (π / 3) by ring, AddCircle.coe_add, add_eq_left, ← zsmul_eq_mul]
  exact AddCircle.coe_eq_zero_iff _ |>.2 ⟨k, rfl⟩

theorem w_add_int (τ : ℝ) (k : ℤ) : w (τ + k * (π / 3)) = w τ := w_periodic.int_mul k τ

/-- **Lemma X4 in the cheaper form** (section 6.5 of h4's RESULT.md): half the saving. The last step needs no more. -/
def WallNear30Half : Prop :=
  ∀ ε > 0, ∃ x₀ > 0, ∀ x : ℝ, 0 < |x| → |x| ≤ x₀ → w (π / 6 + x) ≤ cStar - (cStar - C0) ^ 2 / 2 + ε

theorem WallNear30.half (h : WallNear30) : WallNear30Half := fun ε hε => by
  obtain ⟨x₀, h0, h1⟩ := h ε hε
  exact ⟨x₀, h0, fun x hx hx' => (h1 x hx hx').trans (by linarith [sq_nonneg (cStar - C0)])⟩

/-- The tilts at distance 0 from `β` modulo 60° are countably many. -/
theorem countable_tiltDist_zero (β : ℝ) : {α | tiltDist α β = 0}.Countable := by
  refine (Set.countable_range fun k : ℤ => β + k * (π / 3)).mono ?_
  intro α hα
  obtain ⟨x, k, h1, h2⟩ := exists_offset α β
  rw [Set.mem_ofPred_eq, h2, abs_eq_zero] at hα
  exact ⟨k, by rw [h1, hα]; ring⟩

end E99Hoop
