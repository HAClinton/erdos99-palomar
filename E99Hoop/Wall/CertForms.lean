module

public import E99Hoop.Wall.Statements

@[expose] public section

/-!
# The two forms in which certified walls enter `WallCert` (Lean push HWALL, helper G)

* `CellCost K R r0 r1 val`: what a list of windows on one cell of slopes gives (helper E, with `ListBound`).
* `FamCost a b F C X`: what a family of runs along the lattice vector `(a, b)` gives (helper F).

The slope of a tilt `τ` is `tan τ / √3`. The angle of the vector `(a, b)` of `L₀` is `arctan (√3 · b / (2a + b))`, of slope `b / (2a + b)`.
-/

open Real

namespace E99Hoop.Cert

noncomputable section

/-- At every good tilt with slope in `[r0 / R, r1 / R]` there are walls of cost at most `√3/4 - (√3/2) cos τ · val / K`. -/
def CellCost (K R r0 r1 val : ℕ) : Prop :=
  ∀ τ : ℝ, GoodTilt τ → 0 < τ → τ < π / 6 → (r0 : ℝ) / R ≤ Real.tan τ / √3 → Real.tan τ / √3 ≤ (r1 : ℝ) / R →
    ∃ c ∈ wallCosts τ, c ≤ √3 / 4 - √3 / 2 * Real.cos τ * ((val : ℝ) / K)

/-- The angle of the lattice vector `(a, b)` to the row `(1, 0)`. -/
def vecAngle (a b : ℕ) : ℝ := Real.arctan (√3 * ((b : ℝ) / (2 * a + b)))

/-- At every good tilt at distance `x`, `0 < x ≤ X`, from the angle of `(a, b)` there are walls of cost at most `F + C x`. -/
def FamCost (a b : ℕ) (F C X : ℝ) : Prop :=
  ∀ τ : ℝ, GoodTilt τ → 0 < |τ - vecAngle a b| → |τ - vecAngle a b| ≤ X → ∃ c ∈ wallCosts τ, c ≤ F + C * |τ - vecAngle a b|

theorem FamCost.mono {a b : ℕ} {F C X F' C' X' : ℝ} (h : FamCost a b F C X) (hF : F ≤ F') (hC : C ≤ C') (hX : X' ≤ X) :
    FamCost a b F' C' X' := by
  intro τ hG h0 h1
  obtain ⟨c, hc, h2⟩ := h τ hG h0 (h1.trans hX)
  exact ⟨c, hc, h2.trans (add_le_add hF (mul_le_mul_of_nonneg_right hC (abs_nonneg _)))⟩

end

end E99Hoop.Cert
