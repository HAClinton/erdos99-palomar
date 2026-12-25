module

public import E99Hoop.Slim.S04.LevelStmt

@[expose] public section

/-!
# The level design: statements between the pieces of `SideFourStmt`

Named statements only, so that the pieces can be proved side by side:

* `QuartStmt` (D1): one unit step along ANY path of its direction `β` and its midpoint `y`: four derivatives, the fourth at most S04's `quart`;
* `ArcStmt` (D2): `B(A) = arccos(R·sin A)` for `R < 1` has the derivatives `arc1 … arc4` on the whole line;
* `EPathStmt`: `e(β(s))` along a path: the bounds `ej1 … ej4`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

/-- **D1.** A step along a path: the bounds of the fourth derivative hold at every point with the bounds of the paths at that point. -/
def QuartStmt : Prop :=
  ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) →
    ∀ (β β1 β2 β3 β4 : ℝ → ℝ) (y y1 y2 y3 y4 : ℝ → ℝ²), TurnH.Chain4 β β1 β2 β3 β4 → TurnH.Chain4 y y1 y2 y3 y4 →
      ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (β s) (y s)) F1 F2 F3 F4 ∧
        ∀ s T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → |β4 s| ≤ T4 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 →
          2 * ‖y3 s‖ ≤ Z3 → 2 * ‖y4 s‖ ≤ Z4 → |F4 s| ≤ quart C T1 T2 T3 T4 Z1 Z2 Z3 Z4

/-- `e(β(s))` along a path. -/
def EPathStmt : Prop :=
  ∀ β β1 β2 β3 β4 : ℝ → ℝ, TurnH.Chain4 β β1 β2 β3 β4 → ∃ E1 E2 E3 E4 : ℝ → ℝ², TurnH.Chain4 (fun s : ℝ => e (β s)) E1 E2 E3 E4 ∧
    ∀ s v b2 b3 b4 : ℝ, |β1 s| ≤ v → |β2 s| ≤ b2 → |β3 s| ≤ b3 → |β4 s| ≤ b4 →
      ‖E1 s‖ ≤ ej1 v ∧ ‖E2 s‖ ≤ ej2 v b2 ∧ ‖E3 s‖ ≤ ej3 v b2 b3 ∧ ‖E4 s‖ ≤ ej4 v b2 b3 b4

/-- `co = cos B = R·sin A`. -/
def aco (R A : ℝ) : ℝ := R * Real.sin A
/-- `s = sin B`. -/
def asi (R A : ℝ) : ℝ := √(1 - aco R A ^ 2)
/-- `ρ = R·cos A/s`. -/
def arh (R A : ℝ) : ℝ := R * Real.cos A / asi R A
/-- `B' = -ρ`. -/
def arc1 (R A : ℝ) : ℝ := -arh R A
/-- `B'' = k·co/s³`, `k = 1 - R²`. -/
def arc2 (R A : ℝ) : ℝ := (1 - R ^ 2) * aco R A / asi R A ^ 3
/-- `B''' = k·ρ·(1 + 2co²)/s⁴`. -/
def arc3 (R A : ℝ) : ℝ := (1 - R ^ 2) * arh R A * (1 + 2 * aco R A ^ 2) / asi R A ^ 4
/-- `B'''' = k·(4co·ρ²·(2 + co²)/s⁵ - k·co·(1 + 2co²)/s⁷)`. -/
def arc4 (R A : ℝ) : ℝ := (1 - R ^ 2) * (4 * aco R A * arh R A ^ 2 * (2 + aco R A ^ 2) / asi R A ^ 5 -
  (1 - R ^ 2) * aco R A * (1 + 2 * aco R A ^ 2) / asi R A ^ 7)

/-- **D2.** The four derivatives of `B(A) = arccos(R·sin A)`. -/
def ArcStmt : Prop := ∀ R : ℝ, 0 < R → R < 1 → TurnH.Chain4 (fun A : ℝ => Real.arccos (R * Real.sin A)) (arc1 R) (arc2 R) (arc3 R) (arc4 R)

end

end E99Hoop.Slim.S18
