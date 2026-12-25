module

public import E99Hoop.Slim.S04.FB5
public import E99Hoop.Slim.S04.LevelStmt

@[expose] public section

/-!
# The turn error near the two tips: definitions

At the unit triangle and at the shape `(1, 1, √3)` the function `fL` is 0 for every turn and centre. So near them its fourth derivative in the turn is at most
`ka·|α - α_tip| + kb·(b₁ + b₂)`. This file: definitions only (`Tip5Step`, `Tip5Geo`, `Tip5` prove the bound, `Tip5Pan`, `Tip5Num` use it).

* `qB`, `qZ`: how fast the fourth derivative of a turning step changes with its direction and with its midpoint (`Z` twice the distance of the midpoint from the centre);
* `sideT`: a side that turns rigidly; `Rad`, `Near`: the radii of its four steps, two sides that lie near each other;
* `TurnB`, `TipK`, `TipK.Ok`: the bound as the panels use it; `Pan.ErrT`: `Pan.Err` with this bound in the place of `C.d4tot`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04.Tip5

noncomputable section

/- ### Steps and sides -/

/-- The change with the direction. -/
def qB (C : StepConst) (C5 : StepConst5) (Z : ℝ) : ℝ :=
  C5.c50 + 4 * (Z * C5.c41) + 6 * (Z ^ 2 * C5.c32 + Z * C.c31) + 4 * (Z ^ 3 * C5.c23 + 3 * Z ^ 2 * C.c22 + Z * C.c21) +
    (Z ^ 4 * C5.c14 + 6 * Z ^ 3 * C.c13 + 7 * Z ^ 2 * C.c12 + Z * C.c11)

/-- The change with (twice) the midpoint. -/
def qZ (C : StepConst) (C5 : StepConst5) (Z : ℝ) : ℝ :=
  C5.c41 + 4 * (C.c31 + Z * C5.c32) + 6 * (C.c21 + 3 * Z * C.c22 + Z ^ 2 * C5.c23) + 4 * (C.c11 + 7 * Z * C.c12 + 6 * Z ^ 2 * C.c13 + Z ^ 3 * C5.c14) +
    (C.c01 + 15 * Z * C.c02 + 25 * Z ^ 2 * C.c03 + 10 * Z ^ 3 * C.c04 + Z ^ 4 * C5.c05)

/-- A side that turns rigidly about `O`: its midpoint `O + m` and its direction `δ` at the turn 0. -/
def sideT (ws : List WaveCoef) (O m : ℝ²) (δ B t : ℝ) : ℝ := sideVal ws (O + rot t m) (t + δ) B

/-- Twice the radii of the midpoints of the four steps of a side, in the order of `sideVal`. -/
def Rad (m : ℝ²) (δ B P Q : ℝ) : Prop :=
  2 * ‖m - (1 / 2 : ℝ) • e (δ - B)‖ ≤ P ∧ 2 * ‖m + (1 / 2 : ℝ) • e (δ - B)‖ ≤ Q ∧ 2 * ‖m - (1 / 2 : ℝ) • e (δ + B)‖ ≤ Q ∧
    2 * ‖m + (1 / 2 : ℝ) • e (δ + B)‖ ≤ P

/-- Two sides near each other: the directions of their steps differ by at most `u`, twice the midpoints of the steps by at most `w`. -/
def Near (Z₁ Z₂ : ℝ) (m : ℝ²) (δ B : ℝ) (m' : ℝ²) (δ' B' u w : ℝ) : Prop :=
  |δ - δ'| + |B - B'| ≤ u ∧ 2 * ‖m - m'‖ + u ≤ w ∧ ((Rad m δ B Z₁ Z₂ ∧ Rad m' δ' B' Z₁ Z₂) ∨ (Rad m δ B Z₂ Z₁ ∧ Rad m' δ' B' Z₂ Z₁))

/- ### The three sides of a triangle on the circle with the radius `R`, the apex at the angle `θ`, half arcs `A₂` (after the apex) and `A₁` (before it) -/

def mY (R A₂ θ : ℝ) : ℝ² := (R * Real.cos A₂) • e (θ + A₂)
def dY (A₂ θ : ℝ) : ℝ := θ + A₂ + π / 2
def mX (R A₁ θ : ℝ) : ℝ² := (R * Real.cos A₁) • e (θ - A₁)
def dX (A₁ θ : ℝ) : ℝ := θ - A₁ + π / 2
def mF (R A₁ A₂ θ : ℝ) : ℝ² := (R * Real.cos (π - A₁ - A₂)) • e (θ + π + A₂ - A₁)
def dF (A₁ A₂ θ : ℝ) : ℝ := θ + π + A₂ - A₁ + π / 2
def op (R A : ℝ) : ℝ := Real.arccos (R * Real.sin A)

/-- The three sides, all moved by `v`. -/
def three (ws : List WaveCoef) (O v : ℝ²) (R A₁ A₂ θ t : ℝ) : ℝ :=
  sideT ws O (mY R A₂ θ + v) (dY A₂ θ) (op R A₂) t + sideT ws O (mF R A₁ A₂ θ + v) (dF A₁ A₂ θ) (op R (π - A₁ - A₂)) t +
    sideT ws O (mX R A₁ θ + v) (dX A₁ θ) (op R A₁) t

/-- The shape `(α, b₁, b₂)` lies near a tip triangle (`α₀`, turned by `θ`, moved by `v`): side by side, with the sums `U`, `W` of the changes. -/
def TipNear (Z₁ Z₂ α₀ α b₁ b₂ U W : ℝ) : Prop :=
  ∃ (θ : ℝ) (v : ℝ²) (u₁ u₂ u₃ w₁ w₂ w₃ : ℝ),
    Near Z₁ Z₂ (mY (circR α) (α + b₂) 0) (dY (α + b₂) 0) (op (circR α) (α + b₂)) (mY (circR α₀) α₀ θ + v) (dY α₀ θ) (op (circR α₀) α₀) u₁ w₁ ∧
    Near Z₁ Z₂ (mF (circR α) (α + b₁) (α + b₂) 0) (dF (α + b₁) (α + b₂) 0) (op (circR α) (π - (α + b₁) - (α + b₂)))
      (mF (circR α₀) α₀ α₀ θ + v) (dF α₀ α₀ θ) (op (circR α₀) (π - α₀ - α₀)) u₂ w₂ ∧
    Near Z₁ Z₂ (mX (circR α) (α + b₁) 0) (dX (α + b₁) 0) (op (circR α) (α + b₁)) (mX (circR α₀) α₀ θ + v) (dX α₀ θ) (op (circR α₀) α₀) u₃ w₃ ∧
    u₁ + u₂ + u₃ ≤ U ∧ w₁ + w₂ + w₃ ≤ W

/- ### The bound as the panels use it -/

/-- `D` bounds the fourth derivative of `fL` in the turn, for the shape `(α, b₁, b₂)` and every centre. -/
def TurnB (ws : List WaveCoef) (α b₁ b₂ D : ℝ) : Prop :=
  ∀ O : ℝ², ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun t : ℝ => fL ws O α t (2 * b₁) (2 * b₂)) F1 F2 F3 F4 ∧ ∀ t : ℝ, |F4 t| ≤ D

/-- The two constants of a tip (radians); `zero`: the tip is the shape `(1, 1, √3)`, otherwise the unit triangle. -/
structure TipK where
  zero : Bool
  ka : ℕ
  kb : ℕ

namespace TipK

variable (K : TipK)

/-- The distance of the level from the tip. -/
def da (α : ℝ) : ℝ := if K.zero = true then α - π / 6 else π / 3 - α

/-- Where the bound holds: up to 31 degrees and `b₁ + b₂ ≤ 1` degree, from 54 degrees on. -/
def Reg (α s : ℝ) : Prop := if K.zero = true then α ≤ π / 6 + π / 180 ∧ s ≤ π / 180 else 3 * π / 10 ≤ α

/-- The bound. -/
def bd (α s : ℝ) : ℝ := (K.ka : ℝ) * K.da α + (K.kb : ℝ) * s

/-- The constants are right for a table. -/
def Ok (ws : List WaveCoef) : Prop :=
  ∀ α b₁ b₂ : ℝ, AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)) → K.Reg α (b₁ + b₂) → TurnB ws α b₁ b₂ (K.bd α (b₁ + b₂))

end TipK

/-- The error of the tests with the bound `D` of the fourth derivative in the turn. -/
def errT (D Mc : ℝ) (n : ℕ) (d Kx νx Ky : ℝ) : ℝ := 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * D + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * Mc

/-- The greatest `b₁ + b₂` of a panel, in units. -/
def sTop (p : Pan) : ℕ := (p.toRec 0).u₁ + (p.toRec 0).v₁

end

end E99Hoop.Slim.S04.Tip5

namespace E99Hoop.Slim.S04

noncomputable section

/-- **`Pan.Err` near a tip:** the turn error with `K.bd` at the panel's level and its greatest `b₁ + b₂`. -/
def Pan.ErrT (p : Pan) (C : StepConst) (K : Tip5.TipK) (m' : ℕ) : Prop :=
  0 < p.n ∧ 0 < p.g ∧ p.a ≤ 2 ^ 20 ∧ p.j₀ ≤ p.j₁ ∧ p.k₀ ≤ p.k₁ ∧ 2 * p.a + p.g * (p.hx + p.hy) ≤ 4 * 2 ^ 20 ∧
    K.Reg (π / 6 + ang p.a) (ang (Tip5.sTop p)) ∧ ∃ M₁ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₃ ∧
    SideLe C (circR (π / 6 + ang p.a)) (ang (2 ^ 20 + p.a + p.g * min p.lx p.ly)) (ang (2 ^ 20 + p.a + p.g * max p.hx p.hy)) M₁ ∧
    SideLe C (circR (π / 6 + ang p.a)) (ang (4 * 2 ^ 20 - (2 * p.a + p.g * (p.hx + p.hy)))) (ang (4 * 2 ^ 20 - (2 * p.a + p.g * (p.lx + p.ly)))) M₃ ∧
    (m' : ℝ) / 2 ^ 60 + Tip5.errT (K.bd (π / 6 + ang p.a) (ang (Tip5.sTop p))) (M₁ + M₃) p.n (2 * ang p.g) ((p.Kx : ℝ) / 1152) ((p.νx : ℝ) / 9)
      ((p.Ky : ℝ) / 1152) ≤ (p.m : ℝ) / 2 ^ 60

end

end E99Hoop.Slim.S04
