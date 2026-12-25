module

public import E99Hoop.Basic

@[expose] public section

/-!
# Interface: flat walls (Sections 4 and 9.1.1)

* `WallBasics` (Lemmas 4.2, 4.4): `w` is measurable and lies between 0 and `√3/4`. (That it is even and has period 60° is proved in `WallFacts.lean`.)
* `WallCert` (Lemma 4.8, Theorem 4.9): the certified walls, by three numbers.
* `WallFinite`, `RowFinite`: the finite form `WallBound`, `RowBound` says the same as `w`, `eRim`.
* `CStarFloor b` (`GAINR:CSTAR`), `CStarUpper` (9.2), `WallNear30` (Lemma X4).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- **Lemmas 4.2 and 4.4.** -/
def WallBasics : Prop := Measurable w ∧ ∀ τ, 0 ≤ w τ ∧ w τ ≤ √3 / 4

/-- **Lemma 4.8 (c) and Theorem 4.9**: at almost every tilt `w ≤ f°`, a function with values at most .393059 whose parts above .3540 and .3750 have means at most
.01272 and .00211 over the tilts (an interval of length `π/3`). -/
def WallCert : Prop :=
  ∃ f : ℝ → ℝ, Measurable f ∧ Function.Periodic f (π / 3) ∧ (∀ᵐ τ, w τ ≤ f τ) ∧ (∀ τ, 0 ≤ f τ ∧ f τ ≤ 0.393059) ∧
    (∫ τ in Set.Ioc 0 (π / 3), max (f τ - 0.3540) 0) ≤ 0.01272 * (π / 3) ∧
    (∫ τ in Set.Ioc 0 (π / 3), max (f τ - 0.3750) 0) ≤ 0.00211 * (π / 3)

/-- The finite form of the walls says the same as the text's: every lower bound below `w τ` holds for finite walls, at a tilt with no lattice vector
along the wall. -/
def WallFinite : Prop := ∀ τ, GoodTilt τ → WallBound τ (w τ)

/-- The same at exactly 30° for walls that carry the unit row. -/
def RowFinite : Prop := RowBound (π / 6) cStar

/-- `C0 = (√3 - 1)/4 = .18301…`, the cost of the bare lattice at exactly 30° with its first line on the wall. -/
def C0 : ℝ := (√3 - 1) / 4

/-- **`GAINR:CSTAR`** (section 4 of GAIN30 with fix S1): `c_* ≥ b`. -/
def CStarFloor (b : ℝ) : Prop := b ≤ cStar

/-- **(9.2)**: `c_* ≤ (3 - √3)/4`. -/
def CStarUpper : Prop := cStar ≤ (3 - √3) / 4

/-- **Lemma X4**: near 30°, but not at 30°, free walls cost at most `c_* - (c_* - C0)²`, up to `ε`. -/
def WallNear30 : Prop :=
  ∀ ε > 0, ∃ x₀ > 0, ∀ x : ℝ, 0 < |x| → |x| ≤ x₀ → w (π / 6 + x) ≤ cStar - (cStar - C0) ^ 2 + ε

theorem C0_lt : C0 < 0.18302 := by
  have h : √3 < 1.73208 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold C0
  linarith

theorem C0_lt_cStar (h : CStarFloor 0.2044) : C0 < cStar := by
  have := C0_lt
  unfold CStarFloor at h
  linarith

end

end E99Hoop
