module

public import E99Hoop.Slim.S04.FB5R
public import E99Hoop.Slim.S04.FB5A
public import E99Hoop.Slim.S04.FB50R
public import E99Hoop.Slim.S04.FB50A

@[expose] public section

/-!
# The constants of order five for the tables of `b = .198`

Written by a script. The nine bounds of `FB5R.lean`, `FB5A.lean` and `c50` of `FB50R.lean`, `FB50A.lean`.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_

namespace E99Hoop.Slim.S04

/-- **All ten bounds for Table R of `W15b198` on the 24-grid.** -/
theorem five_R15N24 : FiveBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) const5R15N24 := by
  refine ⟨fiveLow_R15N24, fun t => ?_⟩
  have h1 : ∀ r ∈ W15b198.tableR, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
  have h2 := Pos_.derivSum_chg_le s24 (1101 / 1000) (rat_s24 (ws := W15b198.tableR.map IntWave.toCoef) fun w hw => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
    exact h1 r hr) 5 0 t
  have h3 := k50_R15 t
  have h4 : const5R15N24.c50 = 105000 := rfl
  rw [h4]
  linarith

/-- **All ten bounds for Table A of `W15b198` on the 32-grid.** -/
theorem five_A15N32 : FiveBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) const5A15N32 := by
  refine ⟨fiveLow_A15N32, fun t => ?_⟩
  have h1 : ∀ r ∈ W15b198.tableA, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
  have h2 := Pos_.derivSum_chg_le s32 (1039 / 1000) (rat_s32 (ws := W15b198.tableA.map IntWave.toCoef) fun w hw => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
    exact h1 r hr) 5 0 t
  have h3 := k50_A15 t
  have h4 : const5A15N32.c50 = 105000 := rfl
  rw [h4]
  linarith

end E99Hoop.Slim.S04
