module

public import E99Hoop.Slim.S04.B15R
public import E99Hoop.Slim.S04.B15A
public import E99Hoop.Slim.S04.Pos

@[expose] public section

/-!
# The two tables with 15 waves on the position grids with 24 and 32 points a side

Written by a script; don't edit by hand. The table changed by the kernel `s24` (`s32`) of `Pos.lean` has as
constants those of `Tab15.lean` times 1.101 (1.039), rounded up to thousandths: `four_R15N24`, `four_A15N24`, `four_R15N32`, `four_A15N32`; the integer
constants of the kernel functions: `kR15N24_is`, and so on. The five `a`-constants (the table itself) stay.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05

namespace E99Hoop.Slim.S04

noncomputable section

/-- No wave of Table R has `|p| = |q| = 3`. -/
theorem deg5_R15 : ∀ w ∈ W15b198.tableR.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5 := by
  have h : ∀ r ∈ W15b198.tableR, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr

/-- No wave of Table A has `|p| = |q| = 3`. -/
theorem deg5_A15 : ∀ w ∈ W15b198.tableA.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5 := by
  have h : ∀ r ∈ W15b198.tableA, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr

/-- The constants of Table R on the 24-grid. -/
def constR15N24 : StepConst where
  a20 := 11.55
  a10 := 0.877
  a11 := 4.893
  a02 := 6.666
  a01 := 1.195
  c40 := 2816.358
  c31 := 988.038
  c22 := 451.19
  c21 := 70.608
  c13 := 263.25
  c12 := 35.563
  c11 := 5.447
  c04 := 366.303
  c03 := 48.808
  c02 := 7.418
  c01 := 1.327

theorem four_R15N24 : FourBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) constR15N24 := by
  refine FourBounds.mono (fourBounds_s24' deg5_R15 (E99Hoop.Sound.StepBounds.four stepBounds_R15)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [scaleC, constR15, constR15N24]

/-- `c40, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01` in thousandths. -/
def kR15N24 : KConst := ⟨2816358, 988038, 451190, 70608, 263250, 35563, 5447, 366303, 48808, 7418, 1327⟩

theorem kR15N24_is : kR15N24.Is constR15N24 := by constructor <;> norm_num [kR15N24, constR15N24]

/-- The constants of Table A on the 24-grid. -/
def constA15N24 : StepConst where
  a20 := 9.524
  a10 := 0.783
  a11 := 5.048
  a02 := 7.727
  a01 := 1.291
  c40 := 2559.825
  c31 := 1010.278
  c22 := 549.069
  c21 := 72.347
  c13 := 338.338
  c12 := 41.827
  c11 := 5.655
  c04 := 470.678
  c03 := 60.346
  c02 := 8.646
  c01 := 1.44

theorem four_A15N24 : FourBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s24)) constA15N24 := by
  refine FourBounds.mono (fourBounds_s24' deg5_A15 (E99Hoop.Sound.StepBounds.four stepBounds_A15)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [scaleC, constA15, constA15N24]

/-- `c40, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01` in thousandths. -/
def kA15N24 : KConst := ⟨2559825, 1010278, 549069, 72347, 338338, 41827, 5655, 470678, 60346, 8646, 1440⟩

theorem kA15N24_is : kA15N24.Is constA15N24 := by constructor <;> norm_num [kA15N24, constA15N24]

/-- The constants of Table R on the 32-grid. -/
def constR15N32 : StepConst where
  a20 := 11.55
  a10 := 0.877
  a11 := 4.893
  a02 := 6.666
  a01 := 1.195
  c40 := 2657.762
  c31 := 932.399
  c22 := 425.783
  c21 := 66.632
  c13 := 248.425
  c12 := 33.56
  c11 := 5.14
  c04 := 345.676
  c03 := 46.059
  c02 := 7
  c01 := 1.252

theorem four_R15N32 : FourBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s32)) constR15N32 := by
  refine FourBounds.mono (fourBounds_s32' deg5_R15 (E99Hoop.Sound.StepBounds.four stepBounds_R15)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [scaleC, constR15, constR15N32]

/-- `c40, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01` in thousandths. -/
def kR15N32 : KConst := ⟨2657762, 932399, 425783, 66632, 248425, 33560, 5140, 345676, 46059, 7000, 1252⟩

theorem kR15N32_is : kR15N32.Is constR15N32 := by constructor <;> norm_num [kR15N32, constR15N32]

/-- The constants of Table A on the 32-grid. -/
def constA15N32 : StepConst where
  a20 := 9.524
  a10 := 0.783
  a11 := 5.048
  a02 := 7.727
  a01 := 1.291
  c40 := 2415.675
  c31 := 953.387
  c22 := 518.15
  c21 := 68.273
  c13 := 319.285
  c12 := 39.472
  c11 := 5.337
  c04 := 444.173
  c03 := 56.948
  c02 := 8.159
  c01 := 1.358

theorem four_A15N32 : FourBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) constA15N32 := by
  refine FourBounds.mono (fourBounds_s32' deg5_A15 (E99Hoop.Sound.StepBounds.four stepBounds_A15)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [scaleC, constA15, constA15N32]

/-- `c40, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01` in thousandths. -/
def kA15N32 : KConst := ⟨2415675, 953387, 518150, 68273, 319285, 39472, 5337, 444173, 56948, 8159, 1358⟩

theorem kA15N32_is : kA15N32.Is constA15N32 := by constructor <;> norm_num [kA15N32, constA15N32]

end

end E99Hoop.Slim.S04
