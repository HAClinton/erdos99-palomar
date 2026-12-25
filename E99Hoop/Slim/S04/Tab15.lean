module

public import E99Hoop.Slim.S05.W15b198
public import E99Hoop.Sound.Sides
public import E99Hoop.Sound.Consts
public import E99Hoop.Cert.TreeLoss
public import E99Hoop.Cert.RealsSpec

@[expose] public section

/-!
# The two tables with 15 waves: constants and conditions

Tables: `E99Hoop/Slim/S05/W15b198.lean` (S05). Here:

* `constR15`, `constA15`: the sixteen constants (each about 0.5 percent above the value found in floats); that they are bounds is proved in
  `B15R.lean`, `B15A.lean` (`stepBounds_R15`, `stepBounds_A15`);
* `good_R15`, `good_A15`: `Good`; `lR15_is`, `lA15_is`, `kR15_is`, `kA15_is`: the integer constants of the kernel functions;
* `claimSymm_R15`, `claimSymm_A15`: `ClaimSymm` from the mirrors;
* `deg_R15`, `deg_A15`: `|p|, |q| ≤ 3`; `norm_R15`, `norm_A15`: `2/√3 ≤ ‖k‖`.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05

namespace E99Hoop.Slim.S04

noncomputable section

/- ### The constants -/

/-- The constants of Table R with 15 waves. -/
def constR15 : StepConst where
  a20 := 11.55
  a10 := 0.877
  a11 := 4.893
  a02 := 6.666
  a01 := 1.195
  c40 := 2558
  c31 := 897.4
  c22 := 409.8
  c21 := 64.13
  c13 := 239.1
  c12 := 32.30
  c11 := 4.947
  c04 := 332.7
  c03 := 44.33
  c02 := 6.737
  c01 := 1.205

/-- The constants of Table A with 15 waves. -/
def constA15 : StepConst where
  a20 := 9.524
  a10 := 0.783
  a11 := 5.048
  a02 := 7.727
  a01 := 1.291
  c40 := 2325
  c31 := 917.6
  c22 := 498.7
  c21 := 65.71
  c13 := 307.3
  c12 := 37.99
  c11 := 5.136
  c04 := 427.5
  c03 := 54.81
  c02 := 7.852
  c01 := 1.307

theorem good_R15 : Good constR15 := by
  constructor <;> norm_num [StepConst.l0, StepConst.g2, StepConst.g4, StepConst.s0, StepConst.d4, constR15]

theorem good_A15 : Good constA15 := by
  constructor <;> norm_num [StepConst.l0, StepConst.g2, StepConst.g4, StepConst.s0, StepConst.d4, constA15]

/-- `s0, l0, g2, g4, d0, a11, a02, a01` in thousandths, `tip` in millionths: Table R. -/
def lR15 : LConst := ⟨19411, 4144, 58394, 22004024, 19250, 4893, 6666, 1195, 36656600⟩
/-- The same for Table A. -/
def lA15 : LConst := ⟨18542, 4148, 57276, 23800230, 16892, 5048, 7727, 1291, 37346920⟩

theorem lR15_is : lR15.Is constR15 := by
  constructor <;> norm_num [lR15, constR15, StepConst.s0, StepConst.l0, StepConst.g2, StepConst.g4, StepConst.d4, boundTip]

theorem lA15_is : lA15.Is constA15 := by
  constructor <;> norm_num [lA15, constA15, StepConst.s0, StepConst.l0, StepConst.g2, StepConst.g4, StepConst.d4, boundTip]

/-- `c40, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01` in thousandths: Table R. -/
def kR15 : KConst := ⟨2558000, 897400, 409800, 64130, 239100, 32300, 4947, 332700, 44330, 6737, 1205⟩
/-- The same for Table A. -/
def kA15 : KConst := ⟨2325000, 917600, 498700, 65710, 307300, 37990, 5136, 427500, 54810, 7852, 1307⟩

theorem kR15_is : kR15.Is constR15 := by constructor <;> norm_num [kR15, constR15]

theorem kA15_is : kA15.Is constA15 := by constructor <;> norm_num [kA15, constA15]

/- ### The mirrors -/

theorem claimSymm_A15 : ClaimSymm (tablePhi (W15b198.tableA.map IntWave.toCoef)) := by
  refine claimSymm_of_mirror (Φ := W15b198.phiA) (tablePhi_odd _) mirX 0 (fun O R θ => ?_) W15b198.phiA_mirror
  rw [mirX_add, mirX_smul]
  congr 2
  apply ext2 <;> simp

theorem claimSymm_R15 : ClaimSymm (tablePhi (W15b198.tableR.map IntWave.toCoef)) := by
  refine claimSymm_of_mirror (Φ := W15b198.phiR) (tablePhi_odd _) (fun v => -mirX v) π (fun O R θ => ?_) W15b198.phiR_mirror
  change -mirX (O + R • e θ) = -mirX O + R • e (π - θ)
  rw [mirX_add, mirX_smul, neg_add, ← smul_neg]
  congr 2
  apply ext2 <;> simp [Real.cos_pi_sub, Real.sin_pi_sub]

/- ### Degrees and lengths -/

theorem deg_R15 : ∀ w ∈ W15b198.tableR.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 := by
  have h : ∀ r ∈ W15b198.tableR, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr

theorem deg_A15 : ∀ w ∈ W15b198.tableA.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 := by
  have h : ∀ r ∈ W15b198.tableA, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr

theorem deg4_R15 : ∀ w ∈ W15b198.tableR.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 :=
  fun w hw => ⟨(deg_R15 w hw).1.trans (by norm_num), (deg_R15 w hw).2.trans (by norm_num)⟩

theorem deg4_A15 : ∀ w ∈ W15b198.tableA.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 :=
  fun w hw => ⟨(deg_A15 w hw).1.trans (by norm_num), (deg_A15 w hw).2.trans (by norm_num)⟩

/-- A frequency other than 0 has at least the length `2/√3`. -/
theorem Num_.norm_k_ge (w : WaveCoef) (h : 1 ≤ w.p * w.p - w.p * w.q + w.q * w.q) : 2 / √3 ≤ ‖w.k‖ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : w.k 0 = w.p := rfl
  have e2 : w.k 1 = (2 * w.q - w.p) / √3 := rfl
  have h1 : (1 : ℝ) ≤ (w.p : ℝ) * w.p - w.p * w.q + w.q * w.q := by exact_mod_cast h
  have h2 : ‖w.k‖ ^ 2 = 4 * ((w.p : ℝ) * w.p - w.p * w.q + w.q * w.q) / 3 := by
    rw [norm_sq_eq, e1, e2, div_pow, h3]
    ring
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (two_ne_zero : (2 : ℕ) ≠ 0)).1 ?_
  rw [h2, div_pow, h3]
  linarith

theorem norm_R15 : ∀ w ∈ W15b198.tableR.map IntWave.toCoef, 2 / √3 ≤ ‖w.k‖ := by
  have h : ∀ r ∈ W15b198.tableR, 1 ≤ r.p * r.p - r.p * r.q + r.q * r.q := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact Num_.norm_k_ge _ (h r hr)

theorem norm_A15 : ∀ w ∈ W15b198.tableA.map IntWave.toCoef, 2 / √3 ≤ ‖w.k‖ := by
  have h : ∀ r ∈ W15b198.tableA, 1 ≤ r.p * r.p - r.p * r.q + r.q * r.q := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact Num_.norm_k_ge _ (h r hr)

end

end E99Hoop.Slim.S04
