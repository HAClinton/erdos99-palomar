module

public import E99Hoop.Slim.S05.Pair
public import E99Hoop.Wave.Cert

@[expose] public section

/-!
# A pair of tables with 15 and 15 waves for the floor b = 0.198

Written by a script; don't edit the lists by hand. Every coefficient is a pair (real part, imaginary part) of integers over `2^20`.
The tables are our solutions of the linear program for these dual vectors, scaled down to the lengths this floor needs.

* `tableP_R`, `tableP_A`: the vectors, `pR • e (π / 2)` across the rows and `pA • e 0` along a row (integer sums, by `decide`);
* `phiR_mirror`, `phiA_mirror`: the mirrors, identities between the integers of the tables;
* `existsWave_of_condC`: **from (C) for the two functions, `ExistsWave 0.198`**;
* `existsWave_of_sortedCert`: the same from the two certificates in the sorted form a kernel check supplies.

(C) for these two functions is a hypothesis of this file; `E99Hoop/Slim/W6/CertLR.lean` (the first) and
`E99Hoop/Slim/W6/CertL.lean` (the second) prove it.
The theorems used are those of `E99Hoop/Wave/`, the general form is `E99Hoop/Slim/S05/Pair.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Slim.S05.W15b198

noncomputable section

/-- Table R of this pair. -/
def tableR : List IntWave := [
  ⟨-1, 0, (19184, 8197), [(-4814, -1702), (-743, -465), (137, -282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩,
  ⟨1, 1, (19184, 8197), [(4814, 1702), (743, 465), (-137, 282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩,
  ⟨0, 1, (25488, -16762), [(0, 0), (0, 0), (0, 0)], [(-36615, 5921), (-15103, 3120), (-5299, -1496)]⟩,
  ⟨-2, -1, (0, 787), [(4969, 0), (991, 0), (-960, 0)], [(0, -5432), (0, -2369), (0, -1085)]⟩,
  ⟨-1, 1, (2457, 1343), [(-6, -2834), (1375, 349), (381, -72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨1, 2, (2457, 1343), [(6, 2834), (-1375, -349), (-381, 72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨-2, 0, (1326, 250), [(-584, 536), (-639, 205), (-194, -198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨2, 2, (1326, 250), [(584, -536), (639, -205), (194, 198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨0, 2, (720, -1226), [(0, 0), (0, 0), (0, 0)], [(-9835, -6968), (596, -3653), (319, -554)]⟩,
  ⟨-3, -1, (-186, 72), [(-1587, 269), (1281, 29), (527, 279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨3, 2, (-186, 72), [(1587, -269), (-1281, -29), (-527, -279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨-2, 1, (79, 596), [(185, -285), (136, 215), (-40, 649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨2, 3, (79, 596), [(-185, 285), (-136, -215), (40, -649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨-1, 2, (644, 508), [(694, 664), (-640, 355), (97, -181)], [(2021, -2626), (701, -405), (-4, 383)]⟩,
  ⟨1, 3, (644, 508), [(-694, -664), (640, -355), (-97, 181)], [(2021, -2626), (701, -405), (-4, 383)]⟩]

/-- Table A of this pair. -/
def tableA : List IntWave := [
  ⟨0, 1, (0, 19696), [(6400, 0), (3697, 0), (2817, 0)], [(0, -10742), (0, -3964), (0, -2564)]⟩,
  ⟨1, 1, (21744, -11179), [(-3020, 1342), (-1086, 1744), (-500, -100)], [(-9951, -699), (-131, 1836), (817, 1100)]⟩,
  ⟨1, 0, (21744, -11179), [(3020, -1342), (1086, -1744), (500, 100)], [(-9951, -699), (-131, 1836), (817, 1100)]⟩,
  ⟨1, 2, (240, 364), [(510, -1620), (1345, 1159), (366, 843)], [(-1765, -1694), (-1311, -961), (-553, -434)]⟩,
  ⟨1, -1, (240, 364), [(-510, 1620), (-1345, -1159), (-366, -843)], [(-1765, -1694), (-1311, -961), (-553, -434)]⟩,
  ⟨2, 1, (5969, 297), [(0, 0), (0, 0), (0, 0)], [(-6628, -6170), (-3255, -499), (-860, -612)]⟩,
  ⟨0, 2, (0, 1165), [(-976, 0), (-2149, 0), (-1058, 0)], [(0, -3139), (0, -1896), (0, -234)]⟩,
  ⟨2, 2, (1874, -1141), [(37, -1698), (-729, -803), (122, -169)], [(-5462, -1478), (654, 1660), (-834, 142)]⟩,
  ⟨2, 0, (1874, -1141), [(-37, 1698), (729, 803), (-122, 169)], [(-5462, -1478), (654, 1660), (-834, 142)]⟩,
  ⟨1, 3, (116, -31), [(1511, 1891), (-415, -1297), (-117, -272)], [(2557, -656), (2115, 1650), (-595, -185)]⟩,
  ⟨1, -2, (116, -31), [(-1511, -1891), (415, 1297), (117, 272)], [(2557, -656), (2115, 1650), (-595, -185)]⟩,
  ⟨2, 3, (196, 510), [(-20, 945), (-387, -451), (255, 539)], [(370, -1633), (-111, -731), (452, -307)]⟩,
  ⟨2, -1, (196, 510), [(20, -945), (387, 451), (-255, -539)], [(370, -1633), (-111, -731), (452, -307)]⟩,
  ⟨3, 2, (632, 1419), [(1426, -208), (856, 952), (391, 129)], [(1082, -5195), (251, -189), (725, -96)]⟩,
  ⟨3, 1, (632, 1419), [(-1426, 208), (-856, -952), (-391, -129)], [(1082, -5195), (251, -189), (725, -96)]⟩]

/-- `Φ_R` of this pair. -/
def phiR : ℝ² → ℝ² → ℝ := tablePhi (tableR.map IntWave.toCoef)
/-- `Φ_A` of this pair. -/
def phiA : ℝ² → ℝ² → ℝ := tablePhi (tableA.map IntWave.toCoef)

/-- `|P_R| = 59485π/(524288√3)`. -/
def pR : ℝ := 59485 * π / (524288 * √3)
/-- `|P_A| = 34105π/524288`. -/
def pA : ℝ := 34105 * π / 524288

/-- `P_R = |P_R|·e(90°)`, across the rows of direction `e 0`. -/
theorem tableP_R : tableP (tableR.map IntWave.toCoef) = pR • e (π / 2) := by
  have h1 : (tableR.map fun r => r.c.1 * r.p).sum = 0 := by decide
  have h2 : (tableR.map fun r => r.c.1 * (2 * r.q - r.p)).sum = 118970 := by decide
  rw [tableP_int, h1, h2]
  apply ext2
  · simp
  · simp [pR]
    ring

/-- `P_A = |P_A|·e(0)`, along a row. -/
theorem tableP_A : tableP (tableA.map IntWave.toCoef) = pA • e 0 := by
  have h1 : (tableA.map fun r => r.c.1 * r.p).sum = 68210 := by decide
  have h2 : (tableA.map fun r => r.c.1 * (2 * r.q - r.p)).sum = 0 := by decide
  rw [tableP_int, h1, h2]
  apply ext2
  · simp [pA]
    ring
  · simp

theorem pA_ge : (0.2043609 : ℝ) ≤ pA := by
  rw [pA, le_div_iff₀ (by norm_num)]
  linarith [Real.pi_gt_d6]

theorem pR_ge : (0.2057911 : ℝ) ≤ pR := by
  have h3 : √3 ≤ 1.7320509 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [pR, le_div_iff₀ (by positivity)]
  linarith [Real.pi_gt_d6]

/-- The twelve images of the two vectors reach `0.198` in every direction (split at `0.249`). -/
theorem twelve (x : ℝ) : (∃ j : ℤ, (0.198 : ℝ) ≤ pA * Real.cos (j * (π / 3) - x)) ∨
    ∃ j : ℤ, (0.198 : ℝ) ≤ pR * Real.cos (j * (π / 3) + π / 2 - x) := by
  have hA := pA_ge
  have hR := pR_ge
  have hlt := Real.pi_lt_d6
  have hgt := Real.pi_gt_d6
  have hu0 : (0 : ℝ) ≤ π / 6 - 0.249 := by linarith
  have hu1 : π / 6 - 0.249 ≤ 0.2745989 := by linarith
  have hu2 : (π / 6 - 0.249) * (π / 6 - 0.249) ≤ 0.2745989 * 0.2745989 := mul_le_mul hu1 hu1 hu0 (by norm_num)
  have hsq : (0.2745989 : ℝ) * 0.2745989 ≤ 0.07540456 := by norm_num
  have h2 : (0.962297 : ℝ) ≤ 1 - (π / 6 - 0.249) ^ 2 / 2 := by nlinarith
  refine twelve_of (d₀ := 0.249) (by linarith) (by linarith) (by norm_num) (by linarith) ?_ ?_ x
  · calc (0.198 : ℝ) ≤ 0.2043609 * (1 - 0.249 ^ 2 / 2) := by norm_num
      _ ≤ pA * (1 - 0.249 ^ 2 / 2) := mul_le_mul_of_nonneg_right hA (by norm_num)
  · calc (0.198 : ℝ) ≤ 0.2057911 * 0.962297 := by norm_num
      _ ≤ pR * (1 - (π / 6 - 0.249) ^ 2 / 2) := mul_le_mul hR h2 (by norm_num) (by linarith)

/-- **From (C) for the two functions of this pair, `ExistsWave 0.198`.** -/
theorem existsWave_of_condC (hR : CondC phiR) (hA : CondC phiA) : ExistsWave 0.198 :=
  existsWave_of_pair _ _ pR pA 0.198 tableP_R tableP_A twelve hR hA

/-- The mirror of Table A, in the line of `P_A`: an identity between the integers of the table. -/
theorem phiA_mirror (p q : ℝ²) : phiA (mirX p) (mirX q) = -phiA p q :=
  table_mirror tableA IntWave.mirA mirX IntWave.phi_mirA (by decide) p q

/-- The mirror of Table R, in the line of `P_R`. -/
theorem phiR_mirror (p q : ℝ²) : phiR (-mirX p) (-mirX q) = -phiR p q :=
  table_mirror tableR IntWave.mirR (fun v => -mirX v) IntWave.phi_mirR (by decide) p q

theorem condC_A_of_sorted (h : SortedCert phiA) : CondC phiA :=
  condC_of_sorted (tablePhi_odd _) (fun _ hv => tablePhi_add_lat _ hv) mirX dist_mirX
    (fun p q r => by rw [← mirX_sub, ← mirX_sub, cross_mirX]) phiA_mirror h

theorem condC_R_of_sorted (h : SortedCert phiR) : CondC phiR :=
  condC_of_sorted (tablePhi_odd _) (fun _ hv => tablePhi_add_lat _ hv) (fun v => -mirX v)
    (fun p q => by rw [dist_neg_neg, dist_mirX])
    (fun p q r => by
      rw [← cross_mirX, mirX_sub, mirX_sub]
      simp only [cross, PiLp.sub_apply, PiLp.neg_apply]
      ring) phiR_mirror h

/-- **`ExistsWave 0.198` from the two certificates** in the sorted form a kernel check would supply. -/
theorem existsWave_of_sortedCert (hR : SortedCert phiR) (hA : SortedCert phiA) : ExistsWave 0.198 :=
  existsWave_of_condC (condC_R_of_sorted hR) (condC_A_of_sorted hA)

end

end E99Hoop.Slim.S05.W15b198
