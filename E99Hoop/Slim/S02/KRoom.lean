module

public import E99Hoop.Slim.S02.KSmall
public import E99Hoop.Slim.S02.LNum

@[expose] public section

/-!
# The parameters of a level fit the layouts of 64 bits

`lpL`: the record for 24 positions a side, `tt = 32312`. `levRoom_R`, `levRoom_A`: `LevRoom` for `layL J`, `J = 4, 5, 6` (192, 384 and 768 turns), `Dc = 324`. The error of a side is
at most `7.1684e-6`, mostly the cosines of the positions and the angles.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

noncomputable section

/-- The parameters of the levels on 24 positions a side. -/
def lpL : Lev.LP :=
  { H := 12, ld := 5, m1 := 13, bw := 22, kR := 70368744177664, Wm := 6400, tt := 32312, e1 := 13775000000000, er := 2111062325329920, ext := 40, m2 := 27 }

theorem trig_lp : Lev.TrigN 32312 24 (Lev.ctN 32312 24) (Lev.snN 32312 24) (391 / 10000) :=
  Lev.trigN_of (e := 57144714019638304101764076959206666068530418686) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

theorem eside_le (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : Lev.ESide (layL J).P C (233 / 100) (391 / 10000) (29 / 100) 32312 15 ≤ 71684 / 10000000000 := by
  have hp := Real.pi_pos
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have e : Lev.ESide (layL J).P C (233 / 100) (391 / 10000) (29 / 100) 32312 15 =
      40 * 15 / 2 ^ 30 + 40 * (29 / 100) / 2 ^ 24 + 4 * (29 / 100) * (1 / 2 ^ 28 + 2560 / 2 ^ 30) + 3 / 4 * 15 / 2 ^ 26 + 8 * (29 / 100) * (391 / 10000) / 32312 +
        2 * (3 / 128 * (2 * π / 1536) ^ 4 * C.d4 (1 / 2)) + 2 * (233 / 100) * (π / 6 * (1 / 2 ^ 31)) := by
    have hn : (((layL J).P.nn : ℕ) : ℝ) = 1536 := by
      show ((12 * 2 ^ 7 : ℕ) : ℝ) = 1536
      norm_num
    rw [Lev.ESide, hn, fine]
    simp only [layL, Nat.cast_one, Nat.cast_ofNat]
  have h5 : (2 * π / 1536) ^ 4 ≤ (4091 / 1000000) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h6 : (2 * π / 1536) ^ 4 * C.d4 (1 / 2) ≤ (4091 / 1000000) ^ 4 * 13103 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (mul_le_mul_of_nonneg_right h5 (by norm_num))
  rw [e, mul_assoc (3 / 128 : ℝ)]
  norm_num at h6 ⊢
  linarith

theorem d4_R : constR15N24.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constR15N24]
theorem d4_A : constA15N24.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constA15N24]

theorem len_groupsC (s : List ℤ) (T : List IntWave) : (groupsC s T).flatten.length = (groupsI T).flatten.length := by rw [groupsC_flatten, List.length_map]

theorem levRoom_of {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103)
    (hC : ChBounds (groupsC s24 T).flatten C (233 / 100)) : Lev.LevRoom (groupsC s24 T) (layL J).P C (233 / 100) (29 / 100) lpL 324 where
  pack := by
    have h : ∀ J ∈ [4, 5, 6], ((layL J).P.sx + 9 ≤ (layL J).P.F ∧ 96 * 2 ^ (layL J).P.sx * lpL.Wm ≤ lpL.kR ∧ 64 * lpL.kR ≤ 2 ^ (layL J).P.F ∧ 324 ≤ lpL.Wm) ∧ 1 ≤ lpL.m1 ∧
        lpL.m1 ≤ (layL J).P.sx ∧ 2 ^ lpL.m1 ∣ Lev.bR (layL J).P lpL 324 ∧ lpL.bw + 3 ≤ (layL J).P.F := by decide +kernel
    obtain ⟨⟨a, b, c, d⟩, e, f, g, i⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c, d, e, f, g, i⟩
  trans := by
    have h : ∀ J ∈ [4, 5, 6], (0 < lpL.H ∧ 2 ∣ lpL.H ∧ 2 * lpL.H ∣ 12582912 ∧ 2 * lpL.H ≤ 2 ^ lpL.ld) ∧ 0 < lpL.tt ∧ lpL.tt ≤ 2 ^ 140 ∧ 2 ^ (lpL.bw + 12) * lpL.tt ^ 2 ≤ 2 ^ (layL J).P.F ∧
        16 ≤ (layL J).P.F ∧ lpL.ext ≤ (layL J).P.n := by decide +kernel
    obtain ⟨⟨a, b, c, d⟩, e, f, g, i, j⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c, d, e, f, g, i, j⟩
  tab := by
    have h : ∀ J ∈ [4, 5, 6], 2 ∣ (layL J).P.F ∧ 16 ≤ (layL J).P.F ∧ lpL.m2 + (layL J).P.F / 2 ≤ (layL J).P.F + 2 := by decide +kernel
    obtain ⟨a, b, c⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c⟩
  θ_le := by
    have h : ∀ J ∈ [4, 5, 6], 4 * (Lev.thMax (layL J).P lpL 324 + 1) ≤ 2 ^ (layL J).P.F := by decide +kernel
    exact h J (by simpa using hJ)
  ch := hC
  ff_hi := show 11 ≤ 42 by norm_num
  tt_lo := show 1024 ≤ 32312 by norm_num
  err := by
    refine ⟨391 / 10000, by norm_num, by norm_num, trig_lp, ?_⟩
    rw [len_groupsC, hT]
    have h := eside_le J hd
    have h1 : ((lpL.e1 : ℕ) : ℝ) = 13775000000000 := by
      show ((13775000000000 : ℕ) : ℝ) = 13775000000000
      norm_num
    rw [h1]
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)) 3) (by norm_num)
  cut := by
    rw [len_groupsC, hT]
    show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (26 - 13)) ≤ ((2111062325329920 : ℕ) : ℝ)
    norm_num

/-- **`LevRoom` for Table R** on 192, 384 and 768 turns. -/
theorem levRoom_R {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layL J).P constR15N24 (233 / 100) (29 / 100) lpL 324 :=
  levRoom_of hJ (by decide +kernel) d4_R ch_R
/-- **`LevRoom` for Table A.** -/
theorem levRoom_A {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s24 W15b198.tableA) (layL J).P constA15N24 (233 / 100) (29 / 100) lpL 324 :=
  levRoom_of hJ (by decide +kernel) d4_A ch_A

end

end E99Hoop.Slim.S02.Kn
