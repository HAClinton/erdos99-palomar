module

public import E99Hoop.Slim.S02.KFast
public import E99Hoop.Slim.S02.KSmall32

@[expose] public section

/-!
# The parameters of a level on 32 positions a side fit the layouts of 64 bits

`lpL32`: the record, `tt = 32421` (all `tt·cos(2πk/32)` within `0.143` of an integer; the least error of a side for `2^(bw + 12)·tt² ≤ 2^64`, `bw = 22`). `levRoom32_A`, `levRoom32_AM`:
`LevRoom` for Table A with `layL J`, `layM J`, `J = 4, 5, 6`, `Dc = 324`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

noncomputable section

/-- The parameters of the levels on 32 positions a side. -/
def lpL32 : Lev.LP :=
  { H := 16, ld := 5, m1 := 13, bw := 22, kR := 70368744177664, Wm := 6400, tt := 32421, e1 := 28100000000000, er := 2111062325329920, ext := 40, m2 := 27 }

theorem trig_lpL32 : Lev.TrigN 32421 32 (Lev.ctN 32421 32) (Lev.snN 32421 32) (143 / 1000) :=
  Lev.trigN_of (e := 208994734138319117303126931078428471810781754093) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

theorem eside32_le (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : Lev.ESide (layL J).P C (233 / 100) (143 / 1000) (29 / 100) 32421 15 ≤ 14595 / 1000000000 := by
  have hp := Real.pi_pos
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have e : Lev.ESide (layL J).P C (233 / 100) (143 / 1000) (29 / 100) 32421 15 =
      40 * 15 / 2 ^ 30 + 40 * (29 / 100) / 2 ^ 24 + 4 * (29 / 100) * (1 / 2 ^ 28 + 2560 / 2 ^ 30) + 3 / 4 * 15 / 2 ^ 26 + 8 * (29 / 100) * (143 / 1000) / 32421 +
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

theorem levRoom32_of {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103)
    (hC : ChBounds (groupsC s32 T).flatten C (233 / 100)) : Lev.LevRoom (groupsC s32 T) (layL J).P C (233 / 100) (29 / 100) lpL32 324 where
  pack := by
    have h : ∀ J ∈ [4, 5, 6], ((layL J).P.sx + 9 ≤ (layL J).P.F ∧ 96 * 2 ^ (layL J).P.sx * lpL32.Wm ≤ lpL32.kR ∧ 64 * lpL32.kR ≤ 2 ^ (layL J).P.F ∧ 324 ≤ lpL32.Wm) ∧ 1 ≤ lpL32.m1 ∧
        lpL32.m1 ≤ (layL J).P.sx ∧ 2 ^ lpL32.m1 ∣ Lev.bR (layL J).P lpL32 324 ∧ lpL32.bw + 3 ≤ (layL J).P.F := by decide +kernel
    obtain ⟨⟨a, b, c, d⟩, e, f, g, i⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c, d, e, f, g, i⟩
  trans := by
    have h : ∀ J ∈ [4, 5, 6], (0 < lpL32.H ∧ 2 ∣ lpL32.H ∧ 2 * lpL32.H ∣ 12582912 ∧ 2 * lpL32.H ≤ 2 ^ lpL32.ld) ∧ 0 < lpL32.tt ∧ lpL32.tt ≤ 2 ^ 140 ∧ 2 ^ (lpL32.bw + 12) * lpL32.tt ^ 2 ≤ 2 ^ (layL J).P.F ∧
        16 ≤ (layL J).P.F ∧ lpL32.ext ≤ (layL J).P.n := by decide +kernel
    obtain ⟨⟨a, b, c, d⟩, e, f, g, i, j⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c, d, e, f, g, i, j⟩
  tab := by
    have h : ∀ J ∈ [4, 5, 6], 2 ∣ (layL J).P.F ∧ 16 ≤ (layL J).P.F ∧ lpL32.m2 + (layL J).P.F / 2 ≤ (layL J).P.F + 2 := by decide +kernel
    obtain ⟨a, b, c⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c⟩
  θ_le := by
    have h : ∀ J ∈ [4, 5, 6], 4 * (Lev.thMax (layL J).P lpL32 324 + 1) ≤ 2 ^ (layL J).P.F := by decide +kernel
    exact h J (by simpa using hJ)
  ch := hC
  ff_hi := show 11 ≤ 42 by norm_num
  tt_lo := show 1024 ≤ 32421 by norm_num
  err := by
    refine ⟨143 / 1000, by norm_num, by norm_num, trig_lpL32, ?_⟩
    rw [len_groupsC, hT]
    have h := eside32_le J hd
    have h1 : ((lpL32.e1 : ℕ) : ℝ) = 28100000000000 := by
      show ((28100000000000 : ℕ) : ℝ) = 28100000000000
      norm_num
    rw [h1]
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)) 3) (by norm_num)
  cut := by
    rw [len_groupsC, hT]
    show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (26 - 13)) ≤ ((2111062325329920 : ℕ) : ℝ)
    norm_num

theorem levRoomM32_of {J : ℕ} {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst}
    (h : Lev.LevRoom (groupsC s32 T) (layL J).P C (233 / 100) (29 / 100) lpL32 324) : Lev.LevRoom (groupsC s32 T) (layM J).P C (233 / 100) (29 / 100) lpL32 324 where
  pack := ⟨h.pack.sx, h.pack.kR_lo, h.pack.kR_hi, h.pack.Dc_le, h.pack.m1_lo, h.pack.m1_hi, h.pack.dvd, h.pack.bw⟩
  trans := ⟨h.trans.H_pos, h.trans.H_even, h.trans.H_dvd, h.trans.ld, h.trans.tt_pos, h.trans.tt_hi, h.trans.room, h.trans.F_lo, h.trans.ext⟩
  tab := ⟨h.tab.F_even, h.tab.F_lo, h.tab.m2⟩
  θ_le := h.θ_le
  ch := h.ch
  ff_hi := h.ff_hi
  tt_lo := h.tt_lo
  err := by
    obtain ⟨eT, a, b, c, d⟩ := h.err
    refine ⟨eT, a, b, c, le_trans ?_ d⟩
    rw [len_groupsC, hT]
    linarith [esideM_le J lpL32.tt C (233 / 100) eT]
  cut := h.cut

/-- **`LevRoom` for Table A on 32 positions**, 192, 384 and 768 turns. -/
theorem levRoom32_A {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s32 W15b198.tableA) (layL J).P constA15N32 (233 / 100) (29 / 100) lpL32 324 :=
  levRoom32_of hJ (by decide +kernel) d4_A32 ch32_A
/-- The same with `layM`. -/
theorem levRoom32_AM {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s32 W15b198.tableA) (layM J).P constA15N32 (233 / 100) (29 / 100) lpL32 324 :=
  levRoomM32_of (by decide +kernel) (levRoom32_A hJ)

end

end E99Hoop.Slim.S02.Kn
