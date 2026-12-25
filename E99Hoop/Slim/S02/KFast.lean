module

public import E99Hoop.Slim.S02.KRoom

@[expose] public section

/-!
# Layouts of 64 bits with a shorter `E`

`layM J` is `layL J` with `sm = 36`, `se = 21` for `30`, `28`: a product with `E` takes 23 bits, not 30. The error of a side does not grow, so `LevRoom` holds with the same `lpL`.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

noncomputable section

/-- Digits of 64 bits, `L = 7`, `12·2^J` turns, `E` to 21 bits. -/
def layM (J : Nat) : Lay :=
  ⟨⟨64, 32, 3 * 2 ^ (J - 3), 36, 24, 21, 26, 1024, 30, 7, 11⟩, ⟨128, 32, 3 * 2 ^ (J - 3), 60, 10, 61, 40, 1024, 62, 7, 11⟩, ⟨64, 32, 12, 54, 62, 46, 64, 64, 36⟩,
    J, 16, 3 * 2 ^ (J - 4), 5, 9, 0, 1, 0⟩

theorem esideM_le (J tt : ℕ) (C : StepConst) (D1 eT : ℝ) : Lev.ESide (layM J).P C D1 eT (29 / 100) tt 15 ≤ Lev.ESide (layL J).P C D1 eT (29 / 100) tt 15 := by
  have h : 40 * ((15 : ℕ) : ℝ) / 2 ^ 36 + 4 * (29 / 100) * (1 / 2 ^ 21 + 2560 / 2 ^ 30) ≤ 40 * ((15 : ℕ) : ℝ) / 2 ^ 30 + 4 * (29 / 100) * (1 / 2 ^ 28 + 2560 / 2 ^ 30) := by norm_num
  rw [Lev.ESide, Lev.ESide, show (layM J).P.nn = (layL J).P.nn from rfl, show fine (layM J).P 1 = fine (layL J).P 1 from rfl]
  generalize 2 * (3 / 128 * (2 * π / ((layL J).P.nn : ℝ)) ^ 4 * C.d4 (1 / 2)) = X
  generalize 2 * D1 * fine (layL J).P 1 = Y
  generalize 8 * (29 / 100) * eT / (tt : ℝ) = Z
  simp only [layL, layM]
  linarith

theorem levRoomM_of {J : ℕ} {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst}
    (h : Lev.LevRoom (groupsC s24 T) (layL J).P C (233 / 100) (29 / 100) lpL 324) : Lev.LevRoom (groupsC s24 T) (layM J).P C (233 / 100) (29 / 100) lpL 324 where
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
    linarith [esideM_le J lpL.tt C (233 / 100) eT]
  cut := h.cut

/-- **`LevRoom` for Table R** on 192, 384 and 768 turns. -/
theorem levRoom_RM {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layM J).P constR15N24 (233 / 100) (29 / 100) lpL 324 :=
  levRoomM_of (by decide +kernel) (levRoom_R hJ)
/-- **`LevRoom` for Table A.** -/
theorem levRoom_AM {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s24 W15b198.tableA) (layM J).P constA15N24 (233 / 100) (29 / 100) lpL 324 :=
  levRoomM_of (by decide +kernel) (levRoom_A hJ)

end

end E99Hoop.Slim.S02.Kn
