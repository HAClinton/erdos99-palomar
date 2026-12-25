module

public import E99Hoop.Slim.S02.KSmall
public import E99Hoop.Slim.S02.LNum

@[expose] public section

/-!
# The parameters of a level fit the layouts of 128 bits

`lpF8`, `lpF9`: the records for 24 positions a side, `tt = 2^40`, on `3072` and `6144` nodes. `levRoom_FR8`, `levRoom_FA8`, `levRoom_FR9`, `levRoom_FA9`: `LevRoom` for `layF L J 0`,
`J = 6, 7, 8` (768, 1536 and 3072 turns), `Dc = 324`. The error of a side is at most `1.0771e-8` for `L = 8` and `6.938e-10` for `L = 9`, nearly all of it the interpolation.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

noncomputable section

/-- The parameters of the levels on 24 positions a side in 128 bits, 3072 nodes. -/
def lpF8 : Lev.LP :=
  { H := 12, ld := 5, m1 := 15, bw := 34, kR := 576460752303423488, Wm := 6400, tt := 1099511627776, e1 := 20696070000, er := 1030792151040, ext := 40, m2 := 56 }
/-- The same on 6144 nodes. -/
def lpF9 : Lev.LP :=
  { H := 12, ld := 5, m1 := 15, bw := 34, kR := 576460752303423488, Wm := 6400, tt := 1099511627776, e1 := 1333138000, er := 1030792151040, ext := 40, m2 := 56 }

theorem trig_lpF : Lev.TrigN 1099511627776 24 (Lev.ctN 1099511627776 24) (Lev.snN 1099511627776 24) (501 / 1000) :=
  Lev.trigN_half (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem esideF_le (L J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) {q E : ℝ} (hq : 2 * π / ((12 * 2 ^ L : ℕ) : ℝ) ≤ q)
    (hE : 22 / 10 ^ 12 + 2 * (3 / 128 * (q ^ 4 * 13103)) ≤ E) : Lev.ESide (layF L J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 ≤ E := by
  have hp := Real.pi_pos
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have e : Lev.ESide (layF L J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 =
      40 * 15 / 2 ^ 62 + 40 * (29 / 100) / 2 ^ 50 + 4 * (29 / 100) * (1 / 2 ^ 60 + 2560 / 2 ^ 61) + 3 / 4 * 15 / 2 ^ 39 + 8 * (29 / 100) * (501 / 1000) / 1099511627776 +
        2 * (3 / 128 * (2 * π / ((12 * 2 ^ L : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) + 2 * (233 / 100) * (π / 6 * (1 / 2 ^ 60)) := by
    have hn : (((layF L J 0).P.nn : ℕ) : ℝ) = ((12 * 2 ^ L : ℕ) : ℝ) := rfl
    rw [Lev.ESide, hn, fine]
    simp only [layF, Nat.cast_one, Nat.cast_ofNat]
  have h0 : 0 ≤ 2 * π / ((12 * 2 ^ L : ℕ) : ℝ) := by positivity
  have h5 : (2 * π / ((12 * 2 ^ L : ℕ) : ℝ)) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ h0 hq 4
  have h6 : (2 * π / ((12 * 2 ^ L : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2) ≤ q ^ 4 * 13103 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (mul_le_mul_of_nonneg_right h5 (by norm_num))
  rw [e, mul_assoc (3 / 128 : ℝ)]
  generalize (2 * π / ((12 * 2 ^ L : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2) = X at h6 ⊢
  generalize q ^ 4 * 13103 = Y at h6 hE
  norm_num at hE ⊢
  linarith

theorem q8 : 2 * π / ((12 * 2 ^ 8 : ℕ) : ℝ) ≤ 2045313 / 10 ^ 9 := by
  have h4 := Real.pi_lt_d4
  norm_num at h4 ⊢
  linarith
theorem q9 : 2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ) ≤ 1022657 / 10 ^ 9 := by
  have h4 := Real.pi_lt_d4
  norm_num at h4 ⊢
  linarith

/-- **The error of a side**, 3072 nodes. -/
theorem eside8 (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) :
    Lev.ESide (layF 8 J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 ≤ 10770585 / 10 ^ 15 := esideF_le 8 J hd q8 (by norm_num)
/-- **The error of a side**, 6144 nodes. -/
theorem eside9 (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) :
    Lev.ESide (layF 9 J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 ≤ 6937877 / 10 ^ 16 := esideF_le 9 J hd q9 (by norm_num)

theorem d4_FR : constR15N24.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constR15N24]
theorem d4_FA : constA15N24.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constA15N24]

theorem lenF_groupsC (s : List ℤ) (T : List IntWave) : (groupsC s T).flatten.length = (groupsI T).flatten.length := by rw [groupsC_flatten, List.length_map]

/-- All integer conditions, for a record and the two numbers of a layout. -/
abbrev RoomF (l : Lev.LP) (P : Par) : Prop :=
  ((P.sx + 9 ≤ P.F ∧ 96 * 2 ^ P.sx * l.Wm ≤ l.kR ∧ 64 * l.kR ≤ 2 ^ P.F ∧ 324 ≤ l.Wm) ∧ 1 ≤ l.m1 ∧ l.m1 ≤ P.sx ∧ 2 ^ l.m1 ∣ Lev.bR P l 324 ∧ l.bw + 3 ≤ P.F) ∧
    ((0 < l.H ∧ 2 ∣ l.H ∧ 2 * l.H ∣ 12582912 ∧ 2 * l.H ≤ 2 ^ l.ld) ∧ 0 < l.tt ∧ l.tt ≤ 2 ^ 140 ∧ 2 ^ (l.bw + 12) * l.tt ^ 2 ≤ 2 ^ P.F ∧ 16 ≤ P.F ∧ l.ext ≤ P.n) ∧
      (2 ∣ P.F ∧ 16 ≤ P.F ∧ l.m2 + P.F / 2 ≤ P.F + 2) ∧ 4 * (Lev.thMax P l 324 + 1) ≤ 2 ^ P.F

theorem levRoomF_of {L J : ℕ} {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst} (hC : ChBounds (groupsC s24 T).flatten C (233 / 100)) {l : Lev.LP}
    (h : RoomF l (layF L J 0).P) (hH : l.H = 12) (ht : l.tt = 1099511627776) (hm : l.m1 = 15) (hr : l.er = 1030792151040) {E : ℝ}
    (hE : Lev.ESide (layF L J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 ≤ E) (he : 2 ^ 60 * (5 / 3 * E) + 3 ≤ (l.e1 : ℝ)) :
    Lev.LevRoom (groupsC s24 T) (layF L J 0).P C (233 / 100) (29 / 100) l 324 where
  pack := by
    obtain ⟨⟨⟨a, b, c, d⟩, e, f, g, i⟩, -⟩ := h
    exact ⟨a, b, c, d, e, f, g, i⟩
  trans := by
    obtain ⟨-, ⟨⟨a, b, c, d⟩, e, f, g, i, j⟩, -⟩ := h
    exact ⟨a, b, c, d, e, f, g, i, j⟩
  tab := by
    obtain ⟨-, -, ⟨a, b, c⟩, -⟩ := h
    exact ⟨a, b, c⟩
  θ_le := h.2.2.2
  ch := hC
  ff_hi := show 40 ≤ 42 by norm_num
  tt_lo := by rw [ht]; norm_num
  err := by
    refine ⟨501 / 1000, by norm_num, by norm_num, ?_, ?_⟩
    · rw [hH, ht]
      exact trig_lpF
    · rw [lenF_groupsC, hT, ht]
      exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by norm_num)) (by positivity)) 3) he
  cut := by
    rw [lenF_groupsC, hT, hm, hr]
    show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (39 - 15)) ≤ ((1030792151040 : ℕ) : ℝ)
    norm_num

theorem roomF8 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : RoomF lpF8 (layF 8 J 0).P := by rcases hJ with rfl | rfl | rfl <;> decide +kernel
theorem roomF9 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : RoomF lpF9 (layF 9 J 0).P := by rcases hJ with rfl | rfl | rfl <;> decide +kernel

theorem e1_8 : (2 : ℝ) ^ 60 * (5 / 3 * (10770585 / 10 ^ 15)) + 3 ≤ ((lpF8.e1 : ℕ) : ℝ) := by
  show (2 : ℝ) ^ 60 * (5 / 3 * (10770585 / 10 ^ 15)) + 3 ≤ ((20696070000 : ℕ) : ℝ)
  norm_num
theorem e1_9 : (2 : ℝ) ^ 60 * (5 / 3 * (6937877 / 10 ^ 16)) + 3 ≤ ((lpF9.e1 : ℕ) : ℝ) := by
  show (2 : ℝ) ^ 60 * (5 / 3 * (6937877 / 10 ^ 16)) + 3 ≤ ((1333138000 : ℕ) : ℝ)
  norm_num

/-- **`LevRoom` for Table R**, 128 bits and 3072 nodes, on 768, 1536 and 3072 turns. -/
theorem levRoom_FR8 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layF 8 J 0).P constR15N24 (233 / 100) (29 / 100) lpF8 324 :=
  levRoomF_of (by decide +kernel) ch_R (roomF8 hJ) rfl rfl rfl rfl (eside8 J d4_FR) e1_8
/-- **`LevRoom` for Table A**, 3072 nodes. -/
theorem levRoom_FA8 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : Lev.LevRoom (groupsC s24 W15b198.tableA) (layF 8 J 0).P constA15N24 (233 / 100) (29 / 100) lpF8 324 :=
  levRoomF_of (by decide +kernel) ch_A (roomF8 hJ) rfl rfl rfl rfl (eside8 J d4_FA) e1_8
/-- **`LevRoom` for Table R**, 128 bits and 6144 nodes. -/
theorem levRoom_FR9 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layF 9 J 0).P constR15N24 (233 / 100) (29 / 100) lpF9 324 :=
  levRoomF_of (by decide +kernel) ch_R (roomF9 hJ) rfl rfl rfl rfl (eside9 J d4_FR) e1_9
/-- **`LevRoom` for Table A**, 6144 nodes. -/
theorem levRoom_FA9 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : Lev.LevRoom (groupsC s24 W15b198.tableA) (layF 9 J 0).P constA15N24 (233 / 100) (29 / 100) lpF9 324 :=
  levRoomF_of (by decide +kernel) ch_A (roomF9 hJ) rfl rfl rfl rfl (eside9 J d4_FA) e1_9

end

end E99Hoop.Slim.S02.Kn
