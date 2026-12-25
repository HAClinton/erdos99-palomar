module

public import E99Hoop.Slim.S02.KRoomF
public import E99Hoop.Slim.S02.KSmall32

@[expose] public section

/-!
# Two cheap classes for the panels at the tips

6144 nodes as in `layF 9`, but shorter digits and a shorter `E`. `layG J`, `lpG9`: 96 bits, `E` to 33 bits, 24 positions a side; `layH J`, `lpH9s`: 102 bits, `E` to 34 bits, 32
positions a side. `levRoom_RG`, `levRoom32_AH`: `LevRoom` for `J = 6, 7, 8, 9` (768 to 6144 turns), `Dc = 324`. The error of a side is at most `1.2e-9`, more than half of it the
interpolation.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

noncomputable section

/-- Digits of 96 bits, `L = 9`, `12·2^J` turns, `E` to 33 bits. -/
def layG (J : Nat) : Lay :=
  ⟨⟨96, 32, 3 * 2 ^ (J - 3), 56, 36, 33, 44, 1024, 46, 9, 40⟩, ⟨192, 32, 3 * 2 ^ (J - 3), 96, 10, 89, 62, 1024, 90, 9, 40⟩, ⟨96, 32, 48, 88, 98, 75, 93, 96, 56⟩,
    J, 16, 3 * 2 ^ (J - 4), 8, 12, 1, 2, 0⟩
/-- Digits of 102 bits, `L = 9`, `12·2^J` turns, `E` to 34 bits. -/
def layH (J : Nat) : Lay :=
  ⟨⟨102, 32, 3 * 2 ^ (J - 3), 61, 37, 34, 44, 1024, 49, 9, 40⟩, ⟨192, 32, 3 * 2 ^ (J - 3), 96, 10, 89, 67, 1024, 90, 9, 40⟩, ⟨96, 32, 48, 88, 98, 75, 93, 102, 61⟩,
    J, 16, 3 * 2 ^ (J - 4), 8, 12, 1, 2, 0⟩

/-- The parameters of the levels on 24 positions a side in 96 bits, 6144 nodes. -/
def lpG9 : Lev.LP :=
  { H := 12, ld := 5, m1 := 19, bw := 34, kR := 18446744073709551616, Wm := 6400, tt := 30800160, e1 := 2304420116, er := 515396075520, ext := 40, m2 := 43 }
/-- The parameters of the levels on 32 positions a side in 102 bits, 6144 nodes. -/
def lpH9s : Lev.LP :=
  { H := 16, ld := 5, m1 := 20, bw := 33, kR := 18446744073709551616, Wm := 6400, tt := 326828970, e1 := 2085197088, er := 1030792151040, ext := 40, m2 := 46 }

namespace Tip

theorem trigG : Lev.TrigN 30800160 24 (Lev.ctN 30800160 24) (Lev.snN 30800160 24) (24 / 10000) :=
  Lev.trigN_of (e := 3507603929594167003688843598519079231404556183) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
theorem trigH : Lev.TrigN 326828970 32 (Lev.ctN 326828970 32) (Lev.snN 326828970 32) (36 / 1000) :=
  Lev.trigN_of (e := 52614058943912505055332653977786188540277138907) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- `LevRoom` for a table of 15 waves from the integer conditions and two numbers. -/
theorem levRoom_of {s : List ℤ} {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst} (hC : ChBounds (groupsC s T).flatten C (233 / 100)) {P : Par} {l : Lev.LP}
    (h : RoomF l P) (hff : P.ff ≤ 42) (htt : 1024 ≤ l.tt) {eT E : ℝ} (h0 : 0 ≤ eT) (h1 : eT < 1)
    (ht : Lev.TrigN l.tt (2 * l.H) (Lev.ctN l.tt (2 * l.H)) (Lev.snN l.tt (2 * l.H)) eT) (hE : Lev.ESide P C (233 / 100) eT (29 / 100) l.tt 15 ≤ E)
    (he : 2 ^ 60 * (5 / 3 * E) + 3 ≤ (l.e1 : ℝ)) (hr : (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (P.sx - l.m1)) ≤ l.er) :
    Lev.LevRoom (groupsC s T) P C (233 / 100) (29 / 100) l 324 where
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
  ff_hi := hff
  tt_lo := htt
  err := by
    refine ⟨eT, h0, h1, ht, ?_⟩
    rw [lenF_groupsC, hT]
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by norm_num)) (by positivity)) 3) he
  cut := by
    rw [lenF_groupsC, hT]
    exact hr

/-- The interpolation on 6144 nodes. -/
theorem interp {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : 2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) ≤ 2 * (3 / 128 * ((1022657 / 10 ^ 9) ^ 4 * 13103)) := by
  have h5 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) q9 4
  have h6 := (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4)).trans (mul_le_mul_of_nonneg_right h5 (by norm_num))
  rw [mul_assoc (3 / 128 : ℝ)]
  linarith

theorem esideG (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : Lev.ESide (layG J).P C (233 / 100) (24 / 10000) (29 / 100) 30800160 15 ≤ 11992595 / 10 ^ 16 := by
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have h := interp hd
  have e : Lev.ESide (layG J).P C (233 / 100) (24 / 10000) (29 / 100) 30800160 15 =
      40 * 15 / 2 ^ 56 + 40 * (29 / 100) / 2 ^ 36 + 4 * (29 / 100) * (1 / 2 ^ 33 + 2560 / 2 ^ 46) + 3 / 4 * 15 / 2 ^ 44 + 8 * (29 / 100) * (24 / 10000) / 30800160 +
        2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) + 2 * (233 / 100) * (π / 6 * (1 / 2 ^ 60)) := by
    have hn : (((layG J).P.nn : ℕ) : ℝ) = ((12 * 2 ^ 9 : ℕ) : ℝ) := rfl
    rw [Lev.ESide, hn, fine]
    simp only [layG, Nat.cast_one, Nat.cast_ofNat]
  rw [e]
  generalize 2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) = X at h ⊢
  norm_num at h ⊢
  linarith

theorem esideH (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : Lev.ESide (layH J).P C (233 / 100) (36 / 1000) (29 / 100) 326828970 15 ≤ 10851721 / 10 ^ 16 := by
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have h := interp hd
  have e : Lev.ESide (layH J).P C (233 / 100) (36 / 1000) (29 / 100) 326828970 15 =
      40 * 15 / 2 ^ 61 + 40 * (29 / 100) / 2 ^ 37 + 4 * (29 / 100) * (1 / 2 ^ 34 + 2560 / 2 ^ 49) + 3 / 4 * 15 / 2 ^ 44 + 8 * (29 / 100) * (36 / 1000) / 326828970 +
        2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) + 2 * (233 / 100) * (π / 6 * (1 / 2 ^ 60)) := by
    have hn : (((layH J).P.nn : ℕ) : ℝ) = ((12 * 2 ^ 9 : ℕ) : ℝ) := rfl
    rw [Lev.ESide, hn, fine]
    simp only [layH, Nat.cast_one, Nat.cast_ofNat]
  rw [e]
  generalize 2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) = X at h ⊢
  norm_num at h ⊢
  linarith

theorem roomG {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8 ∨ J = 9) : RoomF lpG9 (layG J).P := by rcases hJ with rfl | rfl | rfl | rfl <;> decide +kernel
theorem roomH {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8 ∨ J = 9) : RoomF lpH9s (layH J).P := by rcases hJ with rfl | rfl | rfl | rfl <;> decide +kernel

end Tip

/-- **`LevRoom` for Table R**, 96 bits, 24 positions a side, on 768, 1536, 3072 and 6144 turns. -/
theorem levRoom_RG {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8 ∨ J = 9) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layG J).P constR15N24 (233 / 100) (29 / 100) lpG9 324 :=
  Tip.levRoom_of (by decide +kernel) ch_R (Tip.roomG hJ) (show 40 ≤ 42 by norm_num) (show 1024 ≤ 30800160 by norm_num) (by norm_num) (by norm_num) Tip.trigG (Tip.esideG J d4_FR)
    (by
      show (2 : ℝ) ^ 60 * (5 / 3 * (11992595 / 10 ^ 16)) + 3 ≤ ((2304420116 : ℕ) : ℝ)
      norm_num)
    (by
      show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (44 - 19)) ≤ ((515396075520 : ℕ) : ℝ)
      norm_num)

/-- **`LevRoom` for Table A on 32 positions a side**, 102 bits, on 768, 1536, 3072 and 6144 turns. -/
theorem levRoom32_AH {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8 ∨ J = 9) : Lev.LevRoom (groupsC s32 W15b198.tableA) (layH J).P constA15N32 (233 / 100) (29 / 100) lpH9s 324 :=
  Tip.levRoom_of (by decide +kernel) ch32_A (Tip.roomH hJ) (show 40 ≤ 42 by norm_num) (show 1024 ≤ 326828970 by norm_num) (by norm_num) (by norm_num) Tip.trigH (Tip.esideH J d4_A32)
    (by
      show (2 : ℝ) ^ 60 * (5 / 3 * (10851721 / 10 ^ 16)) + 3 ≤ ((2085197088 : ℕ) : ℝ)
      norm_num)
    (by
      show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (44 - 20)) ≤ ((1030792151040 : ℕ) : ℝ)
      norm_num)

end

end E99Hoop.Slim.S02.Kn
