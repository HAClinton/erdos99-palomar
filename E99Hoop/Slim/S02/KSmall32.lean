module

public import E99Hoop.Slim.S02.KSmall

@[expose] public section

/-!
# Table A of `W15b198` on 32 positions a side

The factors of `s32` are at most those of `s24` (`le_s24`), so `Σ_k |g_k(β)| ≤ 0.29` and the first derivatives come from `KBnd`. `ch32_A`: `ChBounds` with S04's constants and
`D1 = 2.33`; `tabL32_A`: `Lev.TabL` for any layout. The waves in groups are `wA`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

noncomputable section

/-- The sums of `s32`. -/
def K32 : List Nat := [15003032, 14920842, 14686203, 14312410]

theorem kb_le : ∀ i ≤ 3, ∀ j ≤ 3, kb s24 i * kb s24 j ≤ kb s32 i * kb s32 j := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    simp only [Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3, Pos_.kb32_0, Pos_.kb32_1, Pos_.kb32_2, Pos_.kb32_3] <;> norm_num

/-- **The table changed by `s32` against the one changed by `s24`.** -/
theorem le_s24 {T : List IntWave} (hT : ∀ r ∈ T, KBnd.Row r) (j i : ℕ) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map (chg s32)) j i t ≤ derivSum ((T.map IntWave.toCoef).map (chg s24)) j i t := by
  rw [Sound.derivSum_eq, Sound.derivSum_eq, List.map_map, List.map_map, List.map_map, List.map_map]
  refine List.sum_le_sum fun r hr => ?_
  obtain ⟨h1, h2, -⟩ := hT r hr
  have a : 0 < kb s24 r.toCoef.p.natAbs * kb s24 r.toCoef.q.natAbs := mul_pos (kb_s24_pos _ h1) (kb_s24_pos _ h2)
  have b : 0 < kb s32 r.toCoef.p.natAbs * kb s32 r.toCoef.q.natAbs := mul_pos (kb_s32_pos _ h1) (kb_s32_pos _ h2)
  have hp := Real.pi_pos
  simp only [Function.comp_apply, Pos_.k_chg, Pos_.iteratedDeriv_wt_chg]
  rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos a, abs_of_pos b]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) a (kb_le _ h1 _ h2)) (by positivity)

/-- **`Σ|g_k| ≤ 0.29` for Table A, changed by `s32`.** -/
theorem gsum32_A (β : ℝ) : ((groupsC s32 W15b198.tableA).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 29 / 100 :=
  (KBnd.gsum_gC s32 KBnd.perm_A β).trans_le ((le_s24 KBnd.row_A 0 0 β).trans (KBnd.sum_A β))

/-- **`ChBounds` of the groups of Table A on 32 positions**, `D1 = 2.33`. -/
theorem ch32_A : ChBounds (groupsC s32 W15b198.tableA).flatten constA15N32 (233 / 100) :=
  KBnd.ch_gC s32 KBnd.perm_A four_A15N32
    (fun t => (le_s24 KBnd.row_A 1 0 t).trans ((KBnd.raw_le KBnd.row_A 1 0 t).trans (mul_le_mul_of_nonneg_left (stepBounds_A15.h10 t) (by norm_num)))) four_A15N32.k01
    (by norm_num [constA15, constA15N32])

theorem d4_A32 : constA15N32.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constA15N32]

theorem wavesOf32_A : wavesOf (groupsC s32 W15b198.tableA) = wA := by rw [← wavesOf_A, wavesOf_groupsC, wavesOf_groupsC]

/-- **Table A on 32 positions:** one kernel check and one number. -/
theorem tabL32_A {l : Lay} (h : OKK l wA) {y : ℕ} (hy : encK l K32 wA W15b198.tableA = y) :
    Lev.TabL (groupsC s32 W15b198.tableA) l.P (decK l wA y) (decC l [2, 6, 5, 2, 0] y) (29 / 100) :=
  tabL_of (by decide +kernel) (wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) gsum32_A wavesOf32_A grp_A rfl h hy

end

end E99Hoop.Slim.S02.Kn
