module

public import E99Hoop.Slim.S04.Tab24
public import E99Hoop.Cert.CircSum

@[expose] public section

/-!
# The two tables with 15 waves changed by `s24`: the sum of the moduli and the bounds of the derivatives

`gC s T`: the groups of the waves changed by `s`. `gsum24_R`, `gsum24_A`: `Σ_k |g_k(β)| ≤ 0.29` for every direction, on 17 and 18 nodes with the weights
of `s24` (in floats the maxima are 0.2553 and 0.2616). `ch24_R`, `ch24_A`: `ChBounds` of the groups with S04's constants and `D1 = 2.33`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.KBnd

open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
open E99Hoop.Sound (wt derivSum_eq FourBounds)
open E99Hoop.Sound.Bounds (RowOK PolSize norm_k_sq wsum grid nodeOK Key spans RowN nn Zn nn_cast le_Zn div_cast_le polSize)

noncomputable section

/- ### Weights -/

/-- `Σ s_j s_(j+n)` for `s24`. -/
def kn (n : ℕ) : ℕ :=
  match n with
  | 0 => 11000634
  | 1 => 10888660
  | 2 => 10575194
  | _ => 10086614

theorem kn_pos (n : ℕ) : 0 < kn n := by
  unfold kn
  split <;> norm_num

theorem kb_kn {n : ℕ} (hn : n ≤ 3) : kb s24 n = (kn n : ℝ) / (kn 0 : ℝ) := by
  interval_cases n
  · rw [Pos_.kb24_0]; norm_num [kn]
  · rw [Pos_.kb24_1]; norm_num [kn]
  · rw [Pos_.kb24_2]; norm_num [kn]
  · rw [Pos_.kb24_3]; norm_num [kn]

/-- The weight of a line. -/
def gK (i : ℕ) (r : IntWave) : ℝ := (π * ‖r.toCoef.k‖) ^ i / (kb s24 r.p.natAbs * kb s24 r.q.natAbs)
/-- The weight in units of `2^-24`, rounded up. -/
def wK (i : ℕ) (r : IntWave) : ℕ := Zn (nn r) ^ i * 2 ^ 24 * (kn 0 * kn 0) / (2 ^ (24 * i) * (kn r.p.natAbs * kn r.q.natAbs)) + 1

/-- What is asked of a line. -/
def Row (r : IntWave) : Prop := r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5

instance (r : IntWave) : Decidable (Row r) := by unfold Row; infer_instance

theorem gK_nonneg {r : IntWave} (hr : Row r) (i : ℕ) : 0 ≤ gK i r := by
  have h1 := kb_s24_pos _ hr.1
  have h2 := kb_s24_pos _ hr.2.1
  have h3 := Real.pi_pos
  unfold gK
  positivity

theorem gK_le {r : IntWave} (hr : Row r) (i : ℕ) : gK i r * 2 ^ 24 ≤ (wK i r : ℝ) := by
  have h0 : 0 ≤ π * ‖r.toCoef.k‖ := by have := Real.pi_pos; positivity
  have h1 : (π * ‖r.toCoef.k‖) ^ i ≤ ((Zn (nn r) : ℝ) / 2 ^ 24) ^ i := pow_le_pow_left₀ h0 (le_Zn r) i
  have k0 : (0 : ℝ) < kn 0 := by exact_mod_cast kn_pos 0
  have k1 : (0 : ℝ) < kn r.p.natAbs := by exact_mod_cast kn_pos _
  have k2 : (0 : ℝ) < kn r.q.natAbs := by exact_mod_cast kn_pos _
  refine le_trans ?_ (div_cast_le _ _ (Nat.mul_pos (by positivity) (Nat.mul_pos (kn_pos _) (kn_pos _))))
  rw [gK, kb_kn hr.1, kb_kn hr.2.1]
  have h2 : (π * ‖r.toCoef.k‖) ^ i / ((kn r.p.natAbs : ℝ) / kn 0 * ((kn r.q.natAbs : ℝ) / kn 0)) * 2 ^ 24 ≤
      ((Zn (nn r) : ℝ) / 2 ^ 24) ^ i / ((kn r.p.natAbs : ℝ) / kn 0 * ((kn r.q.natAbs : ℝ) / kn 0)) * 2 ^ 24 := by gcongr
  refine h2.trans (le_of_eq ?_)
  push_cast
  rw [div_pow, ← pow_mul]
  field_simp
  norm_num

theorem derivSum_eq_wsum {T : List IntWave} (hT : ∀ r ∈ T, Row r) (j i : ℕ) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map (chg s24)) j i t = wsum (gK i) T j t := by
  rw [derivSum_eq, wsum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  have h3 : 0 < kb s24 r.p.natAbs * kb s24 r.q.natAbs := mul_pos (kb_s24_pos _ (hT r hr).1) (kb_s24_pos _ (hT r hr).2.1)
  simp only [Function.comp_apply, Pos_.k_chg, Pos_.iteratedDeriv_wt_chg, gK]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show r.toCoef.p = r.p from rfl, show r.toCoef.q = r.q from rfl, abs_of_pos h3]
  ring

/-- Weight 0 against weight 1: `π|k| ≥ 3.6`. -/
theorem down {T : List IntWave} (hT : ∀ r ∈ T, Row r) (hN : ∀ r ∈ T, RowN r) (j : ℕ) (t : ℝ) : wsum (gK 0) T j t ≤ 10 / 36 * wsum (gK 1) T j t := by
  refine Sound.Bounds.wsum_le_wsum (10 / 36) (fun r hr => ?_) j t
  have h1 := norm_k_sq r.toCoef
  rw [show ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) from (nn_cast r).symm] at h1
  have h2 : 1 ≤ nn r := by
    have := hN r hr
    simp only [RowN, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  have h3 : (1 : ℝ) ≤ nn r := by exact_mod_cast h2
  have h6 := Real.pi_gt_d4
  have h9 : 1154 / 1000 ≤ ‖r.toCoef.k‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1]
    linarith
  have h10 : 36 / 10 ≤ π * ‖r.toCoef.k‖ := by
    norm_num at h6
    nlinarith
  have h11 : gK 1 r = π * ‖r.toCoef.k‖ * gK 0 r := by simp only [gK]; ring
  have h12 := mul_le_mul_of_nonneg_right h10 (gK_nonneg (hT r hr) 0)
  rw [h11]
  linarith

/-- **The sum of the moduli from the nodes.** -/
theorem sum0 {T : List IntWave} {C : StepConst} (hF : FourBounds ((T.map IntWave.toCoef).map (chg s24)) C) (hT : ∀ r ∈ T, Row r)
    (hR : ∀ r ∈ T, RowOK r ∧ RowN r) {ns : List (ℤ × ℕ)} (hns : spans ns) {κ : Key} (hj : κ.j = 0) (hW : κ.W = T.map (wK 0)) (hok : ∀ n ∈ ns, nodeOK T [κ] n = true)
    (hM : 10 / 36 * C.c21 * 2 ^ 21 ≤ (κ.M : ℝ)) (t : ℝ) : derivSum ((T.map IntWave.toCoef).map (chg s24)) 0 0 t * 2 ^ 64 ≤ (κ.C : ℝ) := by
  have h := grid hns hok (fun r hr => (hR r hr).1) (fun r hr s => polSize (hR r hr).2 s) (fun r hr => gK_nonneg (hT r hr) 0) (wK 0) (fun r hr => gK_le (hT r hr) 0)
    (κ := κ) (by simp) (by rw [hj]; norm_num) hW hM (fun s => by
      rw [hj]
      exact (down hT (fun r hr => (hR r hr).2) (0 + 2) s).trans
        (mul_le_mul_of_nonneg_left ((derivSum_eq_wsum hT 2 1 s).symm.trans_le (hF.k21 s)) (by norm_num))) t
  rw [hj] at h
  rw [derivSum_eq_wsum hT]
  exact h

/-- `1/(b_i·b_j) ≤ 1.135`. -/
theorem raw24 : ∀ i ≤ 3, ∀ j ≤ 3, i + j ≤ 5 → 1 ≤ 1135 / 1000 * (kb s24 i * kb s24 j) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> first
    | (exfalso; omega)
    | (simp only [Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3]; norm_num)

/-- The changed table against the table itself. -/
theorem raw_le {T : List IntWave} (hT : ∀ r ∈ T, Row r) (j i : ℕ) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map (chg s24)) j i t ≤ 1135 / 1000 * derivSum (T.map IntWave.toCoef) j i t := by
  rw [derivSum_eq_wsum hT, Sound.Bounds.derivSum_eq_wsum]
  refine Sound.Bounds.wsum_le_wsum _ (fun r hr => ?_) j t
  obtain ⟨h1, h2, h3⟩ := hT r hr
  have h0 : 0 < kb s24 r.p.natAbs * kb s24 r.q.natAbs := mul_pos (kb_s24_pos _ h1) (kb_s24_pos _ h2)
  have hp := Real.pi_pos
  have h5 : 0 ≤ (π * ‖r.toCoef.k‖) ^ i := by positivity
  simp only [gK, Sound.Bounds.gw, Bool.false_eq_true, if_false, div_one]
  rw [div_le_iff₀ h0]
  have h6 := mul_le_mul_of_nonneg_left (raw24 _ h1 _ h2 h3) h5
  linarith

/- ### The two tables -/

theorem row_R : ∀ r ∈ Num_.R15.tabS, Row r := by decide +kernel
theorem row_A : ∀ r ∈ W15b198.tableA, Row r := by decide +kernel

theorem deg_of {T : List IntWave} (h : ∀ r ∈ T, Row r) : ∀ w ∈ T.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5 := by
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr

def nodesR : List (ℤ × ℕ) := [(-2000, 124782), (122782, 182660), (305442, 269723), (575165, 269723), (829216, 254051), (1020865, 192162), (1213027, 211627),
  (1424654, 283678), (1708332, 283678), (1959386, 251054), (2141060, 186578), (2327638, 210153), (2537791, 286384), (2824175, 286384), (3060037, 235862),
  (3211784, 151747), (3355590, 143806)]
def nodesA : List (ℤ × ℕ) := [(-2000, 197983), (195983, 245226), (441209, 292097), (733306, 292097), (933476, 200170), (1057327, 125736), (1183063, 150255),
  (1333318, 241751), (1575069, 279534), (1854603, 279534), (2044929, 190326), (2161920, 118895), (2280815, 152807), (2433622, 241431), (2675053, 284284),
  (2959337, 284284), (3177240, 217903), (3392596, 215356)]

/-- Order 0, weight 1, the constant `0.29`. -/
def kR : Key := ⟨0, Num_.R15.tabS.map (wK 0), 41131636, 5349555781375769968⟩
def kA : Key := ⟨0, W15b198.tableA.map (wK 0), 42145015, 5349555781375769968⟩

theorem spans_R : spans nodesR := ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem spans_A : spans nodesA := ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok_R : ∀ n ∈ nodesR, nodeOK Num_.R15.tabS [kR] n = true := List.all_eq_true.1 (by decide +kernel : nodesR.all (nodeOK Num_.R15.tabS [kR]) = true)
theorem ok_A : ∀ n ∈ nodesA, nodeOK W15b198.tableA [kA] n = true := List.all_eq_true.1 (by decide +kernel : nodesA.all (nodeOK W15b198.tableA [kA]) = true)

theorem split_chg {r a b : IntWave} (l l' : List IntWave) (h : Num_.R15.IsSum r a b) (hr : Row r) (j i : ℕ) (t : ℝ) :
    derivSum (((l ++ r :: l').map IntWave.toCoef).map (chg s24)) j i t ≤ derivSum (((l ++ a :: b :: l').map IntWave.toCoef).map (chg s24)) j i t := by
  have hp := Real.pi_pos
  have ea : kb s24 a.toCoef.p.natAbs * kb s24 a.toCoef.q.natAbs = kb s24 r.toCoef.p.natAbs * kb s24 r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.1, h.1.2.1]
  have eb : kb s24 b.toCoef.p.natAbs * kb s24 b.toCoef.q.natAbs = kb s24 r.toCoef.p.natAbs * kb s24 r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.2.2.1, h.1.2.2.2]
  have h1 : (π * ‖(chg s24 r.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (chg s24 r.toCoef)) t‖ ≤
      (π * ‖(chg s24 a.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (chg s24 a.toCoef)) t‖ +
      (π * ‖(chg s24 b.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (chg s24 b.toCoef)) t‖ := by
    rw [Pos_.k_chg, Pos_.k_chg, Pos_.k_chg, Pos_.iteratedDeriv_wt_chg, Pos_.iteratedDeriv_wt_chg, Pos_.iteratedDeriv_wt_chg, ea, eb, h.k_eq.1, h.k_eq.2, h.iter,
      add_div, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith

theorem sum_R (t : ℝ) : derivSum ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) 0 0 t ≤ 29 / 100 := by
  have a := sum0 (fourBounds_s24' (deg_of row_R) (E99Hoop.Sound.StepBounds.four Num_.R15.bounds)) row_R Num_.R15.rows spans_R (κ := kR) rfl rfl ok_R
    (by norm_num [scaleC, constR15, kR]) t
  have s : derivSum (((Num_.R15.pre ++ Num_.R15.wR :: Num_.R15.post).map IntWave.toCoef).map (chg s24)) 0 0 t ≤
      derivSum ((Num_.R15.tabS.map IntWave.toCoef).map (chg s24)) 0 0 t := split_chg Num_.R15.pre Num_.R15.post Num_.R15.isSum (by decide) 0 0 t
  rw [Num_.R15.tab_eq]
  exact s.trans (((le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)).2 a).trans (by norm_num [kR]))

theorem sum_A (t : ℝ) : derivSum ((W15b198.tableA.map IntWave.toCoef).map (chg s24)) 0 0 t ≤ 29 / 100 := by
  have a := sum0 (fourBounds_s24' (deg_of row_A) (E99Hoop.Sound.StepBounds.four stepBounds_A15)) row_A Num_.A15.rows spans_A (κ := kA) rfl rfl ok_A
    (by norm_num [scaleC, constA15, kA]) t
  exact ((le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)).2 a).trans (by norm_num [kA])

theorem row_R' : ∀ r ∈ W15b198.tableR, Row r := by decide +kernel

/- ### The groups -/

/-- The groups of the waves changed by `s`. -/
def gC (s : List ℤ) (T : List IntWave) : List (List WaveCoef) := (groupsI T).map fun g : List IntWave => g.map fun r : IntWave => chg s r.toCoef

theorem chg_conjNeg (s : List ℤ) (w : WaveCoef) : chg s w.conjNeg = (chg s w).conjNeg := by
  refine IntWave.waveCoef_ext rfl rfl ?_ rfl (fun j => ?_) fun j => ?_ <;>
  · simp only [chg, WaveCoef.conjNeg, Int.natAbs_neg, map_div₀, Complex.conj_ofReal]
    ring

/-- A sum over the groups is the sum over the changed table, for functions that don't tell `k` from `-k`. -/
theorem sum_gC (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (F : WaveCoef → ℝ) (hF : ∀ w : WaveCoef, F w.conjNeg = F w) :
    ((gC s T).flatten.map F).sum = (((T.map IntWave.toCoef).map (chg s)).map F).sum := by
  rw [show (gC s T).flatten = (groupsI T).flatten.map fun r : IntWave => chg s r.toCoef by rw [gC, List.map_flatten],
    List.map_map, (hT.map _).sum_eq, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, normI]
  split
  · rw [IntWave.toCoef_cn, chg_conjNeg, hF]
  · rfl

theorem derivSum_gC (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (j i : ℕ) (t : ℝ) :
    derivSum (gC s T).flatten j i t = derivSum ((T.map IntWave.toCoef).map (chg s)) j i t := by
  rw [derivSum_dTerm, derivSum_dTerm]
  exact sum_gC s hT (dTerm j i t) (dTerm_conjNeg j i t)

theorem gsum_gC (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (β : ℝ) :
    ((gC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum = derivSum ((T.map IntWave.toCoef).map (chg s)) 0 0 β := by
  rw [← derivSum_gC s hT]
  simp only [CT.norm_gw, derivSum, pow_zero, one_mul, iteratedDeriv_zero]

theorem ch_gC (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) {C : StepConst} (h : FourBounds ((T.map IntWave.toCoef).map (chg s)) C) {a b D : ℝ}
    (ha : ∀ t, derivSum ((T.map IntWave.toCoef).map (chg s)) 1 0 t ≤ a) (hb : ∀ t, derivSum ((T.map IntWave.toCoef).map (chg s)) 0 1 t ≤ b) (hD : a + b ≤ D) :
    ChBounds (gC s T).flatten C D := by
  have k := derivSum_gC s hT
  exact ⟨fun t => (k 4 0 t).le.trans (h.k40 t), fun t => (k 3 1 t).le.trans (h.k31 t), fun t => (k 2 2 t).le.trans (h.k22 t),
    fun t => (k 2 1 t).le.trans (h.k21 t), fun t => (k 1 3 t).le.trans (h.k13 t), fun t => (k 1 2 t).le.trans (h.k12 t), fun t => (k 1 1 t).le.trans (h.k11 t),
    fun t => (k 0 4 t).le.trans (h.k04 t), fun t => (k 0 3 t).le.trans (h.k03 t), fun t => (k 0 2 t).le.trans (h.k02 t), fun t => (k 0 1 t).le.trans (h.k01 t),
    fun t => by rw [k, k]; exact (add_le_add (ha t) (hb t)).trans hD⟩

theorem perm_R : GroupPerm W15b198.tableR := by
  unfold GroupPerm
  decide +kernel
theorem perm_A : GroupPerm W15b198.tableA := by
  unfold GroupPerm
  decide +kernel

/-- **`Σ|g_k| ≤ 0.29` for Table R with 15 waves, changed by `s24`.** -/
theorem gsum24_R (β : ℝ) : ((gC s24 W15b198.tableR).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 29 / 100 := (gsum_gC s24 perm_R β).trans_le (sum_R β)
/-- **`Σ|g_k| ≤ 0.29` for Table A with 15 waves, changed by `s24`.** -/
theorem gsum24_A (β : ℝ) : ((gC s24 W15b198.tableA).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 29 / 100 := (gsum_gC s24 perm_A β).trans_le (sum_A β)

/-- **`ChBounds` of the groups of Table R**, `D1 = 2.33`. -/
theorem ch24_R : ChBounds (gC s24 W15b198.tableR).flatten constR15N24 (233 / 100) :=
  ch_gC s24 perm_R four_R15N24 (fun t => (raw_le row_R' 1 0 t).trans (mul_le_mul_of_nonneg_left (stepBounds_R15.h10 t) (by norm_num))) four_R15N24.k01
    (by norm_num [constR15, constR15N24])
/-- **`ChBounds` of the groups of Table A**, `D1 = 2.33`. -/
theorem ch24_A : ChBounds (gC s24 W15b198.tableA).flatten constA15N24 (233 / 100) :=
  ch_gC s24 perm_A four_A15N24 (fun t => (raw_le row_A 1 0 t).trans (mul_le_mul_of_nonneg_left (stepBounds_A15.h10 t) (by norm_num))) four_A15N24.k01
    (by norm_num [constA15, constA15N24])

end

end E99Hoop.Slim.S02.KBnd
