module

public import E99Hoop.Cert.Spec
public import E99Hoop.Sound.Consts

@[expose] public section

/-!
# The two tables as five groups of waves (push PAIRCERT, helper E)

* `changed_cn`: the changed wave of `-k` with the negated conjugates is the same operation on the changed wave, so it has the same `Φ` and the same derivative
  bounds (`phi_changed_cn`, `norm_iter_changed_cn`);
* `groups_perm_R`, `groups_perm_A`: the groups are a permutation of the lines, each brought to `p ≥ 0` (checked by `decide`);
* `groupPhi_R`, `groupPhi_A : GroupPhi …`; `wavesOK_R`, `wavesOK_A : WavesOK …`; `wavesOf_R`, `wavesOf_A`: the lists of numerals for the kernel;
* `chBounds_R`, `chBounds_A`: `ChBounds` of the groups from `StepBounds` of the table, with `D1 = 1.1·a10 + c01`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/- ### `-k` in place of `k` -/

theorem changed_conjNeg (w : WaveCoef) : changed w.conjNeg = (changed w).conjNeg := by
  refine IntWave.waveCoef_ext rfl rfl ?_ rfl (fun j => ?_) fun j => ?_ <;>
  · simp only [changed, WaveCoef.conjNeg, Int.natAbs_neg, map_div₀, Complex.conj_ofReal]
    ring

theorem changed_cn (r : IntWave) : changed r.cn.toCoef = (changed r.toCoef).conjNeg := by rw [IntWave.toCoef_cn, changed_conjNeg]

theorem phi_changed_cn (r : IntWave) (p q : ℝ²) : (changed r.cn.toCoef).phi p q = (changed r.toCoef).phi p q := by
  rw [changed_cn, WaveCoef.phi_conjNeg]

theorem iter_conjNeg (w : WaveCoef) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (Sound.wt w.conjNeg) t = (starRingEnd ℂ) (iteratedDeriv j (Sound.wt w) t) := by
  induction j generalizing t with
  | zero =>
    rw [iteratedDeriv_zero, iteratedDeriv_zero]
    exact w.W_conjNeg (e t)
  | succ j ih =>
    have h : HasDerivAt (fun x : ℝ => (starRingEnd ℂ) (iteratedDeriv j (Sound.wt w) x)) ((starRingEnd ℂ) (iteratedDeriv (j + 1) (Sound.wt w) t)) t :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (Sound.hasDerivAt_wt w j t))
    rw [iteratedDeriv_succ, show iteratedDeriv j (Sound.wt w.conjNeg) = fun x : ℝ => (starRingEnd ℂ) (iteratedDeriv j (Sound.wt w) x) from funext ih]
    exact h.deriv

/-- A summand of `derivSum`. -/
def dTerm (j i : ℕ) (t : ℝ) (w : WaveCoef) : ℝ := (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (Sound.wt w) t‖

theorem derivSum_dTerm (ws : List WaveCoef) (j i : ℕ) (t : ℝ) : derivSum ws j i t = (ws.map (dTerm j i t)).sum := rfl

theorem dTerm_conjNeg (j i : ℕ) (t : ℝ) (w : WaveCoef) : dTerm j i t w.conjNeg = dTerm j i t w := by
  rw [dTerm, dTerm, WaveCoef.k_conjNeg, norm_neg, iter_conjNeg, RCLike.norm_conj]

/- ### Sums over the groups -/

/-- The groups hold the lines of the table, each as `normI` makes it. -/
def GroupPerm (T : List IntWave) : Prop := (groupsI T).flatten.Perm (T.map normI)

theorem groupsW_flatten (T : List IntWave) : (groupsW T).flatten = (groupsI T).flatten.map fun r : IntWave => changed r.toCoef := by
  rw [groupsW, List.map_flatten]

/-- A sum over the groups is the sum over the changed table, for functions that don't tell `k` from `-k`. -/
theorem sum_groupsW {T : List IntWave} (hT : GroupPerm T) (F : WaveCoef → ℝ) (hF : ∀ w : WaveCoef, F w.conjNeg = F w) :
    ((groupsW T).flatten.map F).sum = (((T.map IntWave.toCoef).map changed).map F).sum := by
  rw [groupsW_flatten, List.map_map, (hT.map _).sum_eq, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, normI]
  split
  · rw [changed_cn, hF]
  · rfl

theorem groupPhi_of_perm {T : List IntWave} (hT : GroupPerm T) : GroupPhi T := by
  funext p q
  exact sum_groupsW hT (fun w : WaveCoef => w.phi p q) fun w => w.phi_conjNeg p q

theorem derivSum_groupsW {T : List IntWave} (hT : GroupPerm T) (j i : ℕ) (t : ℝ) :
    derivSum (groupsW T).flatten j i t = derivSum ((T.map IntWave.toCoef).map changed) j i t := by
  rw [derivSum_dTerm, derivSum_dTerm]
  exact sum_groupsW hT (dTerm j i t) (dTerm_conjNeg j i t)

/- ### The constants -/

theorem kerB_ge {n : ℕ} (hn : n ≤ 4) : 96 / 100 ≤ kerB n := by
  have h : ∀ n ≤ 4, 96 * ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum ≤
      100 * ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum := by decide +kernel
  have h0 : 0 < ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum := by decide +kernel
  have h1 : (96 : ℝ) * ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum : ℤ) : ℝ) ≤
      100 * ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum : ℤ) : ℝ) := by exact_mod_cast h n hn
  have h2 : (0 : ℝ) < ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum : ℤ) : ℝ) := by exact_mod_cast h0
  rw [kerB, le_div_iff₀ h2]
  linarith

/-- The change of the coefficients costs at most 10%. -/
theorem derivSum_changed_le (ws : List WaveCoef) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (j i : ℕ) (t : ℝ) :
    derivSum (ws.map changed) j i t ≤ 1.1 * derivSum ws j i t := by
  rw [Sound.derivSum_eq, Sound.derivSum_eq, List.map_map, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun w hw => ?_
  have hp := kerB_ge (hws w hw).1
  have hq := kerB_ge (hws w hw).2
  have hpq : 1 / 1.1 ≤ kerB w.p.natAbs * kerB w.q.natAbs :=
    le_trans (by norm_num) (mul_le_mul hp hq (by norm_num) (by linarith) : (96 / 100 : ℝ) * (96 / 100) ≤ _)
  have h0 : 0 < kerB w.p.natAbs * kerB w.q.natAbs := lt_of_lt_of_le (by norm_num) hpq
  simp only [Function.comp_apply, Sound.k_changed, Sound.iteratedDeriv_wt_changed]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, mul_left_comm]
  have hpi := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ h0]
  have h1 := mul_le_mul_of_nonneg_left hpq (by positivity : 0 ≤ 1.1 * ‖iteratedDeriv j (Sound.wt w) t‖)
  have h2 : 1.1 * ‖iteratedDeriv j (Sound.wt w) t‖ * (1 / 1.1) = ‖iteratedDeriv j (Sound.wt w) t‖ := by ring
  linarith

theorem chBounds_of_perm {T : List IntWave} (hT : GroupPerm T) (hs : ∀ w ∈ T.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {C : StepConst}
    (h : StepBounds (T.map IntWave.toCoef) C) : ChBounds (groupsW T).flatten C (1.1 * C.a10 + C.c01) := by
  have k := derivSum_groupsW hT
  constructor
  · exact fun t => (k 4 0 t).le.trans (h.k40 t)
  · exact fun t => (k 3 1 t).le.trans (h.k31 t)
  · exact fun t => (k 2 2 t).le.trans (h.k22 t)
  · exact fun t => (k 2 1 t).le.trans (h.k21 t)
  · exact fun t => (k 1 3 t).le.trans (h.k13 t)
  · exact fun t => (k 1 2 t).le.trans (h.k12 t)
  · exact fun t => (k 1 1 t).le.trans (h.k11 t)
  · exact fun t => (k 0 4 t).le.trans (h.k04 t)
  · exact fun t => (k 0 3 t).le.trans (h.k03 t)
  · exact fun t => (k 0 2 t).le.trans (h.k02 t)
  · exact fun t => (k 0 1 t).le.trans (h.k01 t)
  · intro t
    rw [k, k]
    refine add_le_add ((derivSum_changed_le _ hs 1 0 t).trans ?_) (h.k01 t)
    exact mul_le_mul_of_nonneg_left (h.h10 t) (by norm_num)

/- ### The two tables -/

theorem groups_perm_R : GroupPerm tableR := by
  unfold GroupPerm
  decide +kernel

theorem groups_perm_A : GroupPerm tableA := by
  unfold GroupPerm
  decide +kernel

/-- **Table R in groups is the same function.** -/
theorem groupPhi_R : GroupPhi tableR := groupPhi_of_perm groups_perm_R
/-- **Table A in groups is the same function.** -/
theorem groupPhi_A : GroupPhi tableA := groupPhi_of_perm groups_perm_A

theorem chBounds_R {C : StepConst} (h : StepBounds (tableR.map IntWave.toCoef) C) : ChBounds (groupsW tableR).flatten C (1.1 * C.a10 + C.c01) :=
  chBounds_of_perm groups_perm_R small_R h
theorem chBounds_A {C : StepConst} (h : StepBounds (tableA.map IntWave.toCoef) C) : ChBounds (groupsW tableA).flatten C (1.1 * C.a10 + C.c01) :=
  chBounds_of_perm groups_perm_A small_A h

theorem groupsW_getD (T : List IntWave) (p : ℕ) : (groupsW T).getD p [] = ((groupsI T).getD p []).map fun r : IntWave => changed r.toCoef := by
  rw [groupsW]
  exact List.getD_map (groupsI T) [] (fun g : List IntWave => g.map fun r : IntWave => changed r.toCoef)

theorem wavesOK_of {T : List IntWave} (h : ∀ p < 5, ((groupsI T).getD p []).length ≤ 9 ∧ ∀ r ∈ (groupsI T).getD p [], r.p = (p : ℤ) ∧ r.q.natAbs ≤ 4) :
    WavesOK (groupsW T) := by
  refine ⟨by simp [groupsW, groupsI], fun p hp => ?_⟩
  rw [groupsW_getD, List.length_map]
  refine ⟨(h p hp).1, fun w hw => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact (h p hp).2 r hr

theorem wavesOK_R : WavesOK (groupsW tableR) := wavesOK_of (by decide +kernel)
theorem wavesOK_A : WavesOK (groupsW tableA) := wavesOK_of (by decide +kernel)

/-- The waves of the groups as pairs of numerals. -/
theorem wavesOf_groupsW (T : List IntWave) : wavesOf (groupsW T) =
    ((groupsI T).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))).map fun g : List (ℕ × Bool) =>
      g.map fun x : ℕ × Bool => (⟨x.1, x.2⟩ : Wave) := by
  simp only [wavesOf, groupsW, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- **The waves of Table R for the kernel.** -/
theorem wavesOf_R : wavesOf (groupsW tableR) =
    [[⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩], [⟨0, true⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨2, false⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩, ⟨4, true⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩], [⟨2, true⟩]] := by
  have h : ((groupsI tableR).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))) =
      [[(1, true), (2, true), (3, true)], [(0, true), (1, true), (1, false), (2, true), (2, false), (3, true)], [(1, true), (0, true), (2, true), (1, false), (3, true), (2, false), (4, true)], [(1, true), (2, true), (0, true), (3, true)], [(2, true)]] := by decide +kernel
  rw [wavesOf_groupsW, h]
  rfl

/-- **The waves of Table A for the kernel.** -/
theorem wavesOf_A : wavesOf (groupsW tableA) =
    [[⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨1, false⟩, ⟨4, true⟩, ⟨2, false⟩], [⟨2, true⟩, ⟨1, true⟩, ⟨3, true⟩, ⟨0, true⟩], [⟨2, true⟩]] := by
  have h : ((groupsI tableA).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))) =
      [[(1, true), (2, true), (3, true)], [(1, true), (0, true), (2, true), (1, false), (3, true), (2, false)], [(1, true), (2, true), (0, true), (3, true), (1, false), (4, true), (2, false)], [(2, true), (1, true), (3, true), (0, true)], [(2, true)]] := by decide +kernel
  rw [wavesOf_groupsW, h]
  rfl

end

end E99Hoop.PairCert
