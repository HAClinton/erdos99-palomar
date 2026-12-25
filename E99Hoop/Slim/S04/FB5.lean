module

public import E99Hoop.Slim.S04.FBSplit
public import E99Hoop.Slim.S04.Pos

@[expose] public section

/-!
# The constants of order five

`StepBounds` bounds `Σ_k |w_k^(j)(t)| (π‖K_k‖)^i` for the orders `j + i ≤ 4`. Here: the same sums with `j + i = 5` and the missing low ones
(`c30, c20, c10, c00`), for a changed table.

* `StepConst5`, `FiveBounds`: the ten constants and what they bound; `FiveLow`: the nine without `c50`;
* **`fiveLow_of_check`**: nine keys, a chain of nodes and the finite checks give `FiveLow` (the check of a node is `nodeOK`, as for `StepBounds`);
* `FiveLow.split`: from the list with one wave in two halves to the table; `FiveLow.chg`: to the table changed by another list, at the price of a factor.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds

namespace E99Hoop.Slim.S04

noncomputable section

/-- Ten constants, `c_ji` for the order `j` in the direction and the weight `(π‖K‖)^i`. -/
structure StepConst5 where
  c50 : ℝ
  c41 : ℝ
  c32 : ℝ
  c23 : ℝ
  c14 : ℝ
  c05 : ℝ
  c30 : ℝ
  c20 : ℝ
  c10 : ℝ
  c00 : ℝ

/-- The bounds without `c50`. -/
structure FiveLow (ws : List WaveCoef) (C : StepConst5) : Prop where
  k41 : ∀ t : ℝ, derivSum ws 4 1 t ≤ C.c41
  k32 : ∀ t : ℝ, derivSum ws 3 2 t ≤ C.c32
  k23 : ∀ t : ℝ, derivSum ws 2 3 t ≤ C.c23
  k14 : ∀ t : ℝ, derivSum ws 1 4 t ≤ C.c14
  k05 : ∀ t : ℝ, derivSum ws 0 5 t ≤ C.c05
  k30 : ∀ t : ℝ, derivSum ws 3 0 t ≤ C.c30
  k20 : ∀ t : ℝ, derivSum ws 2 0 t ≤ C.c20
  k10 : ∀ t : ℝ, derivSum ws 1 0 t ≤ C.c10
  k00 : ∀ t : ℝ, derivSum ws 0 0 t ≤ C.c00

/-- All ten bounds. -/
structure FiveBounds (ws : List WaveCoef) (C : StepConst5) : Prop extends FiveLow ws C where
  k50 : ∀ t : ℝ, derivSum ws 5 0 t ≤ C.c50

namespace FB_

/-- One key gives one bound. -/
theorem key_le {T : List IntWave} {keys : List Key} {ns : List (ℤ × ℕ)} (hns : spans ns) (hT : ∀ r ∈ T, RowOK r ∧ RowN r)
    (hok : ∀ n ∈ ns, nodeOK T keys n = true) {κ : Key} (hκ : κ ∈ keys) {j i : ℕ} {m c : ℝ} (hk : KeyOK T κ j i true m c) (hj : j ≤ 4)
    (hm : ∀ t : ℝ, wsum (gw i true) T (j + 2) t ≤ m) (t : ℝ) : wsum (gw i true) T j t ≤ c := by
  have hT1 : ∀ r ∈ T, RowOK r := fun r hr => (hT r hr).1
  obtain ⟨rfl, h2, h3, h4⟩ := hk
  have h5 := grid hns hok hT1 (fun r hr t => polSize (hT r hr).2 t) (fun r hr => gw_nonneg (hT1 r hr) i true) (wN i true)
    (fun r hr => gw_le (hT1 r hr) i true) hκ hj h2 h3 hm t
  exact le_of_mul_le_mul_right (h5.trans h4) (by positivity)

/-- Two more powers of `π‖K‖`. -/
theorem gw_two {T : List IntWave} (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (i : ℕ) (r : IntWave) (hr : r ∈ T) : gw (i + 2) true r ≤ 158 * gw i true r := by
  have h1 := norm_k_sq r.toCoef
  rw [show ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) from (nn_cast r).symm] at h1
  have h2 : nn r ≤ 12 := by
    have := (hT r hr).2
    simp only [RowN, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  have h4 : ((nn r : ℕ) : ℝ) ≤ 12 := by exact_mod_cast h2
  have h5 := Real.pi_lt_d4
  have h7 : (π * ‖r.toCoef.k‖) ^ 2 ≤ 158 := by
    have h8 : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le h5.le 2
    rw [mul_pow, h1]
    norm_num at h8
    nlinarith [sq_nonneg π]
  have h9 : gw (i + 2) true r = (π * ‖r.toCoef.k‖) ^ 2 * gw i true r := by
    simp only [gw, pow_succ]
    ring
  rw [h9]
  exact mul_le_mul_of_nonneg_right h7 (gw_nonneg (hT r hr).1 i true)

/-- An a priori bound. -/
theorem apr_le {T : List IntWave} (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (i j M : ℕ) (hj : j < 7)
    (h : (T.map fun r => wN i true r * apW r j).sum ≤ M * 2 ^ 54) (t : ℝ) : wsum (gw i true) T j t ≤ M := by
  have h1 : wsum (gw i true) T j t * 2 ^ 54 ≤ (M : ℝ) * 2 ^ 54 := (apW_sum T hT i true j hj t).trans (by exact_mod_cast h)
  exact le_of_mul_le_mul_right h1 (by positivity)

/-- **`FiveLow` from the checks of the kernel.** `c4` is a bound of order 4, weight 0 (from `StepBounds`). -/
theorem fiveLow_of_check {T : List IntWave} {C : StepConst5} {c4 : ℝ} {ns : List (ℤ × ℕ)} (hns : spans ns) (hT : ∀ r ∈ T, RowOK r ∧ RowN r)
    {c41 c32 c23 c14 c05 c30 c20 c10 c00 : Key} (hok : ∀ n ∈ ns, nodeOK T [c41, c32, c23, c14, c05, c30, c20, c10, c00] n = true) (M61 M52 M50 : ℕ)
    (h61 : (T.map fun r => wN 1 true r * apW r 6).sum ≤ M61 * 2 ^ 54) (h52 : (T.map fun r => wN 2 true r * apW r 5).sum ≤ M52 * 2 ^ 54)
    (h50 : (T.map fun r => wN 0 true r * apW r 5).sum ≤ M50 * 2 ^ 54) (h40 : ∀ t : ℝ, derivSum ((T.map IntWave.toCoef).map changed) 4 0 t ≤ c4)
    (k41 : KeyOK T c41 4 1 true M61 C.c41) (k32 : KeyOK T c32 3 2 true M52 C.c32) (k23 : KeyOK T c23 2 3 true (158 * C.c41) C.c23)
    (k14 : KeyOK T c14 1 4 true (158 * C.c32) C.c14) (k05 : KeyOK T c05 0 5 true (158 * C.c23) C.c05) (k30 : KeyOK T c30 3 0 true M50 C.c30)
    (k20 : KeyOK T c20 2 0 true c4 C.c20) (k10 : KeyOK T c10 1 0 true C.c30 C.c10) (k00 : KeyOK T c00 0 0 true C.c20 C.c00) :
    FiveLow ((T.map IntWave.toCoef).map changed) C := by
  have e := derivSum_changed_eq_wsum T fun r hr => (hT r hr).1
  have q41 := key_le hns hT hok (by simp) k41 (by norm_num) (apr_le hT 1 6 M61 (by norm_num) h61)
  have q32 := key_le hns hT hok (by simp) k32 (by norm_num) (apr_le hT 2 5 M52 (by norm_num) h52)
  have q30 := key_le hns hT hok (by simp) k30 (by norm_num) (apr_le hT 0 5 M50 (by norm_num) h50)
  have q23 := key_le hns hT hok (by simp) k23 (by norm_num) fun t => (wsum_le_wsum 158 (gw_two hT 1) 4 t).trans (by linarith [q41 t])
  have q14 := key_le hns hT hok (by simp) k14 (by norm_num) fun t => (wsum_le_wsum 158 (gw_two hT 2) 3 t).trans (by linarith [q32 t])
  have q05 := key_le hns hT hok (by simp) k05 (by norm_num) fun t => (wsum_le_wsum 158 (gw_two hT 3) 2 t).trans (by linarith [q23 t])
  have q20 := key_le hns hT hok (by simp) k20 (by norm_num) fun t => (e 4 0 t).symm.trans_le (h40 t)
  have q10 := key_le hns hT hok (by simp) k10 (by norm_num) q30
  have q00 := key_le hns hT hok (by simp) k00 (by norm_num) q20
  exact ⟨fun t => (e 4 1 t).trans_le (q41 t), fun t => (e 3 2 t).trans_le (q32 t), fun t => (e 2 3 t).trans_le (q23 t), fun t => (e 1 4 t).trans_le (q14 t),
    fun t => (e 0 5 t).trans_le (q05 t), fun t => (e 3 0 t).trans_le (q30 t), fun t => (e 2 0 t).trans_le (q20 t), fun t => (e 1 0 t).trans_le (q10 t),
    fun t => (e 0 0 t).trans_le (q00 t)⟩

end FB_

/-- The bounds of the longer list serve the shorter one. -/
theorem FiveLow.split {r a b : IntWave} (l l' : List IntWave) (h : FB_.IsSum r a b) {C : StepConst5}
    (hC : FiveLow (((l ++ a :: b :: l').map IntWave.toCoef).map changed) C) : FiveLow (((l ++ r :: l').map IntWave.toCoef).map changed) C := by
  have d := FB_.derivSum_split_changed l l' h
  exact ⟨fun t => (d _ _ t).trans (hC.k41 t), fun t => (d _ _ t).trans (hC.k32 t), fun t => (d _ _ t).trans (hC.k23 t), fun t => (d _ _ t).trans (hC.k14 t),
    fun t => (d _ _ t).trans (hC.k05 t), fun t => (d _ _ t).trans (hC.k30 t), fun t => (d _ _ t).trans (hC.k20 t), fun t => (d _ _ t).trans (hC.k10 t),
    fun t => (d _ _ t).trans (hC.k00 t)⟩

/-- `C` is at least `κ` times `C₀`, but for `c50`. -/
def Scale5 (κ : ℝ) (C₀ C : StepConst5) : Prop :=
  κ * C₀.c41 ≤ C.c41 ∧ κ * C₀.c32 ≤ C.c32 ∧ κ * C₀.c23 ≤ C.c23 ∧ κ * C₀.c14 ≤ C.c14 ∧ κ * C₀.c05 ≤ C.c05 ∧ κ * C₀.c30 ≤ C.c30 ∧
    κ * C₀.c20 ≤ C.c20 ∧ κ * C₀.c10 ≤ C.c10 ∧ κ * C₀.c00 ≤ C.c00

/-- The table changed by `s` instead of the 44 entries of `kerS`. -/
theorem FiveLow.chg {ws : List WaveCoef} {C₀ C : StepConst5} (s : List ℤ) (κ : ℝ) (hκ : 0 ≤ κ) (h : ∀ w ∈ ws, Pos_.Rat s κ w) (hF : FiveLow (ws.map changed) C₀)
    (hC : Scale5 κ C₀ C) : FiveLow (ws.map (chg s)) C := by
  have k := Pos_.derivSum_chg_le s κ h
  have m : ∀ {x y z : ℝ}, x ≤ y → κ * y ≤ z → κ * x ≤ z := fun hxy hz => (mul_le_mul_of_nonneg_left hxy hκ).trans hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hC
  exact ⟨fun t => (k _ _ t).trans (m (hF.k41 t) h1), fun t => (k _ _ t).trans (m (hF.k32 t) h2), fun t => (k _ _ t).trans (m (hF.k23 t) h3),
    fun t => (k _ _ t).trans (m (hF.k14 t) h4), fun t => (k _ _ t).trans (m (hF.k05 t) h5), fun t => (k _ _ t).trans (m (hF.k30 t) h6),
    fun t => (k _ _ t).trans (m (hF.k20 t) h7), fun t => (k _ _ t).trans (m (hF.k10 t) h8), fun t => (k _ _ t).trans (m (hF.k00 t) h9)⟩

/-- The factor of the 24-grid, for a table without a wave `|p| = |q| = 3`. -/
theorem rat_s24 {ws : List WaveCoef} (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5) : ∀ w ∈ ws, Pos_.Rat s24 (1101 / 1000) w :=
  fun w hw => ⟨mul_pos (kb_s24_pos _ (hws w hw).1) (kb_s24_pos _ (hws w hw).2.1),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.1.trans (by norm_num))).1,
    ratio_s24' _ (hws w hw).1 _ (hws w hw).2.1 (hws w hw).2.2⟩

/-- The factor of the 32-grid. -/
theorem rat_s32 {ws : List WaveCoef} (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5) : ∀ w ∈ ws, Pos_.Rat s32 (1039 / 1000) w :=
  fun w hw => ⟨mul_pos (kb_s32_pos _ (hws w hw).1) (kb_s32_pos _ (hws w hw).2.1),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.1.trans (by norm_num))).1,
    ratio_s32' _ (hws w hw).1 _ (hws w hw).2.1 (hws w hw).2.2⟩

end

end E99Hoop.Slim.S04
