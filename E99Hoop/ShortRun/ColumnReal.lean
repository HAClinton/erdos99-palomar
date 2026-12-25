module

public import Mathlib

@[expose] public section

/-!
# Columns of a plane set that meet the set and its complement: the real-variable part (helper A of Lean push HRIM)

`Bk.column_core`: let `E` be a measurable set of pairs `(t, y)`, `ν` a finite measure on the line, and suppose that for products `α(t) β(y)` of test functions with values in `[0, 1]`
the integral of `α(t) β'(y)` over `E` is at most `(1/b) ∫ α dν` in absolute value. If over almost every `t ∈ T` the column of `E` and that of its complement have positive length
in `(y₁, y₂)`, then `b |T| ≤ ν(ℝ)`.

The proof mollifies nothing in the plane. For a column `A` and a smooth kernel `κ_n` the mean `m_n(p) = ∫_A κ_n(p - y) dy` tends to the indicator of `A` at almost every `p`, and
`m_n(p) - m_n(q) = ∫_A β'` for a test function `β` with values in `[0, 1]`. So countably many `β` (with `p`, `q` rational) detect every column that meets both sets, up to any `c < 1`; each one
is good for a measurable set of `t`, and these sets are made disjoint.

Uses Mathlib's differentiation theorem for bump functions. Rows proposed (the registry holds the reviewed verdict): none.
-/

open MeasureTheory Filter Set
open scoped Topology Convolution ContDiff

namespace E99Hoop.ShortRun.Bk

noncomputable section

/-- The radius of the kernel number `n`. -/
def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rad_pos (n : ℕ) : 0 < rad n := Nat.one_div_pos_of_nat

theorem rad_le_one (n : ℕ) : rad n ≤ 1 := by
  rw [rad, div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem tendsto_rad : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The bumps on the line. -/
def bmp (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := rad n / 2
  rOut := rad n
  rIn_pos := half_pos (rad_pos n)
  rIn_lt_rOut := half_lt_self (rad_pos n)

/-- The kernels. -/
def ker (n : ℕ) : ℝ → ℝ := (bmp n).normed volume

theorem ker_nonneg (n : ℕ) (x : ℝ) : 0 ≤ ker n x := (bmp n).nonneg_normed x

theorem ker_contDiff (n : ℕ) : ContDiff ℝ 1 (ker n) := (bmp n).contDiff_normed

theorem ker_continuous (n : ℕ) : Continuous (ker n) := (ker_contDiff n).continuous

theorem ker_compact (n : ℕ) : HasCompactSupport (ker n) := (bmp n).hasCompactSupport_normed

theorem ker_integrable (n : ℕ) : Integrable (ker n) := (bmp n).integrable_normed

theorem ker_integral (n : ℕ) : ∫ x, ker n x = 1 := (bmp n).integral_normed

theorem ker_zero {n : ℕ} {x : ℝ} (hx : rad n ≤ |x|) : ker n x = 0 := by
  by_contra h
  have h1 : x ∈ Function.support (ker n) := h
  rw [ker, (bmp n).support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h1
  exact absurd h1 (not_lt.2 hx)

/-- The primitive of the kernel. -/
def prim (n : ℕ) (x : ℝ) : ℝ := ∫ u in (-2 : ℝ)..x, ker n u

theorem prim_hasDerivAt (n : ℕ) (x : ℝ) : HasDerivAt (prim n) (ker n x) x :=
  ((ker_continuous n).integral_hasStrictDerivAt (-2) x).hasDerivAt

theorem prim_contDiff (n : ℕ) : ContDiff ℝ 1 (prim n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (prim_hasDerivAt n x).differentiableAt, ?_⟩
  rw [show deriv (prim n) = ker n from funext fun x => (prim_hasDerivAt n x).deriv]
  exact ker_continuous n

theorem prim_mono (n : ℕ) : Monotone (prim n) :=
  monotone_of_deriv_nonneg (fun x => (prim_hasDerivAt n x).differentiableAt) fun x => by
    rw [(prim_hasDerivAt n x).deriv]
    exact ker_nonneg n x

theorem prim_low {n : ℕ} {x : ℝ} (hx : x ≤ -rad n) : prim n x = 0 := by
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu => ker_zero ?_)
  have h1 := rad_le_one n
  have h2 : u ≤ max (-2) x := hu.2
  have h3 : u ≤ -rad n := h2.trans (max_le (by linarith) hx)
  rw [abs_of_nonpos (by linarith [rad_pos n])]
  linarith

theorem prim_high {n : ℕ} {x : ℝ} (hx : rad n ≤ x) : prim n x = 1 := by
  have h1 := rad_le_one n
  have h2 := rad_pos n
  rw [prim, intervalIntegral.integral_of_le (by linarith), setIntegral_eq_integral_of_forall_compl_eq_zero, ker_integral]
  intro u hu
  apply ker_zero
  by_contra hcon
  rw [not_le, abs_lt] at hcon
  exact hu ⟨by linarith, by linarith⟩

theorem prim_nonneg (n : ℕ) (x : ℝ) : 0 ≤ prim n x := by
  have h := prim_mono n (min_le_left x (-rad n))
  rwa [prim_low (min_le_right _ _)] at h

theorem prim_le_one (n : ℕ) (x : ℝ) : prim n x ≤ 1 := by
  have h := prim_mono n (le_max_left x (rad n))
  rwa [prim_high (le_max_right _ _)] at h

/-- The mean of the set `A` round `p`. -/
def avg (n : ℕ) (A : Set ℝ) (p : ℝ) : ℝ := ∫ y in A, ker n (p - y)

theorem avg_eq (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) (p : ℝ) :
    avg n A p = ((ker n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (A.indicator fun _ => (1 : ℝ))) p := by
  rw [convolution_lsmul_swap, avg, ← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ A <;> simp [hy]

theorem locallyIntegrable_ind {A : Set ℝ} (hA : MeasurableSet A) : LocallyIntegrable (A.indicator fun _ => (1 : ℝ)) volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator hA

theorem avg_continuous (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : Continuous (avg n A) := by
  rw [show avg n A = _ from funext fun p => avg_eq n hA p]
  exact (ker_compact n).continuous_convolution_left _ (ker_continuous n) (locallyIntegrable_ind hA)

theorem avg_tendsto {A : Set ℝ} (hA : MeasurableSet A) :
    ∀ᵐ p : ℝ, Tendsto (fun n => avg n A p) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) p)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure ℝ)) (φ := bmp) (l := atTop) (K := 2)
    tendsto_rad (Eventually.of_forall fun n => by simp only [bmp]; linarith) (locallyIntegrable_ind hA)
  filter_upwards [h] with p hp
  exact hp.congr fun n => (avg_eq n hA p).symm

theorem ker_shift_integrable (n : ℕ) (p : ℝ) : Integrable fun y => ker n (p - y) := (ker_integrable n).comp_sub_left p

theorem avg_nonneg (n : ℕ) (A : Set ℝ) (p : ℝ) : 0 ≤ avg n A p := integral_nonneg fun _ => ker_nonneg n _

theorem avg_le_one (n : ℕ) (A : Set ℝ) (p : ℝ) : avg n A p ≤ 1 := by
  refine (setIntegral_le_integral (ker_shift_integrable n p) (Eventually.of_forall fun _ => ker_nonneg n _)).trans (le_of_eq ?_)
  rw [integral_sub_left_eq_self (fun y => ker n y) volume p, ker_integral]

/-- The test function with `∫_A β' = m_n(p) - m_n(q)`. -/
def tst (n : ℕ) (p q : ℝ) (y : ℝ) : ℝ := prim n (q - y) - prim n (p - y)

theorem tst_hasDerivAt (n : ℕ) (p q y : ℝ) : HasDerivAt (tst n p q) (ker n (p - y) - ker n (q - y)) y := by
  have h : ∀ a : ℝ, HasDerivAt (fun y => prim n (a - y)) (-ker n (a - y)) y := fun a => by
    have h1 : HasDerivAt (fun y : ℝ => a - y) (-1) y := by simpa using (hasDerivAt_id y).const_sub a
    have h2 := (prim_hasDerivAt n (a - y)).comp y h1
    exact h2.congr_deriv (by ring)
  refine ((h q).sub (h p)).congr_deriv ?_
  ring

theorem tst_contDiff (n : ℕ) (p q : ℝ) : ContDiff ℝ 1 (tst n p q) :=
  ((prim_contDiff n).comp (contDiff_const.sub contDiff_id)).sub ((prim_contDiff n).comp (contDiff_const.sub contDiff_id))

theorem tst_mem {n : ℕ} {p q : ℝ} (hpq : p ≤ q) (y : ℝ) : 0 ≤ tst n p q y ∧ tst n p q y ≤ 1 := by
  have h1 := prim_mono n (sub_le_sub_right hpq y)
  have h2 := prim_nonneg n (p - y)
  have h3 := prim_le_one n (q - y)
  unfold tst
  exact ⟨by linarith, by linarith⟩

theorem tst_tsupport {n : ℕ} {p q : ℝ} (hpq : p ≤ q) : tsupport (tst n p q) ⊆ Icc (p - rad n) (q + rad n) := by
  refine closure_minimal (fun y hy => ?_) isClosed_Icc
  by_contra hcon
  apply hy
  rw [mem_Icc, not_and_or, not_le, not_le] at hcon
  unfold tst
  rcases hcon with h | h
  · rw [prim_high (by linarith), prim_high (by linarith), sub_self]
  · rw [prim_low (by linarith), prim_low (by linarith), sub_self]

theorem integral_deriv_tst (n : ℕ) (p q : ℝ) (A : Set ℝ) : ∫ y in A, deriv (tst n p q) y = avg n A p - avg n A q := by
  simp only [(tst_hasDerivAt n p q _).deriv]
  exact integral_sub (ker_shift_integrable n p).integrableOn (ker_shift_integrable n q).integrableOn

/-- **A column that meets a set and its complement** is seen by one of countably many test functions. -/
theorem exists_index {A : Set ℝ} (hA : MeasurableSet A) {y₁ y₂ : ℝ} (h1 : volume {y ∈ Ioo y₁ y₂ | y ∈ A} ≠ 0) (h2 : volume {y ∈ Ioo y₁ y₂ | y ∉ A} ≠ 0)
    {c : ℝ} (hc : c < 1) : ∃ (n : ℕ) (p q : ℚ), (y₁ < p - rad n ∧ (p : ℝ) + rad n < y₂) ∧ (y₁ < q - rad n ∧ (q : ℝ) + rad n < y₂) ∧ c < avg n A p - avg n A q := by
  have hpt : ∀ S : Set ℝ, volume S ≠ 0 → ∃ x ∈ S, Tendsto (fun n => avg n A x) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) x)) := by
    intro S hS
    by_contra hcon
    push Not at hcon
    refine hS (measure_mono_null (fun x hx => ?_) (ae_iff.1 (avg_tendsto hA)))
    exact hcon x hx
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hpt _ h1
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := hpt _ h2
  rw [indicator_of_mem hx2] at hx3
  rw [indicator_of_notMem hz2] at hz3
  have e1 := hx3.eventually_const_lt (show (1 + c) / 2 < 1 by linarith)
  have e2 := hz3.eventually_lt_const (show 0 < (1 - c) / 2 by linarith)
  have e3 : ∀ᶠ n in atTop, rad n < min (min (x - y₁) (y₂ - x)) (min (z - y₁) (y₂ - z)) :=
    tendsto_rad.eventually_lt_const (lt_min (lt_min (by linarith [hx1.1]) (by linarith [hx1.2])) (lt_min (by linarith [hz1.1]) (by linarith [hz1.2])))
  obtain ⟨n, e1, e2, e3⟩ := (e1.and (e2.and e3)).exists
  simp only [lt_min_iff] at e3
  obtain ⟨⟨e3, e4⟩, e5, e6⟩ := e3
  have hcA := avg_continuous n hA
  have s1 : Continuous fun p : ℝ => p - rad n := by fun_prop
  have s2 : Continuous fun p : ℝ => p + rad n := by fun_prop
  have o1 : IsOpen {p : ℝ | (1 + c) / 2 < avg n A p ∧ y₁ < p - rad n ∧ p + rad n < y₂} :=
    (isOpen_lt continuous_const hcA).inter ((isOpen_lt continuous_const s1).inter (isOpen_lt s2 continuous_const))
  have o2 : IsOpen {p : ℝ | avg n A p < (1 - c) / 2 ∧ y₁ < p - rad n ∧ p + rad n < y₂} :=
    (isOpen_lt hcA continuous_const).inter ((isOpen_lt continuous_const s1).inter (isOpen_lt s2 continuous_const))
  obtain ⟨p, p1, p2⟩ := Rat.denseRange_cast.exists_mem_open o1 ⟨x, e1, by linarith, by linarith⟩
  obtain ⟨q, q1, q2⟩ := Rat.denseRange_cast.exists_mem_open o2 ⟨z, e2, by linarith, by linarith⟩
  exact ⟨n, p, q, p2, q2, by linarith⟩

/-- A smooth function between the indicators of a compact set and an open set round it. -/
theorem exists_between {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ α : ℝ → ℝ, ContDiff ℝ 1 α ∧ HasCompactSupport α ∧ tsupport α ⊆ U ∧ (∀ t, 0 ≤ α t) ∧ (∀ t, α t ≤ 1) ∧ ∀ t ∈ K, α t = 1 := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (1 : ℕ∞)) (modelWithCornersSelf ℝ ℝ) hV.isClosed_compl hK.isClosed
    (Set.disjoint_left.2 fun x hx hx' => hx (hKV hx'))
  have hts : tsupport f ⊆ closure V := closure_mono fun x hx => by
    by_contra hcon
    exact hx (hf0 hcon)
  exact ⟨f, f.contMDiff.contDiff, hVc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hVU, fun t => (hf t).1, fun t => (hf t).2, fun t ht => hf1 ht⟩

/-- A bound tested by smooth functions holds on measurable sets. -/
theorem le_of_test {b M c t₁ t₂ : ℝ} (hb : 0 < b) (hc : 0 ≤ c) {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℝ → ℝ} (hFm : Measurable F) (hF : ∀ t, |F t| ≤ M)
    (H : ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → HasCompactSupport α → tsupport α ⊆ Ioo t₁ t₂ → (∀ t, 0 ≤ α t) → (∀ t, α t ≤ 1) → |∫ t, α t * F t| ≤ 1 / b * ∫ t, α t ∂ν)
    {D : Set ℝ} (hD : MeasurableSet D) (hDs : D ⊆ Ioo t₁ t₂) (hDF : ∀ t ∈ D, c ≤ F t) : c * volume.real D ≤ 1 / b * ν.real D := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF 0)
  have hDfin : volume D ≠ ⊤ := ((measure_mono hDs).trans_lt measure_Ioo_lt_top).ne
  have key : ∀ ε > 0, c * volume.real D ≤ 1 / b * ν.real D + (1 / b + c + M) * ε := by
    intro ε hε
    obtain ⟨K, hKD, hK, hK1⟩ := hD.exists_isCompact_sdiff_lt hDfin (ENNReal.ofReal_pos.2 hε).ne'
    have hloc : IsLocallyFiniteMeasure (volume + ν) := ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.2 ⟨measure_Ioo_lt_top, measure_lt_top _ _⟩⟩⟩
    obtain ⟨U, hKU, hU, hU1⟩ := hK.exists_isOpen_lt_add (μ := volume + ν) (ENNReal.ofReal_pos.2 hε).ne'
    let V := U ∩ Ioo t₁ t₂
    have hV : IsOpen V := hU.inter isOpen_Ioo
    have hKV : K ⊆ V := subset_inter hKU (hKD.trans hDs)
    have hKfin : ((volume : Measure ℝ) + ν) K ≠ ⊤ := hK.measure_lt_top.ne
    have hVK : ((volume : Measure ℝ) + ν) (V \ K) ≤ ENNReal.ofReal ε := by
      rw [measure_sdiff hKV hK.measurableSet.nullMeasurableSet hKfin, tsub_le_iff_left]
      exact (measure_mono inter_subset_left).trans hU1.le
    have hVK1 : volume.real (V \ K) ≤ ε := by
      refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans ?_ hVK)
      rw [Measure.add_apply]
      exact le_self_add
    have hVK2 : ν.real (V \ K) ≤ ε := by
      refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans ?_ hVK)
      rw [Measure.add_apply]
      exact le_add_self
    have hVfin : volume V ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt measure_Ioo_lt_top).ne
    obtain ⟨α, a1, a2, a3, a4, a5, a6⟩ := exists_between hK hV hKV
    have h1 := (le_abs_self _).trans (H α a1 a2 (a3.trans inter_subset_right) a4 a5)
    have hα0 : ∀ t ∉ V, α t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (a3 h)
    -- the right side
    have h2 : ∫ t, α t ∂ν ≤ ν.real D + ε := by
      have h3 : ∫ t, α t ∂ν ≤ ν.real V := by
        rw [← integral_indicator_one hV.measurableSet]
        refine integral_mono (a1.continuous.integrable_of_hasCompactSupport a2) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun t => ?_
        by_cases ht : t ∈ V
        · rw [indicator_of_mem ht]
          exact a5 t
        · rw [indicator_of_notMem ht, hα0 t ht]
      have h4 : ν.real V ≤ ν.real K + ν.real (V \ K) := by
        have h5 := measureReal_union_le (μ := ν) K (V \ K)
        rwa [union_sdiff_cancel hKV] at h5
      have h6 : ν.real K ≤ ν.real D := measureReal_mono hKD
      linarith
    -- the left side
    have h3 : c * volume.real K - M * ε ≤ ∫ t, α t * F t := by
      have hint : IntegrableOn (fun t => α t * F t) V := by
        refine Measure.integrableOn_of_bounded (M := M) hVfin (a1.continuous.measurable.mul hFm).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a4 t)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (a5 t)).trans (hF t)
      have h4 : ∫ t, α t * F t = ∫ t in V, α t * F t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hα0 t ht, zero_mul]).symm
      have h5 : ∫ t in V, α t * F t = (∫ t in K, α t * F t) + ∫ t in V \ K, α t * F t := by
        have h6 := setIntegral_union (μ := (volume : Measure ℝ)) (f := fun t => α t * F t) disjoint_sdiff_right (hV.measurableSet.diff hK.measurableSet)
          (hint.mono_set hKV) (hint.mono_set Set.sdiff_subset)
        rwa [union_sdiff_cancel hKV] at h6
      have h7 : c * volume.real K ≤ ∫ t in K, α t * F t := by
        have h8 := setIntegral_mono_on (integrableOn_const (C := c) (hs := hK.measure_lt_top.ne)) (hint.mono_set hKV) hK.measurableSet fun t ht => by
          show c ≤ α t * F t
          rw [a6 t ht, one_mul]
          exact hDF t (hKD ht)
        rw [setIntegral_const, smul_eq_mul] at h8
        linarith
      have h9 : ‖∫ t in V \ K, α t * F t‖ ≤ M * volume.real (V \ K) :=
        norm_setIntegral_le_of_norm_le_const ((measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.2 hVfin)) fun t _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a4 t)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (a5 t)).trans (hF t)
      have h10 := neg_abs_le (∫ t in V \ K, α t * F t)
      rw [Real.norm_eq_abs] at h9
      have h11 := mul_le_mul_of_nonneg_left hVK1 hM
      rw [h4, h5]
      linarith
    have h4 : volume.real D ≤ volume.real K + ε := by
      have h5 := measureReal_union_le (μ := (volume : Measure ℝ)) K (D \ K)
      rw [union_sdiff_cancel hKD] at h5
      have h6 : volume.real (D \ K) ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hK1.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hc
    have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / b by positivity)
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hS : 0 < 1 / b + c + M := by positivity
  refine (key (δ / (1 / b + c + M)) (by positivity)).trans (le_of_eq ?_)
  rw [mul_div_cancel₀ _ hS.ne']

/-- **Columns that meet a set and its complement**, in coordinates. -/
theorem column_core {b t₁ t₂ y₁ y₂ : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsFiniteMeasure ν] {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (H : ∀ α β : ℝ → ℝ, ContDiff ℝ 1 α → HasCompactSupport α → tsupport α ⊆ Ioo t₁ t₂ → (∀ t, 0 ≤ α t) → (∀ t, α t ≤ 1) → ContDiff ℝ 1 β → HasCompactSupport β →
      tsupport β ⊆ Ioo y₁ y₂ → (∀ y, 0 ≤ β y ∧ β y ≤ 1) → |∫ t, α t * ∫ y in {y | (t, y) ∈ E}, deriv β y| ≤ 1 / b * ∫ t, α t ∂ν)
    {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioo t₁ t₂)
    (h : ∀ᵐ t, t ∈ T → volume {y ∈ Ioo y₁ y₂ | (t, y) ∈ E} ≠ 0 ∧ volume {y ∈ Ioo y₁ y₂ | (t, y) ∉ E} ≠ 0) : b * volume.real T ≤ ν.real univ := by
  have hsec : ∀ t, MeasurableSet {y | (t, y) ∈ E} := fun t => measurable_prodMk_left hE
  -- one test function
  let F : ℕ × ℚ × ℚ → ℝ → ℝ := fun k t => avg k.1 {y | (t, y) ∈ E} k.2.1 - avg k.1 {y | (t, y) ∈ E} k.2.2
  have hFm : ∀ k, Measurable (F k) := by
    have h1 : ∀ (n : ℕ) (p : ℝ), Measurable fun t => avg n {y | (t, y) ∈ E} p := by
      intro n p
      have h2 : StronglyMeasurable (Function.uncurry fun t y => E.indicator (fun z : ℝ × ℝ => ker n (p - z.2)) (t, y)) := by
        refine ((Measurable.indicator ?_ hE)).stronglyMeasurable
        exact (ker_continuous n).measurable.comp (measurable_const.sub measurable_snd)
      have h3 := (h2.integral_prod_right (ν := (volume : Measure ℝ))).measurable
      have h4 : (fun t => avg n {y | (t, y) ∈ E} p) = fun t => ∫ y, Function.uncurry (fun t y => E.indicator (fun z : ℝ × ℝ => ker n (p - z.2)) (t, y)) (t, y) := by
        funext t
        rw [avg, ← integral_indicator (hsec t)]
        rfl
      rw [h4]
      exact h3
    exact fun k => (h1 _ _).sub (h1 _ _)
  have hFb : ∀ k t, |F k t| ≤ 1 := fun k t => by
    have a1 := avg_nonneg k.1 {y | (t, y) ∈ E} k.2.1
    have a2 := avg_nonneg k.1 {y | (t, y) ∈ E} k.2.2
    have a3 := avg_le_one k.1 {y | (t, y) ∈ E} k.2.1
    have a4 := avg_le_one k.1 {y | (t, y) ∈ E} k.2.2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  let V : ℕ × ℚ × ℚ → Prop := fun k => (y₁ < k.2.1 - rad k.1 ∧ (k.2.1 : ℝ) + rad k.1 < y₂) ∧ (y₁ < k.2.2 - rad k.1 ∧ (k.2.2 : ℝ) + rad k.1 < y₂)
  have hFH : ∀ k, V k → ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → HasCompactSupport α → tsupport α ⊆ Ioo t₁ t₂ → (∀ t, 0 ≤ α t) → (∀ t, α t ≤ 1) →
      |∫ t, α t * F k t| ≤ 1 / b * ∫ t, α t ∂ν := by
    rintro ⟨n, p, q⟩ ⟨hp, hq⟩ α a1 a2 a3 a4 a5
    have one : ∀ p q : ℝ, p ≤ q → y₁ < p - rad n → q + rad n < y₂ →
        |∫ t, α t * (avg n {y | (t, y) ∈ E} p - avg n {y | (t, y) ∈ E} q)| ≤ 1 / b * ∫ t, α t ∂ν := by
      intro p q hpq h1 h2
      have h3 := tst_tsupport (n := n) hpq
      have h4 := H α (tst n p q) a1 a2 a3 a4 a5 (tst_contDiff n p q) (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h3)
        (h3.trans fun y hy => ⟨h1.trans_le hy.1, hy.2.trans_lt h2⟩) (tst_mem hpq)
      simpa only [integral_deriv_tst] using h4
    rcases le_total (p : ℝ) q with hpq | hpq
    · exact one p q hpq hp.1 hq.2
    · have h1 := one q p hpq hq.1 hp.2
      rw [← abs_neg, ← integral_neg] at h1
      refine le_trans (le_of_eq ?_) h1
      congr 2
      funext t
      simp only [F]
      ring
  -- one constant c < 1
  have key : ∀ c : ℝ, 0 < c → c < 1 → c * volume.real T ≤ 1 / b * ν.real univ := by
    intro c hc0 hc
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ × ℚ × ℚ)
    let S : ℕ → Set ℝ := fun i => {t | (t ∈ T ∧ V (f i)) ∧ c < F (f i) t}
    have hSm : ∀ i, MeasurableSet (S i) := fun i => (hT.inter (MeasurableSet.const _)).inter (measurableSet_lt measurable_const (hFm _))
    have hDm : ∀ i, MeasurableSet (disjointed S i) := fun i => MeasurableSet.disjointed hSm i
    have h1 : ∀ i, ENNReal.ofReal c * volume (disjointed S i) ≤ ENNReal.ofReal (1 / b) * ν (disjointed S i) := by
      intro i
      have hsub : disjointed S i ⊆ S i := disjointed_subset S i
      by_cases hv : V (f i)
      · have h2 := le_of_test hb hc0.le (hFm (f i)) (hFb (f i)) (hFH (f i) hv) (hDm i) (fun t ht => hTs (hsub ht).1.1) fun t ht => (hsub ht).2.le
        have h3 : volume (disjointed S i) ≠ ⊤ := ((measure_mono (show disjointed S i ⊆ Ioo _ _ from fun t ht => hTs (hsub ht).1.1)).trans_lt measure_Ioo_lt_top).ne
        rw [← ofReal_measureReal h3, ← ofReal_measureReal (measure_ne_top ν _), ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h2
      · have h2 : disjointed S i = ∅ := eq_empty_of_forall_notMem fun t ht => hv (hsub ht).1.2
        rw [h2, measure_empty, mul_zero]
        exact bot_le
    have h2 : volume T ≤ volume (⋃ i, disjointed S i) := by
      rw [iUnion_disjointed]
      refine measure_mono_ae ?_
      filter_upwards [h] with t ht htT
      obtain ⟨n, p, q, h3, h4, h5⟩ := exists_index (hsec t) (ht htT).1 (ht htT).2 hc
      obtain ⟨i, hi⟩ := hf (n, p, q)
      refine mem_iUnion.2 ⟨i, ⟨htT, ?_⟩, ?_⟩
      · rw [hi]
        exact ⟨h3, h4⟩
      · rw [hi]
        exact h5
    have h3 : ENNReal.ofReal c * volume T ≤ ENNReal.ofReal (1 / b) * ν univ := by
      calc ENNReal.ofReal c * volume T ≤ ENNReal.ofReal c * volume (⋃ i, disjointed S i) := by gcongr
        _ = ∑' i, ENNReal.ofReal c * volume (disjointed S i) := by
          rw [measure_iUnion (disjoint_disjointed S) hDm, ENNReal.tsum_mul_left]
        _ ≤ ∑' i, ENNReal.ofReal (1 / b) * ν (disjointed S i) := ENNReal.tsum_le_tsum h1
        _ = ENNReal.ofReal (1 / b) * ν (⋃ i, disjointed S i) := by
          rw [measure_iUnion (disjoint_disjointed S) hDm, ENNReal.tsum_mul_left]
        _ ≤ ENNReal.ofReal (1 / b) * ν univ := by
          gcongr
          exact subset_univ _
    have h4 : volume T ≠ ⊤ := ((measure_mono hTs).trans_lt measure_Ioo_lt_top).ne
    rw [← ofReal_measureReal h4, ← ofReal_measureReal (measure_ne_top ν _), ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h1 : volume.real T ≤ 1 / b * ν.real univ := by
    have h2 : Tendsto (fun c : ℝ => c * volume.real T) (𝓝[<] 1) (𝓝 (1 * volume.real T)) :=
      ((continuous_id.mul continuous_const).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    rw [one_mul] at h2
    refine le_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds (zero_lt_one' ℝ))] with c h3 h4
    exact key c h4 h3
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hb] at h1
  linarith

end

end E99Hoop.ShortRun.Bk
