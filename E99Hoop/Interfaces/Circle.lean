module

public import E99Hoop.Basic

@[expose] public section

/-!
# Calculus on the circle for Section 8: primitives of bounded periodic functions

`prim p x = ∫₀ˣ p`. For `p` measurable, `|p| ≤ L`, of period `T` with mean 0 it has period `T`, is `L`-Lipschitz and has the derivative `p` almost
everywhere. `abs_prim_sub_le_of_mean` is Lemma 4.10 (its first inequality): if `c₀ ≤ g ≤ F` has period `P` and mean `M`, every integral of `M - g`
over an interval is at most `(P/4)(F - c₀)`. `stepFun Z z` is the derivative used in Lemma 8.3: 1 on `Z`, constant off `Z`, mean 0.
-/

open scoped Topology
open Real MeasureTheory intervalIntegral

namespace E99Hoop

noncomputable section

/-- The primitive that vanishes at 0. -/
def prim (p : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, p u

theorem ii_of_bdd {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) (a b : ℝ) : IntervalIntegrable p volume a b := by
  refine (intervalIntegrable_const (c := L)).mono_fun hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => (hL x).trans (le_abs_self L)

theorem prim_sub {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) (x y : ℝ) : prim p x - prim p y = ∫ u in y..x, p u :=
  integral_interval_sub_left (ii_of_bdd hm hL _ _) (ii_of_bdd hm hL _ _)

theorem abs_prim_sub_le {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) (x y : ℝ) : |prim p x - prim p y| ≤ L * |x - y| := by
  rw [prim_sub hm hL, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const fun u _ => hL u

theorem prim_periodic {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) {T : ℝ} (hp : Function.Periodic p T)
    (h0 : ∫ u in (0 : ℝ)..T, p u = 0) : Function.Periodic (prim p) T := by
  intro x
  have h1 := prim_sub hm hL (x + T) x
  have h2 := hp.intervalIntegral_add_eq x 0
  rw [zero_add, h0] at h2
  rw [h2] at h1
  linarith

theorem ae_hasDerivAt_prim {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) : ∀ᵐ x, HasDerivAt (prim p) (p x) x := by
  have hl : LocallyIntegrable p volume := by
    refine (locallyIntegrable_const L).mono hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => (hL x).trans (le_abs_self L)
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hl] with x hx using hx 0

/-- Bounds on every interval no longer than a period are bounds everywhere. -/
theorem abs_prim_sub_le_of_short {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) {T : ℝ} (hT : 0 < T) (hp : Function.Periodic p T)
    (h0 : ∫ u in (0 : ℝ)..T, p u = 0) {ω : ℝ} (hω : ∀ s t, s ≤ t → t ≤ s + T → |∫ u in s..t, p u| ≤ ω) (x y : ℝ) :
    |prim p x - prim p y| ≤ ω := by
  have hper := prim_periodic hm hL hp h0
  have h1 := toIcoMod_mem_Ico hT y x
  have h2 : prim p (toIcoMod hT y x) = prim p x := by
    rw [toIcoMod, zsmul_eq_mul, hper.sub_int_mul_eq]
  rw [← h2, prim_sub hm hL]
  exact hω y _ h1.1 h1.2.le

/-- An integral over any interval of one period length. -/
theorem integral_split {p : ℝ → ℝ} (hm : Measurable p) {L : ℝ} (hL : ∀ x, |p x| ≤ L) {T : ℝ} (hp : Function.Periodic p T) (s t : ℝ) :
    (∫ u in s..t, p u) + ∫ u in t..(s + T), p u = ∫ u in (0 : ℝ)..T, p u := by
  rw [integral_add_adjacent_intervals (ii_of_bdd hm hL _ _) (ii_of_bdd hm hL _ _), hp.intervalIntegral_add_eq s 0, zero_add]

theorem integral_bounds {g : ℝ → ℝ} (hm : Measurable g) {c₀ F : ℝ} (h1 : ∀ x, c₀ ≤ g x) (h2 : ∀ x, g x ≤ F) {s t : ℝ} (hst : s ≤ t) :
    c₀ * (t - s) ≤ ∫ u in s..t, g u ∧ (∫ u in s..t, g u) ≤ F * (t - s) := by
  have hL : ∀ x, |g x| ≤ max |c₀| |F| := fun x => abs_le_max_abs_abs (h1 x) (h2 x)
  constructor
  · have := integral_mono_on hst intervalIntegrable_const (ii_of_bdd hm hL s t) fun x _ => h1 x
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := integral_mono_on hst (ii_of_bdd hm hL s t) intervalIntegrable_const fun x _ => h2 x
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- **Lemma 4.10**, first inequality, for both signs. -/
theorem abs_integral_mean_sub_le {g : ℝ → ℝ} (hm : Measurable g) {c₀ F P M : ℝ} (hP : 0 < P) (h1 : ∀ x, c₀ ≤ g x) (h2 : ∀ x, g x ≤ F)
    (hp : Function.Periodic g P) (hM : ∫ u in (0 : ℝ)..P, g u = P * M) (s t : ℝ) (hst : s ≤ t) (hts : t ≤ s + P) :
    |∫ u in s..t, (M - g u)| ≤ P / 4 * (F - c₀) := by
  have hL : ∀ x, |g x| ≤ max |c₀| |F| := fun x => abs_le_max_abs_abs (h1 x) (h2 x)
  have hcF : c₀ ≤ F := (h1 0).trans (h2 0)
  have e1 := integral_split hm hL hp s t
  rw [hM] at e1
  have b1 := integral_bounds hm h1 h2 hst
  have b2 := integral_bounds hm h1 h2 hts
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_of_bdd hm hL s t), intervalIntegral.integral_const, smul_eq_mul]
  set I := ∫ u in s..t, g u
  set I' := ∫ u in t..(s + P), g u
  set l := t - s with hl
  have hl0 : 0 ≤ l := sub_nonneg.2 hst
  have hl1 : 0 ≤ P - l := by linarith
  have b2' : c₀ * (P - l) ≤ I' ∧ I' ≤ F * (P - l) := by
    constructor
    · linarith [b2.1]
    · linarith [b2.2]
  have hq : l * (P - l) ≤ P ^ 2 / 4 := by nlinarith [sq_nonneg (P - 2 * l)]
  have hq' : l * (P - l) * (F - c₀) ≤ P ^ 2 / 4 * (F - c₀) := mul_le_mul_of_nonneg_right hq (sub_nonneg.2 hcF)
  have key : P * (l * M - I) = l * I' - (P - l) * I := by linear_combination l * (-e1)
  have m1 := mul_le_mul_of_nonneg_left b2'.2 hl0
  have m2 := mul_le_mul_of_nonneg_left b2'.1 hl0
  have m3 := mul_le_mul_of_nonneg_left b1.1 hl1
  have m4 := mul_le_mul_of_nonneg_left b1.2 hl1
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hP
    rw [key]
    nlinarith
  · refine le_of_mul_le_mul_left ?_ hP
    rw [key]
    nlinarith

open Classical in
/-- 1 on `Z`, `-z/(2π - z)` off `Z`. -/
def stepFun (Z : Set ℝ) (z : ℝ) (x : ℝ) : ℝ := if x ∈ Z then 1 else -(z / (2 * π - z))

section stepFun

variable {Z : Set ℝ} {z : ℝ}

theorem stepFun_meas (hZ : MeasurableSet Z) : Measurable (stepFun Z z) := by
  unfold stepFun
  exact Measurable.ite hZ measurable_const measurable_const

theorem ratio_mem (h0 : 0 ≤ z) (h1 : z ≤ π) : 0 ≤ z / (2 * π - z) ∧ z / (2 * π - z) ≤ 1 := by
  have hp := Real.pi_pos
  have h : 0 < 2 * π - z := by linarith
  exact ⟨by positivity, (div_le_one h).2 (by linarith)⟩

theorem abs_stepFun_le (h0 : 0 ≤ z) (h1 : z ≤ π) (x : ℝ) : |stepFun Z z x| ≤ 1 := by
  have h := ratio_mem h0 h1
  unfold stepFun
  split_ifs
  · simp
  · rw [abs_neg, abs_of_nonneg h.1]
    exact h.2

theorem stepFun_periodic (hZ : ∀ x, x + 2 * π ∈ Z ↔ x ∈ Z) : Function.Periodic (stepFun Z z) (2 * π) := by
  intro x
  unfold stepFun
  by_cases h : x ∈ Z
  · rw [if_pos h, if_pos ((hZ x).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((hZ x).1 h')]

theorem stepFun_eq (x : ℝ) : stepFun Z z x = (1 + z / (2 * π - z)) * Z.indicator 1 x - z / (2 * π - z) := by
  classical
  unfold stepFun
  by_cases h : x ∈ Z
  · rw [if_pos h, Set.indicator_of_mem h]
    simp
  · rw [if_neg h, Set.indicator_of_notMem h]
    ring

theorem integral_indicator_one (hZ : MeasurableSet Z) {s t : ℝ} (hst : s ≤ t) :
    ∫ u in s..t, Z.indicator (1 : ℝ → ℝ) u = volume.real (Z ∩ Set.Ioc s t) := by
  rw [integral_of_le hst, MeasureTheory.integral_indicator hZ, Measure.restrict_restrict hZ]
  simp

theorem indicator_bound (x : ℝ) : |Z.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ Z
  · rw [Set.indicator_of_mem h]
    simp
  · rw [Set.indicator_of_notMem h]
    simp

theorem integral_stepFun (hZ : MeasurableSet Z) {s t : ℝ} (hst : s ≤ t) :
    ∫ u in s..t, stepFun Z z u = (1 + z / (2 * π - z)) * volume.real (Z ∩ Set.Ioc s t) - z / (2 * π - z) * (t - s) := by
  have hi : IntervalIntegrable (Z.indicator (1 : ℝ → ℝ)) volume s t := ii_of_bdd (measurable_one.indicator hZ) indicator_bound s t
  simp_rw [stepFun_eq]
  rw [intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    integral_indicator_one hZ hst, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem vol_period (hZ : MeasurableSet Z) (hper : ∀ x, x + 2 * π ∈ Z ↔ x ∈ Z) (s : ℝ) :
    volume.real (Z ∩ Set.Ioc s (s + 2 * π)) = volume.real (Z ∩ Set.Ioc 0 (2 * π)) := by
  have hp : Function.Periodic (Z.indicator (1 : ℝ → ℝ)) (2 * π) := by
    intro x
    by_cases h : x ∈ Z
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hper x).2 h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hper x).1 h'))]
  have h := hp.intervalIntegral_add_eq s 0
  have hπ := Real.two_pi_pos
  rwa [zero_add, integral_indicator_one hZ (by linarith), integral_indicator_one hZ hπ.le] at h

theorem integral_stepFun_period (hZ : MeasurableSet Z) (hz : volume.real (Z ∩ Set.Ioc 0 (2 * π)) = z) (h1 : z ≤ π) :
    ∫ u in (0 : ℝ)..(2 * π), stepFun Z z u = 0 := by
  have hp := Real.pi_pos
  have h : 2 * π - z ≠ 0 := by linarith
  rw [integral_stepFun hZ (by positivity), hz]
  field_simp
  ring

theorem abs_integral_stepFun_le (hZ : MeasurableSet Z) (hper : ∀ x, x + 2 * π ∈ Z ↔ x ∈ Z) (hz : volume.real (Z ∩ Set.Ioc 0 (2 * π)) = z)
    (h1 : z ≤ π) (s t : ℝ) (hst : s ≤ t) (hts : t ≤ s + 2 * π) : |∫ u in s..t, stepFun Z z u| ≤ z := by
  have hp := Real.pi_pos
  have hz0 : 0 ≤ z := hz ▸ measureReal_nonneg
  obtain ⟨r0, r1⟩ := ratio_mem hz0 h1
  have hd : 0 < 2 * π - z := by linarith
  have hr : z / (2 * π - z) * (2 * π - z) = z := div_mul_cancel₀ _ hd.ne'
  have hfin : ∀ a b : ℝ, volume (Z ∩ Set.Ioc a b) ≠ ⊤ := fun a b =>
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have v1 : volume.real (Z ∩ Set.Ioc s t) ≤ z := by
    rw [← hz, ← vol_period hZ hper s]
    exact measureReal_mono (Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc_right hts)) (hfin _ _)
  have v2 : volume.real (Z ∩ Set.Ioc s t) ≤ t - s := by
    have := measureReal_mono (μ := volume) (Set.inter_subset_right (s := Z) (t := Set.Ioc s t)) measure_Ioc_lt_top.ne
    rwa [Real.volume_real_Ioc_of_le hst] at this
  have v3 : z ≤ volume.real (Z ∩ Set.Ioc s t) + (2 * π - (t - s)) := by
    rw [← hz, ← vol_period hZ hper s, ← Set.Ioc_union_Ioc_eq_Ioc hst hts, Set.inter_union_distrib_left]
    refine (measureReal_union_le _ _).trans ?_
    have := measureReal_mono (μ := volume) (Set.inter_subset_right (s := Z) (t := Set.Ioc t (s + 2 * π))) measure_Ioc_lt_top.ne
    rw [Real.volume_real_Ioc_of_le hts] at this
    linarith
  have v0 : 0 ≤ volume.real (Z ∩ Set.Ioc s t) := measureReal_nonneg
  rw [integral_stepFun hZ hst, abs_le]
  set v := volume.real (Z ∩ Set.Ioc s t)
  set r := z / (2 * π - z)
  constructor <;> nlinarith

end stepFun

/-- A function that varies by at most `x` can be centred. -/
theorem exists_center {f : ℝ → ℝ} {x : ℝ} (h : ∀ s t, |f s - f t| ≤ x) : ∃ c, ∀ s, |f s - c| ≤ x / 2 := by
  have hb : BddAbove (Set.range f) := ⟨f 0 + x, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (h s 0)).2]⟩
  have hb' : BddBelow (Set.range f) := ⟨f 0 - x, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (h s 0)).1]⟩
  refine ⟨((⨆ s, f s) + ⨅ s, f s) / 2, fun s => ?_⟩
  have h1 : (⨆ t, f t) - x ≤ ⨅ s, f s := le_ciInf fun s => by
    have : (⨆ t, f t) ≤ f s + x := ciSup_le fun t => by linarith [(abs_le.1 (h t s)).2]
    linarith
  have h2 := le_ciSup hb s
  have h3 := ciInf_le hb' s
  rw [abs_le]
  constructor <;> linarith

end

end E99Hoop
