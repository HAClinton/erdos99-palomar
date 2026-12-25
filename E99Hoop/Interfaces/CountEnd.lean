module

public import E99Hoop.Interfaces.Count

@[expose] public section

/-!
# Theorem 8.1, the end of the count

`CountData.lam_eq_zero`: with `b = .2044`, `F = .3540`, `w ≤ f` at almost every tilt, `f ≤ .393059` and the two certified means of Lemma 4.8,
`lam = 0`. The steps are the text's: (8.1), a class with more than half of the circle, (8.2), (8.3), Lemma 4.11.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-! ### The arithmetic of Lemma 4.11 -/

theorem num_small {l y : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (h : 0.04974 * l ≤ 0.039059 * y) (hsq : y ^ 2 ≤ ((y / 2) ^ 2 + 1) * l ^ 2) : l = 0 := by
  have h1 : l ^ 2 ≤ 1 := pow_le_one₀ hl hl1
  have h2 : y ^ 2 * l ^ 2 ≤ y ^ 2 := mul_le_of_le_one_right (sq_nonneg y) h1
  have h3 : y ^ 2 ≤ 4 / 3 * l ^ 2 := by linarith [show ((y / 2) ^ 2 + 1) * l ^ 2 = y ^ 2 * l ^ 2 / 4 + l ^ 2 by ring]
  have h4 : (0.04974 * l) ^ 2 ≤ (0.039059 * y) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have h5 : l ^ 2 ≤ 0 := by linarith [mul_pow (0.04974 : ℝ) l 2, mul_pow (0.039059 : ℝ) y 2, sq_nonneg l]
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg l))

theorem num_range {l y a u : ℝ} (hl : a ≤ l) (hu : l ≤ u) (hy : 0.04974 * l - 0.013258 ≤ 0.0210 * y) (hsq : y ^ 2 ≤ ((y / 2) ^ 2 + 1) * l ^ 2) (ha : 0 ≤ a)
    (h0 : 0 ≤ 0.04974 * a - 0.013258) (h1u : 0 ≤ 1 - u ^ 2 / 4)
    (hlt : 0.0210 ^ 2 * u ^ 2 < (0.04974 * a - 0.013258) ^ 2 * (1 - u ^ 2 / 4)) : False := by
  have h1 : l ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (ha.trans hl) hu 2
  have h2 : (0.04974 * a - 0.013258) ^ 2 ≤ (0.0210 * y) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have h3 : y ^ 2 * (1 - l ^ 2 / 4) ≤ l ^ 2 := by linarith [show ((y / 2) ^ 2 + 1) * l ^ 2 = y ^ 2 * l ^ 2 / 4 + l ^ 2 by ring]
  have h4 : (0.04974 * a - 0.013258) ^ 2 * (1 - u ^ 2 / 4) ≤ (0.0210 * y) ^ 2 * (1 - l ^ 2 / 4) :=
    mul_le_mul h2 (by linarith) h1u (sq_nonneg _)
  have h5 : (0.0210 * y) ^ 2 * (1 - l ^ 2 / 4) = 0.0210 ^ 2 * (y ^ 2 * (1 - l ^ 2 / 4)) := by ring
  have h6 : (0.0210 : ℝ) ^ 2 * (y ^ 2 * (1 - l ^ 2 / 4)) ≤ 0.0210 ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left (h3.trans h1) (by norm_num)
  linarith

theorem num_large {l y : ℝ} (hl : 1 ≤ l) (hl1 : l ≤ 1.607) (h : 0.04974 * l - 0.013258 ≤ 0.0210 * y) (hsq : y ^ 2 ≤ ((y / 2) ^ 2 + 1) * l ^ 2) : False := by
  rcases le_total l 1.3 with h8 | h8
  · exact num_range hl h8 h hsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total l 1.5 with h9 | h9
  · exact num_range h8 h9 h hsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact num_range h9 hl1 h hsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- From one level of the excess to a higher one, over a part `R` of the circle: `∫_R (g - c)⁺ ≤ (c' - c)|R| + ∫_circ (g - c')⁺`. -/
theorem level_le {g : ℝ → ℝ} (hg : Measurable g) {L : ℝ} (hL : ∀ x, |g x| ≤ L) {c c' : ℝ} (hcc : c ≤ c') {R : Set ℝ} (hR : R ⊆ circ) :
    ∫ α in R, max (g α - c) 0 ≤ (c' - c) * volume.real R + ∫ α in circ, max (g α - c') 0 := by
  have hfin : volume R ≠ ⊤ := ((measure_mono hR).trans_lt measure_Ioc_lt_top).ne
  have hb : ∀ d x, |max (g x - d) 0| ≤ L + |d| := fun d x => by
    have h0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (g x), hL x, neg_abs_le d]) (by positivity)
  have hi : ∀ d, ∀ S ⊆ circ, IntegrableOn (fun α => max (g α - d) 0) S volume := fun d S hS =>
    integrableOn_bdd ((hg.sub_const d).max measurable_const) (hb d) hS
  have hc : IntegrableOn (fun _ => c' - c) R volume := integrableOn_const hfin
  have h1 : ∫ α in R, max (g α - c) 0 ≤ ∫ α in R, ((c' - c) + max (g α - c') 0) :=
    setIntegral_mono (hi c R hR) (hc.add (hi c' R hR)) fun α =>
      max_le (by linarith [le_max_left (g α - c') 0]) (by linarith [le_max_right (g α - c') 0])
  have h2 : ∫ α in R, ((c' - c) + max (g α - c') 0) = (c' - c) * volume.real R + ∫ α in R, max (g α - c') 0 := by
    rw [integral_add hc (hi c' R hR), setIntegral_const, smul_eq_mul, mul_comm]
  have h3 : ∫ α in R, max (g α - c') 0 ≤ ∫ α in circ, max (g α - c') 0 :=
    setIntegral_mono_set (hi c' circ subset_rfl) (Filter.Eventually.of_forall fun x => le_max_right _ _) hR.eventuallySubset
  linarith

namespace CountData

variable {b F : ℝ} {w : ℝ → ℝ} (D : CountData b F w)

/-- `Â = max(b, min(w, F))`. -/
def hat (b F : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := max b (min (w x) F)

theorem hat_meas (hw : Measurable w) : Measurable (hat b F w) := measurable_const.max (hw.min measurable_const)
theorem le_hat (x : ℝ) : b ≤ hat b F w x := le_max_left _ _
theorem hat_le (hbF : b ≤ F) (x : ℝ) : hat b F w x ≤ F := max_le hbF (min_le_right _ _)

theorem le_hat_add {f : ℝ} (x : ℝ) (h : w x ≤ f) : w x ≤ hat b F w x + max (f - F) 0 := by
  unfold hat
  rcases le_total (w x) F with h1 | h1
  · rw [min_eq_left h1]
    linarith [le_max_right b (w x), le_max_right (f - F) 0]
  · rw [min_eq_right h1]
    linarith [le_max_right b F, le_max_left (f - F) 0]

/-- The comparison that keeps the part `S` of the class `i`, for `S = K i` or `S = ∅`: the text's (8.3) and (8.1) before the numbers are put in. -/
theorem keep_le (hbF : b ≤ F) (hw : Measurable w) {Lw : ℝ} (hwL : ∀ x, |w x| ≤ Lw) (hwp : Function.Periodic w (π / 3)) {f : ℝ → ℝ} (hf : Measurable f) {Lf : ℝ}
    (hfL : ∀ x, |f x| ≤ Lf) (hwf : ∀ᵐ x, w x ≤ f x) (i : D.ι) {S : Set ℝ} (hS : S = D.K i ∨ S = ∅) :
    b * D.lam ≤ √((π / 12 * (F - b)) ^ 2 + (F - b) ^ 2) * D.lam + ∫ α in circ \ S, max (f (α + D.t i) - F) 0 := by
  set g := hat b F w with hg
  have hgm : Measurable g := hat_meas hw
  have hgp : Function.Periodic g (π / 3) := fun x => by simp only [hg, hat, hwp x]
  have hgL : ∀ x, |g x| ≤ max |b| |F| := fun x => abs_le_max_abs_abs (le_hat x) (hat_le hbF x)
  have hmean := D.mean_le hbF hgm hgp le_hat (hat_le hbF)
  have hSm : MeasurableSet S := by rcases hS with rfl | rfl; exacts [D.K_meas i, MeasurableSet.empty]
  have hSK : S ⊆ D.K i := by rcases hS with rfl | rfl; exacts [subset_rfl, Set.empty_subset _]
  have h1 := D.floor
  have h2 := D.keep i S hSm hSK
  -- the integrals over the classes
  have hsa := D.hasSum_integral D.a_int
  have hAint : ∀ j, IntegrableOn (fun α => g (α + D.t j)) circ := fun j =>
    integrableOn_bdd (hgm.comp (measurable_add_const _)) (fun x => hgL _) subset_rfl
  have hsA : Summable fun j => ∫ α in D.K j ∩ circ, g (α + D.t j) := by
    refine Summable.of_norm_bounded (g := fun i => max |b| |F| * D.len i) (D.hasSum_len.summable.mul_left _) fun j => ?_
    have := D.integral_bdd_le (hgm.comp (measurable_add_const (D.t j))) (fun x => (abs_le.1 (hgL (x + D.t j))).1)
      (fun x => (abs_le.1 (hgL (x + D.t j))).2) j
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by rw [← neg_mul]; exact this.1, this.2⟩
  have hle : ∀ j, ∫ α in D.K j ∩ circ, g (α + D.t j) ≤ ∫ α in D.K j ∩ circ, D.a α := by
    intro j
    refine setIntegral_mono_on_ae ((hAint j).mono_set Set.inter_subset_right) (D.a_int.mono_set Set.inter_subset_right)
      ((D.K_meas j).inter measurableSet_Ioc) ?_
    filter_upwards [D.rim j] with α hα hm
    exact hα hm.1
  -- what is left of `∫ a` after the part `S` of class `i` is at least what the classes ask for there
  have h3 : (∑' j, ∫ α in D.K j ∩ circ, g (α + D.t j)) - (∫ α in circ ∩ S, g (α + D.t i)) ≤ (∫ α in circ, D.a α) - ∫ α in circ ∩ S, D.a α := by
    rcases hS with rfl | rfl
    · have h4 := (hsa.sub hsA.hasSum)
      have h5 := le_hasSum h4 i fun j _ => sub_nonneg.2 (hle j)
      rw [Set.inter_comm circ]
      linarith
    · have h4 := hasSum_le hle hsA.hasSum hsa
      simp only [Set.inter_empty, setIntegral_empty, sub_zero]
      exact h4
  -- the walls
  have hwint : IntegrableOn (fun α => w (α + D.t i)) circ := integrableOn_bdd (hw.comp (measurable_add_const _)) (fun x => hwL _) subset_rfl
  have hfm : Measurable fun x => max (f x - F) 0 := (hf.sub_const F).max measurable_const
  have hfL' : ∀ x, |max (f x - F) 0| ≤ Lf + |F| := fun x => by
    have h0 : 0 ≤ Lf := (abs_nonneg _).trans (hfL 0)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    linarith [le_abs_self (f x), hfL x, neg_abs_le F]
  have hfint : IntegrableOn (fun α => max (f (α + D.t i) - F) 0) circ := integrableOn_bdd (hfm.comp (measurable_add_const _)) (fun x => hfL' _) subset_rfl
  have h6 : ∫ α in circ \ S, w (α + D.t i) ≤ (∫ α in circ \ S, g (α + D.t i)) + ∫ α in circ \ S, max (f (α + D.t i) - F) 0 := by
    rw [← integral_add ((hAint i).mono_set Set.sdiff_subset) (hfint.mono_set Set.sdiff_subset)]
    refine setIntegral_mono_ae (hwint.mono_set Set.sdiff_subset) (((hAint i).mono_set Set.sdiff_subset).add (hfint.mono_set Set.sdiff_subset)) ?_
    have h7 := (measurePreserving_add_right volume (D.t i)).quasiMeasurePreserving.ae hwf
    filter_upwards [h7] with α hα
    exact le_hat_add _ hα
  have h8 := integral_inter_add_sdiff hSm (hAint i)
  have h9 : ∫ α in circ, g (α + D.t i) = ∫ α in circ, g α := by
    rw [integral_circ_shift hgm hgL hgp]
    have := integral_circ_shift hgm hgL hgp 0
    simp only [add_zero] at this
    exact this.symm
  linarith

/-- **Lemma 4.11** with (8.1) to (8.3): the count ends with `lam = 0`. -/
theorem lam_eq_zero {w : ℝ → ℝ} (D : CountData 0.2044 0.3540 w) (hw : Measurable w) {Lw : ℝ} (hwL : ∀ x, |w x| ≤ Lw) (hwp : Function.Periodic w (π / 3))
    {f : ℝ → ℝ} (hf : Measurable f) (hfp : Function.Periodic f (π / 3)) (hwf : ∀ᵐ x, w x ≤ f x) (hf0 : ∀ x, 0 ≤ f x ∧ f x ≤ 0.393059)
    (h1 : (∫ x in Set.Ioc 0 (π / 3), max (f x - 0.3540) 0) ≤ 0.01272 * (π / 3))
    (h2 : (∫ x in Set.Ioc 0 (π / 3), max (f x - 0.3750) 0) ≤ 0.00211 * (π / 3)) : D.lam = 0 := by
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hlam := D.lam_nonneg
  have hfL : ∀ x, |f x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hf0 x).1], by linarith [(hf0 x).2]⟩
  -- the number `κ`
  have hκ : √((π / 12 * (0.3540 - 0.2044)) ^ 2 + (0.3540 - 0.2044) ^ 2) ≤ 0.15466 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hκ' := mul_le_mul_of_nonneg_right hκ hlam
  have key : ∀ (i : D.ι) {S : Set ℝ}, (S = D.K i ∨ S = ∅) → 0.04974 * D.lam ≤ ∫ α in circ \ S, max (f (α + D.t i) - 0.3540) 0 := by
    intro i S hS
    have := D.keep_le (by norm_num) hw hwL hwp hf hfL hwf i hS
    linarith
  -- the excess over a level
  have hm : ∀ c : ℝ, Measurable fun x => max (f x - c) 0 := fun c => (hf.sub_const c).max measurable_const
  have hb : ∀ c : ℝ, 0 ≤ c → ∀ x, |max (f x - c) 0| ≤ 1 := fun c hc x => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(hf0 x).2]) zero_le_one
  have hp : ∀ c : ℝ, Function.Periodic (fun x => max (f x - c) 0) (π / 3) := fun c x => by simp only [hfp x]
  obtain ⟨α₀, i₀, -⟩ := D.K_cover.exists
  have h81 : 0.04974 * D.lam ≤ 6 * (0.01272 * (π / 3)) := by
    have h3 := key i₀ (Or.inr rfl)
    rw [Set.sdiff_empty, integral_circ_shift (hm _) (hb _ (by norm_num)) (hp _)] at h3
    linarith
  have hl1 : D.lam ≤ 1.607 := by nlinarith
  -- a class with more than half of the circle
  have hex : ∃ i, π ≤ D.len i := by
    by_contra hne
    push Not at hne
    have h3 := D.half_le fun i => (hne i).le
    have h4 : √((π / 2) ^ 2 + 1 ^ 2) ≤ 1.8622 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hlam]
  obtain ⟨i, hi⟩ := hex
  have h83 := key i (Or.inl rfl)
  have h82 := D.rest_le i hi (by linarith)
  set y := 2 * π - D.len i with hy
  have hy0 : 0 ≤ y := sub_nonneg.2 (D.len_le i)
  have hvol : volume.real (circ \ D.K i) = y := by
    rw [Set.sdiff_eq, Set.inter_comm, D.len_compl i]
  have hfin : volume (circ \ D.K i) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt measure_Ioc_lt_top).ne
  have hsq : y ^ 2 ≤ ((y / 2) ^ 2 + 1) * D.lam ^ 2 := by
    have h3 := mul_self_le_mul_self hy0 h82
    rw [show √((y / 2) ^ 2 + 1 ^ 2) * D.lam * (√((y / 2) ^ 2 + 1 ^ 2) * D.lam) = (√((y / 2) ^ 2 + 1 ^ 2) * √((y / 2) ^ 2 + 1 ^ 2)) * D.lam ^ 2 by ring,
      Real.mul_self_sqrt (by positivity)] at h3
    nlinarith
  have hlev : ∀ c c' : ℝ, c ≤ c' → 0 ≤ c' → ∫ α in circ \ D.K i, max (f (α + D.t i) - c) 0 ≤
      (c' - c) * y + 6 * ∫ x in Set.Ioc 0 (π / 3), max (f x - c') 0 := fun c c' hcc hc => by
    have h3 := level_le (g := fun α => f (α + D.t i)) (hf.comp (measurable_add_const _)) (fun x => hfL _) hcc (Set.sdiff_subset (s := circ) (t := D.K i))
    rwa [hvol, integral_circ_shift (hm c') (hb c' hc) (hp c')] at h3
  rcases le_total D.lam 1 with hle | hge
  · -- `lam ≤ 1`
    have h3 := hlev 0.3540 0.393059 (by norm_num) (by norm_num)
    have h4 : ∫ x in Set.Ioc 0 (π / 3), max (f x - 0.393059) 0 = 0 := by
      simp_rw [fun x => max_eq_right (sub_nonpos.2 (hf0 x).2)]
      simp
    rw [h4] at h3
    exact num_small hlam hle (by linarith) hsq
  · -- `1 ≤ lam ≤ 1.607`
    have h3 := hlev 0.3540 0.3750 (by norm_num) (by norm_num)
    exact (num_large hge hl1 (by linarith) hsq).elim

end CountData

end

end E99Hoop
