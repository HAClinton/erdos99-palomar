module

public import E99Hoop.Interfaces.Cone
public import E99Hoop.Interfaces.Circle

@[expose] public section

/-!
# Section 8: the count, as a theorem about functions on the circle

`CountData b F w`: countably many disjoint measurable sets `K i` of angles that cover the circle, each with a shift `t i` (the tilt of the class at
the angle `α` is `α + t i`), a density `a`, numbers `lam`, `mass`, with (7.1), (7.2), (7.4) and the flux inequality.
`CountData.lam_eq_zero`: with the certified numbers of Lemma 4.8, `lam = 0` (Theorem 8.1; Lemmas 4.10, 4.11, 8.2, 8.3). In the density calculus
`lam = μ(open disk)/b` takes the place of `H¹(J)`; nothing else changes in the text's proof.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- One full turn of angles. -/
abbrev circ : Set ℝ := Set.Ioc 0 (2 * π)

/-- The input of Section 8. -/
structure CountData (b F : ℝ) (w : ℝ → ℝ) where
  ι : Type
  countable : Countable ι
  K : ι → Set ℝ
  K_meas : ∀ i, MeasurableSet (K i)
  K_per : ∀ i x, x + 2 * π ∈ K i ↔ x ∈ K i
  K_disj : Pairwise (Function.onFun Disjoint K)
  K_cover : ∀ᵐ α, ∃ i, α ∈ K i
  t : ι → ℝ
  a : ℝ → ℝ
  a_int : IntegrableOn a circ
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  mass : ℝ
  /-- (7.1) -/
  floor : b * lam + (∫ α in circ, a α) ≤ mass
  /-- (7.4), for every part `S` of the rim of the class -/
  keep : ∀ (i : ι) (S : Set ℝ), MeasurableSet S → S ⊆ K i → mass ≤ (∫ α in circ ∩ S, a α) + ∫ α in circ \ S, w (α + t i)
  /-- (7.5) -/
  rim : ∀ i, ∀ᵐ α, α ∈ K i → max b (min (w (α + t i)) F) ≤ a α
  /-- the flux inequality behind Lemmas 8.2 and 8.3 -/
  flux : ∀ (ψ : ι → ℝ² → ℝ) (Λ κ : NNReal), (∀ i, LipschitzWith Λ (ψ i)) → (∀ i j, LipschitzWith κ (fun z => ψ i z - ψ j z)) →
    ∑' i, ∫ α in K i ∩ circ, deriv (fun s => ψ i (e s)) α ≤ κ * lam

/-- Integrals over a full turn of a function of period 60°, shifted. -/
theorem integral_circ_shift {g : ℝ → ℝ} (hm : Measurable g) {L : ℝ} (hL : ∀ x, |g x| ≤ L) (hp : Function.Periodic g (π / 3)) (c : ℝ) :
    ∫ α in circ, g (α + c) = 6 * ∫ u in Set.Ioc 0 (π / 3), g u := by
  have hπ := Real.pi_pos
  rw [← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_comp_add_right (fun u => g u) c]
  have h := hp.intervalIntegral_add_zsmul_eq 6 c (fun a b => ii_of_bdd hm hL a b)
  have h2 := hp.intervalIntegral_add_eq c 0
  rw [zero_add] at h2
  rw [show 0 + c = c by ring, show 2 * π + c = c + (6 : ℤ) • (π / 3) by simp; ring, h, h2]
  simp

theorem integrableOn_bdd {g : ℝ → ℝ} (hm : Measurable g) {L : ℝ} (hL : ∀ x, |g x| ≤ L) {S : Set ℝ} (hS : S ⊆ circ) : IntegrableOn g S := by
  refine IntegrableOn.mono_set ?_ hS
  exact Measure.integrableOn_of_bounded (M := L) measure_Ioc_lt_top.ne hm.aestronglyMeasurable (Filter.Eventually.of_forall hL)

namespace CountData

variable {b F : ℝ} {w : ℝ → ℝ} (D : CountData b F w)

instance : Countable D.ι := D.countable

theorem iUnion_ae : (⋃ i, D.K i ∩ circ) =ᵐ[volume] circ := by
  filter_upwards [D.K_cover] with α hα
  obtain ⟨i, hi⟩ := hα
  change α ∈ (⋃ i, D.K i ∩ circ) ↔ α ∈ circ
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ => hj.2, fun h => ⟨i, hi, h⟩⟩

theorem hasSum_integral {g : ℝ → ℝ} (hg : IntegrableOn g circ) : HasSum (fun i => ∫ α in D.K i ∩ circ, g α) (∫ α in circ, g α) := by
  have h := hasSum_integral_iUnion (μ := volume) (f := g) (s := fun i => D.K i ∩ circ) (fun i => (D.K_meas i).inter measurableSet_Ioc)
    (fun i j hij => (D.K_disj hij).mono Set.inter_subset_left Set.inter_subset_left)
    (hg.mono_set (Set.iUnion_subset fun i => Set.inter_subset_right))
  rwa [setIntegral_congr_set D.iUnion_ae] at h

/-- The length of the part of one turn in `K i`. -/
def len (i : D.ι) : ℝ := volume.real (D.K i ∩ circ)

theorem hasSum_len : HasSum D.len (2 * π) := by
  have h := D.hasSum_integral (g := fun _ => (1 : ℝ)) (integrableOn_const measure_Ioc_lt_top.ne)
  have hπ := Real.pi_pos
  simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (show (0 : ℝ) ≤ 2 * π by positivity), sub_zero] at h
  exact h

theorem len_nonneg (i : D.ι) : 0 ≤ D.len i := measureReal_nonneg

theorem len_le (i : D.ι) : D.len i ≤ 2 * π := by
  have hπ := Real.pi_pos
  have := measureReal_mono (μ := volume) (Set.inter_subset_right (s := D.K i) (t := circ)) measure_Ioc_lt_top.ne
  rwa [Real.volume_real_Ioc_of_le (by positivity), sub_zero] at this

theorem len_compl (i : D.ι) : volume.real ((D.K i)ᶜ ∩ circ) = 2 * π - D.len i := by
  have hπ := Real.pi_pos
  have h := measureReal_sdiff_add_inter (μ := volume) (s := circ) (D.K_meas i) measure_Ioc_lt_top.ne
  rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero] at h
  rw [Set.inter_comm, ← Set.sdiff_eq, len, Set.inter_comm (D.K i)]
  linarith

theorem integral_bdd_le {g : ℝ → ℝ} (hm : Measurable g) {c₀ L : ℝ} (h0 : ∀ x, c₀ ≤ g x) (hL : ∀ x, g x ≤ L) (i : D.ι) :
    c₀ * D.len i ≤ ∫ α in D.K i ∩ circ, g α ∧ (∫ α in D.K i ∩ circ, g α) ≤ L * D.len i := by
  have hi : IntegrableOn g (D.K i ∩ circ) :=
    integrableOn_bdd hm (fun x => abs_le_max_abs_abs (h0 x) (hL x)) Set.inter_subset_right
  have hfin : volume (D.K i ∩ circ) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hc : ∀ c : ℝ, ∫ _ in D.K i ∩ circ, c = c * D.len i := fun c => by rw [setIntegral_const, smul_eq_mul, mul_comm, len]
  constructor
  · rw [← hc]
    exact setIntegral_mono (integrableOn_const hfin) hi h0
  · rw [← hc]
    exact setIntegral_mono hi (integrableOn_const hfin) hL

/-- The flux inequality for functions of the angle: `ψ i = |z|·G i(arg z)`. -/
theorem flux_cone (G : D.ι → ℝ → ℝ) {ω₀ L₀ ω L : ℝ} (hL₀ : 0 ≤ L₀) (hL : 0 ≤ L) (hper : ∀ i, Function.Periodic (G i) (2 * π))
    (h1 : ∀ i x, |G i x| ≤ ω₀) (h2 : ∀ i x y, |G i x - G i y| ≤ L₀ * |x - y|) (h3 : ∀ i j x, |G i x - G j x| ≤ ω)
    (h4 : ∀ i j x y, |(G i x - G j x) - (G i y - G j y)| ≤ L * |x - y|) :
    ∑' i, ∫ α in D.K i ∩ circ, deriv (G i) α ≤ √(ω ^ 2 + L ^ 2) * D.lam := by
  have h := D.flux (fun i => cone (G i)) (√(ω₀ ^ 2 + L₀ ^ 2)).toNNReal (√(ω ^ 2 + L ^ 2)).toNNReal
    (fun i => lipschitz_cone (hper i) (h1 i) (h2 i) hL₀) (fun i j => by
      have := lipschitz_cone (G := fun x => G i x - G j x) (fun x => by simp only [hper i x, hper j x]) (h3 i j) (h4 i j) hL
      rwa [show cone (fun x => G i x - G j x) = fun z => cone (G i) z - cone (G j) z from funext fun z => cone_sub _ _ z] at this)
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at h
  have he : ∀ i, (fun s => cone (G i) (e s)) = G i := fun i => funext fun s => cone_e (hper i) s
  simpa only [he] using h

/-- **Lemma 8.2** with Lemma 4.10. -/
theorem mean_le (hbF : b ≤ F) {g : ℝ → ℝ} (hm : Measurable g) (hp : Function.Periodic g (π / 3)) (h1 : ∀ x, b ≤ g x) (h2 : ∀ x, g x ≤ F) :
    (∫ α in circ, g α) - ∑' i, ∫ α in D.K i ∩ circ, g (α + D.t i) ≤ √((π / 12 * (F - b)) ^ 2 + (F - b) ^ 2) * D.lam := by
  have hπ := Real.pi_pos
  set M : ℝ := (∫ u in (0 : ℝ)..(π / 3), g u) / (π / 3) with hMdef
  have hM : ∫ u in (0 : ℝ)..(π / 3), g u = π / 3 * M := by rw [hMdef]; field_simp
  have hgL : ∀ x, |g x| ≤ max |b| |F| := fun x => abs_le_max_abs_abs (h1 x) (h2 x)
  have hMb := integral_bounds hm h1 h2 (show (0 : ℝ) ≤ π / 3 by positivity)
  rw [hM, sub_zero] at hMb
  have hP : (0 : ℝ) < π / 3 := by positivity
  have hM1 : b ≤ M := by nlinarith [hMb.1]
  have hM2 : M ≤ F := by nlinarith [hMb.2]
  set p : ℝ → ℝ := fun x => M - g x with hpdef
  have hpm : Measurable p := measurable_const.sub hm
  have hpL : ∀ x, |p x| ≤ F - b := fun x => abs_le.2 ⟨by simp only [hpdef]; linarith [h2 x], by simp only [hpdef]; linarith [h1 x]⟩
  have hpp : Function.Periodic p (π / 3) := fun x => by simp only [hpdef, hp x]
  have hp0 : ∫ u in (0 : ℝ)..(π / 3), p u = 0 := by
    simp only [hpdef]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_of_bdd hm hgL _ _), hM, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hω : ∀ x y, |prim p x - prim p y| ≤ π / 12 * (F - b) := by
    refine abs_prim_sub_le_of_short hpm hpL hP hpp hp0 fun s t hst hts => ?_
    have := abs_integral_mean_sub_le hm hP h1 h2 hp hM s t hst hts
    calc _ ≤ π / 3 / 4 * (F - b) := this
      _ = _ := by ring
  have hPer := prim_periodic hpm hpL hpp hp0
  have hPer2 : Function.Periodic (prim p) (2 * π) := by
    have := hPer.nat_mul 6
    rwa [show ((6 : ℕ) : ℝ) * (π / 3) = 2 * π by push_cast; ring] at this
  have hp0' : prim p 0 = 0 := by simp [prim]
  have key := D.flux_cone (fun i x => prim p (x + D.t i)) (ω₀ := π / 12 * (F - b)) (L₀ := F - b) (ω := π / 12 * (F - b)) (L := F - b)
    (sub_nonneg.2 hbF) (sub_nonneg.2 hbF)
    (fun i x => by
      show prim p (x + 2 * π + D.t i) = prim p (x + D.t i)
      rw [add_right_comm]
      exact hPer2 _)
    (fun i x => by have := hω (x + D.t i) 0; rwa [hp0', sub_zero] at this)
    (fun i x y => by
      have := abs_prim_sub_le hpm hpL (x + D.t i) (y + D.t i)
      rwa [add_sub_add_right_eq_sub] at this)
    (fun i j x => hω _ _)
    (fun i j x y => by
      have hs : ∀ c : ℝ, prim p (x + c) - prim p (y + c) = ∫ u in y..x, p (u + c) := fun c => by
        rw [prim_sub hpm hpL, intervalIntegral.integral_comp_add_right (fun u => p u) c]
      have hi : ∀ c : ℝ, IntervalIntegrable (fun u => p (u + c)) volume y x := fun c =>
        ii_of_bdd (hpm.comp (measurable_add_const c)) (fun u => hpL _) y x
      rw [show prim p (x + D.t i) - prim p (x + D.t j) - (prim p (y + D.t i) - prim p (y + D.t j)) =
        (prim p (x + D.t i) - prim p (y + D.t i)) - (prim p (x + D.t j) - prim p (y + D.t j)) by ring, hs, hs,
        ← intervalIntegral.integral_sub (hi _) (hi _), ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
      rw [Real.norm_eq_abs, abs_le]
      simp only [hpdef]
      constructor <;> linarith [h1 (u + D.t i), h2 (u + D.t i), h1 (u + D.t j), h2 (u + D.t j)])
  refine le_trans (le_of_eq ?_) key
  have hderiv : ∀ i, ∫ α in D.K i ∩ circ, deriv (fun x => prim p (x + D.t i)) α = M * D.len i - ∫ α in D.K i ∩ circ, g (α + D.t i) := by
    intro i
    have h3 : ∀ᵐ α, deriv (fun x => prim p (x + D.t i)) α = p (α + D.t i) := by
      have h4 := (measurePreserving_add_right volume (D.t i)).quasiMeasurePreserving.ae (ae_hasDerivAt_prim hpm hpL)
      filter_upwards [h4] with α hα
      exact (hα.comp_add_const α (D.t i)).deriv
    have hfin : volume (D.K i ∩ circ) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
    rw [integral_congr_ae (ae_restrict_of_ae h3)]
    simp only [hpdef]
    have hc : IntegrableOn (fun _ => M) (D.K i ∩ circ) volume := integrableOn_const hfin
    have hc' : IntegrableOn (fun α => g (α + D.t i)) (D.K i ∩ circ) volume :=
      integrableOn_bdd (hm.comp (measurable_add_const _)) (fun x => hgL _) Set.inter_subset_right
    rw [integral_sub hc hc', setIntegral_const, smul_eq_mul, mul_comm, len]
  simp_rw [hderiv]
  have hsA : Summable fun i => ∫ α in D.K i ∩ circ, g (α + D.t i) := by
    refine Summable.of_norm_bounded (g := fun i => max |b| |F| * D.len i) (D.hasSum_len.summable.mul_left _) fun i => ?_
    have hn : 0 ≤ max |b| |F| := (abs_nonneg _).trans (hgL 0)
    have := D.integral_bdd_le (hm.comp (measurable_add_const (D.t i))) (fun x => (abs_le.1 (hgL (x + D.t i))).1) (fun x => (abs_le.1 (hgL (x + D.t i))).2) i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by rw [← neg_mul]; exact this.1, this.2⟩
  rw [(D.hasSum_len.summable.mul_left M).tsum_sub hsA, tsum_mul_left, D.hasSum_len.tsum_eq]
  congr 1
  have h6 := integral_circ_shift hm hgL hp 0
  simp only [add_zero] at h6
  rw [h6, ← intervalIntegral.integral_of_le hP.le, hM]
  ring

/-- The function of Lemma 8.3 for a set `Z` of angles of length `z ≤ π`. -/
theorem exists_stepFun_primitive {Z : Set ℝ} (hZ : MeasurableSet Z) (hper : ∀ x, x + 2 * π ∈ Z ↔ x ∈ Z) {z : ℝ} (hz : volume.real (Z ∩ circ) = z) (h1 : z ≤ π) :
    ∃ G : ℝ → ℝ, Function.Periodic G (2 * π) ∧ (∀ x, |G x| ≤ z / 2) ∧ (∀ x y, |G x - G y| ≤ |x - y|) ∧ ∀ᵐ x, HasDerivAt G (stepFun Z z x) x := by
  have hz0 : 0 ≤ z := hz ▸ measureReal_nonneg
  have hm := stepFun_meas (z := z) hZ
  have hL := abs_stepFun_le (Z := Z) hz0 h1
  have hp := stepFun_periodic (z := z) hper
  have h0 := integral_stepFun_period hZ hz h1
  have hω := abs_prim_sub_le_of_short hm hL Real.two_pi_pos hp h0 (abs_integral_stepFun_le hZ hper hz h1)
  obtain ⟨c, hc⟩ := exists_center hω
  refine ⟨fun x => prim (stepFun Z z) x - c, fun x => ?_, hc, fun x y => ?_, ?_⟩
  · simp only [prim_periodic hm hL hp h0 x]
  · have := abs_prim_sub_le hm hL x y
    rwa [one_mul, ← sub_sub_sub_cancel_right _ _ c] at this
  · filter_upwards [ae_hasDerivAt_prim hm hL] with x hx using hx.sub_const c

/-- **Lemma 8.3, all classes at once**: if no class has more than half of the circle, `lam` is large. -/
theorem half_le (h : ∀ i, D.len i ≤ π) : π ≤ √((π / 2) ^ 2 + 1 ^ 2) * D.lam := by
  choose G hG1 hG2 hG3 hG4 using fun i => exists_stepFun_primitive (D.K_meas i) (D.K_per i) (z := D.len i) rfl (h i)
  have key := D.flux_cone (fun i x => G i x / 2) (ω₀ := π / 4) (L₀ := 1) (ω := π / 2) (L := 1) zero_le_one zero_le_one
    (fun i x => by simp only [hG1 i x])
    (fun i x => by
      rw [abs_div, abs_two]
      linarith [hG2 i x, h i])
    (fun i x y => by
      rw [← sub_div, abs_div, abs_two]
      linarith [hG3 i x y, abs_nonneg (x - y)])
    (fun i j x => by
      have h1 := abs_le.1 (hG2 i x)
      have h2 := abs_le.1 (hG2 j x)
      rw [abs_le]
      constructor <;> linarith [h i, h j])
    (fun i j x y => by
      have h1 := abs_le.1 (hG3 i x y)
      have h2 := abs_le.1 (hG3 j x y)
      rw [abs_le]
      constructor <;> linarith)
  refine le_trans (le_of_eq ?_) key
  have hd : ∀ i, ∫ α in D.K i ∩ circ, deriv (fun x => G i x / 2) α = 1 / 2 * D.len i := by
    intro i
    have h1 : ∀ᵐ α ∂(volume.restrict (D.K i ∩ circ)), deriv (fun x => G i x / 2) α = 1 / 2 := by
      filter_upwards [ae_restrict_of_ae (hG4 i), ae_restrict_mem ((D.K_meas i).inter measurableSet_Ioc)] with α hα hm
      rw [(hα.div_const 2).deriv, stepFun, if_pos hm.1]
    rw [integral_congr_ae h1, setIntegral_const, smul_eq_mul, mul_comm, len]
  simp_rw [hd]
  rw [tsum_mul_left, D.hasSum_len.tsum_eq]
  ring

/-- **Lemma 8.3 for one class** with at least half of the circle; `y` is the length of the rest. -/
theorem rest_le (i : D.ι) (h : π ≤ D.len i) (h' : 0 < D.len i) : 2 * π - D.len i ≤ √(((2 * π - D.len i) / 2) ^ 2 + 1 ^ 2) * D.lam := by
  classical
  set y := 2 * π - D.len i with hy
  have hπ := Real.pi_pos
  have hy0 : 0 ≤ y := sub_nonneg.2 (D.len_le i)
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := exists_stepFun_primitive (D.K_meas i).compl (fun x => not_congr (D.K_per i x)) (D.len_compl i) (by linarith)
  have key := D.flux_cone (fun j x => if j = i then -G x else 0) (ω₀ := y / 2) (L₀ := 1) (ω := y / 2) (L := 1) zero_le_one zero_le_one
    (fun j x => by simp only [hG1 x])
    (fun j x => by
      split_ifs
      · rw [abs_neg]
        exact hG2 x
      · rw [abs_zero]
        positivity)
    (fun j x z => by
      split_ifs
      · rw [neg_sub_neg, abs_sub_comm, one_mul]
        exact hG3 x z
      · simp)
    (fun j k x => by
      have h1 := hG2 x
      split_ifs
      · simp only [sub_self, abs_zero]
        positivity
      · rwa [sub_zero, abs_neg]
      · rwa [zero_sub, neg_neg]
      · simp only [sub_self, abs_zero]
        positivity)
    (fun j k x z => by
      have h1 := hG3 x z
      split_ifs
      · simp
      · rwa [sub_zero, sub_zero, neg_sub_neg, abs_sub_comm, one_mul]
      · rwa [zero_sub, zero_sub, neg_neg, neg_neg, one_mul]
      · simp)
  refine le_trans (le_of_eq ?_) key
  rw [tsum_eq_single i]
  · simp only [if_true]
    have h1 : ∀ᵐ α ∂(volume.restrict (D.K i ∩ circ)), deriv (fun x => -G x) α = y / (2 * π - y) := by
      filter_upwards [ae_restrict_of_ae hG4, ae_restrict_mem ((D.K_meas i).inter measurableSet_Ioc)] with α hα hm
      have h2 : HasDerivAt (fun x => -G x) _ α := hα.neg
      rw [h2.deriv, stepFun, if_neg (fun h => h hm.1), neg_neg]
    rw [integral_congr_ae h1, setIntegral_const, smul_eq_mul, show volume.real (D.K i ∩ circ) = 2 * π - y by rw [hy, len]; ring]
    have : 2 * π - y ≠ 0 := by rw [hy]; linarith
    field_simp
  · intro j hj
    simp [hj]

end CountData

end

end E99Hoop
