module

public import E99Hoop.Interfaces.Count

@[expose] public section

/-!
# Section 8 in the slim form: the count from one bound for the walls

`CountData b θ v`: as in `Interfaces/Count.lean`, measured over the floor of the rim. `CountData.mix`: the flux inequality for the primitive of the walls and the steps of the classes
together (Lemmas 4.10, 8.2, 8.3 in one). `CountData.one_class`: if `ρ V < b`, with `ρ` a little over 1 (`hnum`), one class has the whole rim. No mean of the walls enters, no case by the
length of the boundary, only `v ≤ V`.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory

namespace E99Hoop.Slim.S06

noncomputable section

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

/-- The input of Section 8 in the slim form: everything is measured over the floor of the rim, so the rim costs `a ≥ θ v(tilt)`, the free wall at most `v(tilt)`, and `mass` is the
mass less the floor's share. -/
structure CountData (b θ : ℝ) (v : ℝ → ℝ) where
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
  keep : ∀ (i : ι) (S : Set ℝ), MeasurableSet S → S ⊆ K i → mass ≤ (∫ α in circ ∩ S, a α) + ∫ α in circ \ S, v (α + t i)
  /-- (7.5) -/
  rim : ∀ i, ∀ᵐ α, α ∈ K i → θ * v (α + t i) ≤ a α
  /-- the flux inequality behind Lemmas 8.2 and 8.3 -/
  flux : ∀ (ψ : ι → ℝ² → ℝ) (Λ κ : NNReal), (∀ i, LipschitzWith Λ (ψ i)) → (∀ i j, LipschitzWith κ (fun z => ψ i z - ψ j z)) →
    ∑' i, ∫ α in K i ∩ circ, deriv (fun s => ψ i (e s)) α ≤ κ * lam

namespace CountData

variable {b θ : ℝ} {v : ℝ → ℝ} (D : CountData b θ v)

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

theorem summable_v (hv : Measurable v) (h0 : ∀ x, 0 ≤ v x) {V : ℝ} (h1 : ∀ x, v x ≤ V) : Summable fun i => ∫ α in D.K i ∩ circ, v (α + D.t i) := by
  refine Summable.of_norm_bounded (g := fun i => V * D.len i) (D.hasSum_len.summable.mul_left _) fun i => ?_
  have : 0 * D.len i ≤ ∫ α in D.K i ∩ circ, v (α + D.t i) ∧ (∫ α in D.K i ∩ circ, v (α + D.t i)) ≤ V * D.len i :=
    D.integral_bdd_le (hv.comp (measurable_add_const (D.t i))) (fun x => h0 _) (fun x => h1 _) i
  rw [zero_mul] at this
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

/-- The length of the smaller of the two parts `K i` and its complement of one turn. -/
def half (i : D.ι) : ℝ := min (D.len i) (2 * π - D.len i)

theorem half_nonneg (i : D.ι) : 0 ≤ D.half i := le_min (D.len_nonneg i) (sub_nonneg.2 (D.len_le i))

theorem summable_half : Summable D.half := Summable.of_nonneg_of_le D.half_nonneg (fun _ => min_le_left _ _) D.hasSum_len.summable

theorem fin_vol (i : D.ι) : volume (D.K i ∩ circ) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne

/-- The step of **Lemma 8.3** for one class: a function of slope at most 1 and size at most `half i / 2`, whose slope over `K i` has the integral `half i`. -/
theorem exists_step (i : D.ι) : ∃ G g : ℝ → ℝ, Function.Periodic G (2 * π) ∧ (∀ x, |G x| ≤ D.half i / 2) ∧ (∀ x y, |G x - G y| ≤ |x - y|) ∧
    (∀ᵐ x, HasDerivAt G (g x) x) ∧ ∃ c, (∀ x ∈ D.K i, g x = c) ∧ c * D.len i = D.half i := by
  have hπ := Real.pi_pos
  rcases le_total (D.len i) π with h | h
  · obtain ⟨G, h1, h2, h3, h4⟩ := exists_stepFun_primitive (D.K_meas i) (D.K_per i) (z := D.len i) rfl h
    have hh : D.half i = D.len i := min_eq_left (by linarith)
    refine ⟨G, _, h1, fun x => by rw [hh]; exact h2 x, h3, h4, 1, fun x hx => if_pos hx, by rw [hh, one_mul]⟩
  · obtain ⟨G, h1, h2, h3, h4⟩ := exists_stepFun_primitive (D.K_meas i).compl (fun x => not_congr (D.K_per i x)) (D.len_compl i) (by linarith)
    have hh : D.half i = 2 * π - D.len i := min_eq_right (by linarith)
    refine ⟨fun x => -G x, fun x => -stepFun (D.K i)ᶜ (2 * π - D.len i) x, fun x => by simp only [h1 x], fun x => by rw [hh, abs_neg]; exact h2 x,
      fun x y => by rw [neg_sub_neg, abs_sub_comm]; exact h3 x y, h4.mono fun x hx => hx.neg, (2 * π - D.len i) / D.len i, fun x hx => ?_, ?_⟩
    · show -stepFun (D.K i)ᶜ (2 * π - D.len i) x = _
      rw [stepFun, if_neg (fun hx' => hx' hx), neg_neg, sub_sub_cancel]
    · rw [hh, div_mul_cancel₀ _ (by linarith)]

/-- **Lemma 4.10** with the mean `z V` kept: an integral of `z V - v` over an interval is at most `P z (1 - z) V`. -/
theorem abs_integral_mean_le {v : ℝ → ℝ} (hm : Measurable v) {V P z : ℝ} (h0 : ∀ x, 0 ≤ v x) (h1 : ∀ x, v x ≤ V) (hp : Function.Periodic v P) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hz : ∫ u in (0 : ℝ)..P, v u = P * (z * V)) (s t : ℝ) (hst : s ≤ t) (hts : t ≤ s + P) : |∫ u in s..t, (z * V - v u)| ≤ P * (z * (1 - z) * V) := by
  have hL : ∀ x, |v x| ≤ V := fun x => abs_le.2 ⟨by linarith [h0 x, h1 x], h1 x⟩
  have e1 := integral_split hm hL hp s t
  have b1 := integral_bounds hm h0 h1 hst
  have b2 := integral_bounds hm h0 h1 hts
  rw [hz] at e1
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_of_bdd hm hL s t), intervalIntegral.integral_const, smul_eq_mul]
  have k1 := mul_nonneg hz0 (sub_nonneg.2 b1.2)
  have k2 := mul_nonneg hz0 (sub_nonneg.2 b2.2)
  have k3 := mul_nonneg (sub_nonneg.2 hz1) (show 0 ≤ ∫ u in s..t, v u by linarith [b1.1])
  have k4 := mul_nonneg (sub_nonneg.2 hz1) (show 0 ≤ ∫ u in t..(s + P), v u by linarith [b2.1])
  rw [show ∫ u in t..(s + P), v u = P * (z * V) - ∫ u in s..t, v u by linarith] at k2 k4
  rw [abs_le]
  constructor <;> nlinarith

/-- **Lemmas 8.2 and 8.3 in one**: the flux inequality for `q` times the primitive of `z V - v` and `r` times the steps. -/
theorem mix (hv : Measurable v) (h0 : ∀ x, 0 ≤ v x) {V : ℝ} (h1 : ∀ x, v x ≤ V) (hp : Function.Periodic v (π / 3)) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hz : ∫ u in (0 : ℝ)..(π / 3), v u = π / 3 * (z * V)) {q r m : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hm : ∀ i, D.half i ≤ m) :
    q * (2 * π * (z * V) - ∑' i, ∫ α in D.K i ∩ circ, v (α + D.t i)) + r * ∑' i, D.half i ≤
      √((q * (π / 3 * (z * (1 - z) * V)) + r * m) ^ 2 + (q * V + 2 * r) ^ 2) * D.lam := by
  have hπ := Real.pi_pos
  have hV : 0 ≤ V := (h0 0).trans (h1 0)
  choose G g hG1 hG2 hG3 hG4 c hc1 hc2 using D.exists_step
  have hvL : ∀ x, |v x| ≤ V := fun x => abs_le.2 ⟨by linarith [h0 x, h1 x], h1 x⟩
  have hzV0 : 0 ≤ z * V := mul_nonneg hz0 hV
  have hzV : z * V ≤ V := mul_le_of_le_one_left hV hz1
  set p : ℝ → ℝ := fun x => z * V - v x with hpdef
  have hpm : Measurable p := measurable_const.sub hv
  have hpL : ∀ x, |p x| ≤ V := fun x => abs_le.2 ⟨by simp only [hpdef]; linarith [h1 x], by simp only [hpdef]; linarith [h0 x]⟩
  have hpp : Function.Periodic p (π / 3) := fun x => by simp only [hpdef, hp x]
  have hp0 : ∫ u in (0 : ℝ)..(π / 3), p u = 0 := by
    simp only [hpdef]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_of_bdd hv hvL _ _), hz, intervalIntegral.integral_const, smul_eq_mul]
    ring
  set ω := π / 3 * (z * (1 - z) * V) with hωdef
  have hω : ∀ x y, |prim p x - prim p y| ≤ ω :=
    abs_prim_sub_le_of_short hpm hpL (by positivity) hpp hp0 fun s t hst hts => abs_integral_mean_le hv h0 h1 hp hz0 hz1 hz s t hst hts
  have hPer : Function.Periodic (prim p) (2 * π) := by
    have := (prim_periodic hpm hpL hpp hp0).nat_mul 6
    rwa [show ((6 : ℕ) : ℝ) * (π / 3) = 2 * π by push_cast; ring] at this
  have hp0' : prim p 0 = 0 := by simp [prim]
  have hqa : ∀ x : ℝ, |q * x| = q * |x| := fun x => by rw [abs_mul, abs_of_nonneg hq]
  have hra : ∀ x : ℝ, |r * x| = r * |x| := fun x => by rw [abs_mul, abs_of_nonneg hr]
  have hGm : ∀ i x, |G i x| ≤ m / 2 := fun i x => (hG2 i x).trans (by linarith [hm i])
  have hm0 : ∀ i : D.ι, 0 ≤ m := fun i => (D.half_nonneg i).trans (hm i)
  have key := D.flux_cone (fun i x => q * prim p (x + D.t i) + r * G i x) (ω₀ := q * ω + r * m) (L₀ := q * V + 2 * r) (ω := q * ω + r * m) (L := q * V + 2 * r)
    (by positivity) (by positivity)
    (fun i x => by
      show q * prim p (x + 2 * π + D.t i) + r * G i (x + 2 * π) = q * prim p (x + D.t i) + r * G i x
      rw [add_right_comm, hPer, hG1])
    (fun i x => by
      have k1 := hω (x + D.t i) 0
      rw [hp0', sub_zero] at k1
      refine (abs_add_le _ _).trans ?_
      rw [hqa, hra]
      exact add_le_add (mul_le_mul_of_nonneg_left k1 hq) (mul_le_mul_of_nonneg_left ((hGm i x).trans (by linarith [hm0 i])) hr))
    (fun i x y => by
      have k1 := abs_prim_sub_le hpm hpL (x + D.t i) (y + D.t i)
      rw [add_sub_add_right_eq_sub] at k1
      rw [show q * prim p (x + D.t i) + r * G i x - (q * prim p (y + D.t i) + r * G i y) = q * (prim p (x + D.t i) - prim p (y + D.t i)) + r * (G i x - G i y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [hqa, hra]
      have k2 := mul_le_mul_of_nonneg_left k1 hq
      have k3 := mul_le_mul_of_nonneg_left (hG3 i x y) hr
      have k4 := mul_nonneg hr (abs_nonneg (x - y))
      linarith)
    (fun i j x => by
      rw [show q * prim p (x + D.t i) + r * G i x - (q * prim p (x + D.t j) + r * G j x) = q * (prim p (x + D.t i) - prim p (x + D.t j)) + r * (G i x - G j x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [hqa, hra]
      exact add_le_add (mul_le_mul_of_nonneg_left (hω _ _) hq) (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hGm i x, hGm j x])) hr))
    (fun i j x y => by
      have hs : ∀ c : ℝ, prim p (x + c) - prim p (y + c) = ∫ u in y..x, p (u + c) := fun c => by
        rw [prim_sub hpm hpL, intervalIntegral.integral_comp_add_right (fun u => p u) c]
      have hi : ∀ c : ℝ, IntervalIntegrable (fun u => p (u + c)) volume y x := fun c => ii_of_bdd (hpm.comp (measurable_add_const c)) (fun u => hpL _) y x
      have k1 : |(prim p (x + D.t i) - prim p (y + D.t i)) - (prim p (x + D.t j) - prim p (y + D.t j))| ≤ V * |x - y| := by
        rw [hs, hs, ← intervalIntegral.integral_sub (hi _) (hi _), ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
        rw [Real.norm_eq_abs, abs_le]
        simp only [hpdef]
        constructor <;> linarith [h0 (u + D.t i), h1 (u + D.t i), h0 (u + D.t j), h1 (u + D.t j)]
      rw [show q * prim p (x + D.t i) + r * G i x - (q * prim p (x + D.t j) + r * G j x) - (q * prim p (y + D.t i) + r * G i y - (q * prim p (y + D.t j) + r * G j y)) =
        q * ((prim p (x + D.t i) - prim p (y + D.t i)) - (prim p (x + D.t j) - prim p (y + D.t j))) + r * ((G i x - G i y) - (G j x - G j y)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [hqa, hra]
      have k2 := mul_le_mul_of_nonneg_left k1 hq
      have k3 := mul_le_mul_of_nonneg_left ((abs_sub (G i x - G i y) (G j x - G j y)).trans (add_le_add (hG3 i x y) (hG3 j x y))) hr
      linarith)
  refine le_trans (le_of_eq ?_) key
  have hderiv : ∀ i, ∫ α in D.K i ∩ circ, deriv (fun x => q * prim p (x + D.t i) + r * G i x) α =
      q * (z * V * D.len i - ∫ α in D.K i ∩ circ, v (α + D.t i)) + r * D.half i := by
    intro i
    have h3 : ∀ᵐ α ∂(volume.restrict (D.K i ∩ circ)), deriv (fun x => q * prim p (x + D.t i) + r * G i x) α = q * (z * V - v (α + D.t i)) + r * c i := by
      have h4 := (measurePreserving_add_right volume (D.t i)).quasiMeasurePreserving.ae (ae_hasDerivAt_prim hpm hpL)
      filter_upwards [ae_restrict_of_ae h4, ae_restrict_of_ae (hG4 i), ae_restrict_mem ((D.K_meas i).inter measurableSet_Ioc)] with α k1 k2 k3
      rw [(((k1.comp_add_const α (D.t i)).const_mul q).fun_add (k2.const_mul r)).deriv, hc1 i α k3.1]
    rw [integral_congr_ae h3]
    have i1 : IntegrableOn (fun _ => z * V) (D.K i ∩ circ) volume := integrableOn_const (D.fin_vol i)
    have i2 : IntegrableOn (fun α => v (α + D.t i)) (D.K i ∩ circ) volume := integrableOn_bdd (hv.comp (measurable_add_const _)) (fun x => hvL _) Set.inter_subset_right
    have i3 : IntegrableOn (fun _ => r * c i) (D.K i ∩ circ) volume := integrableOn_const (D.fin_vol i)
    have i4 : IntegrableOn (fun α => q * (z * V - v (α + D.t i))) (D.K i ∩ circ) volume := (i1.sub i2).const_mul q
    rw [integral_add i4 i3, integral_const_mul, integral_sub i1 i2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, ← hc2 i, len]
    ring
  simp_rw [hderiv]
  have hsA : Summable fun i => ∫ α in D.K i ∩ circ, v (α + D.t i) := D.summable_v hv h0 h1
  have hsH : Summable D.half := D.summable_half
  rw [Summable.tsum_add (((D.hasSum_len.summable.mul_left _).sub hsA).mul_left q) (hsH.mul_left r), tsum_mul_left, tsum_mul_left,
    (D.hasSum_len.summable.mul_left (z * V)).tsum_sub hsA, tsum_mul_left, D.hasSum_len.tsum_eq]
  ring

/-- **Theorem 8.1 in the slim form.** The rim costs at least `θ v`, the free wall at most `v ≤ V` (both over the floor), a boundary at least `b` a unit of length. If `b` is a little more
than `V`, one class has the whole rim. -/
theorem one_class (hv : Measurable v) (h0 : ∀ x, 0 ≤ v x) {V ρ : ℝ} (h1 : ∀ x, v x ≤ V) (hp : Function.Periodic v (π / 3)) (hV : 0 < V) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hnum : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → (3.1416 * (z * (θ * (1 - z) / 3 + (1 - θ)))) ^ 2 + (θ + 2 * ((1 - θ) * z)) ^ 2 ≤ ρ ^ 2 ∧
      (3.1416 * (θ * (z * (1 - z)) / 3 + (1 - θ) / 2)) ^ 2 + 1 ≤ ρ ^ 2) (hρ0 : 0 ≤ ρ) (hρ : ρ * V < b) : ∃ i, D.len i = 2 * π := by
  classical
  have hπ := Real.pi_pos
  have hπ2 := Real.pi_lt_d4
  have hvL : ∀ x, |v x| ≤ V := fun x => abs_le.2 ⟨by linarith [h0 x, h1 x], h1 x⟩
  have hlam := D.lam_nonneg
  have hvi : ∀ i, IntegrableOn (fun α => v (α + D.t i)) circ volume := fun i => integrableOn_bdd (hv.comp (measurable_add_const _)) (fun x => hvL _) subset_rfl
  -- the mean
  have hP : (0 : ℝ) < π / 3 := by positivity
  obtain ⟨z, hz⟩ : ∃ z, z = (∫ u in (0 : ℝ)..(π / 3), v u) / (π / 3 * V) := ⟨_, rfl⟩
  have hz' : ∫ u in (0 : ℝ)..(π / 3), v u = π / 3 * (z * V) := by rw [hz]; field_simp
  have hb := integral_bounds hv h0 h1 hP.le
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact div_nonneg (by linarith [hb.1]) (by positivity)
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one (by positivity)]
    linarith [hb.2]
  obtain ⟨nA, nB⟩ := hnum z hz0 hz1
  have hcirc : ∀ i, ∫ α in circ, v (α + D.t i) = 2 * π * (z * V) := fun i => by
    rw [integral_circ_shift hv hvL hp, ← intervalIntegral.integral_of_le hP.le, hz']
    ring
  -- the numbers
  have hroot : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ x' y' : ℝ, x ≤ x' * V → y ≤ y' * V → x' ^ 2 + y' ^ 2 ≤ ρ ^ 2 → √(x ^ 2 + y ^ 2) * D.lam ≤ ρ * V * D.lam := by
    intro x y hx hy x' y' h2 h3 h4
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hlam
    calc x ^ 2 + y ^ 2 ≤ (x' * V) ^ 2 + (y' * V) ^ 2 := add_le_add (pow_le_pow_left₀ hx h2 2) (pow_le_pow_left₀ hy h3 2)
      _ = (x' ^ 2 + y' ^ 2) * V ^ 2 := by ring
      _ ≤ ρ ^ 2 * V ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg V)
      _ = (ρ * V) ^ 2 := by ring
  have hzero : b * D.lam ≤ ρ * V * D.lam → D.lam = 0 := fun h => by
    by_contra hne
    exact absurd (le_of_mul_le_mul_right h (lt_of_le_of_ne hlam (Ne.symm hne))) (not_le.2 hρ)
  -- the classes pay
  have hsa := D.hasSum_integral D.a_int
  have hsv := D.summable_v hv h0 h1
  have hle : ∀ j, θ * ∫ α in D.K j ∩ circ, v (α + D.t j) ≤ ∫ α in D.K j ∩ circ, D.a α := by
    intro j
    rw [← integral_const_mul]
    refine setIntegral_mono_on_ae (((hvi j).mono_set Set.inter_subset_right).const_mul θ)
      (D.a_int.mono_set Set.inter_subset_right) ((D.K_meas j).inter measurableSet_Ioc) ?_
    filter_upwards [D.rim j] with α hα hm
    exact hα hm.1
  have hfl := D.floor
  obtain ⟨α₀, i₀, -⟩ := D.K_cover.exists
  have hmix := fun {q r m : ℝ} => D.mix hv h0 h1 hp hz0 hz1 hz' (q := q) (r := r) (m := m)
  have hzz : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.2 hz1)
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  have hω0 : 0 ≤ θ * (π / 3 * (z * (1 - z) * V)) := mul_nonneg hθ0 (mul_nonneg hP.le (mul_nonneg hzz hV.le))
  by_cases hbig : ∃ i, π ≤ D.len i
  · -- a class with at least half of the rim: keep it
    obtain ⟨i, hi⟩ := hbig
    obtain ⟨y, hy⟩ : ∃ y, y = 2 * π - D.len i := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; exact sub_nonneg.2 (D.len_le i)
    have hyπ : y ≤ π := by linarith
    have hlen : ∀ j, j ≠ i → D.len j ≤ y := fun j hj => by
      have := sum_le_hasSum {i, j} (fun k _ => D.len_nonneg k) D.hasSum_len
      rw [Finset.sum_pair hj.symm] at this
      linarith
    have hhalf : ∀ j, D.half j = D.len j - if j = i then D.len i - y else 0 := fun j => by
      by_cases hj : j = i
      · rw [hj, if_pos rfl, sub_sub_cancel, half, ← hy, min_eq_right (by linarith)]
      · have := hlen j hj
        rw [if_neg hj, sub_zero, half, min_eq_left (by linarith)]
    have hsum : ∑' j, D.half j = 2 * y := by
      simp_rw [hhalf]
      rw [(D.hasSum_len.sub (hasSum_ite_eq i (D.len i - y))).tsum_eq]
      linarith
    have hm : ∀ j, D.half j ≤ y := fun j => by
      by_cases hj : j = i
      · rw [hj, half, ← hy]
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (hlen j hj)
    have k1 := D.keep i (D.K i) (D.K_meas i) subset_rfl
    have k2 := integral_inter_add_sdiff (D.K_meas i) (hvi i)
    have k3 := le_hasSum (hsa.sub (hsv.hasSum.mul_left θ)) i fun j _ => sub_nonneg.2 (hle j)
    have k4 : ∫ α in circ \ D.K i, v (α + D.t i) ≤ V * y := by
      have hfin : volume (circ \ D.K i) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt measure_Ioc_lt_top).ne
      have := setIntegral_mono ((hvi i).mono_set (Set.sdiff_subset (s := circ) (t := D.K i)))
        (integrableOn_const (C := V) hfin) fun α => h1 _
      have hr : volume.real (circ \ D.K i) = y := by rw [Set.sdiff_eq, Set.inter_comm, D.len_compl i, ← hy]
      rwa [setIntegral_const, smul_eq_mul, hr, mul_comm] at this
    rw [hcirc] at k2
    rw [Set.inter_comm circ] at k1 k2
    have r0 : 0 ≤ (1 - θ) * V / 2 := div_nonneg (mul_nonneg hθ' hV.le) zero_le_two
    have k5 := hmix hθ0 r0 hm
    rw [hsum] at k5
    have k6 := hroot (θ * (π / 3 * (z * (1 - z) * V)) + (1 - θ) * V / 2 * y) (θ * V + 2 * ((1 - θ) * V / 2)) (add_nonneg hω0 (mul_nonneg r0 hy0))
      (add_nonneg (mul_nonneg hθ0 hV.le) (mul_nonneg zero_le_two r0)) (3.1416 * (θ * (z * (1 - z)) / 3 + (1 - θ) / 2)) 1 (by
      have a1 : θ * (z * (1 - z)) * V * π ≤ θ * (z * (1 - z)) * V * 3.1416 := mul_le_mul_of_nonneg_left hπ2.le (mul_nonneg (mul_nonneg hθ0 hzz) hV.le)
      have a2 : (1 - θ) * V * y ≤ (1 - θ) * V * 3.1416 := mul_le_mul_of_nonneg_left (hyπ.trans hπ2.le) (mul_nonneg hθ' hV.le)
      linarith) (by linarith) (by rw [one_pow]; exact nB)
    have k7 := mul_le_mul_of_nonneg_left k4 hθ'
    have k9 := congrArg (fun x => θ * x) k2
    simp only [mul_add] at k9
    have hl0 := hzero (by linarith)
    have k8 := hmix (q := 0) le_rfl zero_le_one hm
    rw [hsum, hl0, mul_zero] at k8
    exact ⟨i, by linarith⟩
  · -- no such class: keep nothing
    push Not at hbig
    exfalso
    have hhalf : ∀ j, D.half j = D.len j := fun j => min_eq_left (by linarith [hbig j])
    have hsum : ∑' j, D.half j = 2 * π := by
      simp_rw [hhalf]
      exact D.hasSum_len.tsum_eq
    have hm : ∀ j, D.half j ≤ π := fun j => by rw [hhalf]; exact (hbig j).le
    have k1 := D.keep i₀ ∅ MeasurableSet.empty (Set.empty_subset _)
    rw [Set.inter_empty, setIntegral_empty, Set.sdiff_empty, hcirc] at k1
    have k3 := hasSum_le hle (hsv.hasSum.mul_left θ) hsa
    have r0 : 0 ≤ (1 - θ) * (z * V) := mul_nonneg hθ' (mul_nonneg hz0 hV.le)
    have k5 := hmix hθ0 r0 hm
    rw [hsum] at k5
    have k6 := hroot (θ * (π / 3 * (z * (1 - z) * V)) + (1 - θ) * (z * V) * π) (θ * V + 2 * ((1 - θ) * (z * V))) (add_nonneg hω0 (mul_nonneg r0 hπ.le))
      (add_nonneg (mul_nonneg hθ0 hV.le) (mul_nonneg zero_le_two r0)) (3.1416 * (z * (θ * (1 - z) / 3 + (1 - θ)))) (θ + 2 * ((1 - θ) * z)) (by
      have a1 : (θ * (z * (1 - z)) / 3 + (1 - θ) * z) * V * π ≤ (θ * (z * (1 - z)) / 3 + (1 - θ) * z) * V * 3.1416 :=
        mul_le_mul_of_nonneg_left hπ2.le (mul_nonneg (add_nonneg (div_nonneg (mul_nonneg hθ0 hzz) (by norm_num)) (mul_nonneg hθ' hz0)) hV.le)
      linarith) (le_of_eq (by ring)) nA
    have hl0 := hzero (by linarith)
    have k8 := hmix (q := 0) le_rfl zero_le_one hm
    rw [hsum, hl0, mul_zero] at k8
    linarith

end CountData

end

end E99Hoop.Slim.S06
