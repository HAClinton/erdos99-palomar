module

public import E99Hoop.Box.PairFloor
public import E99Hoop.Box.BoxLimitMain

@[expose] public section

/-!
# Small boxes round a flat point are good (9.5 (f), (g), 9.8 (a)); Lean push HBOX

* `Lim.exIn_lt_compact`: the excess counted in sets whose scaled copies lie in a compact `S ⊆ G` is less than `(μ(S) + η) R` for large `n`.
* `Sb.price_of_box`: if the closed rectangle of width `ρ` and height `8ρ` round a flat point has mass at least `Bρ` at all small `ρ`, then `B c_y ≤ 1`.
* `Sb.good_small`: the box of length `Rρ` and height `8Rρ` round a flat point where `L` lies below and `P` above is good, at all small `ρ`, for large `n` (the text takes the
  height `120ρ`, as it allows slopes up to 100; here the slope is at most `√3`).
* `small_price`: so a price for good boxes of small length gives the price `B ν_y` at the point.

Rows proposed (the registry holds the reviewed verdict): none of its own; it serves `GAINR:BOX`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

theorem Lim.adm_compact {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²}
    (h : Lim G R Y o tri μ) {S : Set ℝ²} (hS : IsCompact S) (hG : S ⊆ G) :
    ∀ᶠ n in atTop, ∀ T ∈ tri n, (R n)⁻¹ • (centroid T - o n) ∈ S → AdmissibleF T := by
  have h1 : ∀ x ∈ S, ∃ s > 0, Metric.closedBall x s ⊆ G := fun x hx => by
    obtain ⟨s, hs, h2⟩ := Metric.isOpen_iff.1 h.isOpen x (hG hx)
    exact ⟨s / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans h2⟩
  choose! s hs hsG using h1
  obtain ⟨t, htS, ht⟩ := hS.elim_nhds_subcover (fun x => Metric.closedBall x (s x)) fun x hx => Metric.closedBall_mem_nhds x (hs x hx)
  have h2 : ∀ᶠ n in atTop, ∀ x ∈ t, CleanOn (tri n) (disk (R n) (o n) x (s x)) :=
    (Filter.eventually_all_finset t).2 fun x hx => h.clean x (s x) (hs x (htS x hx)).le (hsG x (htS x hx))
  filter_upwards [h2, h.pos] with n h2 hR T hT hc
  obtain ⟨x, hx, hxc⟩ := Set.mem_iUnion₂.1 (ht hc)
  exact (h2 x hx).1 T hT ⟨_, Price.centroid_mem_hull ((h.del n).triple T hT).2.1, (mem_disk hR).2 hxc⟩

/-- **(2.2) for compact sets.** -/
theorem Lim.exIn_lt_compact {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ]
    (h : Lim G R Y o tri μ) {S : Set ℝ²} (hS : IsCompact S) (hG : S ⊆ G) {η : ℝ} (hη : 0 < η) {U : ℕ → Set ℝ²}
    (hU : ∀ᶠ n in atTop, ∀ z ∈ U n, (R n)⁻¹ • (z - o n) ∈ S) : ∀ᶠ n in atTop, exIn (tri n) (U n) < (μ.real S + η) * R n := by
  classical
  obtain ⟨V, hSV, hV, hVlt⟩ := S.exists_isOpen_lt_add (μ := μ) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨f, hf, hfc, hfV, hf1, hf01⟩ := Cl.exists_test hS (hV.inter h.isOpen) (Set.subset_inter hSV hG)
  have hint : ∫ x, f x ∂μ < μ.real S + η := by
    have h1 : ∫ x, f x ∂μ ≤ μ.real V := by
      rw [← MeasureTheory.integral_indicator_one hV.measurableSet]
      refine integral_mono (hf.integrable_of_hasCompactSupport hfc) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun x => ?_
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem hx]
        exact (hf01 x).2
      · rw [Set.indicator_of_notMem hx]
        by_contra hcon
        exact hx (hfV (subset_tsupport f fun h0 => hcon h0.le)).1
    refine h1.trans_lt ?_
    have h2 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).2 hVlt
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at h2
  filter_upwards [hU, (h.weak f hf hfc (hfV.trans Set.inter_subset_right)).eventually_lt_const hint, h.pos,
    h.adm_compact hfc (hfV.trans Set.inter_subset_right)] with n h1 h2 hR h3
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h2
  refine lt_of_le_of_lt ?_ h2
  rw [exIn, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  split_ifs with hc
  · rw [hf1 _ (h1 _ hc), mul_one]
  · by_cases h0 : f ((R n)⁻¹ • (centroid T - o n)) = 0
    · rw [h0, mul_zero]
    · exact mul_nonneg (h3 T hT (subset_tsupport f h0)).exF_nonneg (hf01 _).1

namespace Sb

/-- The closed rectangle of width `ρ` and height `8ρ` round `x`. -/
def cbox (x : ℝ²) (ρ : ℝ) : Set ℝ² := {z | |z 0 - x 0| ≤ ρ / 2 ∧ |z 1 - x 1| ≤ 4 * ρ}

theorem isClosed_cbox (x : ℝ²) (ρ : ℝ) : IsClosed (cbox x ρ) :=
  (isClosed_le ((Cl.continuous_coord 0).sub continuous_const).abs continuous_const).inter
    (isClosed_le ((Cl.continuous_coord 1).sub continuous_const).abs continuous_const)

theorem dist_le_coord (z x : ℝ²) : dist z x ≤ |z 0 - x 0| + |z 1 - x 1| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [dist_sq_eq, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (z 0 - x 0)) (abs_nonneg (z 1 - x 1))]

theorem cbox_subset (x : ℝ²) {ρ : ℝ} (hρ : 0 < ρ) : cbox x ρ ⊆ Metric.closedBall x (5 * ρ) := fun z hz => by
  rw [Metric.mem_closedBall]
  linarith [dist_le_coord z x, hz.1, hz.2]

theorem isCompact_cbox (x : ℝ²) {ρ : ℝ} (hρ : 0 < ρ) : IsCompact (cbox x ρ) :=
  (isCompact_closedBall x (5 * ρ)).of_isClosed_subset (isClosed_cbox x ρ) (cbox_subset x hρ)

/-- **From the mass of the tall box to the density.** -/
theorem price_of_box {μ : Measure ℝ²} [IsFiniteMeasure μ] {x c : ℝ²} {φ B : ℝ} (hc : c ≠ 0) (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hφ : 1 / 2 ≤ Real.cos φ)
    (hflat : Dens.FlatAt μ x c) (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), B * ρ ≤ μ.real (cbox x ρ)) : B * (‖c‖ * Real.cos φ) ≤ 1 := by
  have hc0 := norm_pos_iff.2 hc
  have key : ∀ t : ℝ, 0 < t → B ≤ 5 * t + (1 / ‖c‖ + t) * (2 * (1 / (2 * Real.cos φ) + 15 * t)) := by
    intro t ht
    set s := 1 / (2 * Real.cos φ) + 15 * t with hs
    have hs0 : 0 < s := by positivity
    have h1 := ((hflat.off t ht).comp (Price.tendsto_mul_nhdsGT (k := 5) (by norm_num))).eventually_lt_const ht
    have h2 := (hflat.dens.comp (Price.tendsto_mul_nhdsGT hs0)).eventually_lt_const (show 1 / ‖c‖ < 1 / ‖c‖ + t by linarith)
    obtain ⟨ρ, h, h1, h2, hρ⟩ := (h.and (h1.and (h2.and self_mem_nhdsWithin))).exists
    have hρ : 0 < ρ := hρ
    rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h1 h2
    have hsub : cbox x ρ ⊆ {z ∈ Metric.closedBall x (5 * ρ) | t * (5 * ρ) ≤ |(inner ℝ (z - x) (‖c‖⁻¹ • c) : ℝ)|} ∪ Metric.closedBall x (s * ρ) := by
      intro z hz
      by_cases h3 : t * (5 * ρ) ≤ |(inner ℝ (z - x) (‖c‖⁻¹ • c) : ℝ)|
      · exact Or.inl ⟨cbox_subset x hρ hz, h3⟩
      · right
        rw [hν] at h3
        have h3 : |lvl x φ z| < t * (5 * ρ) := not_le.1 h3
        have h4 : z 0 - x 0 = pos x φ z * Real.cos φ - lvl x φ z * Real.sin φ := by
          rw [Price.pos_eq, Price.lvl_eq]
          linear_combination -(z 0 - x 0) * Real.sin_sq_add_cos_sq φ
        have h5 : |pos x φ z| * Real.cos φ ≤ ρ / 2 + t * (5 * ρ) := by
          have h6 : pos x φ z * Real.cos φ = (z 0 - x 0) + lvl x φ z * Real.sin φ := by linarith
          rw [← abs_of_nonneg (show 0 ≤ Real.cos φ by linarith), ← abs_mul, h6]
          refine (abs_add_le _ _).trans (add_le_add hz.1 ?_)
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one φ)).trans h3.le
        have h7 : |pos x φ z| ≤ ρ / (2 * Real.cos φ) + 10 * t * ρ := by
          have h8 : 0 < Real.cos φ := by linarith
          have h9 : t * (5 * ρ) ≤ 10 * t * ρ * Real.cos φ := by nlinarith [mul_pos ht hρ]
          have h10 : (ρ / (2 * Real.cos φ) + 10 * t * ρ) * Real.cos φ = ρ / 2 + 10 * t * ρ * Real.cos φ := by field_simp
          exact le_of_mul_le_mul_right (by rw [h10]; linarith) h8
        have h8 := Price.dist_le_pos_lvl x φ z x
        rw [Price.pos_self, Price.lvl_self, sub_zero, sub_zero] at h8
        rw [Metric.mem_closedBall]
        have h9 : s * ρ = ρ / (2 * Real.cos φ) + 15 * t * ρ := by rw [hs]; ring
        rw [h9]
        linarith
    have h3 := h.trans ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _))
    have h4 : B * ρ ≤ (5 * t + (1 / ‖c‖ + t) * (2 * s)) * ρ := by nlinarith
    exact le_of_mul_le_mul_right h4 hρ
  have hlim : Tendsto (fun t : ℝ => 5 * t + (1 / ‖c‖ + t) * (2 * (1 / (2 * Real.cos φ) + 15 * t))) (𝓝[>] 0)
      (𝓝 (5 * 0 + (1 / ‖c‖ + 0) * (2 * (1 / (2 * Real.cos φ) + 15 * 0)))) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h1 := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with t ht using key t ht)
  have h2 : 5 * 0 + (1 / ‖c‖ + 0) * (2 * (1 / (2 * Real.cos φ) + 15 * 0)) = 1 / (‖c‖ * Real.cos φ) := by
    have : Real.cos φ ≠ 0 := by linarith
    field_simp
    ring
  rw [h2, le_div_iff₀ (by positivity)] at h1
  exact h1

/-- The lower left corner of the box of length `r` round `z₀`. -/
def corner (z₀ : ℝ²) (r : ℝ) : ℝ² := z₀ + !₂[-(r / 2), -(4 * r)]

theorem mem_box {z₀ z : ℝ²} {r y₁ y₂ : ℝ} : z ∈ boxPart (corner z₀ r) 0 r y₁ y₂ ↔
    -(r / 2) ≤ z 0 - z₀ 0 ∧ z 0 - z₀ 0 < r / 2 ∧ y₁ - 4 * r ≤ z 1 - z₀ 1 ∧ z 1 - z₀ 1 < y₂ - 4 * r := by
  have h0 : (inner ℝ (z - corner z₀ r) (e 0) : ℝ) = z 0 - z₀ 0 + r / 2 := by
    simp [inner_eq, corner]
    ring
  have h1 : (inner ℝ (z - corner z₀ r) (e (0 + π / 2)) : ℝ) = z 1 - z₀ 1 + 4 * r := by
    simp [inner_eq, corner]
    ring
  rw [boxPart, Set.mem_ofPred_eq, h0, h1]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Points of a tall box more than `3.9 r` above the middle lie in the slab above the tangent. -/
theorem slab_of_high {z₀ z : ℝ²} {φ r : ℝ} (hr : 0 < r) (hφ : 1 / 2 ≤ Real.cos φ) (h0 : |z 0 - z₀ 0| ≤ r / 2) (h1 : 39 / 10 * r ≤ z 1 - z₀ 1) (h2 : z 1 - z₀ 1 ≤ 4 * r) :
    z ∈ slab z₀ φ (5 * r) (1 * r) (5 * r) := by
  have hs := abs_le.1 (Real.abs_sin_le_one φ)
  have hc1 := Real.cos_le_one φ
  have h0' := abs_le.1 h0
  have a1 : |(z 0 - z₀ 0) * Real.sin φ| ≤ r / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one φ)).trans h0
  have a2 : |(z 0 - z₀ 0) * Real.cos φ| ≤ r / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)).trans h0
  have hv : 0 ≤ z 1 - z₀ 1 := by linarith
  have a3 : |(z 1 - z₀ 1) * Real.sin φ| ≤ 4 * r := by
    rw [abs_mul, abs_of_nonneg hv]
    exact (mul_le_of_le_one_right hv (Real.abs_sin_le_one φ)).trans h2
  have a4 : (z 1 - z₀ 1) * Real.cos φ ≤ 4 * r := (mul_le_of_le_one_right hv hc1).trans h2
  have a5 : 39 / 20 * r ≤ (z 1 - z₀ 1) * Real.cos φ := by nlinarith
  rw [abs_le] at a1 a2 a3
  rw [mem_slab, Price.pos_eq, Price.lvl_eq, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem slab_of_low {z₀ z : ℝ²} {φ r : ℝ} (hr : 0 < r) (hφ : 1 / 2 ≤ Real.cos φ) (h0 : |z 0 - z₀ 0| ≤ r / 2) (h1 : z 1 - z₀ 1 ≤ -(39 / 10 * r)) (h2 : -(4 * r) ≤ z 1 - z₀ 1) :
    z ∈ slab z₀ φ (5 * r) (-(5 * r)) (-(1 * r)) := by
  have h := slab_of_high (z₀ := z₀) (z := z₀ + z₀ - z) hr hφ (by
    simp only [PiLp.sub_apply, PiLp.add_apply]
    rwa [show z₀ 0 + z₀ 0 - z 0 - z₀ 0 = -(z 0 - z₀ 0) by ring, abs_neg]) (by simp only [PiLp.sub_apply, PiLp.add_apply]; linarith)
    (by simp only [PiLp.sub_apply, PiLp.add_apply]; linarith)
  rw [mem_slab, Price.pos_eq, Price.lvl_eq] at h ⊢
  simp only [PiLp.sub_apply, PiLp.add_apply] at h
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, by linarith, by linarith⟩
  rw [← abs_neg]
  refine le_trans (le_of_eq ?_) a
  congr 1
  ring

/-- **Small boxes are good** (9.5 (g)). -/
theorem good_small (hs : SideFits) {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ]
    (hL : Lim G R Y o tri μ) (K : Classes G R Y o μ) {P L : K.ι} {x c : ℝ²} (hx : x ∈ G) (hc : c ≠ 0) {xs : ℕ → ℝ} (hdP : Limit.Near R (K.dir P) fun _ => 0)
    (hdL : Limit.Near R (K.dir L) fun n => π / 6 + xs n) (hflat : Dens.FlatAt μ x c) (hfL : Dens.FillsHalf (K.E L) x (-c)) (hfP : Dens.FillsHalf (K.E P) x c) {φ : ℝ}
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hφ : 1 / 2 ≤ Real.cos φ) {κ ϑ η₂ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂) (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, GoodBox κ ϑ η₂ η (xs n) (Y n) (tri n) (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) (8 * (R n * ρ)) := by
  obtain ⟨CP, hCP⟩ := hdP
  obtain ⟨CL, hCL⟩ := hdL
  have s1 := hs hL K P x c φ hx hc hν hflat hfP 5 1 5 η₂ (η₂ * κ ^ 2) (2 * η) (by norm_num) one_pos (by norm_num) hη₂ (by positivity) (by positivity)
  have s2 := sideFits_below hs hL K L hx hc hν hflat hfL (l := 5) (a := 1) (c' := 5) (σ := η₂) (ε := η₂ * κ ^ 2) (η := 2 * η) (by norm_num) one_pos (by norm_num) hη₂
    (by positivity) (by positivity)
  have small : ∀ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C * ρ ≤ 2 * η := fun C => by
    have h1 : Tendsto (fun ρ : ℝ => C * ρ) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
    rw [mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually_le_const (by positivity))
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x (8 * ρ) ⊆ G := by
    obtain ⟨t, ht, h1⟩ := Metric.isOpen_iff.1 hL.isOpen x hx
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 8 by positivity)] with ρ hρ
    exact (Metric.closedBall_subset_ball (by linarith [hρ.2])).trans h1
  have s6 := ((hflat.off (1 / 8) (by norm_num)).comp (Price.tendsto_mul_nhdsGT (k := 8) (by norm_num))).eventually_lt_const (show 0 < ϑ / 16 by positivity)
  filter_upwards [s1, s2, small CP, small CL, s3, s6, self_mem_nhdsWithin] with ρ s1 s2 s4 s5 s3 s6 hρ
  have hρ : 0 < ρ := hρ
  obtain ⟨d₁, t₁, f₁⟩ := s1
  obtain ⟨d₂, t₂, f₂⟩ := s2
  rw [Function.comp_apply, div_lt_iff₀ (by positivity), hν] at s6
  -- the part of the disk off the tangent
  let S : Set ℝ² := {z ∈ Metric.closedBall x (8 * ρ) | 1 / 8 * (8 * ρ) ≤ |(inner ℝ (z - x) (e (φ + π / 2)) : ℝ)|}
  have hSc : IsCompact S := (isCompact_closedBall x (8 * ρ)).inter_right
    (isClosed_le (f := fun _ : ℝ² => 1 / 8 * (8 * ρ)) (g := fun z : ℝ² => |(inner ℝ (z - x) (e (φ + π / 2)) : ℝ)|) continuous_const (by fun_prop))
  have hSm : μ.real S + ϑ / 2 * ρ ≤ ϑ * ρ := by
    have : μ.real S < ϑ / 16 * (8 * ρ) := s6
    linarith
  -- scaled slabs off the tangent lie in S
  have hslab : ∀ n, 0 < R n → ∀ z, z ∈ slab (o n + R n • x) φ (5 * (R n * ρ)) (1 * (R n * ρ)) (5 * (R n * ρ)) ∨
      z ∈ slab (o n + R n • x) φ (5 * (R n * ρ)) (-(5 * (R n * ρ))) (-(1 * (R n * ρ))) → |z 0 - (o n + R n • x) 0| ≤ R n * ρ / 2 →
      |z 1 - (o n + R n • x) 1| ≤ 4 * (R n * ρ) → (R n)⁻¹ • (z - o n) ∈ S := by
    intro n hR z hz h0 h1
    have hr : 0 < R n * ρ := mul_pos hR hρ
    have e1 : lvl x φ ((R n)⁻¹ • (z - o n)) = (R n)⁻¹ * lvl (o n + R n • x) φ z := by
      rw [Price.lvl_scale hR.ne', inv_mul_cancel_left₀ hR.ne']
    refine ⟨?_, ?_⟩
    · rw [← mem_disk hR, disk, Metric.mem_closedBall]
      linarith [dist_le_coord z (o n + R n • x)]
    · change _ ≤ |lvl x φ ((R n)⁻¹ • (z - o n))|
      rw [e1, abs_mul, abs_of_pos (inv_pos.2 hR), le_inv_mul_iff₀ hR]
      rcases hz with hz | hz <;> rw [mem_slab] at hz
      · exact le_abs.2 (Or.inl (by linarith [hz.2.1]))
      · exact le_abs.2 (Or.inr (by linarith [hz.2.2]))
  -- the two collars
  have hκr : ∀ r : ℝ, 0 < r → κ * r ≤ 1 / 100 * r := fun r hr => mul_le_mul_of_nonneg_right hκ1 hr.le
  have htop : ∀ n, 0 < R n → ∀ z ∈ boxPart (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) (8 * (R n * ρ) - κ * (R n * ρ)) (8 * (R n * ρ)),
      z ∈ slab (o n + R n • x) φ (5 * (R n * ρ)) (1 * (R n * ρ)) (5 * (R n * ρ)) ∧ |z 0 - (o n + R n • x) 0| ≤ R n * ρ / 2 ∧
      |z 1 - (o n + R n • x) 1| ≤ 4 * (R n * ρ) := by
    intro n hR z hz
    have hr : 0 < R n * ρ := mul_pos hR hρ
    obtain ⟨a1, a2, a3, a4⟩ := mem_box.1 hz
    have := hκr _ hr
    exact ⟨slab_of_high hr hφ (abs_le.2 ⟨a1, a2.le⟩) (by linarith) (by linarith), abs_le.2 ⟨a1, a2.le⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hbot : ∀ n, 0 < R n → ∀ z ∈ boxPart (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) 0 (κ * (R n * ρ)),
      z ∈ slab (o n + R n • x) φ (5 * (R n * ρ)) (-(5 * (R n * ρ))) (-(1 * (R n * ρ))) ∧ |z 0 - (o n + R n • x) 0| ≤ R n * ρ / 2 ∧
      |z 1 - (o n + R n • x) 1| ≤ 4 * (R n * ρ) := by
    intro n hR z hz
    have hr : 0 < R n * ρ := mul_pos hR hρ
    obtain ⟨a1, a2, a3, a4⟩ := mem_box.1 hz
    have := hκr _ hr
    exact ⟨slab_of_low hr hφ (abs_le.2 ⟨a1, a2.le⟩) (by linarith) (by linarith), abs_le.2 ⟨a1, a2.le⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hSG : S ⊆ G := (Set.sep_subset _ _).trans s3
  have m1 := hL.exIn_lt_compact hSc hSG (η := ϑ / 2 * ρ) (by positivity) (hL.pos.mono fun n hR z hz =>
    hslab n hR z (Or.inl (htop n hR z hz).1) (htop n hR z hz).2.1 (htop n hR z hz).2.2)
  have m2 := hL.exIn_lt_compact hSc hSG (η := ϑ / 2 * ρ) (by positivity) (hL.pos.mono fun n hR z hz =>
    hslab n hR z (Or.inr (hbot n hR z hz).1) (hbot n hR z hz).2.1 (hbot n hR z hz).2.2)
  filter_upwards [t₁, f₁, t₂, f₂, hCP, hCL, hL.clean x (8 * ρ) (by positivity) s3, hL.pos, m1, m2, hL.top.eventually_ge_atTop (10 / ρ)] with
    n t₁ f₁ t₂ f₂ hP hQ hcl hR m1 m2 hbig
  obtain ⟨o₁, f₁⟩ := f₁
  obtain ⟨o₂, f₂⟩ := f₂
  rw [div_le_iff₀ hρ] at hbig
  have hr : 0 < R n * ρ := mul_pos hR hρ
  have hmass : (μ.real S + ϑ / 2 * ρ) * R n ≤ ϑ * (R n * ρ) := by
    have := mul_le_mul_of_nonneg_right hSm hR.le
    linarith
  have tilt : ∀ {u v w : ℝ}, u ≤ v + w → R n * ρ * v ≤ 2 * η → R n * w * ρ ≤ 2 * η → u ≤ 4 * η / (R n * ρ) := by
    intro u v w h1 h2 h3
    rw [le_div_iff₀ hr]
    have := mul_le_mul_of_nonneg_right h1 hr.le
    linarith
  have g1 := tilt (tiltDist_triangle (d₁ n) (K.dir P n) 0) t₁ ((mul_le_mul_of_nonneg_right hP hρ.le).trans s4)
  have g2 := tilt (tiltDist_triangle (d₂ n) (K.dir L n) (π / 6 + xs n)) t₂ ((mul_le_mul_of_nonneg_right hQ hρ.le).trans s5)
  have r1 : R n * (5 * ρ) = 5 * (R n * ρ) := by ring
  have r2 : R n * (1 * ρ) = 1 * (R n * ρ) := by ring
  have r3 : R n * (-5 * ρ) = -(5 * (R n * ρ)) := by ring
  have r4 : R n * (-1 * ρ) = -(1 * (R n * ρ)) := by ring
  rw [r1, r2] at f₁
  rw [r1, r3, r4] at f₂
  refine ⟨?_, by linarith, ?_, m1.le.trans hmass, m2.le.trans hmass, ⟨d₁ n, o₁, g1, f₁.mono (fun z hz => (htop n hR z hz).1) le_rfl le_rfl⟩,
    ⟨d₂ n, o₂, by simpa only [zero_add] using g2, f₂.mono (fun z hz => (hbot n hR z hz).1) le_rfl le_rfl⟩⟩
  · have := hκr _ hr
    linarith
  · refine cleanOn_mono hcl ?_
    have hsub : boxPart (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) 0 (8 * (R n * ρ)) ⊆ Metric.closedBall (o n + R n • x) (5 * (R n * ρ)) := by
      intro z hz
      obtain ⟨a1, a2, a3, a4⟩ := mem_box.1 hz
      rw [Metric.mem_closedBall]
      have b1 : |z 0 - (o n + R n • x) 0| ≤ R n * ρ / 2 := abs_le.2 ⟨a1, a2.le⟩
      have b2 : |z 1 - (o n + R n • x) 1| ≤ 4 * (R n * ρ) := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [dist_le_coord z (o n + R n • x)]
    refine (Metric.cthickening_subset_of_subset 10 hsub).trans ?_
    rw [cthickening_closedBall (by norm_num) (by positivity)]
    exact Metric.closedBall_subset_closedBall (by linarith)

end Sb

open Sb

/-- **9.8 (a).** If good boxes of the lengths `Rρ` (`ρ` small, `n` large) have excess at least `B` times their length, the price at a flat point with `L` below and `P` above is
at least `B ν_y`. -/
theorem small_price (hs : SideFits) {b : ℝ} (hb : PairFloor b) {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)}
    {μ : Measure ℝ²} [IsFiniteMeasure μ] (hL : Lim G R Y o tri μ) (K : Classes G R Y o μ) {P L : K.ι} (hPL : P ≠ L) {x c : ℝ²} (hx : x ∈ G) (hc : c ≠ 0) {xs : ℕ → ℝ}
    (hdP : Limit.Near R (K.dir P) fun _ => 0) (hdL : Limit.Near R (K.dir L) fun n => π / 6 + xs n) (hflat : Dens.FlatAt μ x c)
    (hfL : Dens.FillsHalf (K.E L) x (-c)) (hfP : Dens.FillsHalf (K.E P) x c) {κ ϑ η₂ η B : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂)
    (hη : 0 < η) (hB : 0 ≤ B) (hBb : B ≤ 2 * b)
    (hsmall : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∀ᶠ n in atTop, ∀ a : ℝ², GoodBox κ ϑ η₂ η (xs n) (Y n) (tri n) a 0 (R n * ρ) (8 * (R n * ρ)) →
      B * (R n * ρ) ≤ exIn (tri n) (boxPart a 0 (R n * ρ) 0 (8 * (R n * ρ)))) : B * c 1 ≤ 1 := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = γ - π / 2 := ⟨_, rfl⟩
  have hν : ‖c‖⁻¹ • c = e (φ + π / 2) := by rw [hγ, hφ, sub_add_cancel]
  have hc1 : c 1 = ‖c‖ * Real.cos φ := by
    have h1 := congrArg (fun v : ℝ² => v 1) hν
    simp only [PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two] at h1
    rw [← h1, mul_inv_cancel_left₀ hc0.ne']
  rw [hc1]
  rcases le_total (Real.cos φ) (1 / 2) with hlow | hbig
  · have h1 := hb hL K L P x c hx hPL.symm hc hflat hfL hfP
    have h2 : B * (‖c‖ * Real.cos φ) ≤ B * (‖c‖ * (1 / 2)) := by gcongr
    have h3 : B * ‖c‖ ≤ 2 * b * ‖c‖ := mul_le_mul_of_nonneg_right hBb hc0.le
    linarith
  · refine price_of_box hc hν hbig hflat ?_
    have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x (5 * ρ) ⊆ G := by
      obtain ⟨t, ht, h1⟩ := Metric.isOpen_iff.1 hL.isOpen x hx
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 5 by positivity)] with ρ hρ
      exact (Metric.closedBall_subset_ball (by linarith [hρ.2])).trans h1
    filter_upwards [good_small hs hL K hx hc hdP hdL hflat hfL hfP hν hbig hκ hκ1 hϑ hη₂ hη, s3, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ρ h1 h2 hρ
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h3 := hL.exIn_lt_compact (isCompact_cbox x hρ.1) ((cbox_subset x hρ.1).trans h2) hδ
      (U := fun n => boxPart (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) 0 (8 * (R n * ρ))) (hL.pos.mono fun n hR z hz => by
        obtain ⟨a1, a2, a3, a4⟩ := mem_box.1 hz
        have e0 : ∀ i, ((R n)⁻¹ • (z - o n)) i - x i = (R n)⁻¹ * (z i - (o n + R n • x) i) := fun i => by
          simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
          field_simp
          ring
        refine ⟨?_, ?_⟩ <;> rw [e0, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR, abs_le] <;> constructor <;> linarith)
    obtain ⟨n, h4, h5, h6, hR⟩ := (h1.and ((hsmall ρ hρ.1 hρ.2.le).and (h3.and hL.pos))).exists
    have h7 : B * ρ * R n ≤ (μ.real (cbox x ρ) + δ) * R n := by
      have := (h5 _ h4).trans h6.le
      linarith
    exact le_of_mul_le_mul_right h7 hR

end

end E99Hoop.Box
