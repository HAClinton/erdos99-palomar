module

public import E99Hoop.Box.VertLevel

@[expose] public section

/-!
# Vertical fluxes, 4: `VertFloor` and `VertStrip` (Lean push HBOX, helper C)

`E L` fills almost every slice near some level `ya` of the lower collar, `E P` near some level `yb` of the upper one (`exists_full`). By `level_formula` for `L` and `P` the
integral of `q = ((g L)₁ - (g P)₁)/2` over the part of the rectangle between `ya` and `yb` is exactly 1 (`flux_one`); the prices give `q ≤ 1/s` (`point`). So the mass there is at least
`s`: `vertFloor`. In the case of equality `(g P)₁ = -1/s` almost everywhere, the length of `E P` at the level `y` is `1 - n(y)/s`, `n(y)` the mass above `y`, and the levels with
`0 < n < s` are levels that `E P` fills in part: `vertStrip`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory Set

namespace E99Hoop.Box

noncomputable section

namespace Ve

open Dens

/- The prices at one point. -/

theorem flat_neg {m : Measure ℝ²} {x c : ℝ²} (h : FlatAt m x c) : FlatAt m x (-c) := by
  refine ⟨by rw [norm_neg]; exact h.dens, fun t ht => ?_⟩
  refine (h.off t ht).congr fun r => ?_
  simp only [norm_neg, smul_neg, inner_neg_right, abs_neg]

/-- At a point where the prices hold: every density is at most `1/b`, `q ≤ 1/s`, and equality only where `P` lies over `L`. -/
theorem point {ι : Type} {m : Measure ℝ²} {E : ι → Set ℝ²} {g : ι → ℝ² → ℝ²} {P L : ι} {b s : ℝ} {x : ℝ²} (hb : 0 < b) (hs : 0 < s) (hsb : s ≤ 2 * b) (hne : P ≠ L)
    (hp : (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j)
    (hA : ∀ (i j : ι) (c : ℝ²), i ≠ j → c ≠ 0 → FlatAt m x c → FillsHalf (E i) x (-c) → FillsHalf (E j) x c → b * ‖c‖ ≤ 1)
    (hPL : ∀ c : ℝ², c ≠ 0 → FlatAt m x c → FillsHalf (E L) x (-c) → FillsHalf (E P) x c → s * c 1 ≤ 1) :
    (∀ i, ‖g i x‖ ≤ 1 / b) ∧ (g L x 1 - g P x 1) / 2 ≤ 1 / s ∧ (s < 2 * b → (g L x 1 - g P x 1) / 2 = 1 / s → g P x 1 = -(1 / s)) := by
  have hb' : 0 < 1 / b := by positivity
  have hs' : 0 < 1 / s := by positivity
  rcases hp with h0 | ⟨i, j, h⟩
  · refine ⟨fun i => by rw [h0 i, norm_zero]; exact hb'.le, ?_, ?_⟩
    · rw [h0 L, h0 P, sub_self, zero_div]
      exact hs'.le
    · intro _ h1
      rw [h0 L, h0 P, sub_self, zero_div] at h1
      exact absurd h1 hs'.ne
  have h1 := hA i j (g i x) h.ne h.ne_zero h.flat h.fills_left h.fills_right
  have h2 : ‖g i x‖ ≤ 1 / b := by
    rw [le_div_iff₀ hb]
    linarith
  have hall : ∀ l, ‖g l x‖ ≤ 1 / b := fun l => by
    by_cases hi : l = i
    · rw [hi]
      exact h2
    · by_cases hj : l = j
      · rw [hj, h.opp, norm_neg]
        exact h2
      · rw [h.other l hi hj, norm_zero]
        exact hb'.le
  refine ⟨hall, ?_⟩
  have h3 : 1 / b / 2 ≤ 1 / s := by
    rw [div_div, one_div_le_one_div (by positivity) hs]
    linarith
  have h3' : s < 2 * b → 1 / b / 2 < 1 / s := fun h4 => by
    rw [div_div, one_div_lt_one_div (by positivity) hs]
    linarith
  have hco : ∀ l, |g l x 1| ≤ 1 / b := fun l => by
    have h5 := (PiLp.norm_apply_le (g l x) 1).trans (hall l)
    rwa [Real.norm_eq_abs] at h5
  -- one of the two is not in the pair
  have hone : g L x = 0 ∨ g P x = 0 → (g L x 1 - g P x 1) / 2 ≤ 1 / s ∧ (s < 2 * b → (g L x 1 - g P x 1) / 2 = 1 / s → g P x 1 = -(1 / s)) := by
    intro h4
    have h5 : (g L x 1 - g P x 1) / 2 ≤ 1 / b / 2 := by
      have a1 := abs_le.1 (hco L)
      have a2 := abs_le.1 (hco P)
      rcases h4 with h4 | h4
      · have a3 : g L x 1 = 0 := by rw [h4]; rfl
        linarith [a2.1]
      · have a3 : g P x 1 = 0 := by rw [h4]; rfl
        linarith [a1.2]
    exact ⟨h5.trans h3, fun h6 h7 => absurd h7 (h5.trans_lt (h3' h6)).ne⟩
  by_cases hLi : L = i
  · by_cases hPj : P = j
    · -- `L` below, `P` above
      subst hLi hPj
      have h4 := hPL (g L x) h.ne_zero h.flat h.fills_left h.fills_right
      have h5 : g L x 1 ≤ 1 / s := by
        rw [le_div_iff₀ hs]
        linarith
      have h6 : g P x 1 = -g L x 1 := by rw [h.opp]; rfl
      rw [h6]
      exact ⟨by linarith, fun _ h7 => by linarith⟩
    · exact hone (Or.inr (h.other P (fun h4 => hne (h4.trans hLi.symm)) hPj))
  · by_cases hLj : L = j
    · by_cases hPi : P = i
      · subst hLj hPi
        have h4 := hPL (-g P x) (neg_ne_zero.2 h.ne_zero) (flat_neg h.flat) (by rw [neg_neg]; exact h.fills_right) h.fills_left
        have h6 : g L x 1 = -g P x 1 := by rw [h.opp]; rfl
        have h7 : (-g P x) 1 = -g P x 1 := rfl
        have h5 : -g P x 1 ≤ 1 / s := by
          rw [le_div_iff₀ hs, ← h7]
          linarith
        rw [h6]
        exact ⟨by linarith, fun _ h7 => by linarith⟩
      · exact hone (Or.inr (h.other P hPi fun h4 => hne (h4.trans hLj.symm)))
    · exact hone (Or.inl (h.other L hLi hLj))

/- Full levels. -/

/-- The levels of a band that `A` does not fill. -/
theorem notfull_le {m : Measure ℝ²} [IsFiniteMeasure m] {G A : Set ℝ²} (hA : MeasurableSet A) (hAs : ∀ y, slice A y ⊆ Ioo 0 1) {g : ℝ² → ℝ²} (hgi : Integrable g m)
    (hg : HasFlux G m A g) {y₁ y₂ : ℝ} (hWG : band y₁ y₂ ⊆ G) {K : ℝ} (hK : ∀ᵐ z ∂m, z ∈ band y₁ y₂ → ‖g z‖ ≤ K) :
    volume {y | y ∈ Ioo y₁ y₂ ∧ volume (Ioo (0 : ℝ) 1 \ slice A y) ≠ 0} ≤ volume (band y₁ y₂ \ A) + ENNReal.ofReal (K * m.real (band y₁ y₂)) := by
  have hS : MeasurableSet (band y₁ y₂ \ A) := (isOpen_band y₁ y₂).measurableSet.diff hA
  have h1 : volume {y : ℝ | 1 ≤ volume {x : ℝ | pt x y ∈ band y₁ y₂ \ A}} ≤ volume (band y₁ y₂ \ A) := by
    have h2 := mul_meas_ge_le_lintegral (μ := (volume : Measure ℝ)) (measurable_slice hS) 1
    rwa [one_mul, ← volume_eq_slices hS] at h2
  have h3 := mixed_le hA hAs hgi hg hWG hK
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h3))
  rintro y ⟨hy, h4⟩
  by_cases h5 : volume (slice A y) = 0
  · refine Or.inl ?_
    have h6 : {x : ℝ | pt x y ∈ band y₁ y₂ \ A} = Ioo (0 : ℝ) 1 \ slice A y := by
      ext x
      simp only [band, slice, mem_ofPred_eq, Set.mem_sdiff, mem_Ioo, pt_zero, pt_one]
      have := hy.1
      have := hy.2
      tauto
    change 1 ≤ volume {x : ℝ | pt x y ∈ band y₁ y₂ \ A}
    rw [h6, measure_sdiff_null h5]
    simp
  · exact Or.inr ⟨hy, h5, h4⟩

/-- In a subinterval longer than `δ` there is a full level at which a given property of almost all levels holds. -/
theorem exists_full {A : Set ℝ²} {y₁ y₂ δ : ℝ} (hδ : volume {y | y ∈ Ioo y₁ y₂ ∧ volume (Ioo (0 : ℝ) 1 \ slice A y) ≠ 0} ≤ ENNReal.ofReal δ)
    {u v : ℝ} (hu : y₁ ≤ u) (hv : v ≤ y₂) (h0 : 0 ≤ δ) (huv : δ < v - u) {Q : ℝ → Prop} (hQ : ∀ᵐ y : ℝ, Q y) :
    ∃ y, u < y ∧ y < v ∧ volume (Ioo (0 : ℝ) 1 \ slice A y) = 0 ∧ Q y := by
  by_contra hcon
  push Not at hcon
  have h1 : volume (Ioo u v) ≤ ENNReal.ofReal δ := by
    refine le_trans (measure_mono_ae ?_) hδ
    filter_upwards [hQ] with y hy hyI
    exact ⟨⟨hu.trans_lt hyI.1, hyI.2.trans_le hv⟩, fun h2 => hcon y hyI.1 hyI.2 h2 hy⟩
  rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff h0] at h1
  linarith

theorem slice_full {A : Set ℝ²} {y : ℝ} (hs : slice A y ⊆ Ioo 0 1) (h : volume (Ioo (0 : ℝ) 1 \ slice A y) = 0) : volume.real (slice A y) = 1 := by
  have h1 : volume (slice A y) = volume (Ioo (0 : ℝ) 1) :=
    le_antisymm (measure_mono hs) (by
      calc volume (Ioo (0 : ℝ) 1) ≤ volume (Ioo (0 : ℝ) 1 \ slice A y ∪ slice A y) := measure_mono fun x hx => by
            by_cases h2 : x ∈ slice A y
            · exact Or.inr h2
            · exact Or.inl ⟨hx, h2⟩
        _ ≤ volume (Ioo (0 : ℝ) 1 \ slice A y) + volume (slice A y) := measure_union_le _ _
        _ = volume (slice A y) := by rw [h, zero_add])
  rw [measureReal_def, h1]
  simp

theorem slice_empty {A B : Set ℝ²} (hd : Disjoint A B) {y : ℝ} (hs : slice B y ⊆ Ioo 0 1) (h : volume (Ioo (0 : ℝ) 1 \ slice A y) = 0) :
    volume.real (slice B y) = 0 := by
  have h1 : volume (slice B y) = 0 := measure_mono_null
    (show slice B y ⊆ Ioo (0 : ℝ) 1 \ slice A y from fun x hx => ⟨hs hx, fun h2 => Set.disjoint_left.1 hd h2 hx⟩) h
  rw [measureReal_def, h1, ENNReal.toReal_zero]

/- What the hypotheses give. -/

/-- The part of the rectangle from the level `y` up. -/
def above (Hb y : ℝ) : Set ℝ² := {z | z ∈ rect Hb ∧ y ≤ z 1}

/-- The densities of `L` and `P`, with the prices, the formulas for the lengths and the two collars. -/
structure Core (κ b s Hb : ℝ) (m : Measure ℝ²) (EP EL : Set ℝ²) (gP gL : ℝ² → ℝ²) : Prop where
  intP : Integrable (fun z => gP z 1) m
  intL : Integrable (fun z => gL z 1) m
  subP : EP ⊆ rect Hb
  subL : EL ⊆ rect Hb
  disj : Disjoint EL EP
  q_le : ∀ᵐ z ∂m, z ∈ rect Hb → (gL z 1 - gP z 1) / 2 ≤ 1 / s
  q_eq : s < 2 * b → ∀ᵐ z ∂m, z ∈ rect Hb → (gL z 1 - gP z 1) / 2 = 1 / s → gP z 1 = -(1 / s)
  levP : ∃ c : ℝ, ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → volume.real (slice EP y) = c + ∫ z in above Hb y, gP z 1 ∂m
  levL : ∃ c : ℝ, ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → volume.real (slice EL y) = c + ∫ z in above Hb y, gL z 1 ∂m
  mixP : volume {y | y ∈ Ioo 0 Hb ∧ volume (slice EP y) ≠ 0 ∧ volume (Ioo (0 : ℝ) 1 \ slice EP y) ≠ 0} ≤ ENNReal.ofReal (1 / b * m.real (rect Hb))
  colP : volume {y | y ∈ Ioo (Hb - κ) Hb ∧ volume (Ioo (0 : ℝ) 1 \ slice EP y) ≠ 0} ≤ ENNReal.ofReal (κ / 8)
  colL : volume {y | y ∈ Ioo 0 κ ∧ volume (Ioo (0 : ℝ) 1 \ slice EL y) ≠ 0} ≤ ENNReal.ofReal (κ / 8)

theorem slice_sub {Hb : ℝ} {A : Set ℝ²} (hAs : A ⊆ rect Hb) (y : ℝ) : slice A y ⊆ Ioo 0 1 := fun x hx => by
  have h1 := hAs hx
  rw [← pt_zero x y]
  exact ⟨h1.1, h1.2.1⟩

theorem measurableSet_above (Hb y : ℝ) : MeasurableSet (above Hb y) :=
  (isOpen_band 0 Hb).measurableSet.inter (isClosed_le continuous_const (continuous_coord 1)).measurableSet

theorem exists_core {κ b s Hb : ℝ} {ι : Type} [Countable ι] {m : Measure ℝ²} [IsFiniteMeasure m] {E : ι → Set ℝ²} {P L : ι} (h : Vert κ b s Hb m E P L)
    (hsb : s ≤ 2 * b) : ∃ gP gL : ℝ² → ℝ², Core κ b s Hb m (E P) (E L) gP gL := by
  have hκ := h.κ_pos
  have hb := h.b_pos
  have hs := h.s_pos
  have hHb : 0 < Hb := by linarith [h.height]
  obtain ⟨C, hC, hiso⟩ := h.iso
  obtain ⟨C₁, _, h1⟩ := pair_of_iso.{0} C hC
  obtain ⟨g, hg, _, hpair⟩ := h1 (isOpen_band 0 Hb) h.part hiso
  have hpt : ∀ᵐ z ∂m, z ∈ rect Hb → (∀ i, ‖g i z‖ ≤ 1 / b) ∧ (g L z 1 - g P z 1) / 2 ≤ 1 / s ∧
      (s < 2 * b → (g L z 1 - g P z 1) / 2 = 1 / s → g P z 1 = -(1 / s)) := by
    filter_upwards [hpair, h.priceAll, h.pricePL] with z a1 a2 a3 hz
    exact point hb hs hsb h.ne (a1 hz) (a2 hz) (a3 hz)
  have hint : ∀ i, Integrable (fun z => g i z 1) m := fun i => (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).integrable_comp (hg.int i)
  have hlev : ∀ i, ∃ c : ℝ, ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → volume.real (slice (E i) y) = c + ∫ z in above Hb y, g i z 1 ∂m := fun i => by
    obtain ⟨c, hc⟩ := level_formula hHb (h.part.sub i) (h.part.meas i) (hg.meas i) (hg.int i) (hg.flux i)
    refine ⟨c, hc.mono fun y hy hyI => ?_⟩
    rw [hy hyI, setIntegral_indicator (isClosed_le continuous_const (continuous_coord 1)).measurableSet]
    rfl
  have hcol : ∀ i y₁ y₂, 0 ≤ y₁ → y₂ ≤ Hb → volume.real (band y₁ y₂ \ E i) ≤ κ / 16 → m.real (band y₁ y₂) ≤ κ * b / 16 →
      volume {y | y ∈ Ioo y₁ y₂ ∧ volume (Ioo (0 : ℝ) 1 \ slice (E i) y) ≠ 0} ≤ ENNReal.ofReal (κ / 8) := by
    intro i y₁ y₂ h2 h3 h4 h5
    have hW : band y₁ y₂ ⊆ rect Hb := band_mono h2 h3
    refine (notfull_le (h.part.meas i) (slice_sub (h.part.sub i)) (hg.int i) (hg.flux i) hW (hpt.mono fun z hz hzW => (hz (hW hzW)).1 i)).trans ?_
    have h6 : volume (band y₁ y₂ \ E i) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt (isBounded_band y₁ y₂).measure_lt_top).ne
    rw [← ENNReal.ofReal_toReal h6, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : 1 / b * m.real (band y₁ y₂) ≤ 1 / b * (κ * b / 16) := mul_le_mul_of_nonneg_left h5 (by positivity)
    have h8 : 1 / b * (κ * b / 16) = κ / 16 := by field_simp
    rw [measureReal_def] at h4
    linarith
  refine ⟨g P, g L, hint P, hint L, h.part.sub P, h.part.sub L, h.part.disj h.ne.symm, hpt.mono fun z hz hzR => (hz hzR).2.1,
    fun h2 => hpt.mono fun z hz hzR => (hz hzR).2.2 h2, hlev P, hlev L, ?_, ?_, ?_⟩
  · exact mixed_le (h.part.meas P) (slice_sub (h.part.sub P)) (hg.int P) (hg.flux P) (subset_refl (band 0 Hb)) (hpt.mono fun z hz hzW => (hz hzW).1 P)
  · exact hcol P _ _ (by linarith [h.height]) le_rfl h.areaP h.massP
  · exact hcol L _ _ le_rfl (by linarith [h.height]) h.areaL h.massL

namespace Core

variable {κ b s Hb : ℝ} {m : Measure ℝ²} {EP EL : Set ℝ²} {gP gL : ℝ² → ℝ²}

/-- **The flux between a level that `L` fills and a higher one that `P` fills is 1.** -/
theorem flux_one (h : Core κ b s Hb m EP EL gP gL) : ∀ᵐ ya : ℝ, ∀ᵐ yb : ℝ, ya ∈ Ioo 0 Hb → yb ∈ Ioo 0 Hb → ya ≤ yb →
    volume (Ioo (0 : ℝ) 1 \ slice EL ya) = 0 → volume (Ioo (0 : ℝ) 1 \ slice EP yb) = 0 →
    ∫ z in above Hb ya \ above Hb yb, (gL z 1 - gP z 1) / 2 ∂m = 1 := by
  obtain ⟨cP, hP⟩ := h.levP
  obtain ⟨cL, hL⟩ := h.levL
  filter_upwards [hP, hL] with y a1 a2
  filter_upwards [hP, hL] with y' a3 a4 hy hy' hyy hf hf'
  have b1 := a1 hy
  have b2 := a2 hy
  have b3 := a3 hy'
  have b4 := a4 hy'
  rw [slice_empty h.disj (slice_sub h.subP y) hf] at b1
  rw [slice_full (slice_sub h.subL y) hf] at b2
  rw [slice_full (slice_sub h.subP y') hf'] at b3
  rw [slice_empty h.disj.symm (slice_sub h.subL y') hf'] at b4
  have hsub : above Hb y' ⊆ above Hb y := fun z hz => ⟨hz.1, hyy.trans hz.2⟩
  have hi : Integrable (fun z => (gL z 1 - gP z 1) / 2) m := (h.intL.sub h.intP).div_const 2
  have hq : ∀ S : Set ℝ², ∫ z in S, (gL z 1 - gP z 1) / 2 ∂m = ((∫ z in S, gL z 1 ∂m) - ∫ z in S, gP z 1 ∂m) / 2 := fun S => by
    rw [integral_div, integral_sub h.intL.integrableOn h.intP.integrableOn]
  rw [setIntegral_sdiff (measurableSet_above Hb y') hi.integrableOn hsub, hq, hq]
  linarith

/-- Full levels `ya`, `yb` in given parts of the collars, with the flux 1 between them, at which `Q` holds. -/
theorem exists_levels (h : Core κ b s Hb m EP EL gP gL) (hκ : 0 < κ) (hH : 4 * κ ≤ Hb) {Q : ℝ → Prop} (hQ : ∀ᵐ y : ℝ, Q y) :
    ∃ ya yb : ℝ, 3 * κ / 4 < ya ∧ ya < κ ∧ Hb - κ < yb ∧ yb < Hb - 3 * κ / 4 ∧ Q yb ∧ volume (Ioo (0 : ℝ) 1 \ slice EP yb) = 0 ∧
      ∫ z in above Hb ya \ above Hb yb, (gL z 1 - gP z 1) / 2 ∂m = 1 := by
  obtain ⟨y, h1, h2, h3, h4⟩ := exists_full h.colL (u := 3 * κ / 4) (v := κ) (by linarith) le_rfl (by linarith) (by linarith) h.flux_one
  obtain ⟨y', h5, h6, h7, h8, h9⟩ := exists_full h.colP (u := Hb - κ) (v := Hb - 3 * κ / 4) le_rfl (by linarith) (by linarith) (by linarith) (h4.and hQ)
  exact ⟨y, y', h1, h2, h5, h6, h9, h7, h8 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) h3 h7⟩

/-- The mass between the two levels is at least `s`. -/
theorem le_mass [IsFiniteMeasure m] (h : Core κ b s Hb m EP EL gP gL) (hs : 0 < s) {ya yb : ℝ} (hf : ∫ z in above Hb ya \ above Hb yb, (gL z 1 - gP z 1) / 2 ∂m = 1) :
    s ≤ m.real (above Hb ya \ above Hb yb) := by
  have hT : MeasurableSet (above Hb ya \ above Hb yb) := (measurableSet_above Hb _).diff (measurableSet_above Hb _)
  have hi : Integrable (fun z => (gL z 1 - gP z 1) / 2) m := (h.intL.sub h.intP).div_const 2
  have h1 : ∫ z in above Hb ya \ above Hb yb, (gL z 1 - gP z 1) / 2 ∂m ≤ ∫ _z in above Hb ya \ above Hb yb, 1 / s ∂m :=
    setIntegral_mono_on_ae hi.integrableOn (integrableOn_const (measure_ne_top _ _)) hT (h.q_le.mono fun z hz hzT => hz hzT.1.1)
  rw [hf, setIntegral_const, smul_eq_mul, mul_one_div, le_div_iff₀ hs, one_mul] at h1
  exact h1

end Core

end Ve

open Ve in
/-- **The lower bound by vertical fluxes.** -/
theorem vertFloor : VertFloor := by
  intro κ b s Hb ι _ m _ E P L h hsb
  obtain ⟨gP, gL, hc⟩ := exists_core h hsb
  obtain ⟨y, y', _, _, _, _, _, _, hf⟩ := hc.exists_levels h.κ_pos h.height (Q := fun _ => True) (ae_of_all _ fun _ => trivial)
  exact (hc.le_mass h.s_pos hf).trans (measureReal_mono fun z hz => hz.1.1)

open Ve in
/-- **The case of equality.** -/
theorem vertStrip : VertStrip := by
  intro κ b s Hb ι _ m _ E P L h hsb hm
  have hκ := h.κ_pos
  have hs := h.s_pos
  have hb := h.b_pos
  have hH := h.height
  obtain ⟨gP, gL, hc⟩ := exists_core h hsb.le
  obtain ⟨cP, hP⟩ := hc.levP
  obtain ⟨ya, yb, hy1, hy2, hy3, hy4, hQ, hfull, hf⟩ := hc.exists_levels hκ hH hP
  set T : Set ℝ² := above Hb ya \ above Hb yb
  have hT : MeasurableSet T := (measurableSet_above Hb _).diff (measurableSet_above Hb _)
  have hTR : T ⊆ rect Hb := fun z hz => hz.1.1
  have h1 : s ≤ m.real T := hc.le_mass hs hf
  have h2 : m.real T ≤ m.real (rect Hb) := measureReal_mono hTR
  have hTs : m.real T = s := by linarith
  have hRs : m.real (rect Hb) = s := by linarith
  -- no mass off the part between the levels
  have h3 : m (rect Hb \ T) = 0 := by
    have h4 : m.real (rect Hb \ T) = 0 := by rw [measureReal_sdiff hTR hT, hTs, hRs, sub_self]
    exact (measureReal_eq_zero_iff).1 h4
  -- the density of `P`
  have hgP : ∀ᵐ z ∂m, z ∈ rect Hb → gP z 1 = -(1 / s) := by
    have hi : Integrable (fun z => (gL z 1 - gP z 1) / 2) m := (hc.intL.sub hc.intP).div_const 2
    have h4 : ∫ z in T, (1 / s - (gL z 1 - gP z 1) / 2) ∂m = 0 := by
      rw [integral_sub (integrable_const (1 / s)) hi.integrableOn, hf, setIntegral_const, smul_eq_mul, hTs, mul_one_div_cancel hs.ne', sub_self]
    have h5 : ∀ᵐ z ∂m.restrict T, 0 ≤ 1 / s - (gL z 1 - gP z 1) / 2 :=
      (ae_restrict_iff' hT).2 (hc.q_le.mono fun z hz hzT => sub_nonneg.2 (hz (hTR hzT)))
    have h6 := (integral_eq_zero_iff_of_nonneg_ae h5 ((integrable_const _).sub hi.integrableOn)).1 h4
    filter_upwards [(ae_restrict_iff' hT).1 h6, hc.q_eq hsb, measure_eq_zero_iff_ae_notMem.1 h3] with z a1 a2 a3 hz
    have hzT : z ∈ T := by_contra fun h7 => a3 ⟨hz, h7⟩
    have a4 := a1 hzT
    simp only [Pi.zero_apply] at a4
    exact a2 hz (by linarith)
  set n : ℝ → ℝ := fun y => m.real (above Hb y) with hn
  have hN : ∀ y, ∫ z in above Hb y, gP z 1 ∂m = -(n y / s) := fun y => by
    rw [setIntegral_congr_ae (g := fun _ => -(1 / s)) (measurableSet_above Hb y) (hgP.mono fun z hz hzy => hz hzy.1), setIntegral_const, smul_eq_mul]
    ring
  have hanti : ∀ {y y' : ℝ}, y ≤ y' → n y' ≤ n y := fun hyy => measureReal_mono fun z hz => ⟨hz.1, hyy.trans hz.2⟩
  have hn0 : ∀ y, 0 ≤ n y := fun y => measureReal_nonneg
  have hns : ∀ y, n y ≤ s := fun y => (measureReal_mono (show above Hb y ⊆ rect Hb from fun z hz => hz.1)).trans hRs.le
  have hnp : n yb = 0 := by
    have h4 : m (above Hb yb) = 0 := measure_mono_null (show above Hb yb ⊆ rect Hb \ T from fun z hz => ⟨hz.1, fun h5 => h5.2 hz⟩) h3
    rw [hn]
    simp only [measureReal_def, h4, ENNReal.toReal_zero]
  have hnm : n ya = s := by
    refine le_antisymm (hns _) (h1.trans (measureReal_mono sdiff_subset))
  have hcP : cP = 1 := by
    have h4 := hQ ⟨by linarith, by linarith⟩
    rw [slice_full (slice_sub hc.subP yb) hfull, hN, hnp, zero_div, neg_zero, add_zero] at h4
    exact h4.symm
  -- the two levels
  set S₁ : Set ℝ := {y | ya ≤ y ∧ n y = 0} with hS₁
  set S₂ : Set ℝ := {y | y ≤ yb ∧ n y = s} with hS₂
  have m1 : yb ∈ S₁ := ⟨by linarith, hnp⟩
  have m2 : ya ∈ S₂ := ⟨by linarith, hnm⟩
  have b1 : BddBelow S₁ := ⟨ya, fun y hy => hy.1⟩
  have b2 : BddAbove S₂ := ⟨yb, fun y hy => hy.1⟩
  have l1 : sInf S₁ ≤ yb := csInf_le b1 m1
  have l2 : ya ≤ sInf S₁ := le_csInf ⟨_, m1⟩ fun y hy => hy.1
  have l3 : ya ≤ sSup S₂ := le_csSup b2 m2
  have l4 : sSup S₂ ≤ sInf S₁ := by
    refine csSup_le ⟨_, m2⟩ fun y hy => le_csInf ⟨_, m1⟩ fun y' hy' => ?_
    by_contra h4
    have h5 := hanti (not_le.1 h4).le
    rw [hy.2, hy'.2] at h5
    linarith
  refine ⟨sSup S₂, sInf S₁, by linarith, l4, by linarith, ?_, ?_, ?_⟩
  · -- the levels between are filled in part
    have h4 : volume (Ioo (sSup S₂) (sInf S₁)) ≤ ENNReal.ofReal (1 / b * m.real (rect Hb)) := by
      refine (measure_mono_ae ?_).trans hc.mixP
      filter_upwards [hP] with y hy hyI
      have hyI2 : y ∈ Ioo 0 Hb := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
      have h5 := hy hyI2
      rw [hN, hcP] at h5
      have h6 : 0 < n y := lt_of_le_of_ne (hn0 y) fun h7 => absurd (csInf_le b1 (show y ∈ S₁ from ⟨by linarith [hyI.1], h7.symm⟩)) (not_le.2 hyI.2)
      have h8 : n y < s := lt_of_le_of_ne (hns y) fun h7 => absurd (le_csSup b2 (show y ∈ S₂ from ⟨by linarith [hyI.2], h7⟩)) (not_le.2 hyI.1)
      have h9 : 0 < n y / s := by positivity
      have h10 : n y / s < 1 := (div_lt_one hs).2 h8
      refine ⟨hyI2, fun h11 => ?_, fun h11 => ?_⟩
      · rw [measureReal_def, h11, ENNReal.toReal_zero] at h5
        linarith
      · rw [slice_full (slice_sub hc.subP y) h11] at h5
        linarith
    rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff (by positivity), hRs] at h4
    refine h4.trans (le_of_eq ?_)
    ring
  · -- below
    have h4 : band 0 (sSup S₂) ⊆ ⋃ k : ℕ, rect Hb \ above Hb (sSup S₂ - 1 / ((k : ℝ) + 1)) := fun z hz => by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < sSup S₂ - z 1 by linarith [hz.2.2.2])
      exact mem_iUnion.2 ⟨k, ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩, fun h5 => by linarith [h5.2]⟩
    refine measure_mono_null h4 (measure_iUnion_null fun k => ?_)
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨y', hy', hlt⟩ := exists_lt_of_lt_csSup ⟨_, m2⟩ (show sSup S₂ - 1 / ((k : ℝ) + 1) < sSup S₂ by linarith)
    have h5 : m.real (rect Hb \ above Hb y') = 0 := by
      rw [measureReal_sdiff (show above Hb y' ⊆ rect Hb from fun z hz => hz.1) (measurableSet_above Hb y'), hRs]
      exact sub_eq_zero.2 hy'.2.symm
    exact measure_mono_null (show rect Hb \ above Hb (sSup S₂ - 1 / ((k : ℝ) + 1)) ⊆ rect Hb \ above Hb y' from
      fun z hz => ⟨hz.1, fun h6 => hz.2 ⟨hz.1, hlt.le.trans h6.2⟩⟩) ((measureReal_eq_zero_iff).1 h5)
  · -- above
    have h4 : band (sInf S₁) Hb ⊆ ⋃ k : ℕ, above Hb (sInf S₁ + 1 / ((k : ℝ) + 1)) := fun z hz => by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < z 1 - sInf S₁ by linarith [hz.2.2.1])
      exact mem_iUnion.2 ⟨k, ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩, by linarith⟩
    refine measure_mono_null h4 (measure_iUnion_null fun k => ?_)
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨y', hy', hlt⟩ := exists_lt_of_csInf_lt ⟨_, m1⟩ (show sInf S₁ < sInf S₁ + 1 / ((k : ℝ) + 1) by linarith)
    exact measure_mono_null (show above Hb (sInf S₁ + 1 / ((k : ℝ) + 1)) ⊆ above Hb y' from fun z hz => ⟨hz.1, hlt.le.trans hz.2⟩)
      ((measureReal_eq_zero_iff).1 hy'.2)

end

end E99Hoop.Box
