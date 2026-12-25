module

public import E99Hoop.ShortRun.StripFrame
public import E99Hoop.Interfaces.WallCosts

@[expose] public section

/-!
# The price of a boundary in a rectangle, 3: columns without the set (Lean push HRIM, helper B)

`St.level_cost`: `P` is `E` or its complement, and `P` fills the open rectangle up to area `a`. If over a set of positive length the columns of the rectangle are (up to length 0)
without `P`, then almost every level meets the complement of `P`, all levels but a length `a / width` meet `P`, and by the second half of `ColumnVar` the mass of the rectangle is at
least `b (height - a / width)`.

Used: `mp_coords` (`Interfaces/WallCosts.lean`), Mathlib's product measures.
Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry
open Real MeasureTheory Filter

namespace E99Hoop.ShortRun

noncomputable section

namespace St

/-- The set in coordinates. -/
def co (P : Set ℝ²) : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) ⁻¹' P

theorem mem_co {P : Set ℝ²} {t y : ℝ} : (t, y) ∈ co P ↔ (!₂[t, y] : ℝ²) ∈ P := Iff.rfl

theorem measurableSet_co {P : Set ℝ²} (hP : MeasurableSet P) : MeasurableSet (co P) := mp_coords.measurable hP

theorem volume_co {P : Set ℝ²} (hP : MeasurableSet P) : volume (co P) = volume P := mp_coords.measure_preimage hP.nullMeasurableSet

/-- The length of the part of a column in `P` is a measurable function. -/
theorem measurable_col {P : Set ℝ²} (hP : MeasurableSet P) (y₁ y₂ : ℝ) : Measurable fun t : ℝ => volume {y ∈ Set.Ioo y₁ y₂ | (!₂[t, y] : ℝ²) ∈ P} := by
  have h : MeasurableSet (co P ∩ Set.univ ×ˢ Set.Ioo y₁ y₂) := (measurableSet_co hP).inter (MeasurableSet.univ.prod measurableSet_Ioo)
  have h1 := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h
  have h2 : (fun t : ℝ => volume {y ∈ Set.Ioo y₁ y₂ | (!₂[t, y] : ℝ²) ∈ P}) = fun t : ℝ => volume (Prod.mk t ⁻¹' (co P ∩ Set.univ ×ˢ Set.Ioo y₁ y₂)) := by
    funext t
    congr 1
    ext y
    exact ⟨fun h => ⟨h.2, Set.mem_univ _, h.1⟩, fun h => ⟨h.2.2, h.1⟩⟩
  rw [h2]
  exact h1

/-- The same for levels. -/
theorem measurable_lev {P : Set ℝ²} (hP : MeasurableSet P) (t₁ t₂ : ℝ) : Measurable fun y : ℝ => volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : ℝ²) ∈ P} := by
  have h : MeasurableSet (co P ∩ Set.Ioo t₁ t₂ ×ˢ Set.univ) := (measurableSet_co hP).inter (measurableSet_Ioo.prod MeasurableSet.univ)
  have h1 := measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) h
  have h2 : (fun y : ℝ => volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : ℝ²) ∈ P}) =
      fun y : ℝ => volume ((fun t : ℝ => (t, y)) ⁻¹' (co P ∩ Set.Ioo t₁ t₂ ×ˢ Set.univ)) := by
    funext y
    congr 1
    ext t
    exact ⟨fun h => ⟨h.2, h.1, Set.mem_univ _⟩, fun h => ⟨h.2.1, h.1⟩⟩
  rw [h2]
  exact h1

/-- **Columns without `P` make all the levels pay.** -/
theorem level_cost (hCV : ColumnVar) {b : ℝ} (hb : 0 < b) {μ : Measure ℝ²} (hμ : IsFiniteMeasure μ) {E P : Set ℝ²} (hE : MeasurableSet E) (hP : P = E ∨ P = Eᶜ)
    {t₁ t₂ y₁ y₂ a : ℝ} (ht : t₁ < t₂) (hy : y₁ < y₂) (hflux : FluxLe b (box t₁ t₂ y₁ y₂) μ E) (ha : 0 ≤ a)
    (harea : volume (box t₁ t₂ y₁ y₂ \ P) ≤ ENNReal.ofReal a) {T' : Set ℝ} (hT' : MeasurableSet T') (hT's : T' ⊆ Set.Ioo t₁ t₂) (hT'0 : volume T' ≠ 0)
    (hcol : ∀ t ∈ T', volume {y ∈ Set.Ioo y₁ y₂ | (!₂[t, y] : ℝ²) ∈ P} = 0) : b * ((y₂ - y₁) - a / (t₂ - t₁)) ≤ μ.real (box t₁ t₂ y₁ y₂) := by
  have hPm : MeasurableSet P := by
    rcases hP with rfl | rfl
    exacts [hE, hE.compl]
  have hw : 0 < t₂ - t₁ := sub_pos.2 ht
  set f : ℝ → ENNReal := fun y => volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : ℝ²) ∈ P} with hf
  have hfm : Measurable f := measurable_lev hPm t₁ t₂
  set L : Set ℝ := Set.Ioo y₁ y₂ ∩ f ⁻¹' {0} with hL
  have hLm : MeasurableSet L := measurableSet_Ioo.inter (hfm (measurableSet_singleton 0))
  set T : Set ℝ := Set.Ioo y₁ y₂ \ L with hT
  have hTm : MeasurableSet T := measurableSet_Ioo.diff hLm
  -- the levels without `P` are few
  have hLs : L ⊆ Set.Ioo y₁ y₂ := Set.inter_subset_left
  have hLfin : volume L ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hLs)
  have hnull : volume ((Set.Ioo t₁ t₂ ×ˢ L) ∩ co P) = 0 := by
    have hm : MeasurableSet ((Set.Ioo t₁ t₂ ×ˢ L) ∩ co P) := (measurableSet_Ioo.prod hLm).inter (measurableSet_co hPm)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)]
    refine Eventually.of_forall fun y => ?_
    by_cases hyL : y ∈ L
    · exact measure_mono_null (fun t ht => by exact ⟨ht.1.1, ht.2⟩) (show f y = 0 from hyL.2)
    · exact measure_mono_null (t := ∅) (fun t ht => hyL ht.1.2) measure_empty
  have h1 : ENNReal.ofReal (t₂ - t₁) * volume L ≤ ENNReal.ofReal a := by
    have hbm : MeasurableSet (box t₁ t₂ y₁ y₂ \ P) := (isOpen_box _ _ _ _).measurableSet.diff hPm
    refine le_trans ?_ harea
    rw [← volume_co hbm, ← Real.volume_Ioo, ← Measure.prod_prod, ← Measure.volume_eq_prod]
    refine (measure_mono (t := ((Set.Ioo t₁ t₂ ×ˢ L) ∩ co P) ∪ co (box t₁ t₂ y₁ y₂ \ P)) ?_).trans ((measure_union_le _ _).trans (by rw [hnull, zero_add]))
    rintro ⟨t, y⟩ ⟨h1, h2⟩
    by_cases h3 : (t, y) ∈ co P
    · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inr ⟨⟨h1, hLs h2⟩, h3⟩
  have h2 : (t₂ - t₁) * volume.real L ≤ a := by
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le, ENNReal.toReal_ofReal ha] at h3
  -- almost every level meets the complement
  have h3 : ∀ᵐ y, volume {t | t ∈ T' ∧ y ∈ Set.Ioo y₁ y₂ ∧ (!₂[t, y] : ℝ²) ∈ P} = 0 := by
    have hm : MeasurableSet ((T' ×ˢ Set.Ioo y₁ y₂) ∩ co P) := (hT'.prod measurableSet_Ioo).inter (measurableSet_co hPm)
    have h4 : volume ((T' ×ˢ Set.Ioo y₁ y₂) ∩ co P) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)]
      refine Eventually.of_forall fun t => ?_
      by_cases htT : t ∈ T'
      · exact measure_mono_null (fun y hy => by exact ⟨hy.1.2, hy.2⟩) (hcol t htT)
      · exact measure_mono_null (t := ∅) (fun y hy => htT hy.1.1) measure_empty
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)] at h4
    filter_upwards [h4] with y hy
    exact measure_mono_null (fun t ht => by exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩) hy
  have h4 : ∀ᵐ y, y ∈ T → volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : ℝ²) ∈ P} ≠ 0 ∧ volume {t ∈ Set.Ioo t₁ t₂ | (!₂[t, y] : ℝ²) ∉ P} ≠ 0 := by
    filter_upwards [h3] with y hy1 hyT
    refine ⟨fun h => hyT.2 ⟨hyT.1, h⟩, fun h => hT'0 ?_⟩
    refine measure_mono_null (fun t ht => ?_) (measure_union_null hy1 h)
    by_cases h5 : (!₂[t, y] : ℝ²) ∈ P
    · exact Or.inl ⟨ht, hyT.1, h5⟩
    · exact Or.inr ⟨hT's ht, h5⟩
  have h5 := (hCV b μ E t₁ t₂ y₁ y₂ hb hμ hE ht hy hflux).2 T hTm (fun y hy => hy.1) (by
    filter_upwards [h4] with y h6 hyT
    obtain ⟨h7, h8⟩ := h6 hyT
    rcases hP with rfl | rfl
    · exact ⟨h7, h8⟩
    · simp only [Set.mem_compl_iff, not_not] at h7 h8
      exact ⟨h8, h7⟩)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hb.le) h5
  have h6 : volume.real L ≤ a / (t₂ - t₁) := (le_div_iff₀' hw).2 h2
  have h7 : volume.real (Set.Ioo y₁ y₂) ≤ volume.real L + volume.real T := by
    refine (measureReal_mono (fun y hy => ?_) (measure_union_ne_top hLfin
      (ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono (show T ⊆ Set.Ioo y₁ y₂ from fun y hy => hy.1))))).trans (measureReal_union_le L T)
    by_cases h : y ∈ L
    exacts [Or.inl h, Or.inr ⟨hy, h⟩]
  rw [Real.volume_real_Ioo_of_le hy.le] at h7
  linarith

end St

end

end E99Hoop.ShortRun
