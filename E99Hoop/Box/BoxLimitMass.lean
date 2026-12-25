module

public import E99Hoop.Box.BoxLimit

@[expose] public section

/-!
# The limit of good boxes, 2: the masses (Lean push HBOX, helper A)

From `Cl.Pre` (a weak limit `μ` of the scaled excess of good boxes): the total mass is at most `M` (`Pre.mass`), `μ` lives on the closed rectangle (`Pre.supp`), and the two
open collars have mass at most `κb/16` (`Pre.massP`, `Pre.massL`), by (G2) and lower semicontinuity on open sets, tested with continuous functions
(`Cl.measure_le_of_test`).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Cl

/-- A continuous function between a compact set and an open set. -/
theorem exists_test {S U : Set ℝ²} (hS : IsCompact S) (hU : IsOpen U) (h : S ⊆ U) : ∃ f : ℝ² → ℝ, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
    (∀ x ∈ S, f x = 1) ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨k, hk, hSk, hkU⟩ := exists_compact_between hS hU h
  obtain ⟨f, h1, h0, hc, h01⟩ := exists_continuous_one_zero_of_isCompact hS (isOpen_interior (s := k)).isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hSk)
  refine ⟨f, f.continuous, hc, (closure_minimal (fun x hx => ?_) hk.isClosed).trans hkU, fun x hx => h1 hx, fun x => h01 x⟩
  by_contra hcon
  exact hx (h0 fun hi => hcon (interior_subset hi))

/-- The mass of an open set is at most `c` when the integrals of its test functions are. -/
theorem measure_le_of_test {μ : Measure ℝ²} [IsFiniteMeasure μ] {U : Set ℝ²} (hU : IsOpen U) {c : ℝ}
    (h : ∀ f : ℝ² → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∫ x, f x ∂μ ≤ c) : μ U ≤ ENNReal.ofReal c := by
  by_contra hcon
  obtain ⟨S, hSU, hS, hlt⟩ := hU.exists_lt_isCompact (not_le.1 hcon)
  obtain ⟨f, hf, hfc, hfU, hf1, hf01⟩ := exists_test hS hU hSU
  refine absurd hlt (not_lt.2 ?_)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h f hf hfc hfU hf01))
  rw [← integral_indicator_one hS.measurableSet]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hS.measurableSet) (hf.integrable_of_hasCompactSupport hfc) fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, hf1 x hx]
    rfl
  · rw [Set.indicator_of_notMem hx]
    exact (hf01 x).1

/-- The weighted excess is at most the excess of a part, when the weights vanish off this part. -/
theorem exWith_le {𝒯 : Finset (Finset ℝ²)} {U V : Set ℝ²} {g : Finset ℝ² → ℝ} (hg : ∀ T, 0 ≤ g T ∧ g T ≤ 1)
    (hV : ∀ T ∈ 𝒯, centroid T ∈ U → g T ≠ 0 → centroid T ∈ V) (hex : ∀ T ∈ 𝒯, centroid T ∈ V → 0 ≤ exF T) : exWith 𝒯 U g ≤ exIn 𝒯 V := by
  classical
  rw [exWith, exIn, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  by_cases h1 : centroid T ∈ U
  · by_cases h2 : g T = 0
    · rw [if_pos h1, h2, mul_zero]
      split_ifs with h3
      · exact hex T hT h3
      · exact le_rfl
    · have h3 := hV T hT h1 h2
      rw [if_pos h1, if_pos h3]
      exact mul_le_of_le_one_right (hex T hT h3) (hg T).2
  · rw [if_neg h1]
    split_ifs with h3
    · exact hex T hT h3
    · exact le_rfl

namespace Pre

variable {κ b M η η₂ Hb : ℝ} {Y : ℕ → Finset ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {a : ℕ → ℝ²} {ℓ H x : ℕ → ℝ} {μ : Measure ℝ²}

/-- The total mass. -/
theorem mass [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) (hM : 0 ≤ M) : μ.real Set.univ ≤ M := by
  refine ENNReal.toReal_le_of_le_ofReal hM (measure_le_of_test isOpen_univ fun f hf hfc _ hf01 => ?_)
  refine le_of_tendsto' (h.weakBox f hf hfc) fun n => ?_
  rw [inv_mul_le_iff₀ (h.boxes.pos n), mul_comm]
  exact (exWith_le (fun T => hf01 _) (fun T _ h1 _ => h1) fun T hT h1 => (h.boxes.adm hT h1).exF_nonneg).trans (h.boxes.ex n)

/-- The mass of an open band whose triangles, for large `n`, have excess at most `cℓ`. -/
theorem mass_band [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) {y₁ y₂ c : ℝ} (hc : 0 ≤ c) {α β : ℕ → ℝ}
    (hα : Tendsto (fun n => α n / ℓ n) atTop (𝓝 y₁)) (hβ : Tendsto (fun n => β n / ℓ n) atTop (𝓝 y₂)) (hα0 : ∀ n, 0 ≤ α n) (hβH : ∀ n, β n ≤ H n)
    (hex : ∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) (α n) (β n)) ≤ c * ℓ n) : μ.real (band y₁ y₂) ≤ c := by
  refine ENNReal.toReal_le_of_le_ofReal hc (measure_le_of_test (isOpen_band _ _) fun f hf hfc hfU hf01 => ?_)
  refine le_of_tendsto (h.weakBox f hf hfc) ?_
  filter_upwards [compact_band hfc hfU hα hβ] with n hn
  rw [inv_mul_le_iff₀ (h.boxes.pos n), mul_comm]
  refine (exWith_le (fun T => hf01 _) (fun T _ _ h2 => ?_) fun T hT h1 => ?_).trans (hex n)
  · exact (mem_boxPart (h.boxes.pos n)).2 (hn (subset_tsupport f h2))
  · exact (h.boxes.adm hT ⟨h1.1, h1.2.1, (hα0 n).trans h1.2.2.1, h1.2.2.2.trans_le (hβH n)⟩).exF_nonneg

theorem tendsto_top (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : Tendsto (fun n => (H n - κ * ℓ n) / ℓ n) atTop (𝓝 (Hb - κ)) :=
  (h.height.sub_const κ).congr fun n => by rw [sub_div, mul_div_cancel_right₀ _ (h.boxes.pos n).ne']

theorem tendsto_low (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : Tendsto (fun n => κ * ℓ n / ℓ n) atTop (𝓝 κ) :=
  tendsto_const_nhds.congr fun n => by rw [mul_div_cancel_right₀ _ (h.boxes.pos n).ne']

theorem kappa_le (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) (hκ : 0 < κ) (n : ℕ) : κ * ℓ n ≤ H n := by
  have h1 := (h.boxes.good n).low
  have h2 := mul_pos hκ (h.boxes.pos n)
  linarith

/-- (b), the upper collar. -/
theorem massP [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) (hκ : 0 < κ) (hb : 0 < b) : μ.real (band (Hb - κ) Hb) ≤ κ * b / 16 :=
  h.mass_band (by positivity) h.tendsto_top h.height (fun n => sub_nonneg.2 (h.kappa_le hκ n)) (fun _ => le_rfl) fun n => (h.boxes.good n).exTop

/-- (b), the lower collar. -/
theorem massL [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) (hκ : 0 < κ) (hb : 0 < b) : μ.real (band 0 κ) ≤ κ * b / 16 :=
  h.mass_band (α := fun _ => 0) (by positivity) (by simp only [zero_div]; exact tendsto_const_nhds) h.tendsto_low (fun _ => le_rfl) (h.kappa_le hκ)
    fun n => (h.boxes.good n).exBot

/-- The limit measure lives on the closed rectangle. -/
theorem supp [IsFiniteMeasure μ] (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : μ {z | ¬ (0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ Hb)} = 0 := by
  have hcl : IsClosed {z : ℝ² | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ Hb} :=
    (isClosed_le continuous_const (continuous_coord 0)).inter ((isClosed_le (continuous_coord 0) continuous_const).inter
      ((isClosed_le continuous_const (continuous_coord 1)).inter (isClosed_le (continuous_coord 1) continuous_const)))
  have hcl' : IsClosed {z : ℝ² | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1} :=
    (isClosed_le continuous_const (continuous_coord 0)).inter ((isClosed_le (continuous_coord 0) continuous_const).inter
      (isClosed_le continuous_const (continuous_coord 1)))
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
  refine measure_le_of_test hcl.isOpen_compl fun f hf hfc hfU _ => ?_
  refine le_of_tendsto (h.weakBox f hf hfc) ?_
  have h1 := compact_gap (IsCompact.inter_right hfc hcl') (continuous_coord 1) (c := Hb)
    (fun w hw => lt_of_not_ge fun hcon => hfU hw.1 ⟨hw.2.1, hw.2.2.1, hw.2.2.2, hcon⟩) h.height
  filter_upwards [h1] with n hn
  refine le_of_eq (mul_eq_zero_of_right _ ?_)
  classical
  rw [exWith]
  refine Finset.sum_eq_zero fun T hT => ?_
  have h2 := (mem_boxPart (h.boxes.pos n)).1 (Finset.mem_filter.1 hT).2
  rw [zero_div] at h2
  by_cases h3 : f ((ℓ n)⁻¹ • (centroid T - a n)) = 0
  · rw [h3, mul_zero]
  · exact absurd (hn _ ⟨subset_tsupport f h3, h2.1, h2.2.1.le, h2.2.2.1⟩) (not_lt.2 h2.2.2.2.le)

end Pre

end Cl

end

end E99Hoop.Box
