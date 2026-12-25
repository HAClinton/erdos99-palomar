module

public import E99Hoop.Box.Classes
public import E99Hoop.Limit.Weak

@[expose] public section

/-!
# The limit of good boxes, 1: heights and weak convergence (Lean push HBOX, helper A)

`Cl.Boxes`: the hypotheses of `BoxLimits` on a sequence of good boxes. `Cl.Pre`: the same with a limit of the heights and a weak limit `μ` of the scaled excess of the
triangles with centroid in the box. `Cl.exists_pre`: a subsequence of `Boxes` satisfies `Pre` (push HLIM's `Limit.exists_weak_limit`, used on the picture scaled by `1/200`).
`Cl.Pre.lim`: then `Lim (rect Hb)` holds.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Cl

/-- The scaled box `[0, 1) × [α, β)`. -/
def inBox (α β : ℝ) : Set ℝ² := {w | 0 ≤ w 0 ∧ w 0 < 1 ∧ α ≤ w 1 ∧ w 1 < β}

theorem mem_boxPart {a z : ℝ²} {ℓ y₁ y₂ : ℝ} (hℓ : 0 < ℓ) : z ∈ boxPart a 0 ℓ y₁ y₂ ↔ ℓ⁻¹ • (z - a) ∈ inBox (y₁ / ℓ) (y₂ / ℓ) := by
  have h0 : (inner ℝ (z - a) (e 0) : ℝ) = (z - a) 0 := by simp [inner_eq]
  have h1 : (inner ℝ (z - a) (e (0 + π / 2)) : ℝ) = (z - a) 1 := by simp [inner_eq]
  have h2 : ∀ i, (ℓ⁻¹ • (z - a)) i = (z - a) i / ℓ := fun i => by
    rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  simp only [boxPart, inBox, Set.mem_ofPred_eq, h0, h1, h2]
  rw [le_div_iff₀ hℓ, zero_mul, div_lt_one hℓ, div_le_div_iff_of_pos_right hℓ, div_lt_div_iff_of_pos_right hℓ]

theorem continuous_coord (i : Fin 2) : Continuous fun w : ℝ² => w i := by fun_prop

/-- On a compact set a continuous function that stays above `c` stays above every sequence that tends to `c`. -/
theorem compact_gap {S : Set ℝ²} (hS : IsCompact S) {g : ℝ² → ℝ} (hg : Continuous g) {c : ℝ} (h : ∀ w ∈ S, c < g w) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 c)) : ∀ᶠ n in atTop, ∀ w ∈ S, β n < g w := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ _ h => h.elim
  obtain ⟨w₀, h₀, hmin⟩ := hS.exists_isMinOn hne hg.continuousOn
  filter_upwards [hβ.eventually_lt_const (h w₀ h₀)] with n hn w hw
  exact hn.trans_le (hmin hw)

/-- A compact part of an open band lies in the scaled boxes whose levels tend to those of the band. -/
theorem compact_band {S : Set ℝ²} (hS : IsCompact S) {y₁ y₂ : ℝ} (h : S ⊆ band y₁ y₂) {α β : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 y₁))
    (hβ : Tendsto β atTop (𝓝 y₂)) : ∀ᶠ n in atTop, S ⊆ inBox (α n) (β n) := by
  filter_upwards [compact_gap hS (continuous_coord 1) (fun w hw => (h hw).2.2.1) hα,
    compact_gap hS (continuous_coord 1).neg (fun w hw => neg_lt_neg (h hw).2.2.2) hβ.neg] with n h1 h2 w hw
  exact ⟨(h hw).1.le, (h hw).2.1, (h1 w hw).le, neg_lt_neg_iff.1 (h2 w hw)⟩

theorem isOpen_band (y₁ y₂ : ℝ) : IsOpen (band y₁ y₂) :=
  (isOpen_lt continuous_const (continuous_coord 0)).inter ((isOpen_lt (continuous_coord 0) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_coord 1)).inter (isOpen_lt (continuous_coord 1) continuous_const)))

/-- The hypotheses of `BoxLimits` on the sequence. -/
structure Boxes (κ b M η η₂ : ℝ) (Y : ℕ → Finset ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (a : ℕ → ℝ²) (ℓ H x : ℕ → ℝ) : Prop where
  sep : ∀ n, Sep (Y n : Set ℝ²)
  del : ∀ n, IsDelaunay (Y n) (tri n)
  one : ∀ n, 1 ≤ ℓ n
  top : Tendsto ℓ atTop atTop
  xs : ∀ n, |x n| ≤ 1 / 100
  good : ∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)
  ex : ∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) ≤ M * ℓ n

/-- The same with a limit height and a weak limit. -/
structure Pre (κ b M η η₂ Hb : ℝ) (Y : ℕ → Finset ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (a : ℕ → ℝ²) (ℓ H x : ℕ → ℝ) (μ : Measure ℝ²) : Prop where
  boxes : Boxes κ b M η η₂ Y tri a ℓ H x
  height : Tendsto (fun n => H n / ℓ n) atTop (𝓝 Hb)
  weakBox : ∀ f : ℝ² → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (ℓ n)⁻¹ * exWith (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) fun T => f ((ℓ n)⁻¹ • (centroid T - a n))) atTop (𝓝 (∫ z, f z ∂μ))

section

variable {κ b M η η₂ Hb : ℝ} {Y : ℕ → Finset ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {a : ℕ → ℝ²} {ℓ H x : ℕ → ℝ} {μ : Measure ℝ²}

theorem Boxes.comp (h : Boxes κ b M η η₂ Y tri a ℓ H x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Boxes κ b M η η₂ (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) :=
  ⟨fun n => h.sep (φ n), fun n => h.del (φ n), fun n => h.one (φ n), h.top.comp hφ.tendsto_atTop, fun n => h.xs (φ n), fun n => h.good (φ n), fun n => h.ex (φ n)⟩

theorem Pre.comp (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Pre κ b M η η₂ Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ :=
  ⟨h.boxes.comp hφ, h.height.comp hφ.tendsto_atTop, fun f h1 h2 => (h.weakBox f h1 h2).comp hφ.tendsto_atTop⟩

theorem Boxes.pos (h : Boxes κ b M η η₂ Y tri a ℓ H x) (n : ℕ) : 0 < ℓ n := one_pos.trans_le (h.one n)

/-- A triangle with centroid in the box is admissible. -/
theorem Boxes.adm (h : Boxes κ b M η η₂ Y tri a ℓ H x) {n : ℕ} {T : Finset ℝ²} (hT : T ∈ tri n) (hc : centroid T ∈ boxPart (a n) 0 (ℓ n) 0 (H n)) :
    AdmissibleF T :=
  (h.good n).clean.1 T hT ⟨_, Price.centroid_mem_hull ((h.del n).triple T hT).2.1, Metric.self_subset_cthickening _ hc⟩

theorem Boxes.height_mem (h : Boxes κ b M η η₂ Y tri a ℓ H x) (n : ℕ) : H n / ℓ n ∈ Set.Icc (4 * κ) 200 :=
  ⟨(le_div_iff₀ (h.pos n)).2 (h.good n).low, (div_le_iff₀ (h.pos n)).2 (h.good n).high⟩

/-- **A subsequence with a limit height and a weak limit.** -/
theorem exists_pre (h : Boxes κ b M η η₂ Y tri a ℓ H x) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Hb : ℝ) (μ : Measure ℝ²), IsFiniteMeasure μ ∧
    Pre κ b M η η₂ Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ := by
  classical
  obtain ⟨Hb, -, φ, hφ, hH⟩ := isCompact_Icc.tendsto_subseq h.height_mem
  have h' := h.comp hφ
  obtain ⟨ψ, hψ, ν, hν, hlim⟩ := Limit.exists_weak_limit (fun n => ((tri ∘ φ) n).filter fun T => centroid T ∈ boxPart ((a ∘ φ) n) 0 ((ℓ ∘ φ) n) 0 ((H ∘ φ) n))
    (fun n T => ((ℓ ∘ φ) n)⁻¹ * exF T) (fun n T => (200 : ℝ)⁻¹ • ((ℓ ∘ φ) n)⁻¹ • (centroid T - (a ∘ φ) n)) (K := M)
    (fun n T hT => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
      exact mul_nonneg (inv_pos.2 (h'.pos n)).le (h'.adm h1 h2).exF_nonneg)
    (fun n => by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (h'.pos n), mul_comm]
      exact h'.ex n)
    (Eventually.of_forall fun n T hT => by
      obtain ⟨-, h2⟩ := Finset.mem_filter.1 hT
      rw [mem_boxPart (h'.pos n)] at h2
      obtain ⟨h3, h4, h5, h6⟩ := h2
      have h7 := (h'.height_mem n).2
      rw [zero_div] at h5
      set w := ((ℓ ∘ φ) n)⁻¹ • (centroid T - (a ∘ φ) n)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), inv_mul_le_iff₀ (by norm_num)]
      have h8 : ‖w‖ ^ 2 ≤ 600 ^ 2 := by
        rw [norm_sq_eq]
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg w) (by norm_num) two_ne_zero).1 (h8.trans (by norm_num)))
  have hc : Continuous fun z : ℝ² => (200 : ℝ) • z := continuous_const_smul _
  refine ⟨φ ∘ ψ, hφ.comp hψ, Hb, ν.map fun z => (200 : ℝ) • z, inferInstance, h.comp (hφ.comp hψ), hH.comp hψ.tendsto_atTop, fun f hf hfc => ?_⟩
  rw [integral_map hc.aemeasurable hf.aestronglyMeasurable]
  refine (hlim (fun z => f ((200 : ℝ) • z)) (hf.comp hc) (hfc.comp_smul (by norm_num))).congr fun n => ?_
  rw [exWith, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Function.comp_apply, mul_assoc]
  rw [smul_inv_smul₀ (by norm_num : (200 : ℝ) ≠ 0)]

theorem Pre.Hb_mem (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : Hb ∈ Set.Icc (4 * κ) 200 :=
  isClosed_Icc.mem_of_tendsto h.height (Eventually.of_forall h.boxes.height_mem)

/-- **The setting of Section 2.1** on the open rectangle. -/
theorem Pre.lim (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : Lim (rect Hb) ℓ Y a tri μ where
  isOpen := isOpen_band 0 Hb
  sep := h.boxes.sep
  del := h.boxes.del
  top := h.boxes.top
  clean := fun y s _ hG => by
    filter_upwards [compact_band (α := fun n => 0 / ℓ n) (isCompact_closedBall y s) (show _ ⊆ band 0 Hb from hG)
      (by simp only [zero_div]; exact tendsto_const_nhds) h.height] with n hn
    refine cleanOn_mono (h.boxes.good n).clean (Set.Subset.trans (fun z hz => ?_) (Metric.self_subset_cthickening _))
    exact (mem_boxPart (h.boxes.pos n)).2 (hn ((mem_disk (h.boxes.pos n)).1 hz))
  weak := fun f hf hfc hfG => by
    classical
    refine (h.weakBox f hf hfc).congr' ?_
    filter_upwards [compact_band (α := fun n => 0 / ℓ n) hfc (show _ ⊆ band 0 Hb from hfG)
      (by simp only [zero_div]; exact tendsto_const_nhds) h.height] with n hn
    congr 1
    rw [exWith]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hT' => ?_
    have h1 : (ℓ n)⁻¹ • (centroid T - a n) ∉ tsupport f := fun hcon =>
      hT' (Finset.mem_filter.2 ⟨hT, (mem_boxPart (h.boxes.pos n)).2 (hn hcon)⟩)
    rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]

end

end Cl

end

end E99Hoop.Box
