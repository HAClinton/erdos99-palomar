module

public import E99Hoop.Box.BoxLimitMass
public import E99Hoop.Box.BoxLimitArea
public import E99Hoop.Interfaces.WallCosts

@[expose] public section

/-!
# The limit of good boxes, 4: the theorem (Lean push HBOX, helper A)

`boxLimits : BoxLimits` (9.5, setting, (a), (b)): a sequence of good boxes with lengths `→ ∞` and excess at most `Mℓ` has a subsequence with a limit `BoxLim`. The absolute
constant is `c₂ = min σ_a (1/200)`, `σ_a` from Theorem D5.

`Cl.volume_band`: the area of a band. `Cl.exists_class`: when the classes far from the directions `t n` have little area in a band, one class near `t n` nearly fills it.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Cl

/-- The area of a band. -/
theorem volume_band (y₁ y₂ : ℝ) : volume (band y₁ y₂) = ENNReal.ofReal (y₂ - y₁) := by
  have h1 := mp_coords.measure_preimage (isOpen_band y₁ y₂).measurableSet.nullMeasurableSet
  have h2 : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) ⁻¹' band y₁ y₂ = Set.Ioo 0 1 ×ˢ Set.Ioo y₁ y₂ := by
    ext p
    simp [band, and_assoc]
  rw [← h1, h2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  simp

/-- One class near the directions `t` nearly fills the band. -/
theorem exists_class {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {μ : Measure ℝ²} (K : Classes G R Y o μ) (hR : Tendsto R atTop atTop) {t : ℕ → ℝ}
    (hdich : ∀ i, Limit.Near R (K.dir i) t ∨ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop) {y₁ y₂ v : ℝ} (hG : band y₁ y₂ ⊆ G)
    (hv : 0 ≤ v) (hvy : v < y₂ - y₁)
    (hfar : volume {z | z ∈ band y₁ y₂ ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop} ≤ ENNReal.ofReal v) :
    ∃ P, Limit.Near R (K.dir P) t ∧ volume.real (band y₁ y₂ \ K.E P) ≤ v := by
  set S := {z | z ∈ band y₁ y₂ ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop}
  have hR0 : ∀ᶠ n in atTop, 0 ≤ R n := hR.eventually_ge_atTop 0
  obtain ⟨P, hP⟩ : ∃ P, Limit.Near R (K.dir P) t := by
    by_contra! hno
    have h1 : band y₁ y₂ ⊆ S ∪ (G \ ⋃ i, K.E i) := by
      intro z hz
      by_cases h : z ∈ ⋃ i, K.E i
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
        exact Or.inl ⟨hz, i, hi, (hdich i).resolve_left (hno i)⟩
      · exact Or.inr ⟨hG hz, h⟩
    have h2 := (measure_mono h1).trans (measure_union_le (μ := volume) _ _)
    rw [K.part.cover, add_zero, volume_band] at h2
    exact absurd ((ENNReal.ofReal_le_ofReal_iff hv).1 (h2.trans hfar)) (not_le.2 hvy)
  refine ⟨P, hP, ENNReal.toReal_le_of_le_ofReal hv ?_⟩
  have h1 : band y₁ y₂ \ K.E P ⊆ S ∪ (G \ ⋃ i, K.E i) := by
    rintro z ⟨hz, hzP⟩
    by_cases h : z ∈ ⋃ i, K.E i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      refine Or.inl ⟨hz, i, hi, (hdich i).resolve_left fun hn => ?_⟩
      have hne : i ≠ P := fun hiP => hzP (hiP ▸ hi)
      exact (hn.trans hR0 hP.symm).not_tendsto (K.far i P hne)
    · exact Or.inr ⟨hG hz, h⟩
  have h2 := (measure_mono h1).trans (measure_union_le (μ := volume) _ _)
  rw [K.part.cover, add_zero] at h2
  exact h2.trans hfar

/-- 0 and `π/6 + x` are not near each other modulo 60°. -/
theorem tiltDist_thirty {x : ℝ} (hx : |x| ≤ 1 / 100) : 1 / 2 ≤ tiltDist 0 (π / 6 + x) := by
  have h1 : tiltDist (π / 6) 0 = π / 6 := by
    have h := AddCircle.norm_half_period_eq (π / 3)
    rw [abs_of_pos (by positivity)] at h
    rw [tiltDist, sub_zero, show π / 6 = π / 3 / 2 by ring, h]
  have h2 := tiltDist_triangle (π / 6) (π / 6 + x) 0
  have h3 := tiltDist_le_abs (π / 6) (π / 6 + x)
  rw [sub_add_cancel_left, abs_neg] at h3
  rw [h1, tiltDist_comm (π / 6 + x) 0] at h2
  linarith [Real.pi_gt_d2]

end Cl

/-- **Sequences of good boxes have a limit** (9.5, setting, (a), (b)). -/
theorem boxLimits : BoxLimits := by
  obtain ⟨σa, hσa, harea⟩ := Cl.area_far
  refine ⟨min σa (1 / 200), lt_min hσa (by norm_num), ?_⟩
  intro κ b M η η₂ hκ hκ1 hb hM _ hη0 hη₂ Y tri a ℓ H x hsep hdel hone htop hx hgood hex
  have hB : Cl.Boxes κ b M η η₂ Y tri a ℓ H x := ⟨hsep, hdel, hone, htop, hx, hgood, hex⟩
  obtain ⟨φ, hφ, Hb, μ, hμ, hpre⟩ := Cl.exists_pre hB
  have hHb := hpre.Hb_mem
  have hne : (rect Hb).Nonempty := by
    refine ⟨!₂[1 / 2, Hb / 2], ?_⟩
    have h1 : 0 < Hb := by linarith [hHb.1]
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < Hb / 2 ∧ Hb / 2 < Hb
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  obtain ⟨ψ, hψ, ⟨K₀⟩⟩ := classesExist hne hpre.lim
  have hpre₁ := hpre.comp hψ
  -- each class is near 0 or leaves it, and the same for 30° + x
  have hcount := K₀.countable
  obtain ⟨χ, hχ, -, hdich⟩ := Limit.exists_extraction ((ℓ ∘ φ) ∘ ψ)
    (Sum.elim K₀.dir (Sum.elim (fun _ : Unit => fun _ => 0) fun _ : Unit => fun n => π / 6 + ((x ∘ φ) ∘ ψ) n))
  have hp := hpre₁.comp hχ
  let K := Cl.classesComp K₀ hχ
  have hpos := hp.boxes.pos
  have hv : 200 * π * (η₂ * κ ^ 2) ≤ κ / 16 := by
    have h1 : η₂ ≤ 1 / 200 := hη₂.trans (min_le_right _ _)
    have h2 : η₂ * κ ^ 2 ≤ 1 / 200 * (κ * (1 / 100)) := by
      rw [sq]
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hκ1 hκ.le) (by positivity) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 200 * π by positivity)
    have h4 := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hκ.le
    linarith
  have hV : ∀ {y₁ y₂ : ℝ} {α β : ℕ → ℝ}, Tendsto (fun n => α n / (((ℓ ∘ φ) ∘ ψ) ∘ χ) n) atTop (𝓝 y₁) →
      Tendsto (fun n => β n / (((ℓ ∘ φ) ∘ ψ) ∘ χ) n) atTop (𝓝 y₂) → ∀ y s, Metric.closedBall y s ⊆ band y₁ y₂ → ∀ᶠ n in atTop,
        disk ((((ℓ ∘ φ) ∘ ψ) ∘ χ) n) ((((a ∘ φ) ∘ ψ) ∘ χ) n) y s ⊆ boxPart ((((a ∘ φ) ∘ ψ) ∘ χ) n) 0 ((((ℓ ∘ φ) ∘ ψ) ∘ χ) n) (α n) (β n) := by
    intro y₁ y₂ α β hα hβ y s hys
    filter_upwards [Cl.compact_band (isCompact_closedBall y s) hys hα hβ] with n hn z hz
    exact (Cl.mem_boxPart (hpos n)).2 (hn ((mem_disk (hpos n)).1 hz))
  -- the upper collar
  obtain ⟨P, hP, haP⟩ := Cl.exists_class K hp.boxes.top (t := fun _ => 0) (fun i => hdich (Sum.inl i) (Sum.inr (Sum.inl ())))
    (y₁ := Hb - κ) (y₂ := Hb) (v := κ / 16) (fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2.1, hHb.1], hz.2.2.2⟩) (by positivity) (by linarith)
    ((harea K hp.boxes.top hp.boxes.sep (Cl.isOpen_band _ _) (hV hp.tendsto_top hp.height) (hη₂.trans (min_le_left _ _))
      fun n => (hp.boxes.good n).top).trans (ENNReal.ofReal_le_ofReal hv))
  -- the lower collar
  obtain ⟨L, hL, haL⟩ := Cl.exists_class K hp.boxes.top (t := fun n => π / 6 + (((x ∘ φ) ∘ ψ) ∘ χ) n) (fun i => hdich (Sum.inl i) (Sum.inr (Sum.inr ())))
    (y₁ := 0) (y₂ := κ) (v := κ / 16) (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2, hHb.1]⟩) (by positivity) (by linarith)
    ((harea K hp.boxes.top hp.boxes.sep (Cl.isOpen_band _ _) (hV (α := fun _ => 0) (by simp only [zero_div]; exact tendsto_const_nhds) hp.tendsto_low)
      (hη₂.trans (min_le_left _ _)) fun n => by
        obtain ⟨θ, oL, h1, h2⟩ := (hp.boxes.good n).bot
        rw [zero_add] at h1
        exact ⟨θ, oL, h1, h2⟩).trans (ENNReal.ofReal_le_ofReal hv))
  refine ⟨φ ∘ ψ ∘ χ, hφ.comp (hψ.comp hχ), Hb, μ, hμ, ⟨{
    lim := hp.lim
    K := K
    Hb_ge := hHb.1
    Hb_le := hHb.2
    height := hp.height
    weakBox := hp.weakBox
    mass := hp.mass hM
    supp := hp.supp
    P := P
    L := L
    ne := ?_
    dirP := hP
    dirL := hL
    areaP := haP
    areaL := haL
    massP := hp.massP hκ hb
    massL := hp.massL hκ hb }⟩⟩
  rintro rfl
  obtain ⟨C, hC⟩ := hP.symm.trans (hp.boxes.top.eventually_ge_atTop 0) hL
  obtain ⟨n, h1, h2⟩ := (hC.and (hp.boxes.top.eventually_gt_atTop (2 * |C|))).exists
  have h3 := mul_le_mul_of_nonneg_left (Cl.tiltDist_thirty (hp.boxes.xs n)) (hpos n).le
  have h4 := le_abs_self C
  linarith

end

end E99Hoop.Box
