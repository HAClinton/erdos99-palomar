module

public import E99Hoop.Dens.Rim

@[expose] public section

/-! # P4 and P5 together: the count with a rim term, for any rim

`φ` may be nonzero on the rim. For each class the flux of `φ V i` out of `E i` less its rim term `∫_{K i} φ ⟨V i, n⟩ dσ`,
`K i = {g i = n}`, is `∫ φ ⟨V i, g i⟩ dm`; the sum over `i` is bounded as in P4. `rim_count` takes a bound `q` for each meeting pair (the table
of 6.6), `rim_count_abs` the common bound `κ / b`.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

universe u

variable {ι : Type u} {G G' : Set Pl} {m σ : Measure Pl} {E : ι → Set Pl} {n : Pl → Pl} {C₁ : ℝ} {g : ι → Pl → Pl}

/-- The rim term of the class `i`. -/
noncomputable def rimTerm (σ : Measure Pl) (n : Pl → Pl) (g : ι → Pl → Pl) (φ : Pl → ℝ) (V : ι → Pl → Pl) (i : ι) : ℝ :=
  ∫ z in {z | g i z = n z}, φ z * inner ℝ (V i z) (n z) ∂σ

/-- The flux of one class with its rim term. -/
lemma flux_sub_rim (hg : RimStructure G G' m σ n E C₁ g) {V : ι → Pl → Pl} (hV : ∀ i, ContDiff ℝ 1 (V i)) {φ : Pl → ℝ}
    (hφ : IsTest G' φ) (i : ι) :
    ∫ z, φ z * inner ℝ (V i z) (g i z) ∂(m.restrict G) = (∫ z in E i, divg (fun z => φ z • V i z) z) - rimTerm σ n g φ V i := by
  have h := hg.flux i (fun z => φ z • V i z) (hφ.smooth.smul (hV i)) hφ.compact.smul_right
    ((tsupport_smul_subset_left φ (V i)).trans hφ.supp)
  simp only [real_inner_smul_left] at h
  rw [rimTerm, h]
  ring

/-- **P5 with P4**, a bound for each meeting pair. -/
theorem rim_count [Countable ι] [IsFiniteMeasure m] (hG : MeasurableSet G) (hg : RimStructure G G' m σ n E C₁ g)
    {V : ι → Pl → Pl} (hV : ∀ i, ContDiff ℝ 1 (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ x ∈ G, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : IsTest G' φ) (h0 : ∀ x, 0 ≤ φ x) {q : ℝ} (hq : 0 ≤ q)
    (hVq : ∀ᵐ x ∂(m.restrict G), ∀ i j, PairAt (m.restrict G) E g x i j → inner ℝ (V i x - V j x) (g i x) ≤ q) :
    ∃ S, HasSum (fun i => (∫ z in E i, divg (fun z => φ z • V i z) z) - rimTerm σ n g φ V i) S ∧ S ≤ q * ∫ x in G, φ x ∂m := by
  obtain ⟨S, h1, h2⟩ := count_density hg.meas (ae_add_measure_iff.1 hg.bound).1 hg.pair (fun i => (hV i).continuous) hΛ0
    (fun i => by filter_upwards [ae_restrict_mem hG] with x hx using hΛ i x hx) (hφ.integrable _) h0 hq hVq
  exact ⟨S, h1.congr_fun fun i => (flux_sub_rim hg hV hφ i).symm, h2⟩

/-- **P5 with P4**, the common bound; both signs. -/
theorem rim_count_abs [Countable ι] [IsFiniteMeasure m] (hG : MeasurableSet G) (hg : RimStructure G G' m σ n E C₁ g)
    {V : ι → Pl → Pl} (hV : ∀ i, ContDiff ℝ 1 (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ x ∈ G, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : IsTest G' φ) (h0 : ∀ x, 0 ≤ φ x) {κ b : ℝ} (hκ : 0 ≤ κ) (hb0 : 0 < b)
    (hVκ : ∀ i j, ∀ x ∈ G, ‖V i x - V j x‖ ≤ κ) (hgb : ∀ᵐ x ∂(m.restrict G), ∀ i, ‖g i x‖ ≤ 1 / b) :
    ∃ S, HasSum (fun i => (∫ z in E i, divg (fun z => φ z • V i z) z) - rimTerm σ n g φ V i) S ∧ |S| ≤ κ / b * ∫ x in G, φ x ∂m := by
  obtain ⟨S, h1, h2⟩ := count_density_abs hg.meas (ae_add_measure_iff.1 hg.bound).1 hg.pair (fun i => (hV i).continuous) hΛ0
    (fun i => by filter_upwards [ae_restrict_mem hG] with x hx using hΛ i x hx) (hφ.integrable _) h0 hκ hb0
    (by filter_upwards [ae_restrict_mem hG] with x hx i j using hVκ i j x hx) hgb
  exact ⟨S, h1.congr_fun fun i => (flux_sub_rim hg hV hφ i).symm, h2⟩

end E99Hoop.Dens
