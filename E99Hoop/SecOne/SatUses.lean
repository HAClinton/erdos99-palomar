module

public import E99Hoop.SecOne.Saturation
public import E99Hoop.SecOne.RhombiArea
public import E99Hoop.SecOne.Cross

@[expose] public section

/-!
# E99Hoop, Section 1: F1 in the forms its users need (Lean push HSECA)

* `sum_area_excess_le`, `card_flat_rhombi_le`, `sum_rhombusDefect_core_le`: (1.15) and (1.16) without the count of the core as a hypothesis.
* `inner_shares_le`: the shares of the sides whose scaled midpoint is within `1 - δ` of the centre add up to at most `innerW`.
* `card_inner_strips_le`: the oriented strips that start within `1 - δ` of the centre number at most `5 innerW + π/c`.
* `sum_test_le`: for a bounded test function g that moves by at most ω on each tent, the sum of g over the sides of F and the sum of the shares times g
  differ by at most `Σ_j |b_j - w_j| + innerW + 2ωq + π/c` (Lemma 1.17 (b), `ν = β`, without measures).
* `midline_injOn`: the midline of a strip has no double point (for two arcs of one strip, 1.6.3; referee sk296, point 2).
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT)

namespace E99Hoop.SecOne

/- ### (1.15), (1.16) -/

section Area

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n)
include h hn

/-- **(1.15):** the areas of the rhombi exceed √3/2 by at most 10 D in total. -/
theorem sum_area_excess_le :
    ∑ Q ∈ Erdos99.rhombi (core A), (rhombusArea Q - Real.sqrt 3 / 2) ≤ 10 * Metric.diam (A : Set ℝ²) :=
  sum_area_sub_le h (E99Hoop.SecOne.card_core_le h hn)

/-- **(1.16):** at most `40 D / η` rhombi are flat by η. -/
theorem card_flat_rhombi_le {η : ℝ} (hη : 0 < η) :
    (((Erdos99.rhombi (core A)).filter (IsFlat η)).card : ℝ) ≤ 40 / η * Metric.diam (A : Set ℝ²) :=
  card_flat_le h (E99Hoop.SecOne.card_core_le h hn) hη

theorem sum_rhombusDefect_core_le :
    ∑ Q ∈ Erdos99.rhombi (core A), Erdos99.rhombusDefect Q ≤ 10240 * Metric.diam (A : Set ℝ²) :=
  sum_defect_le h (E99Hoop.SecOne.card_core_le h hn)

end Area

/- ### The midline of a strip -/

/-- The midline of a strip has no double point. -/
theorem midline_injOn {X : Finset ℝ²} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X) (p : ℝ² × ℝ²) :
    Set.InjOn (midline (dart X p)) (Set.Icc 0 (hopLen X p : ℝ)) := by
  have hmono : StrictMonoOn (fun t => (inner ℝ (J (p.2 - p.1)) (midline (dart X p) t) : ℝ)) (Set.Icc 0 (hopLen X p : ℝ)) := by
    refine strictMonoOn_midline _ _ _ fun k hk => ?_
    have := cross_mids_lt hX htri (p := p) (Nat.lt_succ_self k) hk
    rw [inner_J_left]
    refine lt_of_le_of_lt ?_ this
    have h1 : (0 : ℝ) ≤ ((Nat.succ k : ℕ) : ℝ) - k := by
      push_cast
      linarith
    positivity
  intro s hs t ht he
  have he' : (inner ℝ (J (p.2 - p.1)) (midline (dart X p) s) : ℝ) = inner ℝ (J (p.2 - p.1)) (midline (dart X p) t) := by
    rw [show midline (dart X p) s = midline (dart X p) t from he]
  exact hmono.injOn hs ht he'

/- ### Shares and strip ends inside -/

section Uses

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

/-- The shares of the sides inside are at most `innerW`. -/
theorem inner_shares_le {δ : ℝ} (hT : TentFacts δ) (o : ℝ²) (R : ℝ) :
    ∑ X ∈ excCells A, ∑ _p ∈ (ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - δ), share X ≤ innerW A o R δ := by
  unfold innerW
  refine Finset.sum_le_sum fun X hX => ?_
  have hs := share_nonneg h (isCell_of_exc hX)
  calc ∑ p ∈ (ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - δ), share X
      = ∑ p ∈ (ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - δ), share X * coreTent δ (place o R p) := by
        refine Finset.sum_congr rfl fun _ hp => ?_
        rw [hT.core_one _ (Finset.mem_filter.1 hp).2, mul_one]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ => mul_nonneg hs (hT.coreTent_nonneg _)

/-- The share of a side of an exceptional cell is at least 1/5. -/
theorem fifth_le_share {X : Finset ℝ²} (hX : X ∈ excCells A) : 1 / 5 ≤ share X := by
  have hc := isCell_of_exc hX
  have h1 := card_le_five_wt h hc (Finset.mem_filter.1 hX).2
  have h2 : (0 : ℝ) < X.card := by exact_mod_cast (by have := hc.three_le; omega : 0 < X.card)
  have h3 : (X.card : ℝ) ≤ 5 * wt X := by exact_mod_cast h1
  unfold share
  rw [div_le_div_iff₀ (by norm_num) h2]
  linarith

variable (hn : 3 ≤ n)
include hn

/-- **Few strips start inside.** (Each strip is counted with both orientations, so this bounds the ends of strips inside.) -/
theorem card_inner_strips_le {δ κ c : ℝ} (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hκ : κ ≤ δ / 100)
    (hc0 : 0 < c) (hc : c ≤ δ / 100) {o : ℝ²} (hr : RimRound A o κ c) :
    (((strips A).filter (fun p => ‖place o (Metric.diam (A : Set ℝ²) / 2) p‖ ≤ 1 - δ)).card : ℝ) ≤
      5 * innerW A o (Metric.diam (A : Set ℝ²) / 2) δ + Real.pi / c := by
  set R := Metric.diam (A : Set ℝ²) / 2 with hR
  set I : ℝ² × ℝ² → Prop := fun p => ‖place o R p‖ ≤ 1 - δ with hI
  have hrev : Function.Injective revDart := fun p q hpq => by simpa using congrArg revDart hpq
  have hsub : ((strips A).filter I).image revDart ⊆
      ((edgesT A).filter (fun p => c * Metric.diam (A : Set ℝ²) < dist p.1 p.2)).image revDart ∪
        (excCells A).biUnion (fun X => (ccwSides X).filter I) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hqs, hqI⟩ := Finset.mem_filter.1 hq
    rcases strip_start_cases h hn (mem_strips.1 hqs) with h1 | ⟨X, hX, hs⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨mem_edgesT.2 h1, ?_⟩, rfl⟩)
      by_contra hle
      have h2 := le_place hD hδ hκ hc hr (mem_edgesT.2 h1) (not_lt.1 hle)
      have h3 : ‖place o R q‖ ≤ 1 - δ := hqI
      linarith
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨X, hX, Finset.mem_filter.2 ⟨mem_ccwSides.2 hs, ?_⟩⟩)
      show ‖place o R (revDart q)‖ ≤ 1 - δ
      rw [place_revDart]
      exact hqI
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ hrev, Finset.card_image_of_injective _ hrev] at h1
  have h2 : (((edgesT A).filter (fun p => c * Metric.diam (A : Set ℝ²) < dist p.1 p.2)).card : ℝ) ≤ Real.pi / c :=
    card_long_sides_le h hn hc0
  have h3 : ((((excCells A).biUnion (fun X => (ccwSides X).filter I)).card : ℕ) : ℝ) ≤ 5 * innerW A o R δ := by
    have h4 : (((excCells A).biUnion (fun X => (ccwSides X).filter I)).card : ℝ) ≤
        ∑ X ∈ excCells A, (((ccwSides X).filter I).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    refine h4.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inner_shares_le h hT o R) (by norm_num : (0 : ℝ) ≤ 5))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h5 := fifth_le_share h hX
    have h6 : (0 : ℝ) ≤ ((ccwSides X).filter I).card := Nat.cast_nonneg _
    nlinarith
  have h1' : (((strips A).filter I).card : ℝ) ≤
      ((edgesT A).filter (fun p => c * Metric.diam (A : Set ℝ²) < dist p.1 p.2)).card +
        ((excCells A).biUnion (fun X => (ccwSides X).filter I)).card := by exact_mod_cast h1
  linarith

/- ### Test functions -/

omit h hn in
/-- A weighted sum of values of g is nearly the sum over the places of `g (rimPt j)` times the weighted tent sums. -/
theorem sum_test_aux {ι : Type*} {δ ω : ℝ} (hT : TentFacts δ) (s : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i) (y : ι → ℝ²)
    (hy : ∀ i ∈ s, ‖y i‖ ≤ 1 + δ / 4) (g : ℝ² → ℝ) (hg : ∀ x, |g x| ≤ 1) (hω : 0 ≤ ω)
    (hgω : ∀ j, ∀ x, ‖x - rimPt δ j‖ < δ → |g x - g (rimPt δ j)| ≤ ω) :
    |∑ i ∈ s, v i * g (y i) - ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * ∑ i ∈ s, v i * tent δ j (y i)| ≤
      ∑ i ∈ s, v i * coreTent δ (y i) + ω * ∑ i ∈ s, v i := by
  have e1 : ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * ∑ i ∈ s, v i * tent δ j (y i) =
      ∑ i ∈ s, v i * ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * tent δ j (y i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hsum := hT.sum_eq (y i) (hy i hi)
  have e2 : v i * g (y i) - v i * ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * tent δ j (y i) =
      v i * (coreTent δ (y i) * g (y i) + ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j))) := by
    have e3 : g (y i) = coreTent δ (y i) * g (y i) + ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * g (y i) := by
      rw [← Finset.sum_mul, ← add_mul, hsum, one_mul]
    have e4 : ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j)) =
        ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * g (y i) - ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * tent δ j (y i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e4]
    linear_combination v i * e3
  have h1 : |∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j))| ≤ ω := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range (rimM δ), |tent δ j (y i) * (g (y i) - g (rimPt δ j))|
        ≤ ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * ω := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hT.tent_nonneg j _)]
          by_cases h0 : tent δ j (y i) = 0
          · rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hgω j _ (hT.supp j _ h0)) (hT.tent_nonneg j _)
      _ = (∑ j ∈ Finset.range (rimM δ), tent δ j (y i)) * ω := by rw [Finset.sum_mul]
      _ ≤ 1 * ω := mul_le_mul_of_nonneg_right (by linarith [hT.coreTent_nonneg (y i)]) hω
      _ = ω := one_mul _
  have h2 : |coreTent δ (y i) * g (y i)| ≤ coreTent δ (y i) := by
    rw [abs_mul, abs_of_nonneg (hT.coreTent_nonneg _)]
    exact mul_le_of_le_one_right (hT.coreTent_nonneg _) (hg _)
  rw [e2, abs_mul, abs_of_nonneg (hv i hi)]
  have h3 := (abs_add_le (coreTent δ (y i) * g (y i)) (∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j)))).trans
    (add_le_add h2 h1)
  calc v i * |coreTent δ (y i) * g (y i) + ∑ j ∈ Finset.range (rimM δ), tent δ j (y i) * (g (y i) - g (rimPt δ j))|
      ≤ v i * (coreTent δ (y i) + ω) := mul_le_mul_of_nonneg_left h3 (hv i hi)
    _ = v i * coreTent δ (y i) + ω * v i := by ring

/-- **Lemma 1.17 (b) for test functions:** the sides of F and the shares of the exceptional cells give a bounded slowly varying g nearly the same sum. -/
theorem sum_test_le {δ κ c ω : ℝ} (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set ℝ²)) (hδ : 0 < δ) (hκ : κ ≤ δ / 100)
    (hc0 : 0 < c) (hc : c ≤ δ / 100) {o : ℝ²} (hr : RimRound A o κ c) (g : ℝ² → ℝ) (hg : ∀ x, |g x| ≤ 1) (hω : 0 ≤ ω)
    (hgω : ∀ j, ∀ x, ‖x - rimPt δ j‖ < δ → |g x - g (rimPt δ j)| ≤ ω) :
    |∑ p ∈ edgesT A, g (place o (Metric.diam (A : Set ℝ²) / 2) p) -
        ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X * g (place o (Metric.diam (A : Set ℝ²) / 2) p)| ≤
      ∑ j ∈ Finset.range (rimM δ), |rimF A o (Metric.diam (A : Set ℝ²) / 2) δ j - rimW A o (Metric.diam (A : Set ℝ²) / 2) δ j| +
        innerW A o (Metric.diam (A : Set ℝ²) / 2) δ + 2 * ω * (edgesT A).card + Real.pi / c := by
  set R := Metric.diam (A : Set ℝ²) / 2 with hR
  have hplace : ∀ p : ℝ² × ℝ², p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4 :=
    fun p h1 h2 => place_le_core hD hκ hδ hr h1 h2
  -- the sides of F
  have f1 := sum_test_aux hT (edgesT A) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (place o R)
    (fun p hp => place_le_edgesT hD hκ hδ hr hp) g hg hω hgω
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at f1
  have f2 : ∑ p ∈ edgesT A, coreTent δ (place o R p) ≤ Real.pi / c := by
    have e1 : ∑ p ∈ edgesT A, coreTent δ (place o R p) + ∑ j ∈ Finset.range (rimM δ), rimF A o R δ j = (edgesT A).card := by
      unfold rimF
      rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun p hp => hT.sum_eq _ (place_le_edgesT hD hκ hδ hr hp)]
      simp
    have e2 := sum_rimF_ge h hn hT hD hδ hκ hc0 hc hr
    linarith
  -- the shares
  set S := (excCells A).sigma (fun X => ccwSides X) with hS
  have g1 := sum_test_aux hT S (fun x => share x.1)
    (fun x hx => share_nonneg h (isCell_of_exc (Finset.mem_sigma.1 hx).1)) (fun x => place o R x.2)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hx
      have hcell := isCell_of_exc h1
      have hs := mem_ccwSides.1 h2
      exact hplace _ (hcell.1 hs.1) (hcell.1 hs.2.1)) g hg hω hgω
  simp only [hS, Finset.sum_sigma] at g1
  have g2 : ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X ≤ (edgesT A).card := by
    have e1 := sum_rimW_add_innerW_le h hn hT hplace
    have e2 : ∑ j ∈ Finset.range (rimM δ), rimW A o R δ j + innerW A o R δ = ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X := by
      unfold rimW innerW
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X hX => ?_
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hcell := isCell_of_exc hX
      have hs := mem_ccwSides.1 hp
      rw [← Finset.mul_sum, ← mul_add, add_comm, hT.sum_eq _ (hplace _ (hcell.1 hs.1) (hcell.1 hs.2.1)), mul_one]
    linarith
  -- compare
  have k1 : |∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * rimF A o R δ j - ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * rimW A o R δ j| ≤
      ∑ j ∈ Finset.range (rimM δ), |rimF A o R δ j - rimW A o R δ j| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg _)
  have f1' : |∑ p ∈ edgesT A, g (place o R p) - ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * rimF A o R δ j| ≤
      ∑ p ∈ edgesT A, coreTent δ (place o R p) + ω * (edgesT A).card := f1
  have g1' : |∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X * g (place o R p) -
      ∑ j ∈ Finset.range (rimM δ), g (rimPt δ j) * rimW A o R δ j| ≤
      innerW A o R δ + ω * ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X := g1
  have g3 := mul_le_mul_of_nonneg_left g2 hω
  have a1 := abs_le.1 k1
  have a2 := abs_le.1 f1'
  have a3 := abs_le.1 g1'
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end Uses

end E99Hoop.SecOne
