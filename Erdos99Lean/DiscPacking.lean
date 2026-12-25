module

public import Erdos99Lean.DiscBudget

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3, push 9: WALLS2's exact constant in `WALLS2:Z7` (ii), for every radius

Workspace file `data/erdos-99/lean/Erdos99Lean/DiscPacking.lean` (stage 3, ninth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

No Factory theorem is used here beyond those `DiscBudget.lean`'s header lists (this file uses `DiscBudget.lean`'s
`IsPinned.disc_faces_sharp` and `card_discEdges_add_four_le`, not the Factory's packing count). The disc count is
proved here from Mathlib's Haar measure (`MeasureTheory.Measure.addHaar_ball`): the open discs of radius `1/2` around
the points of a 1-separated set are disjoint. Uses from the Factory (definitions only, vendored unchanged in
`data/erdos-99/lean/vendor/factory/`, Apache-2.0): `EstablishedExternalResults.bdryEdges`, `Erdos99.toC`,
`Erdos99.cVerts`, `Erdos99.cUnitEdges`.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z7` (ii), WALLS2's own last inequality `Σ(len − 4) ≤ 32ρ + 96 + 72/ρ`, for every `ρ > 0` (push 9's
  `DiscBudget.lean` had it for `ρ ≥ 7` only, with the Factory's packing constant).

## Theorems, in plain words

* `card_le_of_separated_ball`: **a 1-separated finite set inside the open disc `B(c, R)` has at most `(2R + 1)²`
  points** (the discs of radius `1/2` around its points are disjoint and lie in `B(c, R + 1/2)`; compare areas).
* `card_coreDisc_le_sq`: `|C ∩ B(x, r)| ≤ (2r + 1)²` for `r ≥ 0` (1-separated `A`).
* `card_discEdges_le_sq`: `E_ρ(x) ≤ 2(2ρ + 3)² − 4` for `ρ ≥ 0` (1-separated, no unit triangle).
* `IsPinned.disc_faces_le_exact`: `Σ_{Y ∈ 𝓨} (ℓ(Y) − 4) ≤ 32ρ + 90 + 56/ρ` for every `ρ > 0`, under the hypotheses of
  `IsPinned.disc_faces` (a little sharper than WALLS2's constant: WALLS2 drops the `− 4` and the `− 6`).
* `IsPinned.disc_faces_le_walls2_all`, `IsNormalForm.disc_faces_le_walls2_all`,
  `IsMinimalOptimum.disc_faces_le_walls2_all`: **WALLS2's `Σ_{Y ∈ 𝓨} (ℓ(Y) − 4) ≤ 32ρ + 96 + 72/ρ`, for every
  `ρ > 0`.**

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- **Disc packing.** A 1-separated finite set inside the open disc `B(c, R)` (`R ≥ 0`) has at most
`(2R + 1)²` points. -/
theorem card_le_of_separated_ball {X : Finset ℝ²}
    (hX : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) (c : ℝ²) (R : ℝ) (hR : 0 ≤ R)
    (hin : ∀ p ∈ X, dist p c < R) :
    (X.card : ℝ) ≤ (2 * R + 1) ^ 2 := by
  have hdisj : (X : Set ℝ²).PairwiseDisjoint (fun p => Metric.ball p (1 / 2 : ℝ)) := by
    intro p hp q hq hpq
    have h1 := hX p (Finset.mem_coe.1 hp) q (Finset.mem_coe.1 hq) hpq
    exact Metric.ball_disjoint_ball (by linarith)
  have hsub : (⋃ p ∈ X, Metric.ball p (1 / 2 : ℝ)) ⊆ Metric.ball c (R + 1 / 2) := by
    refine Set.iUnion₂_subset fun p hp => Metric.ball_subset_ball' ?_
    have := hin p hp
    linarith
  have hmeas := MeasureTheory.measure_biUnion_finset (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ²))
    hdisj (fun p _ => measurableSet_ball)
  have hle := MeasureTheory.measure_mono (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ²)) hsub
  rw [hmeas] at hle
  have hball : ∀ (x : ℝ²) (r : ℝ), 0 ≤ r →
      (MeasureTheory.volume : MeasureTheory.Measure ℝ²) (Metric.ball x r) =
        ENNReal.ofReal (r ^ 2) * (MeasureTheory.volume : MeasureTheory.Measure ℝ²) (Metric.ball 0 1) := by
    intro x r hr
    rw [MeasureTheory.Measure.addHaar_ball (MeasureTheory.volume : MeasureTheory.Measure ℝ²) x hr,
      finrank_euclideanSpace_fin]
  rw [Finset.sum_congr rfl (fun p _ => hball p (1 / 2) (by norm_num)), Finset.sum_const, nsmul_eq_mul,
    hball c (R + 1 / 2) (by linarith), ← mul_assoc] at hle
  have hm0 : (MeasureTheory.volume : MeasureTheory.Measure ℝ²) (Metric.ball 0 1) ≠ 0 :=
    (Metric.measure_ball_pos (MeasureTheory.volume : MeasureTheory.Measure ℝ²) (0 : ℝ²) one_pos).ne'
  have hmt : (MeasureTheory.volume : MeasureTheory.Measure ℝ²) (Metric.ball 0 1) ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  have h2 := (ENNReal.mul_le_mul_iff_left hm0 hmt).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  nlinarith

/-- `|C ∩ B(x, r)| ≤ (2r + 1)²` for `r ≥ 0`. -/
theorem card_coreDisc_le_sq {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (x : ℝ²) (r : ℝ) (hr : 0 ≤ r) :
    ((coreDisc A x r).card : ℝ) ≤ (2 * r + 1) ^ 2 := by
  have hsub : coreDisc A x r ⊆ A := fun v hv => core_subset A ((mem_coreDisc A x r v).1 hv).1
  exact card_le_of_separated_ball (fun p hp q hq hpq => hsep p (hsub hp) q (hsub hq) hpq) x r hr
    (fun p hp => ((mem_coreDisc A x r p).1 hp).2)

/-- `E_ρ(x) ≤ 2(2ρ + 3)² − 4` for `ρ ≥ 0`. -/
theorem card_discEdges_le_sq {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((discEdges A x ρ).card : ℝ) ≤ 2 * (2 * ρ + 3) ^ 2 - 4 := by
  rcases le_or_gt 2 (discEdges A x ρ).card with h2 | h2
  · have hE := card_discEdges_add_four_le hsep htf x ρ h2
    have hE' : ((discEdges A x ρ).card : ℝ) + 4 ≤ 2 * ((coreDisc A x (ρ + 1)).card : ℝ) := by
      exact_mod_cast hE
    have hN := card_coreDisc_le_sq hsep x (ρ + 1) (by linarith)
    nlinarith
  · have h1 : (discEdges A x ρ).card ≤ 1 := by omega
    have hE : ((discEdges A x ρ).card : ℝ) ≤ 1 := by exact_mod_cast h1
    nlinarith [sq_nonneg ρ]

/-- **`WALLS2:Z7` (ii), every `ρ > 0`:** `Σ_{Y ∈ 𝓨} (ℓ(Y) − 4) ≤ 32ρ + 90 + 56/ρ`. -/
theorem IsPinned.disc_faces_le_exact {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 90 + 56 / ρ := by
  have hpos : 0 < 32 * ρ + 90 + 56 / ρ := by positivity
  rcases 𝓨.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    exact hpos.le
  have h := hA.disc_faces_sharp hsep htf x ρ hρ hT 𝓨 h𝓨 hne
  have hE := card_discEdges_le_sq hsep htf x ρ hρ.le
  have e : 32 * ρ + 90 + 56 / ρ = (32 * ρ ^ 2 + 90 * ρ + 56) / ρ := by
    field_simp
  rw [e, le_div_iff₀ hρ]
  nlinarith

/-- **`WALLS2:Z7` (ii) with WALLS2's exact constant, every `ρ > 0`:**
`Σ_{Y ∈ 𝓨} (ℓ(Y) − 4) ≤ 32ρ + 96 + 72/ρ`. -/
theorem IsPinned.disc_faces_le_walls2_all {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ := by
  have h := hA.disc_faces_le_exact hsep htf x ρ hρ hT 𝓨 h𝓨
  have h16 : 56 / ρ ≤ 72 / ρ := div_le_div_of_nonneg_right (by norm_num) hρ.le
  linarith

theorem IsNormalForm.disc_faces_le_walls2_all {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ :=
  hA.isPinned.disc_faces_le_walls2_all hsep htf x ρ hρ hT 𝓨 h𝓨

theorem IsMinimalOptimum.disc_faces_le_walls2_all {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (x : ℝ²) (ρ : ℝ) (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ :=
  h.isNormalForm.disc_faces_le_walls2_all h.isOptimal.sep h.triangleFree x ρ hρ hT 𝓨 h𝓨

end Erdos99Lean
