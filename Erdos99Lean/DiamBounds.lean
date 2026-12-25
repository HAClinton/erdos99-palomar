module

public import Erdos99Lean.CaseH
public import Erdos99Lean.CertK47
public import Erdos99Lean.MinWidth

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC3: the diameter theorem `P:Theorem 11`, both halves

Workspace file `data/erdos-99/lean/Erdos99Lean/DiamBounds.lean` (Lean push LC3, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit and prior art

* **The sharp upper bound `D(n) ≤ √(2√3·n/π)` is prior art, twice.** The Factory's log E-13
  (`factory-ahmet-demirbas/erdos99-reduction`, OUTSIDE, not vendored; their `UpperBound.lean`, after N. Stewart's
  `minDiam_sq_le`) proves the stronger `D(n)² ≤ (2√3/π)(n − 1)` with the same averaging route (Blichfeldt and van der
  Corput's averaging over translates of the triangular lattice); rathmango's `minDiam_le_thue` (`HullDefectScaling.lean`,
  line 103, Lean v4.36.0, not held here) states the bound. Neither file's code was read or copied: the proof below is
  ours, from the main session's suggested route (LC3's brief, item 1), with Mathlib's lattice and fundamental-domain
  library (`ZSpan.isAddFundamentalDomain'`, `ZSpan.fundamentalDomain_ae_parallelepiped`,
  `MeasureTheory.IsAddFundamentalDomain.lintegral_eq_tsum'`, `MeasureTheory.lintegral_tsum`,
  `MeasureTheory.Measure.addHaar_parallelepiped`, `EuclideanSpace.volume_ball_fin_two`). The statement is classical
  (Thue's packing; `P:Theorem 11`'s note: probably known, Bondarenko, Hardin and Saff 2014).
* From the Factory Droid chain (commit `6ac62e9`, Apache-2.0, vendored unchanged in `data/erdos-99/lean/vendor/factory/`;
  their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0): N. Stewart's density bound
  `E99.DensityBound.card_le_density_mul_sq` (a 1-separated set has at most `π/(2√3)·(diam + 2)²` points: the lower half)
  and the rescaling step `E99.ContactMinimal.minimizer_of_sep_of_diam_le` (a 1-separated set with as many points as an
  optimal set and no larger diameter has the same diameter). Neither is stated with Core01's redefined
  `Erdos99.IsOptimal`, and neither is a trap declaration (T53).
* Our own: `CertK47.lean`'s lattice points `latPt` and `one_le_dist_latPt` (the pilot), LC1's `CaseH.lean`
  (`DiamUpper`, `isCaseH_of_lexMin_seq`, `caseH_of_not_G3oLex`, never edited).

## Rows proposed (the registry holds the reviewed verdict)

* `P:Theorem 11` (`|D(n) − √(2√3·n/π)| ≤ 2/√3`): PARTLY. The upper half in the sharp form `D(n) ≤ √(2√3·n/π)`
  (`IsOptimal.diam_le_sharp`), so LC1's `DiamUpper` holds (`diamUpper`); the lower half with the constant 2,
  `D(n) ≥ √(2√3·n/π) − 2` (`IsOptimal.sqrt_sub_two_le_diam`), so `|D(n) − √(2√3·n/π)| ≤ 2`
  (`IsOptimal.abs_diam_sub_le_two`) and `D(n)/√(2√3·n/π) → 1` (`tendsto_diam_div_sqrt`). Missing: the row's lower
  constant `2/√3`, which needs the truncated Voronoi cells of area at least `√3/2` (Lean push LC8's).
* `KCOUNT:K0.1` (with LC1's `CaseH.lean`): LC1's composition with `DiamUpper` discharged, seven named hypotheses
  instead of eight (`isCaseH_of_lexMin_seq_P11`, `caseH_of_not_G3oLex_P11`).

## Words

`ℝ²` is formal-conjectures' `EuclideanSpace ℝ (Fin 2)`; `D = diam A`; `s(n) = √(2√3·n/π)`.

* `hexVec`: the two vectors `(1, 0)` and `(1/2, √3/2)`; `hexBasis`: the basis of the plane they form; the lattice
  `Λ = span_ℤ {hexVec 0, hexVec 1}` (Mathlib's `Submodule.span ℤ (Set.range hexBasis)`), whose points are the
  points `latPt (a, b) = (a + b/2, b√3/2)` of `CertK47.lean`; its fundamental domain is Mathlib's
  `ZSpan.fundamentalDomain hexBasis`, of area `√3/2`.

Exists: the translate `x` and the `n + 1` lattice points of `exists_translate_card`: the conclusion (averaging).
Exists: the separated set in the disc (`exists_separated_in_ball`) and of small diameter (`exists_separated_diam_le`):
the conclusions. Exists: optimal sets of every size are not needed: every statement about `D(n)` here is a statement
about every optimal `n`-set (`IsOptimal n A`), as `DiamUpper` is.

Named hypotheses (`lean/WORKING_RULES.md` rule 14): none in the diameter theorems. The two compositions carry LC1's
other seven named hypotheses unchanged (`Z4aCount`, `Z5Rim`, `K5Outer`, `RattlersPerFace`, `Isoperimetric`,
`BarbierBound`, `PerimeterMono`; their rows in `CaseH.lean`'s header).

## Theorems, in plain words

* `hexVec_zero_apply_zero`, `hexVec_zero_apply_one`, `hexVec_one_apply_zero`, `hexVec_one_apply_one`: the coordinates
  of the two vectors.
* `hexVec_linearIndependent`: the two vectors are linearly independent.
* `coe_hexBasis`: the basis is the two vectors.
* `exists_latPt_of_mem`: every point of `Λ` is a lattice point `latPt (a, b)`.
* `one_le_dist_of_mem_hexLat`: two different points of `Λ` are at least 1 apart.
* `volume_hexFD`: the fundamental domain of `Λ` has area `√3/2`.
* `exists_translate_card`: **averaging** (Blichfeldt, van der Corput): for any basis `b` of the plane, a measurable set
  `s` of area greater than `n` times the area of `b`'s fundamental domain holds `n + 1` points `g + x` of one translate
  `Λ_b + x` of `b`'s lattice.
* `exists_separated_in_ball`: if `n·√3/2 < π r²` (`r ≥ 0`), the open disc of radius `r` about any point holds `n + 1`
  points pairwise at least 1 apart.
* `exists_separated_diam_le`: for `n ≥ 1` there are `n` points pairwise at least 1 apart with diameter at most `s(n)`.
* `IsOptimal.diam_le_of_separated`: an optimal `n`-set has diameter at most that of any `n` points pairwise at least 1
  apart.
* `IsOptimal.diam_le_sharp`: **`P:Theorem 11`, the upper half, sharp form:** every optimal `n`-set has `D ≤ s(n)`.
* `diamUpper`: **LC1's `DiamUpper` holds:** every optimal `n`-set has `D ≤ s(n) + 2/√3`.
* `IsOptimal.sqrt_sub_two_le_diam`: **the lower half, constant 2:** every optimal `n`-set has `D ≥ s(n) − 2`.
* `IsOptimal.abs_diam_sub_le_two`: **`P:Theorem 11` with the constant 2:** `|D − s(n)| ≤ 2`.
* `tendsto_diam_div_sqrt`: for optimal sets `A_k` of sizes `n_k → ∞`, `D(A_k)/s(n_k) → 1`.
* `isCaseH_of_lexMin_seq_P11`: **`KCOUNT:K0.1` as a composition, seven named hypotheses:** LC1's
  `isCaseH_of_lexMin_seq` with `DiamUpper` discharged.
* `caseH_of_not_G3oLex_P11`: LC1's `caseH_of_not_G3oLex` with `DiamUpper` discharged.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### The hexagonal lattice -/

/-- The two vectors `(1, 0)` and `(1/2, √3/2)`. -/
noncomputable def hexVec : Fin 2 → ℝ² := ![!₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]]

theorem hexVec_zero_apply_zero : hexVec 0 0 = 1 := rfl

theorem hexVec_zero_apply_one : hexVec 0 1 = 0 := rfl

theorem hexVec_one_apply_zero : hexVec 1 0 = 1 / 2 := rfl

theorem hexVec_one_apply_one : hexVec 1 1 = Real.sqrt 3 / 2 := rfl

theorem hexVec_linearIndependent : LinearIndependent ℝ hexVec := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hx : hexVec 0 ≠ 0 := by
    intro h
    have h1 := congrArg (fun p : ℝ² => p 0) h
    simp only [hexVec_zero_apply_zero, PiLp.zero_apply] at h1
    exact one_ne_zero h1
  have e : hexVec = ![hexVec 0, hexVec 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [e, LinearIndependent.pair_iff' hx]
  intro a h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [PiLp.smul_apply, smul_eq_mul, hexVec_zero_apply_one, hexVec_one_apply_one, mul_zero] at h1
  linarith

/-- The basis of the plane formed by `(1, 0)` and `(1/2, √3/2)`. -/
noncomputable def hexBasis : Module.Basis (Fin 2) ℝ ℝ² :=
  basisOfLinearIndependentOfCardEqFinrank hexVec_linearIndependent (by simp)

theorem coe_hexBasis : ⇑hexBasis = hexVec :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- Every point of the lattice `Λ` is a lattice point `latPt (a, b) = (a + b/2, b√3/2)`. -/
theorem exists_latPt_of_mem {g : ℝ²} (hg : g ∈ Submodule.span ℤ (Set.range hexBasis)) :
    ∃ p : ℤ × ℤ, latPt p = g := by
  rw [coe_hexBasis, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c, hc⟩ := hg
  refine ⟨(c 0, c 1), ?_⟩
  rw [← hc, Fin.sum_univ_two, ← Int.cast_smul_eq_zsmul ℝ (c 0), ← Int.cast_smul_eq_zsmul ℝ (c 1),
    Erdos99.plane_ext_iff]
  simp only [latPt_apply_zero, latPt_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    hexVec_zero_apply_zero, hexVec_zero_apply_one, hexVec_one_apply_zero, hexVec_one_apply_one]
  constructor <;> ring

/-- Two different points of `Λ` are at least 1 apart. -/
theorem one_le_dist_of_mem_hexLat {g g' : ℝ²} (hg : g ∈ Submodule.span ℤ (Set.range hexBasis))
    (hg' : g' ∈ Submodule.span ℤ (Set.range hexBasis)) (hne : g ≠ g') : 1 ≤ dist g g' := by
  obtain ⟨p, rfl⟩ := exists_latPt_of_mem hg
  obtain ⟨q, rfl⟩ := exists_latPt_of_mem hg'
  exact one_le_dist_latPt p q (fun h => hne (by rw [h]))

/-- The fundamental domain of `Λ` has area `√3/2`. -/
theorem volume_hexFD :
    MeasureTheory.volume (ZSpan.fundamentalDomain hexBasis) = ENNReal.ofReal (Real.sqrt 3 / 2) := by
  rw [MeasureTheory.measure_congr
      (ZSpan.fundamentalDomain_ae_parallelepiped hexBasis MeasureTheory.volume),
    ← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume, MeasureTheory.Measure.addHaar_parallelepiped,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    coe_hexBasis, hexVec_zero_apply_zero, hexVec_zero_apply_one, hexVec_one_apply_zero, hexVec_one_apply_one]
  congr 1
  have h3 : 0 < Real.sqrt 3 := by positivity
  rw [abs_of_pos (by linarith)]
  ring

/- ### Averaging over translates -/

/-- **Averaging** (Blichfeldt, van der Corput). For a basis `b` of the plane with lattice `Λ_b` and fundamental domain
`F`, a measurable set `s` with `n · area(F) < area(s)` holds `n + 1` points `g + x`, `g ∈ Λ_b`, of one translate. -/
theorem exists_translate_card (b : Module.Basis (Fin 2) ℝ ℝ²) {s : Set ℝ²} (hs : MeasurableSet s) (n : ℕ)
    (h : (n : ENNReal) * MeasureTheory.volume (ZSpan.fundamentalDomain b) < MeasureTheory.volume s) :
    ∃ x : ℝ², ∃ T : Finset ℝ², T.card = n + 1 ∧ (∀ g ∈ T, g ∈ Submodule.span ℤ (Set.range b)) ∧
      ∀ g ∈ T, g + x ∈ s := by
  by_contra hcon
  push Not at hcon
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hF : MeasureTheory.IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)).toAddSubgroup
      (ZSpan.fundamentalDomain b) MeasureTheory.volume :=
    ZSpan.isAddFundamentalDomain' b MeasureTheory.volume
  let f : (Submodule.span ℤ (Set.range b)).toAddSubgroup → ℝ² → ENNReal :=
    fun g x => s.indicator 1 (-g +ᵥ x)
  have hfm : ∀ g, Measurable (f g) := fun g =>
    (measurable_one.indicator hs).comp (measurable_const_vadd (-g))
  have hpt : ∀ x : ℝ², ∑' g, f g x ≤ (n : ENNReal) := by
    intro x
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun U => ?_
    have hsum : ∑ g ∈ U, f g x = ((U.filter
        (fun g : (Submodule.span ℤ (Set.range b)).toAddSubgroup => -g +ᵥ x ∈ s)).card : ENNReal) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [f, Set.indicator_apply, Pi.one_apply]
    rw [hsum, Nat.cast_le]
    by_contra hlt
    push Not at hlt
    obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    obtain ⟨g', hg'T, hg's⟩ := hcon x (V.image fun g => (((-g : (Submodule.span ℤ (Set.range b)).toAddSubgroup)) : ℝ²))
      (by
        rw [Finset.card_image_of_injective _ (fun a c hac => neg_injective (Subtype.val_injective hac)), hVcard])
      (fun g' hg' => by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hg'
        exact (-g).2)
    obtain ⟨g, hgV, rfl⟩ := Finset.mem_image.1 hg'T
    have hgs := (Finset.mem_filter.1 (hVsub hgV)).2
    exact hg's hgs
  have h1 : MeasureTheory.volume s = ∑' g, ∫⁻ x in ZSpan.fundamentalDomain b, f g x := by
    rw [← MeasureTheory.lintegral_indicator_one hs]
    exact hF.lintegral_eq_tsum' _
  have h2 : ∑' g, ∫⁻ x in ZSpan.fundamentalDomain b, f g x =
      ∫⁻ x in ZSpan.fundamentalDomain b, ∑' g, f g x :=
    (MeasureTheory.lintegral_tsum fun g => (hfm g).aemeasurable).symm
  have h3 : ∫⁻ x in ZSpan.fundamentalDomain b, ∑' g, f g x ≤
      ∫⁻ _ in ZSpan.fundamentalDomain b, (n : ENNReal) :=
    MeasureTheory.lintegral_mono hpt
  rw [MeasureTheory.setLIntegral_const] at h3
  rw [h1, h2] at h
  exact lt_irrefl _ (lt_of_lt_of_le h h3)

/-- If `n·√3/2 < π r²` (`r ≥ 0`), the open disc of radius `r` about `c` holds `n + 1` points pairwise at least 1
apart. -/
theorem exists_separated_in_ball (c : ℝ²) {r : ℝ} (hr : 0 ≤ r) (n : ℕ)
    (h : (n : ℝ) * (Real.sqrt 3 / 2) < Real.pi * r ^ 2) :
    ∃ P : Finset ℝ², P.card = n + 1 ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ dist p q) ∧ ∀ p ∈ P, dist p c < r := by
  have hq : 0 < r ^ 2 * Real.pi := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) * (Real.sqrt 3 / 2) := by positivity
    have e : r ^ 2 * Real.pi = Real.pi * r ^ 2 := mul_comm _ _
    linarith
  have hvol : (n : ENNReal) * MeasureTheory.volume (ZSpan.fundamentalDomain hexBasis) <
      MeasureTheory.volume (Metric.ball c r) := by
    rw [volume_hexFD, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_lt_ofReal_iff hq]
    linarith
  obtain ⟨x, T, hT, hTL, hTs⟩ := exists_translate_card hexBasis Metric.isOpen_ball.measurableSet n hvol
  refine ⟨T.image (· + x), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective x), hT]
  · intro p hp q hq hpq
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hq
    rw [dist_add_right]
    exact one_le_dist_of_mem_hexLat (hTL g hg) (hTL g' hg') (fun e => hpq (by rw [e]))
  · intro p hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    exact Metric.mem_ball.1 (hTs g hg)

/-- For `n ≥ 1` there are `n` points pairwise at least 1 apart with diameter at most `√(2√3·n/π)`. -/
theorem exists_separated_diam_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      Metric.diam (B : Set ℝ²) ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set r := Real.sqrt (Real.sqrt 3 * n / (2 * Real.pi)) with hr_def
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = Real.sqrt 3 * n / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hlt : ((n - 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2) < Real.pi * r ^ 2 := by
    rw [hr2, Nat.cast_sub hn, Nat.cast_one]
    field_simp
    nlinarith
  obtain ⟨P, hP, hsep, hball⟩ := exists_separated_in_ball 0 hr (n - 1) hlt
  have h2r : 2 * r = Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * r)]
    congr 1
    rw [mul_pow, hr2]
    field_simp
  refine ⟨P, by rw [hP]; omega, hsep, ?_⟩
  rw [← h2r]
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  intro p hp q hq
  have h1 := hball p hp
  have h2 := hball q hq
  have := dist_triangle_right p q 0
  linarith

/- ### The diameter theorem -/

/-- An optimal `n`-set has diameter at most that of any `n` points pairwise at least 1 apart. -/
theorem IsOptimal.diam_le_of_separated {n : ℕ} {A B : Finset ℝ²} (hA : IsOptimal n A) (hB : B.card = n)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) :
    Metric.diam (A : Set ℝ²) ≤ Metric.diam (B : Set ℝ²) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hcard, hmd, hmin⟩ := hA
  subst hcard
  have h := (E99.ContactMinimal.minimizer_of_sep_of_diam_le hmd hmin hB hsep hlt.le).2
  linarith

/-- **`P:Theorem 11`, the upper half, sharp form:** every optimal `n`-set has `D ≤ √(2√3·n/π)`. -/
theorem IsOptimal.diam_le_sharp {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) :
    Metric.diam (A : Set ℝ²) ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
  have hn : 2 ≤ n := hA.1 ▸ two_le_card A hA.2.1
  obtain ⟨B, hB, hsep, hdiam⟩ := exists_separated_diam_le n (by omega)
  exact (hA.diam_le_of_separated hB hsep).trans hdiam

/-- **LC1's `DiamUpper` holds:** every optimal `n`-set has `D ≤ √(2√3·n/π) + 2/√3`. -/
theorem diamUpper : DiamUpper := by
  intro n A hA
  unfold DiamUpperAt
  rw [hA.1]
  exact hA.diam_le_sharp.trans (le_add_of_nonneg_right (by positivity))

/-- **`P:Theorem 11`, the lower half with the constant 2:** every optimal `n`-set has `D ≥ √(2√3·n/π) − 2`. -/
theorem IsOptimal.sqrt_sub_two_le_diam {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) :
    Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) - 2 ≤ Metric.diam (A : Set ℝ²) := by
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hA.2.1.1 p hp q hq hpq
  have h := E99.DensityBound.card_le_density_mul_sq A hsep
  rw [hA.1] at h
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hpi := Real.pi_pos
  have hD : 0 ≤ Metric.diam (A : Set ℝ²) + 2 := by
    have : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
    linarith
  have h2 : 2 * Real.sqrt 3 * n / Real.pi ≤ (Metric.diam (A : Set ℝ²) + 2) ^ 2 := by
    rw [div_le_iff₀ hpi]
    have e : Real.pi / (2 * Real.sqrt 3) * (Metric.diam (A : Set ℝ²) + 2) ^ 2 * (2 * Real.sqrt 3) =
        (Metric.diam (A : Set ℝ²) + 2) ^ 2 * Real.pi := by
      field_simp
    have k := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)
    rw [e] at k
    linarith
  have k := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq hD] at k
  linarith

/-- **`P:Theorem 11` with the constant 2:** every optimal `n`-set has `|D − √(2√3·n/π)| ≤ 2`. -/
theorem IsOptimal.abs_diam_sub_le_two {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) :
    |Metric.diam (A : Set ℝ²) - Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)| ≤ 2 := by
  have h1 := hA.diam_le_sharp
  have h2 := hA.sqrt_sub_two_le_diam
  rw [abs_le]
  constructor <;> linarith

/-- For optimal sets `A_k` of sizes `n_k → ∞`, `D(A_k)/√(2√3·n_k/π) → 1`. -/
theorem tendsto_diam_div_sqrt {ν : ℕ → ℕ} {A : ℕ → Finset ℝ²}
    (hν : Filter.Tendsto ν Filter.atTop Filter.atTop) (hA : ∀ k, IsOptimal (ν k) (A k)) :
    Filter.Tendsto (fun k => Metric.diam (A k : Set ℝ²) / Real.sqrt (2 * Real.sqrt 3 * (ν k : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hpi := Real.pi_pos
  set S := fun k : ℕ => Real.sqrt (2 * Real.sqrt 3 * (ν k : ℝ) / Real.pi) with hS
  have hc : 0 < 2 * Real.sqrt 3 / Real.pi := by positivity
  have hSt : Filter.Tendsto S Filter.atTop Filter.atTop := by
    have e : S = fun k : ℕ => Real.sqrt (2 * Real.sqrt 3 / Real.pi * (ν k : ℝ)) := by
      funext k
      show Real.sqrt (2 * Real.sqrt 3 * (ν k : ℝ) / Real.pi) = Real.sqrt (2 * Real.sqrt 3 / Real.pi * (ν k : ℝ))
      rw [div_mul_eq_mul_div]
    rw [e]
    exact Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop.comp hν))
  have hinv : Filter.Tendsto (fun k => 2 / S k) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hSt
  have hpos : ∀ᶠ k in Filter.atTop, 0 < S k := hSt.eventually (Filter.eventually_gt_atTop 0)
  have hlow : Filter.Tendsto (fun k => 1 - 2 / S k) Filter.atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with k hk
    rw [le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne', one_mul]
    exact (hA k).sqrt_sub_two_le_diam
  · filter_upwards [hpos] with k hk
    rw [div_le_one hk]
    exact (hA k).diam_le_sharp

/- ### `KCOUNT:K0.1` with `DiamUpper` discharged -/

/-- **`KCOUNT:K0.1` as a composition, with seven named hypotheses:** LC1's `isCaseH_of_lexMin_seq` with
`DiamUpper` discharged by `diamUpper`. -/
theorem isCaseH_of_lexMin_seq_P11 (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    {ν : ℕ → ℕ} {A : ℕ → Finset ℝ²} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq hZ4 hZ5 hK5 diamUpper hRF hIso hBar hMono hν hA hδ

/-- LC1's `caseH_of_not_G3oLex` with `DiamUpper` discharged. -/
theorem caseH_of_not_G3oLex_P11 (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex hZ4 hZ5 hK5 diamUpper hRF hIso hBar hMono hG

end Erdos99Lean
