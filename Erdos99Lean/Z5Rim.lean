module

public import Erdos99Lean.Z4Count

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC12: `WALLS2:Z5` (ii), the core near the rim, under one named hypothesis

Workspace file `data/erdos-99/lean/Erdos99Lean/Z5Rim.lean` (Lean push LC12, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `WALLS2:Z5` (ii) (`data/erdos-99/g3/WALLS2.md`, section Z5): for every lex-minimal optimum with `Ω_{ρ*}` nonempty,
  every core point lies within `d*` of the frontier of `conv A`, where `d*² < 83·D·√|C| + 18|C| + 27D + 10√|C| + 2`.
  This is the named hypothesis `Z5Rim` of `CaseH.lean`. Proved here as `z5Rim_of_rattlerFaceSeven` under one named
  hypothesis, `RattlerFaceSeven` (`P:Lemma 7`, last clause, AMBIGUOUS in the registry; rule 14), which the proof
  needs through `WALLS2:Z4(a)` (`z4aAt_of_rattlerFaceSeven`, LC10).
* `KCOUNT:K0.1` G3(o) ⇒ (H): LC10's composition with `Z5Rim` discharged by `RattlerFaceSeven`.

## Credit

The proof of `WALLS2.md` Z5 (ii): a core point `p` is not in `conv Ω` (it lies on the drawing, `conv Ω` in one face),
so a line through `p` leaves every `Ω`-rattler on one side; the half of the disc of radius `d = dist(p, ∂conv A)`
beyond that line, shifted by `1/√3`, misses every cell of those rattlers. Our `TruncCells.lean` (cells), `Tube.lean`
(walk tubes, `norm_sq_eq_frame`), `Separation.lean`, `Sides.lean`, `CaseH.lean` (`mainFace_spec`), `DiamBounds.lean`
(`diamUpper`), `Z4Count.lean` (`WALLS2:Z4(a)`); the vendored isodiametric bound `volume_le_of_isCompact`.
Mathlib: `geometric_hahn_banach_closed_point`, `InnerProductSpace.toDual`, `convexHull_diam`, `measure_preimage_add`,
`LinearIsometryEquiv.measurePreserving`, `EuclideanSpace.volume_ball_fin_two`.

## Theorems, in plain words

* `ball_subset_hull`: for `p ∈ A`, the open disc about `p` of radius `dist(p, ∂conv A)` lies in `conv A`.
* `two_mul_infDist_le_diam`: for `p ∈ A`, twice the distance from `p` to the frontier of `conv A` is at most `diam A`.
* `omegaRattlers_subset_omegaStar`, `omegaRattlers_subset`: the rattlers in `Ω_{ρ*}` (all rattlers but the thin ones
  of `Z4aAt`) lie in `Ω_{ρ*}` and in `A`.
* **`exists_unit_sep`**: for a lex-minimal optimum with `Ω_{ρ*}` nonempty, a core point `p` and points `Y` of `Ω_{ρ*}`,
  some unit vector `u` has `⟨u, y - p⟩ ≤ 0` for every `y ∈ Y`.
* **`volume_ball_le_halfDisc`**: for a unit `u`, `d ≥ 0`, `w ≥ 0`, the disc `B(p, d)` has area at most twice that of
  its part `⟨u, z - p⟩ ≥ w`, plus `4dw + πw²`.
* **`card_add_volume_halfDisc_le`**: for 1-separated `A`, `Y ⊆ A` on the side `⟨u, y - p⟩ ≤ 0` of `p ∈ A`:
  `|Y|·√3/2` plus the area of the part `⟨u, z - p⟩ ≥ 1/√3` of the disc `B(p, dist(p, ∂conv A))` is at most
  `π(D + 2/√3)²/4`.
* `z5_arith`: the closing arithmetic, `d² < 83·D·√c + 18c + 27D + 10√c + 2`.
* **`infDist_sq_lt_z5Bound`**: under `RattlerFaceSeven`, for a lex-minimal optimum with `Ω_{ρ*}` nonempty, every core
  point `p` has `dist(p, ∂conv A)² < z5Bound A`.
* **`z5At_of_rattlerFaceSeven`**, **`z5Rim_of_rattlerFaceSeven`**: `RattlerFaceSeven` implies `Z5Rim`
  (`WALLS2:Z5` (ii)).
* `isCaseH_of_lexMin_seq_LC12`, `caseH_of_not_G3oLex_LC12`: LC10's `KCOUNT:K0.1` composition with `Z5Rim` discharged.

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical
open scoped Pointwise

namespace Erdos99Lean

/- ### The disc in the hull and its diameter -/

/-- For `p ∈ A`, the open disc about `p` of radius `dist(p, ∂conv A)` lies in `conv A`. -/
theorem ball_subset_hull {A : Finset ℝ²} {p : ℝ²} (hp : p ∈ A) :
    Metric.ball p (Metric.infDist p (frontier (convexHull ℝ (A : Set ℝ²)))) ⊆ convexHull ℝ (A : Set ℝ²) :=
  ball_subset_of_le_infDist_frontier (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) le_rfl

/-- For `p ∈ A`, `2·dist(p, ∂conv A) ≤ diam A`. -/
theorem two_mul_infDist_le_diam {A : Finset ℝ²} {p : ℝ²} (hp : p ∈ A) :
    2 * Metric.infDist p (frontier (convexHull ℝ (A : Set ℝ²))) ≤ Metric.diam (A : Set ℝ²) := by
  by_contra hlt
  push Not at hlt
  have hball := ball_subset_hull hp
  have hbdd := (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hd0 : 0 ≤ Metric.infDist p (frontier (convexHull ℝ (A : Set ℝ²))) := Metric.infDist_nonneg
  generalize Metric.infDist p (frontier (convexHull ℝ (A : Set ℝ²))) = d at hball hlt hd0
  have hD0 : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  obtain ⟨e, he⟩ := exists_norm_eq ℝ² (zero_le_one (α := ℝ))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Metric.diam (A : Set ℝ²) / 2 + d) / 2 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have htd : t < d := by rw [ht]; linarith
  have h2t : (0 : ℝ) ≤ 2 * t := by linarith
  have h1 : p + t • e ∈ convexHull ℝ (A : Set ℝ²) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show p + t • e - p = t • e by abel, norm_smul, Real.norm_eq_abs, he, mul_one,
      abs_of_nonneg ht0]
    exact htd
  have h2 : p - t • e ∈ convexHull ℝ (A : Set ℝ²) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show p - t • e - p = -(t • e) by abel, norm_neg, norm_smul, Real.norm_eq_abs, he,
      mul_one, abs_of_nonneg ht0]
    exact htd
  have h3 := Metric.dist_le_diam_of_mem hbdd h1 h2
  rw [convexHull_diam, dist_eq_norm, show p + t • e - (p - t • e) = (2 * t) • e by module, norm_smul, Real.norm_eq_abs,
    he, mul_one, abs_of_nonneg h2t] at h3
  rw [ht] at h3
  linarith

/- ### The rattlers in `Ω_{ρ*}` -/

/-- The rattlers in `Ω_{ρ*}`: all rattlers but the thin ones counted by `Z4aAt`. -/
noncomputable def omegaRattlers (A : Finset ℝ²) : Finset ℝ² :=
  rattlers A \ (rattlers A).filter (fun x => x ∉ omegaStar A)

/-- The rattlers in `Ω_{ρ*}` lie in `Ω_{ρ*}`. -/
theorem omegaRattlers_subset_omegaStar (A : Finset ℝ²) :
    ((omegaRattlers A : Finset ℝ²) : Set ℝ²) ⊆ omegaStar A := by
  intro y hy
  rw [Finset.mem_coe] at hy
  unfold omegaRattlers at hy
  rw [Finset.mem_sdiff, Finset.mem_filter] at hy
  by_contra hyo
  exact hy.2 ⟨hy.1, hyo⟩

/-- The rattlers in `Ω_{ρ*}` lie in `A`. -/
theorem omegaRattlers_subset (A : Finset ℝ²) : omegaRattlers A ⊆ A := by
  intro y hy
  unfold omegaRattlers at hy
  exact ((mem_rattlers A y).1 (Finset.mem_sdiff.1 hy).1).1

/- ### The separating line -/

/-- **The separating line through a core point**: for a lex-minimal optimum with `Ω_{ρ*}` nonempty, a core point `p`
and a finite `Y ⊆ Ω_{ρ*}`, some unit vector `u` has `⟨u, y - p⟩ ≤ 0` for all `y ∈ Y`. -/
theorem exists_unit_sep {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hΩ : (omegaStar A).Nonempty)
    {Y : Finset ℝ²} (hY : (Y : Set ℝ²) ⊆ omegaStar A) {p : ℝ²} (hp : p ∈ core A) :
    ∃ u : ℝ², ‖u‖ = 1 ∧ ∀ y ∈ Y, inner ℝ u (y - p) ≤ 0 := by
  have hpY : p ∉ convexHull ℝ (Y : Set ℝ²) := by
    intro hpc
    have hmf := mainFace_spec h hΩ
    have hpf : Erdos99.toC p ∈ mainFace A := hmf.2 p (convexHull_mono hY hpc)
    have hf := hmf.1
    unfold coreFaces unitFaces at hf
    have hdr := (mem_coreDrawingR A p).2 (Or.inl hp)
    unfold coreDrawingR at hdr
    exact face_subset_compl' hf hpf hdr
  obtain ⟨f, c0, hfY, hfp⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Y : Set ℝ²))
    (Y.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hpY
  have hwf : ∀ x : ℝ², inner ℝ ((InnerProductSpace.toDual ℝ ℝ²).symm f) x = f x :=
    fun x => InnerProductSpace.toDual_symm_apply
  have hneg : ∀ y ∈ Y, inner ℝ ((InnerProductSpace.toDual ℝ ℝ²).symm f) (y - p) < 0 := by
    intro y hy
    rw [inner_sub_right, hwf, hwf]
    have := hfY y (subset_convexHull ℝ _ (Finset.mem_coe.2 hy))
    linarith
  generalize (InnerProductSpace.toDual ℝ ℝ²).symm f = w at hneg
  by_cases hw0 : w = 0
  · obtain ⟨e, he⟩ := exists_norm_eq ℝ² (zero_le_one (α := ℝ))
    refine ⟨e, he, fun y hy => ?_⟩
    have := hneg y hy
    rw [hw0, inner_zero_left] at this
    exact absurd this (lt_irrefl 0)
  · refine ⟨‖w‖⁻¹ • w, ?_, fun y hy => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    · rw [real_inner_smul_left]
      have h1 := inv_nonneg.2 (norm_nonneg w)
      have h2 := (hneg y hy).le
      nlinarith

/- ### The half disc -/

/-- **Half a disc**: for a unit `u`, `d ≥ 0` and `w ≥ 0`, the disc `B(p, d)` has area at most twice that of its
part `⟨u, z - p⟩ ≥ w`, plus `4dw + πw²` (the strip `|⟨u, z - p⟩| < w` lies in a tube of width `w` about a diameter). -/
theorem volume_ball_le_halfDisc (p u : ℝ²) (hu : ‖u‖ = 1) {d w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) :
    MeasureTheory.volume (Metric.ball p d) ≤
      MeasureTheory.volume (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) +
      MeasureTheory.volume (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) +
      ENNReal.ofReal (4 * d * w + Real.pi * w ^ 2) := by
  have hKm : MeasurableSet (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) :=
    Metric.isOpen_ball.measurableSet.inter
      (isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const))).measurableSet
  have hvn : ‖Erdos99.rot u‖ = 1 := by rw [norm_rot, hu]
  have hK'vol : MeasureTheory.volume ((LinearIsometryEquiv.neg ℝ (E := ℝ²)) ⁻¹'
      ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}))) =
      MeasureTheory.volume (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) := by
    rw [(LinearIsometryEquiv.neg ℝ (E := ℝ²)).measurePreserving.measure_preimage
      (hKm.preimage (measurable_const_add _)).nullMeasurableSet, MeasureTheory.measure_preimage_add]
  have hlen : walkLength (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 = 2 * d := by
    unfold walkLength
    rw [Finset.sum_range_one, twoWalk_zero, zero_add, twoWalk_one, dist_eq_norm,
      show p - d • Erdos99.rot u - (p + d • Erdos99.rot u) = (-(2 * d)) • Erdos99.rot u by module, norm_smul,
      Real.norm_eq_abs, hvn, mul_one, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * d)]
  have hSvol : MeasureTheory.volume (walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w) ≤
      ENNReal.ofReal (4 * d * w + Real.pi * w ^ 2) := by
    have := volume_walkTube_le (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) hw 1
    rw [hlen] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    ring
  have hcover : Metric.ball p d ⊆ (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) ∪
      ((LinearIsometryEquiv.neg ℝ (E := ℝ²)) ⁻¹'
        ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}))) ∪
      walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w := by
    intro z hz
    have hz' : dist z p < d := hz
    by_cases h1 : w ≤ inner ℝ u (z - p)
    · exact Or.inl (Or.inl ⟨hz, h1⟩)
    by_cases h2 : inner ℝ u (z - p) ≤ -w
    · refine Or.inl (Or.inr ?_)
      show (2 : ℝ) • p + -z ∈ Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}
      have e : (2 : ℝ) • p + -z - p = -(z - p) := by module
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, e, norm_neg, ← dist_eq_norm]
        exact hz'
      · show w ≤ inner ℝ u ((2 : ℝ) • p + -z - p)
        rw [e, inner_neg_right]
        linarith
    · refine Or.inr ?_
      push Not at h1 h2
      have hsq := norm_sq_eq_frame hu (z - p)
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = inner ℝ (Erdos99.rot u) (z - p) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ℝ, b = inner ℝ u (z - p) := ⟨_, rfl⟩
      rw [← ha, ← hb] at hsq
      rw [← hb] at h1 h2
      have hnorm : ‖z - p‖ < d := by rw [← dist_eq_norm]; exact hz'
      have hmul := mul_self_lt_mul_self (norm_nonneg (z - p)) hnorm
      have ha2 : a ^ 2 < d ^ 2 := by nlinarith [sq_nonneg b]
      have habs : |a| < d := abs_lt_of_sq_lt_sq ha2 hd
      have hd0 : 0 < d := lt_of_le_of_lt (abs_nonneg a) habs
      obtain ⟨ha1, ha3⟩ := abs_lt.1 habs
      have h2d : (2 : ℝ) * d ≠ 0 := (mul_pos two_pos hd0).ne'
      have e1 : (d - a) / (2 * d) + (d + a) / (2 * d) = 1 := by
        rw [← add_div, div_eq_one_iff_eq h2d]
        ring
      have e2 : ((d + a) / (2 * d) - (d - a) / (2 * d)) * d = a := by
        rw [← sub_div, div_mul_eq_mul_div, div_eq_iff h2d]
        ring
      have hseg : p + a • Erdos99.rot u ∈ segment ℝ (p - d • Erdos99.rot u) (p + d • Erdos99.rot u) := by
        refine ⟨(d - a) / (2 * d), (d + a) / (2 * d), div_nonneg (by linarith) (by linarith),
          div_nonneg (by linarith) (by linarith), e1, ?_⟩
        calc ((d - a) / (2 * d)) • (p - d • Erdos99.rot u) + ((d + a) / (2 * d)) • (p + d • Erdos99.rot u)
            = ((d - a) / (2 * d) + (d + a) / (2 * d)) • p +
              (((d + a) / (2 * d) - (d - a) / (2 * d)) * d) • Erdos99.rot u := by module
          _ = p + a • Erdos99.rot u := by rw [e1, e2, one_smul]
      have hn2 : ‖(z - p) - a • Erdos99.rot u‖ ^ 2 = b ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (Erdos99.rot u) (z - p), ← ha, norm_smul,
          Real.norm_eq_abs, hvn, mul_one, sq_abs, hsq]
        ring
      have hb2 : b ^ 2 ≤ w ^ 2 := by nlinarith
      have hdist : dist z (p + a • Erdos99.rot u) ≤ w := by
        rw [dist_eq_norm, show z - (p + a • Erdos99.rot u) = (z - p) - a • Erdos99.rot u by abel]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hw two_ne_zero).1 (hn2 ▸ hb2)
      refine ⟨0, Nat.zero_lt_one, p + a • Erdos99.rot u, ?_, hdist⟩
      rw [twoWalk_zero, zero_add, twoWalk_one]
      exact hseg
  calc MeasureTheory.volume (Metric.ball p d)
      ≤ MeasureTheory.volume ((Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) ∪
          ((LinearIsometryEquiv.neg ℝ (E := ℝ²)) ⁻¹'
            ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}))) ∪
          walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w) :=
        MeasureTheory.measure_mono hcover
    _ ≤ MeasureTheory.volume ((Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) ∪
          ((LinearIsometryEquiv.neg ℝ (E := ℝ²)) ⁻¹'
            ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)})))) +
        MeasureTheory.volume (walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w) :=
        MeasureTheory.measure_union_le _ _
    _ ≤ MeasureTheory.volume (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) +
          MeasureTheory.volume ((LinearIsometryEquiv.neg ℝ (E := ℝ²)) ⁻¹'
            ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}))) +
        MeasureTheory.volume (walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w) :=
        add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
    _ ≤ _ := by
        rw [hK'vol]
        exact add_le_add le_rfl hSvol

/- ### The cells beside the half disc -/

/-- **Cells and the far half disc**: for 1-separated `A`, `p ∈ A`, a unit `u` and `Y ⊆ A` with `⟨u, y - p⟩ ≤ 0`:
`|Y|·√3/2` plus the area of the part `⟨u, z - p⟩ ≥ 1/√3` of `B(p, dist(p, ∂conv A))` is at most
`π(D + 2/√3)²/4`. Both lie in `conv A + B̄(0, 1/√3)`, disjointly (isodiametric bound). -/
theorem card_add_volume_halfDisc_le {A Y : Finset ℝ²} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (hYA : Y ⊆ A) {p u : ℝ²} (hp : p ∈ A) (hu : ‖u‖ = 1) (hY : ∀ y ∈ Y, inner ℝ u (y - p) ≤ 0) :
    ENNReal.ofReal ((Y.card : ℝ) * (Real.sqrt 3 / 2)) +
      MeasureTheory.volume (Metric.ball p (Metric.infDist p (frontier (convexHull ℝ (A : Set ℝ²)))) ∩
        {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) ≤
    ENNReal.ofReal (Real.pi * (Metric.diam (A : Set ℝ²) + 2 * (Real.sqrt 3 / 3)) ^ 2 / 4) := by
  have hr0 : (0 : ℝ) ≤ Real.sqrt 3 / 3 := by positivity
  have hHm : MeasurableSet {z : ℝ² | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)} :=
    (isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const))).measurableSet
  have hcK := A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hTc : IsCompact (convexHull ℝ (A : Set ℝ²) + Metric.closedBall (0 : ℝ²) (Real.sqrt 3 / 3)) :=
    hcK.add (isCompact_closedBall 0 _)
  have hTne : (convexHull ℝ (A : Set ℝ²) + Metric.closedBall (0 : ℝ²) (Real.sqrt 3 / 3)).Nonempty :=
    ⟨p + 0, Set.add_mem_add (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) (Metric.mem_closedBall_self hr0)⟩
  have hTd : ∀ x ∈ convexHull ℝ (A : Set ℝ²) + Metric.closedBall (0 : ℝ²) (Real.sqrt 3 / 3),
      ∀ y ∈ convexHull ℝ (A : Set ℝ²) + Metric.closedBall (0 : ℝ²) (Real.sqrt 3 / 3),
      dist x y ≤ Metric.diam (A : Set ℝ²) + 2 * (Real.sqrt 3 / 3) := by
    intro x hx y hy
    obtain ⟨x1, hx1, b1, hb1, rfl⟩ := Set.mem_add.1 hx
    obtain ⟨x2, hx2, b2, hb2, rfl⟩ := Set.mem_add.1 hy
    have h1 := Metric.dist_le_diam_of_mem hcK.isBounded hx1 hx2
    rw [convexHull_diam] at h1
    have hb1' := Metric.mem_closedBall.1 hb1
    have hb2' := Metric.mem_closedBall.1 hb2
    rw [dist_comm] at hb2'
    have h2 : dist b1 b2 ≤ Real.sqrt 3 / 3 + Real.sqrt 3 / 3 :=
      (dist_triangle b1 0 b2).trans (add_le_add hb1' hb2')
    calc dist (x1 + b1) (x2 + b2) ≤ dist x1 x2 + dist b1 b2 := dist_add_add_le _ _ _ _
      _ ≤ _ := by linarith
  have hD0 : (0 : ℝ) ≤ Metric.diam (A : Set ℝ²) + 2 * (Real.sqrt 3 / 3) :=
    add_nonneg Metric.diam_nonneg (by positivity)
  have hvolT := E99.DensityBound.volume_le_of_isCompact hTc hTne hD0 hTd
  have hcells : ∀ y ∈ Y, E99.DensityBound.voronoiCell A y ⊆
      (convexHull ℝ (A : Set ℝ²) + Metric.closedBall (0 : ℝ²) (Real.sqrt 3 / 3)) \
        {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)} := by
    intro y hy z hz
    have hzy := dist_lt_of_mem_voronoiCell hz
    refine ⟨Set.mem_add.2 ⟨y, subset_convexHull ℝ _ (Finset.mem_coe.2 (hYA hy)), z - y, ?_, by abel⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hzy.le
    · intro hzH
      have hzH' : Real.sqrt 3 / 3 ≤ inner ℝ u (z - p) := hzH
      rw [show z - p = (z - y) + (y - p) by abel, inner_add_right] at hzH'
      have h1 : inner ℝ u (z - y) ≤ ‖u‖ * ‖z - y‖ := real_inner_le_norm _ _
      rw [hu, one_mul, ← dist_eq_norm] at h1
      linarith [hY y hy]
  have hcount := card_mul_le_volume hsep hYA hcells
  have hsub : Metric.ball p (Metric.infDist p (frontier (convexHull ℝ (A : Set ℝ²)))) ∩
      {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)} ⊆
      (convexHull ℝ (A : Set ℝ²) + Metric.closedBall (0 : ℝ²) (Real.sqrt 3 / 3)) ∩
        {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)} :=
    fun z hz => ⟨Set.mem_add.2 ⟨z, ball_subset_hull hp hz.1, 0, Metric.mem_closedBall_self hr0, add_zero z⟩, hz.2⟩
  calc _ ≤ MeasureTheory.volume ((convexHull ℝ (A : Set ℝ²) + Metric.closedBall (0 : ℝ²) (Real.sqrt 3 / 3)) \
          {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) +
        MeasureTheory.volume ((convexHull ℝ (A : Set ℝ²) + Metric.closedBall (0 : ℝ²) (Real.sqrt 3 / 3)) ∩
          {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) := add_le_add hcount (MeasureTheory.measure_mono hsub)
    _ = MeasureTheory.volume (convexHull ℝ (A : Set ℝ²) + Metric.closedBall (0 : ℝ²) (Real.sqrt 3 / 3)) :=
        MeasureTheory.measure_sdiff_add_inter _ hHm
    _ ≤ _ := hvolT

/- ### The closing arithmetic -/

/-- **The closing arithmetic of `WALLS2:Z5` (ii)**: from the half-disc bound, the cell count, the diameter bound
`D ≤ √(2√3·n/π) + 2/√3` with `n = N + t + c` and `t < N_thin`, follows `d² < 83·D·√c + 18c + 27D + 10√c + 2`. -/
theorem z5_arith {d D c t N m : ℝ} (hd : 0 ≤ d) (hdD : 2 * d ≤ D) (hc : 0 ≤ c) (hN : 0 ≤ N) (ht0 : 0 ≤ t)
    (h1 : Real.pi * d ^ 2 ≤ m + m + (4 * d * (Real.sqrt 3 / 3) + Real.pi * (Real.sqrt 3 / 3) ^ 2))
    (h2 : N * (Real.sqrt 3 / 2) + m ≤ Real.pi * (D + 2 * (Real.sqrt 3 / 3)) ^ 2 / 4)
    (hD : D ≤ Real.sqrt (2 * Real.sqrt 3 * (N + t + c) / Real.pi) + 2 / Real.sqrt 3)
    (ht : t < 150 * D * Real.sqrt c + 30 * c + 44 * D + 17 * Real.sqrt c + 3) :
    d ^ 2 < 83 * D * Real.sqrt c + 18 * c + 27 * D + 10 * Real.sqrt c + 2 := by
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hslt : Real.sqrt 3 < 1.7321 := by nlinarith
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hD0 : 0 ≤ D := by linarith
  have hDc : 0 ≤ D * Real.sqrt c := mul_nonneg hD0 hsc
  have h13 : Real.sqrt 3 / 3 * (Real.sqrt 3 / 3) = 1 / 3 := by
    rw [div_mul_div_comm, hs]
    norm_num
  by_cases hcase : D < 2 * (Real.sqrt 3 / 3)
  · have hdlt : d < Real.sqrt 3 / 3 := by linarith
    have hdd := mul_self_lt_mul_self hd hdlt
    nlinarith
  · push Not at hcase
    have h2s : 2 / Real.sqrt 3 = 2 * (Real.sqrt 3 / 3) := by
      rw [div_eq_iff hs0.ne']
      nlinarith
    rw [h2s] at hD
    have hnn : 0 ≤ 2 * Real.sqrt 3 * (N + t + c) / Real.pi :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0.le) (by linarith)) Real.pi_pos.le
    have hSsq := Real.mul_self_sqrt hnn
    have hS0 := Real.sqrt_nonneg (2 * Real.sqrt 3 * (N + t + c) / Real.pi)
    have hDS : D - 2 * (Real.sqrt 3 / 3) ≤ Real.sqrt (2 * Real.sqrt 3 * (N + t + c) / Real.pi) := by linarith
    have hsq := mul_self_le_mul_self (by linarith) hDS
    have hSsq' : Real.pi * (2 * Real.sqrt 3 * (N + t + c) / Real.pi) = 2 * Real.sqrt 3 * (N + t + c) := by
      field_simp
    have hF1 : Real.pi * ((D - 2 * (Real.sqrt 3 / 3)) * (D - 2 * (Real.sqrt 3 / 3))) ≤
        2 * Real.sqrt 3 * (N + t + c) := by
      calc Real.pi * ((D - 2 * (Real.sqrt 3 / 3)) * (D - 2 * (Real.sqrt 3 / 3)))
          ≤ Real.pi * (Real.sqrt (2 * Real.sqrt 3 * (N + t + c) / Real.pi) *
              Real.sqrt (2 * Real.sqrt 3 * (N + t + c) / Real.pi)) :=
            mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
        _ = _ := by rw [hSsq, hSsq']
    have hps : Real.pi * Real.sqrt 3 ≤ 3.1416 * 1.7321 := mul_le_mul hpi2.le hslt.le hs0.le (by norm_num)
    have hpss : Real.pi * (Real.sqrt 3 * Real.sqrt 3) = Real.pi * 3 := by rw [hs]
    have F3 : Real.sqrt 3 * t < Real.sqrt 3 * (150 * D * Real.sqrt c + 30 * c + 44 * D + 17 * Real.sqrt c + 3) :=
      mul_lt_mul_of_pos_left ht hs0
    have F4 : d * Real.sqrt 3 ≤ (D / 2) * Real.sqrt 3 := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have P1 : 0 ≤ (83 * Real.pi - 150 * Real.sqrt 3) * (D * Real.sqrt c) := mul_nonneg (by linarith) hDc
    have P2 : 0 ≤ (18 * Real.pi - 31 * Real.sqrt 3) * c := mul_nonneg (by linarith) hc
    have P3 : 0 ≤ (27 * Real.pi - 44 * Real.sqrt 3 - 4 / 3 * (Real.pi * Real.sqrt 3) - 2 / 3 * Real.sqrt 3) * D :=
      mul_nonneg (by linarith) hD0
    have P4 : 0 ≤ (10 * Real.pi - 17 * Real.sqrt 3) * Real.sqrt c := mul_nonneg (by linarith) hsc
    have P5 : 0 ≤ 2 * Real.pi - 3 * Real.sqrt 3 - Real.pi / 3 := by linarith
    have key : Real.pi * d ^ 2 <
        Real.pi * (83 * D * Real.sqrt c + 18 * c + 27 * D + 10 * Real.sqrt c + 2) := by
      nlinarith [h1, h2, hF1, hpss, F3, F4, P1, P2, P3, P4, P5]
    exact lt_of_mul_lt_mul_left key Real.pi_pos.le

/- ### `WALLS2:Z5` (ii) -/

/-- **`WALLS2:Z5` (ii) at one core point**: under `RattlerFaceSeven`, for a lex-minimal optimum with `Ω_{ρ*}`
nonempty, every core point `p` has `dist(p, ∂conv A)² < z5Bound A`. -/
theorem infDist_sq_lt_z5Bound (hR7 : RattlerFaceSeven) {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (hΩ : (omegaStar A).Nonempty) {p : ℝ²} (hp : p ∈ core A) :
    Metric.infDist p (frontier (convexHull ℝ (A : Set ℝ²))) ^ 2 < z5Bound A := by
  have hpA : p ∈ A := core_subset A hp
  obtain ⟨u, hu, hsepY⟩ := exists_unit_sep h hΩ (omegaRattlers_subset_omegaStar A) hp
  have hd0 : 0 ≤ Metric.infDist p (frontier (convexHull ℝ (A : Set ℝ²))) := Metric.infDist_nonneg
  have hr0 : (0 : ℝ) ≤ Real.sqrt 3 / 3 := by positivity
  have h4 := volume_ball_le_halfDisc p u hu hd0 hr0
  have h5 := card_add_volume_halfDisc_le h.1.1.sep (omegaRattlers_subset A) hpA hu hsepY
  have h2d := two_mul_infDist_le_diam hpA
  have hZ4 : (((rattlers A).filter (fun x => x ∉ omegaStar A)).card : ℝ) < nThinBound A :=
    z4aAt_of_rattlerFaceSeven hR7 h
  unfold nThinBound at hZ4
  have hDU : Metric.diam (A : Set ℝ²) ≤
      Real.sqrt (2 * Real.sqrt 3 * (A.card : ℝ) / Real.pi) + 2 / Real.sqrt 3 := diamUpper n A h.1.1
  have hc1 : (omegaRattlers A).card + ((rattlers A).filter (fun x => x ∉ omegaStar A)).card =
      (rattlers A).card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hc2 := card_rattlers_add_core h.1.1
  have hc3 : A.card = n := h.1.1.1
  have hcardN : A.card = (omegaRattlers A).card + ((rattlers A).filter (fun x => x ∉ omegaStar A)).card +
      (core A).card := by omega
  have hcardR : ((A.card : ℕ) : ℝ) = ((omegaRattlers A).card : ℝ) +
      (((rattlers A).filter (fun x => x ∉ omegaStar A)).card : ℝ) + ((core A).card : ℝ) := by
    rw [hcardN]
    push_cast
    ring
  rw [hcardR] at hDU
  generalize Metric.infDist p (frontier (convexHull ℝ (A : Set ℝ²))) = d at h4 h5 h2d hd0 ⊢
  have hmfin : MeasureTheory.volume (Metric.ball p d ∩ {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) ≠ ⊤ :=
    ((MeasureTheory.measure_mono Set.inter_subset_left).trans_lt MeasureTheory.measure_ball_lt_top).ne
  generalize MeasureTheory.volume (Metric.ball p d ∩ {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) = M at h4 h5 hmfin
  have hX : (0 : ℝ) ≤ 4 * d * (Real.sqrt 3 / 3) + Real.pi * (Real.sqrt 3 / 3) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hr0) (mul_nonneg Real.pi_pos.le (sq_nonneg _))
  have hMM : M + M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hmfin, hmfin⟩
  have h4r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hMM, ENNReal.ofReal_ne_top⟩) h4
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_add hMM ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hmfin hmfin, ENNReal.toReal_ofReal hX, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hd0, ENNReal.toReal_ofReal Real.pi_pos.le] at h4r
  have hY0 : (0 : ℝ) ≤ ((omegaRattlers A).card : ℝ) * (Real.sqrt 3 / 2) := by positivity
  have hB0 : (0 : ℝ) ≤ Real.pi * (Metric.diam (A : Set ℝ²) + 2 * (Real.sqrt 3 / 3)) ^ 2 / 4 := by positivity
  have h5r := ENNReal.toReal_mono ENNReal.ofReal_ne_top h5
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hmfin, ENNReal.toReal_ofReal hY0, ENNReal.toReal_ofReal hB0] at h5r
  unfold z5Bound
  exact z5_arith hd0 h2d (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) h5r hDU hZ4

/-- **`WALLS2:Z5` (ii) for one optimum**: `RattlerFaceSeven` gives `Z5At A` for every lex-minimal optimum. -/
theorem z5At_of_rattlerFaceSeven (hR7 : RattlerFaceSeven) {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) :
    Z5At A := by
  intro hΩ
  by_cases hne : (core A).Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (core A)
      (fun v => Metric.infDist v (frontier (convexHull ℝ (A : Set ℝ²)))) hne
    exact ⟨_, infDist_sq_lt_z5Bound hR7 h hΩ hp, hmax⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ?_, ?_⟩
    · have hD0 : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
      have hsc : 0 ≤ Real.sqrt ((core A).card : ℝ) := Real.sqrt_nonneg _
      have hc0 : (0 : ℝ) ≤ ((core A).card : ℝ) := Nat.cast_nonneg _
      have hDc := mul_nonneg hD0 hsc
      unfold z5Bound
      nlinarith
    · intro v hv
      rw [hne] at hv
      exact absurd hv (Finset.notMem_empty v)

/-- **`WALLS2:Z5` (ii)**: `RattlerFaceSeven` implies the named hypothesis `Z5Rim`. -/
theorem z5Rim_of_rattlerFaceSeven (hR7 : RattlerFaceSeven) : Z5Rim :=
  fun _ _ h => z5At_of_rattlerFaceSeven hR7 h

/- ### `KCOUNT:K0.1` with `Z5Rim` discharged -/

/-- LC10's `isCaseH_of_lexMin_seq_LC10` with `Z5Rim` discharged by `RattlerFaceSeven`. -/
theorem isCaseH_of_lexMin_seq_LC12 (hR7 : RattlerFaceSeven) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric)
    {ν : ℕ → ℕ} {A : ℕ → Finset ℝ²} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC10 hR7 (z5Rim_of_rattlerFaceSeven hR7) hK5 hRF hIso hν hA hδ

/-- LC10's `caseH_of_not_G3oLex_LC10` with `Z5Rim` discharged by `RattlerFaceSeven`. -/
theorem caseH_of_not_G3oLex_LC12 (hR7 : RattlerFaceSeven) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC10 hR7 (z5Rim_of_rattlerFaceSeven hR7) hK5 hRF hIso hG

end Erdos99Lean
