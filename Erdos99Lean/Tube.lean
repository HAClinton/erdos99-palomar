module

public import Erdos99Lean.PolyPerimeter

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC8: areas in a rotated frame, and the tube of a polygonal walk

Workspace file `data/erdos-99/lean/Erdos99Lean/Tube.lean` (Lean push LC8, 2026-12-14).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `WALLS2:Z4(a)`, two of the three collar bounds of its proof (`data/erdos-99/g3/WALLS2.md`, the proof of Z4 (a)):
  the collar of the outer walk (one closed curve, `BAYS:B3′`), at most 2w·ℓ_O + πw², and the two-sided collar of
  ∂conv A, at most 2w·πD + πw². Both are the bound below for a closed walk (the boundary of `conv A` is the closed walk of its corners,
  of length `per(conv A) ≤ πD` by `PolyPerimeter.lean`). Classical (the area of a tube of a curve); no new result.

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0),
vendored unchanged: `Erdos99.rot`, `Erdos99.inner_coord`, `Erdos99.norm_sq_coord`. From Mathlib: the volume of a disc
of `ℝ²` (`EuclideanSpace.volume_closedBall_fin_two`), the area between two graphs
(`volume_regionBetween_eq_integral`), orthonormal bases and their measure-preserving coordinates.

## Words

* `frame c e p`: for a unit vector `e`, the coordinates `(⟨rot e, p − c⟩, ⟨e, p − c⟩)` of `p` in the frame at `c` with
  first axis `rot e` (the left normal of `e`) and second axis `e`.
* `walkTube p m w`: the points within distance `w` of one of the segments `[p i, p (i+1)]`, `i < m`: the closed
  `w`-neighbourhood of the polygonal walk `p 0, …, p m`.
* `walkLength p m`: `Σ_{i<m} |p (i+1) − p i|`.

## Theorems, in plain words

* `rot_zero`, `rot_one`: the coordinates of `rot e = (−e₁, e₀)`.
* `inner_rot_self_rot`, `inner_rot_self`, `inner_self_rot`: for a unit `e`, `⟨rot e, rot e⟩ = 1`, `⟨rot e, e⟩ = 0`,
  `⟨e, rot e⟩ = 0`.
* `unit_coord`: a unit vector has `e₀² + e₁² = 1`.
* `volume_walkTube_union_le`: (the induction) the tube together with the disc of radius `w` at `p 0` has area at most
  `2wℓ + πw²`: each new segment adds its tube without its first disc, which the previous segment's tube holds.
* `norm_sq_eq_frame`: for a unit `e`, `‖v‖² = ⟨rot e, v⟩² + ⟨e, v⟩²`.
* `measurePreserving_frame`: for a unit `e`, `frame c e` maps the area of `ℝ²` to the area of `ℝ × ℝ`.
* `volume_frame_preimage`: so a measurable set of `ℝ × ℝ` and its preimage have the same area.
* `volume_frame_rect`: the preimage of a rectangle `[y₀, y₁] × [x₀, x₁]` has area `(y₁ − y₀)(x₁ − x₀)`.
* `volume_stadium_diff_le`: for `c`, a unit `e`, `ℓ, w ≥ 0`: the points within `w` of the segment `[c, c + ℓe]` but
  farther than `w` from `c` have area at most `2wℓ`.
* `volume_segTube_diff_le`: the same for a segment `[a, b]`: area at most `2w·|b − a|`.
* **`volume_walkTube_le`**: for `w ≥ 0`, the closed `w`-neighbourhood of a polygonal walk of length `ℓ` has area at
  most `2wℓ + πw²` (in `ℝ≥0∞`).
* **`planeArea_walkTube_le`**: the same as a real number: `planeArea (walkTube p m w) ≤ 2w·walkLength p m + πw²`.

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### The frame -/

/-- Coordinates in the frame at `c` with axes `rot e`, `e`. -/
noncomputable def frame (c e p : ℝ²) : ℝ × ℝ :=
  (inner ℝ (Erdos99.rot e) (p - c), inner ℝ e (p - c))

/-- The closed `w`-neighbourhood of the walk `p 0, …, p m`. -/
noncomputable def walkTube (p : ℕ → ℝ²) (m : ℕ) (w : ℝ) : Set ℝ² :=
  {z | ∃ i < m, ∃ q ∈ segment ℝ (p i) (p (i + 1)), dist z q ≤ w}

/-- The length of the walk `p 0, …, p m`. -/
noncomputable def walkLength (p : ℕ → ℝ²) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, dist (p i) (p (i + 1))

theorem rot_zero (e : ℝ²) : Erdos99.rot e 0 = -(e 1) := by simp [Erdos99.rot]

theorem rot_one (e : ℝ²) : Erdos99.rot e 1 = e 0 := by simp [Erdos99.rot]

theorem unit_coord {e : ℝ²} (he : ‖e‖ = 1) : e 0 ^ 2 + e 1 ^ 2 = 1 := by
  have h := Erdos99.norm_sq_coord e
  rw [he] at h
  linarith

theorem inner_rot_self_rot {e : ℝ²} (he : ‖e‖ = 1) : inner ℝ (Erdos99.rot e) (Erdos99.rot e) = 1 := by
  rw [Erdos99.inner_coord, rot_zero, rot_one]
  have := unit_coord he
  linarith

theorem inner_rot_self (e : ℝ²) : inner ℝ (Erdos99.rot e) e = 0 := by
  rw [Erdos99.inner_coord, rot_zero, rot_one]; ring

theorem inner_self_rot (e : ℝ²) : inner ℝ e (Erdos99.rot e) = 0 := by
  rw [Erdos99.inner_coord, rot_zero, rot_one]; ring

theorem norm_sq_eq_frame {e : ℝ²} (he : ‖e‖ = 1) (v : ℝ²) :
    ‖v‖ ^ 2 = inner ℝ (Erdos99.rot e) v ^ 2 + inner ℝ e v ^ 2 := by
  have h1 := unit_coord he
  rw [Erdos99.norm_sq_coord, Erdos99.inner_coord, Erdos99.inner_coord, rot_zero, rot_one]
  linear_combination (-(v 0 ^ 2 + v 1 ^ 2)) * h1

theorem measurePreserving_frame {e : ℝ²} (he : ‖e‖ = 1) (c : ℝ²) :
    MeasureTheory.MeasurePreserving (frame c e) MeasureTheory.volume MeasureTheory.volume := by
  have h00 := inner_rot_self_rot he
  have h01 := inner_rot_self e
  have h10 := inner_self_rot e
  have h11 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hrn : ‖Erdos99.rot e‖ = 1 := by
    have hsq : ‖Erdos99.rot e‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact h00
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have hon : Orthonormal ℝ ![Erdos99.rot e, e] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, hrn, he]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![Erdos99.rot e, e]) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  set b := OrthonormalBasis.mk hon hsp with hbdef
  have hcomp : MeasureTheory.MeasurePreserving
      (fun p : ℝ² => MeasurableEquiv.finTwoArrow (WithLp.ofLp (b.repr (p - c))))
      MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp
        (b.measurePreserving_repr.comp (MeasureTheory.measurePreserving_sub_right _ c)))
  have hfun : frame c e = fun p : ℝ² => MeasurableEquiv.finTwoArrow (WithLp.ofLp (b.repr (p - c))) := by
    funext p
    have e0 : b.repr (p - c) 0 = inner ℝ (Erdos99.rot e) (p - c) := by
      rw [b.repr_apply_apply, hbdef, OrthonormalBasis.coe_mk]; rfl
    have e1 : b.repr (p - c) 1 = inner ℝ e (p - c) := by
      rw [b.repr_apply_apply, hbdef, OrthonormalBasis.coe_mk]; rfl
    simp only [frame, MeasurableEquiv.finTwoArrow_apply]
    rw [← e0, ← e1]
  rw [hfun]
  exact hcomp

theorem volume_frame_preimage {e : ℝ²} (he : ‖e‖ = 1) (c : ℝ²) {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) :
    MeasureTheory.volume (frame c e ⁻¹' R) = MeasureTheory.volume R :=
  (measurePreserving_frame he c).measure_preimage hR.nullMeasurableSet

theorem volume_frame_rect {e : ℝ²} (he : ‖e‖ = 1) (c : ℝ²) {y₀ y₁ x₀ x₁ : ℝ} (hy : y₀ ≤ y₁) (hx : x₀ ≤ x₁) :
    MeasureTheory.volume (frame c e ⁻¹' (Set.Icc y₀ y₁ ×ˢ Set.Icc x₀ x₁)) =
      ENNReal.ofReal ((y₁ - y₀) * (x₁ - x₀)) := by
  rw [volume_frame_preimage he c (measurableSet_Icc.prod measurableSet_Icc),
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]

/- ### A segment's tube without its first disc -/

theorem volume_stadium_diff_le {c e : ℝ²} (he : ‖e‖ = 1) {ℓ w : ℝ} (hℓ : 0 ≤ ℓ) (hw : 0 ≤ w) :
    MeasureTheory.volume ({z : ℝ² | ∃ τ ∈ Set.Icc (0 : ℝ) ℓ, dist z (c + τ • e) ≤ w} \
      Metric.closedBall c w) ≤ ENNReal.ofReal (2 * w * ℓ) := by
  set E := {z : ℝ² | ∃ τ ∈ Set.Icc (0 : ℝ) ℓ, dist z (c + τ • e) ≤ w} \ Metric.closedBall c w
  set sfun : ℝ → ℝ := fun y => Real.sqrt (w ^ 2 - y ^ 2) with hsfun
  have hsc : Continuous sfun := Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hbound : ∀ δ : ℝ, 0 < δ → MeasureTheory.volume E ≤ ENNReal.ofReal (2 * w * (ℓ + δ)) := by
    intro δ hδ
    set gfun : ℝ → ℝ := fun y => ℓ + δ + sfun y with hgfun
    have hgc : Continuous gfun := continuous_const.add hsc
    have hsub : E ⊆ frame c e ⁻¹' regionBetween sfun gfun (Set.Icc (-w) w) := by
      rintro z ⟨⟨τ, ⟨hτ0, hτℓ⟩, hz⟩, hzc⟩
      have hzc' : w < dist z c := by
        simp only [Metric.mem_closedBall, not_le] at hzc
        exact hzc
      set v := z - c with hv
      have ea : z - (c + τ • e) = v - τ • e := by rw [hv]; abel
      have hdv : dist z c = ‖v‖ := by rw [hv]; exact dist_eq_norm z c
      clear_value v
      set y := inner ℝ (Erdos99.rot e) v with hy
      set x := inner ℝ e v with hx
      have hn1 : ‖v‖ ^ 2 = y ^ 2 + x ^ 2 := norm_sq_eq_frame he v
      have hn2 : ‖z - (c + τ • e)‖ ^ 2 = y ^ 2 + (x - τ) ^ 2 := by
        have h := norm_sq_eq_frame he (v - τ • e)
        rw [ea, h, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          inner_rot_self, real_inner_self_eq_norm_sq, he]
        ring
      have hd1 : w ^ 2 < y ^ 2 + x ^ 2 := by
        rw [← hn1, ← hdv]
        exact pow_lt_pow_left₀ hzc' hw (by norm_num)
      have hd2 : y ^ 2 + (x - τ) ^ 2 ≤ w ^ 2 := by
        rw [← hn2, ← dist_eq_norm]
        exact pow_le_pow_left₀ dist_nonneg hz 2
      have hyw : y ^ 2 ≤ w ^ 2 := by nlinarith
      have hs2 : sfun y ^ 2 = w ^ 2 - y ^ 2 := by
        simp only [hsfun]
        exact Real.sq_sqrt (by linarith)
      have hs0 : 0 ≤ sfun y := Real.sqrt_nonneg _
      have hx0 : 0 < x := by
        by_contra hneg
        push_neg at hneg
        nlinarith
      have hxs : sfun y < x := by nlinarith
      have hxt : x - τ ≤ sfun y := by nlinarith
      have hfz : frame c e z = (y, x) := by rw [hy, hx, hv]; rfl
      show frame c e z ∈ regionBetween sfun gfun (Set.Icc (-w) w)
      rw [hfz]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show -w ≤ y
        nlinarith [abs_le_of_sq_le_sq' hyw hw]
      · show y ≤ w
        nlinarith [abs_le_of_sq_le_sq' hyw hw]
      · exact hxs
      · show x < ℓ + δ + sfun y
        linarith
    have hreg : MeasurableSet (regionBetween sfun gfun (Set.Icc (-w) w)) :=
      measurableSet_regionBetween hsc.measurable hgc.measurable measurableSet_Icc
    calc MeasureTheory.volume E ≤ MeasureTheory.volume (frame c e ⁻¹' regionBetween sfun gfun (Set.Icc (-w) w)) :=
          MeasureTheory.measure_mono hsub
      _ = MeasureTheory.volume (regionBetween sfun gfun (Set.Icc (-w) w)) := volume_frame_preimage he c hreg
      _ = ENNReal.ofReal (∫ y in Set.Icc (-w) w, (gfun - sfun) y) := by
          rw [MeasureTheory.Measure.volume_eq_prod]
          exact volume_regionBetween_eq_integral (hsc.integrableOn_Icc) (hgc.integrableOn_Icc)
            measurableSet_Icc (fun y _ => by simp only [hgfun]; linarith)
      _ = ENNReal.ofReal (2 * w * (ℓ + δ)) := by
          congr 1
          have hfg : ∀ y, (gfun - sfun) y = ℓ + δ := by
            intro y; simp only [Pi.sub_apply, hgfun]; ring
          simp_rw [hfg]
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hδ : (0 : ℝ) < ε / (2 * w + 1) := div_pos hε (by linarith)
  refine (hbound _ hδ).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 2 * w * (ε / (2 * w + 1)) ≤ ε := by
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

theorem volume_segTube_diff_le (a b : ℝ²) {w : ℝ} (hw : 0 ≤ w) :
    MeasureTheory.volume ({z : ℝ² | ∃ q ∈ segment ℝ a b, dist z q ≤ w} \ Metric.closedBall a w) ≤
      ENNReal.ofReal (2 * w * dist a b) := by
  by_cases hab : a = b
  · subst hab
    have : {z : ℝ² | ∃ q ∈ segment ℝ a a, dist z q ≤ w} \ Metric.closedBall a w = ∅ := by
      ext z
      simp only [Set.mem_diff, Set.mem_setOf_eq, segment_same, Set.mem_singleton_iff,
        Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      rintro ⟨q, rfl, hq⟩
      exact hq
    rw [this]; simp
  · set ℓ := dist a b with hℓ
    have hℓ0 : 0 < ℓ := dist_pos.2 hab
    set e : ℝ² := ℓ⁻¹ • (b - a) with he
    have hen : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hℓ0, ← dist_eq_norm, dist_comm, ← hℓ]
      exact inv_mul_cancel₀ hℓ0.ne'
    have hsub : {z : ℝ² | ∃ q ∈ segment ℝ a b, dist z q ≤ w} \ Metric.closedBall a w ⊆
        {z : ℝ² | ∃ τ ∈ Set.Icc (0 : ℝ) ℓ, dist z (a + τ • e) ≤ w} \ Metric.closedBall a w := by
      rintro z ⟨⟨q, hq, hzq⟩, hza⟩
      refine ⟨?_, hza⟩
      rw [segment_eq_image'] at hq
      obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hq
      refine ⟨θ * ℓ, ⟨by positivity, by nlinarith⟩, ?_⟩
      have : a + (θ * ℓ) • e = a + θ • (b - a) := by
        rw [he, smul_smul, mul_assoc, mul_inv_cancel₀ hℓ0.ne', mul_one]
      rw [this]; exact hzq
    exact (MeasureTheory.measure_mono hsub).trans (volume_stadium_diff_le hen hℓ0.le hw)

/- ### The tube of a walk -/

theorem volume_walkTube_union_le (p : ℕ → ℝ²) {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    MeasureTheory.volume (walkTube p m w ∪ Metric.closedBall (p 0) w) ≤
      ENNReal.ofReal (2 * w * walkLength p m + Real.pi * w ^ 2) := by
  induction m with
  | zero =>
    have h0 : walkTube p 0 w = ∅ := by
      ext z; simp [walkTube]
    rw [h0, Set.empty_union, EuclideanSpace.volume_closedBall_fin_two, walkLength,
      Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, ← ENNReal.ofReal_pow hw,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  | succ m ih =>
    set E := {z : ℝ² | ∃ q ∈ segment ℝ (p m) (p (m + 1)), dist z q ≤ w} \ Metric.closedBall (p m) w
    have hball : Metric.closedBall (p m) w ⊆ walkTube p m w ∪ Metric.closedBall (p 0) w := by
      intro z hz
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; exact Or.inr hz
      · left
        refine ⟨m - 1, by omega, p m, ?_, Metric.mem_closedBall.1 hz⟩
        have : m - 1 + 1 = m := by omega
        rw [this]
        exact right_mem_segment ℝ _ _
    have hsub : walkTube p (m + 1) w ∪ Metric.closedBall (p 0) w ⊆
        (walkTube p m w ∪ Metric.closedBall (p 0) w) ∪ E := by
      rintro z (⟨i, hi, q, hq, hzq⟩ | hz)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · exact Or.inl (Or.inl ⟨i, hi', q, hq, hzq⟩)
        · by_cases hzb : z ∈ Metric.closedBall (p i) w
          · exact Or.inl (hball hzb)
          · exact Or.inr ⟨⟨q, hq, hzq⟩, hzb⟩
      · exact Or.inl (Or.inr hz)
    have hE := volume_segTube_diff_le (p m) (p (m + 1)) hw
    calc MeasureTheory.volume (walkTube p (m + 1) w ∪ Metric.closedBall (p 0) w)
        ≤ MeasureTheory.volume ((walkTube p m w ∪ Metric.closedBall (p 0) w) ∪ E) :=
          MeasureTheory.measure_mono hsub
      _ ≤ MeasureTheory.volume (walkTube p m w ∪ Metric.closedBall (p 0) w) + MeasureTheory.volume E :=
          MeasureTheory.measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * w * walkLength p m + Real.pi * w ^ 2) +
            ENNReal.ofReal (2 * w * dist (p m) (p (m + 1))) := add_le_add ih hE
      _ = ENNReal.ofReal (2 * w * walkLength p (m + 1) + Real.pi * w ^ 2) := by
          have hL : 0 ≤ walkLength p m := Finset.sum_nonneg fun i _ => dist_nonneg
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          simp only [walkLength, Finset.sum_range_succ]
          ring

/-- **The tube of a polygonal walk:** for `w ≥ 0`, the closed `w`-neighbourhood of the walk `p 0, …, p m` has area at
most `2w·ℓ + πw²`, `ℓ` its length. -/
theorem volume_walkTube_le (p : ℕ → ℝ²) {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    MeasureTheory.volume (walkTube p m w) ≤ ENNReal.ofReal (2 * w * walkLength p m + Real.pi * w ^ 2) :=
  (MeasureTheory.measure_mono Set.subset_union_left).trans (volume_walkTube_union_le p hw m)

theorem planeArea_walkTube_le (p : ℕ → ℝ²) {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    planeArea (walkTube p m w) ≤ 2 * w * walkLength p m + Real.pi * w ^ 2 := by
  have hL : 0 ≤ walkLength p m := Finset.sum_nonneg fun i _ => dist_nonneg
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_walkTube_le p hw m)

end Erdos99Lean
