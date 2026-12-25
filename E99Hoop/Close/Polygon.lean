module

public import E99Hoop.Close.Near
public import E99Hoop.SecOne.RoundWalk
public import Erdos99Lean.PCBPlusMore

@[expose] public section

/-!
# E99Hoop, Lemma 1.26, part 2: the cell is F, and F has only unit sides (Lean push HCLOSE)

`Round A X o R δ`: `A` has the diameter `2R`, `R ≥ 40`, `10000 δ ≤ R`, all of `A` is within `R + δ` of `o`, and the polygon with
the corners `X` contains the disk of radius `R - δ` about `o`.

For a lex-minimal optimum `A`, a cell `X` of it and `Round A X o R δ`:
* `subset_diamPoints`: if one corner of the cell is a corner of `F`, all are;
* `isSide_of_unit`: two corners of `F` at distance 1 are the ends of a side of `F`;
* `eq_diamPoints`: the cell is `F`; `core_eq`: the core is the set of the corners of `F`;
* `dist_eq_one_of_isSide`: every side of `F` is a unit side (the text's "P is not a pocket"), by the strict stress at one corner;
* `strict_left`: all other points of `A` are strictly on the left of every side of `F`.
The text's "no cell has two added sides" is not needed: the ends of an added side are corners of `F` anyway.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum core diamPoints IsEdgeT)

namespace E99Hoop.Close

open E99Hoop.SecOne

/-- The numbers of Lemma 1.26: the polygon of `X` holds the disk of radius `R - δ`, `A` lies in the disk of radius `R + δ`. -/
structure Round (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  small : 10000 * δ ≤ R
  big : 40 ≤ R
  diam : Metric.diam (A : Set ℝ²) = 2 * R
  inner : Metric.closedBall o (R - δ) ⊆ convexHull ℝ (X : Set ℝ²)
  outer : ∀ x ∈ A, dist x o ≤ R + δ

/-- Every polygon with corners in `A` that contains the polygon of `X` is nearly round. -/
theorem Round.nearRound {A X Y : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (hr : Round A X o R δ) (hY : InConvexPosition Y) (h3 : 3 ≤ Y.card)
    (hYA : Y ⊆ A) (hXY : convexHull ℝ (X : Set ℝ²) ⊆ convexHull ℝ (Y : Set ℝ²)) : NearRound Y o R δ :=
  ⟨hY, h3, hr.nonneg, by linarith [hr.small, hr.nonneg], by linarith [hr.big], hr.inner.trans hXY, fun x hx => hr.outer x (hYA hx)⟩

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {X : Finset ℝ²} (hX : IsCell A X) {o : ℝ²} {R δ : ℝ}
  (hr : Round A X o R δ)
include h hX hr

omit h in
theorem nearRound_cell : NearRound X o R δ :=
  hr.nearRound hX.2.1 hX.three_le (hX.1.trans (Erdos99Lean.core_subset A)) subset_rfl

/-- One step along the cell: the next corner after a corner of `F` is a corner of `F`. -/
theorem next_mem {z b : ℝ²} (hs : IsSide X z b) (hzF : z ∈ diamPoints A) : b ∈ diamPoints A := by
  rcases (Finset.mem_filter.1 (IsCell.side_mem h hX hs)).2.1 with hunit | hedge
  · by_contra hbF
    simp only at hunit
    have hw : -J (b - z) ≠ 0 := by
      intro h0
      have h1 := congrArg norm h0
      rw [norm_neg, norm_J, norm_zero, norm_eq_zero, sub_eq_zero] at h1
      exact hs.2.2.1 h1.symm
    obtain ⟨q, hq, hbq, hpos⟩ := Erdos99Lean.not_in_closed_half_plane h b (hX.1 hs.2.1) hbF _ hw
    have hqc : q ∈ core A := (Erdos99Lean.mem_core A q).2 ⟨hq, b, Erdos99Lean.core_subset A (hX.1 hs.2.1), by rw [dist_comm]; exact hbq⟩
    have hqz : dist q z ≤ 2 := by
      have h1 := dist_triangle q b z
      rw [dist_comm q b, dist_comm b z, hbq, hunit] at h1
      linarith
    have hqX := mem_of_near_corner h hX hr.nonneg hr.small hr.big hr.diam hr.inner hr.outer (nearRound_cell hX hr) hs.1 hzF hqc hqz
    have hl : 0 ≤ cross (b - z) (q - z) := hs.2.2.2 q hqX
    have h2 : inner ℝ (q - b) (-J (b - z)) = -cross (b - z) (q - z) := by
      simp only [inner_neg_J, cross, PiLp.sub_apply]
      ring
    rw [h2] at hpos
    linarith
  · exact hedge.2.1

/-- **All corners of the cell are corners of F**, if one is. -/
theorem subset_diamPoints {z : ℝ²} (hz : z ∈ X) (hzF : z ∈ diamPoints A) : X ⊆ diamPoints A := by
  intro x hx
  obtain ⟨i, rfl⟩ := Erdos99Lean.polySucc_cycle hX.2.1 hX.three_le hz hx
  clear hx
  induction i with
  | zero => exact hzF
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact next_mem h hX hr (isSide_polySucc hX.2.1 hX.three_le (Erdos99Lean.polySucc_iterate_mem hX.2.1 hX.three_le hz i)) ih

variable (hXF : X ⊆ diamPoints A)
include hXF

omit h hr in
theorem three_le_F : 3 ≤ (diamPoints A).card := hX.three_le.trans (Finset.card_le_card hXF)

theorem nearRound_F : NearRound (diamPoints A) o R δ :=
  hr.nearRound (inConvexPosition_diamPoints h) (three_le_F hX hXF) (Erdos99Lean.diamPoints_subset A)
    (convexHull_mono (Finset.coe_subset.2 hXF))

/-- **Two corners of F at distance 1 are the ends of a side of F.** -/
theorem isSide_of_unit {a b : ℝ²} (ha : a ∈ diamPoints A) (hb : b ∈ diamPoints A) (hab : dist a b = 1)
    (ho : 0 ≤ cross (b - a) (o - a)) : IsSide (diamPoints A) a b := by
  have hne : a ≠ b := by
    rintro rfl
    rw [dist_self] at hab
    exact zero_ne_one hab
  refine ⟨ha, hb, hne, fun c hc => ?_⟩
  by_contra hneg
  have hneg' : cross (b - a) (c - a) < 0 := not_le.1 hneg
  have hsep := lex_sep h
  have hFA := Erdos99Lean.diamPoints_subset A
  have hca : c ≠ a := by
    rintro rfl
    rw [sub_self] at hneg'
    simp [cross] at hneg'
  have hcb : c ≠ b := by
    rintro rfl
    rw [cross_self] at hneg'
    exact lt_irrefl _ hneg'
  rcases (nearRound_F h hX hr hXF).cap (by linarith [hr.big]) ha hb hab ho (subset_convexHull ℝ _ (Finset.mem_coe.2 hc)) hneg' with h1 | h1
  · linarith [hsep c (hFA hc) a (hFA ha) hca]
  · linarith [hsep c (hFA hc) b (hFA hb) hcb]

/-- The same without an order of the two corners. -/
theorem isSide_or_isSide {a b : ℝ²} (ha : a ∈ diamPoints A) (hb : b ∈ diamPoints A) (hab : dist a b = 1) :
    IsSide (diamPoints A) a b ∨ IsSide (diamPoints A) b a := by
  rcases le_total 0 (cross (b - a) (o - a)) with h1 | h1
  · exact Or.inl (isSide_of_unit h hX hr hXF ha hb hab h1)
  · refine Or.inr (isSide_of_unit h hX hr hXF hb ha (by rw [dist_comm]; exact hab) ?_)
    have h2 : cross (a - b) (o - b) = -cross (b - a) (o - a) := by
      simp only [cross, PiLp.sub_apply]
      ring
    rw [h2]
    linarith

/-- Every side of the cell is a side of F. -/
theorem side_of_side {a b : ℝ²} (hs : IsSide X a b) : IsSide (diamPoints A) a b := by
  rcases (Finset.mem_filter.1 (IsCell.side_mem h hX hs)).2.1 with hunit | hedge
  · refine isSide_of_unit h hX hr hXF (hXF hs.1) (hXF hs.2.1) hunit (cross_nonneg_of_mem_hull hs ?_)
    exact hr.inner (Metric.mem_closedBall_self (by linarith [hr.small, hr.big, hr.nonneg]))
  · exact hedge

/-- **P = F.** -/
theorem eq_diamPoints : X = diamPoints A := by
  refine Finset.Subset.antisymm hXF fun c hc => ?_
  have h3 := hX.three_le
  have hcX : c ∈ convexHull ℝ (X : Set ℝ²) := by
    apply Erdos99Lean.mem_convexHull_of_depth_nonneg hX.2.1 h3
    intro a ha
    have h1 : 0 ≤ cross (polySucc X a - a) (c - a) := (side_of_side h hX hr hXF (isSide_polySucc hX.2.1 h3 ha)).2.2.2 c hc
    rw [Erdos99Lean.inner_rot_eq_det2]
    change 0 ≤ cross (Erdos99Lean.edgeDir X a) (c - a)
    unfold Erdos99Lean.edgeDir Erdos99Lean.edgeLen
    rw [cross_smul_left]
    positivity
  have hext := inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hXF))
    ⟨hcX, inConvexPosition_diamPoints h c hc⟩
  exact Finset.mem_coe.1 (extremePoints_convexHull_subset hext)

/-- **The core is the set of the corners of F.** -/
theorem core_eq : core A = diamPoints A := by
  refine Finset.Subset.antisymm (fun y hy => ?_) (lex_diam_core h)
  have hXe := eq_diamPoints h hX hr hXF
  rw [← hXe]
  apply mem_of_mem_hull h hX hy
  rw [hXe, ← h.isNormalForm.convexHull_core_eq (lex_diam_core h)]
  exact subset_convexHull ℝ _ (Finset.mem_coe.2 hy)

/-- **P is not a pocket: every side of F is a unit side.** Otherwise the first corner `a` of an added side has one unit neighbour `q`
only, before it on `F`; the stress at `a` then is a multiple of `a - q`, across the way to `o`, and also a positive combination of
vectors `a - y`, `y` a partner of `a`, all nearly in the direction of `a - o`. -/
theorem dist_eq_one_of_isSide {a b : ℝ²} (hs : IsSide (diamPoints A) a b) : dist a b = 1 := by
  by_contra hne
  have hFc := inConvexPosition_diamPoints h
  have hN := nearRound_F h hX hr hXF
  have hcore := core_eq h hX hr hXF
  have hR := hr.big
  have haA := Erdos99Lean.diamPoints_subset A hs.1
  obtain ⟨-, q, hq, haq⟩ := (Erdos99Lean.mem_core A a).1 (hcore ▸ hs.1)
  -- unit neighbours of `a` come before `a`
  have hpred : ∀ y ∈ A, dist a y = 1 → IsSide (diamPoints A) y a := by
    intro y hy hay
    have hyF : y ∈ diamPoints A := hcore ▸ (Erdos99Lean.mem_core A y).2 ⟨hy, a, haA, by rw [dist_comm]; exact hay⟩
    rcases isSide_or_isSide h hX hr hXF hs.1 hyF hay with h1 | h1
    · exact absurd (h1.succ_unique hFc hs ▸ hay) hne
    · exact h1
  have hqa := hpred q hq haq
  obtain ⟨ω, μ, ⟨hω, hμ, -, -, hω0, hμ0, heq⟩, hω1, hμ1⟩ := h.exists_isStrictStress_all
  have hsum : ∑ y ∈ A, ω a y • (a - y) = ω a q • (a - q) := by
    apply Finset.sum_eq_single_of_mem q hq
    intro y hy hyq
    rw [hω0 a haA y hy, zero_smul]
    intro hay
    exact hyq ((hpred y hy hay).pred_unique hFc hqa)
  have hst := heq a haA
  rw [hsum] at hst
  set r := dist a o with hrdef
  have hr1 : R - δ ≤ r := hN.le_dist_corner hs.1
  have hr2 : r ≤ R + δ := hr.outer a haA
  have hao : ‖a - o‖ = r := by rw [hrdef, dist_eq_norm]
  -- `a - q` is nearly orthogonal to `a - o`
  have hdir : |inner ℝ (a - o) (a - q)| ≤ R / 50 := by
    have h1 := hN.abs_inner_dir_le hqa (right_mem_segment ℝ q a)
    have h2 := dist_smul_sideDir hqa.2.2.1
    rw [dist_comm, haq, one_smul] at h2
    rw [h2] at h1
    have h3 : √(δ * R) ≤ R / 100 := by
      rw [Real.sqrt_le_left (by linarith)]
      have := mul_le_mul_of_nonneg_right hr.small (show 0 ≤ R by linarith)
      nlinarith
    linarith
  -- the test vector
  set ν : ℝ² := (a - o) - (R / 50) • (a - q) with hν
  have hqn : ‖a - q‖ = 1 := by rw [← dist_eq_norm]; exact haq
  have hleft : inner ℝ (ω a q • (a - q)) ν ≤ 0 := by
    rw [real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos (hω a haA q hq) ?_
    rw [hν, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hqn, real_inner_comm]
    linarith [(abs_le.1 hdir).2]
  have hterm : ∀ y ∈ A, dist a y = Metric.diam (A : Set ℝ²) → 0 < inner ℝ (a - y) ν := by
    intro y hy hay
    obtain ⟨hs1, -⟩ := inner_partner_le hr.nonneg hr.small hR hr.diam hy hay haA hr1 hr2 (hr.outer y hy) (by rw [dist_self]; norm_num)
    have h1 : a - y = (2 : ℝ) • (a - o) - ((a - o) + (y - o)) := by module
    have h2 := (abs_le.1 (abs_real_inner_le_norm ((a - o) + (y - o)) (a - o))).2
    have h3 : ‖(a - o) + (y - o)‖ * ‖a - o‖ ≤ 3 / 100 * R * r :=
      mul_le_mul hs1 hao.le (norm_nonneg _) (by linarith)
    have h4 := (abs_le.1 (abs_real_inner_le_norm (a - y) (a - q))).2
    rw [hqn, mul_one, ← dist_eq_norm, hay, hr.diam] at h4
    have h5 : inner ℝ (a - y) (a - o) = 2 * r ^ 2 - inner ℝ ((a - o) + (y - o)) (a - o) := by
      conv_lhs => rw [h1]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hao]
    rw [hν, inner_sub_right, real_inner_smul_right, h5]
    have h6 : R / 50 * inner ℝ (a - y) (a - q) ≤ R / 50 * (2 * R) := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h7 : 99 / 100 * R ≤ r := by linarith [hr.small, hr.nonneg]
    have h8 : 99 / 100 * R * (99 / 100 * R) ≤ r * r := mul_self_le_mul_self (by linarith) h7
    have h9 : R * r ≤ R * (101 / 100 * R) := mul_le_mul_of_nonneg_left (by linarith [hr.small, hr.nonneg]) (by linarith)
    nlinarith
  obtain ⟨-, y₀, hy₀, hay₀⟩ := (Erdos99Lean.mem_diamPoints A a).1 hs.1
  have hright : 0 < inner ℝ (∑ y ∈ A, μ a y • (a - y)) ν := by
    rw [sum_inner]
    refine Finset.sum_pos' (fun y hy => ?_) ⟨y₀, hy₀, ?_⟩
    · rw [real_inner_smul_left]
      by_cases hay : dist a y = Metric.diam (A : Set ℝ²)
      · exact mul_nonneg (hμ a haA y hy) (hterm y hy hay).le
      · rw [hμ0 a haA y hy hay, zero_mul]
    · rw [real_inner_smul_left]
      exact mul_pos (hμ1 a haA y₀ hy₀ hay₀) (hterm y₀ hy₀ hay₀)
  rw [← hst] at hright
  linarith

omit h hX hr hXF in
/-- The corners of F are extreme points of the hull of A. -/
theorem mem_hullVertices (hD : 0 < Metric.diam (A : Set ℝ²)) {a : ℝ²} (ha : a ∈ diamPoints A) : a ∈ Erdos99.hullVertices A := by
  obtain ⟨haA, y, hy, hay⟩ := (Erdos99Lean.mem_diamPoints A a).1 ha
  exact Erdos99.mem_hullVertices_of_diam haA hy (dist_pos.1 (by rw [hay]; exact hD)) hay

/-- **All points of A but the two ends are strictly on the left of every side of F** (no free point is outside F or on a side). -/
theorem strict_left {a b p : ℝ²} (hs : IsSide (diamPoints A) a b) (hp : p ∈ A) (hpa : p ≠ a) (hpb : p ≠ b) :
    0 < cross (b - a) (p - a) := by
  have hR := hr.big
  have hD : 0 < Metric.diam (A : Set ℝ²) := by rw [hr.diam]; linarith
  have hab := dist_eq_one_of_isSide h hX hr hXF hs
  have ha := mem_hullVertices hD hs.1
  have hb := mem_hullVertices hD hs.2.1
  have hsep := lex_sep h
  have h1 := hsep p hp a (Erdos99Lean.diamPoints_subset A hs.1) hpa
  have h2 := hsep p hp b (Erdos99Lean.diamPoints_subset A hs.2.1) hpb
  have hFh : diamPoints A ⊆ Erdos99.hullVertices A := fun x hx => mem_hullVertices hD hx
  have hK := Erdos99.convexHull_hullVertices A
  have hpK : p ∈ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
  by_contra hcon
  rcases (not_lt.1 hcon).lt_or_eq with hneg | hzero
  · have hN : NearRound (Erdos99.hullVertices A) o R δ :=
      hr.nearRound (inConvexPosition_hullVertices A) ((three_le_F hX hXF).trans (Finset.card_le_card hFh))
        (Finset.filter_subset _ _) (convexHull_mono (Finset.coe_subset.2 (hXF.trans hFh)))
    have ho : 0 ≤ cross (b - a) (o - a) :=
      cross_nonneg_of_mem_hull hs (convexHull_mono (Finset.coe_subset.2 hXF)
        (hr.inner (Metric.mem_closedBall_self (by linarith [hr.small, hr.nonneg]))))
    rcases hN.cap (by linarith) ha hb hab ho (by rw [hK]; exact hpK) hneg with h3 | h3 <;> linarith
  · -- `p` on the line of the side
    set d := b - a with hd
    have hdn : d 0 ^ 2 + d 1 ^ 2 = 1 := by rw [← norm_sq_eq, hd, ← dist_eq_norm, dist_comm, hab, one_pow]
    set t := inner ℝ (p - a) d with ht
    have hpt : p - a = t • d := by
      have h3 : t = (p - a) 0 * d 0 + (p - a) 1 * d 1 := by rw [ht, inner_eq]
      unfold cross at hzero
      apply ext2
      · rw [PiLp.smul_apply, smul_eq_mul, h3]
        linear_combination (-(p - a) 0) * hdn - d 1 * hzero
      · rw [PiLp.smul_apply, smul_eq_mul, h3]
        linear_combination (-(p - a) 1) * hdn + d 0 * hzero
    have hdn' : ‖d‖ = 1 := by rw [hd, ← dist_eq_norm, dist_comm]; exact hab
    have hpb' : p - b = (t - 1) • d := by
      have h3 : p - b = (p - a) - d := by rw [hd]; abel
      rw [h3, hpt]
      module
    rw [dist_eq_norm, hpt, norm_smul, hdn', mul_one, Real.norm_eq_abs] at h1
    rw [dist_eq_norm, hpb', norm_smul, hdn', mul_one, Real.norm_eq_abs] at h2
    have haK : a ∈ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 (Erdos99Lean.diamPoints_subset A hs.1))
    have hbK : b ∈ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 (Erdos99Lean.diamPoints_subset A hs.2.1))
    have hpe : p = a + t • d := by rw [← hpt]; abel
    have hbe : b = a + d := by rw [hd]; abel
    have hcases : 2 ≤ t ∨ t ≤ -1 := by
      rcases le_abs.1 h1 with h3 | h3
      · rcases le_abs.1 h2 with h4 | h4
        · left; linarith
        · linarith
      · right; linarith
    rcases hcases with h3 | h3
    · have h4 : b ∈ openSegment ℝ a p := by
        refine ⟨1 - t⁻¹, t⁻¹, ?_, by positivity, by ring, ?_⟩
        · rw [sub_pos]
          exact inv_lt_one_of_one_lt₀ (by linarith)
        · rw [hpe, hbe, smul_add, smul_smul, inv_mul_cancel₀ (by linarith)]
          module
      exact hs.2.2.1 ((mem_extremePoints.1 (Erdos99.extreme_of_mem_hullVertices hb)).2 a haK p hpK h4).1
    · have ht1 : 0 < 1 - t := by linarith
      have h4 : a ∈ openSegment ℝ b p := by
        refine ⟨-t / (1 - t), 1 / (1 - t), div_pos (by linarith) ht1, by positivity, ?_, ?_⟩
        · field_simp
          ring
        · rw [hpe, hbe, smul_add, smul_add, smul_smul]
          have h5 : -t / (1 - t) + 1 / (1 - t) = 1 := by field_simp; ring
          have h6 : -t / (1 - t) + 1 / (1 - t) * t = 0 := by field_simp; ring
          calc (-t / (1 - t)) • a + (-t / (1 - t)) • d + ((1 / (1 - t)) • a + (1 / (1 - t) * t) • d)
              = (-t / (1 - t) + 1 / (1 - t)) • a + (-t / (1 - t) + 1 / (1 - t) * t) • d := by module
            _ = a := by rw [h5, h6, one_smul, zero_smul, add_zero]
      exact hs.2.2.1 ((mem_extremePoints.1 (Erdos99.extreme_of_mem_hullVertices ha)).2 b hbK p hpK h4).1.symm

end Lex

end E99Hoop.Close
