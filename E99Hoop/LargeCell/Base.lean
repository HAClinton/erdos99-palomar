module

public import E99Hoop.LargeCell.BaseSat

@[expose] public section

/-!
# E99Hoop, Section 1: what F1 gives along the ultrafilter (Lean push HLARGE)

* `test`: the sides of F and the shares of the exceptional cells give a bounded Lipschitz function nearly the same sum;
* `inner_F`, `inner_exc`, `inner_start`, `inner_end`: inside there are only o(R) sides and ends of strips;
* `ball_F`, `ball_exc`, `ball_start`, `ball_end`: at most `200 w R` of them within w of a point of the circle.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

variable (S : LexSeq)

namespace LexSeq

theorem test {g : ℝ² → ℝ} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ 1) (hL : ∀ x y, |g x - g y| ≤ K * ‖x - y‖) :
    S.Negl (fun k => |∑ p ∈ edgesT (S.A k), g (S.pl k p) - ∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, share X * g (S.pl k p)|) := by
  intro ε hε
  have hK1 : 0 < 4 * (1 + K) := by linarith
  have h0 : 0 < min 1 (ε / (4 * (1 + K))) := lt_min one_pos (by positivity)
  obtain ⟨δ, κ, c, hδ, hδ1, hκ, hc, hc1, hT, hk⟩ := S.sat h0 (min_le_left _ _)
  set ε' := min 1 (ε / (4 * (1 + K))) with hε'
  have hle : 4 * (1 + K) * ε' ≤ ε := by
    have h1 := min_le_right 1 (ε / (4 * (1 + K)))
    rw [le_div_iff₀ hK1] at h1
    linarith
  filter_upwards [hk, S.R_ge (2 * (Real.pi / c) / ε)] with k hk hbig
  obtain ⟨hr, Bad, -, -, h1, h2, -⟩ := hk
  have hR := S.R_pos k
  have hD : 0 < Metric.diam (S.A k : Set ℝ²) := by
    have : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
    linarith
  have h3 : |∑ p ∈ edgesT (S.A k), g (S.pl k p) - ∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, share X * g (S.pl k p)| ≤
      ∑ j ∈ Finset.range (rimM δ), |rimF (S.A k) (S.o k) (S.R k) δ j - rimW (S.A k) (S.o k) (S.R k) δ j| +
        innerW (S.A k) (S.o k) (S.R k) δ + 2 * (K * δ) * (edgesT (S.A k)).card + Real.pi / c :=
    sum_test_le (S.lex k) (S.three k) hT hD hδ hκ hc hc1 hr g hg (by positivity)
      (fun j x hx => (hL _ _).trans (mul_le_mul_of_nonneg_left hx.le hK))
  have h4 := S.card_edgesT_le k
  rw [div_le_iff₀ hε] at hbig
  have h5 : 2 * (K * δ) * ((edgesT (S.A k)).card : ℝ) ≤ 2 * (K * (ε' / 1000)) * (7 * S.R k) :=
    mul_le_mul (by nlinarith) h4 (Nat.cast_nonneg _) (by positivity)
  have h6 : 0 ≤ K * ε' * S.R k := by positivity
  have h7 : 0 ≤ ε' * S.R k := by positivity
  have h8 := mul_le_mul_of_nonneg_right hle hR.le
  nlinarith

/- ### Inside there is little -/

theorem inner_F {r : ℝ} (hr : r < 1) : S.Negl (fun k => (((edgesT (S.A k)).filter (fun p => ‖S.pl k p‖ ≤ r)).card : ℝ)) := by
  have hδ : 0 < 1 - r := by linarith
  obtain ⟨c₀, hc₀, h⟩ := S.round (κ := (1 - r) / 100) (by positivity)
  have hc : 0 < min c₀ ((1 - r) / 100) := lt_min hc₀ (by positivity)
  refine (negl_const (S := S) (Real.pi / min c₀ ((1 - r) / 100))).mono ?_
  filter_upwards [h] with k hk
  have hR := S.R_pos k
  have hD : 0 < Metric.diam (S.A k : Set ℝ²) := by
    have : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
    linarith
  refine le_trans ?_ (card_long_le (S.lex k) (S.three k) hc)
  have hsub : (edgesT (S.A k)).filter (fun p => ‖S.pl k p‖ ≤ r) ⊆
      (edgesT (S.A k)).filter (fun p => min c₀ ((1 - r) / 100) * Metric.diam (S.A k : Set ℝ²) < dist p.1 p.2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨h1, ?_⟩
    by_contra hle
    have h3 : 1 - 3 * (1 - r) / 100 ≤ ‖S.pl k p‖ := le_place_sharp hD le_rfl (min_le_right _ _) (hk.mono (min_le_left _ _)) h1 (not_lt.1 hle)
    linarith
  exact_mod_cast Finset.card_le_card hsub

theorem inner_exc {r : ℝ} (hr : r < 1) : S.Negl (fun k => (((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ r)).card : ℝ)) := by
  intro ε hε
  have h0 : 0 < min 1 (min (ε / 5) (1 - r)) := lt_min one_pos (lt_min (by positivity) (by linarith))
  obtain ⟨δ, κ, c, hδ, hδ1, hκ, hc, hc1, hT, hk⟩ := S.sat h0 (min_le_left _ _)
  have e1 : min 1 (min (ε / 5) (1 - r)) ≤ ε / 5 := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : min 1 (min (ε / 5) (1 - r)) ≤ 1 - r := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hk] with k hk
  obtain ⟨-, Bad, -, -, -, h2, -⟩ := hk
  have hR := S.R_pos k
  have h3 := inner_shares_le (S.lex k) hT (S.o k) (S.R k)
  rw [S.card_exS_filter k (fun p => ‖S.pl k p‖ ≤ r)]
  have h4 : ∑ X ∈ excCells (S.A k), (((ccwSides X).filter (fun p => ‖S.pl k p‖ ≤ r)).card : ℝ) ≤
      5 * ∑ X ∈ excCells (S.A k), ∑ _p ∈ (ccwSides X).filter (fun p => ‖place (S.o k) (S.R k) p‖ ≤ 1 - δ), share X := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    have h5 := fifth_le_share (S.lex k) hX
    have h6 : (((ccwSides X).filter (fun p => ‖S.pl k p‖ ≤ r)).card : ℝ) ≤
        ((ccwSides X).filter (fun p => ‖place (S.o k) (S.R k) p‖ ≤ 1 - δ)).card := by
      refine Nat.cast_le.2 (Finset.card_le_card (Finset.monotone_filter_right _ fun p _ hp => ?_))
      exact le_trans hp (by linarith)
    rw [Finset.sum_const, nsmul_eq_mul]
    have h7 : (0 : ℝ) ≤ ((ccwSides X).filter (fun p => ‖place (S.o k) (S.R k) p‖ ≤ 1 - δ)).card := Nat.cast_nonneg _
    nlinarith
  have h8 := mul_le_mul_of_nonneg_right e1 hR.le
  linarith

/-- The first edges of the strips are sides of F or reversed sides of exceptional cells. -/
theorem card_start_le (k : ℕ) (P : ℝ² → Prop) : (((S.st k).filter (fun p => P (S.pl k p))).card : ℝ) ≤
    ((edgesT (S.A k)).filter (fun p => P (S.pl k p))).card + ((S.exS k).filter (fun x => P (S.pl k x.2))).card := by
  have hsub : (S.st k).filter (fun p => P (S.pl k p)) ⊆ (edgesT (S.A k)).filter (fun p => P (S.pl k p)) ∪
      ((S.exS k).filter (fun x => P (S.pl k x.2))).image (fun x => revDart x.2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    rcases strip_start_cases (S.lex k) (S.three k) (S.mem_st.1 h1) with h3 | ⟨X, hX, h3⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_edgesT.2 h3, h2⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨X, revDart p⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hX, mem_ccwSides.2 h3⟩, ?_⟩, rfl⟩)
      show P (place _ _ (revDart p))
      rw [place_revDart]
      exact h2
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  exact_mod_cast h1

/-- The same count for the last edges, by reversal. -/
theorem card_end_eq_le (k : ℕ) (P : ℝ² → Prop) : (((S.st k).filter (fun p => P (S.pl k (S.fin k p)))).card : ℝ) ≤
    ((S.st k).filter (fun p => P (S.pl k p))).card := by
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (S.rv k) (fun p hp => ?_) (fun p hp q hq hpq => ?_))
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨S.rv_mem h1, ?_⟩)
    rw [S.pl_rv]
    exact h2
  · have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
    rw [← S.rv_rv h1, ← S.rv_rv h2, hpq]

theorem inner_start {r : ℝ} (hr : r < 1) : S.Negl (fun k => (((S.st k).filter (fun p => ‖S.pl k p‖ ≤ r)).card : ℝ)) :=
  ((S.inner_F hr).add (S.inner_exc hr)).mono (Eventually.of_forall fun k => S.card_start_le k (fun y => ‖y‖ ≤ r))

theorem inner_end {r : ℝ} (hr : r < 1) : S.Negl (fun k => (((S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ r)).card : ℝ)) :=
  (S.inner_start hr).mono (Eventually.of_forall fun k => S.card_end_eq_le k (fun y => ‖y‖ ≤ r))

/- ### No concentration on the circle -/

theorem ball_F_sharp (y : ℝ²) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ w)).card : ℝ) ≤ 14 * w * S.R k := by
  filter_upwards [S.R_ge ((Real.pi / w + 1) / w)] with k hk
  have hR := S.R_pos k
  rw [div_le_iff₀ hw] at hk
  have hDR : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
  have hsub : (edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ w) ⊆
      (edgesT (S.A k)).filter (fun p => w * Metric.diam (S.A k : Set ℝ²) < dist p.1 p.2) ∪
        (ccwSides (diamPoints (S.A k))).filter (fun p => dist p.1 (S.o k + S.R k • y) ≤ 2 * w * S.R k) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    by_cases h3 : w * Metric.diam (S.A k : Set ℝ²) < dist p.1 p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h3⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨by rw [ccwSides_diamPoints]; exact h1, ?_⟩)
      have h4 := dist_fst_midpt p
      have h5 : dist (midpt p) (S.o k + S.R k • y) = S.R k * ‖S.pl k p - y‖ := by
        have e : midpt p - (S.o k + S.R k • y) = S.R k • (S.pl k p - y) := by
          show _ = S.R k • ((S.R k)⁻¹ • (midpt p - S.o k) - y)
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
          abel
        rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hR.le]
      have h6 := dist_triangle p.1 (midpt p) (S.o k + S.R k • y)
      have h7 := mul_le_mul_of_nonneg_left h2 hR.le
      rw [hDR] at h3
      linarith
  have h1 : (((edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ w)).card : ℝ) ≤
      ((edgesT (S.A k)).filter (fun p => w * Metric.diam (S.A k : Set ℝ²) < dist p.1 p.2)).card +
        ((ccwSides (diamPoints (S.A k))).filter (fun p => dist p.1 (S.o k + S.R k • y) ≤ 2 * w * S.R k)).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := card_long_le (S.lex k) (S.three k) hw
  have h3 := card_sides_diam_ball_le (S.lex k) (S.o k + S.R k • y) (s := 2 * w * S.R k) (by positivity)
  have h4 := Real.pi_lt_d2
  have h5 : 0 < w * S.R k := by positivity
  nlinarith

theorem ball_F {y : ℝ²} (_hy : ‖y‖ = 1) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ w)).card : ℝ) ≤ 200 * w * S.R k := by
  filter_upwards [S.ball_F_sharp y hw] with k hk
  have h5 : 0 < w * S.R k := mul_pos hw (S.R_pos k)
  linarith

/-- A bump: 1 within w of y, 0 farther than 2w. -/
noncomputable def bmp (y : ℝ²) (w : ℝ) (x : ℝ²) : ℝ := max 0 (1 - max 0 (‖x - y‖ / w - 1))

theorem ball_exc_sharp (y : ℝ²) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((S.exS k).filter (fun x => ‖S.pl k x.2 - y‖ ≤ w)).card : ℝ) ≤ 145 * w * S.R k := by
  have b0 : ∀ x, 0 ≤ bmp y w x := fun x => le_max_left _ _
  have b1 : ∀ x, bmp y w x ≤ 1 := fun x => max_le zero_le_one (by linarith [le_max_left 0 (‖x - y‖ / w - 1)])
  have b2 : ∀ x, ‖x - y‖ ≤ w → bmp y w x = 1 := fun x hx => by
    have h1 : ‖x - y‖ / w - 1 ≤ 0 := by
      have := (div_le_one hw).2 hx
      linarith
    unfold bmp
    rw [max_eq_left h1]
    norm_num
  have b3 : ∀ x, ¬ ‖x - y‖ ≤ 2 * w → bmp y w x = 0 := fun x hx => by
    have h1 : 1 ≤ ‖x - y‖ / w - 1 := by
      have : 2 ≤ ‖x - y‖ / w := (le_div_iff₀ hw).2 (not_le.1 hx).le
      linarith
    unfold bmp
    exact max_eq_left (by linarith [le_max_right 0 (‖x - y‖ / w - 1)])
  have b4 : ∀ x x', |bmp y w x - bmp y w x'| ≤ 1 / w * ‖x - x'‖ := fun x x' => by
    refine (tf_abs_max_sub _ _).trans ?_
    have e1 : 1 - max 0 (‖x - y‖ / w - 1) - (1 - max 0 (‖x' - y‖ / w - 1)) = -(max 0 (‖x - y‖ / w - 1) - max 0 (‖x' - y‖ / w - 1)) := by ring
    rw [e1, abs_neg]
    refine (tf_abs_max_sub _ _).trans ?_
    have e2 : ‖x - y‖ / w - 1 - (‖x' - y‖ / w - 1) = 1 / w * (‖x - y‖ - ‖x' - y‖) := by ring
    rw [e2, abs_mul, abs_of_pos (by positivity : 0 < 1 / w)]
    refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)) (by positivity)
    congr 1
    abel
  filter_upwards [S.test (by positivity) (fun x => abs_le.2 ⟨by linarith [b0 x], b1 x⟩) b4 w hw, S.ball_F_sharp y (by positivity : 0 < 2 * w)] with k h1 h2
  have hR := S.R_pos k
  have h3 : ∑ p ∈ edgesT (S.A k), bmp y w (S.pl k p) ≤ ((edgesT (S.A k)).filter (fun p => ‖S.pl k p - y‖ ≤ 2 * w)).card := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with h
    · exact b1 _
    · rw [b3 _ h]
  have h4 : (((S.exS k).filter (fun x => ‖S.pl k x.2 - y‖ ≤ w)).card : ℝ) ≤
      5 * ∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, share X * bmp y w (S.pl k p) := by
    rw [S.card_exS_filter k (fun p => ‖S.pl k p - y‖ ≤ w), Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    rw [Finset.card_filter, Finset.mul_sum]
    push_cast
    refine Finset.sum_le_sum fun p _ => ?_
    have h5 := fifth_le_share (S.lex k) hX
    split_ifs with h
    · rw [b2 _ h]
      linarith
    · have := mul_nonneg (by linarith : 0 ≤ share X) (b0 (S.pl k p))
      linarith
  have h6 := (abs_le.1 h1).1
  linarith

theorem ball_exc {y : ℝ²} (_hy : ‖y‖ = 1) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((S.exS k).filter (fun x => ‖S.pl k x.2 - y‖ ≤ w)).card : ℝ) ≤ 200 * w * S.R k := by
  filter_upwards [S.ball_exc_sharp y hw] with k hk
  have h5 : 0 < w * S.R k := mul_pos hw (S.R_pos k)
  linarith

theorem ball_start {y : ℝ²} (_hy : ‖y‖ = 1) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((S.st k).filter (fun p => ‖S.pl k p - y‖ ≤ w)).card : ℝ) ≤ 200 * w * S.R k := by
  filter_upwards [S.ball_exc_sharp y hw, S.ball_F_sharp y hw] with k h1 h2
  have h3 := S.card_start_le k (fun z => ‖z - y‖ ≤ w)
  have h5 : 0 < w * S.R k := mul_pos hw (S.R_pos k)
  linarith

theorem ball_end {y : ℝ²} (hy : ‖y‖ = 1) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in U, (((S.st k).filter (fun p => ‖S.pl k (S.fin k p) - y‖ ≤ w)).card : ℝ) ≤ 200 * w * S.R k := by
  filter_upwards [S.ball_start hy hw] with k h1
  exact (S.card_end_eq_le k (fun z => ‖z - y‖ ≤ w)).trans h1

end LexSeq

end E99Hoop.LargeC
