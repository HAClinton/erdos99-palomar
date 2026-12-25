module

public import E99Hoop.LargeCell.CaseShort

@[expose] public section

/-!
# E99Hoop, Section 1: one large cell (Lean push HLARGE, helper CASEA): a cell with cR sides fills the disk (Lemma 1.18 (A))

If the exceptional cells aren't all small, there is c > 0 such that along `U` some exceptional cell X has more than cR sides. Then:

* `ca_corners_far`: every corner x of X is near the circle. Else the walk lemma for the distance to x gives a positive share of R sides of X in a
  disk inside the open unit disk, against `LexSeq.inner_exc`.
* X has two corners at distance at least `c₁ R`; their midpoint is in the hull of X and inside the disk by about `c₁²/8`. The sides of X are
  short (unit, or a side of F), so the hull contains the disk of radius `(1 - η) R`: a segment from the midpoint to a point outside the hull would
  meet a side of X inside the disk, so X would have a corner inside (`ca_ball_subset`).
* So the perimeter of X is at least `2π (1 - η) R`, and all its sides but one are unit: X has nearly as many sides as F (`large_or_small`).

No limit body is needed.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

/-- The midpoint of two far points of a disk is inside. -/
theorem ca_midpoint_inside {x y o : ℝ²} {R ε c : ℝ} (hR : 0 < R) (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε) (hεc : ε ≤ c ^ 2 / 48)
    (hx : dist x o ≤ (1 + ε) * R) (hy : dist y o ≤ (1 + ε) * R) (hxy : c * R ≤ dist x y) :
    dist (midpoint ℝ x y) o ≤ (1 - c ^ 2 / 16) * R := by
  have h1 := parallelogram_law_with_norm ℝ (x - o) (y - o)
  have e1 : x - o + (y - o) = (2 : ℝ) • (midpoint ℝ x y - o) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [e1, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm] at h1
  have h2 : dist x o ^ 2 ≤ ((1 + ε) * R) ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
  have h3 : dist y o ^ 2 ≤ ((1 + ε) * R) ^ 2 := pow_le_pow_left₀ dist_nonneg hy 2
  have h4 : (c * R) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ (by positivity) hxy 2
  have hcc : c ^ 2 ≤ 1 := by nlinarith
  have h5 : (1 + ε) * (1 + ε) - c ^ 2 / 4 ≤ (1 - c ^ 2 / 16) * (1 - c ^ 2 / 16) := by nlinarith [sq_nonneg (c ^ 2)]
  have h6 := mul_le_mul_of_nonneg_right h5 (mul_pos hR hR).le
  have h7 : 0 ≤ (1 - c ^ 2 / 16) * R := mul_nonneg (by linarith) hR.le
  refine abs_le_of_sq_le_sq' ?_ h7 |>.2
  linarith

variable (S : LexSeq)

/-- **Every corner of a cell with at least cR sides is near the circle.** -/
theorem ca_corners_far {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∀ᶠ k in U, ∀ X ∈ excCells (S.A k),
    (∀ x ∈ X, ∃ y ∈ X, c * S.R k ≤ dist y x) → ∀ x ∈ X, (1 - ε) * S.R k < dist x (S.o k) := by
  set ρ := min c (ε / 4) with hρ
  have hρ0 : 0 < ρ := lt_min hc (by positivity)
  filter_upwards [S.inner_exc (r := 1 - ε / 2) (by linarith) (ρ / 2) (by positivity), S.R_ge (2 / ε)] with k hk hR1 X hX hfar x hx
  by_contra hno
  push Not at hno
  have hR := S.R_pos k
  have hRε : 2 ≤ ε * S.R k := by rwa [div_le_iff₀ hε, mul_comm] at hR1
  have hcell := isCell_of_exc hX
  obtain ⟨y, hy, hxy⟩ := hfar x hx
  have h1 := ca_walk hcell.2.1 hcell.three_le (IsCell.card_added_le_one (S.lex k) hcell) (f := fun z => dist z x)
    (fun z w => abs_dist_sub_le z w x) hx hy (α := 0) (β := ρ * S.R k) (by simp)
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le).trans hxy)
  have h2 : (((ccwSides X).filter (fun p => 0 - 1 / 2 ≤ dist (midpt p) x ∧ dist (midpt p) x ≤ ρ * S.R k + 1 / 2)).card : ℝ) ≤
      (((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ 1 - ε / 2)).card : ℝ) := by
    norm_cast
    refine Finset.card_le_card_of_injOn (fun p => ⟨X, p⟩) ?_ ?_
    · intro p hp
      obtain ⟨hp1, -, hp2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hX, hp1⟩, ?_⟩)
      show ‖place (S.o k) (S.R k) p‖ ≤ 1 - ε / 2
      rw [norm_place hR, div_le_iff₀ hR]
      have h3 := dist_triangle (midpt p) x (S.o k)
      have h4 : ρ * S.R k ≤ ε / 4 * S.R k := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
      linarith
    · intro p _ q _ he
      simpa using he
  have h5 : 0 < ρ * S.R k := by positivity
  linarith

/-- The perimeter of a cell is at most the number of its sides plus the length of its added side. -/
theorem ca_perimeter_le {n : ℕ} {A X : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hX : IsCell A X) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hs : ∀ p ∈ ccwSides X, dist p.1 p.2 ≤ ℓ) : ∑ p ∈ ccwSides X, dist p.1 p.2 ≤ X.card + ℓ := by
  have h1 : ∑ p ∈ ccwSides X, dist p.1 p.2 ≤ ∑ p ∈ ccwSides X, (1 + if dist p.1 p.2 ≠ 1 then ℓ else 0) := by
    refine Finset.sum_le_sum fun p hp => ?_
    split_ifs with hd
    · linarith [hs p hp]
    · push Not at hd
      linarith
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, card_ccwSides hX.2.1 hX.three_le, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  have h2 : ((addedSides X).card : ℝ) ≤ 1 := by exact_mod_cast IsCell.card_added_le_one h hX
  have h3 := mul_le_mul_of_nonneg_right h2 hℓ
  rw [one_mul] at h3
  exact add_le_add le_rfl h3

/-- **Lemma 1.18 (A):** along `U` one cell is nearly the whole disk, or all exceptional cells are small. -/
theorem large_or_small (hF : ShortSides S) {κ : ℝ} (hκ : 0 < κ) :
    (∀ᶠ k in U, ∃ P, LargeCell κ (S.A k) (S.o k) P) ∨ SmallCells S := by
  by_cases hsmall : SmallCells S
  · exact Or.inr hsmall
  left
  unfold SmallCells at hsmall
  simp only [not_forall] at hsmall
  obtain ⟨c, hc, hno⟩ := hsmall
  rw [not_eventually_U] at hno
  have hpi := Real.pi_pos
  set c₁ := min (c / (2 * Real.pi)) 1 with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by positivity) one_pos
  have hc₁1 : c₁ ≤ 1 := min_le_right _ _
  set η := min (κ / 4) (c₁ ^ 2 / 16) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hηκ : η ≤ κ / 4 := min_le_left _ _
  have hηc : η ≤ c₁ ^ 2 / 16 := min_le_right _ _
  have hcc : c₁ ^ 2 ≤ 1 := by nlinarith
  set ε := η / 3 with hε
  have hε0 : 0 < ε := by positivity
  filter_upwards [hno, ca_corners_far S hc₁0 hε0, hF ε hε0, S.ball hε0, S.R_ge (1 / ε)] with k hk hfar hshort hball hR1
  push Not at hk
  obtain ⟨X, hX, hcard⟩ := hk
  have hR := S.R_pos k
  have hRε : 1 ≤ ε * S.R k := by rwa [div_le_iff₀ hε0, mul_comm] at hR1
  have hcell := isCell_of_exc hX
  have hconv := hcell.2.1
  have h3 := hcell.three_le
  have hXA : ∀ x ∈ X, x ∈ S.A k := fun x hx => Erdos99Lean.core_subset _ (hcell.1 hx)
  have hsep : ∀ p ∈ ccwSides X, 1 ≤ dist p.1 p.2 := by
    intro p hp
    have hp' := mem_ccwSides.1 hp
    exact lex_sep (S.lex k) _ (hXA _ hp'.1) _ (hXA _ hp'.2.1) hp'.2.2.1
  have hside : ∀ p ∈ ccwSides X, dist p.1 p.2 ≤ ε * S.R k := by
    intro p hp
    by_cases hd : dist p.1 p.2 = 1
    · rw [hd]; exact hRε
    · exact hshort p (mem_edgesT.2 (IsCell.added_edgeT (S.lex k) hcell (mem_ccwSides.1 hp) hd).1)
  have hfar1 : ∀ x ∈ X, ∃ y ∈ X, c₁ * S.R k ≤ dist y x := by
    intro x _
    obtain ⟨y, hy, hxy⟩ := ca_exists_far hconv h3 hsep x
    refine ⟨y, hy, le_trans ?_ hxy⟩
    calc c₁ * S.R k ≤ c / (2 * Real.pi) * S.R k := mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le
      _ = c * S.R k / (2 * Real.pi) := by ring
      _ ≤ X.card / (2 * Real.pi) := div_le_div_of_nonneg_right hcard.le (by positivity)
  have hcor := hfar X hX hfar1
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  obtain ⟨y, hy, hxy⟩ := hfar1 x hx
  have hmid := ca_midpoint_inside hR hc₁0 hc₁1 hε0 (by linarith) (hball y (hXA y hy)) (hball x (hXA x hx)) hxy
  have hsub : Metric.closedBall (S.o k) ((1 - η) * S.R k) ⊆ convexHull ℝ (X : Set ℝ²) := by
    refine ca_ball_subset hconv h3 hside (fun z hz => ?_)
      ((convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hy)) (subset_convexHull ℝ _ (Finset.mem_coe.2 hx)))
      (hmid.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le))
    have h4 := hcor z hz
    have h5 : η * S.R k = 3 * (ε * S.R k) := by rw [hε]; ring
    linarith
  have hper := ca_perimeter hconv h3 (mul_nonneg (by linarith) hR.le) hsub
  have hper2 := ca_perimeter_le (S.lex k) hcell (by positivity) hside
  have hq := (S.lex k).card_edgesT_le_pi_mul_diam
  have hD : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
  have hD2 : Metric.diam (S.A k : Set ℝ²) / 2 = S.R k := rfl
  refine ⟨Erdos99.cVerts X, ?_, inConvexPosition_iff.1 hconv, ?_, ?_, ?_⟩
  · rw [← cInterior_eq]
    exact hcell.2.2
  · intro z hz
    obtain ⟨w, rfl⟩ := Erdos99.toC.surjective z
    rw [Metric.mem_closedBall, LinearIsometryEquiv.dist_map, hD2] at hz
    exact (Erdos99Lean.toC_mem_convexHull_iff X w).2
      (hsub (Metric.mem_closedBall.2 (hz.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le))))
  · intro z hz
    rw [Metric.mem_closedBall, hD2]
    exact (hball z (Finset.mem_coe.1 hz)).trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  · have h6 : (Erdos99.cVerts X).card = X.card := by
      unfold Erdos99.cVerts
      exact Finset.card_image_of_injective _ Erdos99.toC.injective
    rw [h6]
    rw [hD] at hq ⊢
    have h7 : Real.pi * (η * S.R k) ≤ 3.15 * (η * S.R k) := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by positivity)
    have h8 : η * S.R k ≤ κ / 4 * S.R k := mul_le_mul_of_nonneg_right hηκ hR.le
    have h9 : η * S.R k = 3 * (ε * S.R k) := by rw [hε]; ring
    linarith

end E99Hoop.LargeC
