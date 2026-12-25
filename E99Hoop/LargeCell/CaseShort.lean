module

public import E99Hoop.LargeCell.Base
public import E99Hoop.LargeCell.CaseWalk

@[expose] public section

/-!
# E99Hoop, Section 1: one large cell (Lean push HLARGE, helper CASEA): the sides of F are short (Lemma 1.18, first part)

Suppose a side v → w of F is longer than cR. All corners of F are on its left, and so are their diametral partners, which are nearly opposite: so
all corners have distance at most (that of the side) + o(1) from the diameter parallel to vw, and are away from the band
`|⟨u, y⟩| ≤ 2c/5` across the middle of vw (`ca_corner_band`; u the direction of vw). So few sides of F have their midpoint in the band. But the
cell that has the side vw walks from v to w across the band in unit steps, which gives at least 3cR/10 sides, each of share at least 1/5. That
contradicts `LexSeq.test` for a function of `⟨u, y⟩`, with u the limit direction along `U`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

theorem ca_abs_cross_le {u z : ℝ²} (hu : ‖u‖ = 1) : |cross u z| ≤ ‖z‖ := by
  rw [← inner_J_left]
  have := abs_real_inner_le_norm (J u) z
  rwa [norm_J, hu, one_mul] at this

theorem ca_abs_inner_le {u z : ℝ²} (hu : ‖u‖ = 1) : |(inner ℝ u z : ℝ)| ≤ ‖z‖ := by
  have := abs_real_inner_le_norm u z
  rwa [hu, one_mul] at this

theorem ca_norm_sq {u : ℝ²} (hu : ‖u‖ = 1) (z : ℝ²) : ‖z‖ ^ 2 = (inner ℝ u z) ^ 2 + (cross u z) ^ 2 := by
  have h := norm_sq_split z hu
  rw [inner_neg_J, cross_swap, real_inner_comm] at h
  linarith [neg_sq (cross u z)]

/-- The arithmetic of `ca_corner_band`. -/
theorem ca_num {a b q s t κ c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hκ : κ = c ^ 2 / 1000)
    (ha1 : (1 - κ) ^ 2 ≤ a ^ 2 + q ^ 2) (ha2 : a ^ 2 + q ^ 2 ≤ (1 + κ) ^ 2)
    (hb1 : (1 - κ) ^ 2 ≤ b ^ 2 + q ^ 2) (hb2 : b ^ 2 + q ^ 2 ≤ (1 + κ) ^ 2) (hab : c ≤ b - a)
    (hs1 : q ≤ s) (hs2 : s ≤ κ - q) (ht : (1 - κ) ^ 2 ≤ t ^ 2 + s ^ 2) :
    a ≤ -(49 / 100 * c) ∧ 49 / 100 * c ≤ b ∧ 47 / 100 * c ≤ |t| := by
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hcc : c ^ 2 ≤ 1 := by nlinarith
  have hκ1 : κ ≤ 1 / 1000 := by rw [hκ]; linarith
  have h1 : (b - a) * (b + a) ≤ 4 * κ := by nlinarith
  have h2 : -(4 * κ) ≤ (b - a) * (b + a) := by nlinarith
  have h3 : b + a ≤ c / 200 := by
    by_contra hh
    push Not at hh
    have : c * (c / 200) < (b - a) * (b + a) := by
      have : c * (c / 200) < c * (b + a) := mul_lt_mul_of_pos_left hh hc
      have : c * (b + a) ≤ (b - a) * (b + a) := mul_le_mul_of_nonneg_right hab (by linarith [div_pos hc (by norm_num : (0 : ℝ) < 200)])
      linarith
    rw [hκ] at h1
    nlinarith [sq_pos_of_pos hc]
  have h4 : -(c / 200) ≤ b + a := by
    by_contra hh
    push Not at hh
    have : c * (c / 200) < (b - a) * (-(b + a)) := by
      have h5 : c * (c / 200) < c * (-(b + a)) := mul_lt_mul_of_pos_left (by linarith) hc
      have h6 : c * (-(b + a)) ≤ (b - a) * (-(b + a)) :=
        mul_le_mul_of_nonneg_right hab (by linarith [div_pos hc (by norm_num : (0 : ℝ) < 200)])
      linarith
    rw [hκ] at h2
    nlinarith [sq_pos_of_pos hc]
  have hb : 49 / 100 * c ≤ b := by linarith
  refine ⟨by linarith, hb, ?_⟩
  have hb3 : (49 / 100 * c) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
  have hq1 : |q| ≤ 1 + κ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) (by linarith)
  have hsq : |s| ≤ |q| + κ := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le q]
    · linarith [neg_abs_le q]
  have hs3 : s ^ 2 ≤ (|q| + κ) ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg _) hsq 2
  have hs4 : (|q| + κ) ^ 2 ≤ q ^ 2 + 3 * κ := by
    have : (|q| + κ) ^ 2 = q ^ 2 + 2 * |q| * κ + κ ^ 2 := by rw [add_sq, sq_abs]
    rw [this]
    have h8 : |q| * κ ≤ (1 + κ) * κ := mul_le_mul_of_nonneg_right hq1 hκ0.le
    have h9 : κ * κ ≤ 1 / 1000 * κ := mul_le_mul_of_nonneg_right hκ1 hκ0.le
    linarith
  have ht2 : (47 / 100 * c) ^ 2 ≤ t ^ 2 := by
    have h7 : t ^ 2 ≥ (49 / 100 * c) ^ 2 - 7 * κ := by linarith
    rw [hκ] at h7
    nlinarith [sq_pos_of_pos hc]
  rw [← sq_abs t] at ht2
  exact (sq_le_sq₀ (by positivity) (abs_nonneg t)).1 ht2

/-- **All corners of F are away from the band across a long side.** Places are scaled by R about o; `u'` is near the direction of the side. -/
theorem ca_corner_band {A : Finset ℝ²} {o : ℝ²} {R c κ : ℝ} (hR : 0 < R) (hc : 0 < c) (hc1 : c ≤ 1) (hκ : κ = c ^ 2 / 1000)
    (hcor : ∀ v ∈ diamPoints A, (1 - κ) * R ≤ dist v o ∧ dist v o ≤ (1 + κ) * R)
    (hpar : ∀ v ∈ A, ∀ w ∈ A, dist v w = Metric.diam (A : Set ℝ²) → ‖(v - o) + (w - o)‖ ≤ κ * R)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hvw : c * R ≤ dist v w) {u' : ℝ²} (hu' : ‖sideDir v w - u'‖ ≤ c / 100) :
    inner ℝ u' (v - o) ≤ -(45 / 100 * c * R) ∧ 45 / 100 * c * R ≤ inner ℝ u' (w - o) ∧
      ∀ x ∈ diamPoints A, 45 / 100 * c * R ≤ |(inner ℝ u' (x - o) : ℝ)| := by
  obtain ⟨hv, hw, hne, hleft⟩ := hs
  set u := sideDir v w with hudef
  have hu : ‖u‖ = 1 := norm_sideDir hne
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 / 1000 := by rw [hκ]; nlinarith
  set y : ℝ² → ℝ² := fun x => R⁻¹ • (x - o) with hy
  have hyn : ∀ x, ‖y x‖ = dist x o / R := by
    intro x
    simp only [hy]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, ← dist_eq_norm]
    field_simp
  have hyc : ∀ x ∈ diamPoints A, 1 - κ ≤ ‖y x‖ ∧ ‖y x‖ ≤ 1 + κ := by
    intro x hx
    rw [hyn, le_div_iff₀ hR, div_le_iff₀ hR]
    exact hcor x hx
  have hys : ∀ x ∈ diamPoints A, (1 - κ) ^ 2 ≤ (inner ℝ u (y x)) ^ 2 + (cross u (y x)) ^ 2 ∧
      (inner ℝ u (y x)) ^ 2 + (cross u (y x)) ^ 2 ≤ (1 + κ) ^ 2 := by
    intro x hx
    rw [← ca_norm_sq hu]
    exact ⟨pow_le_pow_left₀ (by linarith) (hyc x hx).1 2, pow_le_pow_left₀ (norm_nonneg _) (hyc x hx).2 2⟩
  have hysub : ∀ x x', y x - y x' = R⁻¹ • (x - x') := by
    intro x x'
    simp only [hy]
    module
  have hu_c : ∀ z, cross u z = ‖w - v‖⁻¹ * cross (w - v) z := by
    intro z
    rw [hudef, sideDir, cross_smul_left]
  have hcrossv : ∀ x ∈ diamPoints A, cross u (y v) ≤ cross u (y x) := by
    intro x hx
    have h1 : cross u (y x) = cross u (y v) + cross u (y x - y v) := by rw [← cross_add_right]; congr 1; abel
    rw [h1, hysub, cross_smul_right R⁻¹ u (x - v), hu_c (x - v)]
    have h2 : 0 ≤ cross (w - v) (x - v) := hleft x hx
    have : 0 ≤ R⁻¹ * (‖w - v‖⁻¹ * cross (w - v) (x - v)) := by positivity
    linarith
  have hcw : cross u (y w) = cross u (y v) := by
    have h1 : cross u (y w) = cross u (y v) + cross u (y w - y v) := by rw [← cross_add_right]; congr 1; abel
    rw [h1, hysub, cross_smul_right R⁻¹ u (w - v), hu_c (w - v), cross_self]
    ring
  have hiw : c ≤ inner ℝ u (y w) - inner ℝ u (y v) := by
    rw [← inner_sub_right, hysub, inner_smul_right, ← dist_smul_sideDir hne, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    rw [one_pow, mul_one, inv_mul_eq_div, le_div_iff₀ hR]
    exact hvw
  have key : ∀ x ∈ diamPoints A, inner ℝ u (y v) ≤ -(49 / 100 * c) ∧ 49 / 100 * c ≤ inner ℝ u (y w) ∧ 47 / 100 * c ≤ |(inner ℝ u (y x) : ℝ)| := by
    intro x hx
    obtain ⟨hxA, x', hx'A, hxx'⟩ := Finset.mem_filter.1 hx
    have hx' : x' ∈ diamPoints A := Finset.mem_filter.2 ⟨hx'A, x, hxA, by rw [dist_comm]; exact hxx'⟩
    have h1 : ‖y x + y x'‖ ≤ κ := by
      have : y x + y x' = R⁻¹ • ((x - o) + (x' - o)) := by simp only [hy]; module
      rw [this, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div, div_le_iff₀ hR]
      exact hpar x hxA x' hx'A hxx'
    have h2 := (abs_le.1 ((ca_abs_cross_le (z := y x + y x') hu).trans h1)).2
    rw [cross_add_right] at h2
    have h3 := hcrossv x' hx'
    have hw' := hys w hw
    rw [hcw] at hw'
    exact ca_num hc hc1 hκ (hys v hv).1 (hys v hv).2 hw'.1 hw'.2 hiw (hcrossv x hx) (by linarith) (hys x hx).1
  have hclose : ∀ x ∈ diamPoints A, |(inner ℝ u (y x) : ℝ) - inner ℝ u' (y x)| ≤ 2 / 100 * c := by
    intro x hx
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := (hyc x hx).2
    calc ‖u - u'‖ * ‖y x‖ ≤ (c / 100) * (1 + κ) := mul_le_mul hu' this (norm_nonneg _) (by positivity)
      _ ≤ 2 / 100 * c := by nlinarith
  have hsc : ∀ x, (inner ℝ u' (x - o) : ℝ) = R * inner ℝ u' (y x) := by
    intro x
    simp only [hy]
    rw [inner_smul_right, mul_inv_cancel_left₀ hR.ne']
  obtain ⟨k1, k2, -⟩ := key v hv
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [hsc]
    have := (abs_le.1 (hclose v hv)).1
    have h5 : (inner ℝ u' (y v) : ℝ) ≤ -(45 / 100 * c) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hR.le]
  · rw [hsc]
    have := (abs_le.1 (hclose w hw)).2
    have h5 : 45 / 100 * c ≤ (inner ℝ u' (y w) : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hR.le]
  · rw [hsc, abs_mul, abs_of_pos hR]
    have h5 := (key x hx).2.2
    have h6 := abs_sub_abs_le_abs_sub (inner ℝ u (y x) : ℝ) (inner ℝ u' (y x))
    have h7 := hclose x hx
    have h8 : 45 / 100 * c ≤ |(inner ℝ u' (y x) : ℝ)| := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h8 hR.le]

/-- The test function: 1 on the band `|⟨u, y⟩| ≤ c/5`, 0 outside the band `|⟨u, y⟩| < 2c/5`. -/
noncomputable def caBump (u : ℝ²) (c : ℝ) (y : ℝ²) : ℝ := max 0 (min 1 (2 - 5 / c * |(inner ℝ u y : ℝ)|))

theorem caBump_nonneg (u : ℝ²) (c : ℝ) (y : ℝ²) : 0 ≤ caBump u c y := le_max_left _ _

theorem caBump_le_one (u : ℝ²) (c : ℝ) (y : ℝ²) : caBump u c y ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem caBump_eq_one {u : ℝ²} {c : ℝ} {y : ℝ²} (hc : 0 < c) (h : |(inner ℝ u y : ℝ)| ≤ c / 5) : caBump u c y = 1 := by
  have h1 : 5 / c * |(inner ℝ u y : ℝ)| ≤ 1 := by
    calc 5 / c * |(inner ℝ u y : ℝ)| ≤ 5 / c * (c / 5) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by field_simp
  unfold caBump
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem caBump_eq_zero {u : ℝ²} {c : ℝ} {y : ℝ²} (hc : 0 < c) (h : 2 * c / 5 ≤ |(inner ℝ u y : ℝ)|) : caBump u c y = 0 := by
  have h1 : 2 ≤ 5 / c * |(inner ℝ u y : ℝ)| := by
    calc 2 = 5 / c * (2 * c / 5) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  unfold caBump
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem caBump_lip {u : ℝ²} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c) (x y : ℝ²) : |caBump u c x - caBump u c y| ≤ 5 / c * ‖x - y‖ := by
  unfold caBump
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  have h1 : 2 - 5 / c * |(inner ℝ u x : ℝ)| - (2 - 5 / c * |(inner ℝ u y : ℝ)|) = 5 / c * (|(inner ℝ u y : ℝ)| - |(inner ℝ u x : ℝ)|) := by ring
  rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 5 / c)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← inner_sub_right, norm_sub_rev]
  exact ca_abs_inner_le hu

variable (S : LexSeq)

theorem ca_inner_pl (k : ℕ) (u : ℝ²) (p : ℝ² × ℝ²) : (inner ℝ u (S.pl k p) : ℝ) = (S.R k)⁻¹ * inner ℝ u (midpt p - S.o k) := by
  unfold LexSeq.pl place
  rw [inner_smul_right]

/-- A long side of F belongs to an exceptional cell. -/
theorem ca_exists_exc {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {v w : ℝ²} (hs : IsEdgeT A v w) (hd : dist v w ≠ 1) :
    ∃ X ∈ excCells A, v ∈ X ∧ w ∈ X := by
  have hdart : (v, w) ∈ innerDarts A := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨lex_diam_core h hs.1, lex_diam_core h hs.2.1⟩, Or.inr hs, edgeT_asymm h hn hs⟩
  obtain ⟨X, ⟨hX, hside⟩, -⟩ := exists_unique_cell h hn hdart
  refine ⟨X, Finset.mem_filter.2 ⟨hX, ?_⟩, hside.1, hside.2.1⟩
  have hadd : (v, w) ∈ addedSides X := mem_addedSides.2 ⟨hside, hd⟩
  rcases wt_cases h (mem_cells.1 hX) with ⟨h0, -, -⟩ | ⟨-, h3, hw⟩
  · rw [h0] at hadd
    exact absurd hadd (Finset.notMem_empty _)
  · rw [hw]
    omega

/-- **The sides of F are short** (Lemma 1.18, first part). -/
theorem shortSides : ShortSides S := by
  suffices hmain : ∀ c > 0, c ≤ 1 → ∀ᶠ k in U, ∀ p ∈ edgesT (S.A k), dist p.1 p.2 ≤ c * S.R k by
    intro c hc
    filter_upwards [hmain (min c 1) (lt_min hc one_pos) (min_le_right _ _)] with k hk p hp
    exact (hk p hp).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (S.R_pos k).le)
  intro c hc hc1
  by_contra hno
  rw [not_eventually_U] at hno
  have hno' : ∀ᶠ k in U, ∃ p : ℝ² × ℝ², p ∈ edgesT (S.A k) ∧ c * S.R k < dist p.1 p.2 := by
    filter_upwards [hno] with k hk
    push Not at hk
    exact hk
  obtain ⟨p, hp⟩ := hno'.choice
  have hsph : ∀ᶠ k in U, sideDir (p k).1 (p k).2 ∈ Metric.sphere (0 : ℝ²) 1 := by
    filter_upwards [hp] with k hk
    rw [mem_sphere_zero_iff_norm]
    exact norm_sideDir (mem_edgesT.1 hk.1).2.2.1
  obtain ⟨u, hu, hlim⟩ := exists_lim_U (isCompact_sphere (0 : ℝ²) 1) hsph
  rw [mem_sphere_zero_iff_norm] at hu
  have hκ : (0 : ℝ) < c ^ 2 / 1000 := by positivity
  have hnear : ∀ᶠ k in U, ‖sideDir (p k).1 (p k).2 - u‖ ≤ c / 100 := by
    filter_upwards [hlim (Metric.closedBall_mem_nhds u (by positivity : 0 < c / 100))] with k hk
    rw [← dist_eq_norm]
    exact hk
  have htest := S.test (g := caBump u c) (K := 5 / c) (by positivity)
    (fun x => by rw [abs_of_nonneg (caBump_nonneg _ _ _)]; exact caBump_le_one _ _ _) (caBump_lip hu hc) (c / 100) (by positivity)
  have hfalse : ∀ᶠ k in U, False := by
    filter_upwards [hp, hnear, htest, S.corner hκ, S.partner hκ, S.R_ge (10 / c), S.R_ge (100 / c * (Real.pi / (c / 20)))]
      with k hpk hnk ht hcor hpar hR1 hR2
    have hR := S.R_pos k
    have hRc : 10 ≤ c * S.R k := by rwa [div_le_iff₀ hc, mul_comm] at hR1
    have hRc2 : Real.pi / (c / 20) ≤ c / 100 * S.R k := by
      have := mul_le_mul_of_nonneg_left hR2 (by positivity : 0 ≤ c / 100)
      calc Real.pi / (c / 20) = c / 100 * (100 / c * (Real.pi / (c / 20))) := by field_simp
        _ ≤ _ := this
    have hs := mem_edgesT.1 hpk.1
    obtain ⟨b1, b2, b3⟩ := ca_corner_band hR hc hc1 rfl hcor hpar hs hpk.2.le hnk
    -- the sides of F
    have hF : ∑ q ∈ edgesT (S.A k), caBump u c (S.pl k q) ≤ c / 100 * S.R k := by
      refine le_trans ?_ hRc2
      have h1 := card_long_sides_le (S.lex k) (S.three k) (ε := c / 20) (by positivity)
      rw [ccwSides_diamPoints] at h1
      refine le_trans ?_ h1
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_le_sum fun q hq => ?_
      split_ifs with hl
      · exact caBump_le_one _ _ _
      · refine (caBump_eq_zero hc ?_).le
        have h2 : dist q.1 q.2 ≤ c / 10 * S.R k := by
          push Not at hl
          have : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
          rw [this] at hl
          linarith
        have h3 := b3 q.1 (mem_edgesT.1 hq).1
        have h4 : midpt q - S.o k = (q.1 - S.o k) + (1 / 2 : ℝ) • (q.2 - q.1) := by unfold midpt; module
        have h5 : |(inner ℝ u ((1 / 2 : ℝ) • (q.2 - q.1)) : ℝ)| ≤ c / 20 * S.R k := by
          refine (ca_abs_inner_le hu).trans ?_
          rw [norm_smul, ← dist_eq_norm, dist_comm, Real.norm_of_nonneg (by norm_num)]
          linarith
        have h6 : 4 / 10 * c * S.R k ≤ |(inner ℝ u (midpt q - S.o k) : ℝ)| := by
          rw [h4, inner_add_right]
          have := abs_sub_abs_le_abs_sub (inner ℝ u (q.1 - S.o k) : ℝ) (-inner ℝ u ((1 / 2 : ℝ) • (q.2 - q.1)))
          rw [abs_neg, sub_neg_eq_add] at this
          linarith
        rw [ca_inner_pl, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div, le_div_iff₀ hR]
        linarith
    -- the cell on the long side
    have hE : 6 / 100 * c * S.R k ≤ ∑ X ∈ excCells (S.A k), ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q) := by
      obtain ⟨X, hX, hvX, hwX⟩ := ca_exists_exc (S.lex k) (S.three k) hs (by linarith [hpk.2])
      have hcell := isCell_of_exc hX
      have h1 : ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q) ≤
          ∑ X ∈ excCells (S.A k), ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q) :=
        Finset.single_le_sum (f := fun X => ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q))
          (fun Y hY => Finset.sum_nonneg fun q _ => mul_nonneg (share_nonneg (S.lex k) (isCell_of_exc hY)) (caBump_nonneg _ _ _)) hX
      refine le_trans ?_ h1
      have h2 := ca_walk hcell.2.1 hcell.three_le (IsCell.card_added_le_one (S.lex k) hcell) (f := fun x => (inner ℝ u (x - S.o k) : ℝ))
        (fun x y => by
          rw [← inner_sub_right, sub_sub_sub_cancel_right, dist_eq_norm]
          exact ca_abs_inner_le hu) hvX hwX (α := -(15 / 100 * c * S.R k)) (β := 15 / 100 * c * S.R k)
        (by linarith) (by linarith)
      set T := (ccwSides X).filter (fun q => -(15 / 100 * c * S.R k) - 1 / 2 ≤ inner ℝ u (midpt q - S.o k) ∧
        inner ℝ u (midpt q - S.o k) ≤ 15 / 100 * c * S.R k + 1 / 2) with hT
      have h3 : ∑ q ∈ T, (1 / 5 : ℝ) ≤ ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q) := by
        refine (Finset.sum_le_sum (g := fun q => share X * caBump u c (S.pl k q)) fun q hq => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun q _ _ => mul_nonneg (share_nonneg (S.lex k) hcell) (caBump_nonneg _ _ _))
        obtain ⟨-, hq1, hq2⟩ := Finset.mem_filter.1 hq
        have h4 : caBump u c (S.pl k q) = 1 := by
          refine caBump_eq_one hc ?_
          rw [ca_inner_pl, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div, div_le_iff₀ hR, abs_le]
          constructor <;> linarith
        simp only [h4, mul_one]
        exact fifth_le_share (S.lex k) hX
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      linarith
    have h9 := neg_abs_le (∑ q ∈ edgesT (S.A k), caBump u c (S.pl k q) - ∑ X ∈ excCells (S.A k), ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q))
    linarith
  exact hfalse.exists.elim fun _ h => h

end E99Hoop.LargeC
