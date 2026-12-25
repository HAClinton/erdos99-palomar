module

public import E99Hoop.Corner.Walk
public import E99Hoop.Corner.StripsBetween
public import E99Hoop.Corner.GlueDiam
public import E99Hoop.Close.RingBounds

@[expose] public section

/-!
# E99Hoop, Section 1.8.3: the thickness of the ring in every direction (Lean push HCORNER)

* `perimeterThick : PerimeterThick`: Lemma 1.29 (b), exact: `q - p ≤ per F - per P = ∫ thick` (Cauchy's formula).
* `sandwich`: between two directions φ₁ ≤ θ ≤ φ₂ whose supporting points are at distance at most L, the support function is `⟪e θ, y₁⟫` up to `(φ₂ - φ₁) L`.
* `nearStrip : NearStrip`: on both sides of every angle there is a connecting strip at most `K + 1` sides away; between the two the thickness hardly changes.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn cornerPerimeter)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

namespace Thick

/- ### Perimeters -/

theorem supportFn_hull {X : Finset ℝ²} (hne : X.Nonempty) (u : ℝ²) :
    supportFn (convexHull ℝ (X : Set ℝ²)) u = supportFn (X : Set ℝ²) u := by
  have hne' : (X : Set ℝ²).Nonempty := hne
  apply le_antisymm
  · exact Erdos99Lean.supportFn_le (hne'.mono (subset_convexHull ℝ _)) fun x hx => Glue.inner_le_support_of_hull hx u
  · exact Erdos99Lean.supportFn_le hne' fun x hx =>
      Erdos99Lean.inner_le_supportFn (X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded (subset_convexHull ℝ _ hx) u

/-- Cauchy's formula for a polygon with corner set X. -/
theorem integral_support {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFn (X : Set ℝ²) (e θ) = cornerPerimeter X := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hint := interior_nonempty hX h3
  have h2 := Erdos99Lean.convexPerimeter_hull_eq hint
  rw [Erdos99Lean.polyPerimeter_eq_cornerPerimeter hint] at h2
  have e1 : Erdos99.toC ⁻¹' convexHull ℝ (Erdos99.cVerts X : Set ℂ) = convexHull ℝ (X : Set ℝ²) := by
    ext x
    rw [Set.mem_preimage]
    exact Erdos99Lean.toC_mem_convexHull_iff X x
  have e2 : Erdos99Lean.cornersR (Erdos99Lean.hullCorners (Erdos99.cVerts X)) = X := by
    ext x
    rw [Erdos99Lean.mem_cornersR_hullCorners]
    unfold Erdos99Lean.hullCorners
    rw [Finset.mem_filter, Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, inConvexPosition_iff.1 hX _ ?_⟩⟩
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hx
  rw [e1, e2] at h2
  rw [← h2]
  unfold Erdos99Lean.convexPerimeter
  apply intervalIntegral.integral_congr
  intro θ _
  exact (supportFn_hull hne (e θ)).symm

theorem continuous_e : Continuous e := Erdos99Lean.continuous_unitVec

theorem continuous_support {X : Finset ℝ²} (hne : X.Nonempty) : Continuous (fun θ => supportFn (X : Set ℝ²) (e θ)) :=
  (Erdos99Lean.continuous_supportFn (Finset.coe_nonempty.2 hne) X.finite_toSet.isBounded).comp continuous_e

theorem continuous_thick {A X : Finset ℝ²} (hF : (diamPoints A).Nonempty) (hX : X.Nonempty) : Continuous (thick A X) :=
  (continuous_support hF).sub (continuous_support hX)

theorem thick_periodic (A X : Finset ℝ²) : Function.Periodic (thick A X) (2 * Real.pi) := by
  intro θ
  unfold thick
  rw [e_add_two_pi]

/- ### Between two directions -/

theorem sandwich {Y : Finset ℝ²} (hne : Y.Nonempty) {φ₁ φ₂ θ ω L : ℝ} (h1 : φ₁ ≤ θ) (h2 : θ ≤ φ₂) (hω : φ₂ - φ₁ ≤ ω) (hω1 : ω ≤ 1) {y₁ y₂ : ℝ²}
    (m1 : y₁ ∈ convexHull ℝ (Y : Set ℝ²)) (m2 : y₂ ∈ convexHull ℝ (Y : Set ℝ²)) (s1 : supportFn (Y : Set ℝ²) (e φ₁) = inner ℝ (e φ₁) y₁)
    (s2 : supportFn (Y : Set ℝ²) (e φ₂) = inner ℝ (e φ₂) y₂) (hL : ‖y₂ - y₁‖ ≤ L) :
    |supportFn (Y : Set ℝ²) (e θ) - inner ℝ (e θ) y₁| ≤ ω * L := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hω0 : 0 ≤ ω := by linarith
  have hlow : inner ℝ (e θ) y₁ ≤ supportFn (Y : Set ℝ²) (e θ) := by
    rw [real_inner_comm]
    exact Glue.inner_le_support_of_hull m1 _
  have hup : supportFn (Y : Set ℝ²) (e θ) ≤ inner ℝ (e θ) y₁ + ω * L := by
    rcases (h1.trans h2).lt_or_eq with h3 | h3
    · obtain ⟨s, t, hs, ht, hst⟩ := e_between h1 h2 h3 (by linarith [Real.pi_gt_three])
      have ht1 : t ≤ 1 := by
        have h4 : cross (e φ₁) (e θ) = t * cross (e φ₁) (e φ₂) := by
          rw [hst, cross_add_right, cross_smul_right, cross_smul_right, cross_self]
          ring
        rw [cross_e_e, cross_e_e] at h4
        have h5 : 0 < Real.sin (φ₂ - φ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
        have h6 : Real.sin (θ - φ₁) ≤ Real.sin (φ₂ - φ₁) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) (by linarith)
        by_contra hc
        push Not at hc
        nlinarith
      have h7 : inner ℝ (e φ₂) (y₂ - y₁) ≤ ω * L := by
        have h8 : (inner ℝ (e φ₁) y₂ : ℝ) ≤ inner ℝ (e φ₁) y₁ := by
          rw [← s1, real_inner_comm]
          exact Glue.inner_le_support_of_hull m2 _
        have h9 : inner ℝ (e φ₂) (y₂ - y₁) = inner ℝ (e φ₂ - e φ₁) (y₂ - y₁) + (inner ℝ (e φ₁) y₂ - inner ℝ (e φ₁) y₁) := by
          rw [inner_sub_left, ← inner_sub_right (e φ₁)]
          ring
        have h10 := real_inner_le_norm (e φ₂ - e φ₁) (y₂ - y₁)
        have h11 := Glue.norm_e_sub_le φ₂ φ₁
        rw [abs_of_nonneg (by linarith)] at h11
        have h12 := mul_le_mul (h11.trans hω) hL (norm_nonneg _) hω0
        linarith
      refine Erdos99Lean.supportFn_le (Finset.coe_nonempty.2 hne) fun x hx => ?_
      have h13 : inner ℝ x (e φ₁) ≤ (inner ℝ (e φ₁) y₁ : ℝ) := by
        rw [← s1]
        exact Glue.inner_le_support_of_hull (subset_convexHull ℝ _ hx) _
      have h14 : inner ℝ x (e φ₂) ≤ (inner ℝ (e φ₂) y₂ : ℝ) := by
        rw [← s2]
        exact Glue.inner_le_support_of_hull (subset_convexHull ℝ _ hx) _
      have h15 : inner ℝ x (e θ) = s * inner ℝ x (e φ₁) + t * inner ℝ x (e φ₂) := by
        rw [hst, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h16 : inner ℝ (e θ) y₁ = s * inner ℝ (e φ₁) y₁ + t * inner ℝ (e φ₂) y₁ := by
        rw [hst, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rw [h15, h16]
      rw [inner_sub_right] at h7
      have h17 := mul_le_mul_of_nonneg_left h13 hs
      have h18 := mul_le_mul_of_nonneg_left h14 ht
      have h19 := mul_le_mul_of_nonneg_left h7 ht
      have h20 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hω0 hL0)
      linarith
    · have h4 : θ = φ₁ := by linarith
      rw [h4, s1]
      linarith [mul_nonneg hω0 hL0]
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hω0 hL0]

/- ### The walk -/

variable {X : Finset ℝ²} {o : ℝ²} {R ε : ℝ} {v : ℕ → ℝ²} {φ : ℕ → ℝ}

theorem v_dist (w : Walk X o R ε v φ) (i k : ℕ) : ‖v (i + k) - v i‖ ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : v (i + (k + 1)) - v i = J (e (φ (i + k))) + (v (i + k) - v i) := by
      rw [← w.dir (i + k), show i + (k + 1) = i + k + 1 by ring]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_J, norm_e]
    push_cast
    linarith

theorem v_mod (w : Walk X o R ε v φ) (i : ℕ) : v (i % X.card) = v i := by
  have h1 : ∀ k j, v (j + k * X.card) = v j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro j
      rw [show j + (k + 1) * X.card = j + k * X.card + X.card by ring, w.per_v, ih]
  conv_rhs => rw [← Nat.mod_add_div' i X.card]
  exact (h1 _ _).symm

theorem v_mod_succ (w : Walk X o R ε v φ) (i : ℕ) : v (i % X.card + 1) = v (i + 1) := by
  rw [← v_mod w (i % X.card + 1), ← v_mod w (i + 1), Nat.mod_add_mod]

/-- Every angle lies between the normals of two consecutive sides, counted from the second turn on. -/
theorem bracket (w : Walk X o R ε v φ) (θ : ℝ) : ∃ (i : ℕ) (k : ℤ), X.card ≤ i ∧ i < 2 * X.card ∧ φ i ≤ θ + k * (2 * Real.pi) ∧
    θ + k * (2 * Real.pi) ≤ φ (i + 1) := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ (φ X.card)
  rw [zsmul_eq_mul] at hk
  have h2 : φ (X.card + X.card) = φ X.card + 2 * Real.pi := w.per_φ _
  have hex : ∃ j, θ + k * (2 * Real.pi) < φ (X.card + j) := ⟨X.card, by rw [h2]; exact hk.2⟩
  have hj := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hj
    linarith [hk.1]
  obtain ⟨j, hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have h3 := Nat.find_min hex (show j < Nat.find hex by omega)
  have h4 : Nat.find hex ≤ X.card := Nat.find_min' hex (by rw [h2]; exact hk.2)
  push Not at h3
  rw [hj'] at hj
  exact ⟨X.card + j, k, by omega, by omega, h3, hj.le⟩

/-- Among `K + 1` consecutive sides one is good, if at most `K` of a turn are bad. -/
theorem exists_good (w : Walk X o R ε v φ) {G : ℝ² × ℝ² → Prop} {K : ℕ} (hK : K + 1 ≤ X.card)
    (hbad : ((Finset.range X.card).filter (fun i => ¬ G (v (i + 1), v i))).card ≤ K) (s : ℕ) : ∃ g, s ≤ g ∧ g ≤ s + K ∧ G (v (g + 1), v g) := by
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.range (K + 1)).card ≤ ((Finset.range X.card).filter (fun i => ¬ G (v (i + 1), v i))).card := by
    apply Finset.card_le_card_of_injOn (fun j => (s + j) % X.card)
    · intro j hj
      have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩)
      rw [v_mod w, v_mod_succ w]
      exact hcon (s + j) (by omega) (by omega)
    · intro j hj j' hj' he
      have hj1 := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      have hj2 := Finset.mem_range.1 (Finset.mem_coe.1 hj')
      have h2 : (s + j) ≡ (s + j') [MOD X.card] := he
      have h3 := Nat.ModEq.add_left_cancel' s h2
      exact Nat.ModEq.eq_of_lt_of_lt h3 (by omega) (by omega)
  rw [Finset.card_range] at h1
  omega

end Thick

open Thick

/-- **Lemma 1.29 (b)**, exact. -/
theorem perimeterThick : PerimeterThick := by
  intro n A X o R δ h
  have hF := inConvexPosition_diamPoints h.lex
  have h3 := three_le_diam h.lex h.three_le
  have hFne : (diamPoints A).Nonempty := Finset.card_pos.1 (by omega)
  have hXne : X.Nonempty := Finset.card_pos.1 (by have := h.cell.three_le; omega)
  unfold thick
  rw [intervalIntegral.integral_sub ((continuous_support hFne).intervalIntegrable _ _) ((continuous_support hXne).intervalIntegrable _ _),
    integral_support hF h3, integral_support h.cell.2.1 h.cell.three_le, h.cornerPerimeter_eq]
  have h4 : ((edgesT A).card : ℝ) ≤ cornerPerimeter (diamPoints A) := by
    rw [← ccwSides_diamPoints, card_ccwSides hF h3]
    unfold Erdos99Lean.cornerPerimeter
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun a ha => ?_
    have hs := isSide_polySucc hF h3 ha
    rw [← dist_eq_norm, dist_comm]
    exact lex_sep h.lex _ (Erdos99Lean.diamPoints_subset A hs.1) _ (Erdos99Lean.diamPoints_subset A hs.2.1) hs.2.2.1
  linarith

/-- **Near every angle there is a connecting strip, with nearly the same thickness.** -/
theorem nearStrip : NearStrip := by
  intro K ε hε
  obtain ⟨R₁, hthick⟩ := stripThick
  set ω : ℝ := min (1 / 2) (ε / (10 * (K + 1))) with hω
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hω0 : 0 < ω := by positivity
  have hωε : ω * (10 * (K + 1)) ≤ ε := by
    have h1 := min_le_right (1 / 2) (ε / (10 * ((K : ℝ) + 1)))
    rwa [← hω, le_div_iff₀ (by positivity)] at h1
  have hωε' : ω ≤ ε := by nlinarith
  refine ⟨ω / 2, by positivity, max R₁ (max (K + 1) ((2 * K + 1) * (2 / ω))), fun n A X o R δ v φ h hR hδ w hbad hin θ => ?_⟩
  have hR1 := (le_max_left _ _).trans hR
  have hR2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR0 := h.R_pos
  have hcard : K + 1 ≤ X.card := by
    have h1 := h.card_ge
    have h2 : ((K + 1 : ℕ) : ℝ) ≤ X.card := by push_cast; linarith
    exact_mod_cast h2
  obtain ⟨i, k, hi1, hi2, hi3, hi4⟩ := bracket w θ
  obtain ⟨g₁, hg1, hg2, hc1⟩ := exists_good w hcard hbad (i - K)
  obtain ⟨g₂, hg3, hg4, hc2⟩ := exists_good w hcard hbad (i + 1)
  have hb1 : φ g₁ ≤ θ + k * (2 * Real.pi) := (w.mono (by omega)).trans hi3
  have hb2 : θ + k * (2 * Real.pi) ≤ φ g₂ := hi4.trans (w.mono hg3)
  have hturn : φ g₂ - φ g₁ ≤ ω := by
    have h1 := (abs_le.1 (w.lin g₁ g₂ (by omega) (by omega))).2
    have h2 : ((g₂ : ℝ) - g₁) ≤ 2 * K + 1 := by
      have h3 : g₂ ≤ g₁ + (2 * K + 1) := by omega
      have h4 : (g₂ : ℝ) ≤ ((g₁ + (2 * K + 1) : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h4
      linarith
    have h5 : ((g₂ : ℝ) - g₁) / R ≤ ω / 2 := by
      rw [div_le_iff₀ hR0]
      have h6 : (2 * (K : ℝ) + 1) = (2 * K + 1) * (2 / ω) * (ω / 2) := by field_simp
      have h7 := mul_le_mul_of_nonneg_right hR3 (show 0 ≤ ω / 2 by positivity)
      linarith
    linarith
  have hlen : ∀ g, IsConn A X (v (g + 1), v g) → hopLen (core A) (v (g + 1), v g) ≤ K := by
    intro g hg
    rw [← (hthick n A X o R δ h hR1 _ (φ g) hg (w.dir g)).2.2]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hin
  -- the two points of a connecting strip
  have hpts : ∀ g, IsConn A X (v (g + 1), v g) → ∃ M E : ℝ², M ∈ convexHull ℝ (X : Set ℝ²) ∧ E ∈ convexHull ℝ (diamPoints A : Set ℝ²) ∧
      supportFn (X : Set ℝ²) (e (φ g)) = inner ℝ (e (φ g)) M ∧ supportFn (diamPoints A : Set ℝ²) (e (φ g)) = inner ℝ (e (φ g)) E ∧
      ‖M - v g‖ ≤ K + 1 / 2 ∧ ‖E - v g‖ ≤ K + 1 / 2 := by
    intro g hg
    set p := (v (g + 1), v g) with hp
    obtain ⟨t1, t2⟩ := StripsThick.thick_eq hg (w.dir g)
    have hm0 : midline (dart (core A) p) ((0 : ℕ) : ℝ) = mids (core A) p 0 := curve_natCast _ 0
    have hm1 : midline (dart (core A) p) ((hopLen (core A) p : ℕ) : ℝ) = mids (core A) p (hopLen (core A) p) := curve_natCast _ _
    have hl0 : (0 : ℝ) ≤ hopLen (core A) p := Nat.cast_nonneg _
    refine ⟨mids (core A) p 0, mids (core A) p (hopLen (core A) p), ?_, ?_, t2, ?_, ?_, ?_⟩
    · have h1 : mids (core A) p 0 ∈ segment ℝ (v (g + 1)) (v g) := SecOne.midpt_mem_segment p
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 (w.side g).2.1))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (w.side g).1)) h1
    · rw [← hm1]
      exact StripsBetween.midline_mem_hull h hg.1 hl0 le_rfl
    · unfold thick at t1
      rw [t2, inner_sub_right] at t1
      linarith
    · rw [← hm0]
      exact StripsBetween.near_corner h hg (hlen g hg) (by simp) (by push_cast; exact hl0)
    · rw [← hm1]
      exact StripsBetween.near_corner h hg (hlen g hg) hl0 le_rfl
  obtain ⟨M₁, E₁, a1, a2, a3, a4, a5, a6⟩ := hpts g₁ hc1
  obtain ⟨M₂, E₂, b1, b2, b3, b4, b5, b6⟩ := hpts g₂ hc2
  have hv : ‖v g₂ - v g₁‖ ≤ 2 * K + 1 := by
    have h1 := v_dist w g₁ (g₂ - g₁)
    rw [show g₁ + (g₂ - g₁) = g₂ by omega] at h1
    have h2 : ((g₂ - g₁ : ℕ) : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by exact_mod_cast (show g₂ - g₁ ≤ 2 * K + 1 by omega)
    push_cast at h2
    exact h1.trans h2
  have hdiff : ∀ P Q : ℝ², ‖P - v g₁‖ ≤ K + 1 / 2 → ‖Q - v g₂‖ ≤ K + 1 / 2 → ‖Q - P‖ ≤ 4 * K + 2 := by
    intro P Q hP hQ
    rw [show Q - P = (Q - v g₂) + (v g₂ - v g₁) - (P - v g₁) by abel]
    have h1 := norm_sub_le ((Q - v g₂) + (v g₂ - v g₁)) (P - v g₁)
    have h2 := norm_add_le (Q - v g₂) (v g₂ - v g₁)
    linarith
  have hFne : (diamPoints A).Nonempty := ⟨_, hc1.2.2.1⟩
  have hXne : X.Nonempty := ⟨_, (w.side 0).1⟩
  have hω1 : ω ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have s1 := sandwich hXne hb1 hb2 hturn hω1 a1 b1 a3 b3 (hdiff _ _ a5 b5)
  have s2 := sandwich hFne hb1 hb2 hturn hω1 a2 b2 a4 b4 (hdiff _ _ a6 b6)
  refine ⟨g₁, hc1, k, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · have hθ : thick A X θ = thick A X (θ + k * (2 * Real.pi)) := by
      unfold thick
      rw [e_add_int_two_pi]
    set θ' := θ + k * (2 * Real.pi)
    have h1 : ‖E₁ - M₁‖ ≤ 2 * K + 1 := by
      rw [show E₁ - M₁ = (E₁ - v g₁) - (M₁ - v g₁) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have h2 : |inner ℝ (e θ' - e (φ g₁)) (E₁ - M₁)| ≤ ω * (2 * K + 1) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h3 := Glue.norm_e_sub_le θ' (φ g₁)
      rw [abs_of_nonneg (by linarith)] at h3
      exact mul_le_mul (h3.trans (by linarith)) h1 (norm_nonneg _) hω0.le
    have h4 : thick A X (φ g₁) = inner ℝ (e (φ g₁)) E₁ - inner ℝ (e (φ g₁)) M₁ := by
      unfold thick
      rw [a3, a4]
    have h5 : thick A X θ' = supportFn (diamPoints A : Set ℝ²) (e θ') - supportFn (X : Set ℝ²) (e θ') := rfl
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at h2
    rw [hθ, h4, h5]
    have s1' := abs_le.1 s1
    have s2' := abs_le.1 s2
    have h2' := abs_le.1 h2
    rw [abs_le]
    have h6 : ω * (4 * K + 2) + ω * (4 * K + 2) + ω * (2 * K + 1) ≤ ε := by
      have h7 : ω * (4 * K + 2) + ω * (4 * K + 2) + ω * (2 * K + 1) = ω * (10 * (K + 1)) - 5 * ω := by ring
      linarith
    obtain ⟨p1, p2⟩ := s1'
    obtain ⟨p3, p4⟩ := s2'
    obtain ⟨p5, p6⟩ := h2'
    constructor <;> linarith

end E99Hoop.Corner
