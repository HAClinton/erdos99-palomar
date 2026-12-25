module

public import E99Hoop.LargeCell.BaseU

@[expose] public section

/-!
# E99Hoop, Section 1: roundness and F1 with the centre `hullCentre A` fixed (Lean push HLARGE)

`saturation_centre` is `E99Hoop.SecOne.saturation` with the centre named; its proof is that of push HSECA (from `sat_step`), word for word but for the centre.
`LexSeq.sat` is the form along `U`, with one scale δ for all members.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

/-- Roundness about `hullCentre A`, from a lower bound of the diameter. -/
theorem rimRound_centre {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {κ κ₁ : ℝ} (h0 : 0 < κ₁) (h1 : κ₁ ≤ 1 / 200) (h9 : 9 * κ₁ ≤ κ)
    (hD : 750 ≤ κ₁ ^ 4 * Metric.diam (A : Set ℝ²)) : RimRound A (hullCentre A) κ κ₁ := by
  obtain ⟨a, b, -, d⟩ := round_of_optimal h.isMinimalOptimum.isOptimal h0 h1 hD
  have hD0 : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  have h2 : κ₁ * Metric.diam (A : Set ℝ²) ≤ κ * Metric.diam (A : Set ℝ²) := mul_le_mul_of_nonneg_right (by linarith) hD0
  refine ⟨fun v hv => ⟨by linarith [(b v hv).1], by linarith [(b v hv).2]⟩, fun x hx => ?_, fun v w hs hd x hx => (d v w hs hd x hx).trans h9⟩
  have hsub : convexHull ℝ (Erdos99.hullVertices A : Set ℝ²) ⊆ Metric.closedBall (hullCentre A) ((1 / 2 + κ) * Metric.diam (A : Set ℝ²)) := by
    refine convexHull_min (fun v hv => ?_) (convex_closedBall _ _)
    have := a.outer v (Finset.mem_coe.1 hv)
    rw [Metric.mem_closedBall]
    linarith
  have hx' : x ∈ convexHull ℝ (Erdos99.hullVertices A : Set ℝ²) := by
    rw [Erdos99.convexHull_hullVertices]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 hx)
  exact Metric.mem_closedBall.1 (hsub hx')

theorem exists_rimRound_centre {κ : ℝ} (hκ0 : 0 < κ) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², IsLexMinimalOptimum n A → RimRound A (hullCentre A) κ c := by
  have hκ : 0 < min (κ / 9) (1 / 200) := lt_min (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := exists_diam_ge (750 / (min (κ / 9) (1 / 200)) ^ 4)
  refine ⟨_, hκ, N, fun n hn A h => rimRound_centre h hκ (min_le_right _ _) ?_ ?_⟩
  · linarith [min_le_left (κ / 9) (1 / 200 : ℝ)]
  · have h1 := hN n hn A h.isMinimalOptimum.isOptimal
    rwa [div_le_iff₀ (by positivity), mul_comm] at h1

/-- **F1 with the centre named.** -/
theorem saturation_centre {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Δ : Finset ℝ, ∃ κ > 0, ∃ c > 0, (∀ δ ∈ Δ, 0 < δ ∧ δ ≤ ε / 1000 ∧ κ ≤ δ / 100 ∧ c ≤ δ / 100) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², IsLexMinimalOptimum n A → RimRound A (hullCentre A) κ c ∧
        ∃ δ ∈ Δ, ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * δ ≤ ε ∧
          ∑ j ∈ Finset.range (rimM δ), |rimF A (hullCentre A) (Metric.diam (A : Set ℝ²) / 2) δ j -
            rimW A (hullCentre A) (Metric.diam (A : Set ℝ²) / 2) δ j| ≤ ε * Metric.diam (A : Set ℝ²) ∧
          innerW A (hullCentre A) (Metric.diam (A : Set ℝ²) / 2) δ ≤ ε * Metric.diam (A : Set ℝ²) ∧
          ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet A (hullCentre A) (Metric.diam (A : Set ℝ²) / 2) δ j| ≤ ε * Metric.diam (A : Set ℝ²) := by
  set a := ladder ε with ha
  have ha0 : ∀ i, 0 < a i := ladder_pos hε
  have ha1 : ∀ i, a i ≤ 1 := ladder_le_one ε
  have hanti : Antitone a := ladder_antitone ε
  set d : ℕ → ℝ := fun i => scaleOf ε (a i) with hd
  have hd0 : ∀ i, 0 < d i := fun i => scaleOf_pos hε (ha0 i)
  have hd1 : ∀ i, d i ≤ ε / 1000 := by
    intro i
    show ε * a i / 40000000 ≤ ε / 1000
    have := mul_le_mul_of_nonneg_left (ha1 i) hε.le
    linarith
  have hdanti : Antitone d := by
    intro i j hij
    show ε * a j / 40000000 ≤ ε * a i / 40000000
    have := mul_le_mul_of_nonneg_left (hanti hij) hε.le
    linarith
  set J : ℕ := ⌈641 / ε⌉₊ with hJ
  have hJ' : (10 : ℝ) < J * (ε / 64) := by
    have h1 : 641 / ε ≤ J := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h1
    linarith
  set L : ℕ := ⌈202 / ε⌉₊ + 5 with hL
  have hL4 : 4 < L := by omega
  have hL' : 202 / ε ≤ (L : ℝ) - 4 := by
    have h1 : 202 / ε ≤ (⌈202 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (L : ℝ) = (⌈202 / ε⌉₊ : ℝ) + 5 := by rw [hL]; push_cast; ring
    linarith
  obtain ⟨c₀, hc₀, N₁, hN₁⟩ := exists_rimRound_centre (κ := d J / 100) (by have := hd0 J; positivity)
  set c := min c₀ (d J / 100) with hcdef
  have hc : 0 < c := lt_min hc₀ (by have := hd0 J; positivity)
  have hdJ : ∀ i < J, d J ≤ d i := fun i hi => hdanti hi.le
  set Kc : ℝ := ∑ i ∈ Finset.range J, constErr (d i) c (a i) L with hKc
  have hconst : ∀ i, 0 ≤ constErr (d i) c (a i) L := by
    intro i
    have h1 := hd0 i
    have h2 := ha0 i
    have h3 := (tentLip_pos h1).le
    have h4 := Real.pi_pos
    unfold constErr
    positivity
  obtain ⟨N₂, hN₂⟩ := exists_diam_ge (8 * Kc / ε + 1)
  refine ⟨(Finset.range J).image d, d J / 100, by have := hd0 J; positivity, c, hc, ?_, max 3 (max N₁ N₂), fun n hn A h => ?_⟩
  · intro δ hδ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hδ
    have := hdJ i (Finset.mem_range.1 hi)
    exact ⟨hd0 i, hd1 i, by linarith, (min_le_right _ _).trans (by linarith)⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hr := (hN₁ n hn1 A h).mono (min_le_left c₀ (d J / 100))
  have hDbig := hN₂ n hn2 A h.isMinimalOptimum.isOptimal
  set D := Metric.diam (A : Set ℝ²) with hD
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun i _ => hconst i
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDbig
  have hKD : Kc ≤ ε / 8 * D := by
    have h1 : 8 * Kc / ε ≤ D := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  have hq : ((edgesT A).card : ℝ) ≤ Real.pi * D := h.card_edgesT_le_pi_mul_diam
  have ht : ((Erdos99.tracks (core A)).card : ℝ) ≤ 3 * (edgesT A).card := by exact_mod_cast card_tracks_le h hn3
  obtain ⟨i, hi, hmid⟩ := Erdos99.exists_sparse_shell (Erdos99.tracks (core A)) (fun T => (Erdos99.trackLength (core A) T : ℝ)) hanti hD0
    (Cs := 10) (by have := Real.pi_lt_d2; nlinarith) hJ'
  have hκi : d J / 100 ≤ d i / 100 := by have := hdJ i hi; linarith
  obtain ⟨Bad, hBad, hBc, err, herr, r1, r2, r3⟩ := sat_step h hn3 (hd0 i) (by have := hd1 i; linarith) hκi hc
    ((min_le_right _ _).trans hκi) hr hD0 (ha0 (i + 1)) (hanti (Nat.le_succ i)) hL4
  have hM0 : (0 : ℝ) < rimM (d i) := by exact_mod_cast rimM_pos (hd0 i)
  have hbig : constErr (d i) c (a i) L ≤ ε / 8 * D :=
    (Finset.single_le_sum (fun i _ => hconst i) (Finset.mem_range.2 hi)).trans hKD
  have hfin := err_le (δ := d i) (c := c) (c₂ := a i) (c₁ := a (i + 1)) (M := rimM (d i)) (K := tentLip (d i)) (L := L)
    (t := (Erdos99.tracks (core A)).card) hε hD0 (Nat.cast_nonneg _) hq ht hmid (Nat.cast_nonneg Bad.card) hBc (ha0 i) rfl hc hM0
    (tentLip_pos (hd0 i)) (ladder_succ_le ε i) hL' hbig
  have herr' := herr.trans hfin
  have hεD := mul_pos hε hD0
  refine ⟨hr, d i, Finset.mem_image_of_mem _ (Finset.mem_range.2 hi), Bad, hBad, ?_, by linarith, by linarith, by linarith⟩
  have h1 : (Bad.card : ℝ) * a i ≤ 200000 := by
    have : (Bad.card : ℝ) * a i * D ≤ 200000 * D := by
      have := Real.pi_lt_d2
      nlinarith
    exact le_of_mul_le_mul_right this hD0
  calc (Bad.card : ℝ) * d i = (Bad.card * a i) * (ε / 40000000) := by show (Bad.card : ℝ) * (ε * a i / 40000000) = _; ring
    _ ≤ 200000 * (ε / 40000000) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ε := by linarith

variable (S : LexSeq)

namespace LexSeq

/- ### Roundness along U -/

theorem ev_n (N : ℕ) : ∀ᶠ k in U, N ≤ S.n k := eventually_U (S.tend.eventually_ge_atTop N)

theorem round {κ : ℝ} (hκ : 0 < κ) : ∃ c > 0, ∀ᶠ k in U, RimRound (S.A k) (S.o k) κ c := by
  obtain ⟨c, hc, N, hN⟩ := exists_rimRound_centre hκ
  refine ⟨c, hc, ?_⟩
  filter_upwards [S.ev_n N] with k hk
  exact hN _ hk _ (S.lex k)

/-- The raw form of roundness. -/
theorem round_raw {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) : ∀ᶠ k in U, 750 ≤ κ ^ 4 * Metric.diam (S.A k : Set ℝ²) := by
  filter_upwards [S.R_ge (750 / κ ^ 4)] with k hk
  have hR := S.R_pos k
  rw [div_le_iff₀ (by positivity)] at hk
  have h2 : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
  have h3 : 0 < κ ^ 4 := by positivity
  rw [h2]
  nlinarith

theorem nearRound {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) :
    ∀ᶠ k in U, NearRound (Erdos99.hullVertices (S.A k)) (S.o k) (S.R k) (κ * S.R k) := by
  filter_upwards [S.round_raw (half_pos hκ) (by linarith)] with k hk
  have h := (round_of_optimal (S.lex k).isMinimalOptimum.isOptimal (half_pos hκ) (by linarith) hk).1
  have e : κ / 2 * Metric.diam (S.A k : Set ℝ²) = κ * S.R k := by
    unfold R D
    ring
  rw [e] at h
  exact h

theorem partner {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ v ∈ S.A k, ∀ w ∈ S.A k, dist v w = S.D k →
    ‖(v - S.o k) + (w - S.o k)‖ ≤ κ * S.R k := by
  have h0 : 0 < min (κ / 2) (1 / 200) := lt_min (by positivity) (by norm_num)
  filter_upwards [S.round_raw h0 (min_le_right _ _)] with k hk v hv w hw hvw
  have h := (round_of_optimal (S.lex k).isMinimalOptimum.isOptimal h0 (min_le_right _ _) hk).2.2.1 v hv w hw hvw
  have h2 : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
  have hR := S.R_pos k
  rw [h2] at h
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_right (min_le_left (κ / 2) (1 / 200 : ℝ)) (by linarith : (0 : ℝ) ≤ 2 * S.R k)
  linarith

theorem corner {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ v ∈ diamPoints (S.A k),
    (1 - κ) * S.R k ≤ dist v (S.o k) ∧ dist v (S.o k) ≤ (1 + κ) * S.R k := by
  obtain ⟨c, -, h⟩ := S.round (half_pos hκ)
  filter_upwards [h] with k hk v hv
  have h1 := hk.corner v hv
  have h2 : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
  rw [h2] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem ball {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ x ∈ S.A k, dist x (S.o k) ≤ (1 + κ) * S.R k := by
  obtain ⟨c, -, h⟩ := S.round (half_pos hκ)
  filter_upwards [h] with k hk x hx
  have h1 := hk.ball x hx
  have h2 : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
  rw [h2] at h1
  linarith

theorem pl_le {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ p : ℝ² × ℝ², p.1 ∈ core (S.A k) → p.2 ∈ core (S.A k) → ‖S.pl k p‖ ≤ 1 + κ := by
  filter_upwards [S.ball hκ] with k hk p h1 h2
  have hR := S.R_pos k
  have h3 := hk _ (Finset.filter_subset _ _ h1)
  have h4 := hk _ (Finset.filter_subset _ _ h2)
  have h5 := dist_midpt_centre_le p (S.o k)
  show ‖place (S.o k) (S.R k) p‖ ≤ _
  rw [norm_place hR, div_le_iff₀ hR]
  linarith

theorem pl_st_le {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ p ∈ S.st k, ‖S.pl k p‖ ≤ 1 + κ ∧ ‖S.pl k (S.fin k p)‖ ≤ 1 + κ := by
  filter_upwards [S.pl_le hκ] with k hk p hp
  have h1 := Finset.mem_product.1 (S.mem_st.1 hp).mem
  have h2 := hopEnd_mem_core (S.mem_st.1 hp)
  exact ⟨hk p h1.1 h1.2, hk _ h2.1 h2.2⟩

/- ### Saturation along U -/

theorem sat {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ δ κ c : ℝ, 0 < δ ∧ δ ≤ ε / 1000 ∧ κ ≤ δ / 100 ∧ 0 < c ∧ c ≤ δ / 100 ∧
    TentFacts δ ∧ ∀ᶠ k in U, RimRound (S.A k) (S.o k) κ c ∧ ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * δ ≤ ε ∧
      ∑ j ∈ Finset.range (rimM δ), |rimF (S.A k) (S.o k) (S.R k) δ j - rimW (S.A k) (S.o k) (S.R k) δ j| ≤ ε * S.R k ∧
      innerW (S.A k) (S.o k) (S.R k) δ ≤ ε * S.R k ∧
      ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet (S.A k) (S.o k) (S.R k) δ j| ≤ ε * S.R k := by
  obtain ⟨Δ, κ, -, c, hc, hΔ, N, hN⟩ := saturation_centre (half_pos hε) (by linarith)
  have h1 : ∀ᶠ k in U, ∃ δ ∈ Δ, RimRound (S.A k) (S.o k) κ c ∧ ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * δ ≤ ε ∧
      ∑ j ∈ Finset.range (rimM δ), |rimF (S.A k) (S.o k) (S.R k) δ j - rimW (S.A k) (S.o k) (S.R k) δ j| ≤ ε * S.R k ∧
      innerW (S.A k) (S.o k) (S.R k) δ ≤ ε * S.R k ∧
      ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet (S.A k) (S.o k) (S.R k) δ j| ≤ ε * S.R k := by
    filter_upwards [S.ev_n N] with k hk
    obtain ⟨hr, δ, hδ, Bad, hB, h1, h2, h3, h4⟩ := hN _ hk _ (S.lex k)
    have e : ε / 2 * Metric.diam (S.A k : Set ℝ²) = ε * S.R k := by
      unfold R D
      ring
    rw [e] at h2 h3 h4
    exact ⟨δ, hδ, hr, Bad, hB, by linarith, h2, h3, h4⟩
  obtain ⟨δ, hδ, h2⟩ := eventually_exists_mem_U Δ h1
  obtain ⟨a1, a2, a3, a4⟩ := hΔ δ hδ
  exact ⟨δ, κ, c, a1, by linarith, a3, hc, a4, tentFacts a1 (by linarith), h2⟩

end LexSeq

end E99Hoop.LargeC
