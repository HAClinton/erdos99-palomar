module

public import E99Hoop.SecOne.SatAlgebra
public import E99Hoop.SecOne.Tents
public import E99Hoop.SecOne.CellCut
public import E99Hoop.SecOne.RimSides
public import E99Hoop.SecOne.StripCut

@[expose] public section

/-!
# E99Hoop, Section 1: F1, the finite form of Lemmas 1.15 to 1.17 (Lean push HSECA)

* `sat_step`: one scale δ, with all errors explicit.
* `saturation`: **F1.** For every ε there are finitely many scales δ and an N, such that for every lex-minimal optimum with n ≥ N points one of
  the scales has, with the places `rimPt δ j` of the circle and the tents about them:
  - the number of sides of F and the shares of the exceptional cells agree place by place, up to εD in total (`Σ_j |b_j - w_j| ≤ εD`);
  - the shares inside (away from the circle) add up to at most εD;
  - the strips cancel at the places: `Σ |m_j| ≤ εD` over all places but a few, whose arcs have total length at most about ε.
  D is the diameter. No limits of measures, no subsequences. The choice of the scale is `Erdos99.exists_sparse_shell`, the finitely many phases of the long
  strips are `Erdos99.track_clustering` (both the Factory's, Apache-2.0).
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsLexMinimalOptimum core diamPoints edgesT mem_edgesT)

namespace E99Hoop.SecOne

/-- **One scale.** -/
theorem sat_step {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {δ κ c c₁ c₂ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc0 : 0 < c) (hc : c ≤ δ / 100) {o : ℝ²} (hr : RimRound A o κ c) (hD : 0 < Metric.diam (A : Set ℝ²))
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) {L : ℕ} (hL : 4 < L) :
    ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * (c₂ * Metric.diam (A : Set ℝ²)) ≤ 20000 * (Erdos99.tracks (core A)).card ∧
      ∃ err : ℝ, err ≤ ((L : ℝ) / (L - 4) - 1) * (edgesT A).card +
          rimM δ * (6 * tentLip δ * L / (Metric.diam (A : Set ℝ²) / 2) * (edgesT A).card) +
          (12 * (edgesT A).card * (rimM δ * tentLip δ * c₁) +
            4 * ((Erdos99.tracks (core A)).filter (fun T => c₁ * Metric.diam (A : Set ℝ²) ≤ Erdos99.trackLength (core A) T ∧
              (Erdos99.trackLength (core A) T : ℝ) < c₂ * Metric.diam (A : Set ℝ²))).card + 163840 / (δ * c₂)) +
          3 * (Real.pi / c) + Bad.card * (13 * δ * Metric.diam (A : Set ℝ²) + 1 + Real.pi / c) ∧
        ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet A o (Metric.diam (A : Set ℝ²) / 2) δ j| ≤ err ∧
        innerW A o (Metric.diam (A : Set ℝ²) / 2) δ ≤ err ∧
        ∑ j ∈ Finset.range (rimM δ), |rimF A o (Metric.diam (A : Set ℝ²) / 2) δ j - rimW A o (Metric.diam (A : Set ℝ²) / 2) δ j| ≤ 2 * err := by
  set D := Metric.diam (A : Set ℝ²) with hDdef
  have hT := tentFacts hδ hδ1
  have hR : 0 < D / 2 := by positivity
  have hplace : ∀ p : ℝ² × ℝ², p.1 ∈ core A → p.2 ∈ core A → ‖place o (D / 2) p‖ ≤ 1 + δ / 4 :=
    fun p h1 h2 => place_le_core hD hκ hδ hr h1 h2
  obtain ⟨Bad, hBad, hBc, E, hE, hEs, hcut⟩ := strips_cut h hn hDdef hD hδ hT hplace hc₁ hc₁₂
  have hL' : (0 : ℝ) < L - 4 := by
    have : (4 : ℝ) < L := by exact_mod_cast hL
    linarith
  have hθ : (1 : ℝ) ≤ (L : ℝ) / (L - 4) := by
    rw [le_div_iff₀ hL']
    linarith
  have hlam : 0 ≤ 6 * tentLip δ * L / (D / 2) * ((edgesT A).card : ℝ) := by
    have : 0 ≤ tentLip δ := by unfold tentLip; positivity
    positivity
  have h1 : ∀ j ∈ Finset.range (rimM δ), j ∉ Bad → rimF A o (D / 2) δ j + |rimNet A o (D / 2) δ j| ≤
      (L : ℝ) / (L - 4) * rimW A o (D / 2) δ j + 6 * tentLip δ * L / (D / 2) * ((edgesT A).card : ℝ) + E j +
        2 * rimLong A o (D / 2) δ c j := by
    intro j hj hjB
    obtain ⟨c1, c2⟩ := hcut j hj hjB
    have := le_of_two_cuts
      (sum_edgesT_eq h hn (cutFun o (D / 2) δ j (cutPos δ j)) (cutFun_revDart o (D / 2) δ j _))
      (sum_edgesT_eq h hn (cutFun o (D / 2) δ j (cutNeg δ j)) (cutFun_revDart o (D / 2) δ j _))
      (sum_edgesT_cutPos hT hD hδ hδ1 hκ hc hr j) (sum_edgesT_cutNeg hT hD hδ hδ1 hκ hc hr j)
      (sum_cells_cut h hn hT hδ hR hplace hL j (hT.cutPos_ne j)) (sum_cells_cut h hn hT hδ hR hplace hL j (hT.cutNeg_ne j))
      c1 c2
    linarith
  have h5 : ∑ j ∈ Bad, rimF A o (D / 2) δ j ≤ Bad.card * (13 * δ * D + 1 + Real.pi / c) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => rimF_le h hn hT hD hδ hκ hc0 hc hr j
  obtain ⟨r1, r2, r3⟩ := sat_algebra hBad (rimW_nonneg h hT o (D / 2)) (rimF_nonneg hT A o (D / 2)) hE (rimLong_nonneg hT A o (D / 2) c)
    (innerW_nonneg h hT o (D / 2)) hθ hlam h1 (sum_rimF_ge h hn hT hD hδ hκ hc0 hc hr) (sum_rimW_add_innerW_le h hn hT hplace)
    (sum_rimLong_le h hn hT hD hδ hκ hc0 hr) h5
  exact ⟨Bad, hBad, hBc, _, by linarith, r1, r2, r3⟩

/- ### The ladder of scales -/

/-- The scale δ that belongs to the length `x` (in units of D) above which strips count as long. -/
noncomputable def scaleOf (ε x : ℝ) : ℝ := ε * x / 40000000

/-- The next length down. -/
noncomputable def nextLen (ε x : ℝ) : ℝ := min x (ε / (640 * (rimM (scaleOf ε x) * tentLip (scaleOf ε x))))

/-- The ladder of lengths. -/
noncomputable def ladder (ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => nextLen ε (ladder ε i)

theorem scaleOf_pos {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) : 0 < scaleOf ε x := by
  unfold scaleOf
  positivity

theorem tentLip_pos {δ : ℝ} (hδ : 0 < δ) : 0 < tentLip δ := by
  unfold tentLip
  positivity

theorem ladder_pos {ε : ℝ} (hε : 0 < ε) : ∀ i, 0 < ladder ε i
  | 0 => one_pos
  | i + 1 => by
    have h1 := ladder_pos hε i
    have h2 := scaleOf_pos hε h1
    have h3 : (0 : ℝ) < rimM (scaleOf ε (ladder ε i)) := by exact_mod_cast rimM_pos h2
    have h4 := tentLip_pos h2
    exact lt_min h1 (by positivity)

theorem ladder_antitone (ε : ℝ) : Antitone (ladder ε) := antitone_nat_of_succ_le fun _ => min_le_left _ _

theorem ladder_le_one (ε : ℝ) (i : ℕ) : ladder ε i ≤ 1 := ladder_antitone ε (Nat.zero_le i)

theorem ladder_succ_le (ε : ℝ) (i : ℕ) :
    ladder ε (i + 1) ≤ ε / (640 * (rimM (scaleOf ε (ladder ε i)) * tentLip (scaleOf ε (ladder ε i)))) := min_le_right _ _

/-- The error terms that don't grow with D. -/
noncomputable def constErr (δ c c₂ : ℝ) (L : ℕ) : ℝ :=
  rimM δ * (6 * tentLip δ * L * 7) + 163840 / (δ * c₂) + 3 * (Real.pi / c) + 200000 / c₂ * (1 + Real.pi / c)

/-- **The numbers of one scale.** -/
theorem err_le {ε D q t mid B δ c c₂ c₁ M K : ℝ} {L : ℕ} (hε : 0 < ε) (hD : 0 < D) (hq0 : 0 ≤ q) (hq : q ≤ Real.pi * D) (ht : t ≤ 3 * q)
    (hmid : mid ≤ ε / 64 * D) (hB0 : 0 ≤ B) (hB : B * (c₂ * D) ≤ 20000 * t) (hc₂ : 0 < c₂) (hδ : δ = ε * c₂ / 40000000) (hc : 0 < c)
    (hM : 0 < M) (hK : 0 < K) (hc₁ : c₁ ≤ ε / (640 * (M * K))) (hL : 202 / ε ≤ (L : ℝ) - 4)
    (hbig : M * (6 * K * L * 7) + 163840 / (δ * c₂) + 3 * (Real.pi / c) + 200000 / c₂ * (1 + Real.pi / c) ≤ ε / 8 * D) :
    ((L : ℝ) / (L - 4) - 1) * q + M * (6 * K * L / (D / 2) * q) + (12 * q * (M * K * c₁) + 4 * mid + 163840 / (δ * c₂)) +
      3 * (Real.pi / c) + B * (13 * δ * D + 1 + Real.pi / c) ≤ ε / 2 * D := by
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have hqD : q ≤ 3.15 * D := hq.trans (mul_le_mul_of_nonneg_right hπ.le hD.le)
  have hL0 : 0 < (L : ℝ) - 4 := lt_of_lt_of_le (by positivity) hL
  have hL1 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  -- the long cells
  have a1 : ((L : ℝ) / (L - 4) - 1) * q ≤ ε / 16 * D := by
    have e : (L : ℝ) / (L - 4) - 1 = 4 / (L - 4) := by field_simp; ring
    have e2 : 4 / ((L : ℝ) - 4) ≤ 4 * ε / 202 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]
      rw [div_le_iff₀ hε] at hL
      nlinarith
    rw [e]
    calc 4 / ((L : ℝ) - 4) * q ≤ 4 * ε / 202 * (3.15 * D) := mul_le_mul e2 hqD hq0 (by positivity)
      _ ≤ ε / 16 * D := by nlinarith [mul_pos hε hD]
  -- the moves inside small cells
  have a2 : M * (6 * K * L / (D / 2) * q) ≤ M * (6 * K * L * 7) := by
    have e : 6 * K * L / (D / 2) * q = 6 * K * L * (2 * q / D) := by field_simp
    rw [e]
    have e2 : 2 * q / D ≤ 7 := by
      rw [div_le_iff₀ hD]
      linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) hM.le
  -- the short strips
  have a3 : 12 * q * (M * K * c₁) ≤ ε / 16 * D := by
    have hMK : 0 < M * K := mul_pos hM hK
    have e1 : M * K * c₁ ≤ ε / 640 := by
      calc M * K * c₁ ≤ M * K * (ε / (640 * (M * K))) := mul_le_mul_of_nonneg_left hc₁ hMK.le
        _ = ε / 640 := by field_simp
    calc 12 * q * (M * K * c₁) ≤ 12 * q * (ε / 640) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ 12 * (3.15 * D) * (ε / 640) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      _ ≤ ε / 16 * D := by nlinarith [mul_pos hε hD]
  -- the bad places
  have hB' : B ≤ 200000 / c₂ := by
    rw [le_div_iff₀ hc₂]
    have : B * c₂ * D ≤ 200000 * D := by nlinarith
    exact le_of_mul_le_mul_right this hD
  have a4 : B * (13 * δ * D) ≤ ε / 8 * D := by
    have e1 : B * (13 * δ * D) ≤ 200000 / c₂ * (13 * δ * D) := by
      apply mul_le_mul_of_nonneg_right hB'
      rw [hδ]
      positivity
    have e2 : 200000 / c₂ * (13 * δ * D) = 200000 * 13 / 40000000 * (ε * D) := by
      rw [hδ]
      field_simp
    have := mul_pos hε hD
    linarith
  have a5 : B * (1 + Real.pi / c) ≤ 200000 / c₂ * (1 + Real.pi / c) := mul_le_mul_of_nonneg_right hB' (by positivity)
  have a6 : B * (13 * δ * D + 1 + Real.pi / c) = B * (13 * δ * D) + B * (1 + Real.pi / c) := by ring
  have := mul_pos hε hD
  rw [a6]
  linarith

/-- **F1, the finite form of Lemmas 1.15 to 1.17.** -/
theorem saturation {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Δ : Finset ℝ, ∃ κ > 0, ∃ c > 0, (∀ δ ∈ Δ, 0 < δ ∧ δ ≤ ε / 1000 ∧ κ ≤ δ / 100 ∧ c ≤ δ / 100) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², IsLexMinimalOptimum n A → ∃ o : ℝ², RimRound A o κ c ∧
        ∃ δ ∈ Δ, ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * δ ≤ ε ∧
          ∑ j ∈ Finset.range (rimM δ), |rimF A o (Metric.diam (A : Set ℝ²) / 2) δ j - rimW A o (Metric.diam (A : Set ℝ²) / 2) δ j| ≤
            ε * Metric.diam (A : Set ℝ²) ∧
          innerW A o (Metric.diam (A : Set ℝ²) / 2) δ ≤ ε * Metric.diam (A : Set ℝ²) ∧
          ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet A o (Metric.diam (A : Set ℝ²) / 2) δ j| ≤ ε * Metric.diam (A : Set ℝ²) := by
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
  -- the number of rungs and the bound for large cells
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
  -- roundness
  obtain ⟨c₀, hc₀, N₁, hN₁⟩ := exists_rimRound (κ := d J / 100) (by have := hd0 J; positivity) (by have := hd1 J; linarith)
  set c := min c₀ (d J / 100) with hcdef
  have hc : 0 < c := lt_min hc₀ (by have := hd0 J; positivity)
  have hdJ : ∀ i < J, d J ≤ d i := fun i hi => hdanti hi.le
  -- the constant errors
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
  obtain ⟨o, hr₀⟩ := hN₁ n hn1 A h
  have hr := hr₀.mono (min_le_left c₀ (d J / 100))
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
  -- the choice of the scale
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
  refine ⟨o, hr, d i, Finset.mem_image_of_mem _ (Finset.mem_range.2 hi), Bad, hBad, ?_, by linarith, by linarith, by linarith⟩
  -- the bad places are few
  have h1 : (Bad.card : ℝ) * a i ≤ 200000 := by
    have : (Bad.card : ℝ) * a i * D ≤ 200000 * D := by
      have := Real.pi_lt_d2
      nlinarith
    exact le_of_mul_le_mul_right this hD0
  calc (Bad.card : ℝ) * d i = (Bad.card * a i) * (ε / 40000000) := by show (Bad.card : ℝ) * (ε * a i / 40000000) = _; ring
    _ ≤ 200000 * (ε / 40000000) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ε := by linarith

end E99Hoop.SecOne
