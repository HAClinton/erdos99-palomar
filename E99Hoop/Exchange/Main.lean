module

public import E99Hoop.Exchange.FiniteStep
public import E99Hoop.Exchange.Free
public import E99Hoop.Exchange.Recenter
public import E99Hoop.Exchange.Choice
public import E99Hoop.Exchange.Cells
public import E99Hoop.Interfaces.RimFacts

@[expose] public section

/-!
# Theorem 5.1: the exchange (Lean push HEXCH)

**`exchange_holds : Exchange`**: for the limit of bare hoops that are minimal optima, a class `i` and a measurable part `S` of the angles at which it has the trace, the mass of the closed disk is at most
the density `a` integrated over `S` plus the least cost `w` of a flat wall at the tilt of the class integrated over the other angles.

* `mass_le`: a bound for `Ex(A_n)/R_n` for large `n` bounds the mass.
* `exchange_step`: the bound with the errors `h` and `ε`: windows by `windowChoice`, walls by `tiltRates4`, cells by `cellCount`, one hoop by `exists_finite`.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop

noncomputable section

namespace Exchange

/-- The mass of the closed disk is at most what bounds `Ex/R` along the sequence. -/
theorem mass_le {A : ℕ → Finset ℝ²} (hA : HoopSeq A) (L : HoopLimit A) {T : ℝ} (h : ∀ᶠ n in atTop, Ex (L.tri n) ≤ T * radius (A n)) : L.mass ≤ T := by
  let f : ℝ² → ℝ := fun x => max 0 (min 1 (2 - ‖x‖))
  have hf : Continuous f := by
    change Continuous fun x : ℝ² => max 0 (min 1 (2 - ‖x‖))
    fun_prop
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf1 : ∀ x, f x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hfc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : ℝ²) 2) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have h1 : L.mass ≤ ∫ x, f x ∂L.μ := by
    rw [HoopLimit.mass, ← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet) (hf.integrable_of_hasCompactSupport hfc) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : ℝ²) 1
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact le_max_of_le_right (le_min le_rfl (by linarith))
    · rw [Set.indicator_of_notMem hx]
      exact hf0 x
  refine h1.trans (le_of_tendsto (L.weak f hf hfc) ?_)
  filter_upwards [h, hA.radius_top.eventually_gt_atTop 0] with n hn hR
  rw [inv_mul_le_iff₀ hR]
  refine le_trans ?_ (hn.trans (le_of_eq (mul_comm _ _)))
  exact Finset.sum_le_sum fun T' hT' => mul_le_of_le_one_right ((hA.limData L).adm n T' hT').exF_nonneg (hf1 _)

/-- A sequence of directions that are the class's modulo 60° and converge. -/
theorem exists_dir {A : ℕ → Finset ℝ²} (L : HoopLimit A) (i : L.ι) : ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 (L.θ i)) ∧ ∀ n, tiltDist (θ n) (L.dir i n) = 0 := by
  choose y k h1 h2 using fun n => exists_offset (L.dir i n) (L.θ i)
  refine ⟨fun n => L.θ i + y n, ?_, fun n => ?_⟩
  · have h3 : Tendsto y atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact (L.dir_lim i).congr h2
    simpa using h3.const_add (L.θ i)
  · rw [tiltDist_comm]
    nth_rewrite 1 [h1 n]
    rw [tiltDist_add_int, tiltDist_self]

theorem w_tilt (θ y : ℝ) : w (θ - (y + π)) = w (y - π / 2 + π / 2 - θ) := by
  rw [← w_neg, ← w_add_int (y - π / 2 + π / 2 - θ) 3]
  congr 1
  push_cast
  ring

/-- **The exchange with errors.** -/
theorem exchange_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ L : HoopLimit A, (∀ᶠ n in atTop, RoundAt (A n) (L.o n)) → ∀ (i : L.ι) (S : Set ℝ),
    MeasurableSet S → S ⊆ turn → S ⊆ L.K i → ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      L.mass ≤ (∫ α in S, L.a α) + (∫ α in turn \ S, w (L.tilt i α)) + (16 * |∫ α in S, L.a α| + C) * h := by
  classical
  obtain ⟨C, hC, hW⟩ := windowAt
  refine ⟨2 * π * C + 1816, by positivity, fun A hA L hround i S hS hSt hSK h hh hh8 => ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨θ, hθ, hθd⟩ := exists_dir L i
  -- the windows
  obtain ⟨M, x, r, hx, hdis, hvol, hmu⟩ := windowChoice L.μ L.a L.a_lim (rimMass A L).1 S hS hSt
    (fun x ρ => ρ ≤ h / 10 ∧ ∃ S' : ℝ, 0 ≤ S' ∧ ∀ᶠ n in atTop,
      WindowStep (A n) (L.o n) x ρ h S' (θ n) (L.μ.real (Metric.closedBall (e x) ((1 / 2 + 8 * h) * ρ)) + C * h * ρ))
    (by
      filter_upwards [hW h hh hh8 A hA L hround i θ hθ hθd] with y hy hyS
      filter_upwards [hy (hSK hyS), Ioc_mem_nhdsGT (show 0 < h / 10 by positivity)] with ρ h1 h2
      exact ⟨h2.2, h1⟩) (1 / 2 + 8 * h) (by positivity) h hh
  have hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π := fun l => ⟨(hx l).1, (hx l).2.2.2⟩
  have hr10 : ∀ l, r l ≤ h / 10 := fun l => (hx l).2.2.1.1
  choose S' hS' hstep using fun l => (hx l).2.2.1.2
  have hSle : ∀ l, S' l ≤ ∑ l, S' l := fun l => Finset.single_le_sum (fun l _ => hS' l) (Finset.mem_univ l)
  -- the walls
  obtain ⟨N, B, ρ, hN, hB, hρ, HT⟩ := tiltRates4 (L.θ i) h hh
  obtain ⟨η, hη⟩ : ∃ η, η = min h (1 / 4) / 2 := ⟨_, rfl⟩
  rw [← hη] at HT
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 8 := by
    have := min_le_left h (1 / 4)
    rw [hη]
    linarith
  obtain ⟨β, hβ, D₀, hD₀, hgeo⟩ := exists_blocks hN hB hη0 hη1
  obtain ⟨Q₀, HQ⟩ := cellCount M x r h hh hh8 hr hdis h hh
  obtain ⟨Q₁, hQ1⟩ := exists_nat_gt (2 * π / ρ)
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = max Q₀ Q₁ := ⟨_, rfl⟩
  have hQQ : 2 * π / ρ < Q := lt_of_lt_of_le hQ1 (by rw [hQd]; exact_mod_cast le_max_right _ _)
  have hQ' : (0 : ℝ) < Q := lt_trans (by positivity) hQQ
  have hQ : 0 < Q := by exact_mod_cast hQ'
  have hQρ : 2 * π / Q ≤ ρ := by
    rw [div_lt_iff₀ hρ] at hQQ
    rw [div_le_iff₀ hQ']
    linarith
  have HQ := HQ Q (by rw [hQd]; exact le_max_left _ _) hQ
  obtain ⟨D₁, hD₁, hfin⟩ := exists_finite hN hB (Finset.sum_nonneg fun l _ => hS' l) hh hh8 hη0 hη1 hβ x r hr hr10 hdis
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine mass_le hA L ?_
  filter_upwards [hround, hA.diam.eventually_ge_atTop D₀, hA.diam.eventually_ge_atTop D₁, eventually_all.2 hstep, Metric.tendsto_nhds.1 hθ ρ hρ,
    hA.diam.eventually (err_small (180 * Q) (18 * Q * N + 5 * (N + 8) ^ 2 * (2 * π / β + 1) + 1) hh)] with n ho hn0 hn1 hwin hθn herr
  rw [Real.dist_eq] at hθn
  obtain ⟨k, v, hH⟩ := isBareHoop_iff.1 (hA.bare n)
  obtain ⟨α, φ, hα, hφ, ha0, ha1, hBl⟩ := hgeo _ k v _ hH ho hn0
  obtain ⟨c, g, hc, hc9, hw, hsum⟩ := HT (α 0) ha0 ha1 Q hQ hQρ
  obtain ⟨hcount, hint⟩ := HQ (α 0) ha0 ha1
  have hb := hfin _ (A n) k v α φ (L.o n) (L.tri n) hH (hA.opt n).1 (L.del n) hα ho hφ hBl hn1 (θ n) Q hQ c g hc hc9
    (fun q hq hg y h1 h2 o' P' hP' => by
      obtain ⟨V, h3, h4, h5⟩ := hw q hq hg y h1 h2 (θ n) hθn.le o' P' hP'
      exact ⟨V, ⟨h3, h4⟩, h5⟩) _ fun l => (hwin l).mono (hSle l)
  -- the cells off the windows
  have hU := hsum ((Finset.range Q).filter (farCell (α 0) Q x r)) (Finset.filter_subset _ _)
  have hF := hint (fun t => w (L.tilt i t)) (wallBasics_holds.1.comp (by unfold HoopLimit.tilt; fun_prop))
    (fun t => by
      change w (t + 2 * π + π / 2 - L.θ i) = w (t + π / 2 - L.θ i)
      rw [← w_two_pi (t + π / 2 - L.θ i)]
      congr 1
      ring) (fun t => w_bound _) S hS hSt hvol
  have hUF : ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r),
      ∫ y in Set.Ioc (α 0 + q * (2 * π / Q)) (α 0 + (q + 1) * (2 * π / Q)), w (L.θ i - (y + π)) =
      ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r),
      ∫ y in Set.Ioc (α 0 + q * (2 * π / Q)) (α 0 + (q + 1) * (2 * π / Q)), w (L.tilt i (y - π / 2)) := by
    simp only [w_tilt, HoopLimit.tilt]
  rw [hUF, ← Finset.mul_sum] at hU
  -- the windows' masses
  have hK : ∑ l, (L.μ.real (Metric.closedBall (e (x l)) ((1 / 2 + 8 * h) * r l)) + C * h * r l) ≤ 2 * (1 / 2 + 8 * h) * (∫ t in S, L.a t) + h + C * h * (2 * π) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add hmu (mul_le_mul_of_nonneg_left (Cells.sum_r_le x r hr hdis) (by positivity))
  have hKR := mul_le_mul_of_nonneg_right hK (show 0 ≤ radius (A n) from div_nonneg Metric.diam_nonneg two_pos.le)
  -- numbers
  have hsc : ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r), c q ≤ 9 * Q := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => (hc q).1).trans ?_
    refine (Finset.sum_le_sum fun q _ => (hc q).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hmc : (((Finset.range Q).filter fun q => ¬ farCell (α 0) Q x r q ∧ ¬ nearCell h (α 0) Q x r q).card : ℝ) ≤ Q := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range Q).le
  have hW' : (∫ t in turn \ S, w (L.tilt i t)) = ∫ α in turn \ S, w (L.tilt i α) := rfl
  generalize ((Finset.range Q).filter fun q => ¬ farCell (α 0) Q x r q ∧ ¬ nearCell h (α 0) Q x r q).card = m at hb hcount hmc
  generalize ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r), c q = s at hb hU hsc
  generalize ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r),
      ∫ y in Set.Ioc (α 0 + q * (2 * π / Q)) (α 0 + (q + 1) * (2 * π / Q)), w (L.tilt i (y - π / 2)) = u at hU hF
  generalize ∑ l, (L.μ.real (Metric.closedBall (e (x l)) ((1 / 2 + 8 * h) * r l)) + C * h * r l) = κ at hb hKR
  generalize (∫ t in turn \ S, w (L.tilt i t)) = W at hF ⊢
  generalize (∫ t in S, L.a t) = I at hKR ⊢
  have hR : radius (A n) = Metric.diam (A n : Set ℝ²) / 2 := rfl
  have hD4 : 400 ≤ Metric.diam (A n : Set ℝ²) := hD₀.trans hn0
  rw [hR] at hb hKR ⊢
  generalize Metric.diam (A n : Set ℝ²) = D at hb hKR herr hD4 ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = D / √√D := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  rw [← hy] at herr
  have e0 : N * perCell D N Q = D / 2 * (2 * π / Q) + 10 * y + N := by
    rw [perCell, ← hy, mul_add, mul_div_cancel₀ _ hN0.ne', mul_one]
  have e1 : N * perCell D N Q * (s + 9 * m) = D / 2 * (2 * π / Q * s + 9 * (2 * π / Q * m)) + (10 * y + N) * (s + 9 * m) := by
    rw [e0]
    ring
  have e2 : D / 2 * (2 * π / Q * s + 9 * (2 * π / Q * m)) ≤ D / 2 * (W + h + 4 * h + 9 * (200 * h + h)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e3 : (10 * y + N) * (s + 9 * m) ≤ (10 * y + N) * (18 * Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e4 : I * h * (D / 2) ≤ |I| * h * (D / 2) := by
    have := le_abs_self I
    gcongr
  have e5 : (I + W + (16 * |I| + (2 * π * C + 1816)) * h) * (D / 2) =
      D / 2 * (W + h + 4 * h + 9 * (200 * h + h)) + (I + h + C * h * (2 * π)) * (D / 2) + 16 * (|I| * h * (D / 2)) + h * (D / 2) := by ring
  have e6 : (2 * (1 / 2 + 8 * h) * I + h + C * h * (2 * π)) * (D / 2) = (I + h + C * h * (2 * π)) * (D / 2) + 16 * (I * h * (D / 2)) := by ring
  rw [e1] at hb
  rw [e6] at hKR
  rw [e5]
  linarith

end Exchange

open Exchange

/-- **Theorem 5.1**, the exchange. -/
theorem exchange_holds : Exchange := by
  obtain ⟨C, hC, H⟩ := exchange_step
  intro A hA L i S hS hSK
  obtain ⟨L', hround, hmass, ha, f, hf⟩ := recenter A hA L
  obtain ⟨hK, hθ⟩ := hf i
  have key := H A hA L' hround (f i) (turn ∩ S) (measurableSet_Ioc.inter hS) Set.inter_subset_left (Set.inter_subset_right.trans (hSK.trans hK.ge))
  have ht : ∀ α, L'.tilt (f i) α = L.tilt i α := fun α => by rw [HoopLimit.tilt, HoopLimit.tilt, hθ]
  simp only [hmass, ha, ht, Set.sdiff_self_inter] at key
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h0 : 0 < 16 * |∫ α in turn ∩ S, L.a α| + C + 1 := by positivity
  have h1 := key (min (1 / 8) (δ / (16 * |∫ α in turn ∩ S, L.a α| + C + 1))) (lt_min (by norm_num) (div_pos hδ h0)) (min_le_left _ _)
  have h2 : (16 * |∫ α in turn ∩ S, L.a α| + C) * min (1 / 8) (δ / (16 * |∫ α in turn ∩ S, L.a α| + C + 1)) ≤ δ := by
    have h3 := min_le_right (1 / 8) (δ / (16 * |∫ α in turn ∩ S, L.a α| + C + 1))
    rw [le_div_iff₀ h0] at h3
    have h4 : 0 < min (1 / 8) (δ / (16 * |∫ α in turn ∩ S, L.a α| + C + 1)) := lt_min (by norm_num) (div_pos hδ h0)
    linarith
  linarith

end

end E99Hoop
