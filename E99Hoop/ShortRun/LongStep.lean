module

public import E99Hoop.ShortRun.LongScale

@[expose] public section

/-!
# Case (T) of 6.7, part 7: the choice of the scales, and `LongStep` (Lean push HRIM)

`longStep_of`: `LongStep b` from `Rim.StripLattice` ((6.1), first claim), `FlatWindow`, `RimPay b` ((T1)) and `StripPrice b` ((T2)).

The run costs at most `gN` (else there is nothing to show). The depth bands of the lengths `N/2^t` meet each depth at most 10 times (`Lg.top_mult`), so they carry at most `10 gN`
together. Among `S` blocks of scales, each long enough for `Lg.one_scale`, one carries at most the share `1/S` of this. `S` depends on `ι, η, σ, ϑ` only, so finitely many
thresholds `Λ, ρ₀, D₀` are needed (`Lg.fin_bound`).
Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace ShortRun

namespace Lg

open Rim Price

noncomputable section

variable {A : Finset ℝ²}

theorem fin_bound (S : ℕ) (f : ℕ → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s < S, f s ≤ B :=
  ⟨∑ s ∈ Finset.range S, |f s|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ hs =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |f s|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hs))⟩

theorem top_mult {x d : ℝ} (hx : 0 < x) (T : Finset ℕ) (h : ∀ t ∈ T, x / 2 ^ t / 128 ≤ d ∧ d ≤ 6 * (x / 2 ^ t)) : T.card ≤ 10 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  set t₀ := T.min' hne with ht₀
  have h0 := (h t₀ (T.min'_mem hne)).1
  have hsub : T ⊆ Finset.Icc t₀ (t₀ + 9) := by
    intro t ht
    refine Finset.mem_Icc.2 ⟨T.min'_le t ht, ?_⟩
    by_contra hcon
    have h1 : t₀ + 10 ≤ t := by omega
    have h2 := (h t ht).2
    have h3 : (2 : ℝ) ^ t₀ * 1024 ≤ 2 ^ t := by
      have : (2 : ℝ) ^ (t₀ + 10) ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) h1
      rw [pow_add] at this
      norm_num at this
      exact this
    have h4 : x / 2 ^ t ≤ x / 2 ^ t₀ / 1024 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hx.le (by positivity) h3
    have h5 : 0 < x / 2 ^ t₀ := by positivity
    linarith
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  omega

/-- The excess at the depths that belong to the length `N/2^t`. -/
def topEx (H : RimData A) (ι : ℝ) (a : ℤ) (N t : ℕ) : ℝ := exIn H.tri (H.band a N (ι * N / 2 ^ t / 128) (6 * (ι * N / 2 ^ t)))

theorem top_sum (H : RimData A) {ι : ℝ} (hι : 0 < ι) (a : ℤ) {N : ℕ} (hN : (0 : ℝ) < N) (T : Finset ℕ) (hT : ∀ t ∈ T, 1 ≤ t) :
    ∑ t ∈ T, topEx H ι a N t ≤ 10 * H.cost ι a N := by
  have hιN : 0 < ι * N := by positivity
  have h := level_sum_le H T (fun t => H.band a N (ι * N / 2 ^ t / 128) (6 * (ι * N / 2 ^ t))) (H.band a N 0 (3 * ι * N)) 10
    (fun t ht => band_sub H le_rfl le_rfl (by positivity) (by
      have h1 : (2 : ℝ) ≤ 2 ^ t := by
        have : (2 : ℝ) ^ 1 ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (hT t ht)
        rwa [pow_one] at this
      have h2 : ι * N / 2 ^ t ≤ ι * N / 2 := div_le_div_of_nonneg_left hιN.le (by norm_num) h1
      linarith))
    fun z s _ hz => top_mult hιN (d := depth A z) s fun t ht => (hz t ht).2.2
  rw [Nat.cast_ofNat] at h
  exact h

/-- The bands of the levels `0, …, q` above leaves of `N/2^(m+q)` sides are among those of the lengths `N/2^t`, `m ≤ t ≤ m + q`. -/
theorem lev_le_top (H : RimData A) {ι : ℝ} (hι : 0 < ι) (a : ℤ) {N m q : ℕ} (hN : 2 ^ m * 2 ^ q ≤ N) :
    ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * (N / (2 ^ m * 2 ^ q) : ℕ)) l) ≤ ∑ t ∈ Finset.Icc m (m + q), topEx H ι a N t := by
  have e : ∑ t ∈ Finset.Icc m (m + q), topEx H ι a N t = ∑ l ∈ Finset.range (q + 1), topEx H ι a N (m + q - l) := by
    refine Finset.sum_nbij' (fun t => m + q - t) (fun l => m + q - l) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    · intro l hl
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc]
      omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      omega
    · intro l hl
      rw [Finset.mem_range] at hl
      omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [show m + q - (m + q - t) = t by omega]
  rw [e]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl : l ≤ q := by have := Finset.mem_range.1 hl; omega
  set n := N / (2 ^ m * 2 ^ q) with hn
  have hQ : 0 < 2 ^ m * 2 ^ q := by positivity
  have hn1 : 1 ≤ n := (Nat.one_le_div_iff hQ).2 hN
  have h1 : 2 ^ m * 2 ^ q * n ≤ N := Nat.mul_div_le N _
  have h2 : N ≤ 2 * (2 ^ m * 2 ^ q * n) := by
    have h3 := Nat.div_add_mod N (2 ^ m * 2 ^ q)
    have h4 := Nat.mod_lt N hQ
    have h5 : 2 ^ m * 2 ^ q ≤ 2 ^ m * 2 ^ q * n := Nat.le_mul_of_pos_right _ hn1
    rw [← hn] at h3
    omega
  have h1' : (2 : ℝ) ^ m * 2 ^ q * n ≤ N := by exact_mod_cast h1
  have h2' : (N : ℝ) ≤ 2 * (2 ^ m * 2 ^ q * n) := by exact_mod_cast h2
  have h3 : (2 : ℝ) ^ m * 2 ^ q = 2 ^ l * 2 ^ (m + q - l) := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h3] at h1' h2'
  have hp : (0 : ℝ) < 2 ^ (m + q - l) := by positivity
  have k1 : (n : ℝ) * 2 ^ l ≤ N / 2 ^ (m + q - l) := by rw [le_div_iff₀ hp]; linarith
  have k2 : (N : ℝ) / 2 ^ (m + q - l) ≤ 2 * (n * 2 ^ l) := by rw [div_le_iff₀ hp]; linarith
  have k3 := mul_le_mul_of_nonneg_left k1 hι.le
  have k4 := mul_le_mul_of_nonneg_left k2 hι.le
  refine exIn_mono H (band_sub H le_rfl le_rfl ?_ ?_)
  · rw [mul_div_assoc]
    linarith
  · rw [mul_div_assoc]
    linarith

end

end Lg

open Rim Price

noncomputable section

set_option maxHeartbeats 1600000 in
/-- **Case (T)** from its parts. -/
theorem longStep_of {b : ℝ} (hb : 0 < b) (hSL : Rim.StripLattice) (hFW : FlatWindow) (hRP : RimPay b) (hSP : StripPrice b) : LongStep b := by
  obtain ⟨C, hC, hRP⟩ := hRP
  obtain ⟨σ₀, hσ₀, hSt⟩ := Lg.stripAt_of hSP
  refine ⟨min (min (1 / 200) σ₀) (b / (100 * (C + 1))), lt_min (lt_min (by norm_num) hσ₀) (by positivity), fun ι hι hι₀ η σ ϑ N₀ hη _ hσ hσι hϑ hϑb hU => ?_⟩
  have hι1 : ι ≤ 1 / 200 := hι₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ1 : σ ≤ σ₀ := hσι.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ2 : σ ≤ 1 / 200 := hσι.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCι : C * ι ≤ b / 100 := by
    have h1 := hι₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨ϑA, hϑA, XA, hA⟩ := Lg.halves hSL hι hι1 hη hσ hϑ hU
  obtain ⟨ϑR, hϑR, ΛR, ρR, hρR, DR, hR⟩ := hRP ι hι hι1 (b / 100) (by positivity)
  obtain ⟨ϑL, hϑL, NL, hL⟩ := hSL (ι / 32) (4 * ι) (by positivity) (by linarith) (by linarith) σ hσ (σ * ι ^ 2 / 8) (by positivity)
  obtain ⟨ϑ₂, hϑ₂0, hϑ₂1, hϑ₂2, hϑ₂3, hϑ₂4⟩ : ∃ ϑ₂ > 0, ϑ₂ ≤ ϑ ∧ ϑ₂ ≤ ι * b / 40 ∧ ϑ₂ ≤ ϑR ∧ ϑ₂ ≤ ϑL :=
    ⟨min (min ϑ (ι * b / 40)) (min ϑR ϑL), lt_min (lt_min hϑ (by positivity)) (lt_min hϑR hϑL), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hLat : ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), NL ≤ N → (N : ℝ) ≤ H.D / 1000 →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → ∃ (θ : ℝ) (p : ℝ²), Lg.WideFit H ι σ a N θ p := by
    intro A H a N h1 h2 h3
    refine hL A H a N h1 h2 ((Lg.exIn_mono H (Lg.band_sub H le_rfl le_rfl ?_ ?_)).trans (h3.trans (mul_le_mul_of_nonneg_right hϑ₂4 (Nat.cast_nonneg _))))
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
  have hRim : ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), DR ≤ H.D → ΛR * √H.D ≤ N → (N : ℝ) ≤ ρR * H.D →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → 98 / 100 * b * N ≤ exIn H.tri (H.band a N 0 (ι * N / 2)) := by
    intro A H a N h1 h2 h3 h4
    have h5 : 0 ≤ ι * N := by positivity
    have h6 := hR A H a N h1 h2 h3 ((Lg.exIn_mono H (Lg.band_sub H le_rfl le_rfl le_rfl (by linarith))).trans
      (h4.trans (mul_le_mul_of_nonneg_right hϑ₂3 (Nat.cast_nonneg _))))
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h6
    linarith
  -- the scales
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt (160 * b / ϑA) (one_lt_two (α := ℝ))
  have hscale : ∀ m : ℕ, ∃ q : ℕ, ∃ X Λ ρ : ℝ, 0 < ρ ∧ (m₁ + 3 ≤ m → ∀ (A : Finset ℝ²) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), DR ≤ H.D →
      X ≤ N → Λ * √H.D ≤ N → (N : ℝ) ≤ ρ * H.D → 0 ≤ g → g ≤ √3 * b → Right H ι σ ϑ η θr a N → Lg.Shorter H ι σ ϑ η θr g N₀ V a N →
      ϑA * N < exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) →
      ∑ l ∈ Finset.range (q + 1), exIn H.tri (Lg.lev H a N (ι * (N / (2 ^ m * 2 ^ q) : ℕ)) l) ≤ ϑ₂ * (ϑA / (160 * b)) * N → NotBad H ι g V a N) := by
    intro m
    by_cases hm : m₁ + 3 ≤ m
    · have h8 : 8 ≤ 2 ^ m := by
        have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hbm : 160 * b / ϑA ≤ ((2 ^ m : ℕ) : ℝ) := by
        push_cast
        exact hm₁.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      obtain ⟨q, X, Λ, ρ, hρ, h⟩ := Lg.one_scale hb hι hι1 hσ hσ1 hσ2 hη hϑb hϑ₂0 hϑ₂1 hϑ₂2 hSt hFW hU hLat hρR hRim hϑA (2 ^ m) h8 hbm
      exact ⟨q, X, Λ, ρ, hρ, fun _ => h⟩
    · exact ⟨0, 0, 0, 1, one_pos, fun h => absurd h hm⟩
  choose q X Λ ρ hρ hsc using hscale
  obtain ⟨S, hS⟩ := exists_nat_gt (20 * b / (ϑ₂ * (ϑA / (160 * b))))
  have hβ : 0 < ϑ₂ * (ϑA / (160 * b)) := by positivity
  have hS0 : (0 : ℝ) < S := lt_trans (by positivity) hS
  set st := Lg.start q (m₁ + 3) with hst
  obtain ⟨BX, hBX0, hBX⟩ := Lg.fin_bound S fun s => X (st s)
  obtain ⟨BQ, hBQ0, hBQ⟩ := Lg.fin_bound S fun s => (2 : ℝ) ^ st s * 2 ^ q (st s)
  obtain ⟨BΛ, hBΛ0, hBΛ⟩ := Lg.fin_bound S fun s => Λ (st s)
  obtain ⟨Bρ, hBρ0, hBρ⟩ := Lg.fin_bound S fun s => 1 / ρ (st s)
  -- the thresholds
  set Y := BX + BQ + |XA| + 1 with hY
  have hY1 : 1 ≤ Y := by have := abs_nonneg XA; linarith
  refine ⟨BΛ + 1, min (1 / 1000) (1 / (Bρ + 1)), lt_min (by norm_num) (by positivity), max DR (Y ^ 2), fun A H g θr V a N hg0 hg hD hΛN hρN hQ hsh => ?_⟩
  have hD0 : 0 < H.D := by have := H.D_ge; linarith
  have hYD : Y ≤ √H.D := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hD)
  have hsD := Real.sqrt_nonneg H.D
  have hYN : Y ≤ N := by
    have : 0 ≤ BΛ * √H.D := by positivity
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hND : (N : ℝ) ≤ H.D / 1000 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / 1000 : ℝ) (1 / (Bρ + 1))) hD0.le
    linarith
  by_cases hcase : exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) ≤ ϑA * N
  · exact hA A H g θr V a N (by linarith [le_abs_self XA]) hND hQ hsh hcase
  rw [not_le] at hcase
  by_contra hbad
  have hcost : H.cost ι a N ≤ 2 * b * N := by
    unfold NotBad at hbad
    rw [not_lt] at hbad
    have h1 : 0 ≤ share V a N := by unfold share; positivity
    have h2 : √3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h3 : g * N ≤ 2 * b * N := mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_right h2 hb.le)) hN0.le
    linarith
  have hst0 : ∀ s, m₁ + 3 ≤ st s := fun s => Lg.start_mono q (m₁ + 3) (Nat.zero_le s)
  obtain ⟨s, hs, hsum⟩ := Lg.exists_scale q (m₁ + 3) S (Nat.cast_pos.1 hS0) (f := Lg.topEx H ι a N) (B := 20 * b * N) (by
    refine (Lg.top_sum H hι a hN0 _ fun t ht => ?_).trans (by linarith)
    have := (Finset.mem_Ico.1 ht).1
    omega)
  rw [← hst] at hsum
  refine hbad (hsc (st s) (hst0 s) A H g θr V a N ((le_max_left _ _).trans hD) ?_ ?_ ?_ hg0 hg hQ hsh hcase ?_)
  · have := hBX s hs
    linarith [abs_nonneg XA]
  · have h1 := mul_le_mul_of_nonneg_right (hBΛ s hs) hsD
    linarith
  · refine hρN.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hD0.le)
    rw [one_div_le (by positivity) (hρ _)]
    linarith [hBρ s hs]
  · refine (Lg.lev_le_top H hι a ?_).trans (hsum.trans ?_)
    · have h1 := hBQ s hs
      have h2 : ((2 ^ st s * 2 ^ q (st s) : ℕ) : ℝ) ≤ N := by
        push_cast
        linarith [abs_nonneg XA]
      exact Nat.cast_le.1 h2
    · rw [div_le_iff₀ hS0]
      rw [div_lt_iff₀ hβ] at hS
      have := mul_le_mul_of_nonneg_right hS.le hN0.le
      linarith

end

end ShortRun

end E99Hoop
