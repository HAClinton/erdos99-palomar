module

public import E99Hoop.ShortRun.Main

@[expose] public section

/-!
# Case (T) of 6.7 for prices up to `1.95 b`

`LongStep' b`, `longStep' : ExistsWave b → LongStep' b`: `ShortRun.LongStep b` with `g ≤ 1.95 b` in the place of `g ≤ √3 b`. Only the sum at the end (`final_arith'`) is another. Written by a script.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Slim.S06

open ShortRun ShortRun.Lg Rim E99Hoop.Price

noncomputable section

variable {A : Finset ℝ²}

/-- **Case (T).** A run that is long against `√D` is not bad if no shorter run of the class inside it, of at least the `C`-th part of its length, is bad; for prices up to `1.95 b`. -/
def LongStepC (b : ℝ) : Prop :=
  ∃ ι₀ > 0, ∀ ι : ℝ, 0 < ι → ι ≤ ι₀ → ∀ η σ ϑ N₀ : ℝ, 0 < η → η < 1 / 100 → 0 < σ → σ ≤ ι₀ → 0 < ϑ → ϑ ≤ ι * b / 8 → Unique ι σ η N₀ →
    ∃ Λ : ℝ, ∃ C > 0, ∃ ρ₀ > 0, ∃ D₀ : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), 0 ≤ g → g ≤ 39 / 20 * b → D₀ ≤ H.D →
      Λ * √H.D ≤ N → (N : ℝ) ≤ ρ₀ * H.D → Right H ι σ ϑ η θr a N → Lg.Shorter H ι σ ϑ η θr g (N / C) V a N → NotBad H ι g V a N

theorem shorter_mono {A : Finset ℝ²} {H : RimData A} {ι σ ϑ η θr g N₁ N₂ : ℝ} {V : Finset ℤ} {a : ℤ} {N : ℕ} (h : Lg.Shorter H ι σ ϑ η θr g N₁ V a N) (h1 : N₁ ≤ N₂) :
    Lg.Shorter H ι σ ϑ η θr g N₂ V a N := fun a' N' h2 h3 h4 h5 => h a' N' h2 h3 h4 (h1.trans h5)

theorem final_arithC {b g ϑA N nG B w Q T sh cG cW E C : ℝ} (hb : 0 < b) (hg0 : 0 ≤ g) (hg : g ≤ 39 / 20 * b) (hu : 0 < ϑA * N) (hw : 0 ≤ w) (hB0 : 0 ≤ B)
    (hQ0 : 0 ≤ Q) (hN : N ≤ nG + B + w + Q) (hB : b * B ≤ ϑA * N / 800) (hQ : b * Q ≤ ϑA * N / 800) (hT : b * T ≤ ϑA * N / 800) (h1 : g * nG - sh ≤ cG)
    (h2 : 98 / 100 * b * w ≤ cW) (h3 : ϑA * N < E) (h4 : 98 / 100 * b * w - 296 / 100 * (b * T) ≤ E) (h5 : cG + cW + E ≤ C) : g * N - sh < C := by
  have k1 := mul_le_mul_of_nonneg_left hN hg0
  have k2 := mul_le_mul_of_nonneg_right hg (add_nonneg hB0 hQ0)
  have k3 := mul_le_mul_of_nonneg_right hg hw
  have k4 : 0 ≤ b * w := mul_nonneg hb.le hw
  rcases le_total (b * w) (ϑA * N) with h | h
  · linarith
  · linarith

/-- **The two halves**: `Lg.halves` with runs of at least a third of the length. -/
theorem halvesC (hSL : StripLattice) {ι η σ ϑ N₀ : ℝ} (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hη : 0 < η) (hσ : 0 < σ) (hϑ : 0 < ϑ) (hU : Unique ι σ η N₀) :
    ∃ ϑA > 0, ∃ X : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), X ≤ N → (N : ℝ) ≤ H.D / 1000 → Right H ι σ ϑ η θr a N →
      Shorter H ι σ ϑ η θr g (N / 3) V a N → exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) ≤ ϑA * N → NotBad H ι g V a N := by
  obtain ⟨ϑS, hϑS, NS, hS⟩ := hSL (ι / 3) (2 * ι) (by positivity) (by linarith) (by linarith) σ hσ (σ * ι ^ 2 / 9) (by positivity)
  refine ⟨min (ϑ / 3) ϑS, lt_min (by positivity) hϑS, max (max NS (3 * N₀)) 10, fun A H g θr V a N hN hND hQ hsh hex => ?_⟩
  have hN1 : NS ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : 3 * N₀ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : (10 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN₀ : N₀ ≤ N := by
    by_cases h : 0 ≤ N₀
    · linarith
    · linarith
  have hD := H.D_ge
  obtain ⟨Λ, p, hΛ⟩ := hS A H a N hN1 hND (by
    refine le_trans (Lg.exIn_mono H (band_sub H le_rfl le_rfl ?_ ?_)) (hex.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0.le))
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring))
  have hm : σ * ι ^ 2 / 9 * (N : ℝ) ^ 2 ≤ σ * ι ^ 2 * (N : ℝ) ^ 2 := by
    have : 0 ≤ σ * ι ^ 2 * (N : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨θ, pθ, hθ, hθr⟩ := hQ.lat
  have hιN : 0 < ι * N := by positivity
  have hdir : tiltDist Λ θr ≤ 9 / 2 * η / N := by
    have h1 : H.FitsStrip ι σ a N Λ p := fits_sub H le_rfl le_rfl (by linarith) (by linarith) (by linarith) le_rfl hm hΛ
    have h2 := hU A H a N hN₀ hND Λ θ p pθ h1 hθ
    have h3 := tiltDist_triangle Λ θ θr
    have h4 : 9 / 2 * η / (N : ℝ) = η / (2 * N) + 4 * η / N := by field_simp; ring
    linarith
  -- a run inside of about half the length is in the class, so not bad
  have key : ∀ (a' : ℤ) (h : ℕ), a ≤ a' → a' + h ≤ a + N → (N : ℝ) / 3 ≤ h → (h : ℝ) ≤ 3 / 5 * N → NotBad H ι g V a' h := by
    intro a' h h1 h2 h3 h4
    have hh0 : (0 : ℝ) < h := by linarith
    have hhN : (h : ℝ) < N := by linarith
    refine hsh a' h h1 h2 (by exact_mod_cast hhN) h3 ⟨?_, Λ, p, ?_, ?_⟩
    · refine le_trans (Lg.exIn_mono H (band_sub H h1 h2 ?_ ?_)) (hex.trans ?_)
      · have := mul_le_mul_of_nonneg_left h3 hι.le
        linarith
      · have := mul_le_mul_of_nonneg_left hhN.le hι.le
        linarith
      · calc min (ϑ / 3) ϑS * N ≤ ϑ / 3 * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN0.le
          _ = ϑ * (N / 3) := by ring
          _ ≤ ϑ * h := mul_le_mul_of_nonneg_left h3 hϑ.le
    · refine fits_sub H h1 h2 (by linarith) ?_ ?_ le_rfl ?_ hΛ
      · have := mul_le_mul_of_nonneg_left h3 hι.le
        linarith
      · have := mul_le_mul_of_nonneg_left hhN.le hι.le
        linarith
      · have h5 : ((N : ℝ) / 3) ^ 2 ≤ (h : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ σ * ι ^ 2 by positivity)
        calc σ * ι ^ 2 / 9 * (N : ℝ) ^ 2 = σ * ι ^ 2 * ((N : ℝ) / 3) ^ 2 := by ring
          _ ≤ _ := h6
    · refine hdir.trans ((div_le_div_iff₀ hN0 hh0).2 ?_)
      have := mul_le_mul_of_nonneg_left h4 hη.le
      nlinarith [mul_pos hη hN0]
  obtain ⟨h, k, hhk, h1, h2⟩ : ∃ h k : ℕ, h + k = N ∧ k ≤ h ∧ h ≤ k + 1 := ⟨N - N / 2, N / 2, by omega, by omega, by omega⟩
  have e1 : (h : ℝ) + k = N := by exact_mod_cast hhk
  have e2 : (k : ℝ) ≤ h := by exact_mod_cast h1
  have e3 : (h : ℝ) ≤ k + 1 := by exact_mod_cast h2
  have n1 := key a h le_rfl (by omega) (by linarith) (by linarith)
  have n2 := key (a + h) k (by omega) (by omega) (by linarith) (by linarith)
  have hcost : H.cost ι a h + H.cost ι (a + h) k ≤ H.cost ι a N := by
    refine exIn_add_le H (fun z hz => band_disj H (b := a + N) le_rfl (by omega) (by push_cast; linarith) hz) ?_ ?_
    · refine band_sub H le_rfl (by omega) le_rfl ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · refine band_sub H (by omega) (by omega) le_rfl ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hshare : share V a h + share V (a + h) k ≤ share V a N := by
    have h3 := sum_share_le V (Finset.univ : Finset (Fin 2)) ![a, a + h] ![h, k] a N
      (fun i _ => by fin_cases i <;> simp <;> omega) (fun i _ j _ hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    simpa using h3
  unfold NotBad at n1 n2 ⊢
  have : g * N = g * h + g * k := by rw [← e1]; ring
  linarith

set_option maxHeartbeats 1600000 in
theorem one_scaleC {b ι σ η ϑ ϑ₂ N₀ ϑA σ₀ NL ΛR ρR DR : ℝ} (hb : 0 < b) (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hσ : 0 < σ) (hσ1 : σ ≤ σ₀) (hσ2 : σ ≤ 1 / 200) (hη : 0 < η)
    (hϑ : ϑ ≤ ι * b / 8) (hϑ₂0 : 0 < ϑ₂) (hϑ₂ϑ : ϑ₂ ≤ ϑ) (hϑ₂ : ϑ₂ ≤ ι * b / 40) (hSt : StripAt b σ₀) (hFW : FlatWindow) (hU : Unique ι σ η N₀)
    (hLat : ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), NL ≤ N → (N : ℝ) ≤ H.D / 1000 → exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N →
      ∃ (θ : ℝ) (p : ℝ²), WideFit H ι σ a N θ p)
    (hρR : 0 < ρR) (hRim : ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), DR ≤ H.D → ΛR * √H.D ≤ N → (N : ℝ) ≤ ρR * H.D →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → 98 / 100 * b * N ≤ exIn H.tri (H.band a N 0 (ι * N / 2)))
    (hϑA : 0 < ϑA) (K : ℕ) (hK : 8 ≤ K) (hKϑ : 800 * b / ϑA ≤ K) :
    ∃ q : ℕ, ∃ X Λ : ℝ, ∃ ρ > 0, ∀ (A : Finset ℝ²) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), DR ≤ H.D → X ≤ N → Λ * √H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
      0 ≤ g → g ≤ 39 / 20 * b → Right H ι σ ϑ η θr a N → Shorter H ι σ ϑ η θr g (N / (2 * (K * 2 ^ q))) V a N → ϑA * N < exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) →
      ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * (N / (K * 2 ^ q) : ℕ)) l) ≤ ϑ₂ * (ϑA / (800 * b)) * N → NotBad H ι g V a N := by
  classical
  have hK0 : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  obtain ⟨M, XS, hS⟩ := strip_use hb hSt hι hι1 hσ hσ1 hσ2 hϑ hϑ₂ K hK
  obtain ⟨ρF, hρF, NF, hF⟩ := hFW (ι / (25 * K)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith)
  obtain ⟨q₀, hq₀⟩ := pow_unbounded_of_one_lt (M / η) (one_lt_two (α := ℝ))
  set q := q₀ + 3 with hq
  have h2q : (8 : ℝ) ≤ 2 ^ q := by
    have : (1 : ℝ) ≤ 2 ^ q₀ := one_le_pow₀ (by norm_num)
    rw [hq, pow_add]
    linarith
  have hMq : M ≤ η * 2 ^ q := by
    have h1 := (div_lt_iff₀ hη).1 hq₀
    have h2 : (2 : ℝ) ^ q₀ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    linarith
  set Q : ℝ := K * 2 ^ q with hQ
  have hQ0 : 0 < Q := by positivity
  set X : ℝ := Q * (|N₀| + |NL| + |XS| + 102) + 800 * b * Q / ϑA + |NF| with hX
  refine ⟨q, X, 2 * K * |ΛR|, min (min (1 / 1000) ρR) ρF, lt_min (lt_min (by norm_num) hρR) hρF, fun A H g θr V a N hDR hN hΛN hρN hg0 hg hR hsh hex hlev => ?_⟩
  have hD := H.D_ge
  have hD0 : 0 < H.D := by linarith
  have hN1 : (N : ℝ) ≤ H.D / 1000 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left (1 / 1000 : ℝ) ρR) : min (min (1 / 1000) ρR) ρF ≤ 1 / 1000) hD0.le
    linarith
  have hN2 : (N : ℝ) ≤ ρR * H.D := hρN.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hD0.le)
  have hN3 : (N : ℝ) ≤ ρF * H.D := hρN.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le)
  -- the size of a leaf
  set n := N / (K * 2 ^ q) with hn
  have hKq : 0 < K * 2 ^ q := by positivity
  have hnN : K * 2 ^ q * n ≤ N := Nat.mul_div_le N _
  have hNn : N < K * 2 ^ q * n + K * 2 ^ q := by
    have h1 := Nat.div_add_mod N (K * 2 ^ q)
    have h2 := Nat.mod_lt N hKq
    rw [← hn] at h1
    omega
  have hnN' : Q * n ≤ N := by
    have : ((K * 2 ^ q * n : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hnN
    push_cast at this
    exact this
  have hNn' : (N : ℝ) < Q * n + Q := by
    have : (N : ℝ) < ((K * 2 ^ q * n + K * 2 ^ q : ℕ) : ℝ) := Nat.cast_lt.2 hNn
    push_cast at this
    exact this
  have hx1 : 0 ≤ 800 * b * Q / ϑA := by positivity
  have hx2 : 0 ≤ Q * (|N₀| + |NL| + |XS|) := by positivity
  have hnX : |N₀| + |NL| + |XS| + 101 < n := by
    have h1 : Q * (|N₀| + |NL| + |XS| + 102) < Q * (n + 1) := by
      have := abs_nonneg NF
      linarith
    have := lt_of_mul_lt_mul_left h1 hQ0.le
    linarith
  have a1 := abs_nonneg N₀
  have a2 := abs_nonneg NL
  have a3 := abs_nonneg XS
  have hnN₀ : N₀ ≤ n := by linarith [le_abs_self N₀]
  have hnNL : NL ≤ n := by linarith [le_abs_self NL]
  have hnXS : XS ≤ n := by linarith [le_abs_self XS]
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := Nat.cast_pos.1 hn0
  have hnC : (N : ℝ) / (2 * Q) ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (Nat.one_le_cast.2 hn1 : (1 : ℝ) ≤ n) hQ0.le]
  have hN0 : (0 : ℝ) < N := by
    have : 0 < Q * n := by positivity
    linarith
  -- the runs of level q
  set S := 2 ^ q * n with hSdef
  have hSc : (S : ℝ) = 2 ^ q * n := by rw [hSdef]; push_cast; ring
  have hKS : K * S ≤ N := by rw [hSdef, ← mul_assoc]; exact hnN
  have hQS : Q * n = K * S := by rw [hSc, hQ]; ring
  have hnS : (n : ℝ) ≤ S := by rw [hSc]; nlinarith
  have hS0 : (0 : ℝ) < S := hn0.trans_le hnS
  have hS1 : 1 ≤ S := Nat.cast_pos.1 hS0
  have hNKS : (N : ℝ) ≤ 103 / 100 * (K * S) := by
    rw [← hQS]
    have h1 : Q * 101 ≤ Q * n := mul_le_mul_of_nonneg_left (by linarith) hQ0.le
    linarith
  have hKS' : (K : ℝ) * S ≤ N := hQS ▸ hnN'
  have hSN : (S : ℝ) ≤ N := by nlinarith
  have hbQ : b * Q ≤ ϑA * N / 800 := by
    have h1 : 800 * b * Q / ϑA ≤ N := by
      have : 0 ≤ Q * (|N₀| + |NL| + |XS| + 102) := by positivity
      linarith [abs_nonneg NF]
    rw [div_le_iff₀ hϑA] at h1
    linarith
  have hbS : b * S ≤ ϑA * N / 800 := by
    rw [div_le_iff₀ hϑA] at hKϑ
    have h1 := mul_le_mul_of_nonneg_right hKϑ hS0.le
    have h2 := mul_le_mul_of_nonneg_left hKS' hϑA.le
    linarith
  have hlev_le : ∀ l ≤ q, ((2 ^ l * n : ℕ) : ℝ) ≤ S := by
    intro l hl
    exact Nat.cast_le.2 (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by norm_num) hl))
  have hlev_ge : ∀ l : ℕ, (n : ℝ) ≤ ((2 ^ l * n : ℕ) : ℝ) := by
    intro l
    exact Nat.cast_le.2 (Nat.le_mul_of_pos_left n (by positivity))
  -- the lattices of the clean runs
  have hex_lat : ∀ l k : ℕ, ∃ (θ : ℝ) (p : ℝ²), l ≤ q → NodeClean H ι ϑ₂ a n l k → WideFit H ι σ (node a n l k) (2 ^ l * n) θ p := by
    intro l k
    by_cases h : l ≤ q ∧ NodeClean H ι ϑ₂ a n l k
    · obtain ⟨θ, p, h1⟩ := hLat A H (node a n l k) (2 ^ l * n) (hnNL.trans (hlev_ge l)) (((hlev_le l h.1).trans hSN).trans hN1) h.2
      exact ⟨θ, p, fun _ _ => h1⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Λ p hΛ using hex_lat
  obtain ⟨θ, pθ, hθ, hθr⟩ := hR.lat
  -- the leaves below unclean runs
  obtain ⟨B, hBmem, hBcard⟩ : ∃ B : Finset ℕ, (∀ j < K * 2 ^ q, (∃ l ≤ q, ¬ NodeClean H ι ϑ₂ a n l (j / 2 ^ l)) → j ∈ B) ∧
      ϑ₂ * (n * B.card) ≤ ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * n) l) := by
    refine ⟨_, fun j hj h => Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h⟩, bad_le H a N K q n hnN (by linarith) (NodeClean H ι ϑ₂ a n) (fun l k _ _ h => ?_) hϑ₂0⟩
    have h1 := (not_le.1 h).le
    have e1 : ι * ((2 ^ l * n : ℕ) : ℝ) = ι * n * 2 ^ l := by push_cast; ring
    rw [e1] at h1
    push_cast at h1
    exact h1
  have hBN : b * (n * B.card) ≤ ϑA * N / 800 := by
    have h1 := hBcard.trans hlev
    rw [mul_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h1 hϑ₂0) hb.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  -- the turned runs and the good leaves
  set W := (Finset.range K).filter fun k => NodeClean H ι ϑ₂ a n q k ∧ M ≤ S * tiltDist (Λ q k) θ with hW
  set G := (Finset.range (K * 2 ^ q)).filter fun j => (∀ l ≤ q, NodeClean H ι ϑ₂ a n l (j / 2 ^ l)) ∧ j / 2 ^ q ∉ W with hG
  have hWK : ∀ k ∈ W, k < K := fun k hk => Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  have hcount := count_leaves K q W G B fun j hj => by
    by_cases h1 : j / 2 ^ q ∈ W
    · exact Or.inl h1
    · by_cases h2 : ∀ l ≤ q, NodeClean H ι ϑ₂ a n l (j / 2 ^ l)
      · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h2, h1⟩))
      · push Not at h2
        exact Or.inr (Or.inr (hBmem j hj h2))
  have hcount' : Q ≤ G.card + B.card + 2 ^ q * W.card := by
    have : ((K * 2 ^ q : ℕ) : ℝ) ≤ ((G.card + B.card + 2 ^ q * W.card : ℕ) : ℝ) := Nat.cast_le.2 hcount
    push_cast at this
    exact this
  have h2n : 2 * n ≤ N := by
    have h1 : 2 ≤ K * 2 ^ q := by
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      nlinarith
    exact (Nat.mul_le_mul_right n h1).trans hnN
  have hleafend : ∀ j ∈ G, j * n + n ≤ N := fun j hj => by
    have h1 := Nat.mul_le_mul_right n (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
    rw [Nat.succ_mul] at h1
    omega
  have hnode0 : ∀ j, node a n 0 j = a + ((j * n : ℕ) : ℤ) := fun j => by rw [node, pow_zero, one_mul]
  have hgood : ∀ j ∈ G, g * n - share V (node a n 0 j) n ≤ H.cost ι (node a n 0 j) n := by
    intro j hj
    obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.1 hj
    have hjK : j / 2 ^ q < K := (Nat.div_lt_iff_lt_mul (by positivity)).2 (Finset.mem_range.1 hj1)
    have hj4 : ((2 ^ q * n : ℕ) : ℝ) * tiltDist (Λ q (j / 2 ^ q)) θ < M := by
      by_contra hcon
      exact hj3 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjK, hj2 q le_rfl, not_lt.1 hcon⟩)
    have hc0 := hj2 0 (Nat.zero_le _)
    rw [pow_zero, Nat.div_one] at hc0
    have hr := good_leaf hι hσ hη hU hϑ₂ϑ hn1 hnN₀ (by rw [← hSc]; exact hSN.trans hN1) h2n hMq (fun l hl => hΛ l _ hl (hj2 l hl)) hc0 hθr hj4
    have h1 := hleafend j hj
    exact (hsh (node a n 0 j) n (by rw [hnode0]; omega) (by rw [hnode0]; omega) (by omega) hnC hr).le
  have hshare : ∑ j ∈ G, share V (node a n 0 j) n ≤ share V a N := by
    refine sum_share_le V G (fun j => node a n 0 j) (fun _ => n) a N (fun j hj => ?_) fun i hi j hj hij => ?_
    · have h1 := hleafend j hj
      simp only [hnode0]
      constructor <;> omega
    · simp only [hnode0]
      rcases lt_or_gt_of_ne hij with h | h
      · left
        have h1 := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at h1
        omega
      · right
        have h1 := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at h1
        omega
  have hsumG : g * (n * G.card) - share V a N ≤ ∑ j ∈ G, H.cost ι (node a n 0 j) n := by
    have h1 := Finset.sum_le_sum hgood
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hrimΛ : ΛR * √H.D ≤ S := by
    have h1 : ΛR * √H.D ≤ |ΛR| * √H.D := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    have h2 : K * (2 * (|ΛR| * √H.D)) ≤ K * (103 / 100 * S) := by linarith
    have h3 := le_of_mul_le_mul_left h2 hKpos
    linarith
  have hsumW : 98 / 100 * b * (S * W.card) ≤ ∑ k ∈ W, exIn H.tri (H.band (node a n q k) S 0 (ι * S / 2)) := by
    have h1 : ∑ _k ∈ W, 98 / 100 * b * (S : ℝ) ≤ ∑ k ∈ W, exIn H.tri (H.band (node a n q k) S 0 (ι * S / 2)) :=
      Finset.sum_le_sum fun k hk => hRim A H (node a n q k) S hDR hrimΛ (hSN.trans hN2) (Finset.mem_filter.1 hk).2.1
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  -- below
  have hdeep := hS A H a N S θ pθ W (Λ q) (p q) (hnXS.trans hnS) hS1 hKS hNKS
    (hF A H a N (by
      have : 0 ≤ Q * (|N₀| + |NL| + |XS| + 102) := by positivity
      linarith [le_abs_self NF]) hN3) hθ hR.clean fun k hk => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hk
        exact ⟨Finset.mem_range.1 h1, hΛ q k le_rfl h2, h2, h3⟩
  have hιS : 0 < ι * S := by positivity
  have hιSN : 8 * (ι * S) ≤ ι * N := by
    have h1 : 8 * (S : ℝ) ≤ N := (mul_le_mul_of_nonneg_right hK0 hS0.le).trans hKS'
    have := mul_le_mul_of_nonneg_left h1 hι.le
    linarith
  have hE : ϑA * N < exIn H.tri (H.band a N (6 / 10 * (ι * S)) (3 * ι * N)) :=
    hex.trans_le (ShortRun.Lg.exIn_mono H (band_sub H le_rfl le_rfl (by linarith) le_rfl))
  have hsplit := cost_split H (X := ι * S / 2) (Y := 6 / 10 * (ι * S)) (a := a) (N := N) (K := K) (q := q) (n := n) hι (by linarith) hnN W G hWK
    (fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2.2⟩)
    (by
      have h1 : 8 * (n : ℝ) ≤ S := by rw [hSc]; exact mul_le_mul_of_nonneg_right h2q hn0.le
      have := mul_le_mul_of_nonneg_left h1 hι.le
      linarith) le_rfl (by linarith) (by linarith)
  refine final_arithC (nG := n * G.card) (B := n * B.card) (w := S * W.card) (Q := Q) (T := S) hb hg0 hg (by positivity) (by positivity) (by positivity) hQ0.le ?_ hBN hbQ hbS
    hsumG hsumW hE ?_ hsplit
  · have h1 := mul_le_mul_of_nonneg_left hcount' hn0.le
    have h2 : (n : ℝ) * (G.card + B.card + 2 ^ q * W.card) = n * G.card + n * B.card + S * W.card := by rw [hSc]; ring
    linarith
  · refine le_trans (le_of_eq ?_) hdeep
    ring

set_option maxHeartbeats 1600000 in
/-- **Case (T)** from its parts. -/
theorem longStepC_of {b : ℝ} (hb : 0 < b) (hSL : Rim.StripLattice) (hFW : FlatWindow) (hRP : RimPay b) (hSP : StripPrice b) : LongStepC b := by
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
  obtain ⟨ϑA, hϑA, XA, hA⟩ := halvesC hSL hι hι1 hη hσ hϑ hU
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
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt (800 * b / ϑA) (one_lt_two (α := ℝ))
  have hscale : ∀ m : ℕ, ∃ q : ℕ, ∃ X Λ ρ : ℝ, 0 < ρ ∧ (m₁ + 3 ≤ m → ∀ (A : Finset ℝ²) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), DR ≤ H.D →
      X ≤ N → Λ * √H.D ≤ N → (N : ℝ) ≤ ρ * H.D → 0 ≤ g → g ≤ 39 / 20 * b → Right H ι σ ϑ η θr a N →
      Lg.Shorter H ι σ ϑ η θr g (N / (2 * ((2 ^ m : ℕ) * 2 ^ q))) V a N →
      ϑA * N < exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) →
      ∑ l ∈ Finset.range (q + 1), exIn H.tri (Lg.lev H a N (ι * (N / (2 ^ m * 2 ^ q) : ℕ)) l) ≤ ϑ₂ * (ϑA / (800 * b)) * N → NotBad H ι g V a N) := by
    intro m
    by_cases hm : m₁ + 3 ≤ m
    · have h8 : 8 ≤ 2 ^ m := by
        have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hbm : 800 * b / ϑA ≤ ((2 ^ m : ℕ) : ℝ) := by
        push_cast
        exact hm₁.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      obtain ⟨q, X, Λ, ρ, hρ, h⟩ := one_scaleC hb hι hι1 hσ hσ1 hσ2 hη hϑb hϑ₂0 hϑ₂1 hϑ₂2 hSt hFW hU hLat hρR hRim hϑA (2 ^ m) h8 hbm
      exact ⟨q, X, Λ, ρ, hρ, fun _ => h⟩
    · exact ⟨0, 0, 0, 1, one_pos, fun h => absurd h hm⟩
  choose q X Λ ρ hρ hsc using hscale
  obtain ⟨S, hS⟩ := exists_nat_gt (20 * b / (ϑ₂ * (ϑA / (800 * b))))
  have hβ : 0 < ϑ₂ * (ϑA / (800 * b)) := by positivity
  have hS0 : (0 : ℝ) < S := lt_trans (by positivity) hS
  set st := Lg.start q (m₁ + 3) with hst
  obtain ⟨BX, hBX0, hBX⟩ := Lg.fin_bound S fun s => X (st s)
  obtain ⟨BQ, hBQ0, hBQ⟩ := Lg.fin_bound S fun s => (2 : ℝ) ^ st s * 2 ^ q (st s)
  obtain ⟨BΛ, hBΛ0, hBΛ⟩ := Lg.fin_bound S fun s => Λ (st s)
  obtain ⟨Bρ, hBρ0, hBρ⟩ := Lg.fin_bound S fun s => 1 / ρ (st s)
  -- the thresholds
  set Y := BX + BQ + |XA| + 1 with hY
  have hY1 : 1 ≤ Y := by have := abs_nonneg XA; linarith
  refine ⟨BΛ + 1, max 3 (2 * BQ), lt_max_of_lt_left (by norm_num), min (1 / 1000) (1 / (Bρ + 1)), lt_min (by norm_num) (by positivity), max DR (Y ^ 2), fun A H g θr V a N hg0 hg hD hΛN hρN hQ hsh => ?_⟩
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
  · exact hA A H g θr V a N (by linarith [le_abs_self XA]) hND hQ
      (shorter_mono hsh (div_le_div_of_nonneg_left hN0.le (by norm_num) (le_max_left _ _))) hcase
  rw [not_le] at hcase
  by_contra hbad
  have hcost : H.cost ι a N ≤ 2 * b * N := by
    unfold NotBad at hbad
    rw [not_lt] at hbad
    have h1 : 0 ≤ share V a N := by unfold share; positivity
    have h3 : g * N ≤ 2 * b * N := mul_le_mul_of_nonneg_right (by linarith) hN0.le
    linarith
  have hst0 : ∀ s, m₁ + 3 ≤ st s := fun s => Lg.start_mono q (m₁ + 3) (Nat.zero_le s)
  obtain ⟨s, hs, hsum⟩ := Lg.exists_scale q (m₁ + 3) S (Nat.cast_pos.1 hS0) (f := Lg.topEx H ι a N) (B := 20 * b * N) (by
    refine (Lg.top_sum H hι a hN0 _ fun t ht => ?_).trans (by linarith)
    have := (Finset.mem_Ico.1 ht).1
    omega)
  rw [← hst] at hsum
  refine hbad (hsc (st s) (hst0 s) A H g θr V a N ((le_max_left _ _).trans hD) ?_ ?_ ?_ hg0 hg hQ
    (shorter_mono hsh (div_le_div_of_nonneg_left hN0.le (by positivity) (by
      push_cast
      linarith [hBQ s hs, le_max_right 3 (2 * BQ)]))) hcase ?_)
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

/-- **Case (T)** from the wave functions. -/
theorem longStepC {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : LongStepC b :=
  longStepC_of hb Rim.stripLattice flatWindow (rimPay_of (rimWindowPrice hw) Rim.stripLattice) (stripPrice_of hb (blockFlux hb (windowPrice hw)) columnVar)

end

end E99Hoop.Slim.S06
