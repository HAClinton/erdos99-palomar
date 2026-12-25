module

public import E99Hoop.ShortRun.Statement
public import E99Hoop.Price.Coords
public import E99Hoop.Delaunay.Adm

@[expose] public section

/-!
# Theorem 6.1 from the parts of 6.7 (Lean push HRIM)

`rimPrice_of_parts`: `RimPrice b` from the first run (`FirstRun`), the counts of exceptional sides (`ExcFew`, `SharpFew`), the lattices of clean runs (`Rim.RunLattice`) and the three
cases: runs short against `√D` (F: `Rim.ShortRun`), runs of about `√D` sides (H: `Rim.BlockPrice b`), runs long against `√D` (T: `LongStep b`).

The text takes a shortest bad run; here the claim that no run of the class is bad goes by strong induction on the number of sides (`As.no_bad`). The constants come in the order
`ε; K; ι; η; r, ϑ, N₀; Λ, ρ₀; s; B; D₀; ρ; n`.

Rows proposed (the registry holds the reviewed verdict): none of its own; Theorem 6.1 of the text once its hypotheses are proved.
-/

open scoped EuclideanGeometry
open Real MeasureTheory Filter

namespace E99Hoop

namespace ShortRun

open Rim Price

noncomputable section

namespace As

variable {A : Finset ℝ²}

theorem tiltDist_sub_left (x θ θ' : ℝ) : tiltDist (x - θ) (x - θ') = tiltDist θ θ' := by
  rw [tiltDist_comm θ θ', tiltDist, tiltDist]
  congr 2
  ring

theorem cost_nonneg (H : RimData A) (ι : ℝ) (a : ℤ) (N : ℕ) : 0 ≤ H.cost ι a N := by
  classical
  unfold RimData.cost exIn
  exact Finset.sum_nonneg fun T hT => (H.adm T (Finset.mem_filter.1 hT).1).exF_nonneg

theorem share_nonneg (V : Finset ℤ) (a : ℤ) (N : ℕ) : 0 ≤ share V a N := Nat.cast_nonneg _

theorem share_le (V : Finset ℤ) (a : ℤ) (N : ℕ) : share V a N ≤ V.card := Nat.cast_le.2 (Finset.card_filter_le _ _)

theorem share_full {V : Finset ℤ} {a : ℤ} {N : ℕ} (h : ∀ j, a ≤ j → j < a + N → j ∈ V) : (N : ℝ) ≤ share V a N := by
  have h1 : Finset.Ico a (a + N) ⊆ V.filter fun j => a ≤ j ∧ j < a + N := fun j hj => by
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_filter.2 ⟨h j hj.1 hj.2, hj⟩
  have h2 := Finset.card_le_card h1
  rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] at h2
  exact Nat.cast_le.2 h2

theorem fitsStrip_mono {H : RimData A} {ι σ σ' : ℝ} {a : ℤ} {N : ℕ} {θ : ℝ} {p : ℝ²} (h : H.FitsStrip ι σ a N θ p) (hσ : σ ≤ σ') :
    H.FitsStrip ι σ' a N θ p :=
  Fits.mono h subset_rfl hσ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ (sq_nonneg _)) (sq_nonneg _))

theorem clean_mono {H : RimData A} {ι ϑ ϑ' : ℝ} {a : ℤ} {N : ℕ} (h : H.Clean ι ϑ a N) (hϑ : ϑ ≤ ϑ') : H.Clean ι ϑ' a N :=
  le_trans h (mul_le_mul_of_nonneg_right hϑ (Nat.cast_nonneg _))

/-- **No run of the class is bad**, for one hoop: the induction. The hypotheses are what the three cases say for this hoop. -/
theorem no_bad {H : RimData A} {ι σ ϑ η θr g m ε s Λ B K r τ₀ N₀ : ℝ} {V V₁ V₂ : Finset ℤ} {a : ℤ} {N : ℕ} (hD : 0 < √H.D) (hη : 0 < η) (hs : 0 < s) (hsη : s ≤ η)
    (hΛ : 1 / s ≤ Λ) (hB : B = 1 + 4 * η / s) (hg1 : g < 1) (hε : 0 < ε) (hg : g = m - 3 * ε) (hV₁ : V₁ ⊆ V) (hV₂ : V₂ ⊆ V) (hN₀ : 1 ≤ N₀) (hr : 4 * η / N₀ ≤ r / 2)
    (htilt : ∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ r / 2)
    (hexc : ∀ j, a ≤ j → j < a + N → j ∉ V₁ → ∃ τ, GoodTilt τ ∧ √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ m - ε ≤ w τ)
    (hsharp : ∀ (a' : ℤ) (N' : ℕ), 1 ≤ N' → a ≤ a' → a' + N' ≤ a + N → H.turn a' N' ≤ K * N' / H.D ∨ ∀ j, a' ≤ j → j < a' + N' → j ∈ V₂)
    (hF : ∀ (a' : ℤ) (N' : ℕ) (i : ℤ) (θ τ : ℝ) (p : ℝ²), N₀ ≤ N' → (N' : ℝ) ≤ s * √H.D → H.turn a' N' ≤ K * N' / H.D → H.FitsStrip ι σ a' N' θ p → a' ≤ i →
      i < a' + N' → tiltDist (H.α i - θ) τ₀ ≤ r → GoodTilt τ → tiltDist τ (H.α i - θ) ≤ 5 * η / N' → (w τ - ε) * N' ≤ H.cost ι a' N')
    (hH : ∀ (a' : ℤ) (N' : ℕ) (i : ℤ) (θ τ : ℝ) (p : ℝ²), √H.D ≤ Λ * N' → (N' : ℝ) ≤ Λ * √H.D → H.turn a' N' ≤ K * N' / H.D → H.Clean ι ϑ a' N' →
      H.FitsStrip ι σ a' N' θ p → a' ≤ i → i < a' + N' → tiltDist (H.α i - θ) τ₀ ≤ r → GoodTilt τ → √H.D * tiltDist τ (H.α i - θ) ≤ B → m - ε ≤ w τ →
      (m - ε - ε) * N' ≤ H.cost ι a' N')
    (hT : ∀ (a' : ℤ) (N' : ℕ), a ≤ a' → a' + N' ≤ a + N → Λ * √H.D ≤ N' → Right H ι σ ϑ η θr a' N' →
      (∀ (a'' : ℤ) (N'' : ℕ), a' ≤ a'' → a'' + N'' ≤ a' + N' → N'' < N' → N₀ ≤ N'' → Right H ι σ ϑ η θr a'' N'' → NotBad H ι g V a'' N'') → NotBad H ι g V a' N') :
    ∀ (N' : ℕ) (a' : ℤ), a ≤ a' → a' + N' ≤ a + N → N₀ ≤ N' → Right H ι σ ϑ η θr a' N' → NotBad H ι g V a' N' := by
  intro N'
  induction N' using Nat.strong_induction_on with
  | _ N' ih =>
  intro a' ha1 ha2 hN hQ
  have hN1 : (1 : ℝ) ≤ N' := hN₀.trans hN
  have hN0 : (0 : ℝ) < N' := by linarith
  have hN1' : 1 ≤ N' := by exact_mod_cast hN1
  by_cases hall : ∀ j, a' ≤ j → j < a' + N' → j ∈ V
  · have h1 := share_full hall
    have h2 := cost_nonneg H ι a' N'
    unfold NotBad
    nlinarith
  push Not at hall
  obtain ⟨i, hi1, hi2, hiV⟩ := hall
  have hturn : H.turn a' N' ≤ K * N' / H.D := (hsharp a' N' hN1' ha1 ha2).resolve_right fun h => hiV (hV₂ (h i hi1 hi2))
  obtain ⟨θ, p, hfit, hθ⟩ := hQ.lat
  obtain ⟨τ, hτ, hτi, hwτ⟩ := hexc i (by omega) (by omega) fun h => hiV (hV₁ h)
  have hθr : tiltDist (H.α i - θ) (H.α i - θr) ≤ 4 * η / N' := by rwa [tiltDist_sub_left]
  have h4 : 4 * η / N' ≤ r / 2 := (div_le_div_of_nonneg_left (by positivity) (by linarith) hN).trans hr
  have hnear : tiltDist (H.α i - θ) τ₀ ≤ r := by
    have h5 := tiltDist_triangle (H.α i - θ) (H.α i - θr) τ₀
    have h6 := htilt i (by omega) (by omega)
    linarith
  have hττ : tiltDist τ (H.α i - θ) ≤ tiltDist τ (H.α i - θr) + 4 * η / N' := by
    have h5 := tiltDist_triangle τ (H.α i - θr) (H.α i - θ)
    rw [tiltDist_comm (H.α i - θr)] at h5
    linarith
  have hsh := share_nonneg V a' N'
  by_cases h1 : (N' : ℝ) ≤ s * √H.D
  · have h2 : tiltDist τ (H.α i - θr) ≤ η / N' := by
      have h3 : tiltDist τ (H.α i - θr) ≤ 1 / √H.D := by rw [le_div_iff₀ hD, mul_comm]; exact hτi
      refine h3.trans ((div_le_div_iff₀ hD hN0).2 ?_)
      rw [one_mul]
      exact h1.trans (mul_le_mul_of_nonneg_right hsη hD.le)
    have h3 := hF a' N' i θ τ p hN h1 hturn hfit hi1 hi2 hnear hτ (hττ.trans (by
      have : 5 * η / (N' : ℝ) = η / N' + 4 * η / N' := by ring
      linarith))
    unfold NotBad
    have h5 : g * N' < (w τ - ε) * N' := mul_lt_mul_of_pos_right (by linarith) hN0
    linarith
  rw [not_le] at h1
  have hsD : √H.D ≤ 1 / s * N' := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs, mul_comm]
    exact h1.le
  by_cases h2 : (N' : ℝ) ≤ Λ * √H.D
  · have h3 : √H.D * (4 * η / N') ≤ 4 * η / s := by
      calc √H.D * (4 * η / N') ≤ 1 / s * N' * (4 * η / N') := mul_le_mul_of_nonneg_right hsD (by positivity)
        _ = 4 * η / s := by field_simp
    have h4 := hH a' N' i θ τ p (hsD.trans (mul_le_mul_of_nonneg_right hΛ hN0.le)) h2 hturn hQ.clean hfit hi1 hi2 hnear hτ (by
      have h5 := mul_le_mul_of_nonneg_left hττ hD.le
      rw [mul_add] at h5
      rw [hB]
      linarith) hwτ
    unfold NotBad
    have h5 : g * N' < (m - ε - ε) * N' := mul_lt_mul_of_pos_right (by linarith) hN0
    linarith
  · exact hT a' N' ha1 ha2 (not_le.1 h2).le hQ fun a'' N'' h3 h4 h5 h6 h7 => ih N'' h5 a'' (by omega) (by omega) h6 h7

end As

open As

set_option maxHeartbeats 1600000 in
/-- **Theorem 6.1 from the parts of 6.7.** -/
theorem rimPrice_of_parts {b : ℝ} (hb : 0 < b) (hb1 : √3 * b < 1) (hFR : FirstRun) (hEF : ExcFew) (hSF : SharpFew) (hRL : Rim.RunLattice) (hSR : Rim.ShortRun)
    (hBP : Rim.BlockPrice b) (hLS : LongStep b) : RimPrice b := by
  obtain ⟨σ₀, hσ₀, hFR⟩ := hFR
  obtain ⟨c₁, hc₁, hc₁1, hRL⟩ := hRL
  obtain ⟨CS, ηS, hηS, hSR⟩ := hSR
  obtain ⟨CB, hBP⟩ := hBP
  obtain ⟨ι₀, hι₀, hLS⟩ := hLS
  intro A hA L i
  have hae : ∀ᵐ α : ℝ, GoodTilt (L.tilt i α) ∧ NoCoincidence (L.tilt i α) ∧ ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ D₀ : ℝ,
      ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (θr : ℝ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
        (∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) (L.tilt i α) ≤ 3 * ρ) →
        ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ j, a ≤ j → j < a + N → j ∉ V →
          ∃ τ, GoodTilt τ ∧ √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ w (L.tilt i α) - ε ≤ w τ := by
    have h1 := (measurePreserving_add_right (volume : Measure ℝ) (π / 2 - L.θ i)).quasiMeasurePreserving.ae hEF
    filter_upwards [h1] with α h
    have h2 : L.tilt i α = α + (π / 2 - L.θ i) := by rw [HoopLimit.tilt]; ring
    rw [h2]
    exact h
  filter_upwards [hFR A hA L i, hae, L.a_lim] with α h1 h2 h3 hα
  obtain ⟨hgood, hnoc, h2⟩ := h2
  have ha0 : 0 ≤ L.a α := by
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    positivity
  by_contra hcon
  rw [not_le] at hcon
  set τ₀ := L.tilt i α with hτ₀
  set m := min (w τ₀) (√3 * b) with hm
  have hm1 : m ≤ √3 * b := min_le_right _ _
  have hm2 : m ≤ w τ₀ := min_le_left _ _
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ L.a α ≤ m - 20 * ε := ⟨(m - L.a α) / 20, by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := hSF ε hε
  -- ι
  set C := |CS| + |CB| + 1 with hC
  have hC1 : 1 ≤ C := by have := abs_nonneg CS; have := abs_nonneg CB; linarith
  have hCS : CS ≤ C := by have := le_abs_self CS; have := abs_nonneg CB; linarith
  have hCB : CB ≤ C := by have := le_abs_self CB; have := abs_nonneg CS; linarith
  obtain ⟨ι, hι, hι1, hι2, hι3, hι4⟩ : ∃ ι : ℝ, 0 < ι ∧ ι ≤ ι₀ ∧ ι ≤ 1 / 100 ∧ ι ≤ ε / 10 ∧ ι ≤ ε / (2 * C) :=
    ⟨min (min ι₀ (1 / 100)) (min (ε / 10) (ε / (2 * C))), lt_min (lt_min hι₀ (by norm_num)) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ηB, hηB, hBP⟩ := hBP ι hι hι2
  -- η
  obtain ⟨η, hη, hη1, hη2, hη3, hη4, hη5, hη6⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 200 ∧ η ≤ ηS ∧ η ≤ ηB ∧ η ≤ σ₀ ∧ η ≤ ι₀ ∧ η ≤ (ε / (2 * C)) ^ 2 :=
    ⟨min (min (1 / 200) ηS) (min (min ηB σ₀) (min ι₀ ((ε / (2 * C)) ^ 2))),
      lt_min (lt_min (by norm_num) hηS) (lt_min (lt_min hηB hσ₀) (lt_min hι₀ (by positivity))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsq : √η ≤ ε / (2 * C) := (Real.sqrt_le_sqrt hη6).trans (by rw [Real.sqrt_sq (by positivity)])
  have herr : ∀ C' : ℝ, C' ≤ C → C' * (ι + √η) ≤ ε := by
    intro C' hC'
    calc C' * (ι + √η) ≤ C * (ι + √η) := mul_le_mul_of_nonneg_right hC' (by positivity)
      _ ≤ C * (ε / (2 * C) + ε / (2 * C)) := mul_le_mul_of_nonneg_left (add_le_add hι4 hsq) (by linarith)
      _ = ε := by field_simp; ring
  have hη7 : η < 1 / 100 := by linarith
  obtain ⟨ϑR, hϑR, NR, hRL⟩ := hRL ι hι hι2 η hη hη7
  obtain ⟨rS, hrS, NS, hSR⟩ := hSR ι hι hι2 η hη hη2 τ₀ hgood
  obtain ⟨rB, hrB, ϑB, hϑB, hBP⟩ := hBP η hη hη3 τ₀ hgood hnoc
  set σ := c₁ * ι * η with hσ
  have hσ1 : 0 < σ := by positivity
  have hσ2 : σ ≤ ι * η := by rw [hσ, mul_assoc]; exact mul_le_of_le_one_left (by positivity) hc₁1
  have hση : σ ≤ η := hσ2.trans (mul_le_of_le_one_left hη.le (by linarith))
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ rS ∧ r ≤ rB := ⟨min rS rB, lt_min hrS hrB, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ϑ, hϑ, hϑ1, hϑ2, hϑ3⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑR ∧ ϑ ≤ ϑB ∧ ϑ ≤ ι * b / 8 :=
    ⟨min (min ϑR ϑB) (ι * b / 8), lt_min (lt_min hϑR hϑB) (by positivity), (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨N₀, hN₀1, hN₀2, hN₀3, hN₀4⟩ : ∃ N₀ : ℝ, 1 ≤ N₀ ∧ NR ≤ N₀ ∧ NS ≤ N₀ ∧ 8 * η / r ≤ N₀ :=
    ⟨max (max 1 NR) (max NS (8 * η / r)), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hU : Unique ι σ η N₀ := fun A' H a N hN hN' θ θ' p p' hθ hθ' => (hRL A' H a N (hN₀2.trans hN) hN').2 θ θ' p p' hθ hθ'
  obtain ⟨ΛL, ρL, hρL, DL, hLS⟩ := hLS ι hι hι1 η σ ϑ N₀ hη hη7 hσ1 (hση.trans hη5) hϑ hϑ3 hU
  obtain ⟨s₀, hs₀, hSR⟩ := hSR K
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ s ≤ η := ⟨min s₀ η, lt_min hs₀ hη, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨DB, hBP⟩ := hBP K (max ΛL (1 / s)) (1 + 4 * η / s)
  obtain ⟨ρ₁, hρ₁, h1⟩ := h1 hα ι σ ϑ N₀ hι hι2 hσ1 (hση.trans hη4) hϑ
    (fun A' H a N hN hN' hcl => (hRL A' H a N (hN₀2.trans hN) hN').1 (clean_mono hcl hϑ1)) ε hε
  obtain ⟨ρ₂, hρ₂, h2⟩ := h2 ε hε
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρL ∧ ρ ≤ 1 / 1000 ∧ ρ ≤ r / 6 :=
    ⟨min (min ρ₁ ρ₂) (min (min ρL (1 / 1000)) (r / 6)), lt_min (lt_min hρ₁ hρ₂) (lt_min (lt_min hρL (by norm_num)) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨De, h2⟩ := h2 ρ hρ hρ2
  obtain ⟨Ds, hK⟩ := hK ρ hρ (by linarith)
  have hev := hA.diam.eventually_ge_atTop (max (max (max De Ds) (max DL DB)) (2 * N₀ / ρ))
  obtain ⟨n, ⟨H, a, N, θr, p, hN1, hN2, hcl, hfit, hcost, htilt⟩, hD⟩ := ((h1 ρ hρ hρ1).and hev).exists
  have hD : max (max (max De Ds) (max DL DB)) (2 * N₀ / ρ) ≤ H.D := hD
  have hDe : De ≤ H.D := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hD
  have hDs : Ds ≤ H.D := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hD
  have hDL : DL ≤ H.D := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hD
  have hDB : DB ≤ H.D := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hD
  have hDN : N₀ ≤ N := by
    have h4 : 2 * N₀ / ρ ≤ H.D := (le_max_right _ _).trans hD
    rw [div_le_iff₀ hρ] at h4
    linarith
  have hD0 : 0 < H.D := by have := H.big; rw [RimData.D]; linarith
  have hsD : 0 < √H.D := Real.sqrt_pos.2 hD0
  obtain ⟨V₁, hV₁, hexc⟩ := h2 (A n) H a N θr hDe hN1 hN2 htilt
  obtain ⟨V₂, hV₂, hsharp⟩ := hK (A n) H a N hDs hN1 hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hND : (N : ℝ) ≤ H.D / 1000 := hN2.trans (by have := mul_le_mul_of_nonneg_right hρ4 hD0.le; linarith)
  have key := no_bad (H := H) (ι := ι) (σ := σ) (ϑ := ϑ) (η := η) (θr := θr) (g := m - 3 * ε) (m := m) (ε := ε) (s := s) (Λ := max ΛL (1 / s))
    (B := 1 + 4 * η / s) (K := K) (r := r) (τ₀ := τ₀) (N₀ := N₀) (V := V₁ ∪ V₂) (V₁ := V₁) (V₂ := V₂) (a := a) (N := N) hsD hη hs hs2 (le_max_right _ _) rfl
    (by linarith) hε rfl Finset.subset_union_left Finset.subset_union_right hN₀1
    (by
      rw [div_le_iff₀ hr] at hN₀4
      rw [div_le_iff₀ (by linarith)]
      linarith)
    (fun j h4 h5 => (htilt j h4 h5).trans (by linarith))
    (fun j h4 h5 h6 => by
      obtain ⟨τ, h7, h8, h9⟩ := hexc j h4 h5 h6
      exact ⟨τ, h7, h8, by linarith⟩)
    hsharp
    (fun a' N' i θ τ p h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
      have h13 := hSR (A n) H a' N' i θ τ p (hN₀3.trans h4) (h5.trans (mul_le_mul_of_nonneg_right hs1 hsD.le)) h6 (fitsStrip_mono h7 hσ2) h8 h9 (h10.trans hr1) h11 h12
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h13
      linarith [herr CS hCS])
    (fun a' N' i θ τ p h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
      have h15 := hBP (A n) H a' N' i θ τ p hDB h4 h5 h6 (clean_mono h7 hϑ2) (fitsStrip_mono h8 hσ2) h9 h10 (h11.trans hr2) h12 h13
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h15
      have h16 : m - ε ≤ min (w τ) (√3 * b) := le_min h14 (by linarith)
      linarith [herr CB hCB])
    (fun a' N' h4 h5 h6 h7 h8 => by
      have h9 : (N' : ℝ) ≤ N := by
        have : (N' : ℤ) ≤ N := by omega
        exact_mod_cast this
      exact hLS (A n) H (m - 3 * ε) θr (V₁ ∪ V₂) a' N' (by linarith) (by linarith) hDL ((mul_le_mul_of_nonneg_right (le_max_left _ _) hsD.le).trans h6)
        (h9.trans (hN2.trans (mul_le_mul_of_nonneg_right hρ3 hD0.le))) h7 h8)
  have hQ : Right H ι σ ϑ η θr a N := ⟨hcl, θr, p, hfit, by rw [tiltDist_self]; positivity⟩
  have hbad := key N a le_rfl le_rfl hDN hQ
  unfold NotBad at hbad
  have h4 : share (V₁ ∪ V₂) a N ≤ 2 * ε * N := by
    refine (share_le _ _ _).trans ?_
    have h5 : ((V₁ ∪ V₂).card : ℝ) ≤ V₁.card + V₂.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  have h5 : L.a α * (1 + 10 * ι) + ε ≤ m - 18 * ε := by
    have h6 : L.a α * (10 * ι) ≤ 1 * ε := mul_le_mul (by linarith) (by linarith) (by positivity) zero_le_one
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hN0.le
  have h7 : 0 < ε * N := mul_pos hε hN0
  nlinarith

end

end ShortRun

end E99Hoop
