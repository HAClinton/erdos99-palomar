module

public import E99Hoop.ShortRun.LongBands

@[expose] public section

/-!
# Case (T) of 6.7, part 2: the two halves (case 3 of the text) (Lean push HRIM)

`Lg.halves`: if a run of the class has little excess at the depths from `ιN/6` to `3ιN`, its two halves are in the class too, with one lattice for all three (`Rim.StripLattice`).
Both are shorter, so not bad, and their two inequalities add up. No limit is needed.

`Lg.Shorter` is the hypothesis of the induction.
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

/-- No shorter run of the class inside `(a, N)` is bad. -/
def Shorter (H : RimData A) (ι σ ϑ η θr g N₀ : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ) : Prop :=
  ∀ (a' : ℤ) (N' : ℕ), a ≤ a' → a' + N' ≤ a + N → N' < N → N₀ ≤ N' → Right H ι σ ϑ η θr a' N' → NotBad H ι g V a' N'

theorem halves (hSL : StripLattice) {ι η σ ϑ N₀ : ℝ} (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hη : 0 < η) (hσ : 0 < σ) (hϑ : 0 < ϑ) (hU : Unique ι σ η N₀) :
    ∃ ϑA > 0, ∃ X : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), X ≤ N → (N : ℝ) ≤ H.D / 1000 → Right H ι σ ϑ η θr a N →
      Shorter H ι σ ϑ η θr g N₀ V a N → exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) ≤ ϑA * N → NotBad H ι g V a N := by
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
    refine le_trans (exIn_mono H (band_sub H le_rfl le_rfl ?_ ?_)) (hex.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0.le))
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
    refine hsh a' h h1 h2 (by exact_mod_cast hhN) (by linarith) ⟨?_, Λ, p, ?_, ?_⟩
    · refine le_trans (exIn_mono H (band_sub H h1 h2 ?_ ?_)) (hex.trans ?_)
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

end

end Lg

end ShortRun

end E99Hoop
