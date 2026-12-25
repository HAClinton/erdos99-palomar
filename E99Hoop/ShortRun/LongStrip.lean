module

public import E99Hoop.ShortRun.LongChain

@[expose] public section

/-!
# Case (T) of 6.7, part 5: the boundary under the turned runs (Lean push HRIM)

`Lg.strip_use`: `StripPrice` at a run `(a, N)`, cut into `K` runs of `S` sides and a small rest. Over the runs of a set `W` lattices fit that are turned by at least `M/S` against the lattice
of `(a, N)`. The excess at depths from `.6 ιS` to `3ιN` is at least `.98 b (|W| - 2) S - b S`. (The first and the last of the `K` runs are left out, so that the rectangle stays inside the column.)

`Lg.StripAt b σ₀` is `StripPrice b` for one `σ₀`.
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

/-- `StripPrice b` with its `σ₀`. -/
def StripAt (b σ₀ : ℝ) : Prop :=
  ∀ (K : ℕ) (p₁ p₂ q₁ q₂ κ δ : ℝ), 0 < κ → κ < 1 / 4 → 0 < p₁ → p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → 0 < δ → ∃ M S₀ : ℝ,
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ S θ : ℝ) (o : ℝ²) (W : Finset ℕ) (θW : ℕ → ℝ) (oW : ℕ → ℝ²), S₀ ≤ S → Sep (Y : Set ℝ²) →
      IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) → win z₀ φ 0 (K * S) (p₁ * S) (q₂ * S) ⊆ hull Y →
      Fits (unitLattice θ o) Y (win z₀ φ (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) σ₀ (K * (q₂ - q₁) / 4000 * S ^ 2) →
      exIn 𝒯 (win z₀ φ (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) ≤ b * (q₂ - q₁) / 4 * S →
      (∀ k ∈ W, k < K ∧ Fits (unitLattice (θW k) (oW k)) Y (win z₀ φ ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) σ₀ ((p₂ - p₁) / 4000 * S ^ 2) ∧
        exIn 𝒯 (win z₀ φ ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) ≤ b * (p₂ - p₁) / 4 * S ∧ M ≤ S * tiltDist (θW k) θ) →
      (b * (1 - 2 * κ) * W.card - δ) * S ≤ exIn 𝒯 (win z₀ φ 0 (K * S) (p₁ * S) (q₂ * S))

theorem stripAt_of {b : ℝ} (h : StripPrice b) : ∃ σ₀ > 0, StripAt b σ₀ := h

theorem card_shift (K : ℕ) (W : Finset ℕ) (hW : ∀ k ∈ W, k < K) : W.card ≤ ((Finset.range (K - 2)).filter fun k => k + 1 ∈ W).card + 2 := by
  have h1 : W ⊆ ((Finset.range (K - 2)).filter fun k => k + 1 ∈ W).image (fun k => k + 1) ∪ {0, K - 1} := by
    intro k hk
    have h2 := hW k hk
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    by_cases h3 : k = 0 ∨ k = K - 1
    · exact Or.inr h3
    · left
      push Not at h3
      have h4 : k - 1 + 1 = k := by omega
      exact ⟨k - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rw [h4]; exact hk⟩, h4⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_le_two))

set_option maxHeartbeats 1600000 in
theorem strip_use {b σ₀ ι σ ϑ ϑ₂ : ℝ} (hb : 0 < b) (hSt : StripAt b σ₀) (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hσ : 0 < σ) (hσ1 : σ ≤ σ₀) (hσ2 : σ ≤ 1 / 200) (hϑ : ϑ ≤ ι * b / 8)
    (hϑ₂ : ϑ₂ ≤ ι * b / 40) (K : ℕ) (hK : 8 ≤ K) :
    ∃ M X : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N S : ℕ) (θ : ℝ) (p : ℝ²) (W : Finset ℕ) (Λ : ℕ → ℝ) (pΛ : ℕ → ℝ²), X ≤ S → 1 ≤ S → K * S ≤ N →
      (N : ℝ) ≤ 103 / 100 * (K * S) → Flat H (ι / (25 * K)) a N → H.FitsStrip ι σ a N θ p → H.Clean ι ϑ a N → (∀ k ∈ W, k < K ∧
        WideFit H ι σ (a + (k * S : ℕ)) S (Λ k) (pΛ k) ∧ exIn H.tri (H.band (a + (k * S : ℕ)) S (ι * S / 64) (6 * (ι * S))) ≤ ϑ₂ * S ∧ M ≤ S * tiltDist (Λ k) θ) →
      (b * (98 / 100) * ((W.card : ℝ) - 2) - b) * S ≤ exIn H.tri (H.band a N (6 / 10 * (ι * S)) (3 * ι * N)) := by
  have hK0 : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hK2 : ((K - 2 : ℕ) : ℝ) = K - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hιK : 0 < ι * K := by positivity
  have hιK8 : 8 * ι ≤ ι * K := by nlinarith
  obtain ⟨M, X, h⟩ := hSt (K - 2) (7 / 10 * ι) (9 / 10 * ι) (11 / 10 * (ι * K)) (19 / 10 * (ι * K)) (1 / 100) b (by norm_num) (by norm_num) (by positivity) (by linarith)
    (by linarith) (by linarith) hb
  refine ⟨M, X, fun A H a N S θ p W Λ pΛ hX hS hKS hNK hF hfit hcl hW => ?_⟩
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hKS' : (K : ℝ) * S ≤ N := by exact_mod_cast hKS
  have hιS : 0 < ι * S := by positivity
  -- the error of the flat picture
  set e := ι / (25 * K) * N with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 5 / 100 * (ι * S) := by
    have h1 : e ≤ ι / (25 * K) * (103 / 100 * (K * S)) := mul_le_mul_of_nonneg_left hNK (by positivity)
    have h2 : ι / (25 * K) * (103 / 100 * (K * S)) = 103 / 2500 * (ι * S) := by
      field_simp
      norm_num
    linarith
  have hιS1 : ι * S ≤ 1 / 200 * S := mul_le_mul_of_nonneg_right hι1 hS0.le
  have hKS8 : 8 * (S : ℝ) ≤ K * S := mul_le_mul_of_nonneg_right hK0 hS0.le
  have hιKS : ι * K * S = ι * (K * S) := by ring
  have hιKS1 : ι * (K * S) ≤ 1 / 200 * (K * S) := mul_le_mul_of_nonneg_right hι1 (by positivity)
  have hιKS8 : 8 * (ι * S) ≤ ι * (K * S) := by have := mul_le_mul_of_nonneg_left hKS8 hι.le; linarith
  have hιN1 : ι * (K * S) ≤ ι * N := mul_le_mul_of_nonneg_left hKS' hι.le
  have hιN2 : ι * N ≤ 103 / 100 * (ι * (K * S)) := by have := mul_le_mul_of_nonneg_left hNK hι.le; linarith
  set z₀ := pt (H.c a) (H.α a) S 0 with hz₀
  have hpos : ∀ z, pos z₀ (H.α a) z = pos (H.c a) (H.α a) z - S := by
    intro z
    have h1 := pos_pt (H.c a) (H.α a) S 0
    rw [← hz₀] at h1
    rw [pos_eq] at h1 ⊢
    rw [pos_eq]
    linarith
  have hlvl : ∀ z, lvl z₀ (H.α a) z = lvl (H.c a) (H.α a) z := by
    intro z
    have h1 := lvl_pt (H.c a) (H.α a) S 0
    rw [← hz₀] at h1
    rw [lvl_eq] at h1 ⊢
    rw [lvl_eq]
    linarith
  -- a point of the whole rectangle
  have hin : ∀ z, 0 ≤ pos z₀ (H.α a) z → pos z₀ (H.α a) z ≤ (K - 2) * S → 7 / 10 * (ι * S) ≤ lvl z₀ (H.α a) z → lvl z₀ (H.α a) z ≤ 19 / 10 * (ι * (K * S)) →
      z ∈ H.band a N (lvl z₀ (H.α a) z - e) (lvl z₀ (H.α a) z + e) ∧ z ∈ H.ends a N := by
    intro z h1 h2 h3 h4
    rw [hpos] at h1 h2
    rw [hlvl] at h3 h4 ⊢
    have h5 := hF.deep 0 N z (by omega) (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith)
    simpa using h5
  have hsubAll : win z₀ (H.α a) 0 (((K - 2 : ℕ) : ℝ) * S) (7 / 10 * ι * S) (19 / 10 * (ι * K) * S) ⊆ H.band a N (6 / 10 * (ι * S)) (3 * ι * N) := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    rw [hK2] at h2
    refine band_sub H le_rfl le_rfl ?_ ?_ (hin z h1 h2 (by linarith) (by linarith)).1
    · linarith
    · linarith
  have hsubDeep : win z₀ (H.α a) (1 / 100 * S) ((((K - 2 : ℕ) : ℝ) - 1 / 100) * S) (11 / 10 * (ι * K) * S) (19 / 10 * (ι * K) * S) ⊆
      H.band a N (ι * N) (2 * ι * N) ∩ H.ends a N := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    rw [hK2] at h2
    have h5 := hin z (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨band_sub H le_rfl le_rfl (by linarith) (by linarith) h5.1, h5.2⟩
  set W' := (Finset.range (K - 2)).filter fun k => k + 1 ∈ W with hW'
  have hcard := card_shift K W fun k hk => (hW k hk).1
  have hcard' : (W.card : ℝ) - 2 ≤ W'.card := by
    have : (W.card : ℝ) ≤ W'.card + 2 := by exact_mod_cast hcard
    linarith
  have hsubW : ∀ k ∈ W', win z₀ (H.α a) ((k + 1 / 100) * S) ((k + 1 - 1 / 100) * S) (7 / 10 * ι * S) (9 / 10 * ι * S) ⊆
      H.band (a + ((k + 1) * S : ℕ)) S (6 / 10 * (ι * S)) (ι * S) ∩ H.ends (a + ((k + 1) * S : ℕ)) S := by
    rintro k hk z ⟨⟨h1, h2⟩, h3, h4⟩
    have hk1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    have hk2 : (k + 1) * S + S ≤ N := by
      have h5 : k + 1 + 1 ≤ K := by omega
      have h6 := Nat.mul_le_mul_right S h5
      rw [add_mul _ 1, one_mul] at h6
      omega
    rw [hpos] at h1 h2
    rw [hlvl] at h3 h4
    have h5 := hF.deep ((k + 1) * S) S z hk2 (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith)
    exact ⟨band_sub H le_rfl le_rfl (by linarith) (by linarith) h5.1, h5.2⟩
  have hfin := h A H.tri z₀ (H.α a) S θ p W' (fun k => Λ (k + 1)) (fun k => pΛ (k + 1)) hX H.hoop.sep H.del H.adm
    (fun z hz => (hsubAll hz).1)
    (by
      refine Fits.mono hfit hsubDeep hσ1 ?_
      rw [hK2]
      have h1 : (N : ℝ) ^ 2 ≤ (103 / 100 * (K * S)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNK 2
      have h2 : σ * ι ≤ 1 / 200 * (1 / 200) := mul_le_mul hσ2 hι1 hι.le (by norm_num)
      have h3 : σ * ι ^ 2 * (N : ℝ) ^ 2 ≤ σ * ι ^ 2 * (103 / 100 * (K * S)) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : 0 ≤ ι * (K * S : ℝ) ^ 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_right h2 h4
      have h6 : σ * ι ^ 2 * (103 / 100 * (K * S : ℝ)) ^ 2 = 10609 / 10000 * (σ * ι * (ι * (K * S : ℝ) ^ 2)) := by ring
      have h7 : ((K : ℝ) - 2) * (19 / 10 * (ι * K) - 11 / 10 * (ι * K)) / 4000 * (S : ℝ) ^ 2 = 2 / 10000 * (ι * ((K - 2) * K) * (S : ℝ) ^ 2) := by ring
      have h8 : 3 / 4 * (ι * (K * S : ℝ) ^ 2) ≤ ι * ((K - 2) * K) * (S : ℝ) ^ 2 := by
        have h9 : 3 / 4 * (K : ℝ) ^ 2 ≤ (K - 2) * K := by nlinarith
        have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ ι * (S : ℝ) ^ 2 by positivity)
        nlinarith
      rw [h7]
      rw [h6] at h3
      linarith)
    (by
      refine (exIn_mono H (hsubDeep.trans (Set.inter_subset_left.trans (band_sub H le_rfl le_rfl (lo' := ι * N / 2) (hi' := 3 * ι * N) ?_ ?_)))).trans (le_trans hcl ?_)
      · linarith
      · linarith
      · have h1 : ϑ * N ≤ ι * b / 8 * N := mul_le_mul_of_nonneg_right hϑ (Nat.cast_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left hιN2 hb.le
        have h3 : 0 ≤ b * (ι * (K * S)) := by positivity
        linarith)
    (fun k hk => by
      have hk1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      obtain ⟨-, g1, g2, g3⟩ := hW (k + 1) (Finset.mem_filter.1 hk).2
      refine ⟨hk1, ?_, ?_, g3⟩
      · refine Fits.mono g1 ((hsubW k hk).trans (Set.inter_subset_inter_left _ (band_sub H le_rfl le_rfl (by linarith) (by linarith)))) hσ1 ?_
        have h2 : σ * ι ≤ 1 / 200 * (1 / 200) := mul_le_mul hσ2 hι1 hι.le (by norm_num)
        have h4 : 0 ≤ ι * (S : ℝ) ^ 2 := by positivity
        have h5 := mul_le_mul_of_nonneg_right h2 h4
        linarith
      · refine (exIn_mono H ((hsubW k hk).trans (Set.inter_subset_left.trans (band_sub H le_rfl le_rfl (lo' := ι * S / 64) (hi' := 6 * (ι * S)) ?_ ?_)))).trans (g2.trans ?_)
        · linarith
        · linarith
        · have h1 := mul_le_mul_of_nonneg_right hϑ₂ hS0.le
          have h2 : 0 ≤ b * (ι * S) := by positivity
          linarith)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hS0.le) (hfin.trans (exIn_mono H hsubAll))
  have := mul_le_mul_of_nonneg_left hcard' (show 0 ≤ b * (98 / 100) by positivity)
  linarith

end

end Lg

end ShortRun

end E99Hoop
