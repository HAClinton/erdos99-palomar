module

public import E99Hoop.Price.Window
public import E99Hoop.Cut.Main

@[expose] public section

/-!
# The price of a boundary on a window with collars from `hℓ` to `4hℓ` (Lean push HZIG, helper C)

`WindowLower b` is `WindowPrice b` of `Interfaces/Prices.lean` with 4 in place of 5, as the windows of Section 6.4 (`IsWindow`) need it.
`windowLower : ExistsWave b → WindowLower b`. The proof is that of `windowPrice_of` (`Price/Window.lean`, push HPRICE), whose lemmas are used
(`price_numbers`, `err_le`, `facing_of`, `between_sum`), with the cut of push HCUT (`cutLemma`).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace Zigzag

noncomputable section

/-- `WindowPrice b` with collars at the distances `hℓ` to `4hℓ` and with the slab of half height `4hℓ`. -/
def WindowLower (b : ℝ) : Prop :=
  ∃ σ₀ > 0, ∃ C : ℝ, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
    ∀ (z₀ : ℝ²) (φ ℓ h σ m θ θ' : ℝ) (o o' : ℝ²), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
      CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10)) →
      Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) σ m →
      Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) σ m →
      b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ))

open E99Hoop.Price in
/-- **A boundary between two lattices costs at least `b` per unit of length**, on windows with collars from `hℓ` to `4hℓ`. -/
theorem windowLower {b : ℝ} (hwave : ExistsWave b) : WindowLower b := by
  classical
  obtain ⟨K, hcut⟩ := cutLemma
  obtain ⟨C, hwave⟩ := hwave
  refine ⟨1 / 100, by norm_num, 100000 * (1 + |b| + C) * (1 + |K|), ?_⟩
  intro Y 𝒯 hs hd z₀ φ ℓ h σ m θ θ' o o' hℓ hh hh8 hhℓ hσ hσ1 hm hω hU hfit hfit'
  set X := h * ℓ with hX
  have hX5 : 4 * h * ℓ = 4 * X := by rw [hX]; ring
  rw [hX5] at hU hfit hfit' ⊢
  obtain ⟨Φ, P, hw, hP⟩ := hwave θ' o' (e (φ + π / 2)) (norm_e _)
  have hC := hw.hp_C_nonneg
  -- the two cuts
  obtain ⟨c₁, h1, h2, hc₁⟩ := hcut Y 𝒯 hs hd z₀ φ ℓ (-(4 * X)) (-X) σ m θ' o' hℓ (by linarith) hσ hσ1 hm
    (hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) hfit'
  have hfl : slab z₀ (φ + π) (ℓ / 2 + 10) (-(4 * X)) (-X) = slab z₀ φ (ℓ / 2 + 10) X (4 * X) := slab_flip _ _ _ _ _
  obtain ⟨c₂, h3, h4, hc₂⟩ := hcut Y 𝒯 hs hd z₀ (φ + π) ℓ (-(4 * X)) (-X) σ m θ o hℓ (by linarith) hσ hσ1 hm
    (by rw [hfl]; exact hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) (by rw [hfl]; exact hfit)
  set E := K * (σ * ℓ + m / (-X - -(4 * X)) + 1) with hE
  have F := facing_of (Cut.mk θ' o' z₀ φ ℓ σ c₁) (Cut.mk θ o z₀ (φ + π) ℓ σ c₂) rfl rfl rfl rfl hσ1 rfl rfl rfl rfl hσ1 𝒯
  set Q₁ := Cut.mk θ' o' z₀ φ ℓ σ c₁ with hQ₁
  set Q₂ := Cut.mk θ o z₀ (φ + π) ℓ σ c₂ with hQ₂
  obtain ⟨z, n, hz, hs1⟩ := hc₁.hp_low_sum hd hw hσ hσ1
  obtain ⟨z', n', hz', hs2⟩ := hc₂.hp_low_sum hd hw hσ hσ1
  have hp1 : b * ℓ - 2 * |b| - 2 * C ≤ _ := hz.hp_frame_le (Φ := Φ) (P := P) (C := C) hw hP
  have hp2 : _ ≤ 2 * (C / tiltDist θ θ') := hz'.hp_turned_le hw hω
  have hsum := F.between_sum (Φ := Φ) (H := 4 * X) hd hC hw.bdd hU (by linarith) (by linarith) (by linarith) (by linarith)
  -- the excess
  have hsub : Q₁.up 𝒯 ∩ Q₂.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).1
  have hex := hw.sum_bdry_le hd hsub fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).2.1
  have hcen : ∀ T ∈ 𝒯, centroid T ∈ hull T := fun T hT => centroid_mem_hull (hd.triple T hT).2.1
  have hexIn : Ex (Q₁.up 𝒯 ∩ Q₂.up 𝒯) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * X)) (4 * X)) := by
    refine Ex_le_exIn (fun T hT => ?_) fun T hT hTU => hU.1 T hT ⟨_, hcen T hT, slab_mono (by linarith) (by linarith) (by linarith) hTU⟩
    obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
    obtain ⟨h5, -, h6, -⟩ := F.m1.1 hT1
    have h7 : -(4 * X) + 17 ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ 4 * X - 17 :=
      F.lvl_mem (H := 4 * X) (by linarith) (by linarith) hT1 hT2 (hcen T h5)
    have h8 := h7.1
    have h9 := h7.2
    exact ⟨h5, mem_slab.2 ⟨h6, by linarith, by linarith⟩⟩
  -- the numbers
  have q1 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs1).1
  have q2 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs2).1
  have q3 := (abs_le.1 hp2).1
  have q4 := (abs_le.1 hsum).1
  have q6 : C * (15552 * (2 * (4 * X) / 8 + 1)) ≤ C * (90000 * (X + 1)) := mul_le_mul_of_nonneg_left (by linarith) hC
  refine price_numbers (E := E) hC (mul_nonneg hσ (by linarith)) (div_nonneg hm (by linarith)) (by linarith) (by positivity)
    (err_le (mul_nonneg hσ (by linarith)) hm (by linarith) (by linarith)) ?_
  have e1 : C * (1 / tiltDist θ θ') = C / tiltDist θ θ' := by ring
  have e2 : 4 * σ * ℓ = 4 * (σ * ℓ) := by ring
  rw [e2] at q1 q2
  rw [e1]
  clear_value E
  clear hs1 hs2 hp2 hsum hcut hwave
  linarith

end

end Zigzag

end E99Hoop
