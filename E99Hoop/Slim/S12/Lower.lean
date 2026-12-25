module

public import E99Hoop.Slim.S12.Statements
public import E99Hoop.Zigzag.Lower
public import E99Hoop.Box.BoxLimitMain

@[expose] public section

/-!
# The price of a boundary for a wave in a chosen frame, and the floor of the rim structures

* `windowLower_of`: `Zigzag.windowLower` for the pairs (direction of the frame, direction of the line) in a relation `S` for which there is a wave; `windowLower` is the old statement.
* `RowWave c`: in every frame a wave whose flux straight across a row is at least `c`. `ExistsWave b` gives `RowWave b`.
* `eRim_ge`: a wall that carries the unit row costs at least `c`, at every tilt but 0: the wave is taken in the frame of the row.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Slim.S12

noncomputable section

open E99Hoop.Price in
/-- **A boundary between two lattices costs at least `b` per unit of length**, where the lower lattice has a wave of flux `b` across the line. -/
theorem windowLower_of {b : ℝ} {S : ℝ → ℝ → Prop}
    (hwave : ∃ C, ∀ (θ φ : ℝ) (o : ℝ²), S θ φ → ∃ (Φ : ℝ² → ℝ² → ℝ) (P : ℝ²), Wave θ o Φ P C ∧ b ≤ inner ℝ P (e (φ + π / 2))) :
    ∃ σ₀ > 0, ∃ C : ℝ, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
      ∀ (z₀ : ℝ²) (φ ℓ h σ m θ θ' : ℝ) (o o' : ℝ²), S θ' φ → 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
        CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10)) →
        Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) σ m →
        Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) σ m →
        b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ)) := by
  classical
  obtain ⟨K, hcut⟩ := cutLemma
  obtain ⟨C, hwave⟩ := hwave
  refine ⟨1 / 100, by norm_num, 100000 * (1 + |b| + C) * (1 + |K|), ?_⟩
  intro Y 𝒯 hs hd z₀ φ ℓ h σ m θ θ' o o' hS hℓ hh hh8 hhℓ hσ hσ1 hm hω hU hfit hfit'
  set X := h * ℓ with hX
  have hX5 : 4 * h * ℓ = 4 * X := by rw [hX]; ring
  rw [hX5] at hU hfit hfit' ⊢
  obtain ⟨Φ, P, hw, hP⟩ := hwave θ' φ o' hS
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
    exact ⟨h5, mem_slab.2 ⟨h6, by linarith [h7.1], by linarith [h7.2]⟩⟩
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

/-- The old statement: the line may have any direction. -/
theorem windowLower {b : ℝ} (hwave : ExistsWave b) : Zigzag.WindowLower b := by
  obtain ⟨C, h⟩ := hwave
  obtain ⟨σ₀, h0, C', h'⟩ := windowLower_of (S := fun _ _ => True) ⟨C, fun θ φ o _ => h θ o _ (norm_e _)⟩
  exact ⟨σ₀, h0, C', fun Y 𝒯 a1 a2 z₀ φ ℓ h σ m θ θ' o o' => h' Y 𝒯 a1 a2 z₀ φ ℓ h σ m θ θ' o o' trivial⟩

/-- In every frame there is a wave whose flux straight across a row is at least `c`. -/
def RowWave (c : ℝ) : Prop := ∃ C, ∀ (θ : ℝ) (o : ℝ²), ∃ (Φ : ℝ² → ℝ² → ℝ) (P : ℝ²), Wave θ o Φ P C ∧ c ≤ inner ℝ P (e (θ + π / 2))

theorem RowWave.of {b : ℝ} (h : ExistsWave b) : RowWave b := h.imp fun _ h θ o => h θ o _ (norm_e _)

theorem fits_exact {L U V : Set ℝ²} {Y : Finset ℝ²} (h : ∀ y ∈ V, y ∈ Y ↔ y ∈ L) (hU : U ⊆ V) {σ m : ℝ} (hσ : 0 ≤ σ) (hm : 0 ≤ m) : Fits L Y U σ m :=
  ⟨∅, ∅, by simpa, by simpa, fun y hy _ => ⟨y, (h y (hU hy.2)).1 hy.1, by simpa⟩, fun y hy _ => ⟨y, (h y (hU hy.2)).2 hy.1, by simpa⟩⟩

/-- **A wall that carries the unit row costs at least `c`**, at every tilt but 0. -/
theorem eRim_ge (h : WallWindow) {c : ℝ} (hw : RowWave c) {τ : ℝ} (hτ : 0 < tiltDist τ 0) : c ≤ eRim τ := by
  obtain ⟨C, hw⟩ := hw
  obtain ⟨σ₀, hσ₀, C, hW⟩ := windowLower_of (b := c) (S := fun θ φ => φ = θ) ⟨C, fun θ φ o h => by rw [h]; exact hw θ o⟩
  refine le_csInf (rimCosts_nonempty _) ?_
  rintro a ⟨o, X, hr, hX⟩
  by_contra hlt
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, c = a + d := ⟨c - a, by linarith, by ring⟩
  have ht : tiltDist τ (0 + (3 : ℤ) * (π / 3)) = tiltDist τ 0 := by rw [tiltDist_comm, tiltDist_add_int, tiltDist_comm]
  have hπ : (0 : ℝ) + (3 : ℤ) * (π / 3) = 0 + π := by push_cast; ring
  rw [hπ] at ht
  have hL := hπ ▸ unitLattice_add_int_mul 0 0 3
  have fl : ∀ z₀ l a c, slab z₀ (0 + π) l a c = slab z₀ 0 l (-c) (-a) := fun z₀ l a c => by
    have h := Price.slab_flip z₀ 0 l (-c) (-a)
    rwa [neg_neg, neg_neg] at h
  set A := 1 / tiltDist τ 0 with hA
  have hA0 : 0 < A := by positivity
  set κ := min (1 / 8) (d / (4 * (|C| + 1))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκC : |C| * κ ≤ d / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 8) (d / (4 * (|C| + 1)))) (by positivity : 0 ≤ |C| + 1)
    rw [show (|C| + 1) * (d / (4 * (|C| + 1))) = d / 4 by field_simp] at h1
    linarith
  obtain ⟨Y, 𝒯, z₀, ℓ, hM, hℓ, hs, hD, hcl, hup, hlow, -, hex⟩ :=
    h τ a o X hr hX (d / 4) κ (4 * κ) (100 / κ + 2 * (|C| * (A + 1) + 1) / d) (by linarith) hκ0 (by linarith)
  have hM1 : 100 ≤ κ * ℓ := by
    rw [← div_le_iff₀' hκ0]
    exact (le_add_of_nonneg_right (by positivity)).trans hM
  have hM2 : 2 * (|C| * (A + 1) + 1) ≤ d * ℓ := by
    rw [← div_le_iff₀' hd]
    exact (le_add_of_nonneg_left (by positivity)).trans hM
  have key := hW Y 𝒯 hs hD z₀ (0 + π) ℓ κ 0 0 τ (0 + π) o 0 rfl hℓ hκ0 (min_le_left _ _) hM1 le_rfl hσ₀.le le_rfl (ht ▸ hτ)
    (by rw [fl]; exact hcl.hp_mono (Price.slab_mono le_rfl (by linarith) (by linarith)))
    (by rw [fl]; exact fits_exact hlow (Price.slab_mono le_rfl (by linarith) le_rfl) le_rfl le_rfl)
    (by rw [fl, hL]; exact fits_exact hup (Price.slab_mono le_rfl (by linarith) (by linarith)) le_rfl le_rfl)
  rw [ht, fl, neg_neg, ← hA, zero_mul, zero_div] at key
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ A + 0 + 0 + κ * ℓ + 1)
  have h2 := mul_le_mul_of_nonneg_right hκC (by linarith : 0 ≤ ℓ)
  nlinarith

/-- **`cStar ≥ b`** from the wave bound, as the case `τ = π / 6`. -/
theorem cStarFloor_row (h : WallWindow) {b : ℝ} (hw : ExistsWave b) : CStarFloor b :=
  eRim_ge h (.of hw) (by rw [tiltDist_comm]; linarith [add_zero (π / 6) ▸ Box.Cl.tiltDist_thirty (x := 0) (by norm_num)])

end

end E99Hoop.Slim.S12
