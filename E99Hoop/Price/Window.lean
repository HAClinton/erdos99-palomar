module

public import E99Hoop.Price.Ends

@[expose] public section

/-!
# (3.8): the price of a boundary on a finite window (Lean push HPRICE)

`windowPrice_of : CutLemma → ExistsWave b → WindowPrice b`: Proposition 3.10 of the text in its finite form. Two cuts (Lemma 3.9), one on each side of the
middle line; the wave function of the frame lattice below. The sum along the lower path is `≥ bℓ - C`, along the upper path `≤ 2C/ω`.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Price

noncomputable section

/-- The excess of a family of admissible triangles with centroids in `U` is at most `exIn 𝒯 U`, if the triangles that meet `U` are admissible. -/
theorem Ex_le_exIn {𝒯 𝒮 : Finset (Finset ℝ²)} {U : Set ℝ²} (h𝒮 : ∀ T ∈ 𝒮, T ∈ 𝒯 ∧ centroid T ∈ U)
    (hU : ∀ T ∈ 𝒯, centroid T ∈ U → AdmissibleF T) : Ex 𝒮 ≤ exIn 𝒯 U := by
  classical
  unfold Ex exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => Finset.mem_filter.2 (h𝒮 T hT)) fun T hT _ => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  exact (hU T h1 h2).exF_nonneg

/-- The numbers at the end of the two finite prices. -/
theorem price_numbers {b ℓ C K s u X t E x : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hu : 0 ≤ u) (hX : 0 ≤ X) (ht : 0 ≤ t) (hE : E ≤ |K| * (s + u + 1))
    (h : b * ℓ - (2 * |b| + 2 * C + 2 * (C * t) + 2 * (C * (4 * s + 2 * E)) + C * (90000 * (X + 1))) ≤ x) :
    b * ℓ - 100000 * (1 + |b| + C) * (1 + |K|) * (t + s + u + X + 1) ≤ x := by
  refine le_trans ?_ h
  have hb := abs_nonneg b
  have hK := abs_nonneg K
  have r1 : 0 ≤ C * |K| := mul_nonneg hC hK
  have q5 : C * E ≤ C * (|K| * (s + u + 1)) := mul_le_mul_of_nonneg_left hE hC
  obtain ⟨S, hS⟩ : ∃ S, S = t + s + u + X + 1 := ⟨_, rfl⟩
  rw [← hS]
  have hS1 : 1 ≤ S := by linarith
  have g1 : |b| * 1 ≤ |b| * S := mul_le_mul_of_nonneg_left hS1 hb
  have g2 : C * (2 + 2 * t + 8 * s + 90000 * (X + 1)) ≤ C * (100000 * S) := mul_le_mul_of_nonneg_left (by linarith) hC
  have g3 : C * |K| * (s + u + 1) ≤ C * |K| * S := mul_le_mul_of_nonneg_left (by linarith) r1
  have g4 : 0 ≤ (|K| + |b| * |K| + 1) * S := by positivity
  have g5 : (1 + |b| + C) * (1 + |K|) * S = |b| * S + C * S + C * |K| * S + (|K| + |b| * |K| + 1) * S := by ring
  have g6 : 0 ≤ |b| * S := by positivity
  have g7 : 0 ≤ C * |K| * S := by positivity
  have g8 : 100000 * (1 + |b| + C) * (1 + |K|) * S = 100000 * ((1 + |b| + C) * (1 + |K|) * S) := by ring
  rw [g8, g5]
  have g9 : C * (2 + 2 * t + 8 * s + 90000 * (X + 1)) = 2 * C + 2 * (C * t) + 8 * (C * s) + C * (90000 * (X + 1)) := by ring
  have g10 : C * (4 * s + 2 * E) = 4 * (C * s) + 2 * (C * E) := by ring
  have g11 : C * (|K| * (s + u + 1)) = C * |K| * (s + u + 1) := by ring
  have g12 : C * (100000 * S) = 100000 * (C * S) := by ring
  rw [g10]
  rw [g9, g12] at g2
  rw [g11] at q5
  linarith

/-- The error of Lemma 3.9 in the letters of the window. -/
theorem err_le {K s m X Y : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hX : 0 < X) (hXY : X ≤ Y) : K * (s + m / Y + 1) ≤ |K| * (s + m / X + 1) := by
  have h5 : m / Y ≤ m / X := div_le_div_of_nonneg_left hm hX hXY
  have h6 : 0 ≤ m / Y := div_nonneg hm (hX.le.trans hXY)
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K))

/-- **(3.8), Proposition 3.10 in its finite form,** from the cut (Lemma 3.9) and the wave functions. -/
theorem _root_.E99Hoop.windowPrice_of (hcut : CutLemma) {b : ℝ} (hwave : ExistsWave b) : WindowPrice b := by
  classical
  obtain ⟨K, hcut⟩ := hcut
  obtain ⟨C, hwave⟩ := hwave
  refine ⟨1 / 100, by norm_num, 100000 * (1 + |b| + C) * (1 + |K|), ?_⟩
  intro Y 𝒯 hs hd z₀ φ ℓ h σ m θ θ' o o' hℓ hh hh8 hhℓ hσ hσ1 hm hω hU hfit hfit'
  set X := h * ℓ with hX
  have hX5 : 5 * h * ℓ = 5 * X := by rw [hX]; ring
  rw [hX5] at hU hfit hfit' ⊢
  obtain ⟨Φ, P, hw, hP⟩ := hwave θ' o' (e (φ + π / 2)) (norm_e _)
  have hC := hw.hp_C_nonneg
  -- the two cuts
  obtain ⟨c₁, h1, h2, hc₁⟩ := hcut Y 𝒯 hs hd z₀ φ ℓ (-(5 * X)) (-X) σ m θ' o' hℓ (by linarith) hσ hσ1 hm
    (hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) hfit'
  have hfl : slab z₀ (φ + π) (ℓ / 2 + 10) (-(5 * X)) (-X) = slab z₀ φ (ℓ / 2 + 10) X (5 * X) := slab_flip _ _ _ _ _
  obtain ⟨c₂, h3, h4, hc₂⟩ := hcut Y 𝒯 hs hd z₀ (φ + π) ℓ (-(5 * X)) (-X) σ m θ o hℓ (by linarith) hσ hσ1 hm
    (by rw [hfl]; exact hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) (by rw [hfl]; exact hfit)
  set E := K * (σ * ℓ + m / (-X - -(5 * X)) + 1) with hE
  have F := facing_of (Cut.mk θ' o' z₀ φ ℓ σ c₁) (Cut.mk θ o z₀ (φ + π) ℓ σ c₂) rfl rfl rfl rfl hσ1 rfl rfl rfl rfl hσ1 𝒯
  set Q₁ := Cut.mk θ' o' z₀ φ ℓ σ c₁ with hQ₁
  set Q₂ := Cut.mk θ o z₀ (φ + π) ℓ σ c₂ with hQ₂
  obtain ⟨z, n, hz, hs1⟩ := hc₁.hp_low_sum hd hw hσ hσ1
  obtain ⟨z', n', hz', hs2⟩ := hc₂.hp_low_sum hd hw hσ hσ1
  have hp1 : b * ℓ - 2 * |b| - 2 * C ≤ _ := hz.hp_frame_le (Φ := Φ) (P := P) (C := C) hw hP
  have hp2 : _ ≤ 2 * (C / tiltDist θ θ') := hz'.hp_turned_le hw hω
  have hsum := F.between_sum (Φ := Φ) (H := 5 * X) hd hC hw.bdd hU (by linarith) (by linarith) (by linarith) (by linarith)
  -- the excess
  have hsub : Q₁.up 𝒯 ∩ Q₂.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).1
  have hex := hw.sum_bdry_le hd hsub fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).2.1
  have hcen : ∀ T ∈ 𝒯, centroid T ∈ hull T := fun T hT => centroid_mem_hull (hd.triple T hT).2.1
  have hexIn : Ex (Q₁.up 𝒯 ∩ Q₂.up 𝒯) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(5 * X)) (5 * X)) := by
    refine Ex_le_exIn (fun T hT => ?_) fun T hT hTU => hU.1 T hT ⟨_, hcen T hT, slab_mono (by linarith) (by linarith) (by linarith) hTU⟩
    obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
    obtain ⟨h5, -, h6, -⟩ := F.m1.1 hT1
    have h7 : -(5 * X) + 17 ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ 5 * X - 17 :=
      F.lvl_mem (H := 5 * X) (by linarith) (by linarith) hT1 hT2 (hcen T h5)
    have h8 := h7.1
    have h9 := h7.2
    exact ⟨h5, mem_slab.2 ⟨h6, by linarith, by linarith⟩⟩
  -- the numbers
  have q1 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs1).1
  have q2 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs2).1
  have q3 := (abs_le.1 hp2).1
  have q4 := (abs_le.1 hsum).1
  have q6 : C * (15552 * (2 * (5 * X) / 8 + 1)) ≤ C * (90000 * (X + 1)) := mul_le_mul_of_nonneg_left (by linarith) hC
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

end E99Hoop.Price
