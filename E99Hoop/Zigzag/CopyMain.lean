module

public import E99Hoop.Zigzag.Copy

@[expose] public section

/-!
# One copy of a window 3: `copyCount : CopyCount` (Lemma 6.4; Lean push HZIG)

* `area_split`: a set whose lower half moves into `M ∩ {level ≤ t}` and whose upper half into `M ∩ {level ≥ -t}`, but for the ends and null sets, has at most the area of `M`, of the strip
  `|level| ≤ t` of the column and of the ends taken twice.
* `copyCount`: the two cuts, the two sides, the count.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

namespace Cp

noncomputable section

theorem volume_mid (Q : Cut) {t : ℝ} (ht : 0 ≤ t) (hℓ : 0 ≤ Q.ℓ) : volume {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ |Q.lv z| ≤ t} = ENNReal.ofReal (2 * t * Q.ℓ) := by
  have h1 : {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ |Q.lv z| ≤ t} =
      {z | (-(Q.ℓ / 2) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2) ∧ -t ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ t} := by
    ext z
    exact and_congr abs_le abs_le
  rw [h1, rect_area _ _ (by linarith) (by linarith)]
  congr 1
  ring

/-- The bad set is no larger than the region of the count, up to small strips. -/
theorem area_split (Q : Cut) {A M S N₁ N₂ : Set ℝ²} {t a : ℝ} (ht : 0 ≤ t) (hℓ : 0 ≤ Q.ℓ) (ha : 0 ≤ a) (hMf : volume M ≠ ⊤) (hMc : ∀ z ∈ M, |Q.ps z| ≤ Q.ℓ / 2)
    (hS : volume S ≤ ENNReal.ofReal a) (hN₁ : volume N₁ = 0) (hN₂ : volume N₂ = 0) {f g : ℝ² → ℝ²} (hf : ∀ s, volume (f ⁻¹' s) = volume s)
    (hg : ∀ s, volume (g ⁻¹' s) = volume s)
    (h : ∀ z ∈ A, f z ∈ (M ∩ {x | Q.lv x ≤ t}) ∪ (S ∪ N₁) ∨ g z ∈ (M ∩ {x | -t ≤ Q.lv x}) ∪ (S ∪ N₂)) :
    volume.real A ≤ volume.real M + (2 * t * Q.ℓ + 2 * a) := by
  have hm : MeasurableSet {x | -t ≤ Q.lv x} := measurableSet_le measurable_const (continuous_lvl Q.z₀ Q.φ).measurable
  have h1 : volume A ≤ volume (M ∩ {x | Q.lv x ≤ t}) + ENNReal.ofReal a + (volume (M ∩ {x | -t ≤ Q.lv x}) + ENNReal.ofReal a) := by
    have h2 : A ⊆ f ⁻¹' ((M ∩ {x | Q.lv x ≤ t}) ∪ (S ∪ N₁)) ∪ g ⁻¹' ((M ∩ {x | -t ≤ Q.lv x}) ∪ (S ∪ N₂)) := fun z hz => h z hz
    refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
    rw [hf, hg]
    refine add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans ?_)))
      ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans ?_)))
    · rw [hN₁, add_zero]
      exact hS
    · rw [hN₂, add_zero]
      exact hS
  have h3 : volume (M ∩ {x | Q.lv x ≤ t}) ≤ volume (M \ {x | -t ≤ Q.lv x}) + ENNReal.ofReal (2 * t * Q.ℓ) := by
    rw [← volume_mid Q ht hℓ]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro z ⟨hz, hz1⟩
    by_cases hz2 : -t ≤ Q.lv z
    · exact Or.inr ⟨hMc z hz, abs_le.2 ⟨hz2, hz1⟩⟩
    · exact Or.inl ⟨hz, hz2⟩
  have h4 := measure_inter_add_sdiff (μ := volume) M hm
  have h5 : volume A ≤ volume M + ENNReal.ofReal (2 * t * Q.ℓ + 2 * a) := by
    rw [← h4, show 2 * t * Q.ℓ + 2 * a = 2 * t * Q.ℓ + (a + a) by ring, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add ha ha]
    refine h1.trans ((add_le_add (add_le_add h3 le_rfl) le_rfl).trans (le_of_eq ?_))
    ring
  have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hMf, ENNReal.ofReal_ne_top⟩) h5
  rw [ENNReal.toReal_add hMf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h6
  exact h6

theorem volume_reg_ne_top (Q Q' : Cut) (d : ℝ²) : volume (reg Q Q' d) ≠ ⊤ :=
  ne_top_of_le_ne_top (Cut.volume_strip_ne_top (Q := Q) (Q.c - 10) (-Q'.c + 10)) (measure_mono Set.sdiff_subset)

theorem shift_ps (φ : ℝ) (z v : ℝ²) : pos 0 φ (z - v) = pos v φ z := by rw [pos, pos, sub_zero]

theorem shift_lv (φ : ℝ) (z v : ℝ²) : lvl 0 φ (z - v) = lvl v φ z := by rw [lvl, lvl, sub_zero]

/-- The numbers at the end. -/
theorem copy_numbers {K C₂ s u k ℓ' A M v ex E E' H a : ℝ} (hC : 0 ≤ C₂) (hs : 0 ≤ s) (hus : u ≤ s) (hk : k ≤ u) (hE : E ≤ |K| * (2 * u + 1))
    (hE' : E' ≤ |K| * (2 * u + 1)) (hH : H ≤ 8 * k) (h1 : A ≤ M + (ℓ' + 2 * a)) (h2 : M - v ≤ ex + C₂ * (E + E' + H + 1)) (h3 : ℓ' ≤ 24 * s) (h4 : 2 * a ≤ 8 * k + 2) : A ≤ v + (ex + (34 + C₂ * (4 * |K| + 9)) * (s + 1)) := by
  have hK := abs_nonneg K
  have h5 : E + E' + H + 1 ≤ (4 * |K| + 9) * (s + 1) := by nlinarith [mul_nonneg hK hs]
  have h6 := mul_le_mul_of_nonneg_left h5 hC
  nlinarith

open Classical in
/-- **One window gives a piece that pays for its bad area up to the excess of the window.** -/
theorem _root_.E99Hoop.Zigzag.copyCount : CopyCount := by
  obtain ⟨K, hcut⟩ := cutLemma
  obtain ⟨C₂, hC₂, hcount⟩ := IsCut.count_two
  refine ⟨1 / 4096, by norm_num, 1000, 34 + C₂ * (4 * |K| + 9), by positivity, ?_⟩
  intro Y 𝒯 φ ℓ h η τ hh hhη hη1 hℓ hL hW
  have hη : 0 < η := hh.trans_le hhη
  set k := h * ℓ with hk
  have hkη : k ≤ η * ℓ := mul_le_mul_of_nonneg_right hhη (by linarith)
  have hηℓ : η * ℓ ≤ ℓ / 4096 := by nlinarith
  have hℓb : 4096000 ≤ ℓ := by linarith
  have hs4 : 4 * h * ℓ = 4 * k := by rw [hk]; ring
  obtain ⟨θ₁, w₁, hθ₁, hfit₁⟩ := hW.up
  obtain ⟨θ₂, w₂, hθ₂, hfit₂⟩ := hW.low
  have hclean := hW.clean
  rw [hs4] at hfit₁ hfit₂ hclean
  obtain ⟨x₁, o₁, hx₁, ho₁, hL₁⟩ := recenter w₁ hθ₁
  obtain ⟨x₂, o₂, hx₂, ho₂, hL₂⟩ := recenter w₂ hθ₂
  rw [hL₁] at hfit₁
  rw [hL₂] at hfit₂
  have hm : 0 ≤ η * h * ℓ ^ 2 := by positivity
  -- the two cuts
  obtain ⟨c, hc1, hc2, hQ⟩ := hcut Y 𝒯 hW.sep hW.del 0 φ ℓ (-(4 * k)) (-k) η (η * h * ℓ ^ 2) (τ + x₂) o₂ hℓ (by linarith) hη.le (by linarith) hm
    (hclean.hp_mono (Price.slab_mono le_rfl (by linarith) (by linarith))) hfit₂
  have hfl : slab 0 (φ + π) (ℓ / 2 + 10) (-(4 * k)) (-k) = slab 0 φ (ℓ / 2 + 10) k (4 * k) := Price.slab_flip _ _ _ _ _
  obtain ⟨c', hc1', hc2', hQ'⟩ := hcut Y 𝒯 hW.sep hW.del 0 (φ + π) ℓ (-(4 * k)) (-k) η (η * h * ℓ ^ 2) (0 + x₁) o₁ hℓ (by linarith) hη.le (by linarith) hm
    (by rw [hfl]; exact hclean.hp_mono (Price.slab_mono le_rfl (by linarith) (by linarith))) (by rw [hfl]; exact hfit₁)
  set E := K * (η * ℓ + η * h * ℓ ^ 2 / (-k - -(4 * k)) + 1) with hE
  have hE1 : E ≤ |K| * (2 * (η * ℓ) + 1) := by
    have h1 : η * h * ℓ ^ 2 / (-k - -(4 * k)) = η * ℓ / 3 := by
      have hk0 : 0 < k := by linarith
      rw [show η * h * ℓ ^ 2 = η * ℓ * k by rw [hk]; ring, show -k - -(4 * k) = 3 * k by ring]
      field_simp
    have h2 : 0 ≤ η * ℓ := by positivity
    rw [hE, h1]
    exact (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K))
  set Q := Cut.mk (τ + x₂) o₂ 0 φ ℓ η c with hQd
  set Q' := Cut.mk (0 + x₁) o₁ 0 (φ + π) ℓ η c' with hQd'
  have hf : Q.Faces Q' := ⟨rfl, rfl, rfl, rfl, show c + 20 ≤ -c' by linarith⟩
  set δ := 8 * √η with hδ
  have hsq : √η ^ 2 = η := Real.sq_sqrt hη.le
  have hsη0 : 0 ≤ √η := Real.sqrt_nonneg η
  have hsη : √η ≤ 1 / 64 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hηs : η ≤ √η := by nlinarith
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : δ ^ 2 = 64 * η := by rw [hδ, mul_pow, hsq]; norm_num
  have hδ1 : δ ≤ 1 / 4 := by rw [hδ]; linarith
  refine ⟨{p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q'.Above p}, δ • e (Q'.φ + π / 2) - Q'.o, δ • e (Q.φ + π / 2) - Q.o, Finset.filter_subset _ _, ?_, ?_⟩
  · intro p hp
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp
    have h4 := h2.lv_gt (show Q.σ ≤ 1 / 100 by change η ≤ _; linarith)
    have h5 := h3.lv_gt (show Q'.σ ≤ 1 / 100 by change η ≤ _; linarith)
    rw [hf.lv] at h5
    change c - 1 / 100 < lvl 0 φ p at h4
    change c' - 1 / 100 < -lvl 0 φ p at h5
    exact ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩
  intro d hd0 hdτ hgen v ⟨p, hp, hvp⟩ ⟨q, hq, hvq⟩
  set V : Finset ℝ² := {p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q'.Above p} with hV
  have hside : Side Q τ q v V δ (4 * η) (2 * ℓ) := mkSide rfl rfl rfl ho₂ hη hη1 (by linarith) hx₂ hδ0 hδ2 hδ1 hq hvq
    fun w hw => (Finset.mem_filter.1 hw).2.2.1
  have hside' : Side Q' 0 p v V δ (4 * η) (2 * ℓ) := mkSide rfl rfl rfl ho₁ hη hη1 (by linarith) hx₁ hδ0 hδ2 hδ1 hp hvp
    fun w hw => (Finset.mem_filter.1 hw).2.2.2
  have hf' : ∀ z, Q.lv z = -Q'.lv z := fun z => by rw [hf.lv, neg_neg]
  have ht : δ + 4 * η ≤ 1 / 2 := by linarith
  -- the areas
  have hA := area_split Q (A := badSet τ (cellD 0 d) (cellD τ d) φ ℓ k V v) (M := reg Q Q' d) (S := ends Q (4 * η) k) (N₁ := Exchange.Mv.highD Q d) (N₂ := Exchange.Mv.highD Q' d)
    (t := δ + 4 * η) (a := 2 * (4 * η * (8 * k + 2))) (f := Exchange.Blk.mo Q.o (Q.θ - τ) q) (g := Exchange.Blk.mo Q'.o (Q'.θ - 0) p) (by positivity) (by change 0 ≤ ℓ; linarith)
    (by have : 0 ≤ k := by linarith
        positivity)
    (volume_reg_ne_top Q Q' d) (fun z hz => hz.1.1) (volume_ends Q (by positivity) (by linarith)) (Exchange.Mv.volume_highD Q d) (Exchange.Mv.volume_highD Q' d)
    (Exchange.Blk.vol_mo_preimage _ _ _) (Exchange.Blk.vol_mo_preimage _ _ _) (by
      rintro z ⟨⟨h1, h2, h3⟩, h4, h5⟩
      change |pos v φ z| ≤ ℓ / 2 at h1
      change -(4 * k) ≤ lvl v φ z at h2
      change lvl v φ z ≤ 4 * k at h3
      have e1 : ∀ s : ℝ², Q.lv (s - v) = lvl v φ s := fun s => shift_lv φ s v
      have e2 : ∀ s : ℝ², Q'.lv (s - v) = -lvl v φ s := fun s => by rw [hf.lv, e1]
      have e3 : Q.ps (z - v) = pos v φ z := shift_ps φ z v
      rcases le_total (lvl v φ z) 0 with h6 | h6
      · refine Or.inl (hside.half hf.lv hdτ (k := k) (by linarith) (by change ℓ / 2 + 4 * k + 1 ≤ 2 * ℓ; linarith) (by change c + 20 ≤ _; linarith)
          (by change c' + 20 ≤ _; linarith) ht (by rw [e3]; exact h1) (by rw [e1]; exact h2) (by rw [e1]; exact h6) fun s hs hs1 hs2 => ?_)
        rw [e1] at hs1
        exact h5 s hs hs1 hs2
      · have h7 := hside'.half hf' hd0 (z := z) (k := k) (by linarith) (by change ℓ / 2 + 4 * k + 1 ≤ 2 * ℓ; linarith) (by change c' + 20 ≤ _; linarith)
          (by change c + 20 ≤ _; linarith) ht (by rw [hf.symm, e3]; exact h1) (by rw [e2]; linarith) (by rw [e2]; linarith) fun s hs hs1 hs2 => by
            rw [e2] at hs1
            exact h4 s hs (by linarith) hs2
        refine Or.inr ?_
        rw [reg_swap hf] at h7
        rcases h7 with ⟨h7, h8⟩ | ⟨h7, h8⟩ | h7
        · refine Or.inl ⟨h7, ?_⟩
          rw [Set.mem_ofPred_eq, hf.lv] at h8
          rw [Set.mem_ofPred_eq]
          linarith
        · refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · rw [hf.symm] at h7
            exact h7
          · rwa [hf.lv, abs_neg] at h8
        · exact Or.inr (Or.inr h7))
  -- the count
  have hskew : Q.Skew d := far_skew hdτ Q hside.small
  have hskew' : Q'.Skew d := far_skew hd0 Q' hside'.small
  have hN := hcount Y 𝒯 Q Q' E E hW.sep hW.del hℓ hη.le (by change η ≤ _; linarith) hf hQ hQ'
    (hclean.hp_mono (by
      rintro z ⟨h1, h2, h3⟩
      change |pos 0 φ z| ≤ ℓ / 2 at h1
      change c - 10 ≤ lvl 0 φ z at h2
      change lvl 0 φ z ≤ -c' + 10 at h3
      exact mem_slab.2 ⟨by linarith, by linarith, by linarith⟩)) d hskew hskew' hgen
  have hex : ∑ T ∈ Q.up 𝒯 ∩ Q'.up 𝒯, exF T ≤ windowEx 𝒯 φ ℓ h := by
    rw [windowEx, hs4]
    have hcen : ∀ T ∈ 𝒯, centroid T ∈ hull T := fun T hT => Cut.centroid_mem (hW.del.triple T hT).2.1
    refine Price.Ex_le_exIn (fun T hT => ?_) fun T hT hTU => hclean.1 T hT ⟨_, hcen T hT, Price.slab_mono (by linarith) (by linarith) (by linarith) hTU⟩
    obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
    obtain ⟨h1, h2, h3, s, hs, hsa⟩ := Cut.mem_up.1 hT1
    obtain ⟨-, -, -, s', hs', hsa'⟩ := Cut.mem_up.1 hT2
    have h4 := hsa.lv_gt (show Q.σ ≤ 1 / 100 by change η ≤ _; linarith)
    have h5 := hsa'.lv_gt (show Q'.σ ≤ 1 / 100 by change η ≤ _; linarith)
    have h6 := h2.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hs)) (hcen T h1)
    have h7 := h2.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hs')) (hcen T h1)
    have h8 := Cut.lv_sub_le (Q := Q) s (centroid T)
    have h9 := Cut.lv_sub_le (Q := Q') s' (centroid T)
    rw [hf.lv (centroid T)] at h9
    change c - 1 / 100 < _ at h4
    change c' - 1 / 100 < _ at h5
    exact ⟨h1, mem_slab.2 ⟨h3, by change _ ≤ Q.lv _; linarith, by change Q.lv _ ≤ _; linarith⟩⟩
  have hN' : volume.real (reg Q Q' d) - √3 / 2 * (V.card : ℝ) ≤ windowEx 𝒯 φ ℓ h + C₂ * (E + E + (-c' - c) + 1) := hN.trans (by
    change _ + C₂ * (E + E + (-c' - c) + 1) ≤ _
    linarith)
  refine copy_numbers (K := K) (C₂ := C₂) (s := √η * ℓ) (u := η * ℓ) (k := k) (a := 2 * (4 * η * (8 * k + 2))) hC₂ (by positivity)
    (mul_le_mul_of_nonneg_right hηs (by linarith)) hkη hE1 hE1 (by linarith) hA hN' ?_ ?_
  · change 2 * (δ + 4 * η) * ℓ ≤ _
    have h1 : η * ℓ ≤ √η * ℓ := mul_le_mul_of_nonneg_right hηs (by linarith)
    have h2 : 2 * (δ + 4 * η) * ℓ = 16 * (√η * ℓ) + 8 * (η * ℓ) := by rw [hδ]; ring
    rw [h2]
    linarith
  · have h1 : 16 * η * (8 * k + 2) ≤ 1 * (8 * k + 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : 2 * (2 * (4 * η * (8 * k + 2))) = 16 * η * (8 * k + 2) := by ring
    rw [h2]
    linarith

end

end Cp

end Zigzag

end E99Hoop
