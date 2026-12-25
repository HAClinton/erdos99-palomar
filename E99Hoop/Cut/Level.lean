module

public import E99Hoop.Cut.Good

@[expose] public section

/-!
# The cut 3: a good level exists (Lean push HCUT, helper LEVEL)

The first step of the proof of Lemma 3.9: the pigeonhole over levels.
- `exists_sparse_level`: among the levels `ca + 20 + 36 i` in `[ca + 20, cb - 20]` there is one whose window of half height 17 holds
  at most `60 / (cb - ca)` of the elements of a given finite set.
- `Cut.good_of_no_bad`: a site is good if no bad object (a point without partner, a site without a point) is within 3 of it.
- **`exists_goodLevel`**: in a clean slab fitted by a unit lattice with misfit `m` there is a level `c`, at least 20 from both ends of the slab,
  that is good (`Cut.GoodLevel`) but for a set `B` of at most `C * (m / (cb - ca))` sites. `C = 43320`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

open Classical in
/-- **Pigeonhole over levels.** The windows of half height 17 about the levels `ca + 20 + 36 i` are disjoint, so one of them holds few elements of `S`. -/
theorem exists_sparse_level {α : Type*} (S : Finset α) (f : α → ℝ) {ca cb : ℝ} (h : ca + 100 ≤ cb) :
    ∃ c : ℝ, ca + 20 ≤ c ∧ c ≤ cb - 20 ∧ ((S.filter fun z => |f z - c| ≤ 17).card : ℝ) ≤ 60 * (S.card / (cb - ca)) := by
  have hD : 0 < cb - ca := by linarith
  set N : ℕ := ⌊(cb - ca - 40) / 36⌋₊ with hN
  have hN1 : (N : ℝ) ≤ (cb - ca - 40) / 36 := Nat.floor_le (by linarith)
  have hN2 : (cb - ca - 40) / 36 < N + 1 := Nat.lt_floor_add_one _
  set W : ℕ → Finset α := fun i => S.filter fun z => |f z - (ca + 20 + 36 * (i : ℝ))| ≤ 17 with hW
  have hdisj : ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun z hi hj => hij ?_
    have h1 := abs_le.1 (Finset.mem_filter.1 hi).2
    have h2 := abs_le.1 (Finset.mem_filter.1 hj).2
    have h3 : (i : ℝ) < j + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : (j : ℝ) < i + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : i < j + 1 := by exact_mod_cast h3
    have h6 : j < i + 1 := by exact_mod_cast h4
    omega
  have hsum : ∑ i ∈ Finset.range (N + 1), (W i).card ≤ S.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => Finset.filter_subset _ _)
  obtain ⟨i, hi, hle⟩ := Finset.exists_min_image (Finset.range (N + 1)) (fun i => (W i).card) ⟨0, by simp⟩
  have hmul : (N + 1) * (W i).card ≤ S.card := by
    refine le_trans ?_ hsum
    have := Finset.card_nsmul_le_sum (Finset.range (N + 1)) (fun i => (W i).card) (W i).card hle
    simpa using this
  have hmul' : ((N : ℝ) + 1) * ((W i).card : ℝ) ≤ S.card := by exact_mod_cast hmul
  have hiN : (i : ℝ) ≤ N := by
    have := Finset.mem_range.1 hi
    exact_mod_cast Nat.lt_succ_iff.1 this
  refine ⟨ca + 20 + 36 * (i : ℝ), ?_, by linarith, ?_⟩
  · have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  · change ((W i).card : ℝ) ≤ _
    have h1 : (cb - ca) / 60 ≤ N + 1 := by linarith
    have h2 : (cb - ca) / 60 * ((W i).card : ℝ) ≤ S.card := (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hmul'
    rw [← mul_div_assoc, le_div_iff₀ hD]
    linarith

namespace Cut

/-- **A site without bad objects near it is good.** `U` is a region that holds the disk of radius 3 about the site `a`; `B₀` holds the points of `Y` in `U`
without partner, `B₁` the sites in `U` without a point. -/
theorem good_of_no_bad {Q : Cut} {Y B₀ B₁ : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {U : Set ℝ²} (hσ : Q.σ ≤ 1 / 100) (hc : CleanOn 𝒯 U)
    (h0 : ∀ y ∈ (Y : Set ℝ²) ∩ U, y ∉ B₀ → ∃ x ∈ Q.lat, dist y x ≤ Q.σ) (h1 : ∀ x ∈ Q.lat ∩ U, x ∉ B₁ → ∃ y ∈ (Y : Set ℝ²), dist x y ≤ Q.σ)
    {a : ℝ²} (ha : a ∈ Q.lat) (hU : ∀ z, dist z a ≤ 3 → z ∈ U ∧ z ∉ B₀ ∧ z ∉ B₁) : Q.Good Y 𝒯 a := by
  have hL : unitLattice Q.θ a = Q.lat := unitLattice_eq_of_mem ha
  refine ⟨ha, ⟨hσ, fun y hy hd => ?_, fun x hx hd => ?_⟩, fun T hT t ht hd => ?_⟩
  · obtain ⟨h2, h3, -⟩ := hU y hd
    rw [hL]
    exact h0 y ⟨Finset.mem_coe.2 hy, h2⟩ h3
  · obtain ⟨h2, -, h3⟩ := hU x (by linarith)
    rw [hL] at hx
    obtain ⟨y, hy, hxy⟩ := h1 x ⟨hx, h2⟩ h3
    exact ⟨y, Finset.mem_coe.1 hy, by rwa [dist_comm]⟩
  · exact hc.1 T hT ⟨t, subset_convexHull ℝ _ (Finset.mem_coe.2 ht), (hU t hd).1⟩

end Cut

/-- **A good level exists.** -/
theorem exists_goodLevel : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
    ∀ (z₀ : ℝ²) (φ ℓ ca cb σ m θ : ℝ) (o : ℝ²), 1 ≤ ℓ → ca + 100 ≤ cb → 0 ≤ σ → σ ≤ 1 / 100 → 0 ≤ m →
      CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) ca cb) → Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) ca cb) σ m →
      ∃ c : ℝ, ca + 20 ≤ c ∧ c ≤ cb - 20 ∧ ∃ B : Finset ℝ², (B.card : ℝ) ≤ C * (m / (cb - ca)) ∧
        Cut.GoodLevel ⟨θ, o, z₀, φ, ℓ, σ, c⟩ Y 𝒯 B := by
  classical
  refine ⟨43320, by norm_num, ?_⟩
  intro Y 𝒯 hY hd z₀ φ ℓ ca cb σ m θ o hℓ hab hσ0 hσ1 _ hclean hfits
  obtain ⟨B₀, B₁, hB0, hB1, h0, h1⟩ := hfits
  have hD : 0 < cb - ca := by linarith
  obtain ⟨c, hc1, hc2, hcard⟩ := exists_sparse_level (B₀ ∪ B₁) (lvl z₀ φ) hab
  set W : Finset ℝ² := (B₀ ∪ B₁).filter fun z => |lvl z₀ φ z - c| ≤ 17 with hW
  have hbdd : Bornology.IsBounded (⋃ b ∈ W, Metric.closedBall b 4) :=
    (Bornology.isBounded_biUnion_finset W).2 fun b _ => Metric.isBounded_closedBall
  have hfin := (sep_unitLattice θ o).finite_inter hbdd
  have hmem : ∀ a, a ∈ hfin.toFinset ↔ a ∈ unitLattice θ o ∧ ∃ b ∈ W, dist a b ≤ 4 := by
    intro a
    simp [Set.Finite.mem_toFinset, Metric.mem_closedBall]
  refine ⟨c, hc1, hc2, hfin.toFinset, ?_, ?_⟩
  · have h2 : (hfin.toFinset.card : ℝ) ≤ (4 * 4 + 3) * (4 * 4 + 3) * W.card :=
      card_near_le ((sep_unitLattice θ o).mono fun a ha => ((hmem a).1 (Finset.mem_coe.1 ha)).1) (by norm_num) fun a ha => ((hmem a).1 ha).2
    have h3 : ((B₀ ∪ B₁).card : ℝ) ≤ 2 * m := by
      have : ((B₀ ∪ B₁).card : ℝ) ≤ B₀.card + B₁.card := by exact_mod_cast Finset.card_union_le _ _
      linarith
    have h4 : ((B₀ ∪ B₁).card : ℝ) / (cb - ca) ≤ 2 * (m / (cb - ca)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h3 hD.le
    linarith
  · refine ⟨hY, hd, hℓ, hσ0, hσ1, ?_, ?_⟩
    · have hsub : slab z₀ φ (ℓ / 2 + 10) (c - 20) (c + 20) ⊆ slab z₀ φ (ℓ / 2 + 10) ca cb :=
        fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact ⟨fun T hT hne => hclean.1 T hT (hne.mono (Set.inter_subset_inter_right _ hsub)), hsub.trans hclean.2⟩
    · intro a ha hl hp haB
      change |lvl z₀ φ a - c| ≤ 13 at hl
      change |pos z₀ φ a| ≤ ℓ / 2 + 5 at hp
      refine Cut.good_of_no_bad hσ1 hclean h0 h1 ha fun z hz => ?_
      have k1 := abs_le.1 ((abs_lvl_sub_le z₀ φ z a).trans hz)
      have k2 := (abs_pos_sub_le z₀ φ z a).trans hz
      have k3 := abs_sub_abs_le_abs_sub (pos z₀ φ z) (pos z₀ φ a)
      have k4 := abs_le.1 hl
      have hnot : z ∉ B₀ ∪ B₁ := fun hzB => haB ((hmem a).2 ⟨ha, z,
        Finset.mem_filter.2 ⟨hzB, abs_le.2 ⟨by linarith [k1.1, k4.1], by linarith [k1.2, k4.2]⟩⟩, by rw [dist_comm]; linarith⟩)
      rw [Finset.mem_union, not_or] at hnot
      exact ⟨mem_slab.2 ⟨by linarith, by linarith [k1.1, k4.1], by linarith [k1.2, k4.2]⟩, hnot⟩

end

end E99Hoop
