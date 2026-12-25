module

public import E99Hoop.Cut.Cover

@[expose] public section

/-!
# The cut 5: part (c) of Lemma 3.9 at a good level, counted by middle vertices (Lean push HCUT)

- `mid_of_enters`: at a corner close to a site, a skew direction `d` enters the triangle exactly where it enters the lattice triangle, so the lattice triangle
  is one of the two of `D(a)`.
- `GoodLevel.entries`: `√3/4` for each pair (point not above the cut, `±d`) that enters a triangle of `𝒯⁺` is at most the area of `𝒯⁺` inside `⋃ D(a)`, `a` low,
  plus `C (σ ℓ + |B| + 1)`.
No angle occurs.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

namespace Cut

variable {Q : Cut} {Y B : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {d : ℝ²}

theorem Skew.neg (h : Q.Skew d) : Q.Skew (-d) := by
  refine ⟨by rw [norm_neg]; exact h.1, fun k => ?_⟩
  rw [cross_neg_left, abs_neg]
  exact h.2 k

theorem mid_neg (k : ℕ) : Q.Mid (-d) k ↔ Q.Mid d k := by
  rw [Mid, Mid, cross_neg_left, cross_neg_right, neg_mul_neg]

/-- A small error doesn't change the sign of a cross product with a skew direction. -/
theorem Skew.pos_of_close (h : Q.Skew d) (hσ : Q.σ ≤ 1 / 100) {k : ℕ} {a p v : ℝ²} (hv : dist v a ≤ Q.σ) (hp : dist p (nbr Q.θ a k) ≤ Q.σ)
    (h0 : 0 < cross d (p - v)) : 0 < cross d (e (Q.θ + k * (π / 3))) := by
  have e1 : cross d (p - v) = cross d (e (Q.θ + k * (π / 3))) + cross d ((p - nbr Q.θ a k) - (v - a)) := by
    rw [← cross_add_right, nbr]
    congr 1
    abel
  have k1 := abs_cross_le d ((p - nbr Q.θ a k) - (v - a))
  have k2 : ‖(p - nbr Q.θ a k) - (v - a)‖ ≤ dist p (nbr Q.θ a k) + dist v a := by
    rw [dist_eq_norm p, dist_eq_norm v]
    exact norm_sub_le _ _
  rw [h.1, one_mul] at k1
  have k3 := (abs_le.1 k1).2
  rcases le_abs.1 (h.2 k) with k4 | k4 <;> linarith

/-- **`d` enters the triangle at `v` only if the lattice triangle belongs to `D(a)`.** -/
theorem mid_of_enters (h : Q.Skew d) (hσ : Q.σ ≤ 1 / 100) {T : Finset ℝ²} {v p q a : ℝ²} {k : ℕ} (hT : TriOf T v p q) (hv : dist v a ≤ Q.σ)
    (hp : dist p (nbr Q.θ a k) ≤ Q.σ) (hq : dist q (nbr Q.θ a (k + 1)) ≤ Q.σ) (he : Enters T v d) : Q.Mid d k := by
  obtain ⟨p', q', hT', h1, h2⟩ := he
  obtain ⟨rfl, rfl⟩ := hT.unique_first hT'
  have k2 := h.pos_of_close hσ hv hq h2
  have h1' : 0 < cross (-d) (p' - v) := by rwa [cross_neg_left, ← cross_swap]
  have k1 := h.neg.pos_of_close hσ hv hp h1'
  rw [cross_neg_left, ← cross_swap] at k1
  exact mul_pos k1 k2

/-- **(c).** -/
theorem GoodLevel.entries : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Cut) (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (B : Finset ℝ²), Q.GoodLevel Y 𝒯 B →
    ∀ d : ℝ², Q.Skew d → GenDir Y d → ∀ V₁ V₂ : Finset ℝ², (∀ v ∈ V₁, ¬ Q.Above v ∧ ∃ T ∈ Q.up 𝒯, Enters T v d) →
      (∀ v ∈ V₂, ¬ Q.Above v ∧ ∃ T ∈ Q.up 𝒯, Enters T v (-d)) →
      √3 / 4 * (V₁.card + V₂.card : ℝ) ≤ (volume (Q.upSet 𝒯 ∩ Q.lowD d)).toReal + C * (Q.σ * Q.ℓ + B.card + 1) := by
  refine ⟨400000, by norm_num, fun Q Y 𝒯 B h d hs hd V₁ V₂ hV₁ hV₂ => ?_⟩
  classical
  have h0 := h.σ0
  have hl := h.len
  have hs3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  -- the triangles of `𝒯⁺` whose middle vertex isn't above the cut
  set 𝒮 := (Q.up 𝒯).filter fun T => ∃ v, ¬ Q.Above v ∧ (Enters T v d ∨ Enters T v (-d)) with h𝒮
  have hsub : 𝒮 ⊆ 𝒯 := (Finset.filter_subset _ _).trans up_subset
  have hcard : V₁.card + V₂.card ≤ 𝒮.card := by
    refine h.del.local_le_card hsub hd (fun v hv => ?_) (fun v hv => ?_)
    · obtain ⟨h1, T, hT, hTv⟩ := hV₁ v hv
      exact ⟨T, Finset.mem_filter.2 ⟨hT, v, h1, Or.inl hTv⟩, hTv⟩
    · obtain ⟨h1, T, hT, hTv⟩ := hV₂ v hv
      exact ⟨T, Finset.mem_filter.2 ⟨hT, v, h1, Or.inr hTv⟩, hTv⟩
  -- those near `B`, and the others
  set 𝒢 := 𝒮.filter fun T => volume (hull T \ Q.lowD d) ≤ ENNReal.ofReal (288 * Q.σ) with h𝒢
  set ℬ := 𝒮.filter fun T => ¬ volume (hull T \ Q.lowD d) ≤ ENNReal.ofReal (288 * Q.σ) with hℬ
  have hsplit : (𝒢.card : ℝ) + ℬ.card = 𝒮.card := by exact_mod_cast Finset.card_filter_add_card_filter_not (s := 𝒮) _
  have hadm : ∀ T ∈ 𝒮, AdmissibleF T := fun T hT => (mem_up.1 (Finset.mem_filter.1 hT).1).2.1
  have hbad : ∀ T ∈ ℬ, ∃ b ∈ B, ∃ v ∈ T, dist v b ≤ 2 := by
    intro T hT
    obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
    obtain ⟨hTu, v, hnv, hen⟩ := Finset.mem_filter.1 hT1
    have hvT : v ∈ T := hen.elim (fun k => k.mem) fun k => k.mem
    rcases h.corner hTu hvT hnv with ⟨a, ha, -, hda, hla⟩ | ⟨b, hb, hdb⟩
    · refine absurd ?_ hT2
      obtain ⟨-, k, -, p, q, h1, h2, h3⟩ := ha.tri h.del hda (up_subset hTu) hvT
      have hmid : Q.Mid d k := by
        rcases hen with hen | hen
        · exact mid_of_enters hs h.σ1 h1 hda h2 h3 hen
        · exact (mid_neg k).1 (mid_of_enters hs.neg h.σ1 h1 hda h2 h3 hen)
      refine (measure_mono (Set.sdiff_subset_sdiff_right ?_)).trans (perturb_diff_le h.σ1 h1 hda h2 h3)
      intro z hz
      exact Set.mem_iUnion₂.2 ⟨a, ⟨ha.site, hla⟩, k, hmid, hz⟩
    · exact ⟨b, hb, v, hvT, hdb⟩
  have hℬcard : (ℬ.card : ℝ) ≤ 128 * B.card := by
    have h1 : ℬ ⊆ B.biUnion fun b => ℬ.filter fun T => ∃ v ∈ T, dist v b ≤ 2 := by
      intro T hT
      obtain ⟨b, hb, hv⟩ := hbad T hT
      exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2 ⟨hT, hv⟩⟩
    have h2 : (ℬ.card : ℝ) ≤ ∑ b ∈ B, ((ℬ.filter fun T => ∃ v ∈ T, dist v b ≤ 2).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    refine h2.trans ?_
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
    have h3 := h.del.card_meeting_le (𝒮 := ℬ.filter fun T => ∃ v ∈ T, dist v b ≤ 2)
      (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hsub) (z := b) (r := 2) (by norm_num)
      (fun T hT => hadm T (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).1) fun T hT => by
        obtain ⟨-, v, hv, hvb⟩ := Finset.mem_filter.1 hT
        exact ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.2 hv), Metric.mem_closedBall.2 hvb⟩
    linarith
  -- the number of good ones
  have h𝒢card : (𝒢.card : ℝ) ≤ 1326 * Q.ℓ := by
    refine le_trans ?_ h.card_band
    norm_cast
    refine Finset.card_le_card fun T hT => ?_
    obtain ⟨hTu, v, hnv, hen⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hT).1
    have hvT : v ∈ T := hen.elim (fun k => k.mem) fun k => k.mem
    obtain ⟨hT1, hA, hc, -⟩ := mem_up.1 hTu
    refine mem_band.2 ⟨hT1, fun t ht => ⟨?_, ps_corner hA (h.del.triple T hT1).2.1 hc ht⟩⟩
    have := (h.lv_near hTu hvT hnv (subset_convexHull ℝ _ (Finset.mem_coe.2 ht))).1
    linarith
  -- their area inside `lowD`
  have harea : √3 / 4 * (𝒢.card : ℝ) ≤ (volume (Q.upSet 𝒯 ∩ Q.lowD d)).toReal + 𝒢.card * (288 * Q.σ) := by
    have h𝒢sub : 𝒢 ⊆ 𝒯 := (Finset.filter_subset _ _).trans hsub
    set G : Set ℝ² := ⋃ T ∈ 𝒢, hull T with hG
    have hGfin : volume G ≠ ⊤ := (measure_biUnion_lt_top 𝒢.finite_toSet fun T _ => (volume_hull_ne_top T).lt_top).ne
    have h1 : √3 / 4 * (𝒢.card : ℝ) ≤ (volume G).toReal := by
      rw [hG, ← h.del.sum_triVol_sub h𝒢sub, mul_comm, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun T hT => (hadm T (Finset.mem_filter.1 hT).1).le_triVol
    have h2 : volume (G \ Q.lowD d) ≤ ENNReal.ofReal (𝒢.card * (288 * Q.σ)) := by
      have : G \ Q.lowD d = ⋃ T ∈ 𝒢, hull T \ Q.lowD d := by simp only [hG, Set.iUnion_sdiff]
      rw [this]
      exact volume_biUnion_le _ _ (by positivity) fun T hT => (Finset.mem_filter.1 hT).2
    have h3 : (volume G).toReal = (volume (G ∩ Q.lowD d)).toReal + (volume (G \ Q.lowD d)).toReal := by
      rw [← measure_inter_add_sdiff G (measurableSet_lowD (Q := Q) d),
        ENNReal.toReal_add (ne_top_of_le_ne_top hGfin (measure_mono Set.inter_subset_left))
          (ne_top_of_le_ne_top hGfin (measure_mono Set.sdiff_subset))]
    have h4 : (volume (G ∩ Q.lowD d)).toReal ≤ (volume (Q.upSet 𝒯 ∩ Q.lowD d)).toReal := by
      refine ENNReal.toReal_mono ?_ (measure_mono (Set.inter_subset_inter_left _ ?_))
      · exact ne_top_of_le_ne_top (measure_biUnion_lt_top (Q.up 𝒯).finite_toSet fun T _ => (volume_hull_ne_top T).lt_top).ne
          (measure_mono Set.inter_subset_left)
      · refine Set.iUnion₂_subset fun T hT => ?_
        exact Set.subset_biUnion_of_mem (u := fun T : Finset ℝ² => hull T) (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).1
    have h5 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    linarith
  have hc' : (V₁.card + V₂.card : ℝ) ≤ 𝒮.card := by exact_mod_cast hcard
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have k1 : √3 / 4 * (V₁.card + V₂.card : ℝ) ≤ √3 / 4 * (𝒢.card + ℬ.card) := by
    rw [hsplit]
    gcongr
  have k2 : √3 / 4 * (ℬ.card : ℝ) ≤ 1 / 2 * (128 * B.card) := by
    have : (0 : ℝ) ≤ ℬ.card := by positivity
    exact mul_le_mul (by linarith) hℬcard this (by norm_num)
  have k3 : (𝒢.card : ℝ) * (288 * Q.σ) ≤ 1326 * Q.ℓ * (288 * Q.σ) := by gcongr
  have h5 : 0 ≤ Q.σ * Q.ℓ := by positivity
  have h6 : (0 : ℝ) ≤ B.card := by positivity
  nlinarith

end Cut

end

end E99Hoop
