module

public import E99Hoop.Cut.CountAbove

@[expose] public section

/-!
# The count between two cuts (Lean push HCUT, helper COUNT)

Row proposed (the registry holds the reviewed verdict): `LCALC:MIDDLE`, in the form for the windows of 6.4 of the text.

`Q` is a cut, `Q'` a second one above it that looks down: the same origin, column and accuracy, `Q'.φ = Q.φ + π`, so levels and positions change sign, and
`Q.c + 20 ≤ -Q'.c`. The points between the two are those above both cuts.
- **`IsCut.count_two`**: let the triangles that meet the window `W` (the column between the levels `Q.c - 10` and `-Q'.c + 10`) be admissible and cover it. Then for every direction `d` that is
  skew to both lattices and general for `Y`, the area of `W` without the cells `D(a)` of the sites of level at most `Q.c` in the first lattice and at least `-Q'.c` in the second, less `√3/2` for
  each point of `Y` in the column above both cuts, is at most the excess of the triangles of `𝒯⁺` for both cuts, plus `C (E + E' + H + 1)`, `H = -Q'.c - Q.c`. `C = 100`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

theorem lvl_add_pi (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : lvl z₀ (φ + π) z = -lvl z₀ φ z := by
  rw [lvl, lvl, show φ + π + π / 2 = φ + π / 2 + π by ring, e_add_pi, inner_neg_right]

theorem pos_add_pi (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : pos z₀ (φ + π) z = -pos z₀ φ z := by
  rw [pos, pos, e_add_pi, inner_neg_right]

namespace Cut

variable {Q Q' : Cut} {𝒯 : Finset (Finset ℝ²)}

/-- `Q'` looks down on `Q`: the same column, turned by 180°, and at least 20 between the two lines. -/
structure Faces (Q Q' : Cut) : Prop where
  z₀ : Q'.z₀ = Q.z₀
  φ : Q'.φ = Q.φ + π
  ℓ : Q'.ℓ = Q.ℓ
  σ : Q'.σ = Q.σ
  gap : Q.c + 20 ≤ -Q'.c

theorem Faces.lv (h : Q.Faces Q') (z : ℝ²) : Q'.lv z = -Q.lv z := by
  change lvl Q'.z₀ Q'.φ z = _
  rw [h.z₀, h.φ, lvl_add_pi]

theorem Faces.ps (h : Q.Faces Q') (z : ℝ²) : Q'.ps z = -Q.ps z := by
  change pos Q'.z₀ Q'.φ z = _
  rw [h.z₀, h.φ, pos_add_pi]

theorem Faces.symm (h : Q.Faces Q') : ∀ z, |Q'.ps z| = |Q.ps z| := fun z => by rw [h.ps, abs_neg]

theorem Faces.column (h : Q.Faces Q') : Q'.column = Q.column := by
  ext z
  change |Q'.ps z| ≤ Q'.ℓ / 2 ↔ |Q.ps z| ≤ Q.ℓ / 2
  rw [h.symm, h.ℓ]

/-- A triangle of `𝒯⁺` that has a point of level at most `c + 6` has a corner above any cut that lies at least 20 higher and looks down. -/
theorem mem_other {T : Finset ℝ²} (hT : T ∈ Q.up 𝒯) (hcol : Q'.column = Q.column) (hlv : ∀ z, Q'.lv z = -Q.lv z)
    (hgap : Q.c + 20 ≤ -Q'.c) {z : ℝ²} (hz : z ∈ hull T) (h : Q.lv z ≤ Q.c + 6) : T ∈ Q'.up 𝒯 := by
  obtain ⟨hT1, hA, hc, t, ht, -⟩ := mem_up.1 hT
  refine mem_up.2 ⟨hT1, hA, by rwa [hcol], t, ht, Or.inl ?_⟩
  have h1 := lv_sub_le (Q := Q) t z
  have h2 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 ht)) hz
  rw [hlv]
  linarith

end Cut

open Classical in
/-- **The count between two cuts.** -/
theorem IsCut.count_two : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (Q Q' : Cut) (E E' : ℝ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
    1 ≤ Q.ℓ → 0 ≤ Q.σ → Q.σ ≤ 1 / 100 → Q.Faces Q' → IsCut Y 𝒯 Q E → IsCut Y 𝒯 Q' E' →
    CleanOn 𝒯 {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} →
    ∀ d : ℝ², Q.Skew d → Q'.Skew d → GenDir Y d →
      (volume ({z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} \ (Q.lowD d ∪ Q'.lowD d))).toReal
        - √3 / 2 * ({p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q'.Above p} : Finset ℝ²).card
      ≤ ∑ T ∈ Q.up 𝒯 ∩ Q'.up 𝒯, exF T + C * (E + E' + (-Q'.c - Q.c) + 1) := by
  refine ⟨100, by norm_num, ?_⟩
  intro Y 𝒯 Q Q' E E' hs hD hℓ hσ0 hσ hf hQ hQ' hcl d hsk hsk' hgen
  have hgap := hf.gap
  set 𝒮 := Q.up 𝒯 ∩ Q'.up 𝒯 with h𝒮
  have hsubT : 𝒮 ⊆ 𝒯 := Finset.inter_subset_left.trans Cut.up_subset
  set V : Finset ℝ² := {p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q'.Above p} with hV
  set W : Finset ℝ² := {p ∈ Y | Q.ℓ / 2 ≤ |Q.ps p| ∧ |Q.ps p| ≤ Q.ℓ / 2 + 2 ∧ Q.Above p ∧ Q'.Above p} with hW
  set U : Set ℝ² := ⋃ T ∈ 𝒮, hull T with hU
  set L := Q.lowD d with hL
  set L' := Q'.lowD d with hL'
  have hE : 0 ≤ E := ENNReal.toReal_nonneg.trans hQ.below
  have hE' : 0 ≤ E' := ENNReal.toReal_nonneg.trans hQ'.below
  have hLm : MeasurableSet L := Cut.measurableSet_lowD d
  have hLm' : MeasurableSet L' := Cut.measurableSet_lowD d
  have hσ' : Q'.σ ≤ 1 / 100 := by rw [hf.σ]; exact hσ
  have hUY : U ⊆ hull Y := Set.iUnion₂_subset fun T hT => convexHull_mono (by exact_mod_cast (hD.triple T (hsubT hT)).1)
  have hUfin : volume U ≠ ⊤ := ne_top_of_le_ne_top (volume_hull_ne_top Y) (measure_mono hUY)
  -- the two families agree near each line
  have hlow : Q.upSet 𝒯 ∩ L ⊆ U ∩ L := by
    rintro z ⟨hz, hzL⟩
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 hz
    refine ⟨Set.mem_biUnion (Finset.mem_inter.2 ⟨hT, Cut.mem_other hT hf.column hf.lv hgap hzT ?_⟩) hzT, hzL⟩
    linarith [Cut.lv_le_of_mem_lowD hzL]
  have hlv' : ∀ z, Q.lv z = -Q'.lv z := fun z => by rw [hf.lv, neg_neg]
  have hlow' : Q'.upSet 𝒯 ∩ L' ⊆ U ∩ L' := by
    rintro z ⟨hz, hzL⟩
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 hz
    refine ⟨Set.mem_biUnion (Finset.mem_inter.2 ⟨Cut.mem_other hT hf.column.symm hlv' (by linarith) hzT ?_, hT⟩) hzT, hzL⟩
    linarith [Cut.lv_le_of_mem_lowD hzL]
  have hLL : Disjoint (U ∩ L) (U ∩ L') := by
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have h3 := Cut.lv_le_of_mem_lowD h1.2
    have h4 := Cut.lv_le_of_mem_lowD h2.2
    rw [hf.lv] at h4
    linarith
  -- the points
  have hWc : (W.card : ℝ) ≤ 14 * (2 * (-Q'.c + 1 / 100 - (Q.c - 1 / 100)) + 3) := by
    refine Cut.ends_card (Q := Q) (hs.mono (by exact_mod_cast Finset.filter_subset _ _)) (by linarith) fun z hz => ?_
    obtain ⟨hzY, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hz
    have h5 := h4.lv_gt hσ'
    rw [hf.lv] at h5
    exact ⟨h1, h2, (h3.lv_gt hσ).le, by linarith⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ² → Prop, ∀ v, P v ↔ Q.Above v ∧ Q'.Above v := ⟨_, fun _ => Iff.rfl⟩
  have hcount := hD.ent_card_le (d := d) hsubT P (V := V) (W := W) (F := ∅) (fun T hT v hv hva => by
      obtain ⟨hT1, hA, hc, -⟩ := Cut.mem_up.1 (Finset.mem_inter.1 hT).1
      have hvY := (hD.triple T hT1).1 hv
      rcases le_total |Q.ps v| (Q.ℓ / 2) with h1 | h1
      · exact Or.inl (Finset.mem_filter.2 ⟨hvY, h1, (hP v).1 hva⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨hvY, h1, Cut.ps_corner hA (hD.triple T hT1).2.1 hc hv, (hP v).1 hva⟩))
    (Finset.empty_subset _) (fun v hv => absurd hv (Finset.notMem_empty v))
  have hsum := hD.sum_exF_eq hsubT hgen P
  have hent := hQ.entries d hsk hgen
  have hent' := hQ'.entries d hsk' hgen
  have hsplit : ∀ d' : ℝ², (((IsDelaunay.ent Y 𝒮 d').filter fun v => ¬ P v).card : ℝ) ≤
      ((IsDelaunay.ent Y (Q.up 𝒯) d').filter fun v => ¬ Q.Above v).card + ((IsDelaunay.ent Y (Q'.up 𝒯) d').filter fun v => ¬ Q'.Above v).card := by
    intro d'
    have h1 : ((IsDelaunay.ent Y 𝒮 d').filter fun v => ¬ P v) ⊆
        ((IsDelaunay.ent Y (Q.up 𝒯) d').filter fun v => ¬ Q.Above v) ∪ ((IsDelaunay.ent Y (Q'.up 𝒯) d').filter fun v => ¬ Q'.Above v) := by
      intro v hv
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
      obtain ⟨hvY, T, hT, hTv⟩ := IsDelaunay.mem_ent.1 h1
      obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
      by_cases h3 : Q.Above v
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨IsDelaunay.mem_ent.2 ⟨hvY, T, hT2, hTv⟩, fun h4 => h2 ((hP v).2 ⟨h3, h4⟩)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨IsDelaunay.mem_ent.2 ⟨hvY, T, hT1, hTv⟩, h3⟩)
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  -- the region
  set N : Set ℝ² := {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c} with hN
  set S : Set ℝ² := {z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (Q.upSet 𝒯 ∪ Q.lowTri) with hS
  set S' : Set ℝ² := {z ∈ Q'.column | Q'.c - 10 ≤ Q'.lv z ∧ Q'.lv z ≤ Q'.c + 5} \ (Q'.upSet 𝒯 ∪ Q'.lowTri) with hS'
  have hNv : volume N ≤ ENNReal.ofReal (4 * (-Q'.c - Q.c)) := Cut.ends_area (by linarith)
  have hNfin : volume N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNv
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top (Cut.volume_strip_ne_top _ _) (measure_mono Set.sdiff_subset)
  have hSfin' : volume S' ≠ ⊤ := ne_top_of_le_ne_top (Cut.volume_strip_ne_top _ _) (measure_mono Set.sdiff_subset)
  have hsub : {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} \ (L ∪ L') ⊆ (U \ (L ∪ L')) ∪ ((S ∪ S') ∪ N) := by
    rintro z ⟨⟨h1, h2, h2'⟩, hzL⟩
    by_cases hzU : z ∈ U
    · exact Or.inl ⟨hzU, hzL⟩
    refine Or.inr ?_
    rcases le_or_gt (Q.lv z) (Q.c + 5) with h3 | h3
    · refine Or.inl (Or.inl ⟨⟨h1, h2, h3⟩, ?_⟩)
      rintro (h4 | h4)
      · obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 h4
        exact hzU (Set.mem_biUnion (Finset.mem_inter.2 ⟨hT, Cut.mem_other hT hf.column hf.lv hgap hzT (by linarith)⟩) hzT)
      · exact hzL (Or.inl (Cut.lowTri_subset_lowD hsk h4))
    rcases le_or_gt (-Q'.c - 5) (Q.lv z) with h3' | h3'
    · refine Or.inl (Or.inr ⟨⟨by rw [hf.column]; exact h1, by rw [hf.lv]; linarith, by rw [hf.lv]; linarith⟩, ?_⟩)
      rintro (h4 | h4)
      · obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 h4
        exact hzU (Set.mem_biUnion (Finset.mem_inter.2
          ⟨Cut.mem_other hT hf.column.symm hlv' (by linarith) hzT (by rw [hf.lv]; linarith), hT⟩) hzT)
      · exact hzL (Or.inr (Cut.lowTri_subset_lowD hsk' h4))
    refine Or.inr ?_
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 (hcl.2 ⟨h1, h2, h2'⟩)
    have hA := hcl.1 T hT ⟨z, hzT, h1, h2, h2'⟩
    have h3T := (hD.triple T hT).2.1
    have hc : centroid T ∉ Q.column := by
      intro hc
      obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
      have ht' := subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
      have h4 := Cut.lv_sub_le (Q := Q) z t
      have h5 := hA.dist_le_two_of_mem hzT ht'
      have h6 := Cut.lv_sub_le (Q := Q) t z
      have h7 := hA.dist_le_two_of_mem ht' hzT
      refine hzU (Set.mem_biUnion (Finset.mem_inter.2 ⟨Cut.mem_up.2 ⟨hT, hA, hc, t, ht, Or.inl (by linarith)⟩,
        Cut.mem_up.2 ⟨hT, hA, by rwa [hf.column], t, ht, Or.inl ?_⟩⟩) hzT)
      rw [hf.lv]
      linarith
    exact ⟨(Cut.far_end hA h3T hc hzT h1).1, h1, by linarith, by linarith⟩
  have ha1 : volume.real ({z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} \ (L ∪ L')) ≤
      volume.real (U \ (L ∪ L')) + ((volume.real S + volume.real S') + volume.real N) := by
    refine (measureReal_mono hsub ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))))
    exact measure_union_ne_top (ne_top_of_le_ne_top hUfin (measure_mono Set.sdiff_subset))
      (measure_union_ne_top (measure_union_ne_top hSfin hSfin') hNfin)
  have ha2 : volume.real (U ∩ (L ∪ L')) + volume.real (U \ (L ∪ L')) = volume.real U :=
    measureReal_inter_add_sdiff (μ := volume) (s := U) (hLm.union hLm') hUfin
  have ha5 : volume.real (U ∩ (L ∪ L')) = volume.real (U ∩ L) + volume.real (U ∩ L') := by
    have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun T _ => (T.finite_toSet.isClosed_convexHull ℝ).measurableSet
    rw [Set.inter_union_distrib_left]
    exact measureReal_union hLL (hUm.inter hLm') (ne_top_of_le_ne_top hUfin (measure_mono Set.inter_subset_left))
      (ne_top_of_le_ne_top hUfin (measure_mono Set.inter_subset_left))
  have ha6 : volume.real (Q.upSet 𝒯 ∩ L) ≤ volume.real (U ∩ L) :=
    measureReal_mono hlow (ne_top_of_le_ne_top hUfin (measure_mono Set.inter_subset_left))
  have ha7 : volume.real (Q'.upSet 𝒯 ∩ L') ≤ volume.real (U ∩ L') :=
    measureReal_mono hlow' (ne_top_of_le_ne_top hUfin (measure_mono Set.inter_subset_left))
  have ha3 : volume.real S ≤ E := hQ.cover
  have ha3' : volume.real S' ≤ E' := hQ'.cover
  have ha4 : volume.real N ≤ 4 * (-Q'.c - Q.c) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNv
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  -- the sum
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hW2 : √3 / 2 * W.card ≤ W.card := by
    have : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    nlinarith
  have hc2 := mul_le_mul_of_nonneg_left hcount (show 0 ≤ √3 / 4 by positivity)
  rw [Finset.card_empty, Nat.cast_zero, add_zero] at hc2
  have hc3 := mul_le_mul_of_nonneg_left (add_le_add (hsplit d) (hsplit (-d))) (show 0 ≤ √3 / 4 by positivity)
  rw [hsum]
  change volume.real _ - _ ≤ volume.real U - _ - _ + _
  change _ ≤ volume.real (Q.upSet 𝒯 ∩ L) + E at hent
  change _ ≤ volume.real (Q'.upSet 𝒯 ∩ L') + E' at hent'
  linarith

end

end E99Hoop
