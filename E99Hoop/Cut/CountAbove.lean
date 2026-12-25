module

public import E99Hoop.Cut.LowD

@[expose] public section

/-!
# The count above a cut (Lean push HCUT, helper COUNT)

Row proposed (the registry holds the reviewed verdict): `LCALC:MIDDLE`, in the form that uses `IsCut`. It replaces Lemma 5.4 of the text.

- **`IsCut.count_above`**: let `Q` be a cut with error `E`, let the triangles that meet the column above level `c - 10` be admissible, and let the points of `Y` within 4 of the
  two ends of the column have levels at most `c + H`. Then for every skew general direction `d` the area of the part of the hull in the column above level `c - 10`, without the cells `D(a)`
  of the low sites, less `√3/2` for each point above the cut in the column, plus `√3/4` for each of these on the boundary of the hull, is at most the excess of `𝒯⁺` plus `C (E + H + 1)`. `C = 100`.

Shared with the count between two cuts (`CountTwo.lean`):
- `rect_area`, `ends_area`, `ends_card`: areas and numbers of points at the two ends of the column;
- `IsDelaunay.ent_card_le`: a point is entered at most twice, and at most once if it lies on the boundary of the hull;
- `sum_exF_eq`: the excess of a subfamily is its area less `√3/4` for each pair `(v, ±d)` that enters it;
- `far_end`: a triangle that reaches into the column and has its centroid outside is near an end.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/- ### Rectangles -/

theorem frame_eq (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : Erdos99Lean.frame z₀ (e φ) z = (lvl z₀ φ z, pos z₀ φ z) := by
  have h : Erdos99.rot (e φ) = e (φ + π / 2) := by
    apply ext2 <;> simp [Erdos99.rot, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [Erdos99Lean.frame, h, lvl, pos, real_inner_comm, real_inner_comm (z - z₀) (e φ)]

theorem rect_area (z₀ : ℝ²) (φ : ℝ) {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') :
    volume {z | (a ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ b) ∧ a' ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ b'} = ENNReal.ofReal ((b' - a') * (b - a)) := by
  rw [← Erdos99Lean.volume_frame_rect (norm_e φ) z₀ h' h]
  congr 1
  ext z
  rw [Set.mem_preimage, frame_eq, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  exact and_comm

theorem lvl_le_of_mem_hull {z₀ : ℝ²} {φ b : ℝ} {T : Finset ℝ²} (h : ∀ t ∈ T, lvl z₀ φ t ≤ b) {z : ℝ²} (hz : z ∈ hull T) : lvl z₀ φ z ≤ b := by
  have hl : IsLinearMap ℝ fun z : ℝ² => (inner ℝ z (e (φ + π / 2)) : ℝ) :=
    ⟨fun x y => inner_add_left x y _, fun c x => real_inner_smul_left x _ c⟩
  have hc := convex_halfSpace_le hl (b + inner ℝ z₀ (e (φ + π / 2)))
  have h1 : hull T ⊆ {z : ℝ² | (inner ℝ z (e (φ + π / 2)) : ℝ) ≤ b + inner ℝ z₀ (e (φ + π / 2))} := by
    refine convexHull_min (fun t ht => ?_) hc
    have := h t (Finset.mem_coe.1 ht)
    rw [lvl, inner_sub_left] at this
    change (inner ℝ t (e (φ + π / 2)) : ℝ) ≤ _
    linarith
  have h2 : (inner ℝ z (e (φ + π / 2)) : ℝ) ≤ _ := h1 hz
  rw [lvl, inner_sub_left]
  linarith

namespace Cut

variable {Q : Cut} {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)}

/-- The two ends of the column between the levels `a` and `b` have area at most `4 (b - a)`. -/
theorem ends_area {a b : ℝ} (hab : a ≤ b) :
    volume {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ a ≤ Q.lv z ∧ Q.lv z ≤ b} ≤ ENNReal.ofReal (4 * (b - a)) := by
  have hsub : {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ a ≤ Q.lv z ∧ Q.lv z ≤ b} ⊆
      {z | (Q.ℓ / 2 - 2 ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2) ∧ a ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ b} ∪
      {z | (-(Q.ℓ / 2) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ -(Q.ℓ / 2 - 2)) ∧ a ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ b} := by
    rintro z ⟨h1, h2, h3, h4⟩
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    rcases le_abs.1 h1 with h | h
    · exact Or.inl ⟨⟨h, h6⟩, h3, h4⟩
    · exact Or.inr ⟨⟨h5, by linarith⟩, h3, h4⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [rect_area _ _ (by linarith) hab, rect_area _ _ (by linarith) hab,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A 1-separated set within 2 outside the two ends of the column, between the levels `a` and `b`. -/
theorem ends_card {S : Finset ℝ²} (hS : Sep (S : Set ℝ²)) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ z ∈ S, Q.ℓ / 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 + 2 ∧ a ≤ Q.lv z ∧ Q.lv z ≤ b) : (S.card : ℝ) ≤ 14 * (2 * (b - a) + 3) := by
  classical
  have h1 : ((S.filter fun z => Q.ℓ / 2 ≤ Q.ps z).card : ℝ) ≤ (4 * 1 + 3) * (4 * ((b - a) / 2) + 3) := by
    refine card_sep_rect_le (hS.mono (by exact_mod_cast Finset.filter_subset _ _)) Q.z₀ Q.φ (p₀ := Q.ℓ / 2 + 1) (l₀ := (a + b) / 2) zero_le_one
      (by linarith) fun z hz => ?_
    obtain ⟨hz, h0⟩ := Finset.mem_filter.1 hz
    obtain ⟨-, h2, h3, h4⟩ := h z hz
    have h5 := (abs_le.1 h2).2
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h2 : ((S.filter fun z => ¬ Q.ℓ / 2 ≤ Q.ps z).card : ℝ) ≤ (4 * 1 + 3) * (4 * ((b - a) / 2) + 3) := by
    refine card_sep_rect_le (hS.mono (by exact_mod_cast Finset.filter_subset _ _)) Q.z₀ Q.φ (p₀ := -(Q.ℓ / 2 + 1)) (l₀ := (a + b) / 2) zero_le_one
      (by linarith) fun z hz => ?_
    obtain ⟨hz, h0⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2, h3, h4⟩ := h z hz
    have h5 := (abs_le.1 h2).1
    have h6 := (le_abs.1 h1).resolve_left h0
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h3 : ((S.filter fun z => Q.ℓ / 2 ≤ Q.ps z).card : ℝ) + ((S.filter fun z => ¬ Q.ℓ / 2 ≤ Q.ps z).card : ℝ) = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) fun z => Q.ℓ / 2 ≤ Q.ps z
  linarith

theorem lv_sub_le (z w : ℝ²) : Q.lv z - Q.lv w ≤ dist z w := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ z w)).2

theorem abs_ps_le (z w : ℝ²) : |Q.ps z| ≤ |Q.ps w| + dist z w := by
  have h1 := abs_pos_sub_le Q.z₀ Q.φ z w
  have h2 := abs_sub_abs_le_abs_sub (pos Q.z₀ Q.φ z) (pos Q.z₀ Q.φ w)
  change |pos Q.z₀ Q.φ z| ≤ |pos Q.z₀ Q.φ w| + _
  linarith

/-- An admissible triangle that reaches into the column and has its centroid outside is near an end of the column. -/
theorem far_end {T : Finset ℝ²} (hA : AdmissibleF T) (h3 : T.card = 3) (hc : centroid T ∉ Q.column) {z : ℝ²} (hz : z ∈ hull T)
    (hz2 : |Q.ps z| ≤ Q.ℓ / 2) : Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ ∀ t ∈ T, Q.ℓ / 2 - 4 ≤ |Q.ps t| ∧ |Q.ps t| ≤ Q.ℓ / 2 + 4 := by
  have h1 : Q.ℓ / 2 < |Q.ps (centroid T)| := not_le.1 hc
  have h2 := abs_ps_le (Q := Q) (centroid T) z
  have h4 := hA.dist_le_two_of_mem (centroid_mem h3) hz
  refine ⟨by linarith, fun t ht => ?_⟩
  have ht' := subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
  have h5 := abs_ps_le (Q := Q) z t
  have h6 := abs_ps_le (Q := Q) t z
  have h7 := hA.dist_le_two_of_mem hz ht'
  have h8 := hA.dist_le_two_of_mem ht' hz
  exact ⟨by linarith, by linarith⟩

/-- A corner of a triangle of `𝒯⁺` is within 2 of the column. -/
theorem ps_corner {T : Finset ℝ²} (hA : AdmissibleF T) (h3 : T.card = 3) (hc : centroid T ∈ Q.column) {v : ℝ²} (hv : v ∈ T) :
    |Q.ps v| ≤ Q.ℓ / 2 + 2 := by
  have h1 : |Q.ps (centroid T)| ≤ Q.ℓ / 2 := hc
  have h2 := abs_ps_le (Q := Q) v (centroid T)
  have h4 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)) (centroid_mem h3)
  linarith

theorem volume_strip_ne_top (a b : ℝ) : volume {z ∈ Q.column | a ≤ Q.lv z ∧ Q.lv z ≤ b} ≠ ⊤ := by
  have hsub : {z ∈ Q.column | a ≤ Q.lv z ∧ Q.lv z ≤ b} ⊆ {z | (-|Q.ℓ / 2| ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ |Q.ℓ / 2|) ∧
      min a b ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ max a b} := by
    rintro z ⟨h1, h2, h3⟩
    have h4 := abs_le.1 (le_trans (show |Q.ps z| ≤ Q.ℓ / 2 from h1) (le_abs_self _))
    exact ⟨h4, (min_le_left _ _).trans h2, h3.trans (le_max_right _ _)⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [rect_area _ _ (by linarith [abs_nonneg (Q.ℓ / 2)]) (min_le_max)]
  exact ENNReal.ofReal_ne_top

theorem upSet_subset (h : IsDelaunay Y 𝒯) : Q.upSet 𝒯 ⊆ hull Y := by
  refine Set.iUnion₂_subset fun T hT => ?_
  exact convexHull_mono (by exact_mod_cast (h.triple T (up_subset hT)).1)

end Cut

/- ### Entries -/

namespace IsDelaunay

variable {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)} {d : ℝ²}

/-- If both `d` and `-d` lead from `v` into triangles, `v` is an inner point of the hull. -/
theorem not_frontier (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {v : ℝ²} (h1 : v ∈ ent Y 𝒮 d) (h2 : v ∈ ent Y 𝒮 (-d)) : v ∉ frontier (hull Y) := by
  obtain ⟨-, S, hS, hSv⟩ := mem_ent.1 h1
  obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 h2
  obtain ⟨s, hs, k1⟩ := hSv.exists_interior
  obtain ⟨t, ht, k2⟩ := hTv.exists_interior
  have hsub : ∀ R ∈ 𝒮, interior (convexHull ℝ (R : Set ℝ²)) ⊆ interior (hull Y) := fun R hR =>
    interior_mono (convexHull_mono (by exact_mod_cast (h.triple R (h𝒮 hR)).1))
  have m1 := hsub S hS (k1 s hs le_rfl)
  have m2 := hsub T hT (k2 t ht le_rfl)
  have hc : Convex ℝ (interior (hull Y)) := (convex_convexHull ℝ _).interior
  have h3 : v = (t / (s + t)) • (v + s • d) + (s / (s + t)) • (v + t • -d) := by
    have h4 : t / (s + t) + s / (s + t) = 1 := by field_simp; ring
    have h5 : t / (s + t) * s = s / (s + t) * t := by ring
    calc v = (t / (s + t) + s / (s + t)) • v + (t / (s + t) * s - s / (s + t) * t) • d := by rw [h4, h5]; module
      _ = _ := by module
  have h6 : v ∈ interior (hull Y) := by
    rw [h3]
    exact hc m1 m2 (by positivity) (by positivity) (by field_simp; ring)
  exact fun h7 => h7.2 h6

open Classical in
/-- **Entries at chosen points**: at most two for each point, at most one for a point on the boundary of the hull. -/
theorem ent_card_le (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (P : ℝ² → Prop) {V W F : Finset ℝ²}
    (hcov : ∀ T ∈ 𝒮, ∀ v ∈ T, P v → v ∈ V ∨ v ∈ W) (hF : F ⊆ V) (hF2 : ∀ v ∈ F, v ∈ frontier (hull Y)) :
    (((ent Y 𝒮 d).filter P).card + ((ent Y 𝒮 (-d)).filter P).card + F.card : ℝ) ≤ 2 * V.card + 2 * W.card := by
  set A := (ent Y 𝒮 d).filter P with hA
  set B := (ent Y 𝒮 (-d)).filter P with hB
  have hin : ∀ (d' : ℝ²), ∀ v ∈ (ent Y 𝒮 d').filter P, v ∈ V ∪ W := by
    intro d' v hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 h1
    exact Finset.mem_union.2 (hcov T hT v hTv.mem h2)
  have h1 : (A ∪ B).card ≤ V.card + W.card :=
    (Finset.card_le_card (Finset.union_subset (hin d) (hin (-d)))).trans (Finset.card_union_le _ _)
  have h2 : (A ∩ B).card ≤ (V \ F).card + W.card := by
    refine (Finset.card_le_card (t := (V \ F) ∪ W) fun v hv => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.1 hv
    rcases Finset.mem_union.1 (hin d v hvA) with h3 | h3
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h3, fun h4 => ?_⟩)
      exact h.not_frontier h𝒮 (Finset.mem_filter.1 hvA).1 (Finset.mem_filter.1 hvB).1 (hF2 v h4)
    · exact Finset.mem_union_right _ h3
  have h3 := Finset.card_union_add_card_inter A B
  have h4 := Finset.card_sdiff_add_card_eq_card hF
  have h5 : A.card + B.card + F.card ≤ 2 * V.card + 2 * W.card := by omega
  exact_mod_cast h5

open Classical in
/-- **The excess of a subfamily** is its area less `√3/4` for each entry, sorted by a property of the point. -/
theorem sum_exF_eq (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hd : GenDir Y d) (P : ℝ² → Prop) :
    ∑ T ∈ 𝒮, exF T = (volume (⋃ T ∈ 𝒮, hull T)).toReal - √3 / 4 * (((ent Y 𝒮 d).filter P).card + ((ent Y 𝒮 (-d)).filter P).card : ℝ)
      - √3 / 4 * (((ent Y 𝒮 d).filter fun v => ¬ P v).card + ((ent Y 𝒮 (-d)).filter fun v => ¬ P v).card : ℝ) := by
  have h1 : (𝒮.card : ℝ) = (ent Y 𝒮 d).card + (ent Y 𝒮 (-d)).card := by exact_mod_cast h.card_eq_sum h𝒮 hd
  have h2 : ∀ d' : ℝ², (((ent Y 𝒮 d').filter P).card : ℝ) + ((ent Y 𝒮 d').filter fun v => ¬ P v).card = (ent Y 𝒮 d').card := by
    intro d'
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := ent Y 𝒮 d') P
  simp only [exF]
  rw [Finset.sum_sub_distrib, h.sum_triVol_sub h𝒮, Finset.sum_const, nsmul_eq_mul, h1, ← h2 d, ← h2 (-d)]
  ring

end IsDelaunay

/- ### The count above one cut -/

open Classical in
/-- **The count above a cut** (in place of Lemma 5.4 of the text). -/
theorem IsCut.count_above : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (Q : Cut) (E H : ℝ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
    1 ≤ Q.ℓ → 0 ≤ Q.σ → Q.σ ≤ 1 / 100 → 0 ≤ H → IsCut Y 𝒯 Q E →
    (∀ T ∈ 𝒯, (hull T ∩ {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z}).Nonempty → AdmissibleF T) →
    (∀ y ∈ Y, Q.ℓ / 2 - 4 ≤ |Q.ps y| → |Q.ps y| ≤ Q.ℓ / 2 + 4 → Q.lv y ≤ Q.c + H) →
    ∀ d : ℝ², Q.Skew d → GenDir Y d →
      (volume ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d)).toReal
        - √3 / 2 * ({p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p} : Finset ℝ²).card
        + √3 / 4 * ({p ∈ Y | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull Y)} : Finset ℝ²).card
      ≤ ∑ T ∈ Q.up 𝒯, exF T + C * (E + H + 1) := by
  refine ⟨100, by norm_num, ?_⟩
  intro Y 𝒯 Q E H hs hD hℓ hσ0 hσ hH hQ hadm hends d hsk hgen
  set V : Finset ℝ² := {p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p} with hV
  set F : Finset ℝ² := {p ∈ Y | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull Y)} with hF
  set W : Finset ℝ² := {p ∈ Y | Q.ℓ / 2 ≤ |Q.ps p| ∧ |Q.ps p| ≤ Q.ℓ / 2 + 2 ∧ Q.Above p} with hW
  set U := Q.upSet 𝒯 with hU
  set L := Q.lowD d with hL
  have hE : 0 ≤ E := ENNReal.toReal_nonneg.trans hQ.below
  have hLm : MeasurableSet L := Cut.measurableSet_lowD d
  have hUfin : volume U ≠ ⊤ := ne_top_of_le_ne_top (volume_hull_ne_top Y) (measure_mono (Cut.upSet_subset hD))
  -- the points
  have hWc : (W.card : ℝ) ≤ 14 * (2 * (Q.c + H - (Q.c - 1 / 100)) + 3) := by
    refine Cut.ends_card (Q := Q) (hs.mono (by exact_mod_cast Finset.filter_subset _ _)) (by linarith) fun z hz => ?_
    obtain ⟨hzY, h1, h2, h3⟩ := Finset.mem_filter.1 hz
    exact ⟨h1, h2, (h3.lv_gt hσ).le, hends z hzY (by linarith) (by linarith)⟩
  have hcount := hD.ent_card_le (d := d) Cut.up_subset (𝒮 := Q.up 𝒯) Q.Above (V := V) (W := W) (F := F) (fun T hT v hv hva => by
      obtain ⟨hT1, hA, hc, -⟩ := Cut.mem_up.1 hT
      have hvY := (hD.triple T hT1).1 hv
      rcases le_total |Q.ps v| (Q.ℓ / 2) with h1 | h1
      · exact Or.inl (Finset.mem_filter.2 ⟨hvY, h1, hva⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨hvY, h1, Cut.ps_corner hA (hD.triple T hT1).2.1 hc hv, hva⟩))
    (fun v hv => by
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨h1, h2⟩)
    (fun v hv => (Finset.mem_filter.1 hv).2.2)
  have hsum := hD.sum_exF_eq (𝒮 := Q.up 𝒯) Cut.up_subset hgen Q.Above
  have hent := hQ.entries d hsk hgen
  -- the region
  set N : Set ℝ² := {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c ≤ Q.lv z ∧ Q.lv z ≤ Q.c + H} with hN
  set S : Set ℝ² := {z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (U ∪ Q.lowTri) with hS
  have hNv : volume N ≤ ENNReal.ofReal (4 * (Q.c + H - Q.c)) := Cut.ends_area (by linarith)
  have hNfin : volume N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNv
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top (Cut.volume_strip_ne_top _ _) (measure_mono Set.sdiff_subset)
  have hsub : {z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ L ⊆ (U \ L) ∪ (S ∪ N) := by
    rintro z ⟨⟨hzY, h1, h2⟩, hzL⟩
    by_cases hzU : z ∈ U
    · exact Or.inl ⟨hzU, hzL⟩
    rcases le_or_gt (Q.lv z) (Q.c + 5) with h3 | h3
    · refine Or.inr (Or.inl ⟨⟨h1, h2, h3⟩, ?_⟩)
      rintro (h4 | h4)
      · exact hzU h4
      · exact hzL (Cut.lowTri_subset_lowD hsk h4)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨T, hT, hzT⟩ := hD.exists_mem hzY
      have hA := hadm T hT ⟨z, hzT, h1, h2⟩
      have h3T := (hD.triple T hT).2.1
      have hlev : ∀ t ∈ T, Q.c + 3 < Q.lv t := by
        intro t ht
        have h4 := Cut.lv_sub_le (Q := Q) z t
        have h5 := hA.dist_le_two_of_mem hzT (subset_convexHull ℝ _ (Finset.mem_coe.2 ht))
        linarith
      have hc : centroid T ∉ Q.column := by
        intro hc
        obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
        exact hzU (Set.mem_biUnion (Cut.mem_up.2 ⟨hT, hA, hc, t, ht, Or.inl (hlev t ht)⟩) hzT)
      obtain ⟨h4, h5⟩ := Cut.far_end hA h3T hc hzT h1
      exact ⟨h4, h1, by linarith, lvl_le_of_mem_hull (fun t ht => hends t ((hD.triple T hT).1 ht) (h5 t ht).1 (h5 t ht).2) hzT⟩
  have ha1 : volume.real ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ L) ≤ volume.real (U \ L) + (volume.real S + volume.real N) := by
    refine (measureReal_mono hsub ?_).trans ((measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _))
    exact measure_union_ne_top (ne_top_of_le_ne_top hUfin (measure_mono Set.sdiff_subset)) (measure_union_ne_top hSfin hNfin)
  have ha2 : volume.real (U ∩ L) + volume.real (U \ L) = volume.real U := measureReal_inter_add_sdiff (μ := volume) (s := U) hLm hUfin
  have ha3 : volume.real S ≤ E := hQ.cover
  have ha4 : volume.real N ≤ 4 * H := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNv
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    change (volume N).toReal ≤ _
    linarith
  -- the sum
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hW2 : √3 / 2 * W.card ≤ W.card := by
    have : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    nlinarith
  have hc2 := mul_le_mul_of_nonneg_left hcount (show 0 ≤ √3 / 4 by positivity)
  rw [hsum]
  change volume.real _ - _ + _ ≤ volume.real U - _ - _ + _
  change _ ≤ volume.real (U ∩ L) + E at hent
  linarith

end

end E99Hoop
