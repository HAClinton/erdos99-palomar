module

public import E99Hoop.Price.Window
public import E99Hoop.Price.RimChain

@[expose] public section

/-!
# The price of a rim on a finite window (Lean push HPRICE)

`rimWindowPrice_of : CutLemma → ExistsWave b → RimWindowPrice b`: Proposition 3.11 of the text in its finite form. One cut (Lemma 3.9) below the rim. The boundary of the
triangles above it: the lower edges of the cut, the sides of the hull over the column (one chain, `exists_chain`), and edges near the ends of the column.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Price

noncomputable section

theorem _root_.E99Hoop.IsCut.hp_nonneg {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {Q : Cut} {E : ℝ} (h : IsCut Y 𝒯 Q E) : 0 ≤ E := by
  obtain ⟨z, m, -, I, g, hI, -, -, h1, -⟩ := h.edges
  have h2 : I.card ≤ m := by simpa using Finset.card_le_card hI
  have h3 : (I.card : ℝ) ≤ m := by exact_mod_cast h2
  linarith

/-- The data of a rim window: `X = hℓ`. -/
structure RimSet (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ ℓ X : ℝ) : Prop where
  del : IsDelaunay A 𝒯
  adm : ∀ T ∈ 𝒯, AdmissibleF T
  win : Window A z₀ φ (ℓ / 2 + 10) (3 * X + 10) (X / 8)
  top : ∀ z ∈ hull A, |pos z₀ φ z| ≤ ℓ / 2 + 10 → lvl z₀ φ z ≤ X / 8
  big : 100 ≤ X
  len : 1 ≤ ℓ

namespace RimSet

variable {A : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {z₀ : ℝ²} {φ ℓ X : ℝ} {k : ℕ} {v : ZMod k → ℝ²}

theorem hull_sub (S : RimSet A 𝒯 z₀ φ ℓ X) {T : Finset ℝ²} (hT : T ∈ 𝒯) : hull T ⊆ hull A :=
  convexHull_mono (Finset.coe_subset.2 (S.del.triple T hT).1)

theorem cen (S : RimSet A 𝒯 z₀ φ ℓ X) {T : Finset ℝ²} (hT : T ∈ 𝒯) : centroid T ∈ hull T := centroid_mem_hull (S.del.triple T hT).2.1

theorem corner_frontier (h : Hoop A k v) (i : ZMod k) : v i ∈ frontier (hull A) := h.segment_subset_frontier i (left_mem_segment ℝ _ _)

/-- Near an end of the column, in the form of `end_sum`. -/
def NearEnd (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ ℓ X : ℝ) (e' : ℝ² × ℝ²) : Prop :=
  ∃ T ∈ 𝒯, AdmissibleF T ∧ e' ∈ dE T ∧ (|pos z₀ φ (centroid T) - ℓ / 2| ≤ 8 ∨ |pos z₀ φ (centroid T) - -(ℓ / 2)| ≤ 8) ∧
    -(3 * X) ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ -(3 * X) + 4 * X

theorem near_of {x : ℝ} (h1 : |x| ≤ ℓ / 2 + 2) (h2 : ¬ |x| ≤ ℓ / 2 - 8) : |x - ℓ / 2| ≤ 8 ∨ |x - -(ℓ / 2)| ≤ 8 := by
  have h3 := abs_le.1 h1
  rw [not_le, lt_abs] at h2
  rcases h2 with h2 | h2
  · exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The facts on the cut that are used: `c` is its level. -/
structure CutBelow (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ ℓ X : ℝ) (Q : Cut) : Prop where
  up : ∀ {T}, T ∈ Q.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ |pos z₀ φ (centroid T)| ≤ ℓ / 2 ∧ ∃ p ∈ T, Q.Above p
  low : ∀ {p}, Q.Above p → -(3 * X) + 19 ≤ lvl z₀ φ p
  high : ∀ {p}, ¬ Q.Above p → lvl z₀ φ p ≤ -(X / 2) - 17

theorem CutBelow.of (Q : Cut) (e1 : Q.z₀ = z₀) (e2 : Q.φ = φ) (e3 : Q.ℓ = ℓ) (hσ : Q.σ ≤ 1 / 100) (𝒯 : Finset (Finset ℝ²))
    (h1 : -(3 * X) + 20 ≤ Q.c) (h2 : Q.c ≤ -(X / 2) - 20) : CutBelow 𝒯 z₀ φ ℓ X Q := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    rw [Cut.hp_mem_up, e1, e2, e3]
  · intro p h
    have h5 := h.hp_lv_ge hσ
    rw [Cut.lv, e1, e2] at h5
    linarith
  · intro p h
    have h5 := Cut.hp_lv_le_of_not h
    rw [Cut.lv, e1, e2] at h5
    linarith

variable {Q : Cut} {R : Finset (ℝ² × ℝ²)}

/-- Boundary edges that are neither lower edges nor sides of the hull over the column. -/
theorem near_of_rest (S : RimSet A 𝒯 z₀ φ ℓ X) (h : Hoop A k v) (F : CutBelow 𝒯 z₀ φ ℓ X Q)
    (hR : ∀ e' : ℝ² × ℝ², e' ∈ R ↔ ∃ i : ZMod k, e' = (v i, v (i + 1)) ∧ pos z₀ φ (v (i + 1)) < pos z₀ φ (v i) ∧ pos z₀ φ (v i) ≤ ℓ / 2 ∧
      -(ℓ / 2) ≤ pos z₀ φ (v (i + 1))) {e' : ℝ² × ℝ²} (he : e' ∈ bdry (Q.up 𝒯)) (hlow : e' ∉ Q.lowEdges 𝒯) (heR : e' ∉ R) : NearEnd 𝒯 z₀ φ ℓ X e' := by
  have hX := S.big
  have hℓ := S.len
  have hsub : Q.up 𝒯 ⊆ 𝒯 := fun T hT => (F.up.1 hT).1
  obtain ⟨⟨T, hT, d, hTd⟩, h7⟩ := (S.del.mem_bdry hsub).1 he
  obtain ⟨hT1, hA, h3, p, hp, hpA⟩ := F.up.1 hT
  have hc := S.cen hT1
  have hlev : ∀ x ∈ hull T, -(3 * X) + 17 ≤ lvl z₀ φ x := by
    intro x hx
    have h4 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA hx (mem_hull_of_mem hp))
    linarith [F.low hpA]
  have htop := S.top _ (S.hull_sub hT1 hc) (by linarith)
  have hlc := hlev _ hc
  by_cases hcol : |pos z₀ φ (centroid T)| ≤ ℓ / 2 - 8
  swap
  · exact ⟨T, hT1, hA, hTd.mem_dE.2 ⟨d, hTd⟩, near_of (by linarith) hcol, by linarith, by linarith⟩
  exfalso
  have hcol' := abs_le.1 hcol
  have p1 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA (mem_hull_of_mem hTd.ha) hc)
  have p2 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA (mem_hull_of_mem hTd.hb) hc)
  by_cases hac : ∃ y ∈ convexHull ℝ (A : Set ℝ²), ori e'.1 e'.2 y < 0
  · obtain ⟨T', hT', d', hTd'⟩ := S.del.exists_across hT1 hTd hac
    have hA' := S.adm T' hT'
    have p3 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA' (mem_hull_of_mem hTd'.hb) (S.cen hT'))
    refine hlow (mem_lowEdges_of S.del hT hTd hT' hTd' fun q hq hqA => h7 T' hT' d' hTd' (F.up.2 ⟨hT', hA', ?_, q, hq, hqA⟩))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · push Not at hac
    have hmem : ∀ {x}, x ∈ T → x ∈ A := fun hx => (S.del.triple T hT1).1 hx
    obtain ⟨i, h4, h5⟩ := h.hp_eq_side (hmem hTd.ha) (hmem hTd.hb) (ne_of_ori_pos hTd.2).1 hac
    have hl1 := hlev _ (mem_hull_of_mem hTd.ha)
    rw [h4] at hl1 p1
    rw [h5] at p2
    have hpi : |pos z₀ φ (v i)| ≤ ℓ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := S.win.upper (corner_frontier h i) (by linarith) (by linarith)
    have h8 := S.win.pos_lt h i (by linarith) h6
    exact heR ((hR e').2 ⟨i, Prod.ext h4 h5, h8, by linarith, by linarith⟩)

/-- Sides of the hull over the column that aren't boundary edges of the triangles above the cut, or are lower edges. -/
theorem near_of_side (S : RimSet A 𝒯 z₀ φ ℓ X) (h : Hoop A k v) (F : CutBelow 𝒯 z₀ φ ℓ X Q)
    (hR : ∀ e' : ℝ² × ℝ², e' ∈ R ↔ ∃ i : ZMod k, e' = (v i, v (i + 1)) ∧ pos z₀ φ (v (i + 1)) < pos z₀ φ (v i) ∧ pos z₀ φ (v i) ≤ ℓ / 2 ∧
      -(ℓ / 2) ≤ pos z₀ φ (v (i + 1))) {e' : ℝ² × ℝ²} (heR : e' ∈ R) (hrest : ¬ (e' ∈ bdry (Q.up 𝒯) ∧ e' ∉ Q.lowEdges 𝒯)) : NearEnd 𝒯 z₀ φ ℓ X e' := by
  classical
  have hX := S.big
  have hℓ := S.len
  have hsub : Q.up 𝒯 ⊆ 𝒯 := fun T hT => (F.up.1 hT).1
  obtain ⟨i, rfl, h1, h2, h3⟩ := (hR e').1 heR
  have hpi : |pos z₀ φ (v i)| ≤ ℓ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 := S.win.upper_of_pos_lt h i (by linarith) h1
  obtain ⟨T, hT, d, hTd⟩ := h.hp_exists_left S.del i
  have hA := S.adm T hT
  have hc := S.cen hT
  have p1 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA hc (mem_hull_of_mem hTd.ha))
  have l1 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA hc (mem_hull_of_mem hTd.ha))
  have hpi' := abs_le.1 hpi
  have hcol2 : |pos z₀ φ (centroid T)| ≤ ℓ / 2 + 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have htop := S.top _ (S.hull_sub hT hc) (by linarith)
  have hab : Q.Above (v i) := by
    by_contra h5
    linarith [F.high h5]
  by_cases hcol : |pos z₀ φ (centroid T)| ≤ ℓ / 2 - 8
  swap
  · exact ⟨T, hT, hA, hTd.mem_dE.2 ⟨d, hTd⟩, near_of hcol2 hcol, by linarith, by linarith⟩
  refine absurd ⟨(S.del.mem_bdry hsub).2 ⟨⟨T, F.up.2 ⟨hT, hA, by linarith, v i, hTd.ha, hab⟩, d, hTd⟩, fun T' hT' w hw _ => ?_⟩, fun hl => ?_⟩ hrest
  · have h5 : 0 ≤ ori (v i) (v (i + 1)) w := h.left_nonneg i ((S.del.triple T' hT').1 hw.hc)
    have h6 : 0 < ori (v (i + 1)) (v i) w := hw.2
    rw [ori_swap] at h6
    linarith
  · exact (Finset.mem_filter.1 hl).2.1 hab

end RimSet

open RimSet in
/-- **Proposition 3.11 in its finite form,** from the cut (Lemma 3.9) and the wave functions. -/
theorem _root_.E99Hoop.rimWindowPrice_of (hcut : CutLemma) {b : ℝ} (hwave : ExistsWave b) : RimWindowPrice b := by
  classical
  obtain ⟨K, hcut⟩ := hcut
  obtain ⟨C, hwave⟩ := hwave
  refine ⟨1 / 100, by norm_num, 100000 * (1 + |b| + C) * (1 + |K|), ?_⟩
  intro A 𝒯 hbare hd hadm z₀ φ ℓ h σ m ζ θ o hℓ hh hh8 hhℓ hσ hσ1 hm hζ hdeep htop hfit hsides
  obtain ⟨k, v, hv⟩ := isBareHoop_iff.1 hbare
  set X := h * ℓ with hX
  have hX3 : 3 * h * ℓ = 3 * X := by rw [hX]; ring
  rw [hX3] at hdeep hfit ⊢
  obtain ⟨Φ, P, hw, hP⟩ := hwave θ o (e (φ + π / 2)) (norm_e _)
  have hC := hw.hp_C_nonneg
  have S : RimSet A 𝒯 z₀ φ ℓ X := by
    refine ⟨hd, hadm, ⟨?_, by linarith⟩, htop, hhℓ, hℓ⟩
    rwa [neg_add, ← sub_eq_add_neg]
  have hclean : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(3 * X)) (-(X / 2))) :=
    ⟨fun T hT _ => hadm T hT, by rw [hd.cover]; exact (slab_mono le_rfl (by linarith) (by linarith)).trans hdeep⟩
  obtain ⟨c, h1, h2, hc⟩ := hcut A 𝒯 hv.sep hd z₀ φ ℓ (-(3 * X)) (-(X / 2)) σ m θ o hℓ (by linarith) hσ hσ1 hm hclean hfit
  set E := K * (σ * ℓ + m / (-(X / 2) - -(3 * X)) + 1) with hE
  have F : CutBelow 𝒯 z₀ φ ℓ X ⟨θ, o, z₀, φ, ℓ, σ, c⟩ := CutBelow.of ⟨θ, o, z₀, φ, ℓ, σ, c⟩ rfl rfl rfl hσ1 𝒯 h1 h2
  set Q := Cut.mk θ o z₀ φ ℓ σ c with hQ
  obtain ⟨z, n, hz, hs1⟩ := hc.hp_low_sum hd hw hσ hσ1
  have hp1 : b * ℓ - 2 * |b| - 2 * C ≤ _ := hz.hp_frame_le (Φ := Φ) (P := P) (C := C) hw hP
  have hE0 := hc.hp_nonneg
  -- the sides of the hull
  obtain ⟨R, hR, hRsum⟩ := exists_chain hv z₀ φ (ℓ / 2)
  have hrim : |∑ e' ∈ R, Φ e'.1 e'.2| ≤ C / ζ := by
    refine hRsum hw hζ fun i β hβ hi => ?_
    obtain ⟨j, h3, h4, h5, h6⟩ := (hR _).1 hi
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h3
    simp only at h7 h8
    rw [← h7, ← h8] at h4
    rw [← h7] at h5
    rw [← h8] at h6
    have h9 : |pos z₀ φ (v i)| ≤ ℓ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine hsides (v i) (hv.mem i) β (hβ ▸ hv.mem (i + 1)) (hβ ▸ hv.segment_subset_frontier i) (mem_slab.2 ⟨by linarith, ?_, ?_⟩)
    · exact S.win.upper_of_pos_lt hv i (by linarith) h4
    · exact S.top _ (subset_convexHull ℝ _ (Finset.mem_coe.2 (hv.mem i))) (by linarith)
  -- the boundary
  set rest := bdry (Q.up 𝒯) \ Q.lowEdges 𝒯 with hrest
  have hlow : Q.lowEdges 𝒯 ⊆ bdry (Q.up 𝒯) := Finset.filter_subset _ _
  have hsplit : ∑ e' ∈ rest, Φ e'.1 e'.2 + ∑ e' ∈ Q.lowEdges 𝒯, Φ e'.1 e'.2 = ∑ e' ∈ bdry (Q.up 𝒯), Φ e'.1 e'.2 := Finset.sum_sdiff hlow
  have hdiff : ∑ e' ∈ rest \ R, Φ e'.1 e'.2 - ∑ e' ∈ R \ rest, Φ e'.1 e'.2 = ∑ e' ∈ rest, Φ e'.1 e'.2 - ∑ e' ∈ R, Φ e'.1 e'.2 :=
    Finset.sum_sdiff_sub_sum_sdiff
  have d1 : |∑ e' ∈ rest \ R, Φ e'.1 e'.2| ≤ C * (15552 * (4 * X / 8 + 1)) := by
    refine end_sum hd hC hw.bdd z₀ φ ℓ (-(3 * X)) (4 * X) (by linarith) _ fun e' he => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 he
    obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 h3
    exact S.near_of_rest hv F hR h5 h6 h4
  have d2 : |∑ e' ∈ R \ rest, Φ e'.1 e'.2| ≤ C * (15552 * (4 * X / 8 + 1)) := by
    refine end_sum hd hC hw.bdd z₀ φ ℓ (-(3 * X)) (4 * X) (by linarith) _ fun e' he => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 he
    exact S.near_of_side hv F hR h3 fun h5 => h4 (Finset.mem_sdiff.2 h5)
  -- the excess
  have hsub : Q.up 𝒯 ⊆ 𝒯 := fun T hT => (F.up.1 hT).1
  have hex := hw.sum_bdry_le hd hsub fun T hT => hadm T (hsub hT)
  have hexIn : Ex (Q.up 𝒯) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * X)) (X / 8)) := by
    refine Ex_le_exIn (fun T hT => ?_) fun T hT _ => hadm T hT
    obtain ⟨h5, hA, h6, p, hp, h7⟩ := F.up.1 hT
    have h8 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA (S.cen h5) (mem_hull_of_mem hp))
    have h9 := F.low h7
    exact ⟨h5, mem_slab.2 ⟨h6, by linarith, S.top _ (S.hull_sub h5 (S.cen h5)) (by linarith)⟩⟩
  -- the numbers
  have q1 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs1).1
  have q2 := (abs_le.1 hrim).1
  have q3 := (abs_le.1 d1).1
  have q4 := (abs_le.1 d2).2
  have q6 : 2 * (C * (15552 * (4 * X / 8 + 1))) ≤ C * (90000 * (X + 1)) := by
    have : C * (2 * (15552 * (4 * X / 8 + 1))) ≤ C * (90000 * (X + 1)) := mul_le_mul_of_nonneg_left (by linarith) hC
    linarith
  have hs0 : 0 ≤ σ * ℓ := mul_nonneg hσ (by linarith)
  refine price_numbers (E := E) hC hs0 (div_nonneg hm (by linarith)) (by linarith) (by positivity)
    (err_le hs0 hm (by linarith) (by linarith)) ?_
  have e1 : C * (1 / ζ) = C / ζ := by ring
  have e2 : 4 * σ * ℓ = 4 * (σ * ℓ) := by ring
  have q7 : 0 ≤ C * (4 * (σ * ℓ) + 2 * E) := mul_nonneg hC (by linarith)
  have q8 : 0 ≤ C / ζ := div_nonneg hC hζ.le
  rw [e2] at q1
  rw [e1]
  clear_value E
  clear hs1 hrim d1 d2 hcut hwave
  linarith

end

end E99Hoop.Price
