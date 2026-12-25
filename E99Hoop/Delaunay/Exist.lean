module

public import E99Hoop.Delaunay.Ties

@[expose] public section

/-!
# Delaunay library 4: existence and extension (Lean push HDEL)

- `exists_isDelaunay_extending`: if the hull of the finite set `Y` has inner points, every family of Delaunay triangles of `Y` with
  disjoint interiors extends to a Delaunay triangulation of `Y`.
- `exists_isDelaunay` (L0 to L5 of the plan): such a `Y` has a Delaunay triangulation.
- `IsDelaunay.extend` (for repair G2 of the rows laid on the rim): a Delaunay triangulation of `A ⊆ Y` whose open circumdisks hold no
  point of `Y` is part of one of `Y`.
Degenerate cases: points on one circle, however many, are allowed (a maximal family is taken, no perturbation). If all points of `Y`
lie on one line there is no triangulation in the sense of `IsDelaunay` unless `Y` is empty (`IsDelaunay.interior_nonempty`).
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

noncomputable section

theorem dense_ori_ne {p q : ℝ²} (h : p ≠ q) : Dense {z | ori p q z ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨z, hz⟩
  by_cases h0 : ori p q z = 0
  · obtain ⟨η, hη, hm⟩ := exists_move hU hz (J (q - p))
    refine ⟨z + η • J (q - p), hm η (by rw [abs_of_pos hη]), ?_⟩
    rw [mem_ofPred_eq, ori_add_smul, h0, zero_add]
    exact (mul_pos hη (cross_sub_J_pos h)).ne'
  · exact ⟨z, hz, h0⟩

/-- Every open set holds a general point. -/
theorem exists_gen (Y : Finset ℝ²) {U : Set ℝ²} (hU : IsOpen U) (hne : U.Nonempty) : ∃ z ∈ U, Gen Y z := by
  classical
  have h1 : Dense (⋂ p ∈ (Y : Set ℝ²), ({p}ᶜ : Set ℝ²)) :=
    dense_biInter_of_isOpen (fun p _ => isOpen_compl_singleton) Y.countable_toSet (fun p _ => dense_compl_singleton p)
  have h2 : Dense (⋂ t ∈ {t : ℝ² × ℝ² | t ∈ Y ×ˢ Y ∧ t.1 ≠ t.2}, {z | ori t.1 t.2 z ≠ 0}) := by
    refine dense_biInter_of_isOpen (fun t _ => ?_) ?_ (fun t ht => dense_ori_ne ht.2)
    · exact isOpen_ne_fun (continuous_ori _ _) continuous_const
    · exact ((Y ×ˢ Y).countable_toSet).mono fun t ht => Finset.mem_coe.2 ht.1
  have ho : IsOpen (⋂ p ∈ (Y : Set ℝ²), ({p}ᶜ : Set ℝ²)) :=
    Y.finite_toSet.isOpen_biInter fun p _ => isOpen_compl_singleton
  obtain ⟨z, hz1, hz2⟩ := dense_iff_inter_open.1 h1 U hU hne
  obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := dense_iff_inter_open.1 h2 _ (hU.inter ho) ⟨z, hz1, hz2⟩
  simp only [mem_iInter] at hw2 hw3
  refine ⟨w, hw1, fun hwY => hw2 w (Finset.mem_coe.2 hwY) rfl, fun p hp q hq hpq => ?_⟩
  exact hw3 (p, q) ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩

/-- **Extension.** A family of Delaunay triangles of `Y` with disjoint interiors is part of a Delaunay triangulation of `Y`. -/
theorem exists_isDelaunay_extending {Y : Finset ℝ²} (hY : (interior (convexHull ℝ (Y : Set ℝ²))).Nonempty)
    {𝒯₀ : Finset (Finset ℝ²)} (h0 : ∀ T ∈ 𝒯₀, DTri Y T)
    (hd0 : ∀ S ∈ 𝒯₀, ∀ T ∈ 𝒯₀, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set ℝ²))) (interior (convexHull ℝ (T : Set ℝ²)))) :
    ∃ 𝒯, 𝒯₀ ⊆ 𝒯 ∧ IsDelaunay Y 𝒯 := by
  classical
  set 𝒞 := Y.powerset.powerset.filter fun 𝒯 => 𝒯₀ ⊆ 𝒯 ∧ (∀ T ∈ 𝒯, DTri Y T) ∧
    ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set ℝ²))) (interior (convexHull ℝ (T : Set ℝ²))) with h𝒞
  have hmem : ∀ 𝒯 : Finset (Finset ℝ²), 𝒯 ∈ 𝒞 ↔ 𝒯₀ ⊆ 𝒯 ∧ (∀ T ∈ 𝒯, DTri Y T) ∧
      ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set ℝ²))) (interior (convexHull ℝ (T : Set ℝ²))) := by
    intro 𝒯
    rw [h𝒞, Finset.mem_filter, and_iff_right_of_imp]
    rintro ⟨-, h2, -⟩
    exact Finset.mem_powerset.2 fun T hT => Finset.mem_powerset.2 (h2 T hT).sub
  obtain ⟨𝒯, h𝒯, hmax⟩ := 𝒞.exists_max_image Finset.card ⟨𝒯₀, (hmem 𝒯₀).2 ⟨Finset.Subset.refl _, h0, hd0⟩⟩
  obtain ⟨h1, h2, h3⟩ := (hmem 𝒯).1 h𝒯
  refine ⟨𝒯, h1, fun T hT => (h2 T hT).1, ?_, h3, fun T hT => (h2 T hT).2⟩
  refine subset_antisymm (iUnion₂_subset fun T hT => convexHull_mono (by exact_mod_cast (h2 T hT).sub)) ?_
  by_contra hcon
  obtain ⟨z₀, hz₀, hz₀'⟩ := Set.not_subset.1 hcon
  set W := ⋃ T ∈ 𝒯, convexHull ℝ (T : Set ℝ²) with hW
  have hWc : IsClosed W := 𝒯.finite_toSet.isClosed_biUnion fun T _ => T.finite_toSet.isClosed_convexHull ℝ
  have hcl : z₀ ∈ closure (interior (convexHull ℝ (Y : Set ℝ²))) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hY]
    exact subset_closure hz₀
  obtain ⟨z, ⟨hzW, hzY⟩, hg⟩ := exists_gen Y (hWc.isOpen_compl.inter isOpen_interior) (mem_closure_iff.1 hcl _ hWc.isOpen_compl hz₀')
  have hzW' : ∀ T ∈ 𝒯, z ∉ convexHull ℝ (T : Set ℝ²) := fun T hT hz => hzW (mem_iUnion₂.2 ⟨T, hT, hz⟩)
  obtain ⟨T, hT, hzT⟩ := exists_dtri (interior_subset hzY) hg
  obtain ⟨a, b, c, habc⟩ := hT.exists_triOf
  obtain ⟨O, r, hr, hO⟩ := habc.circum
  have hOe := hT.2 O r hO
  set P := Y.filter fun y => dist y O = r with hP
  have hPY : P ⊆ Y := Finset.filter_subset _ _
  have hPO : ∀ p ∈ P, dist p O = r := fun p hp => (Finset.mem_filter.1 hp).2
  have hTP : T ⊆ P := fun t ht => Finset.mem_filter.2 ⟨hT.sub ht, hO t ht⟩
  obtain ⟨T', hT'P, ⟨a', b', c', hT'⟩, hzT', hdT'⟩ := exists_tri_avoiding P hPO
    (convexHull_mono (by exact_mod_cast hTP) hzT) (hg.mono hPY) (𝒯.filter fun S => S ⊆ P)
    (fun S hS => ⟨(Finset.mem_filter.1 hS).2, (h2 S (Finset.mem_filter.1 hS).1).exists_triOf⟩)
    (fun S hS S' hS' hne => h3 S (Finset.mem_filter.1 hS).1 S' (Finset.mem_filter.1 hS').1 hne)
    (fun S hS => hzW' S (Finset.mem_filter.1 hS).1)
  have hT'O : ∀ t ∈ T', dist t O = r := fun t ht => hPO t (hT'P ht)
  have hT'D : DTri Y T' := hT'.dtri (hT'P.trans hPY) hT'O hOe
  have hall : ∀ S ∈ 𝒯, Disjoint (interior (convexHull ℝ (S : Set ℝ²))) (interior (convexHull ℝ (T' : Set ℝ²))) := by
    intro S hS
    by_cases hSP : S ⊆ P
    · exact hdT' S (Finset.mem_filter.2 ⟨hS, hSP⟩)
    by_contra hnd
    obtain ⟨a₁, b₁, c₁, hS1⟩ := (h2 S hS).exists_triOf
    obtain ⟨O₁, r₁, hr₁, hO₁⟩ := hS1.circum
    obtain ⟨rfl, rfl⟩ := same_circle_of_inter hS1 hT' hr₁.le hr.le hO₁ hT'O (fun t ht => hOe t ((h2 S hS).sub ht))
      (fun t ht => (h2 S hS).2 O₁ r₁ hO₁ t (hT'D.sub ht)) (Set.not_disjoint_iff_nonempty_inter.1 hnd)
    exact hSP fun t ht => Finset.mem_filter.2 ⟨(h2 S hS).sub ht, hO₁ t ht⟩
  have hT'n : T' ∉ 𝒯 := fun h => hzW' T' h hzT'
  have hins : insert T' 𝒯 ∈ 𝒞 := by
    refine (hmem _).2 ⟨h1.trans (Finset.subset_insert _ _), ?_, ?_⟩
    · intro S hS
      rcases Finset.mem_insert.1 hS with rfl | hS
      · exact hT'D
      · exact h2 S hS
    · intro S hS S' hS' hne
      rcases Finset.mem_insert.1 hS with e | k <;> rcases Finset.mem_insert.1 hS' with e' | k'
      · exact absurd (e.trans e'.symm) hne
      · rw [e]
        exact (hall S' k').symm
      · rw [e']
        exact hall S k
      · exact h3 S k S' k' hne
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hT'n] at this
  omega

/-- **Existence.** A finite set that isn't on one line has a Delaunay triangulation. -/
theorem exists_isDelaunay {Y : Finset ℝ²} (hY : (interior (convexHull ℝ (Y : Set ℝ²))).Nonempty) : ∃ 𝒯, IsDelaunay Y 𝒯 := by
  obtain ⟨𝒯, -, h⟩ := exists_isDelaunay_extending hY (𝒯₀ := ∅) (by simp) (by simp)
  exact ⟨𝒯, h⟩

/-- A set with a Delaunay triangulation is empty or isn't on one line. -/
theorem IsDelaunay.interior_nonempty {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) (hY : Y.Nonempty) :
    (interior (convexHull ℝ (Y : Set ℝ²))).Nonempty := by
  obtain ⟨y, hy⟩ := hY
  have h1 : y ∈ ⋃ T ∈ 𝒯, convexHull ℝ (T : Set ℝ²) := by
    rw [h.cover]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 hy)
  obtain ⟨T, hT, -⟩ := mem_iUnion₂.1 h1
  exact (h.triple T hT).2.2.mono (interior_mono (convexHull_mono (by exact_mod_cast (h.triple T hT).1)))

/-- **Extension of the triangulation of a subset** whose open circumdisks stay empty in the larger set. -/
theorem IsDelaunay.extend {A Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay A 𝒯) (hA : A.Nonempty) (hAY : A ⊆ Y)
    (he : ∀ T ∈ 𝒯, ∀ (c : ℝ²) (r : ℝ), (∀ t ∈ T, dist t c = r) → ∀ y ∈ Y, r ≤ dist y c) :
    ∃ 𝒯', 𝒯 ⊆ 𝒯' ∧ IsDelaunay Y 𝒯' :=
  exists_isDelaunay_extending ((h.interior_nonempty hA).mono (interior_mono (convexHull_mono (by exact_mod_cast hAY))))
    (fun T hT => ⟨⟨(h.triple T hT).1.trans hAY, (h.triple T hT).2⟩, he T hT⟩) h.disj

end

end E99Hoop
