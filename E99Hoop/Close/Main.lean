module

public import E99Hoop.Close.Polygon
public import E99Hoop.Interfaces.SectionOne

@[expose] public section

/-!
# E99Hoop, Lemma 1.26: with a common vertex the set is a bare hoop (Lean push HCLOSE)

* `exists_cell_of_largeCell`: the polygon `P` of a `LargeCell` is a cell in the sense of `E99Hoop.SecOne.IsCell`, with the numbers `Round`.
* `isBareHoop_of_common`: Lemma 1.26 for one set, with explicit numbers: `diam A ≥ 80` and the share `κ = 1/10000`.
* `hoopOfCommonCorner : HoopOfCommonCorner`, the statement of `E99Hoop/Interfaces/SectionOne.lean`.

Credit: the reduction to the bare hoop goes back to the outside draft `data/erdos-99/hoopreview/outside/erdos99.tex` (Anonymous, CC BY 4.0).
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints)

namespace E99Hoop.Close

open E99Hoop.SecOne

/-- The large cell of the interface, as a cell of `SecOne`, with its numbers. -/
theorem exists_cell_of_largeCell {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {o : ℝ²} {P : Finset ℂ}
    (hD : 80 ≤ Metric.diam (A : Set ℝ²)) (hP : LargeCell (1 / 10000) A o P) :
    ∃ X, IsCell A X ∧ P = Erdos99.cVerts X ∧
      Round A X o (Metric.diam (A : Set ℝ²) / 2) (1 / 10000 * (Metric.diam (A : Set ℝ²) / 2)) := by
  obtain ⟨hface, hext, hin, hout, -⟩ := hP
  have hb : Bornology.IsBounded (interior (convexHull ℝ (P : Set ℂ))) :=
    (P.finite_toSet.isCompact_convexHull ℝ).isBounded.subset interior_subset
  obtain ⟨X, hX, he, -⟩ := exists_cell_of_face h hface hb
  have hPX : P = Erdos99.cVerts X := by
    rw [cInterior_eq] at he
    exact corners_unique hext (inConvexPosition_iff.1 hX.2.1) (Erdos99Lean.face_nonempty hface) he
  refine ⟨X, hX, hPX, by positivity, by linarith, by linarith, by ring, ?_, ?_⟩
  · intro x hx
    rw [← Erdos99Lean.toC_mem_convexHull_iff, ← hPX]
    apply hin
    rw [Metric.mem_closedBall, LinearIsometryEquiv.dist_map]
    have h1 := Metric.mem_closedBall.1 hx
    linarith
  · intro x hx
    have h1 := Metric.mem_closedBall.1 (hout (Finset.mem_coe.2 hx))
    linarith

/-- **Lemma 1.26 for one set**, with explicit numbers. -/
theorem isBareHoop_of_common {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {o : ℝ²} {P : Finset ℂ}
    (hD : 80 ≤ Metric.diam (A : Set ℝ²)) (hP : LargeCell (1 / 10000) A o P)
    (hz : ∃ z ∈ diamPoints A, Erdos99.toC z ∈ P) : Erdos99Lean.IsBareHoop A := by
  obtain ⟨X, hX, rfl, hr⟩ := exists_cell_of_largeCell h hD hP
  obtain ⟨z, hzF, hzP⟩ := hz
  rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply] at hzP
  have hXF := subset_diamPoints h hX hr hzP hzF
  have hF := inConvexPosition_diamPoints h
  have h3 := three_le_F hX hXF
  have hcore := core_eq h hX hr hXF
  set F := diamPoints A with hFdef
  have hNe : NeZero F.card := ⟨by omega⟩
  set v : ZMod F.card → ℝ² := fun i => (polySucc F)^[i.val] z with hv
  have hmin := Erdos99Lean.polySucc_minimalPeriod hF h3 hzF
  have hnat : ∀ m : ℕ, v (m : ZMod F.card) = (polySucc F)^[m] z := by
    intro m
    simp only [hv]
    rw [ZMod.val_natCast]
    nth_rewrite 1 [← hmin]
    exact Function.iterate_mod_minimalPeriod_eq
  have hmem : ∀ i, v i ∈ F := fun i => Erdos99Lean.polySucc_iterate_mem hF h3 hzF _
  have hsucc : ∀ i, v (i + 1) = polySucc F (v i) := by
    intro i
    have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod F.card) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [h1, hnat, Function.iterate_succ_apply']
  have hside : ∀ i, IsSide F (v i) (v (i + 1)) := by
    intro i
    rw [hsucc]
    exact isSide_polySucc hF h3 (hmem i)
  have hsurj : ∀ x ∈ F, ∃ i, v i = x := by
    intro x hx
    obtain ⟨m, hm⟩ := Erdos99Lean.polySucc_cycle hF h3 hzF hx
    exact ⟨(m : ZMod F.card), by rw [hnat, hm]⟩
  refine ⟨lex_sep h, F.card, h3, v, ?_, fun i => Erdos99Lean.diamPoints_subset A (hmem i),
    fun i => dist_eq_one_of_isSide h hX hr hXF (hside i), ?_, ?_, ?_⟩
  · intro i j hij
    apply ZMod.val_injective
    exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (by rw [hmin]; exact ZMod.val_lt i))
      (Set.mem_Iio.2 (by rw [hmin]; exact ZMod.val_lt j)) hij
  · intro i p hp hp1 hp2
    exact strict_left h hX hr hXF (hside i) hp hp1 hp2
  · intro i
    exact ((Erdos99Lean.mem_diamPoints A (v i)).1 (hmem i)).2
  · intro p hp q hq hpq
    have hpF : p ∈ F := hcore ▸ (Erdos99Lean.mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqF : q ∈ F := hcore ▸ (Erdos99Lean.mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    rcases isSide_or_isSide h hX hr hXF hpF hqF hpq with h1 | h1
    · obtain ⟨i, rfl⟩ := hsurj p hpF
      exact ⟨i, Or.inl ⟨rfl, h1.succ_unique hF (hside i)⟩⟩
    · obtain ⟨i, rfl⟩ := hsurj q hqF
      exact ⟨i, Or.inr ⟨rfl, h1.succ_unique hF (hside i)⟩⟩

/-- **Lemma 1.26**, the interface statement. -/
theorem hoopOfCommonCorner : HoopOfCommonCorner := by
  obtain ⟨N, hN⟩ := exists_diam_ge 80
  exact ⟨1 / 10000, by norm_num, N, fun n hn A hA o P hP hz => isBareHoop_of_common hA (hN n hn A hA.1.1) hP hz⟩

end E99Hoop.Close
