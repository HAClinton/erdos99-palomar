module

public import Erdos99Lean.HullFrontier
public import Erdos99Lean.TruncCells
public import Erdos99Lean.FaceExcess
public import Erdos99Lean.OuterWalk

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC10 (part two, geometry): a boundary point lies on a boundary edge; the outer
# face's boundary is covered by one closed walk

Workspace file `data/erdos-99/lean/Erdos99Lean/Z4Geom.lean` (Lean push LC10, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `WALLS2:Z4(a)`, two steps of its proof (`data/erdos-99/g3/WALLS2.md`, the proof of Z4 (a)): a frontier point of a face
  lies on an edge of that face's boundary (`exists_bdryEdge_of_mem_frontier`), for any plane graph without isolated
  vertices; and the boundary edges of a face of a connected plane graph with unit edges are the steps of one closed walk
  of length the face's side count, so the points within `w` of them have area at most `2w·ℓ + πw²`
  (`volume_faceCollar_le`).

## Credit

Our `Walk.lean`, `OuterWalk.lean`, `Sides.lean`, `Tube.lean`; from the Factory chain (vendored, Apache-2.0, commit
`6ac62e9`): `IsPlaneGraph`, `faces`, `bdryEdges`, `mem_faces_bdryEdges`, `mem_face_of_mem_closure`.

## Theorems, in plain words

* `toC_symm_mem_segment`, `toC_mem_segment`: the isometry `ℝ² ≅ ℂ` maps segments to segments.
* `norm_polar`: `ρ·e^{iθ}` has norm `ρ` for `ρ > 0`.
* `mem_sector_of_ne`: every point `y ≠ z` of `B(z, r)` lies in the sector `sector z r (-4) 4`.
* **`exists_bdryEdge_of_mem_frontier`**: in a plane graph where every vertex has an edge, every frontier point of a face
  `f` lies on a closed edge of `bdryEdges E f`.
* `core_hasEdge`: in the unit-distance graph of `core A`, every vertex has an edge.
* **`volume_faceCollar_le`**: in a connected plane graph whose edges all have length 1, for a face `f` and `w ≥ 0`,
  the points of `ℝ²` within `w` of a boundary edge of `f` have area at most `2w·sideLen f + πw²`.

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

theorem toC_symm_mem_segment {a b c : ℂ} (h : c ∈ segment ℝ a b) :
    Erdos99.toC.symm c ∈ segment ℝ (Erdos99.toC.symm a) (Erdos99.toC.symm b) := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, by rw [map_add, map_smul, map_sub]⟩

theorem toC_mem_segment {a b c : ℝ²} (h : c ∈ segment ℝ a b) :
    Erdos99.toC c ∈ segment ℝ (Erdos99.toC a) (Erdos99.toC b) := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, by simp⟩

/-- A point `z + ρ·e^{iθ}` with `0 < ρ` lies at distance `ρ` from `z`. -/
theorem norm_polar {ρ θ : ℝ} (hρ : 0 < ρ) : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]

/-- Every point `y ≠ z` of the disc `B(z, r)` lies in the sector `sector z r (-4) 4`. -/
theorem mem_sector_of_ne {z y : ℂ} {r : ℝ} (hy : dist y z < r) (hne : y ≠ z) : y ∈ sector z r (-4) 4 := by
  have hpos : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hθ : Complex.arg (y - z) ∈ Set.Ioo (-4 : ℝ) 4 := by
    constructor
    · linarith [Complex.neg_pi_lt_arg (y - z), Real.pi_lt_four]
    · linarith [Complex.arg_le_pi (y - z), Real.pi_lt_four]
  have h := mem_sector (v := z) hpos (by rw [← dist_eq_norm]; exact hy) hθ
  rwa [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel] at h

/-- **A frontier point of a face lies on a boundary edge of that face**, in a plane graph whose every vertex has an
edge. -/
theorem exists_bdryEdge_of_mem_frontier {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hdeg : ∀ v ∈ V, ∃ u, s(v, u) ∈ E) {z : ℂ}
    (hz : z ∈ frontier f) :
    ∃ e ∈ EstablishedExternalResults.bdryEdges E f, z ∈ EstablishedExternalResults.edgeSeg e := by
  by_contra hcon
  push Not at hcon
  set B := EstablishedExternalResults.bdryEdges E f with hB
  have hfB : f ∈ EstablishedExternalResults.faces V B := EstablishedExternalResults.mem_faces_bdryEdges hP hf
  have hfo : IsOpen f := EstablishedExternalResults.isOpen_face hf
  rw [hfo.frontier_eq] at hz
  obtain ⟨hzc, hzf⟩ := hz
  obtain ⟨x0, -, hfx0⟩ := EstablishedExternalResults.mem_faces_iff.1 hfB
  have hDo : IsOpen (EstablishedExternalResults.drawing V B)ᶜ :=
    (EstablishedExternalResults.isClosed_drawing V B).isOpen_compl
  have hzD : z ∈ EstablishedExternalResults.drawing V B := by
    by_contra hzD
    apply hzf
    rw [hfx0] at hzc ⊢
    exact EstablishedExternalResults.mem_face_of_mem_closure hDo hzc hzD
  have hzV : z ∈ V := by
    rcases hzD with h | h
    · exact h
    · simp only [Set.mem_iUnion] at h
      obtain ⟨e, he, hze⟩ := h
      exact absurd hze (hcon e he)
  -- a punctured disc about `z` misses the drawing of the boundary edges
  set K : Set ℂ := ((V.erase z : Finset ℂ) : Set ℂ) ∪ ⋃ e ∈ B, EstablishedExternalResults.edgeSeg e with hK
  have hKc : IsClosed K :=
    (V.erase z).finite_toSet.isClosed.union
      (B.finite_toSet.isClosed_biUnion fun e _ => EstablishedExternalResults.isClosed_edgeSeg e)
  have hzK : z ∉ K := by
    rintro (h | h)
    · exact Finset.notMem_erase z V h
    · simp only [Set.mem_iUnion] at h
      obtain ⟨e, he, hze⟩ := h
      exact hcon e he hze
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl z hzK
  have hsec : sector z r (-4) 4 ⊆ (EstablishedExternalResults.drawing V B)ᶜ := by
    rintro y ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hρr⟩, -⟩, rfl⟩ hyD
    set y := z + (ρ : ℂ) * Complex.exp (θ * Complex.I) with hy
    have hyz : dist y z = ρ := by
      rw [dist_eq_norm, hy, add_sub_cancel_left, norm_polar hρ0]
    have hyne : y ≠ z := by
      intro h
      rw [h, dist_self] at hyz
      linarith
    have hyK : y ∈ Kᶜ := hball (by rw [Metric.mem_ball, hyz]; exact hρr)
    apply hyK
    rcases hyD with h | h
    · exact Or.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyne, h⟩))
    · exact Or.inr h
  -- the sector lies in `f`
  obtain ⟨y, hyf, hyz⟩ := Metric.mem_closure_iff.1 hzc r hr
  have hyne : y ≠ z := fun h => hzf (h ▸ hyf)
  have hysec : y ∈ sector z r (-4) 4 := mem_sector_of_ne (by rw [dist_comm]; exact hyz) hyne
  have hsecf : sector z r (-4) 4 ⊆ f := by
    have hyf' := hyf
    rw [hfx0] at hyf' ⊢
    rw [connectedComponentIn_eq hyf']
    exact (isPreconnected_sector z r (-4) 4).subset_connectedComponentIn hysec hsec
  -- an edge at `z` enters the sector, so it is a boundary edge through `z`
  obtain ⟨u, hu⟩ := hdeg z hzV
  have hzu : z ≠ u := fun h => hP.not_diag _ hu (Sym2.mk_isDiag_iff.2 h)
  set L := ‖u - z‖ with hL
  have hLpos : 0 < L := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzu))
  set t : ℝ := min (1 / 2) (r / (2 * L)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htL : t * L < r := by
    have h1 : t ≤ r / (2 * L) := min_le_right _ _
    have h2 : t * L ≤ r / (2 * L) * L := mul_le_mul_of_nonneg_right h1 hLpos.le
    have h3 : r / (2 * L) * L = r / 2 := by field_simp
    linarith
  set y' : ℂ := z + t • (u - z) with hy'
  have hy'seg : y' ∈ openSegment ℝ z u := by
    rw [openSegment_eq_image']
    exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hy'sec : y' ∈ sector z r (-4) 4 := by
    apply mem_sector_of_ne
    · rw [hy', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      exact htL
    · intro h
      have h2 : t • (u - z) = 0 := by rw [hy'] at h; linear_combination h
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact ht0.ne' h3
      · exact hzu (sub_eq_zero.1 h3).symm
  have hB' : s(z, u) ∈ B := by
    rw [hB, EstablishedExternalResults.bdryEdges, Finset.mem_filter]
    refine ⟨hu, y', ?_, subset_closure (hsecf hy'sec)⟩
    rw [EstablishedExternalResults.edgeOpenSeg_mk]
    exact hy'seg
  exact hcon _ hB' (by rw [EstablishedExternalResults.edgeSeg_mk]; exact left_mem_segment ℝ z u)

/-- In the unit-distance graph of `core A`, every vertex has an edge. -/
theorem core_hasEdge (A : Finset ℝ²) :
    ∀ v ∈ Erdos99.cVerts (core A), ∃ u, s(v, u) ∈ Erdos99.cUnitEdges (core A) := by
  intro v hv
  have hv' : Erdos99.toC.symm v ∈ core A := Erdos99.mem_cVerts.1 hv
  obtain ⟨hvA, q, hqA, hq⟩ := (mem_core A _).1 hv'
  have hqc : q ∈ core A := (mem_core A q).2 ⟨hqA, _, hvA, by rw [dist_comm]; exact hq⟩
  refine ⟨Erdos99.toC q, (mk_mem_cUnitEdges' _ _ _).2 ⟨hv', by simpa using hqc, ?_⟩⟩
  rw [← Erdos99.dist_toC, LinearIsometryEquiv.apply_symm_apply] at hq
  exact hq

/-- **The collar of a face's boundary edges**: in a connected plane graph whose edges have length 1, the points of `ℝ²`
within `w` of a boundary edge of a face `f` have area at most `2w·sideLen f + πw²`: the boundary edges are steps of the
face's closed walk, of length `sideLen f`. -/
theorem volume_faceCollar_le {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) (hc : numComps V E = 1)
    (hunit : ∀ a b, s(a, b) ∈ E → dist a b = 1) {f : Set ℂ} (hf : f ∈ EstablishedExternalResults.faces V E)
    {w : ℝ} (hw : 0 ≤ w) :
    MeasureTheory.volume {p : ℝ² | ∃ e ∈ EstablishedExternalResults.bdryEdges E f,
        ∃ c ∈ EstablishedExternalResults.edgeSeg e, dist (Erdos99.toC p) c ≤ w} ≤
      ENNReal.ofReal (2 * w * (sideLen V E f : ℝ) + Real.pi * w ^ 2) := by
  set R := {p : ℝ² | ∃ e ∈ EstablishedExternalResults.bdryEdges E f,
        ∃ c ∈ EstablishedExternalResults.edgeSeg e, dist (Erdos99.toC p) c ≤ w} with hR
  by_cases hB : (EstablishedExternalResults.bdryEdges E f).Nonempty
  swap
  · have hR0 : R = ∅ := by
      ext p
      simp only [hR, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨e, he, -⟩
      exact hB ⟨e, he⟩
    rw [hR0, MeasureTheory.measure_empty]
    exact zero_le
  obtain ⟨e0, he0⟩ := hB
  have hE : E.Nonempty := ⟨e0, (Finset.mem_filter.1 he0).1⟩
  -- a dart of `f`
  have hd0 : ∃ d0 ∈ darts V E, leftFace V E d0.1 d0.2 = f := by
    induction e0 using Sym2.ind with
    | mk a b =>
      have he : s(a, b) ∈ E := (Finset.mem_filter.1 he0).1
      rcases (mem_bdryEdges_iff hP he hf).1 he0 with h | h
      · exact ⟨(a, b), (mem_darts hP).2 he, h⟩
      · exact ⟨(b, a), (mem_darts hP).2 (swap_mem_edges he), h⟩
  obtain ⟨d0, hd0, hd0f⟩ := hd0
  set σ := faceSucc V E with hσ
  set m := Function.minimalPeriod σ d0 with hm
  have hmL : m = sideLen V E f := by
    rw [hm, ← card_orbitIn_eq_minimalPeriod hP hd0, card_orbitIn_eq_sideLen hP hc hE hd0, hd0f]
  have hmpos : 0 < m := by
    obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd0
    exact Function.minimalPeriod_pos_of_mem_periodicPts (Function.mk_mem_periodicPts hm0 hm0d)
  set p : ℕ → ℝ² := fun i => Erdos99.toC.symm ((σ^[i] d0).1) with hp
  have hiter : ∀ i, σ^[i] d0 ∈ darts V E := fun i => (faceSucc_mapsTo hP).iterate i hd0
  have hsucc : ∀ i, p (i + 1) = Erdos99.toC.symm ((σ^[i] d0).2) := by
    intro i
    simp only [hp]
    rw [Function.iterate_succ_apply', hσ, faceSucc_fst]
  -- the walk has length `m`
  have hlen : walkLength p m = m := by
    unfold walkLength
    have h1 : ∀ i ∈ Finset.range m, dist (p i) (p (i + 1)) = 1 := by
      intro i _
      rw [hsucc i]
      simp only [hp]
      rw [← Erdos99.dist_toC, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      exact hunit _ _ ((mem_darts hP).1 (hiter i))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  -- every boundary edge is a step of the walk
  have hsub : R ⊆ walkTube p m w := by
    rintro q ⟨e, he, c, hce, hqc⟩
    have heE : e ∈ E := (Finset.mem_filter.1 he).1
    obtain ⟨d, hdD, hdf, hseg⟩ : ∃ d ∈ darts V E, leftFace V E d.1 d.2 = f ∧ c ∈ segment ℝ d.1 d.2 := by
      induction e using Sym2.ind with
      | mk a b =>
        rw [EstablishedExternalResults.edgeSeg_mk] at hce
        rcases (mem_bdryEdges_iff hP heE hf).1 he with h | h
        · exact ⟨(a, b), (mem_darts hP).2 heE, h, hce⟩
        · exact ⟨(b, a), (mem_darts hP).2 (swap_mem_edges heE), h, by rw [segment_symm]; exact hce⟩
    have hdo : d ∈ orbitIn σ (darts V E) d0 := by
      rw [hσ, orbitIn_eq_filter hP hc hE hd0, Finset.mem_filter, hd0f]
      exact ⟨hdD, hdf⟩
    obtain ⟨n, hn⟩ := (mem_orbitIn.1 hdo).2
    refine ⟨n % m, Nat.mod_lt _ hmpos, Erdos99.toC.symm c, ?_, ?_⟩
    · have hk : σ^[n % m] d0 = d := by rw [hm, Function.iterate_mod_minimalPeriod_eq]; exact hn
      rw [hsucc]
      simp only [hp]
      rw [hk]
      exact toC_symm_mem_segment hseg
    · rw [← Erdos99.dist_toC, LinearIsometryEquiv.apply_symm_apply]
      exact hqc
  calc MeasureTheory.volume R ≤ MeasureTheory.volume (walkTube p m w) := MeasureTheory.measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * w * walkLength p m + Real.pi * w ^ 2) := volume_walkTube_le p hw m
    _ = ENNReal.ofReal (2 * w * (sideLen V E f : ℝ) + Real.pi * w ^ 2) := by rw [hlen, hmL]

end Erdos99Lean
