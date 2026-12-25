module

public import Erdos99Lean.OuterDisc
public import Erdos99Lean.Separation

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: `WALLS2:Z3` for every face (the case `F = O`), corollary (a) clause 3

Workspace file `data/erdos-99/lean/Erdos99Lean/Z3.lean` (stage 3, seventh push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

* **Referee sk41** (review of push 6, `data/erdos-99/scratch/g3/review/lean-walk/sk41_frontier.lean`,
  2026-12-04) wrote and compiled `frontier_face_subset_drawing`, `frontier_dart` and `core_hdeg`; they
  are copied here unchanged in substance (namespace `Erdos99Lean`), and the strict form of
  `KCOUNT:K′` (a) follows its `R_K'a`.
* From the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
  Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
  `data/erdos-99/lean/vendor/factory/`: `EstablishedExternalResults.faces`, `drawing`, `edgeSeg`,
  `edgeSeg_mk`, `wc`, `isOpen_face`, `mem_faces_iff`, `IsPlaneGraph.mem_V`,
  `Erdos99.cUnitEdges_isPlaneGraph`, `Erdos99.mem_cVerts`. None is stated with `Core01`'s redefined
  `Erdos99.IsOptimal`, `numOptimalClasses` or `EHypR`, and none is a trap declaration (T53).

## Setting and words

`A` is a pinned finite set (`IsPinned`, implied by normal form) with minimum distance at least 1 and
no unit triangle; `C = core A`, `T = diamPoints A`, `u = |unitEdges A|`, `ρ₀ = √(2u + 1/4)`; `G` is
the unit graph on `C`, drawn in `ℂ` through `Erdos99.toC`; `O = outerFace (core A)`. A dart `d` of
`G` has its left face `uLeft (core A) d` and its walk `walkOf (core A) d` (push 6). `coreDrawingR A`,
`IsFirstHit` and the open discs `Metric.ball z ρ` are push 4's.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z3`, the case `F = O` (`IsPinned.separation_law_outer`), so with push 4's bounded case
  **every face holding `z₁`** (`IsPinned.separation_law_face`, which keeps push 4's face-polygon
  hypothesis for a bounded face in the pinned class; `IsNormalForm.separation_law_face` needs none),
  the bound from either end with no face and no first point named
  (`IsPinned.separation_bound_any`, `IsNormalForm.separation_bound_any`), and `ρ < 2√|C|`
  (`IsNormalForm.separation_lt`).
* Corollary (a), third clause: two `ρ`-discs of the outer face separated by core
  (`IsPinned.two_outer_discs_lt`, `IsNormalForm.two_outer_discs_lt`), and all three clauses in one
  statement (`IsNormalForm.two_discs_lt`).
* `KCOUNT:K′` (a) in the row's strict form `Δ < 2√u` (`IsPinned.outer_vertex_bound_lt`, normal-form
  and lex-minimal versions) and `WALLS2:Z2′` (i) with `ρ₀ < 2√|C|` (`IsPinned.depth_bound_outer_lt`).
* Corollary (b), the hull form, is in `Z3Hull.lean`.

## Theorems, in plain words

Referee sk41's frontier lemma:
* `frontier_face_subset_drawing`: every frontier point of a face lies on the drawing.
* `frontier_dart`: in a plane graph in which every vertex has a neighbour, every frontier point of
  any face `f` lies on a dart with `f` on its left.
* `core_hdeg`: every vertex of `G` has a neighbour.
The first point:
* `IsFirstHit.exists_dart`: if `z₁` lies in a face `F` (bounded or outer), the first point of
  `[z₁, z₂]` on the drawing lies on a dart of `G` with `F` on its left.
* `le_dist_diamPoints_of_mem_segment`: the stadium and T0: a point of `[z₁, z₂]` is at distance at
  least `ρ` from every diametral point when both `ρ`-discs lie in `conv A`.
`WALLS2:Z3`:
* `IsPinned.separation_law_outer`, `IsNormalForm.separation_law_outer`: the case `F = O`: the dart
  has `O` on its left and its walk has `len W ≥ 2ρ`, `B(y, ρ) ∩ T = ∅`, `E_ρ(y) ≥ ρ²/2 - 1/8`,
  `|C ∩ B(y, ρ + 1)| ≥ ρ²/4 + 31/16`, `ρ² ≤ 4|C| - 31/4`.
* `IsPinned.separation_law_face`, `IsNormalForm.separation_law_face`: the same conclusions for every
  face `F` holding `z₁`, bounded or outer.
* `IsPinned.separation_bound_any`, `IsNormalForm.separation_bound_any`: the bound from either end:
  one of the two discs misses the drawing and the segment meets it.
* `IsPinned.separation_bound_outer`: the bound when `z₁` lies in `O` (no disc need miss the drawing).
* `core_nonempty_of_mem_coreDrawingR`, `lt_two_sqrt_of_bound`: from `ρ² ≤ 4|C| - 31/4` to
  `ρ < 2√|C|`.
* `IsNormalForm.separation_lt`: `ρ < 2√|C|` for every `ρ`.
Corollary (a):
* `IsPinned.two_outer_discs_lt`, `IsNormalForm.two_outer_discs_lt`: clause 3.
* `IsNormalForm.two_discs_lt`: clauses 1, 2 and 3 at once: two `ρ`-discs in `conv A`, each in a face
  of `G`, separated by core (or in different faces), force `ρ < 2√|C|`.
`KCOUNT:K′` (a) and `WALLS2:Z2′` (i), the rows' forms:
* `card_unitEdges_le_choose`: `u ≤ |C|(|C| + 1)/2`.
* `rho0_lt_of_two_le`: `ρ₀ < 2√|C|` when `|C| ≥ 2`.
* `two_le_card_core_of_dart`: a dart of `G` makes `|C| ≥ 2`.
* `IsPinned.depth_bound_outer_lt`, `IsNormalForm.depth_bound_outer_lt`: `Z2′` (i) with
  `ρ₀ < 2√|C|`.
* `IsPinned.outer_vertex_bound_lt`, `IsNormalForm.outer_vertex_bound_lt`,
  `IsLexMinimalOptimum.outer_vertex_bound_lt`: `K′` (a), `Δ < 2√u`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Referee sk41's frontier lemma (copied from `scratch/g3/review/lean-walk/sk41_frontier.lean`) -/

/-- Every frontier point of a face lies in the drawing (referee sk41). -/
theorem frontier_face_subset_drawing {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) {y : ℂ} (hy : y ∈ frontier f) :
    y ∈ EstablishedExternalResults.drawing V E := by
  by_contra hyd
  have hfo := EstablishedExternalResults.isOpen_face hf
  have hgf : connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y ∈
      EstablishedExternalResults.faces V E :=
    EstablishedExternalResults.mem_faces_iff.2 ⟨y, hyd, rfl⟩
  have hgo := EstablishedExternalResults.isOpen_face hgf
  have hyg : y ∈ connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y :=
    mem_connectedComponentIn hyd
  obtain ⟨w, hwg, hwf⟩ := (mem_closure_iff.1 (frontier_subset_closure hy)) _ hgo hyg
  have hgfeq := face_eq_of_mem hgf hf hwg hwf
  rw [hfo.frontier_eq] at hy
  exact hy.2 (hgfeq ▸ hyg)

/-- **The frontier lemma (referee sk41).** In a plane graph in which every vertex has a neighbour,
every point `y` of the frontier of a face `f` lies on the closed segment of a dart whose left face
is `f`. -/
theorem frontier_dart {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) (hdeg : ∀ v ∈ V, (nbrs V E v).Nonempty)
    {f : Set ℂ} (hf : f ∈ EstablishedExternalResults.faces V E) {y : ℂ} (hy : y ∈ frontier f) :
    ∃ d ∈ darts V E, y ∈ segment ℝ d.1 d.2 ∧ leftFace V E d.1 d.2 = f := by
  have hyD := frontier_face_subset_drawing hf hy
  have hcl : y ∈ closure f := frontier_subset_closure hy
  have hfo := EstablishedExternalResults.isOpen_face hf
  by_cases hyV : y ∈ V
  · obtain ⟨r, hr, hrV, hloc⟩ := exists_local_radius hP hyV
    obtain ⟨w, hwf, hwd⟩ := Metric.mem_closure_iff.1 hcl r hr
    have hwD : w ∉ EstablishedExternalResults.drawing V E := face_subset_compl' hf hwf
    have hwy : w ≠ y := by
      rintro rfl
      exact hwD hyD
    have hwB : w ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_comm]
      exact hwd
    obtain ⟨u, hu, hwu⟩ := exists_leftFace_of_near hP hyV (hdeg y hyV) hr hrV hloc hwB hwy hwD
    have huE : s(u, y) ∈ E := swap_mem_edges (mem_nbrs.1 hu).2
    exact ⟨(u, y), (mem_darts hP).2 huE, right_mem_segment ℝ _ _,
      face_eq_of_mem (leftFace_mem_faces hP huE) hf hwu hwf⟩
  · have hyE : ∃ e ∈ E, y ∈ EstablishedExternalResults.edgeSeg e := by
      unfold EstablishedExternalResults.drawing at hyD
      rcases hyD with h | h
      · exact absurd (Finset.mem_coe.1 h) hyV
      · rw [Set.mem_iUnion₂] at h
        obtain ⟨e, he, hye⟩ := h
        exact ⟨e, he, hye⟩
    obtain ⟨e, he, hye⟩ := hyE
    induction e using Sym2.ind with
    | _ a b =>
    rw [EstablishedExternalResults.edgeSeg_mk] at hye
    have haV : a ∈ V := hP.mem_V _ he a (Sym2.mem_mk_left _ _)
    have hbV : b ∈ V := hP.mem_V _ he b (Sym2.mem_mk_right _ _)
    have hab : a ≠ b := ne_of_mem_edges hP he
    have hya : a ≠ y := fun h => hyV (h ▸ haV)
    have hyb : b ≠ y := fun h => hyV (h ▸ hbV)
    have hyo : y ∈ openSegment ℝ a b := mem_openSegment_of_ne_left_right hya hyb hye
    obtain ⟨ρ1, hρ1, hL1⟩ := leftFace_local hP he hyo
    obtain ⟨ρ2, hρ2, hL2⟩ := leftFace_local_swap hP he hyo
    have hρ0 : 0 < min ρ1 ρ2 := lt_min hρ1 hρ2
    have hρ1' := min_le_left ρ1 ρ2
    have hρ2' := min_le_right ρ1 ρ2
    obtain ⟨w, hwf, hwd⟩ := Metric.mem_closure_iff.1 hcl (min ρ1 ρ2 / 2) (by linarith)
    obtain ⟨δ, hδ, hδf⟩ := Metric.isOpen_iff.1 hfo w hwf
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hnorm : 0 < ‖b - a‖ := norm_pos_iff.2 hba
    have hm0 : 0 < min δ (min ρ1 ρ2 / 4) := lt_min hδ (by linarith)
    have hmδ := min_le_left δ (min ρ1 ρ2 / 4)
    have hmρ := min_le_right δ (min ρ1 ρ2 / 4)
    have hεeq : min δ (min ρ1 ρ2 / 4) / (2 * ‖b - a‖) * ‖b - a‖ = min δ (min ρ1 ρ2 / 4) / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm.ne']
    obtain ⟨ε, hε0, hεn⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * ‖b - a‖ = min δ (min ρ1 ρ2 / 4) / 2 :=
      ⟨_, div_pos hm0 (by positivity), hεeq⟩
    have hww' : dist (w + (ε : ℂ) * Complex.I * (b - a)) w = ε * ‖b - a‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have hw'f : w + (ε : ℂ) * Complex.I * (b - a) ∈ f := by
      apply hδf
      rw [Metric.mem_ball, hww', hεn]
      linarith
    have hwy : dist w y < min ρ1 ρ2 / 2 := by
      rw [dist_comm]
      exact hwd
    have hw'1 : w + (ε : ℂ) * Complex.I * (b - a) ∈ Metric.ball y ρ1 := by
      rw [Metric.mem_ball]
      have := dist_triangle (w + (ε : ℂ) * Complex.I * (b - a)) w y
      rw [hww', hεn] at this
      linarith
    have hw2 : w ∈ Metric.ball y ρ2 := by
      rw [Metric.mem_ball]
      linarith
    have hwc : (EstablishedExternalResults.wc a b (w + (ε : ℂ) * Complex.I * (b - a))).im =
        (EstablishedExternalResults.wc a b w).im + ε := by
      have h1 : EstablishedExternalResults.wc a b (w + (ε : ℂ) * Complex.I * (b - a)) =
          EstablishedExternalResults.wc a b w + (ε : ℂ) * Complex.I := by
        unfold EstablishedExternalResults.wc
        field_simp
        ring
      rw [h1, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    rcases lt_or_ge (EstablishedExternalResults.wc a b w).im 0 with hneg | hnn
    · have hwL := hL2 w hw2 hneg
      have hbaE : s(b, a) ∈ E := swap_mem_edges he
      refine ⟨(b, a), (mem_darts hP).2 hbaE, ?_,
        face_eq_of_mem (leftFace_mem_faces hP hbaE) hf hwL hwf⟩
      rw [segment_symm]
      exact hye
    · have hw'L := hL1 _ hw'1 (by rw [hwc]; linarith)
      exact ⟨(a, b), (mem_darts hP).2 he, hye,
        face_eq_of_mem (leftFace_mem_faces hP he) hf hw'L hw'f⟩

/-- Every vertex of `G` (the unit graph on the core) has a neighbour (referee sk41). -/
theorem core_hdeg {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ∀ v ∈ Erdos99.cVerts (core A),
      (nbrs (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) v).Nonempty := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  intro v hv
  have hv' : Erdos99.toC.symm v ∈ core A := Erdos99.mem_cVerts.1 hv
  obtain ⟨hvA, q, hqA, hvq⟩ := (mem_core A _).1 hv'
  have hqC : q ∈ core A := (mem_core A q).2 ⟨hqA, _, hvA, by rw [dist_comm]; exact hvq⟩
  have hE : s(Erdos99.toC (Erdos99.toC.symm v), Erdos99.toC q) ∈ Erdos99.cUnitEdges (core A) :=
    (mk_mem_cUnitEdges _ _ _).2 ⟨hv', hqC, hvq⟩
  rw [LinearIsometryEquiv.apply_symm_apply] at hE
  exact ⟨_, mem_nbrs_of_mem hPC hE⟩

/- ### The first point, its dart, and its distance to `T` -/

/-- **The first point of a segment on the drawing lies on a dart with the face of the start on its
left:** if `z₁` lies in a face `F` (bounded or outer) and `y` is the first point of `[z₁, z₂]` on the
drawing, then `y` lies on a dart `d` of `G` whose left face is `F`. -/
theorem IsFirstHit.exists_dart {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {z₁ z₂ y : ℝ²} (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hz₁ : Erdos99.toC z₁ ∈ F) :
    ∃ d ∈ uDarts (core A), uLeft (core A) d = F ∧ Erdos99.toC y ∈ segment ℝ d.1 d.2 := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  obtain ⟨d, hd, hyd, hL⟩ := frontier_dart hPC (core_hdeg hsep) hF (hy.mem_frontier hF hz₁)
  exact ⟨d, hd, hL, hyd⟩

/-- **The stadium and T0:** a point `y` of `[z₁, z₂]`, where the open discs `B(z₁, ρ)` and `B(z₂, ρ)`
lie in `conv A`, is at distance at least `ρ` from every diametral point. -/
theorem le_dist_diamPoints_of_mem_segment {A : Finset ℝ²} {ρ : ℝ} {z₁ z₂ y : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²)) (hy : y ∈ segment ℝ z₁ z₂) :
    ∀ t ∈ diamPoints A, ρ ≤ dist y t := by
  have hball : Metric.ball y ρ ⊆ interior (convexHull ℝ (A : Set ℝ²)) :=
    interior_maximal (ball_subset_of_mem_segment (convex_convexHull ℝ _) hB₁ hB₂ hy)
      Metric.isOpen_ball
  intro t ht
  by_contra hlt
  apply diamPoint_not_mem_interior_convexHull A ht
  apply hball
  rw [Metric.mem_ball, dist_comm]
  exact not_le.1 hlt

/- ### `WALLS2:Z3`, the case `F = O` -/

/-- **`WALLS2:Z3` when `z₁` lies in the outer face of `G`.** Let `ρ > 1/2`, let the open discs
`B(z₁, ρ)` and `B(z₂, ρ)` lie in `conv A`, let `z₁` lie in the outer face `O` of `G`, and let `y` be
the first point of `[z₁, z₂]` on the drawing. Then `y` lies on a dart `d` of `G` with `O` on its
left whose walk `W` (the outer walk of `y`'s component) has `len W ≥ 2ρ`, `B(y, ρ)` holds no
diametral point, `E_ρ(y) ≥ ρ²/2 - 1/8`, `|C ∩ B(y, ρ + 1)| ≥ ρ²/4 + 31/16`, and
`ρ² ≤ 4|C| - 31/4`. (The prose also assumes that both discs miss `G`; this proof uses neither.) -/
theorem IsPinned.separation_law_outer {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hz₁ : Erdos99.toC z₁ ∈ outerFace (core A))
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    (∃ d ∈ uDarts (core A), uLeft (core A) d = outerFace (core A) ∧
        Erdos99.toC y ∈ segment ℝ d.1 d.2 ∧ 2 * ρ ≤ ((walkOf (core A) d).card : ℝ)) ∧
      (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hOf : outerFace (core A) ∈ coreFaces A := (outerFace_spec (core A) hsC).1
  obtain ⟨d, hd, hL, hyd⟩ := hy.exists_dart hsep hOf hz₁
  have ha := le_dist_diamPoints_of_mem_segment hB₁ hB₂ hy.1
  obtain ⟨t, ht, hlen⟩ := hA.outer_walk_long hsep hd hL
  have h1 := hlen _ hyd
  rw [LinearIsometryEquiv.dist_map] at h1
  have hlen' : 2 * ρ ≤ ((walkOf (core A) d).card : ℝ) := by linarith [ha t ht]
  obtain ⟨h2, h3⟩ := hA.disc_law_walk hsep htf hd hyd ρ hρ ha hlen'
  have hC : ((coreDisc A y (ρ + 1)).card : ℝ) ≤ ((core A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨⟨d, hd, hL, hyd, hlen'⟩, ha, h2, h3, by linarith⟩

theorem IsNormalForm.separation_law_outer {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hz₁ : Erdos99.toC z₁ ∈ outerFace (core A))
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    (∃ d ∈ uDarts (core A), uLeft (core A) d = outerFace (core A) ∧
        Erdos99.toC y ∈ segment ℝ d.1 d.2 ∧ 2 * ρ ≤ ((walkOf (core A) d).card : ℝ)) ∧
      (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 :=
  hA.isPinned.separation_law_outer hsep htf ρ hρ hB₁ hB₂ hz₁ hy

/- ### `WALLS2:Z3` for every face holding `z₁` -/

/-- **`WALLS2:Z3` for every face holding `z₁` (pinned).** Let `ρ > 1/2`, let the open discs `B(z₁, ρ)`
and `B(z₂, ρ)` lie in `conv A`, let `B(z₁, ρ)` miss the drawing of `G`, let `z₁` lie in the face `F`
of `G` (bounded or outer), and let `y` be the first point of `[z₁, z₂]` on the drawing. **If `F` is
bounded, this pinned form asks for a face polygon of `F`** (`hpoly`; every set in normal form has one,
`IsNormalForm.separation_law_face`); the outer face needs none. Then `y` lies on the frontier of
`F` and on a dart of `G` with `F` on its left, `B(y, ρ)` holds no diametral point,
`E_ρ(y) ≥ ρ²/2 - 1/8`, `|C ∩ B(y, ρ + 1)| ≥ ρ²/4 + 31/16`, and `ρ² ≤ 4|C| - 31/4`. -/
theorem IsPinned.separation_law_face {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hpoly : Bornology.IsBounded F → ∃ P : Finset ℂ, IsFacePolygon A F P)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    Erdos99.toC y ∈ frontier F ∧
      (∃ d ∈ uDarts (core A), uLeft (core A) d = F ∧ Erdos99.toC y ∈ segment ℝ d.1 d.2) ∧
      (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hfr := hy.mem_frontier hF hz₁
  have hdart := hy.exists_dart hsep hF hz₁
  by_cases hb : Bornology.IsBounded F
  · obtain ⟨P, hP⟩ := hpoly hb
    obtain ⟨-, -, h3, h4, h5, h6⟩ :=
      hA.separation_law hsep htf hF hb hP ρ hρ hB₁ hB₂ hG₁ hz₁ hy
    exact ⟨hfr, hdart, h3, h4, h5, h6⟩
  · have hFO : F = outerFace (core A) := eq_outerFace (core A) hsC hF hb
    rw [hFO] at hz₁
    obtain ⟨-, h3, h4, h5, h6⟩ := hA.separation_law_outer hsep htf ρ hρ hB₁ hB₂ hz₁ hy
    exact ⟨hfr, hdart, h3, h4, h5, h6⟩

/-- **`WALLS2:Z3` for every face holding `z₁`, for every set in normal form** (no face hypothesis). -/
theorem IsNormalForm.separation_law_face {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    Erdos99.toC y ∈ frontier F ∧
      (∃ d ∈ uDarts (core A), uLeft (core A) d = F ∧ Erdos99.toC y ∈ segment ℝ d.1 d.2) ∧
      (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 :=
  hA.isPinned.separation_law_face hsep htf hF (fun hb => hA.exists_facePolygon hsep hF hb) ρ hρ
    hB₁ hB₂ hG₁ hz₁ hy

/- ### The bound with no face and no first point named, from either end -/

/-- **`WALLS2:Z3`, the bound, from either end (pinned, every bounded face with a face polygon).**
If the open discs `B(z₁, ρ)`, `B(z₂, ρ)` (`ρ > 1/2`) lie in `conv A`, one of them misses the drawing,
and `[z₁, z₂]` meets the drawing, then `ρ² ≤ 4|C| - 31/4`. -/
theorem IsPinned.separation_bound_any {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hpoly : ∀ F ∈ coreFaces A, Bornology.IsBounded F → ∃ P : Finset ℂ, IsFacePolygon A F P)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty)
    (hend : (∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) ∨
      (∀ x ∈ Metric.ball z₂ ρ, x ∉ coreDrawingR A)) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hρ0 : 0 < ρ := by linarith
  rcases hend with hG | hG
  · obtain ⟨F, hF, hz⟩ := exists_mem_coreFace (hG z₁ (Metric.mem_ball_self hρ0))
    obtain ⟨y, hy⟩ := exists_isFirstHit (isClosed_coreDrawingR A) hmeet
    exact (hA.separation_law_face hsep htf hF (hpoly F hF) ρ hρ hB₁ hB₂ hG hz hy).2.2.2.2.2
  · obtain ⟨F, hF, hz⟩ := exists_mem_coreFace (hG z₂ (Metric.mem_ball_self hρ0))
    rw [segment_symm] at hmeet
    obtain ⟨y, hy⟩ := exists_isFirstHit (isClosed_coreDrawingR A) hmeet
    exact (hA.separation_law_face hsep htf hF (hpoly F hF) ρ hρ hB₂ hB₁ hG hz hy).2.2.2.2.2

/-- **`WALLS2:Z3`, the bound, for every set in normal form:** two open discs of radius `ρ > 1/2` in
`conv A`, one of them missing the drawing, whose centres' segment meets the drawing, force
`ρ² ≤ 4|C| - 31/4`. No face is named: the face holding the free centre may be bounded or outer. -/
theorem IsNormalForm.separation_bound_any {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty)
    (hend : (∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) ∨
      (∀ x ∈ Metric.ball z₂ ρ, x ∉ coreDrawingR A)) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 :=
  hA.isPinned.separation_bound_any hsep htf (fun _ hF hb => hA.exists_facePolygon hsep hF hb) ρ hρ
    hB₁ hB₂ hmeet hend

/-- **`WALLS2:Z3` for the outer face, the bound** (pinned; no face polygon needed): if `z₁` lies in
the outer face of `G`, both open discs of radius `ρ > 1/2` lie in `conv A`, and `[z₁, z₂]` meets the
drawing, then `ρ² ≤ 4|C| - 31/4`. -/
theorem IsPinned.separation_bound_outer {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hz₁ : Erdos99.toC z₁ ∈ outerFace (core A))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  obtain ⟨y, hy⟩ := exists_isFirstHit (isClosed_coreDrawingR A) hmeet
  exact (hA.separation_law_outer hsep htf ρ hρ hB₁ hB₂ hz₁ hy).2.2.2.2

/- ### From `ρ² ≤ 4|C| - 31/4` to `ρ < 2√|C|` -/

/-- A point of the drawing makes the core non-empty. -/
theorem core_nonempty_of_mem_coreDrawingR {A : Finset ℝ²} {x : ℝ²} (hx : x ∈ coreDrawingR A) :
    (core A).Nonempty := by
  rcases (mem_coreDrawingR A x).1 hx with h | ⟨p, hp, -⟩
  · exact ⟨x, h⟩
  · exact ⟨p, hp⟩

/-- `ρ ≤ 1/2` or `ρ² ≤ 4|C| - 31/4`, with a non-empty core, give `ρ < 2√|C|`. -/
theorem lt_two_sqrt_of_bound {A : Finset ℝ²} (hC : (core A).Nonempty) (ρ : ℝ)
    (h : 1 / 2 < ρ → ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hC1 : (1 : ℝ) ≤ ((core A).card : ℝ) := by exact_mod_cast Finset.card_pos.2 hC
  have hs1 : 1 ≤ Real.sqrt ((core A).card : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hC1
  rcases le_or_gt ρ (1 / 2) with hρ | hρ
  · linarith
  · have hb := h hρ
    have hkey : (ρ / 2) ^ 2 < ((core A).card : ℝ) := by nlinarith
    have hsq : Real.sqrt ((ρ / 2) ^ 2) < Real.sqrt ((core A).card : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) hkey
    rw [Real.sqrt_sq (by linarith)] at hsq
    linarith

/-- **`WALLS2:Z3` in the registry's words, for every set in normal form:** two open `ρ`-discs in
`conv A`, one of them missing `G`, separated by core (their centres' segment meets `G`), force
`ρ < 2√|C|` (for every `ρ`). -/
theorem IsNormalForm.separation_lt {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) {z₁ z₂ : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty)
    (hend : (∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) ∨
      (∀ x ∈ Metric.ball z₂ ρ, x ∉ coreDrawingR A)) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨x, hxs, hx⟩ := hmeet
  exact lt_two_sqrt_of_bound (core_nonempty_of_mem_coreDrawingR hx) ρ
    (fun hρ => hA.separation_bound_any hsep htf ρ hρ hB₁ hB₂ ⟨x, hxs, hx⟩ hend)

/- ### Corollary (a), third clause: two discs of the outer face -/

/-- **`WALLS2:Z3` corollary (a), third clause (pinned): two `ρ`-discs of the outer face separated by
core.** If the open discs `B(z₁, ρ)` and `B(z₂, ρ)` lie in `conv A` and in the outer face `O` of `G`
(so they miss `G`), and `[z₁, z₂]` meets `G`, then `ρ < 2√|C|` (for every `ρ`). The proof uses only
that `z₁` lies in `O` (the hypothesis on the second disc's face is the registry's, kept, unused). -/
theorem IsPinned.two_outer_discs_lt {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) {z₁ z₂ : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ outerFace (core A))
    (_hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ outerFace (core A))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨x, hxs, hx⟩ := hmeet
  refine lt_two_sqrt_of_bound (core_nonempty_of_mem_coreDrawingR hx) ρ fun hρ => ?_
  exact hA.separation_bound_outer hsep htf ρ hρ hB₁ hB₂
    (hd₁ z₁ (Metric.mem_ball_self (by linarith))) ⟨x, hxs, hx⟩

theorem IsNormalForm.two_outer_discs_lt {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) {z₁ z₂ : ℝ²}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ outerFace (core A))
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ outerFace (core A))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) :=
  hA.isPinned.two_outer_discs_lt hsep htf ρ hB₁ hB₂ hd₁ hd₂ hmeet

/-- **`WALLS2:Z3` corollary (a), all three clauses at once (normal form):** two open `ρ`-discs
(`ρ > 0`) in `conv A`, each lying in a face of `G` (bounded or outer), whose centres are separated by
core (the segment meets `G`; for instance, the two faces differ), force `ρ < 2√|C|`. -/
theorem IsNormalForm.two_discs_lt {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 0 < ρ) {z₁ z₂ : ℝ²} {F₁ F₂ : Set ℂ} (hF₁ : F₁ ∈ coreFaces A)
    (hF₂ : F₂ ∈ coreFaces A)
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set ℝ²))
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F₁)
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ F₂)
    (hsepd : F₁ ≠ F₂ ∨ (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty := by
    rcases hsepd with hne | h
    · by_contra hno
      have hsub := subset_coreFace hF₁ (convex_segment z₁ z₂).isPreconnected
        (fun w hw hwD => hno ⟨w, hw, hwD⟩) (left_mem_segment ℝ z₁ z₂)
        (hd₁ z₁ (Metric.mem_ball_self hρ))
      exact hne (coreFace_eq hF₁ hF₂ (hsub z₂ (right_mem_segment ℝ z₁ z₂))
        (hd₂ z₂ (Metric.mem_ball_self hρ)))
    · exact h
  exact hA.separation_lt hsep htf ρ hB₁ hB₂ hmeet
    (Or.inl fun x hx => not_mem_coreDrawingR_of_mem_face hF₁ (hd₁ x hx))

/- ### `KCOUNT:K′` (a) in its strict form and `WALLS2:Z2′`'s `ρ₀ < 2√|C|` -/

/-- `u ≤ |C|(|C| + 1)/2`: every unit pair of `A` is an unordered pair of core points. -/
theorem card_unitEdges_le_choose (A : Finset ℝ²) :
    (unitEdges A).card ≤ Nat.choose ((core A).card + 1) 2 := by
  rw [← Finset.card_sym2]
  apply Finset.card_le_card
  intro e he
  obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e he
  rw [Finset.mem_sym2_iff]
  intro x hx
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact (mem_core A x).2 ⟨hp, q, hq, hpq⟩
  · exact (mem_core A x).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩

/-- **`ρ₀ = √(2u + 1/4) < 2√|C|` as soon as `|C| ≥ 2`** (push 4's `rho0_lt` asks `|C| ≥ 3`; at
`|C| = 2` there are at most three unit pairs). -/
theorem rho0_lt_of_two_le {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hC : 2 ≤ (core A).card) :
    Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) := by
  rcases (show 3 ≤ (core A).card ∨ (core A).card = 2 by omega) with h3 | h2
  · exact rho0_lt hsep htf h3
  · have hu := card_unitEdges_le_choose A
    rw [h2] at hu
    have hu3 : ((unitEdges A).card : ℝ) ≤ 3 := by
      have hc : Nat.choose (2 + 1) 2 = 3 := by decide
      rw [hc] at hu
      exact_mod_cast hu
    have hC2 : ((core A).card : ℝ) = 2 := by exact_mod_cast h2
    rw [hC2]
    have e : (2 * Real.sqrt 2) ^ 2 = (8 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    calc Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)
        < Real.sqrt ((2 * Real.sqrt 2) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by rw [e]; linarith)
      _ = 2 * Real.sqrt 2 := Real.sqrt_sq (by positivity)

/-- The two ends of a dart of `G` are two different core points, so `|C| ≥ 2`. -/
theorem two_le_card_core_of_dart {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) : 2 ≤ (core A).card := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have he := (mem_darts hPC).1 hd
  obtain ⟨h1C, h2C, h12⟩ := (mk_mem_cUnitEdges' (core A) d.1 d.2).1 he
  have hne : Erdos99.toC.symm d.1 ≠ Erdos99.toC.symm d.2 := by
    intro h
    have h' := congrArg Erdos99.toC h
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at h'
    rw [h', dist_self] at h12
    exact zero_ne_one h12
  have h1 := Finset.one_lt_card.2 ⟨_, h1C, _, h2C, hne⟩
  omega

/-- **`WALLS2:Z2′` (i) in the row's words:** every point `y` of an edge of `G` with the outer face of
`G` on one side lies within `ρ₀ = √(2u + 1/4)` of `T`, and `ρ₀ < 2√|C|`. -/
theorem IsPinned.depth_bound_outer_lt {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A))
    {y : ℝ²} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2) :
    Metric.infDist y (diamPoints A : Set ℝ²) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ∧
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) :=
  ⟨hA.depth_bound_outer hsep htf hd hO hy,
    rho0_lt_of_two_le hsep htf (two_le_card_core_of_dart hsep hd)⟩

theorem IsNormalForm.depth_bound_outer_lt {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A))
    {y : ℝ²} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2) :
    Metric.infDist y (diamPoints A : Set ℝ²) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ∧
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) :=
  hA.isPinned.depth_bound_outer_lt hsep htf hd hO hy

/-- **`KCOUNT:K′` (a) in the row's strict form:** both ends of a dart of `G` with the outer face of
`G` on its left (every vertex of an outer walk) lie at distance `< 2√u` from `T`
(`√(2u + 1/4) < 2√u` for `u ≥ 1`; referee sk41's `R_K'a` is the model). -/
theorem IsPinned.outer_vertex_bound_lt {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set ℝ²) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set ℝ²) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have he := (mem_darts hPC).1 hd
  obtain ⟨h1C, h2C, h12⟩ := (mk_mem_cUnitEdges' (core A) d.1 d.2).1 he
  have hU : s(Erdos99.toC.symm d.1, Erdos99.toC.symm d.2) ∈ unitEdges A := by
    rw [mk_mem_unitEdges]
    refine ⟨hCA h1C, hCA h2C, ?_⟩
    rw [dist_toC_symm, LinearIsometryEquiv.apply_symm_apply]
    exact h12
  have hu1 : (1 : ℝ) ≤ ((unitEdges A).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨_, hU⟩
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ ((unitEdges A).card : ℝ) by positivity)
  have hs0 : 0 < Real.sqrt ((unitEdges A).card : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hlt : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      2 * Real.sqrt ((unitEdges A).card : ℝ) := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hy1 : Erdos99.toC (Erdos99.toC.symm d.1) ∈ segment ℝ d.1 d.2 := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact left_mem_segment ℝ d.1 d.2
  have hy2 : Erdos99.toC (Erdos99.toC.symm d.2) ∈ segment ℝ d.1 d.2 := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact right_mem_segment ℝ d.1 d.2
  exact ⟨(hA.depth_bound_outer hsep htf hd hO hy1).trans_lt hlt,
    (hA.depth_bound_outer hsep htf hd hO hy2).trans_lt hlt⟩

theorem IsNormalForm.outer_vertex_bound_lt {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set ℝ²) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set ℝ²) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) :=
  hA.isPinned.outer_vertex_bound_lt hsep htf hd hO

/-- `KCOUNT:K′` (a), strict, in the row's class (lex-minimal optima). -/
theorem IsLexMinimalOptimum.outer_vertex_bound_lt {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) {d : ℂ × ℂ} (hd : d ∈ uDarts (core A))
    (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set ℝ²) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set ℝ²) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) :=
  h.isPinned.outer_vertex_bound_lt h.isMinimalOptimum.isOptimal.sep
    h.isMinimalOptimum.triangleFree hd hO

end Erdos99Lean
