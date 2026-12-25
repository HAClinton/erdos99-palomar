module

public import E99Hoop.LargeCell.Base
public import E99Hoop.LargeCell.PhaseDefs

@[expose] public section

/-!
# E99Hoop, Section 1: the rhombi fill the disk (Lean push HLARGE, piece PHASE)

* `ph_support`: when the sides of F are short, F reaches the height `(1 - ε)R` in every direction (the two sides at a highest corner have
  nearly the direction of the circle there), so the disk of radius `(1 - ε)R` lies in the hull of the core (`ph_disk_hull`).
* `ph_cover`: every point of the interior of the hull lies in the closed polygon of a cell (points of the drawing: on a side of a cell).
* `ph_fill`: so the areas of the rhombi near a disk add up to nearly its area at least: the exceptional cells, all with `o(R)` sides and
  with `O(R)` sides together, have area `o(R²)`. `ph_total_le`: all rhombi together have at most nearly the area of the disk of radius R.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre polySucc isSide_polySucc)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

/- ### The cells cover the hull -/

section
variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n)
include h hn

/-- A point of an edge of G' lies in the closed polygon of a cell. -/
theorem ph_edge_cover {a b : ℝ²} (he : s(Erdos99.toC a, Erdos99.toC b) ∈ Erdos99Lean.primeEdges A) {y : ℝ²} (hy : y ∈ segment ℝ a b) :
    ∃ X ∈ cells A, y ∈ convexHull ℝ (X : Set ℝ²) := by
  have key : ∀ a b : ℝ², (a, b) ∈ innerDarts A → y ∈ segment ℝ a b → ∃ X ∈ cells A, y ∈ convexHull ℝ (X : Set ℝ²) := by
    intro a b hab hy
    obtain ⟨X, ⟨hX, hs⟩, -⟩ := exists_unique_cell h hn hab
    exact ⟨X, hX, segment_subset_convexHull (Finset.mem_coe.2 hs.1) (Finset.mem_coe.2 hs.2.1) hy⟩
  have hcore := mem_core_of_primeEdge h he
  have hy' : y ∈ segment ℝ b a := by rwa [segment_symm]
  have mk : ∀ a b : ℝ², a ∈ core A → b ∈ core A → (dist a b = 1 ∨ IsEdgeT A a b) → ¬ IsEdgeT A b a → (a, b) ∈ innerDarts A := by
    intro a b ha hb h1 h2
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, h1, h2⟩
  by_cases hba : IsEdgeT A b a
  · exact key b a (mk b a hcore.2 hcore.1 (Or.inr hba) (edgeT_asymm h hn hba)) hy'
  · refine key a b (mk a b hcore.1 hcore.2 ?_ hba) hy
    rcases (mk_mem_primeEdges h).1 he with h1 | h1 | h1
    · exact Or.inl h1.2.2
    · exact Or.inr h1
    · exact absurd h1 hba

/-- **The cells cover the interior of the hull.** -/
theorem ph_cover {y : ℝ²} (hy : Erdos99.toC y ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))) :
    ∃ X ∈ cells A, y ∈ convexHull ℝ (X : Set ℝ²) := by
  by_cases hd : Erdos99.toC y ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99Lean.primeEdges A)
  · rcases hd with hd | hd
    · -- a corner of the core lies on an edge
      rw [coe_cVerts] at hd
      obtain ⟨a, ha, hay⟩ := hd
      have e := Erdos99.toC.injective hay
      subst e
      have ha' : a ∈ core A := Finset.mem_coe.1 ha
      obtain ⟨haA, b, hb, hab⟩ := Finset.mem_filter.1 ha'
      have hb' : b ∈ core A := Finset.mem_filter.2 ⟨hb, a, haA, by rw [dist_comm]; exact hab⟩
      exact ph_edge_cover h hn ((mk_mem_primeEdges h).2 (Or.inl ⟨ha', hb', hab⟩)) (left_mem_segment ℝ a b)
    · obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.1 hd
      induction e using Sym2.ind with
      | _ z w =>
        have hz : z = Erdos99.toC (Erdos99.toC.symm z) := (Erdos99.toC.apply_symm_apply z).symm
        have hw : w = Erdos99.toC (Erdos99.toC.symm w) := (Erdos99.toC.apply_symm_apply w).symm
        rw [hz, hw] at he hye
        refine ph_edge_cover h hn he ?_
        rw [EstablishedExternalResults.edgeSeg_mk] at hye
        obtain ⟨s, t, hs, ht, hst, e⟩ := hye
        refine ⟨s, t, hs, ht, hst, Erdos99.toC.injective ?_⟩
        rw [map_add, map_smul, map_smul]
        exact e
  · have hf : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99Lean.primeEdges A))ᶜ (Erdos99.toC y) ∈
        Erdos99Lean.primeFaces A := EstablishedExternalResults.mem_faces_iff.2 ⟨_, hd, rfl⟩
    have hyf := mem_connectedComponentIn (show Erdos99.toC y ∈ (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99Lean.primeEdges A))ᶜ from hd)
    have hsub := face_subset_interior h hf hyf hy
    have hb : Bornology.IsBounded (connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99Lean.primeEdges A))ᶜ (Erdos99.toC y)) :=
      (((Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ).isBounded.subset interior_subset).subset hsub
    obtain ⟨X, hX, e, -⟩ := exists_cell_of_face h hf hb
    refine ⟨X, mem_cells.2 hX, ?_⟩
    rw [e] at hyf
    have h1 : Erdos99.toC y ∈ convexHull ℝ (Erdos99.toC '' (X : Set ℝ²)) := interior_subset hyf
    have h2 : Erdos99.toC '' convexHull ℝ (X : Set ℝ²) = convexHull ℝ (Erdos99.toC '' (X : Set ℝ²)) :=
      LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
    rw [← h2] at h1
    obtain ⟨z, hz, hzy⟩ := h1
    rwa [← Erdos99.toC.injective hzy]

/-- A disk in the hull of the corners of F is covered by the cells, but for its boundary. -/
theorem ph_ball_cover {o : ℝ²} {r : ℝ} (hr : Metric.closedBall o r ⊆ convexHull ℝ (diamPoints A : Set ℝ²)) {y : ℝ²}
    (hy : y ∈ Metric.ball o r) : ∃ X ∈ cells A, y ∈ convexHull ℝ (X : Set ℝ²) := by
  refine ph_cover h hn ?_
  have h2 : Erdos99.toC '' convexHull ℝ (diamPoints A : Set ℝ²) = convexHull ℝ (Erdos99.toC '' (diamPoints A : Set ℝ²)) :=
    LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
  rw [hull_cVerts_eq h, coe_cVerts, ← h2]
  have hopen : IsOpen (Erdos99.toC '' Metric.ball o r) := Erdos99.toC.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  refine interior_maximal ?_ hopen (Set.mem_image_of_mem _ hy)
  exact Set.image_mono (Metric.ball_subset_closedBall.trans hr)

end

/- ### The hull contains the disk -/

/-- F reaches nearly the height of the circle in every direction, if all its sides are short. -/
theorem ph_support {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {o : ℝ²} {κ c D : ℝ}
    (hDe : D = Metric.diam (A : Set ℝ²)) (hD : 0 < D) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (hr : RimRound A o κ c)
    (hF : ∀ p ∈ edgesT A, dist p.1 p.2 ≤ c * D) (hP : ∀ v ∈ A, ∀ w ∈ A, dist v w = D → ‖(v - o) + (w - o)‖ ≤ κ * (D / 2))
    {ν : ℝ²} (hν : ‖ν‖ = 1) : ∃ x ∈ diamPoints A, (1 - 3 * κ) * (D / 2) ≤ inner ℝ (x - o) ν := by
  have hconv := inConvexPosition_diamPoints h
  have h3 := three_le_diam h hn
  obtain ⟨x, hx, hmax⟩ := (diamPoints A).exists_max_image (fun x => (inner ℝ (x - o) ν : ℝ)) (Finset.card_pos.1 (by omega))
  refine ⟨x, hx, ?_⟩
  have hxo := (hr.corner x hx).1
  rw [← hDe] at hxo
  have hpos : 0 < ‖x - o‖ := by
    rw [← dist_eq_norm]
    nlinarith
  set t : ℝ² := ‖x - o‖⁻¹ • (x - o) with ht
  have htn : ‖t‖ = 1 := by rw [ht, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hdiff : ∀ v w : ℝ², IsSide (diamPoints A) v w → x ∈ segment ℝ v w → |inner ℝ (sideDir v w) ν - inner ℝ (J t) ν| ≤ κ := by
    intro v w hs hxs
    have hE : IsEdgeT A v w := isSide_diamPoints_iff.1 hs
    have h1 := hr.dir v w hE (by rw [← hDe]; exact hF (v, w) (mem_edgesT.2 hE)) x hxs
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hν, mul_one]
  have s1 := isSide_polySucc hconv h3 hx
  obtain ⟨z, s2⟩ := exists_pred hconv h3 hx
  have d1 := abs_le.1 (hdiff _ _ s1 (left_mem_segment ℝ _ _))
  have d2 := abs_le.1 (hdiff _ _ s2 (right_mem_segment ℝ _ _))
  have g1 : inner ℝ (sideDir x (polySucc (diamPoints A) x)) ν ≤ 0 := by
    have := hmax _ s1.2.1
    unfold sideDir
    rw [real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [show polySucc (diamPoints A) x - x = (polySucc (diamPoints A) x - o) - (x - o) by abel, inner_sub_left]
    linarith
  have g2 : 0 ≤ inner ℝ (sideDir z x) ν := by
    have := hmax _ s2.1
    unfold sideDir
    rw [real_inner_smul_left]
    refine mul_nonneg (by positivity) ?_
    rw [show x - z = (x - o) - (z - o) by abel, inner_sub_left]
    linarith
  have hsplit : (inner ℝ t ν : ℝ) ^ 2 + inner ℝ (J t) ν ^ 2 = 1 := by
    have e1 : t 0 ^ 2 + t 1 ^ 2 = 1 := by rw [← norm_sq_eq, htn]; norm_num
    have e2 : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by rw [← norm_sq_eq, hν]; norm_num
    rw [inner_J_left, inner_eq]
    unfold cross
    linear_combination (ν 0 ^ 2 + ν 1 ^ 2) * e1 + e2
  have hJ : (inner ℝ (J t) ν : ℝ) ^ 2 ≤ κ ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith [d1.1, d1.2, d2.1, d2.2]
  have hin : inner ℝ (x - o) ν = ‖x - o‖ * inner ℝ t ν := by
    rw [ht, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  -- the partner excludes the lowest point
  obtain ⟨hxA, w, hw, hxw⟩ := (Erdos99Lean.mem_diamPoints A x).1 hx
  have hwT : w ∈ diamPoints A := (Erdos99Lean.mem_diamPoints A w).2 ⟨hw, x, hxA, by rw [dist_comm]; exact hxw⟩
  have hge : -(κ * (D / 2)) ≤ 2 * inner ℝ (x - o) ν := by
    have a1 := hmax w hwT
    have a2 := (abs_le.1 (abs_real_inner_le_norm ((x - o) + (w - o)) ν)).1
    have a3 := hP x hxA w hw (by rw [hDe]; exact hxw)
    rw [hν, mul_one, inner_add_left] at a2
    linarith
  rw [dist_eq_norm] at hxo
  have hκ2 : κ ^ 2 ≤ 1 / 100 := by nlinarith
  have hnn : 0 ≤ inner ℝ t ν := by
    by_contra hno
    push Not at hno
    have b1 : (inner ℝ t ν : ℝ) ≤ -(9 / 10) := by nlinarith
    rw [hin] at hge
    have b2 : ‖x - o‖ * inner ℝ t ν ≤ ‖x - o‖ * -(9 / 10) := mul_le_mul_of_nonneg_left b1 hpos.le
    nlinarith
  have hge1 : 1 - κ ≤ inner ℝ t ν := by nlinarith
  rw [hin]
  calc (1 - 3 * κ) * (D / 2) ≤ ((1 / 2 - κ) * D) * (1 - κ) := by nlinarith [mul_pos hκ0 hD]
    _ ≤ ‖x - o‖ * inner ℝ t ν := mul_le_mul hxo hge1 (by linarith) hpos.le

variable (S : LexSeq)

open LexSeq

theorem ph_disk_hull (hF : ShortSides S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in U, Metric.closedBall (S.o k) ((1 - ε) * S.R k) ⊆ convexHull ℝ (diamPoints (S.A k) : Set ℝ²) := by
  set κ : ℝ := min (ε / 3) (1 / 10) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ ε / 3 := min_le_left _ _
  obtain ⟨c, hc, hr⟩ := S.round hκ0
  filter_upwards [hr, S.partner hκ0, hF (2 * c) (by positivity)] with k h1 h2 h3
  have hR := S.R_pos k
  have hD : S.D k = 2 * S.R k := S.D_eq k
  refine closedBall_subset_of_support (fun ν hν => ?_)
  obtain ⟨x, hx, hx2⟩ := ph_support (S.lex k) (S.three k) (D := S.D k) rfl (by rw [hD]; positivity) hκ0 (min_le_right _ _) h1
    (fun p hp => by rw [hD]; linarith [h3 p hp]) (fun v hv w hw hd => by
      have := h2 v hv w hw hd
      rw [hD]
      linarith) hν
  refine ⟨x, hx, le_trans ?_ hx2⟩
  rw [hD]
  nlinarith

/- ### Areas -/

theorem ph_vol_ball (c : ℝ²) {r : ℝ} (hr : 0 ≤ r) : (MeasureTheory.volume (Metric.ball c r)).toReal = Real.pi * r ^ 2 := by
  rw [EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_ofReal hr, mul_comm, Real.pi_pos.le]

/-- All rhombi together have at most nearly the area of the disk. -/
theorem ph_total_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in U, ∑ Q ∈ S.rh k, rhombusArea Q ≤ (Real.pi + ε) * S.R k ^ 2 := by
  filter_upwards [S.R_ge (12 / ε), S.R_ge 1] with k h1 h2
  have hR := S.R_pos k
  have hD : Metric.diam (S.A k : Set ℝ²) = 2 * S.R k := S.D_eq k
  have hne : (S.A k).Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    rw [hno, Finset.coe_empty, Metric.diam_empty] at hD
    linarith
  have h3 := packing_le (lex_sep (S.lex k)) (S.lex k).1.2.1 hne
  rw [hD] at h3
  have h4 : 0 ≤ ((Erdos99Lean.rattlers (S.A k)).card : ℝ) * (Real.sqrt 3 / 2) := by positivity
  have h5 : (Real.sqrt 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have h6 : 0 ≤ (Real.sqrt 3)⁻¹ := by positivity
  have h7 : (2 * S.R k + 2 * (Real.sqrt 3)⁻¹) ^ 2 ≤ (2 * S.R k + 2) ^ 2 := by gcongr; linarith
  have h8 : Real.pi * (2 * S.R k + 2 * (Real.sqrt 3)⁻¹) ^ 2 ≤ Real.pi * (2 * S.R k + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left h7 Real.pi_pos.le
  have hπ := Real.pi_lt_four
  rw [div_le_iff₀ hε] at h1
  have h9 : 12 * S.R k ≤ S.R k * ε * S.R k := mul_le_mul_of_nonneg_right h1 hR.le
  have h10 : Real.pi * (2 * S.R k + 1) ≤ 4 * (2 * S.R k + 1) := mul_le_mul_of_nonneg_right hπ.le (by linarith)
  have h11 : ∑ Q ∈ S.rh k, rhombusArea Q ≤ Real.pi * (2 * S.R k + 2) ^ 2 / 4 := by
    have : ∑ Q ∈ S.rh k, rhombusArea Q ≤ Real.pi * (2 * S.R k + 2 * (Real.sqrt 3)⁻¹) ^ 2 / 4 := by
      show ∑ Q ∈ Erdos99.rhombi (core (S.A k)), rhombusArea Q ≤ _
      linarith
    linarith
  nlinarith

/-- The closed polygon of a cell with j sides has area at most 16j². -/
theorem ph_vol_cell {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {X : Finset ℝ²} (hX : IsCell A X) :
    (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal ≤ 4 * (4 * (X.card : ℝ) ^ 2) := by
  have h3 := hX.three_le
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  have hc : (3 : ℝ) ≤ X.card := by exact_mod_cast h3
  have hsub : convexHull ℝ (X : Set ℝ²) ⊆ Metric.ball a (2 * X.card) := by
    refine convexHull_min (fun x hx => ?_) (convex_ball _ _)
    rw [Metric.mem_ball]
    have := hX.dist_corner_le_card h (Finset.mem_coe.1 hx) ha
    linarith
  refine (ENNReal.toReal_mono MeasureTheory.measure_ball_lt_top.ne (MeasureTheory.measure_mono hsub)).trans ?_
  rw [ph_vol_ball a (by positivity)]
  have hπ := Real.pi_lt_four
  have h4 : (0 : ℝ) ≤ (2 * (X.card : ℝ)) ^ 2 := by positivity
  nlinarith

/-- **The rhombi fill every disk inside.** -/
theorem ph_fill (hF : ShortSides S) (hS : SmallCells S) {x : ℝ²} {s ε : ℝ} (hs : 0 < s) (hx : ‖x‖ + s < 1) (hε : 0 < ε) :
    ∀ᶠ k in U, (Real.pi * s ^ 2 - ε) * S.R k ^ 2 ≤ ∑ Q ∈ (S.rh k).filter (S.phIn k x (s + ε)), rhombusArea Q := by
  filter_upwards [ph_disk_hull S hF (show 0 < 1 - (‖x‖ + s) by linarith), hS (ε / 560) (by positivity), S.R_ge (2 / ε)] with k h1 h2 h3
  have hR := S.R_pos k
  rw [div_le_iff₀ hε] at h3
  have hlex := S.lex k
  set b : ℝ² := S.o k + S.R k • x with hb
  have hsR : 0 ≤ s * S.R k := by positivity
  have hball : Metric.ball b (s * S.R k) ⊆ Metric.ball (S.o k) ((1 - (1 - (‖x‖ + s))) * S.R k) := by
    refine Metric.ball_subset_ball' ?_
    rw [hb, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    linarith
  -- the cells that meet the disk
  let N := (cells (S.A k)).filter (fun X : Finset ℝ² => ∃ y ∈ Metric.ball b (s * S.R k), y ∈ convexHull ℝ (X : Set ℝ²))
  have hcov : Metric.ball b (s * S.R k) ⊆ ⋃ X ∈ N, convexHull ℝ (X : Set ℝ²) := by
    intro y hy
    obtain ⟨X, hX, hyX⟩ := ph_ball_cover hlex (S.three k) h1 (hball hy)
    exact Set.mem_iUnion₂.2 ⟨X, Finset.mem_filter.2 ⟨hX, y, hy, hyX⟩, hyX⟩
  have hfin : ∀ X ∈ N, MeasureTheory.volume (convexHull ℝ (X : Set ℝ²)) ≠ ⊤ := fun X _ =>
    (X.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
  have hvol : Real.pi * (s * S.R k) ^ 2 ≤ ∑ X ∈ N, (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal := by
    rw [← ph_vol_ball b hsR, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin)
      ((MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_biUnion_finset_le _ _))
  have hsplit : N ⊆ (S.rh k).filter (S.phIn k x (s + ε)) ∪ excCells (S.A k) := by
    intro X hX
    obtain ⟨hXc, y, hy, hyX⟩ := Finset.mem_filter.1 hX
    rw [Finset.mem_union]
    by_cases hw : wt X = 0
    · left
      have hXr : X ∈ S.rh k := (mem_rhombi_iff hlex).2 ⟨hXc, hw⟩
      refine Finset.mem_filter.2 ⟨hXr, fun v hv => ?_⟩
      have hyv : y ∈ Metric.closedBall v 2 := by
        refine convexHull_min (fun w hw => ?_) (convex_closedBall v 2) hyX
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact ph_diam S k hXr (Finset.mem_coe.1 hw) hv
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hyv
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have e : v - S.o k - S.R k • x = (v - y) + (y - b) := by rw [hb]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    · exact Or.inr (Finset.mem_filter.2 ⟨hXc, hw⟩)
  have hexc : ∑ X ∈ excCells (S.A k), (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal ≤ ε * S.R k ^ 2 := by
    have e1 : ∀ X ∈ excCells (S.A k), (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal ≤
        16 * (ε / 560 * S.R k) * X.card := by
      intro X hX
      have i1 := ph_vol_cell hlex (isCell_of_exc hX)
      have i2 := mul_le_mul_of_nonneg_right (h2 X hX) (Nat.cast_nonneg (α := ℝ) X.card)
      nlinarith
    refine (Finset.sum_le_sum e1).trans ?_
    rw [← Finset.mul_sum, ← S.card_exS_eq k]
    have i3 := mul_le_mul_of_nonneg_left (S.card_exS_le k) (show 0 ≤ 16 * (ε / 560 * S.R k) by positivity)
    refine i3.trans (le_of_eq ?_)
    ring
  have htot : ∑ X ∈ N, (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal ≤
      ∑ Q ∈ (S.rh k).filter (S.phIn k x (s + ε)), rhombusArea Q + ε * S.R k ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => ENNReal.toReal_nonneg)).trans ?_
    have i4 := Finset.sum_union_inter (s₁ := (S.rh k).filter (S.phIn k x (s + ε))) (s₂ := excCells (S.A k))
      (f := fun X : Finset ℝ² => (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal)
    have i5 : 0 ≤ ∑ X ∈ (S.rh k).filter (S.phIn k x (s + ε)) ∩ excCells (S.A k),
        (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    have i6 : ∑ Q ∈ (S.rh k).filter (S.phIn k x (s + ε)), rhombusArea Q =
        ∑ X ∈ (S.rh k).filter (S.phIn k x (s + ε)), (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal := rfl
    rw [i6]
    linarith
  have e2 : (Real.pi * s ^ 2 - ε) * S.R k ^ 2 = Real.pi * (s * S.R k) ^ 2 - ε * S.R k ^ 2 := by ring
  rw [e2]
  linarith

end

end E99Hoop.LargeC
