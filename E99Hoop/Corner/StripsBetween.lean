module

public import E99Hoop.Corner.StripsRev

@[expose] public section

/-!
# E99Hoop, Proposition 1.31: (1.36), a connecting strip between two others (Lean push HCORNER, helper STRIPS)

The strip `q` with direction `e α` runs along the axis `J (e α)`; the connecting strips at the sides `i₁ < i < i₂` of the cell run across it.

* `StripsBetween.not_mem_interior`: no point of the midline of a strip lies in the interior of the large cell (the cell and the rhombi are faces).
* `StripsBetween.mem_interior_of_below`: a point straight below a point of the cell, still above the centre, is an interior point of the cell.
* `StripsBetween.step_of_share`: if two strips share a rhombus, the step of the first there is the direction of the second up to the sign.
* `stripBetween`: by X1 (`IsStrip.share_of_over`) the strip at `i`, which starts below `q` and ends above it, shares a rhombus with it.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn primeEdges)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

namespace StripsBetween

open StripsThick StripsRev

/- ### The frame `e α`, `J (e α)` -/

theorem frame (α : ℝ) (w : ℝ²) : w = (inner ℝ (e α) w : ℝ) • e α + (inner ℝ (J (e α)) w : ℝ) • J (e α) := by
  have h := Real.sin_sq_add_cos_sq α
  apply ext2
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
    linear_combination (-(w 0)) * h
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
    linear_combination (-(w 1)) * h

theorem cross_J_e (α : ℝ) (w : ℝ²) : cross (J (e α)) w = -(inner ℝ (e α) w : ℝ) := by
  rw [← inner_J_left, J_J, inner_neg_left]

theorem cos_ge {x : ℝ} (hx : |x| ≤ Real.pi / 6) : √3 / 2 ≤ Real.cos x := by
  rw [← Real.cos_pi_div_six, ← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hx

theorem sin_le {x : ℝ} (hx : |x| ≤ Real.pi / 6) : |Real.sin x| ≤ 1 / 2 := by
  have h1 := cos_ge hx
  have h2 := Real.sin_sq_add_cos_sq x
  have h3 : (√3 / 2) ^ 2 ≤ Real.cos x ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : (√3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

/-- A polygonal line stays in a convex set that contains its corners. -/
theorem curve_mem {S : Set ℝ²} (hS : Convex ℝ S) {z : ℕ → ℝ²} {a b : ℕ} (hz : ∀ k, a ≤ k → k ≤ b → z k ∈ S) {τ : ℝ}
    (h1 : (a : ℝ) ≤ τ) (h2 : τ ≤ b) : curve z τ ∈ S := by
  rcases param_cases (a.cast_nonneg.trans h1) h2 with ⟨k, hk, rfl⟩ | ⟨k, hk, h3, h4⟩
  · rw [curve_natCast]
    exact hz k (by exact_mod_cast h1) hk
  · have hak : a ≤ k := by
      have h5 : (a : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h6 : a < k + 1 := by exact_mod_cast h5
      omega
    rw [curve_of_mem z h3.le h4.le]
    have h5 := hS (hz k hak hk.le) (hz (k + 1) (by omega) hk) (show 0 ≤ 1 - (τ - k) by linarith) (show 0 ≤ τ - k by linarith) (by ring)
    convert h5 using 1
    module

theorem convex_inner_gt (v : ℝ²) (r : ℝ) : Convex ℝ {z : ℝ² | r < inner ℝ v z} :=
  convex_halfSpace_gt (IsLinearMap.mk (fun x y => inner_add_right v x y) (fun t x => real_inner_smul_right v x t)) r

/- ### Faces -/

theorem toC_mem_cInterior {X : Finset ℝ²} {y : ℝ²} (hi : y ∈ interior (convexHull ℝ (X : Set ℝ²))) :
    Erdos99.toC y ∈ Erdos99.cInterior X := by
  have h2 : (Erdos99.toC.toHomeomorph : ℝ² → ℂ) '' interior (convexHull ℝ (X : Set ℝ²)) =
      interior ((Erdos99.toC.toHomeomorph : ℝ² → ℂ) '' convexHull ℝ (X : Set ℝ²)) := Homeomorph.image_interior _ _
  have h3 : (Erdos99.toC.toHomeomorph : ℝ² → ℂ) '' convexHull ℝ (X : Set ℝ²) = convexHull ℝ (Erdos99.toC '' (X : Set ℝ²)) :=
    LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
  unfold Erdos99.cInterior
  rw [← h3, ← h2]
  exact ⟨y, hi, rfl⟩

theorem paraOpen_subset_hull (a u w : ℝ²) :
    Erdos99.paraOpen a u w ⊆ convexHull ℝ (({a, a + u, a + w, a + u + w} : Finset ℝ²) : Set ℝ²) := by
  rintro _ ⟨s, t, h1, h2, h3, h4, rfl⟩
  set S := convexHull ℝ (({a, a + u, a + w, a + u + w} : Finset ℝ²) : Set ℝ²) with hSdef
  have hS : Convex ℝ S := convex_convexHull ℝ _
  have m : ∀ x ∈ ({a, a + u, a + w, a + u + w} : Finset ℝ²), x ∈ S := fun x hx => subset_convexHull ℝ _ (Finset.mem_coe.2 hx)
  have g1 := hS (m a (by simp)) (m (a + u) (by simp)) (show 0 ≤ 1 - s by linarith) h1.le (by ring)
  have g2 := hS (m (a + w) (by simp)) (m (a + u + w) (by simp)) (show 0 ≤ 1 - s by linarith) h1.le (by ring)
  have g3 := hS g1 g2 (show 0 ≤ 1 - t by linarith) h3.le (by ring)
  convert g3 using 1
  module

section Sep

variable {Y : Finset ℝ²} (hS : Erdos99.IsSeparated Y) (ht : ¬ Erdos99.HasUnitTriangle Y)
include hS ht

theorem inside_interior {p q : ℝ² × ℝ²} (h : LeftStep Y p q) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    midpt p + s • (midpt q - midpt p) ∈ interior (convexHull ℝ (rhomb p q : Set ℝ²)) := by
  have h2 := inside_mem h h0 h1
  have h3 := (leftStep_geom hS ht h).2.2.2
  have h4 : Erdos99.cr (p.2 - p.1) (q.1 - p.1) ≠ 0 := by
    have h5 : 0 < cross (p.2 - p.1) (q.1 - p.1) := lt_trans (by positivity) h3
    exact h5.ne'
  refine interior_maximal ?_ (Erdos99.isOpen_paraOpen h4) h2
  rw [rhomb_eq h]
  exact paraOpen_subset_hull _ _ _

/-- If two different strips share a rhombus, the step of the first there is the direction of the second up to the sign. -/
theorem step_of_share {p q : ℝ² × ℝ²} (hp : IsStrip Y p) (hq : IsStrip Y q) (hne : stripEdges Y p ≠ stripEdges Y q) {k l : ℕ}
    (hk : k < hopLen Y p) (hl : l < hopLen Y q) (he : rhombAt Y p k = rhombAt Y q l) :
    mids Y p (k + 1) - mids Y p k = q.2 - q.1 ∨ mids Y p (k + 1) - mids Y p k = -(q.2 - q.1) := by
  obtain ⟨q₀, l₀, hq₀, hl₀, he₀, hd₀⟩ := exists_crossing hS ht hk
  have hne₀ := (crossing_facts hS ht hp hq₀ hk hl₀ he₀ hd₀).2.2.2
  obtain ⟨T, -, T', -, -, hT⟩ := Erdos99.rhombus_two_tracks_of_separated hS ht (rhombAt_mem hk)
  have h1 := (hT _ (hp.stripEdges_mem hS ht)).1 (crosses_rhombAt p hk)
  have h2 := (hT _ (hq₀.stripEdges_mem hS ht)).1 (he₀ ▸ crosses_rhombAt q₀ hl₀)
  have h3 := (hT _ (hq.stripEdges_mem hS ht)).1 (he ▸ crosses_rhombAt q hl)
  have h4 : stripEdges Y q₀ = stripEdges Y q := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact h2.trans h3.symm
    · exact absurd (h1.trans h2.symm) hne₀
    · exact absurd (h1.trans h3.symm) hne
    · exact h2.trans h3.symm
    · exact h2.trans h3.symm
    · exact absurd (h1.trans h3.symm) hne
    · exact absurd (h1.trans h2.symm) hne₀
    · exact h2.trans h3.symm
  have h5 : s(q.1, q.2) ∈ stripEdges Y q₀ := by
    rw [h4]
    exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
  rw [hd₀]
  rcases hq₀.eq_or_eq_rev hq h5 with h6 | h6
  · left
    rw [h6]
  · right
    rw [h6, rev_dir, neg_neg]

end Sep

section InRing

variable {n : ℕ} {A X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : Ring n A X o R δ)
include h

/-- No point of the midline of a strip lies in the interior of the large cell. -/
theorem not_mem_interior {q : ℝ² × ℝ²} (hq : IsStrip (core A) q) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ hopLen (core A) q) :
    midline (dart (core A) q) τ ∉ interior (convexHull ℝ (X : Set ℝ²)) := by
  intro hi
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hX := toC_mem_cInterior hi
  rcases param_cases h0 h1 with ⟨k, -, rfl⟩ | ⟨k, hk, h3, h4⟩
  · unfold midline at hX
    rw [curve_natCast] at hX
    obtain ⟨m1, m2⟩ := Finset.mem_product.1 (dart_mem hq.mem k)
    have hd : dist (dart (core A) q k).1 (dart (core A) q k).2 = 1 := by
      rw [dist_comm, dist_eq_norm, dart_sub]
      exact hq.norm_dir hS ht
    have he : s(Erdos99.toC (dart (core A) q k).1, Erdos99.toC (dart (core A) q k).2) ∈ primeEdges A :=
      (mk_mem_primeEdges h.lex).2 (Or.inl ⟨m1, m2, hd⟩)
    refine Erdos99Lean.face_subset_compl' h.cell.2.2 hX (Or.inr (Set.mem_iUnion₂.2 ⟨_, he, ?_⟩))
    rw [EstablishedExternalResults.edgeSeg_mk]
    obtain ⟨s, t, hs, ht', hst, e1⟩ := Close.midpt_mem_segment (dart (core A) q k)
    exact ⟨s, t, hs, ht', hst, by rw [← e1, map_add, map_smul, map_smul]⟩
  · have hstep := leftStep_dart hk
    have hY : midline (dart (core A) q) τ ∈ interior (convexHull ℝ (rhomb (dart (core A) q k) (dart (core A) q (k + 1)) : Set ℝ²)) := by
      unfold midline
      rw [curve_of_mem _ h3.le h4.le]
      exact inside_interior hS ht hstep (by linarith) (by linarith)
    have hc := isCell_of_mem_rhombi h.lex hstep.1
    have hf := Erdos99Lean.face_eq_of_mem h.cell.2.2 hc.2.2 hX (toC_mem_cInterior hY)
    have hXe := h.cell.unique hc hf
    have h4 : X.card = 4 := by
      rw [hXe]
      exact (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hstep.1).1).2
    have h5 := h.card_ge
    rw [h4] at h5
    push_cast at h5
    linarith [h.round.big]

/-- A point straight below a point of the cell, still above the centre, is an interior point of the cell. -/
theorem mem_interior_of_below {z y : ℝ²} {α : ℝ} (hz : z ∈ convexHull ℝ (X : Set ℝ²)) (hside : |inner ℝ (J (e α)) (z - o)| < R - δ)
    (hv : (inner ℝ (J (e α)) y : ℝ) = inner ℝ (J (e α)) z) (h0 : 0 < inner ℝ (e α) (y - o)) (h1 : inner ℝ (e α) y < (inner ℝ (e α) z : ℝ)) :
    y ∈ interior (convexHull ℝ (X : Set ℝ²)) := by
  set b : ℝ := inner ℝ (J (e α)) (z - o) with hb
  set s : ℝ := inner ℝ (e α) (y - o) with hs
  set H : ℝ := inner ℝ (e α) (z - o) with hH
  have hsH : s < H := by
    rw [hs, hH, inner_sub_right, inner_sub_right]
    linarith
  have hH0 : 0 < H := h0.trans hsH
  have hby : inner ℝ (J (e α)) (y - o) = b := by rw [hb, inner_sub_right, inner_sub_right, hv]
  have hf : o + b • J (e α) ∈ interior (convexHull ℝ (X : Set ℝ²)) := by
    refine interior_maximal (Metric.ball_subset_closedBall.trans h.round.inner) Metric.isOpen_ball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_J, norm_e, mul_one, Real.norm_eq_abs]
    exact hside
  have ey := frame α (y - o)
  have ez := frame α (z - o)
  rw [hby, ← hs] at ey
  rw [← hb, ← hH] at ez
  have ey' : y = o + (s • e α + b • J (e α)) := by rw [← ey]; abel
  have ez' : z = o + (H • e α + b • J (e α)) := by rw [← ez]; abel
  have h2 := (convex_convexHull ℝ (X : Set ℝ²)).combo_interior_self_mem_interior hf hz (show 0 < 1 - s / H by
    rw [sub_pos, div_lt_one hH0]; exact hsH) (show 0 ≤ s / H by positivity) (by ring)
  convert h2 using 1
  rw [ez', ey']
  have e1 : s • e α = (s / H) • (H • e α) := by rw [smul_smul, div_mul_cancel₀ _ hH0.ne']
  rw [e1]
  module

/-- The start of a connecting strip is not far to the side in a direction within 30° of its normal. -/
theorem side_lt {p : ℝ² × ℝ²} (hp : IsConn A X p) {φ α : ℝ} (hφ : p.1 - p.2 = J (e φ)) (hα : |φ - α| ≤ Real.pi / 6) :
    |inner ℝ (J (e α)) (mids (core A) p 0 - o)| < R - δ := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hu := hp.1.norm_dir hS ht
  have h1 := h.tan_le hp.1 (Or.inl (Or.inr hp.2.1)) (Nat.zero_le _)
  have h2 := (h.mids_ring hp.1 0).2.1
  set x := mids (core A) p 0 - o
  have h3 := abs_cross_le (p.2 - p.1) x
  rw [hu, one_mul] at h3
  have h4 : |cross (p.2 - p.1) (J (e α))| ≤ 1 / 2 := by
    rw [cross_dir hφ, real_inner_comm, inner_J_left, cross_e_e]
    exact sin_le hα
  have h5 : |inner ℝ (p.2 - p.1) (J (e α))| ≤ 1 := by
    have h6 := abs_real_inner_le_norm (p.2 - p.1) (J (e α))
    rwa [hu, norm_J, norm_e, one_mul] at h6
  rw [real_inner_comm, inner_split hu x (J (e α))]
  have h6 : |inner ℝ x (p.2 - p.1) * inner ℝ (p.2 - p.1) (J (e α))| ≤ tanB R δ * 1 := by
    rw [abs_mul]
    exact mul_le_mul h1 h5 (abs_nonneg _) (tanB_nonneg h)
  have h7 : |cross (p.2 - p.1) x * cross (p.2 - p.1) (J (e α))| ≤ (R + δ) * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul (h3.trans h2) h4 (abs_nonneg _) (by linarith [h.round.big, h.round.nonneg])
  have h8 := h.tanB_le
  refine (abs_add_le _ _).trans_lt ?_
  linarith [h.round.big, h.round.small, h.round.nonneg]

/-- The midline of a strip lies in `F`. -/
theorem midline_mem_hull {q : ℝ² × ℝ²} (hq : IsStrip (core A) q) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ hopLen (core A) q) :
    midline (dart (core A) q) τ ∈ convexHull ℝ (diamPoints A : Set ℝ²) := by
  rw [← h.lex.isNormalForm.convexHull_core_eq (lex_diam_core h.lex)]
  refine curve_mem (convex_convexHull ℝ _) (a := 0) (fun k _ _ => ?_) (by exact_mod_cast h0) h1
  obtain ⟨m1, m2⟩ := Finset.mem_product.1 (dart_mem hq.mem k)
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 m1)) (subset_convexHull ℝ _ (Finset.mem_coe.2 m2))
    (Close.midpt_mem_segment _)

/-- All of a connecting strip is within `K + 1` of the first corner of its side. -/
theorem near_corner {p : ℝ² × ℝ²} (hp : IsConn A X p) {K : ℕ} (hK : hopLen (core A) p ≤ K) {σ : ℝ} (h0 : 0 ≤ σ)
    (h1 : σ ≤ hopLen (core A) p) : ‖midline (dart (core A) p) σ - p.2‖ ≤ K + 1 / 2 := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hd : dist p.1 p.2 = 1 := by
    rw [dist_comm, dist_eq_norm]
    exact hp.1.norm_dir hS ht
  have h2 : midline (dart (core A) p) σ ∈ Metric.closedBall p.2 ((K : ℝ) + 1 / 2) := by
    refine curve_mem (convex_closedBall _ _) (a := 0) (fun k _ hk => ?_) (by exact_mod_cast h0) h1
    have h3 := norm_mids_sub_le h.lex p k hk
    have h4 := (abs_dist_midpt_le p hd).2
    have h5 : (k : ℝ) ≤ K := by exact_mod_cast hk.trans hK
    rw [Metric.mem_closedBall]
    have h6 := dist_triangle (mids (core A) p k) (mids (core A) p 0) p.2
    rw [dist_eq_norm (mids (core A) p k) (mids (core A) p 0)] at h6
    have h7 : dist (mids (core A) p 0) p.2 = 1 / 2 := h4
    change dist (mids (core A) p k) p.2 ≤ _
    linarith
  rwa [Metric.mem_closedBall, dist_eq_norm] at h2

/-- The two strips share a rhombus, when the connecting strip `p` stays over the piece of `q` between the places `l₁` and `l₂` and this piece is high. -/
theorem share {p q : ℝ² × ℝ²} (hp : IsConn A X p) (hq : IsStrip (core A) q) {φ α : ℝ} (hφ : p.1 - p.2 = J (e φ)) (hα : |φ - α| ≤ Real.pi / 6)
    (hd : q.2 - q.1 = e α) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (hl₂ : l₂ ≤ hopLen (core A) q)
    (hover : ∀ σ ∈ Set.Icc (0 : ℝ) (hopLen (core A) p), (inner ℝ (J (e α)) (midline (dart (core A) p) σ) : ℝ) ∈
      Set.Icc (inner ℝ (J (e α)) (mids (core A) q l₁) : ℝ) (inner ℝ (J (e α)) (mids (core A) q l₂)))
    (hhigh : ∀ j, l₁ ≤ j → j ≤ l₂ → 0 < inner ℝ (mids (core A) q j - o) (q.2 - q.1)) :
    ShareRhombus (dart (core A) p) (hopLen (core A) p) (dart (core A) q) (hopLen (core A) q) := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hc : ‖J (e α)‖ = 1 := by rw [norm_J, norm_e]
  have hl' : (l₁ : ℝ) ≤ l₂ := by exact_mod_cast hl
  have hl₂' : (l₂ : ℝ) ≤ hopLen (core A) q := by exact_mod_cast hl₂
  have hm0 : (0 : ℝ) ≤ hopLen (core A) p := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l₁ := Nat.cast_nonneg _
  by_cases hmeet : ∃ σ ∈ Set.Icc (0 : ℝ) (hopLen (core A) p), ∃ τ ∈ Set.Icc (0 : ℝ) (hopLen (core A) q),
      midline (dart (core A) p) σ = midline (dart (core A) q) τ
  · obtain ⟨σ, hσ, τ, hτ, he⟩ := hmeet
    exact IsStrip.share_of_meet hS ht hp.1 hq hσ hτ he
  have hno : ∀ σ ∈ Set.Icc (0 : ℝ) (hopLen (core A) p), ∀ τ ∈ Set.Icc (l₁ : ℝ) l₂,
      (inner ℝ (J (e α)) (midline (dart (core A) q) τ) : ℝ) = inner ℝ (J (e α)) (midline (dart (core A) p) σ) →
      (inner ℝ (e α) (midline (dart (core A) q) τ) : ℝ) ≠ inner ℝ (e α) (midline (dart (core A) p) σ) := by
    intro σ hσ τ hτ h1 h2
    refine hmeet ⟨σ, hσ, τ, ⟨hl0.trans hτ.1, hτ.2.trans hl₂'⟩, ?_⟩
    rw [frame α (midline (dart (core A) p) σ), frame α (midline (dart (core A) q) τ), h1, h2]
  have hq0 : midline (dart (core A) p) 0 = mids (core A) p 0 := by
    have := curve_natCast (fun k => midpt (dart (core A) p k)) 0
    rwa [Nat.cast_zero] at this
  have hqm : midline (dart (core A) p) (hopLen (core A) p) = mids (core A) p (hopLen (core A) p) :=
    curve_natCast (fun k => midpt (dart (core A) p k)) _
  have hq1 : midline (dart (core A) q) l₁ = mids (core A) q l₁ := curve_natCast (fun k => midpt (dart (core A) q k)) _
  have hq2 : midline (dart (core A) q) l₂ = mids (core A) q l₂ := curve_natCast (fun k => midpt (dart (core A) q k)) _
  refine IsStrip.share_of_over hS ht hq le_rfl hm0 le_rfl hl0 hl' hl₂' hc ?_ ?_ ?_ ?_
  · refine (strictMonoOn_midline (J (e α)) (dart (core A) q) (hopLen (core A) q) fun k hk => ?_).mono (Set.Icc_subset_Icc hl0 hl₂')
    have h1 := (mids_step hS ht hk).2.2
    rw [hd, ← inner_J_left] at h1
    exact lt_trans (by positivity) h1
  · rw [hq1, hq2]
    exact hover
  · intro τ hτ h1
    rw [cross_J_e, cross_J_e, neg_lt_neg_iff]
    by_contra hcon
    have h2 := lt_of_le_of_ne (not_lt.1 hcon) (hno 0 ⟨le_rfl, hm0⟩ τ hτ h1)
    refine not_mem_interior h hq (hl0.trans hτ.1) (hτ.2.trans hl₂') ?_
    rw [hq0] at h1 h2
    refine mem_interior_of_below h ?_ (side_lt h hp hφ hα) h1 ?_ h2
    · have h3 : mids (core A) p 0 ∈ segment ℝ p.2 p.1 := by
        rw [segment_symm]
        exact Close.midpt_mem_segment p
      exact NearRound.segment_subset hp.2.1 h3
    · have h3 : midline (dart (core A) q) τ ∈ {z : ℝ² | (inner ℝ (e α) o : ℝ) < inner ℝ (e α) z} := by
        refine curve_mem (convex_inner_gt (e α) _) (fun j hj1 hj2 => ?_) hτ.1 hτ.2
        have h4 := hhigh j hj1 hj2
        rw [hd, real_inner_comm, inner_sub_right] at h4
        exact sub_pos.1 h4
      rw [inner_sub_right]
      exact sub_pos.2 h3
  · intro τ hτ h1
    rw [cross_J_e, cross_J_e, neg_lt_neg_iff]
    by_contra hcon
    have h2 := lt_of_le_of_ne (not_lt.1 hcon) (hno _ ⟨hm0, le_rfl⟩ τ hτ h1).symm
    rw [hqm] at h1 h2
    have he' : IsSide (diamPoints A) (hopEnd (core A) p).2 (hopEnd (core A) p).1 := hp.2.2
    have hd' : (hopEnd (core A) p).1 - (hopEnd (core A) p).2 = J (e φ) := by
      rw [← neg_sub (hopEnd (core A) p).2, hopEnd_sub, neg_sub, hφ]
    obtain ⟨-, b2, b3⟩ := supportFn_side he' hd'
    have c2 : inner ℝ (e φ) (mids (core A) p (hopLen (core A) p)) = (inner ℝ (e φ) (hopEnd (core A) p).2 : ℝ) := by
      unfold mids
      rw [hp.1.dart_hopLen]
      exact inner_midpt b2
    have h3 := b3 _ (midline_mem_hull h hq (hl0.trans hτ.1) (hτ.2.trans hl₂'))
    rw [← c2] at h3
    set y := midline (dart (core A) q) τ
    set z := mids (core A) p (hopLen (core A) p)
    have h4 := frame α (y - z)
    have h5 : inner ℝ (J (e α)) (y - z) = (0 : ℝ) := by rw [inner_sub_right, h1, sub_self]
    rw [h5, zero_smul, add_zero] at h4
    have h6 : inner ℝ (e φ) (y - z) = (inner ℝ (e α) (y - z) : ℝ) * Real.cos (φ - α) := by
      conv_lhs => rw [h4]
      rw [real_inner_smul_right, inner_e_e]
    have h7 : 0 < Real.cos (φ - α) := lt_of_lt_of_le (by positivity) (cos_ge hα)
    have h8 : (0 : ℝ) < inner ℝ (e α) (y - z) := by
      rw [inner_sub_right]
      linarith
    have h9 := mul_pos h8 h7
    rw [← h6, inner_sub_right] at h9
    linarith

/-- The place where a connecting strip crosses `q` is within `K + 3/2` of the first corner of its side. -/
theorem place_near {p q : ℝ² × ℝ²} (hp : IsConn A X p) (hq : IsStrip (core A) q) {K k l : ℕ} (hK : hopLen (core A) p ≤ K)
    (hk : k < hopLen (core A) p) (hl : l < hopLen (core A) q) (he : rhombAt (core A) p k = rhombAt (core A) q l)
    (hd : mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1) : ‖mids (core A) q l - p.2‖ ≤ K + 3 / 2 := by
  have h1 := (crossing_facts (lex_sepCore h.lex) (lex_triCore h.lex) hp.1 hq hk hl he hd).2.1
  have h2 := near_corner h hp hK (σ := k) (Nat.cast_nonneg _) (by exact_mod_cast hk.le)
  have h3 : midline (dart (core A) p) k = mids (core A) p k := curve_natCast (fun k => midpt (dart (core A) p k)) _
  rw [h3] at h2
  rw [norm_sub_rev] at h1
  have h4 := norm_add_le (mids (core A) q l - mids (core A) p k) (mids (core A) p k - p.2)
  rw [sub_add_sub_cancel] at h4
  linarith

end InRing

/-- Along the cell between two sides whose normals are within 30° of `α` the corners advance by at least 17/20 per side. -/
theorem corners_advance {X : Finset ℝ²} {o : ℝ²} {R ε α : ℝ} {v : ℕ → ℝ²} {φ : ℕ → ℝ} (hW : Walk X o R ε v φ) {i₁ i₂ : ℕ}
    (h1 : |φ i₁ - α| ≤ Real.pi / 6) (h2 : |φ i₂ - α| ≤ Real.pi / 6) {i : ℕ} (hi : i₁ ≤ i) : ∀ j, i ≤ j → j ≤ i₂ →
      17 / 20 * ((j : ℝ) - i) ≤ inner ℝ (J (e α)) (v j) - inner ℝ (J (e α)) (v i) := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro _
    rw [sub_self, sub_self, mul_zero]
  | succ j hij ih =>
    intro hj
    have h3 := ih (by omega)
    have h4 := hW.mono (hi.trans hij)
    have h5 := hW.mono (show j ≤ i₂ by omega)
    have h6 : |φ j - α| ≤ Real.pi / 6 := abs_le.2 ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h2).2]⟩
    have h7 : (inner ℝ (J (e α)) (v (j + 1) - v j) : ℝ) = Real.cos (φ j - α) := by
      rw [hW.dir j, inner_J_J, real_inner_comm, inner_e_e]
    rw [inner_sub_right] at h7
    have h8 := cos_ge h6
    have h9 := sqrt_three_gt
    push_cast
    linarith

end StripsBetween

open StripsThick StripsRev StripsBetween in
/-- **(1.36):** a connecting strip between two others that cross the inner strip `q`, not too near them, crosses it too. -/
theorem stripBetween : StripBetween := by
  obtain ⟨R₁, hT⟩ := stripThick
  intro K
  refine ⟨4 * K + 20, max R₁ (2 * K + 10), 1, one_pos, ?_⟩
  intro n A X o R δ ε v φ h hR _ _ hK hW q α i₁ i i₂ hd hi₁ hi₂ hα₁ hα₂ hq₁ hq₂ hp
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR₂ : 2 * (K : ℝ) + 10 ≤ R := (le_max_right _ _).trans hR
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hlen : ∀ j, IsConn A X (v (j + 1), v j) → hopLen (core A) (v (j + 1), v j) ≤ K := by
    intro j hj
    rw [← (hT n A X o R δ h hR₁ _ (φ j) hj (hW.dir j)).2.2]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hK
  obtain ⟨hqi, c₁, -, k₁, hk₁, l₁, hl₁, he₁, hd₁⟩ := Finset.mem_filter.1 hq₁
  obtain ⟨-, c₂, -, k₂, hk₂, l₂, hl₂, he₂, hd₂⟩ := Finset.mem_filter.1 hq₂
  have hq := (mem_innerStrips.1 hqi).1
  have hJ : ‖J (e α)‖ = 1 := by rw [norm_J, norm_e]
  have hproj : ∀ {x y : ℝ²} {r : ℝ}, ‖x - y‖ ≤ r → |(inner ℝ (J (e α)) x : ℝ) - inner ℝ (J (e α)) y| ≤ r := by
    intro x y r hxy
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hJ, one_mul]
    exact hxy
  have n₁ := abs_le.1 (hproj (place_near h c₁ hq (hlen _ c₁) hk₁ hl₁ he₁ hd₁))
  have n₂ := abs_le.1 (hproj (place_near h c₂ hq (hlen _ c₂) hk₂ hl₂ he₂ hd₂))
  have a₁ := corners_advance hW hα₁ hα₂ le_rfl i (by omega) (by omega)
  have a₂ := corners_advance hW hα₁ hα₂ (show i₁ ≤ i by omega) i₂ (by omega) le_rfl
  have b₁ : (i₁ : ℝ) + (4 * K + 20) ≤ i := by exact_mod_cast hi₁
  have b₂ : (i : ℝ) + (4 * K + 20) ≤ i₂ := by exact_mod_cast hi₂
  simp only at n₁ n₂
  have hl : l₁ ≤ l₂ := by
    by_contra hcon
    push Not at hcon
    have h1 := cross_mids_lt hS ht hcon hl₁.le
    rw [hd, ← inner_J_left, inner_sub_right] at h1
    have h2 : (l₂ : ℝ) < l₁ := by exact_mod_cast hcon
    have h3 : 0 < ((l₁ : ℝ) - l₂) * (√3 / 2) := mul_pos (by linarith) (by positivity)
    linarith [n₁.1, n₁.2, n₂.1, n₂.2]
  have hα : |φ i - α| ≤ Real.pi / 6 := by
    have h1 := hW.mono (show i₁ ≤ i by omega)
    have h2 := hW.mono (show i ≤ i₂ by omega)
    exact abs_le.2 ⟨by linarith [(abs_le.1 hα₁).1], by linarith [(abs_le.1 hα₂).2]⟩
  have hhigh : ∀ j, l₁ ≤ j → j ≤ l₂ → 0 < inner ℝ (mids (core A) q j - o) (q.2 - q.1) := by
    intro j h1 h2
    have h3 := height_stays h hq hK (by linarith) hl₂.le (pos_high h c₁ hq hk₁ hl₁ he₁ hd₁) j h1 h2
    linarith
  have hshare := share h hp hq (hW.dir i) hα hd hl hl₂.le (fun σ hσ => by
    have h1 := abs_le.1 (hproj (near_corner h hp (hlen _ hp) hσ.1 hσ.2))
    simp only at h1
    constructor <;> linarith [h1.1, h1.2, n₁.1, n₁.2, n₂.1, n₂.2]) hhigh
  obtain ⟨k, hk, l, hl', he⟩ := hshare
  have he' : rhombAt (core A) (v (i + 1), v i) k = rhombAt (core A) q l := he
  have hcos : √3 / 2 ≤ inner ℝ (e (φ i)) (q.2 - q.1) := by
    rw [hd, inner_e_e]
    exact cos_ge hα
  have hs0 : (0 : ℝ) < √3 / 2 := by positivity
  have hstep := (mids_step hS ht hk).2.2
  rw [cross_dir (hW.dir i)] at hstep
  have hne : stripEdges (core A) (v (i + 1), v i) ≠ stripEdges (core A) q := by
    intro hee
    have h1 := abs_inner_eq_one hS ht hp.1 hq hee
    have h2 : (v (i + 1), v i).2 - (v (i + 1), v i).1 = -J (e (φ i)) := by rw [← hW.dir i, neg_sub]
    rw [h2, hd, inner_neg_left, abs_neg, inner_J_left, cross_e_e, ← neg_sub, Real.sin_neg, abs_neg] at h1
    have h3 := sin_le hα
    linarith
  have hdir : mids (core A) (v (i + 1), v i) (k + 1) - mids (core A) (v (i + 1), v i) k = q.2 - q.1 := by
    rcases step_of_share hS ht hp.1 hq hne hk hl' he' with h1 | h1
    · exact h1
    · exfalso
      rw [h1, inner_neg_right] at hstep
      linarith
  exact Finset.mem_filter.2 ⟨hqi, hp, hqi, k, hk, l, hl', he', hdir⟩

end E99Hoop.Corner
