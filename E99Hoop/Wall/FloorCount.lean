module

public import E99Hoop.Wall.FloorWave
public import E99Hoop.Interfaces.WallCosts

@[expose] public section

/-!
# The floor of `c_*`, 4: area and number of the triangles of the family, and one level (Lean push HWALL, helper L)

* `area_le`: the family covers at most `(N + 4)(D + 5h + 1/4) + √3/4`, `h = √3/2`: above the line `-D` it lies in a rectangle, and the triangles that reach below this line
  have half their area there and a middle corner on it (two for each site, the sites of a line are `√3` apart).
* `card_ge`: the family has at least `2 n + 9 (N - 6) - 40 (D + 1)` triangles, `n` the number of points over the stretch down to depth `D`: count by middle corners.
* `level`: `(√3/2) n ≤ N (D + 1/4 + √3/4 - b) + C (D + 1)`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Floor

noncomputable section

variable {M : Set ℝ²} {o : ℝ²} {D₁ s N D : ℝ} {A : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

/-- The family stays below the row 5. -/
theorem fam_top (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD0 : 0 ≤ D) {T : Finset ℝ²} (hT : T ∈ fam 𝒯 s N D) {v : ℝ²} (hv : v ∈ T) :
    v 1 ≤ 5 * (√3 / 2) := by
  have h30 := s3_pos
  have hlo := s3_lo
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hb, hvM, -⟩ := fam_vertex ht hD0 hT hv
  obtain ⟨j, hj⟩ := up_height hF hvM (by linarith)
  have hj6 : 5 < j := by
    rw [hj] at hlt
    have : (5 : ℝ) < j := lt_of_mul_lt_mul_right hlt (by positivity)
    exact_mod_cast this
  obtain ⟨k, hk, h1⟩ := up_struct hF ht (fam_sub hT) hv hb (by linarith)
  have h2 := (mem_fam.1 hT).2.2.2.2
  rw [(cen_up hk h1).2, hj, cen_up_int] at h2
  interval_cases k <;> simp only [uy] at h2 <;> omega

/-- A triangle of the family that reaches below the line `-D`: two forms only. -/
theorem fam_low (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) (hl : OnLine o D) {T : Finset ℝ²} (hT : T ∈ fam 𝒯 s N D) {v : ℝ²}
    (hv : v ∈ T) (hv1 : v 1 < -D) :
    v 1 = -D - 1 / 2 ∧ ∃ k < 2, TriOf T v (nbr (π / 6) v k) (nbr (π / 6) v (k + 1)) := by
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  obtain ⟨hb, hvM, -⟩ := fam_vertex ht hD0 hT hv
  obtain ⟨j, hj⟩ := low_height hF hl hvM (by linarith)
  obtain ⟨k, hk, h1⟩ := low_struct hF ht (fam_sub hT) hv hb (by linarith)
  have h2 := (mem_fam.1 hT).2.2.2.1
  rw [(cen_low hk h1).2, hj] at h2
  have j0 : j < 0 := by
    have : (j : ℝ) < 0 := by linarith
    exact_mod_cast this
  have h3 : -3 < 2 * (3 * j + (ly k + ly (k + 1))) := by
    have : (-3 : ℝ) < 2 * (3 * j + ((ly k + ly (k + 1) : ℤ) : ℝ)) := by linarith
    exact_mod_cast this
  have h4 : j = -1 ∧ k < 2 := by
    interval_cases k <;> simp only [ly] at h3 <;> omega
  obtain ⟨rfl, hk2⟩ := h4
  refine ⟨by rw [hj]; push_cast; ring, k, hk2, h1⟩

/-- Barycentric coordinates in a triangle. -/
theorem exists_comb {T : Finset ℝ²} {a b c z : ℝ²} (h : TriOf T a b c) (hz : z ∈ convexHull ℝ (T : Set ℝ²)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • a + β • b + γ • c := by
  obtain ⟨h1, h2, h3⟩ := h.mem_hull.1 hz
  obtain ⟨h4, h5⟩ := eq_bary h.2.ne' z
  exact ⟨_, _, _, div_nonneg h2 h.2.le, div_nonneg h3 h.2.le, div_nonneg h1 h.2.le, h5, h4⟩

theorem comb_le {α β γ x y z m : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (h : α + β + γ = 1) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m) :
    α * x + β * y + γ * z ≤ m := by
  have : α * x + β * y + γ * z ≤ α * m + β * m + γ * m := by gcongr
  calc _ ≤ _ := this
    _ = (α + β + γ) * m := by ring
    _ = m := by rw [h, one_mul]

/-- The hull lies between bounds of the corners. -/
theorem hull_le {T : Finset ℝ²} {a b c z : ℝ²} (h : TriOf T a b c) (hz : z ∈ convexHull ℝ (T : Set ℝ²)) (i : Fin 2) {l m : ℝ}
    (hl : ∀ v ∈ T, l ≤ v i) (hm : ∀ v ∈ T, v i ≤ m) : l ≤ z i ∧ z i ≤ m := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5⟩ := exists_comb h hz
  have hzi : z i = α * a i + β * b i + γ * c i := by
    rw [h5]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hzi]
  refine ⟨?_, comb_le h1 h2 h3 h4 (hm a h.ha) (hm b h.hb) (hm c h.hc)⟩
  have := comb_le h1 h2 h3 h4 (neg_le_neg (hl a h.ha)) (neg_le_neg (hl b h.hb)) (neg_le_neg (hl c h.hc))
  linarith

/-- Half of a triangle with one vertical side: the part below its middle corner `p`. -/
theorem half_volume {S : Set ℝ²} {v p q : ℝ²} (hp1 : p 1 = v 1 + 1 / 2) (hq0 : q 0 = v 0) (hq1 : q 1 = v 1 + 1) (hp0 : |p 0 - v 0| = √3 / 2)
    (hS : ∀ z ∈ S, ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • v + β • p + γ • q) :
    volume (S ∩ {z : ℝ² | z 1 < v 1 + 1 / 2}) ≤ ENNReal.ofReal (√3 / 8) := by
  set m : ℝ² := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • q with hm
  have hsub : S ∩ {z : ℝ² | z 1 < v 1 + 1 / 2} ⊆ convexHull ℝ ({v, p, m} : Set ℝ²) := by
    rintro z ⟨hz, hz1⟩
    obtain ⟨α, β, γ, h1, h2, h3, h4, h5⟩ := hS z hz
    have hz1' : z 1 < v 1 + 1 / 2 := hz1
    have h6 : z 1 = α * v 1 + β * p 1 + γ * q 1 := by
      rw [h5]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h7 : γ < α := by
      rw [h6, hp1, hq1] at hz1'
      have : (α + β + γ) * v 1 + β / 2 + γ < v 1 + 1 / 2 := by linarith
      rw [h4] at this
      linarith
    have h8 : z = (α - γ) • v + β • p + (2 * γ) • m := by
      rw [h5, hm]
      module
    have hs := subset_convexHull ℝ ({v, p, m} : Set ℝ²)
    rw [h8]
    exact comb3_mem (convex_convexHull ℝ _) (hs (by simp)) (hs (by simp)) (hs (by simp)) (by linarith) h2 (by linarith) (by linarith)
  refine (measure_mono hsub).trans ?_
  rw [volume_convexHull_tri]
  apply ENNReal.ofReal_le_ofReal
  have e1 : cross (p - v) (m - v) = (p 0 - v 0) * (1 / 2) := by
    simp only [cross, hm, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1, hq0, hq1]
    ring
  rw [triArea, e1, abs_mul, hp0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

theorem fam_low_volume {T : Finset ℝ²} {v : ℝ²} (hv1 : v 1 = -D - 1 / 2) {k : ℕ} (hk : k < 2)
    (h : TriOf T v (nbr (π / 6) v k) (nbr (π / 6) v (k + 1))) :
    volume (convexHull ℝ (T : Set ℝ²) ∩ {z : ℝ² | z 1 < -D}) ≤ ENNReal.ofReal (√3 / 8) := by
  have h30 := s3_pos
  have hD : -D = v 1 + 1 / 2 := by linarith
  rw [hD]
  interval_cases k
  · obtain ⟨a0, a1⟩ := nbr_low v (by norm_num : 0 < 7)
    obtain ⟨b0, b1⟩ := nbr_low v (by norm_num : 1 < 7)
    simp only [lx, ly] at a0 a1 b0 b1
    push_cast at a0 a1 b0 b1
    refine half_volume (p := nbr (π / 6) v 0) (q := nbr (π / 6) v 1) a1 (by rw [b0]; ring) (by rw [b1]; ring) ?_ fun z hz => exists_comb h hz
    rw [a0, one_mul, add_sub_cancel_left, abs_of_pos (by positivity)]
  · obtain ⟨a0, a1⟩ := nbr_low v (by norm_num : 2 < 7)
    obtain ⟨b0, b1⟩ := nbr_low v (by norm_num : 1 < 7)
    simp only [lx, ly] at a0 a1 b0 b1
    push_cast at a0 a1 b0 b1
    refine half_volume (p := nbr (π / 6) v 2) (q := nbr (π / 6) v 1) a1 (by rw [b0]; ring) (by rw [b1]; ring) ?_ fun z hz => ?_
    · rw [a0, add_sub_cancel_left, neg_one_mul, abs_neg, abs_of_pos (by positivity)]
    · obtain ⟨α, β, γ, h1, h2, h3, h4, h5⟩ := exists_comb h hz
      exact ⟨α, γ, β, h1, h3, h2, by linarith, by rw [h5]; abel⟩

/-- Sites on one line along the wall are `√3` apart, so there are few. -/
theorem line_card {F : Finset ℝ²} {x W y : ℝ} (hW : 0 ≤ W) (h : ∀ p ∈ F, p ∈ unitLattice (π / 6) o ∧ p 1 = y ∧ x ≤ p 0 ∧ p 0 ≤ x + W) :
    (F.card : ℝ) ≤ W / √3 + 1 := by
  have h30 := s3_pos
  have h1 : F.card ≤ (Finset.range (⌊W / √3⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⌊(p 0 - x) / √3⌋₊) ?_ ?_
    · intro p hp
      obtain ⟨-, -, h3, h4⟩ := h p hp
      refine Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)))
      gcongr
      linarith
    · intro p hp q hq hpq
      obtain ⟨p1, p2, p3, -⟩ := h p hp
      obtain ⟨q1, q2, q3, -⟩ := h q hq
      obtain ⟨a, b, a0, a1⟩ := mem_L1.1 p1
      obtain ⟨c, d, c0, c1⟩ := mem_L1.1 q1
      have hpq' : ⌊(p 0 - x) / √3⌋₊ = ⌊(q 0 - x) / √3⌋₊ := hpq
      have e1 := Nat.floor_le (show 0 ≤ (p 0 - x) / √3 from div_nonneg (by linarith) h30.le)
      have e2 := Nat.lt_floor_add_one ((p 0 - x) / √3)
      have e3 := Nat.floor_le (show 0 ≤ (q 0 - x) / √3 from div_nonneg (by linarith) h30.le)
      have e4 := Nat.lt_floor_add_one ((q 0 - x) / √3)
      rw [hpq'] at e1 e2
      have e5 : (p 0 - x) / √3 - (q 0 - x) / √3 = ((a : ℝ) - c) / 2 := by
        rw [a0, c0]
        field_simp
        ring
      have e6 : ((a : ℝ) - c) = 2 * (d - b) := by linarith
      have e7 : a - c = 2 * (d - b) := by exact_mod_cast e6
      have e8 : ((a - c : ℤ) : ℝ) < 2 := by push_cast; linarith
      have e9 : (-2 : ℝ) < ((a - c : ℤ) : ℝ) := by push_cast; linarith
      have e10 : a - c < 2 := by exact_mod_cast e8
      have e11 : -2 < a - c := by exact_mod_cast e9
      have hac : a = c := by omega
      apply ext2
      · rw [a0, c0, hac]
      · rw [p2, q2]
  rw [Finset.card_range] at h1
  have h2 : (F.card : ℝ) ≤ (⌊W / √3⌋₊ : ℝ) + 1 := by exact_mod_cast h1
  linarith [Nat.floor_le (show 0 ≤ W / √3 by positivity)]

theorem rect_volume (x y a c : ℝ) (ha : 0 ≤ a) :
    volume {z : ℝ² | (x ≤ z 0 ∧ z 0 ≤ x + a) ∧ (y ≤ z 1 ∧ z 1 ≤ y + c)} = ENNReal.ofReal (a * c) := by
  have c0 : Continuous fun z : ℝ² => z 0 := by fun_prop
  have c1 : Continuous fun z : ℝ² => z 1 := by fun_prop
  have hm : MeasurableSet {z : ℝ² | (x ≤ z 0 ∧ z 0 ≤ x + a) ∧ (y ≤ z 1 ∧ z 1 ≤ y + c)} :=
    ((measurableSet_le measurable_const c0.measurable).inter (measurableSet_le c0.measurable measurable_const)).inter
      ((measurableSet_le measurable_const c1.measurable).inter (measurableSet_le c1.measurable measurable_const))
  rw [← mp_coords.measure_preimage hm.nullMeasurableSet]
  have : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) ⁻¹' {z : ℝ² | (x ≤ z 0 ∧ z 0 ≤ x + a) ∧ (y ≤ z 1 ∧ z 1 ≤ y + c)} =
      Set.Icc x (x + a) ×ˢ Set.Icc y (y + c) := by
    ext p
    change ((x ≤ p.1 ∧ p.1 ≤ x + a) ∧ (y ≤ p.2 ∧ p.2 ≤ y + c)) ↔ _
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul ha]

open Classical in
/-- **The area of the family.** -/
theorem area_le (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) (hl : OnLine o D) (hN : 0 ≤ N) :
    ∑ T ∈ fam 𝒯 s N D, triVol T ≤ (N + 4) * (D + 5 * (√3 / 2) + 1 / 4) + √3 / 4 := by
  have h30 := s3_pos
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  set 𝒮 := fam 𝒯 s N D with h𝒮
  set B := 𝒮.filter fun T => ∃ v ∈ T, v 1 < -D with hB
  set R : Set ℝ² := {z | (s - 2 ≤ z 0 ∧ z 0 ≤ s - 2 + (N + 4)) ∧ (-D ≤ z 1 ∧ z 1 ≤ -D + (D + 5 * (√3 / 2)))} with hR
  have hsub : (⋃ T ∈ 𝒮, convexHull ℝ (T : Set ℝ²)) ⊆ R ∪ ⋃ T ∈ B, (convexHull ℝ (T : Set ℝ²) ∩ {z : ℝ² | z 1 < -D}) := by
    intro z hz
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨a, b, c, h1⟩ := ht.del.exists_triOf (fam_sub hT)
    by_cases hz1 : z 1 < -D
    · right
      refine Set.mem_iUnion₂.2 ⟨T, Finset.mem_filter.2 ⟨hT, ?_⟩, hzT, hz1⟩
      by_contra hcon
      push Not at hcon
      have := (hull_le h1 hzT 1 (l := -D) (m := 5 * (√3 / 2)) hcon fun v hv => fam_top hF ht hD0 hT hv).1
      linarith
    · left
      have h2 := hull_le h1 hzT 0 (l := s - 2) (m := s + N + 2) (fun v hv => by linarith [(fam_vertex ht hD0 hT hv).2.2.1])
        (fun v hv => by linarith [(fam_vertex ht hD0 hT hv).2.2.2.1])
      have h3 := hull_le h1 hzT 1 (l := -D - 19 / 12) (m := 5 * (√3 / 2)) (fun v hv => (fam_vertex ht hD0 hT hv).2.2.2.2.1.le)
        (fun v hv => fam_top hF ht hD0 hT hv)
      exact ⟨⟨h2.1, by linarith [h2.2]⟩, not_lt.1 hz1, by linarith [h3.2]⟩
  -- the triangles that reach below the line
  have hBc : (B.card : ℝ) ≤ 2 * ((N + 4) / √3 + 1) := by
    set L := A.filter fun v => v ∈ unitLattice (π / 6) o ∧ v 1 = -D - 1 / 2 ∧ s - 2 ≤ v 0 ∧ v 0 ≤ s - 2 + (N + 4) with hL
    have hLc : (L.card : ℝ) ≤ (N + 4) / √3 + 1 := line_card (o := o) (x := s - 2) (y := -D - 1 / 2) (by linarith) fun p hp => (Finset.mem_filter.1 hp).2
    have hBL : B ⊆ (L ×ˢ Finset.range 2).image fun t : ℝ² × ℕ => ({t.1, nbr (π / 6) t.1 t.2, nbr (π / 6) t.1 (t.2 + 1)} : Finset ℝ²) := by
      intro T hT
      obtain ⟨hT1, v, hv, hv1⟩ := Finset.mem_filter.1 hT
      obtain ⟨g1, k, hk, g2⟩ := fam_low hF ht hD hl hT1 hv hv1
      obtain ⟨-, hvM, g3, g4, -⟩ := fam_vertex ht hD0 hT1 hv
      refine Finset.mem_image.2 ⟨(v, k), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨(ht.del.dtri (fam_sub hT1)).sub hv,
        (hF.low v (by linarith)).1 hvM, g1, by linarith, by linarith⟩, Finset.mem_range.2 hk⟩, ?_⟩
      apply Finset.coe_injective
      rw [g2.1]
      simp
    have h1 := (Finset.card_le_card hBL).trans Finset.card_image_le
    rw [Finset.card_product, Finset.card_range] at h1
    have h2 : (B.card : ℝ) ≤ L.card * 2 := by exact_mod_cast h1
    linarith
  have hvol : volume (⋃ T ∈ 𝒮, convexHull ℝ (T : Set ℝ²)) ≤ ENNReal.ofReal ((N + 4) * (D + 5 * (√3 / 2)) + B.card * (√3 / 8)) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · rw [hR, rect_volume _ _ _ _ (by linarith)]
    · refine (measure_biUnion_finset_le _ _).trans ?_
      have h1 : ∀ T ∈ B, volume (convexHull ℝ (T : Set ℝ²) ∩ {z : ℝ² | z 1 < -D}) ≤ ENNReal.ofReal (√3 / 8) := by
        intro T hT
        obtain ⟨hT1, v, hv, hv1⟩ := Finset.mem_filter.1 hT
        obtain ⟨g1, k, hk, g2⟩ := fam_low hF ht hD hl hT1 hv hv1
        exact fam_low_volume g1 hk g2
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [ht.del.sum_triVol_sub fam_sub]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  have h2 : (B.card : ℝ) * (√3 / 8) ≤ 2 * ((N + 4) / √3 + 1) * (√3 / 8) := by gcongr
  have h3 : 2 * ((N + 4) / √3 + 1) * (√3 / 8) = (N + 4) / 4 + √3 / 4 := by
    field_simp
    ring
  linarith

/-- The triangle entered from a point over the inner part of the stretch, in a nearly horizontal direction, belongs to the family. -/
theorem enters_fam (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) (hl : OnLine o D) {v d : ℝ²} (hvA : v ∈ A) (h0 : s + 2 ≤ v 0)
    (h0' : v 0 < s + N - 2) (h1 : -D ≤ v 1) (h1' : v 1 ≤ 4 * (√3 / 2)) (hg : GenDir A d)
    (hd : (0 < d 0 ∧ -d 0 < 2 * d 1 ∧ 2 * d 1 < d 0) ∨ (d 0 < 0 ∧ d 0 < 2 * d 1 ∧ 2 * d 1 < -d 0)) : ∃ T ∈ fam 𝒯 s N D, Enters T v d := by
  have h30 := s3_pos
  have hlo := s3_lo
  have hhi := s3_hi
  have hp := hF.pos
  have hb : v ∈ box s N D := ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hvM := ht.sub v hvA
  have hball : Metric.closedBall v (1 / 20) ⊆ convexHull ℝ (A : Set ℝ²) := closedBall_subset_hull_of_cover fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hF.cov x
    refine ⟨y, ht.near v hb y hy ?_, hxy⟩
    rw [dist_comm] at hxy
    linarith [dist_triangle y x v]
  obtain ⟨T, hT, hTv⟩ := (ht.del.exists_enters_iff hg hvA).2 (by
    obtain ⟨η, hη, hmv⟩ := exists_move Metric.isOpen_ball (Metric.mem_ball_self (x := v) (by norm_num : (0 : ℝ) < 1 / 20)) d
    exact ⟨η, hη, hball (Metric.ball_subset_closedBall (hmv η (by rw [abs_of_pos hη])))⟩)
  refine ⟨T, ?_, hTv⟩
  obtain ⟨p, q, k1, k2, k3⟩ := hTv
  obtain ⟨n0, n1⟩ := cen_near k1 (ht.adm_vertex hT k1.ha hb) k1.ha
  rw [abs_le] at n0 n1
  refine mem_fam.2 ⟨hT, by linarith [n0.1], by linarith [n0.2], ?_, ?_⟩
  · by_cases hv : v 1 < -D + 2
    · obtain ⟨j, hj⟩ := low_height hF hl hvM (by linarith)
      obtain ⟨k, hk, s1⟩ := low_struct hF ht hT k1.ha hb (by linarith)
      have j0 : 0 ≤ j := by
        have : (0 : ℝ) ≤ j := by linarith
        exact_mod_cast this
      rw [(cen_low hk s1).2, hj]
      have key : -3 < 2 * (3 * j + (ly k + ly (k + 1))) := by
        obtain ⟨u1, u2⟩ := k1.unique_first s1
        rcases (show k = 3 ∨ k = 4 ∨ (k ≠ 3 ∧ k ≠ 4) by omega) with rfl | rfl | ⟨hk3, hk4⟩
        · exfalso
          obtain ⟨a0, a1⟩ := nbr_low v (by norm_num : 3 < 7)
          obtain ⟨b0, b1⟩ := nbr_low v (by norm_num : 3 + 1 < 7)
          simp only [lx, ly] at a0 a1 b0 b1
          push_cast at a0 a1 b0 b1
          simp only [cross, PiLp.sub_apply, ← u1, ← u2, a0, a1, b0, b1] at k2 k3
          rcases hd with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
          · linarith
          · nlinarith
        · exfalso
          obtain ⟨a0, a1⟩ := nbr_low v (by norm_num : 4 < 7)
          obtain ⟨b0, b1⟩ := nbr_low v (by norm_num : 4 + 1 < 7)
          simp only [lx, ly] at a0 a1 b0 b1
          push_cast at a0 a1 b0 b1
          simp only [cross, PiLp.sub_apply, ← u1, ← u2, a0, a1, b0, b1] at k2 k3
          rcases hd with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
          · nlinarith
          · linarith
        · interval_cases k <;> simp only [ly] <;> omega
      have key' : (-3 : ℝ) < 2 * (3 * j + ((ly k + ly (k + 1) : ℤ) : ℝ)) := by exact_mod_cast key
      linarith
    · linarith [n1.1]
  · by_cases hv : 3 ≤ v 1
    · obtain ⟨j, hj⟩ := up_height hF hvM (by linarith)
      obtain ⟨k, hk, s1⟩ := up_struct hF ht hT k1.ha hb hv
      have j4 : j ≤ 4 := by
        rw [hj] at h1'
        have : (j : ℝ) ≤ 4 := le_of_mul_le_mul_right h1' (by positivity)
        exact_mod_cast this
      rw [(cen_up hk s1).2, hj, cen_up_int]
      interval_cases k <;> simp only [uy] <;> omega
    · by_cases hv0 : 0 ≤ v 1
      · obtain ⟨j, hj⟩ := up_height hF hvM hv0
        have j3 : j ≤ 3 := by
          by_contra hlt
          have : (4 : ℝ) ≤ j := by exact_mod_cast (by omega : 4 ≤ j)
          nlinarith
        have j3' : (j : ℝ) ≤ 3 := by exact_mod_cast j3
        have : v 1 ≤ 3 * (√3 / 2) := by
          rw [hj]
          gcongr
        linarith [n1.2]
      · linarith [n1.2]

/-- The points of the finite part over the stretch, down to depth `D`. -/
def pts (A : Finset ℝ²) (s N D : ℝ) : Finset ℝ² := by
  classical exact A.filter fun p => s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0

theorem mem_pts {p : ℝ²} : p ∈ pts A s N D ↔ p ∈ A ∧ s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0 := by
  classical
  exact Finset.mem_filter

/-- The sites of row `r` over the inner part of the stretch. -/
def rowSites (s N : ℝ) (r : ℕ) : Finset ℝ² := by
  classical exact (Finset.Icc ⌈s + 2 - r / 2⌉ ⌊s + N - 3 - r / 2⌋).image (rowPt r)

theorem mem_rowSites {r : ℕ} {p : ℝ²} (h : p ∈ rowSites s N r) :
    p ∈ unitLattice 0 0 ∧ p 1 = r * (√3 / 2) ∧ s + 2 ≤ p 0 ∧ p 0 ≤ s + N - 3 := by
  classical
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨m1, m2⟩ := Finset.mem_Icc.1 hm
  have m1' := Int.ceil_le.1 m1
  have m2' := Int.le_floor.1 m2
  refine ⟨rowPt_mem r m, rowPt_one r m, ?_, ?_⟩ <;> rw [rowPt_zero] <;> linarith

theorem card_rowSites (s N : ℝ) (r : ℕ) : N - 6 ≤ ((rowSites s N r).card : ℝ) := by
  classical
  rw [rowSites, Finset.card_image_of_injective _ (rowPt_inj r)]
  have := card_ints (s + 2 - r / 2) (s + N - 3 - r / 2)
  linarith

/-- **The number of triangles of the family.** -/
theorem card_ge (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) (hl : OnLine o D) :
    2 * ((pts A s N D).card : ℝ) + 9 * (N - 6) - 40 * (D + 1) ≤ ((fam 𝒯 s N D).card : ℝ) := by
  classical
  have h30 := s3_pos
  have hlo := s3_lo
  have hhi := s3_hi
  have hp := hF.pos
  have hD0 : 0 ≤ D := by linarith
  have hAs : Sep (A : Set ℝ²) := hF.sep.mono fun y hy => ht.sub y (Finset.mem_coe.1 hy)
  -- a direction
  have hUo : IsOpen {d : ℝ² | 0 < d 1 ∧ 2 * d 1 < d 0} := by
    have c0 : Continuous fun z : ℝ² => z 0 := by fun_prop
    have c1 : Continuous fun z : ℝ² => z 1 := by fun_prop
    exact (isOpen_lt continuous_const c1).inter (isOpen_lt (continuous_const.mul c1) c0)
  obtain ⟨d, ⟨d1, d2⟩, hg⟩ := exists_genDir A hUo ⟨!₂[(3 : ℝ), 1], by
    constructor <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num⟩
  set V := A.filter fun v => s + 2 ≤ v 0 ∧ v 0 < s + N - 2 ∧ -D ≤ v 1 ∧ v 1 ≤ 4 * (√3 / 2) with hV
  have rowA : ∀ r : ℕ, r ≤ 5 → ∀ p ∈ rowSites s N r, p ∈ A := by
    intro r hr p hpr
    obtain ⟨p1, p2, p3, p4⟩ := mem_rowSites hpr
    have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have r5 : (r : ℝ) ≤ 5 := by exact_mod_cast hr
    have r1 : 0 ≤ p 1 := by rw [p2]; positivity
    have r2 : p 1 ≤ 5 * (√3 / 2) := by rw [p2]; gcongr
    exact ht.mem ((hF.up p r1).2 p1) ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcount : V.card + (V ∪ rowSites s N 5).card ≤ (fam 𝒯 s N D).card := by
    refine ht.del.local_le_card fam_sub hg (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨g0, g1, g2, g3, g4⟩ := Finset.mem_filter.1 hv
      exact enters_fam hF ht hD hl g0 g1 g2 g3 g4 hg (Or.inl ⟨by linarith, by linarith, d2⟩)
    · rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨g0, g1, g2, g3, g4⟩ := Finset.mem_filter.1 hv
        refine enters_fam hF ht hD hl g0 g1 g2 g3 g4 hg.neg (Or.inr ?_)
        simp only [PiLp.neg_apply]
        exact ⟨by linarith, by linarith, by linarith⟩
      · obtain ⟨g1, g2, g3, g4⟩ := mem_rowSites hv
        push_cast at g2
        have hb : v ∈ box s N D := ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hvM := ht.sub v (rowA 5 le_rfl v hv)
        obtain ⟨T, hT, hs⟩ := exists_struct ht (up_match hF ht hvM hb (by linarith)) hvM hb 3
        obtain ⟨c0, c1⟩ := cen_up (by norm_num) hs
        simp only [ux, uy] at c0 c1
        push_cast at c0 c1
        refine ⟨T, mem_fam.2 ⟨hT, by rw [c0]; linarith, by rw [c0]; linarith, by rw [c1]; linarith, by rw [c1]; linarith⟩, _, _, hs, ?_, ?_⟩
        · obtain ⟨a0, a1⟩ := nbr_up v (by norm_num : 3 < 7)
          simp only [ux, uy] at a0 a1
          push_cast at a0 a1
          simp only [cross, PiLp.sub_apply, PiLp.neg_apply, a0, a1]
          linarith
        · obtain ⟨a0, a1⟩ := nbr_up v (by norm_num : 3 + 1 < 7)
          simp only [ux, uy] at a0 a1
          push_cast at a0 a1
          simp only [cross, PiLp.sub_apply, PiLp.neg_apply, a0, a1]
          nlinarith
  have hdisj5 : Disjoint V (rowSites s N 5) := by
    rw [Finset.disjoint_left]
    intro v hv hv5
    obtain ⟨-, -, -, -, g4⟩ := Finset.mem_filter.1 hv
    have g2 := (mem_rowSites hv5).2.1
    push_cast at g2
    linarith
  rw [Finset.card_union_of_disjoint hdisj5] at hcount
  -- the points of `V`
  set P₀ := (pts A s N D).filter fun p => s + 2 ≤ p 0 ∧ p 0 < s + N - 2 with hP₀
  set Rw := (Finset.Icc 1 4).biUnion (rowSites s N) with hRw
  have hVge : P₀.card + Rw.card ≤ V.card := by
    have hdis : Disjoint P₀ Rw := by
      rw [Finset.disjoint_left]
      intro v hv hv5
      obtain ⟨r, hr, hv6⟩ := Finset.mem_biUnion.1 hv5
      have g2 := (mem_rowSites hv6).2.1
      have g3 := (mem_pts.1 (Finset.mem_filter.1 hv).1).2.2.2.2
      have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.1 hr).1
      have : 0 < v 1 := by rw [g2]; positivity
      linarith
    rw [← Finset.card_union_of_disjoint hdis]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hv
      obtain ⟨g4, -, -, g5, g6⟩ := mem_pts.1 g1
      exact Finset.mem_filter.2 ⟨g4, g2, g3, g5, by linarith⟩
    · obtain ⟨r, hr, hv6⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨r1, r4⟩ := Finset.mem_Icc.1 hr
      obtain ⟨-, g2, g3, g4⟩ := mem_rowSites hv6
      have r4' : (r : ℝ) ≤ 4 := by exact_mod_cast r4
      have g5 : 0 ≤ v 1 := by rw [g2]; positivity
      have g6 : v 1 ≤ 4 * (√3 / 2) := by rw [g2]; gcongr
      exact Finset.mem_filter.2 ⟨rowA r (by omega) v hv6, g3, by linarith, by linarith, g6⟩
  have hRwc : 4 * (N - 6) ≤ (Rw.card : ℝ) := by
    have : Rw.card = ∑ r ∈ Finset.Icc 1 4, (rowSites s N r).card := by
      refine Finset.card_biUnion fun r _ r' _ hne => ?_
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv hv'
      have g2 := (mem_rowSites hv).2.1
      rw [(mem_rowSites hv').2.1] at g2
      have : (r' : ℝ) = r := mul_right_cancel₀ (by positivity) g2
      exact hne (by exact_mod_cast this.symm)
    rw [this]
    push_cast
    have h1 : ∑ r ∈ Finset.Icc 1 4, (N - 6) ≤ ∑ r ∈ Finset.Icc 1 4, ((rowSites s N r).card : ℝ) :=
      Finset.sum_le_sum fun r _ => card_rowSites s N r
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have hends : ((pts A s N D).card : ℝ) ≤ P₀.card + 10 * (2 * D + 1) := by
    have part : ∀ x : ℝ, (((pts A s N D).filter fun p => x ≤ p 0 ∧ p 0 ≤ x + 2).card : ℝ) ≤ 5 * (2 * D + 1) := by
      intro x
      have hr := card_rect_le (F := (pts A s N D).filter fun p => x ≤ p 0 ∧ p 0 ≤ x + 2)
        (hAs.mono fun y hy => (mem_pts.1 (Finset.mem_filter.1 hy).1).1) (x := x) (y := -D) (a := 2) (c := D) (by norm_num) hD0 (by
          intro p hpp
          obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hpp
          obtain ⟨-, -, -, g4, g5⟩ := mem_pts.1 g1
          exact ⟨g2, g3, g4, by linarith⟩)
      linarith
    have hsub : pts A s N D ⊆ P₀ ∪ (((pts A s N D).filter fun p => s ≤ p 0 ∧ p 0 ≤ s + 2) ∪
        ((pts A s N D).filter fun p => s + N - 2 ≤ p 0 ∧ p 0 ≤ s + N - 2 + 2)) := by
      intro p hpp
      obtain ⟨-, g1, g2, -⟩ := mem_pts.1 hpp
      by_cases k1 : s + 2 ≤ p 0
      · by_cases k2 : p 0 < s + N - 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpp, k1, k2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpp, not_lt.1 k2, by linarith⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpp, g1, by linarith⟩))
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h2 : ((pts A s N D).card : ℝ) ≤ P₀.card + (((pts A s N D).filter fun p => s ≤ p 0 ∧ p 0 ≤ s + 2).card +
        ((pts A s N D).filter fun p => s + N - 2 ≤ p 0 ∧ p 0 ≤ s + N - 2 + 2).card) := by exact_mod_cast h1
    linarith [part s, part (s + N - 2)]
  have h1 : (V.card : ℝ) + (V.card + (rowSites s N 5).card) ≤ (fam 𝒯 s N D).card := by exact_mod_cast hcount
  have h2 : (P₀.card : ℝ) + Rw.card ≤ V.card := by exact_mod_cast hVge
  have h3 := card_rowSites s N 5
  linarith

/-- **One level.** The number of points of a filled set over a stretch, down to the depth `D` of a line of the lattice below. -/
theorem level {b : ℝ} (hw : ExistsWave b) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Set ℝ²) (o : ℝ²) (D₁ s N D : ℝ), Filled M o D₁ → D₁ + 6 ≤ D → OnLine o D → 0 ≤ N →
      √3 / 2 * ((M ∩ {p : ℝ² | s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0}).ncard : ℝ) ≤ N * (D + 1 / 4 + √3 / 4 - b) + C * (D + 1) := by
  obtain ⟨C, hC⟩ := hw
  obtain ⟨Φ, P, hW, hP⟩ := hC 0 0 !₂[(0 : ℝ), -1] (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
    simp)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hW.bdd 0 0 (by rw [dist_self]; norm_num))
  set B := C + 2 * (C / tiltDist (π / 6) 0) with hB
  have hB0 : 0 ≤ B := add_nonneg hC0 (mul_nonneg (by norm_num) (div_nonneg hC0 tilt_pos.le))
  refine ⟨7 * b + B * 34000 + 100, by positivity, fun M o D₁ s N D hF hD hl hN => ?_⟩
  have h30 := s3_pos
  have hhi := s3_hi
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  obtain ⟨A, 𝒯, ht⟩ := exists_tri (s := s) (N := N) (D := D) hF hN hD0
  have hn : (M ∩ {p : ℝ² | s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0}).ncard = (pts A s N D).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    rw [Finset.mem_coe, mem_pts]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨ht.mem h1 ⟨by linarith, by linarith, by linarith, by linarith⟩, h2, h3, h4, h5⟩
    · rintro ⟨h1, h2⟩
      exact ⟨ht.sub p h1, h2⟩
  rw [hn]
  have a1 := wave_le hW hb hP hF ht hD
  have a2 := area_le hF ht hD hl hN
  have a3 := card_ge hF ht hD hl
  have a4 : ∑ T ∈ fam 𝒯 s N D, exF T = ∑ T ∈ fam 𝒯 s N D, triVol T - (fam 𝒯 s N D).card * (√3 / 4) := by
    simp only [exF]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [a4, ← hB] at a1
  have a5 := mul_le_mul_of_nonneg_right a3 (show 0 ≤ √3 / 4 by positivity)
  have a6 : √3 * D ≤ 1.7321 * D := by gcongr
  nlinarith [mul_nonneg hb hD0]

end

end E99Hoop.Floor
