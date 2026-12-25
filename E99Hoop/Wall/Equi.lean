module

public import E99Hoop.Wall.Slides

@[expose] public section

/-!
# The sites of a lattice at a good tilt have the right frequency at every depth (Lemma 4.3 (c), first part)

* `rect_count`: the number of sites in a rectangle is its area over `√3/2`, up to a multiple of its perimeter, uniformly in tilt and position.
* `equidist : Equidist`. No torus and no theorem of Weyl: a lattice vector with a small height `η` carries a strip of depth `η` to the next one, so
  all strips over a long stretch hold nearly the same number of sites; `M` of them make a rectangle.

The unit parallelograms round the sites use `Erdos99Lean.fanLin`, `det_fanLin`, `measurePreserving_coord` (`Erdos99Lean/LBon4Tri.lean`).
The cells `cell`, `exists_cell`, `volume_cell` are from `Interfaces/WallCosts.lean`.
-/

open scoped EuclideanGeometry ENNReal
open Real MeasureTheory

namespace E99Hoop

noncomputable section

namespace Equi

open Slides

/- ### Rectangles and unit parallelograms -/

/-- A half-open rectangle. -/
def box (a b c d : ℝ) : Set ℝ² := {z | (a ≤ z 0 ∧ z 0 < b) ∧ (c ≤ z 1 ∧ z 1 < d)}

theorem box_eq (a b c d : ℝ) : box a b c d = (fun p : ℝ² => (p 0, p 1)) ⁻¹' (Set.Ico a b ×ˢ Set.Ico c d) := rfl

theorem measurableSet_box (a b c d : ℝ) : MeasurableSet (box a b c d) := by
  rw [box_eq]
  exact Erdos99Lean.measurePreserving_coord.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem volume_box (a b c d : ℝ) : volume (box a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [box_eq, Erdos99Lean.measurePreserving_coord.measure_preimage (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]

/-- The half-open unit parallelogram with lowest corner `p`. -/
def para (τ : ℝ) (p : ℝ²) : Set ℝ² := (fun z => -p + z) ⁻¹' (Erdos99Lean.fanLin (e τ) (e (τ + π / 3)) '' box 0 1 0 1)

theorem fan_inj (τ : ℝ) : Function.Injective (Erdos99Lean.fanLin (e τ) (e (τ + π / 3))) := by
  intro v w h
  rw [Erdos99Lean.fanLin_apply, Erdos99Lean.fanLin_apply] at h
  obtain ⟨h0, h1⟩ := lat_coord_unique h
  exact ext2 h0 h1

theorem measurableSet_para (τ : ℝ) (p : ℝ²) : MeasurableSet (para τ p) := by
  have h : MeasurableSet (Erdos99Lean.fanLin (e τ) (e (τ + π / 3)) '' box 0 1 0 1) :=
    (measurableSet_box 0 1 0 1).image_of_continuousOn_injOn
      (LinearMap.continuous_of_finiteDimensional _).continuousOn (fan_inj τ).injOn
  exact (measurable_const_add (-p)) h

theorem volume_para (τ : ℝ) (p : ℝ²) : volume (para τ p) = ENNReal.ofReal (√3 / 2) := by
  have h1 := cross_basis τ
  unfold cross at h1
  rw [para, measure_preimage_add, Measure.addHaar_image_linearMap, volume_box, Erdos99Lean.det_fanLin, h1, abs_of_nonneg (by positivity)]
  norm_num

theorem mem_para {τ : ℝ} {p z : ℝ²} (hz : z ∈ para τ p) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ z = p + (α • e τ + β • e (τ + π / 3)) := by
  obtain ⟨w, ⟨⟨h1, h2⟩, h3, h4⟩, hw⟩ := hz
  refine ⟨w 0, w 1, h1, h2, h3, h4, ?_⟩
  rw [Erdos99Lean.fanLin_apply] at hw
  change _ = -p + z at hw
  rw [hw, add_neg_cancel_left]

theorem norm_of_mem_para {τ : ℝ} {p z : ℝ²} (hz : z ∈ para τ p) : ‖z - p‖ ≤ 2 := by
  obtain ⟨α, β, h1, h2, h3, h4, rfl⟩ := mem_para hz
  rw [add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_e, norm_e, Real.norm_of_nonneg h1, Real.norm_of_nonneg h3]
  linarith

theorem disjoint_para {τ : ℝ} {o p q : ℝ²} (hp : p ∈ unitLattice τ o) (hq : q ∈ unitLattice τ o) (hne : p ≠ q) :
    Disjoint (para τ p) (para τ q) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨α, β, h1, h2, h3, h4, e1⟩ := mem_para hz
  obtain ⟨α', β', h1', h2', h3', h4', e2⟩ := mem_para hz'
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨a', b', rfl⟩ := hq
  have h : ((a : ℝ) + α) • e τ + ((b : ℝ) + β) • e (τ + π / 3) = ((a' : ℝ) + α') • e τ + ((b' : ℝ) + β') • e (τ + π / 3) := by
    have h5 := e1.symm.trans e2
    rw [add_assoc o, add_assoc o] at h5
    have h6 := add_left_cancel h5
    rw [add_smul, add_smul, add_smul, add_smul, add_add_add_comm, h6, add_add_add_comm]
  obtain ⟨ha, hb⟩ := lat_coord_unique h
  have key : ∀ (m n : ℤ) (x y : ℝ), 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → (m : ℝ) + x = n + y → m = n := by
    intro m n x y hx hx' hy hy' hxy
    have k1 : (m : ℝ) < n + 1 := by linarith
    have k2 : (n : ℝ) < m + 1 := by linarith
    have k3 : m < n + 1 := by exact_mod_cast k1
    have k4 : n < m + 1 := by exact_mod_cast k2
    omega
  exact hne (by rw [key a a' α α' h1 h2 h1' h2' ha, key b b' β β' h3 h4 h3' h4' hb])

/- ### Counting -/

theorem depthSites_finite (τ : ℝ) (o : ℝ²) (s N lo hi : ℝ) : (depthSites τ o s N lo hi).Finite := by
  have hb : Bornology.IsBounded {p : ℝ² | (s ≤ p 0 ∧ p 0 < s + N) ∧ lo < -p 1 ∧ -p 1 ≤ hi} := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := (|s| + |N|) + (|lo| + |hi|))).subset ?_
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h5 : |p 0| ≤ |s| + |N| := abs_le.2 ⟨by linarith [neg_abs_le s, abs_nonneg N], by linarith [le_abs_self s, le_abs_self N]⟩
    have h6 : |p 1| ≤ |lo| + |hi| :=
      abs_le.2 ⟨by linarith [le_abs_self hi, abs_nonneg lo], by linarith [neg_abs_le lo, abs_nonneg hi]⟩
    have h7 : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
      rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
      nlinarith [mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
    have h8 := abs_le_of_sq_le_sq' h7 (by positivity)
    linarith [h8.2]
  refine ((sep_unitLattice τ o).finite_inter hb).subset ?_
  rintro p ⟨⟨hp, h1⟩, h2⟩
  exact ⟨hp, h1, h2⟩

/-- The number of sites over the stretch `[s, s + N)` with depth in `(lo, hi]`, as a real number. -/
def cnt (τ : ℝ) (o : ℝ²) (s N lo hi : ℝ) : ℝ := ((depthSites τ o s N lo hi).ncard : ℝ)

theorem cnt_nonneg (τ : ℝ) (o : ℝ²) (s N lo hi : ℝ) : 0 ≤ cnt τ o s N lo hi := Nat.cast_nonneg _

theorem cnt_mono {τ : ℝ} {o : ℝ²} {s N lo hi hi' : ℝ} (h : hi ≤ hi') : cnt τ o s N lo hi ≤ cnt τ o s N lo hi' := by
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ (depthSites_finite _ _ _ _ _ _))
  rintro p ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3.trans h⟩

theorem cnt_add_depth {τ : ℝ} {o : ℝ²} {s N lo mid hi : ℝ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    cnt τ o s N lo hi = cnt τ o s N lo mid + cnt τ o s N mid hi := by
  have h : depthSites τ o s N lo hi = depthSites τ o s N lo mid ∪ depthSites τ o s N mid hi := by
    ext p
    constructor
    · rintro ⟨h3, h4, h5⟩
      rcases le_or_gt (-p 1) mid with h | h
      · exact Or.inl ⟨h3, h4, h⟩
      · exact Or.inr ⟨h3, h, h5⟩
    · rintro (⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩)
      · exact ⟨h3, h4, h5.trans h2⟩
      · exact ⟨h3, h1.trans_lt h4, h5⟩
  have hd : Disjoint (depthSites τ o s N lo mid) (depthSites τ o s N mid hi) := by
    rw [Set.disjoint_left]
    rintro p ⟨-, -, h5⟩ ⟨-, h4, -⟩
    linarith
  rw [cnt, h, Set.ncard_union_eq hd (depthSites_finite _ _ _ _ _ _) (depthSites_finite _ _ _ _ _ _), Nat.cast_add]
  rfl

theorem cnt_add_length {τ : ℝ} {o : ℝ²} {s N N' lo hi : ℝ} (h1 : 0 ≤ N) (h2 : 0 ≤ N') :
    cnt τ o s (N + N') lo hi = cnt τ o s N lo hi + cnt τ o (s + N) N' lo hi := by
  have h : depthSites τ o s (N + N') lo hi = depthSites τ o s N lo hi ∪ depthSites τ o (s + N) N' lo hi := by
    ext p
    constructor
    · rintro ⟨⟨h0, h3, h4⟩, h5⟩
      rcases lt_or_ge (p 0) (s + N) with h | h
      · exact Or.inl ⟨⟨h0, h3, h⟩, h5⟩
      · exact Or.inr ⟨⟨h0, h, by linarith⟩, h5⟩
    · rintro (⟨⟨h0, h3, h4⟩, h5⟩ | ⟨⟨h0, h3, h4⟩, h5⟩)
      · exact ⟨⟨h0, h3, by linarith⟩, h5⟩
      · exact ⟨⟨h0, by linarith, by linarith⟩, h5⟩
  have hd : Disjoint (depthSites τ o s N lo hi) (depthSites τ o (s + N) N' lo hi) := by
    rw [Set.disjoint_left]
    rintro p ⟨⟨-, -, h4⟩, -⟩ ⟨⟨-, h3, -⟩, -⟩
    linarith
  rw [cnt, h, Set.ncard_union_eq hd (depthSites_finite _ _ _ _ _ _) (depthSites_finite _ _ _ _ _ _), Nat.cast_add]
  rfl

/-- A shift by a lattice vector. -/
theorem cnt_shift {τ : ℝ} {o l : ℝ²} (hl : l ∈ latVec τ) (s N lo hi : ℝ) :
    cnt τ o (s + l 0) N (lo - l 1) (hi - l 1) = cnt τ o s N lo hi := by
  have h : depthSites τ o (s + l 0) N (lo - l 1) (hi - l 1) = (fun p => p + l) '' depthSites τ o s N lo hi := by
    ext q
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, h3, h4⟩
      refine ⟨q - l, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, sub_add_cancel _ _⟩
      · rw [sub_eq_add_neg]
        exact add_mem_unitLattice h0 (neg_mem hl)
      all_goals
        rw [PiLp.sub_apply]
        linarith
    · rintro ⟨p, ⟨⟨h0, h1, h2⟩, h3, h4⟩, rfl⟩
      refine ⟨⟨add_mem_unitLattice h0 hl, ?_, ?_⟩, ?_, ?_⟩
      all_goals
        change _ at *
        simp only [PiLp.add_apply]
        linarith
  rw [cnt, h, Set.ncard_image_of_injective _ (add_left_injective l)]
  rfl

end Equi

open Slides Equi

/-- **The sites in a rectangle**: their number is the area over `√3/2`, up to `4·(perimeter)/2 + 16`, for every tilt and position. -/
theorem rect_count (τ : ℝ) (o : ℝ²) (s : ℝ) {N lo hi : ℝ} (hN : 0 ≤ N) (hlo : lo ≤ hi) :
    |√3 / 2 * ((depthSites τ o s N lo hi).ncard : ℝ) - (hi - lo) * N| ≤ 4 * (N + (hi - lo)) + 16 := by
  have h3 : 0 ≤ √3 / 2 := by positivity
  have hfin := depthSites_finite τ o s N lo hi
  set F := hfin.toFinset with hF
  have hcard : (depthSites τ o s N lo hi).ncard = F.card := Set.ncard_eq_toFinset_card _ hfin
  have hmem : ∀ p, p ∈ F ↔ p ∈ depthSites τ o s N lo hi := fun p => Set.Finite.mem_toFinset hfin
  rw [hcard]
  have hc0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have sum_eq : ∑ _p ∈ F, ENNReal.ofReal (√3 / 2) = ENNReal.ofReal (√3 / 2 * F.card) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm (√3 / 2), ENNReal.ofReal_mul hc0, ENNReal.ofReal_natCast]
  -- from above: the parallelograms of the sites are disjoint and lie in a slightly larger rectangle
  have up : √3 / 2 * F.card ≤ (N + 4) * (hi - lo + 4) := by
    have hsub : ⋃ p ∈ F, para τ p ⊆ box (s - 2) (s + N + 2) (-hi - 2) (-lo + 2) := by
      refine Set.iUnion₂_subset fun p hp z hz => ?_
      obtain ⟨⟨-, h1, h2⟩, h4, h5⟩ := (hmem p).1 hp
      have d := norm_of_mem_para hz
      have d0 := abs_le.1 ((abs_coord_le (z - p) 0).trans d)
      have d1 := abs_le.1 ((abs_coord_le (z - p) 1).trans d)
      rw [PiLp.sub_apply] at d0 d1
      exact ⟨⟨by linarith [d0.1], by linarith [d0.2]⟩, by linarith [d1.1], by linarith [d1.2]⟩
    have h := measure_mono (μ := volume) hsub
    rw [measure_biUnion_finset (fun p hp q hq hne => disjoint_para ((hmem p).1 hp).1.1 ((hmem q).1 hq).1.1 hne)
      (fun p _ => measurableSet_para τ p), Finset.sum_congr rfl fun p _ => volume_para τ p, sum_eq, volume_box,
      ← ENNReal.ofReal_mul (by linarith)] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (by linarith))).1 h
    linarith
  -- from below: the cells of the sites cover a slightly smaller rectangle
  have low : 4 ≤ N → 4 ≤ hi - lo → (N - 4) * (hi - lo - 4) ≤ √3 / 2 * F.card := by
    intro hN4 hH4
    have hsub : box (s + 2) (s + N - 2) (-hi + 2) (-lo - 2) ⊆ ⋃ p ∈ F, cell τ p := by
      rintro z ⟨⟨h1, h2⟩, h4, h5⟩
      obtain ⟨p, hp, hz⟩ := exists_cell τ o z
      have d := dist_of_mem_cell hz
      rw [dist_eq_norm] at d
      have d0 := abs_le.1 ((abs_coord_le (z - p) 0).trans d)
      have d1 := abs_le.1 ((abs_coord_le (z - p) 1).trans d)
      rw [PiLp.sub_apply] at d0 d1
      refine Set.mem_iUnion₂.2 ⟨p, (hmem p).2 ⟨⟨hp, ?_, ?_⟩, ?_, ?_⟩, hz⟩
      · linarith [d0.2]
      · linarith [d0.1]
      · linarith [d1.1]
      · linarith [d1.2]
    have h := (measure_mono (μ := volume) hsub).trans
      ((measure_biUnion_finset_le F _).trans (Finset.sum_le_sum fun p _ => volume_cell τ p))
    rw [sum_eq, volume_box, ← ENNReal.ofReal_mul (by linarith)] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h3 hc0)).1 h
    linarith
  have hpos : 0 ≤ √3 / 2 * (F.card : ℝ) := mul_nonneg h3 hc0
  have hH : 0 ≤ hi - lo := by linarith
  refine abs_le.2 ⟨?_, by linarith⟩
  rcases lt_or_ge N 4 with h | h
  · nlinarith
  rcases lt_or_ge (hi - lo) 4 with h' | h'
  · nlinarith
  · linarith [low h h']

namespace Equi

/-- The count depends little on the place of the stretch. -/
theorem cnt_move (τ : ℝ) (o : ℝ²) {s s' N lo hi R : ℝ} (hN : 0 ≤ N) (hlo : lo ≤ hi) (hs : |s' - s| ≤ R) :
    |√3 / 2 * cnt τ o s' N lo hi - √3 / 2 * cnt τ o s N lo hi| ≤ (hi - lo) * R + 4 * (R + (hi - lo)) + 16 := by
  have key : ∀ a b : ℝ, a ≤ b → b - a ≤ R →
      |√3 / 2 * cnt τ o b N lo hi - √3 / 2 * cnt τ o a N lo hi| ≤ (hi - lo) * R + 4 * (R + (hi - lo)) + 16 := by
    intro a b hab hR
    have h0 : 0 ≤ b - a := by linarith
    have h1 := cnt_add_length (τ := τ) (o := o) (s := a) (lo := lo) (hi := hi) hN h0
    have h2 := cnt_add_length (τ := τ) (o := o) (s := a) (lo := lo) (hi := hi) h0 hN
    rw [add_comm (b - a) N, h1, show a + (b - a) = b by ring] at h2
    have b1 := (abs_le.1 (rect_count τ o a h0 hlo)).2
    have b2 := (abs_le.1 (rect_count τ o (a + N) h0 hlo)).2
    change √3 / 2 * cnt τ o a (b - a) lo hi - _ ≤ _ at b1
    change √3 / 2 * cnt τ o (a + N) (b - a) lo hi - _ ≤ _ at b2
    have h3 : 0 ≤ √3 / 2 := by positivity
    have c1 := mul_nonneg h3 (cnt_nonneg τ o a (b - a) lo hi)
    have c2 := mul_nonneg h3 (cnt_nonneg τ o (a + N) (b - a) lo hi)
    have hH : 0 ≤ hi - lo := by linarith
    have c3 : (hi - lo) * (b - a) ≤ (hi - lo) * R := mul_le_mul_of_nonneg_left hR hH
    have h4 : √3 / 2 * cnt τ o b N lo hi - √3 / 2 * cnt τ o a N lo hi =
        √3 / 2 * cnt τ o (a + N) (b - a) lo hi - √3 / 2 * cnt τ o a (b - a) lo hi := by
      linear_combination (-(√3 / 2)) * h2
    rw [h4]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total s s' with h | h
  · exact key s s' h (by rwa [abs_of_nonneg (by linarith)] at hs)
  · rw [abs_sub_comm]
    exact key s' s h (by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hs; exact hs)

/-- `M` strips of depth `η` one below the other. -/
theorem cnt_strips (τ : ℝ) (o : ℝ²) (s N a : ℝ) {η : ℝ} (hη : 0 ≤ η) (M : ℕ) :
    cnt τ o s N a (a + M * η) = ∑ j ∈ Finset.range M, cnt τ o s N (a + j * η) (a + j * η + η) := by
  induction M with
  | zero =>
    have h : depthSites τ o s N a (a + (0 : ℕ) * η) = ∅ := by
      ext p
      simp only [Nat.cast_zero, zero_mul, add_zero, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩
      linarith
    rw [cnt, h]
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih, show a + ((M + 1 : ℕ) : ℝ) * η = a + M * η + η by push_cast; ring]
    exact cnt_add_depth (le_add_of_nonneg_right (by positivity)) (by linarith)

/-- Bounds for the strips give a bound for the sum. -/
theorem strips_bound {τ : ℝ} {o : ℝ²} {s N a η c b : ℝ} (hη : 0 ≤ η) (M : ℕ)
    (h : ∀ j < M, |√3 / 2 * cnt τ o s N (a + j * η) (a + j * η + η) - c| ≤ b) :
    |√3 / 2 * cnt τ o s N a (a + M * η) - M * c| ≤ M * b := by
  have h1 : √3 / 2 * cnt τ o s N a (a + M * η) - M * c =
      ∑ j ∈ Finset.range M, (√3 / 2 * cnt τ o s N (a + j * η) (a + j * η + η) - c) := by
    rw [cnt_strips τ o s N a hη, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- One strip, whose depth is the height of a lattice vector. -/
theorem strip_equidist {τ : ℝ} {l : ℝ²} (hl : l ∈ latVec τ) (h0 : 0 < l 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, 0 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ (o : ℝ²) (s a : ℝ), |√3 / 2 * cnt τ o s N a (a + l 1) - l 1 * N| ≤ ε * N := by
  set η := l 1 with hη
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMε : 8 < M * ε := (div_lt_iff₀ hε).1 hM
  set R : ℝ := M * |l 0| with hR
  have hR0 : 0 ≤ R := by positivity
  set B : ℝ := η * R + 4 * (R + η) + 16 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(M * B + 4 * (M * η) + 16) / 4, by positivity, fun N hN o s a => ?_⟩
  have hN1 : M * B + 4 * (M * η) + 16 ≤ 4 * N := by
    have := (div_le_iff₀ (show (0 : ℝ) < 4 by norm_num)).1 hN
    linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  set c := √3 / 2 * cnt τ o s N a (a + η) with hc
  have h1 : ∀ j < M, |√3 / 2 * cnt τ o s N (a + j * η) (a + j * η + η) - c| ≤ B := by
    intro j hj
    have h2 := cnt_shift (o := o) (nsmul_mem hl j) s N (a + j * η) (a + j * η + η)
    have e0 : ∀ i, (j • l) i = j * l i := fun i => by
      rw [← Nat.cast_smul_eq_nsmul ℝ, PiLp.smul_apply, smul_eq_mul]
    rw [e0, e0, ← hη, add_sub_cancel_right, show a + j * η + η - j * η = a + η by ring] at h2
    rw [← h2]
    have h3 := cnt_move τ o (s := s) (s' := s + j * l 0) (N := N) (lo := a) (hi := a + η) (R := R) hN0 (by linarith) (by
      rw [add_sub_cancel_left, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj.le) (abs_nonneg _))
    rwa [add_sub_cancel_left] at h3
  have h4 := abs_le.1 (strips_bound (a := a) h0.le M h1)
  have hMη : a ≤ a + M * η := le_add_of_nonneg_right (by positivity)
  have h5 := abs_le.1 (rect_count τ o s hN0 hMη)
  change _ ≤ √3 / 2 * cnt τ o s N a (a + M * η) - _ ∧ √3 / 2 * cnt τ o s N a (a + M * η) - _ ≤ _ at h5
  rw [add_sub_cancel_left] at h5
  have h6 : M * |c - η * N| ≤ M * (ε * N) := by
    rw [← abs_of_pos hM0, ← abs_mul, abs_of_pos hM0]
    have h7 : 8 * N ≤ M * ε * N := mul_le_mul_of_nonneg_right hMε.le hN0
    refine abs_le.2 ⟨by linarith [h4.1, h4.2, h5.1, h5.2], by linarith [h4.1, h4.2, h5.1, h5.2]⟩
  exact le_of_mul_le_mul_left h6 hM0

end Equi

/-- **Lemma 4.3 (c), first part.** At a good tilt the number of sites over a stretch `[s, s + N)` with depth in `(lo, hi]` is `(hi - lo)N/(√3/2) + o(N)`,
uniformly in the stretch and in the position of the lattice. -/
theorem equidist : Equidist := by
  intro τ hτ lo hi hlo ε hε
  obtain ⟨l, hl, h0, h1⟩ := exists_latVec_height_small hτ (half_pos hε)
  set η := l 1 with hη
  set k : ℕ := ⌊(hi - lo) / η⌋₊ with hk
  have k1 : k * η ≤ hi - lo := (le_div_iff₀ h0).1 (Nat.floor_le (div_nonneg (by linarith) h0.le))
  have k2 : hi - lo < (k + 1) * η := (div_lt_iff₀ h0).1 (Nat.lt_floor_add_one _)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  obtain ⟨N₀, hN₀, h2⟩ := strip_equidist hl h0 (show 0 < ε / (2 * (k + 1)) by positivity)
  refine ⟨N₀, fun N hN o s => ?_⟩
  have hNn : 0 ≤ N := hN₀.trans hN
  have key : ∀ m : ℕ, |√3 / 2 * cnt τ o s N lo (lo + m * η) - m * (η * N)| ≤ m * (ε / (2 * (k + 1)) * N) := fun m =>
    strips_bound h0.le m fun j _ => h2 N hN o s _
  have hε' : ((k : ℝ) + 1) * (ε / (2 * (k + 1)) * N) = ε / 2 * N := by field_simp
  have hε0 : 0 ≤ ε / (2 * ((k : ℝ) + 1)) * N := by positivity
  have b1 := (abs_le.1 (key k)).1
  have b2 := (abs_le.1 (key (k + 1))).2
  push_cast at b2
  have h3 : 0 ≤ √3 / 2 := by positivity
  have c1 : √3 / 2 * cnt τ o s N lo (lo + k * η) ≤ √3 / 2 * cnt τ o s N lo hi := mul_le_mul_of_nonneg_left (cnt_mono (by linarith)) h3
  have c2 : √3 / 2 * cnt τ o s N lo hi ≤ √3 / 2 * cnt τ o s N lo (lo + (k + 1) * η) := mul_le_mul_of_nonneg_left (cnt_mono (by linarith)) h3
  have d1 : (hi - lo) * N ≤ (k + 1) * η * N := mul_le_mul_of_nonneg_right k2.le hNn
  have d2 : k * η * N ≤ (hi - lo) * N := mul_le_mul_of_nonneg_right k1 hNn
  have d3 : η * N ≤ ε / 2 * N := mul_le_mul_of_nonneg_right h1.le hNn
  change |√3 / 2 * cnt τ o s N lo hi - (hi - lo) * N| ≤ ε * N
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

end E99Hoop
