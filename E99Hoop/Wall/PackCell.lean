module

public import E99Hoop.Wall.HalfCell

@[expose] public section

/-!
# The area of a point of a wall (Lean push HWALL, helper D)

`F` is a finite 1-separated set in the half plane `{y ≤ 0}`. The *plot* of a point `p` of `F` is the set of the points of `{y ≤ √3/4}` that are within 1 of `p` and nearer
to `p` than to all other points of `F`. Plots of different points are disjoint, and **every plot has area at least `√3/2`** (`volume_plot_ge`):

* for `p` at depth `d ≥ 1/2 - √3/4` the mirror image of `p` in the line `y = √3/4` may be added to the set, so the plot holds a truncated Voronoi cell;
* for `p` nearer to the line `y = 0` the plot holds the lower half cell (area `≥ √3/4`, `volume_halfCell_ge`) and a rectangle above `p` of height `t = d + √3/4` and
  width `1 - 2td`, of area `t - 2t²d ≥ √3/4 + d/2`.

`card_mul_le`: so a rectangle `a × b` holds at most `2(a + 2)(b + 2)` points of such a set.

Credit: `volume_cellSet_ge` (the truncated Voronoi cell has area ≥ √3/2) is from the Factory Droid chain (vendored `Reduction/DensityBound.lean`, Apache-2.0).
-/

open scoped EuclideanGeometry ENNReal
open Real MeasureTheory
open E99.DensityBound (cellSet nsq volume_cellSet_ge)

namespace E99Hoop.WallPack

noncomputable section

theorem abs_coord0_le (z w : ℝ²) : |z 0 - w 0| ≤ dist z w :=
  abs_le_of_sq_le_sq (by rw [dist_sq_eq]; nlinarith [sq_nonneg (z 1 - w 1)]) dist_nonneg

theorem abs_coord1_le (z w : ℝ²) : |z 1 - w 1| ≤ dist z w :=
  abs_le_of_sq_le_sq (by rw [dist_sq_eq]; nlinarith [sq_nonneg (z 0 - w 0)]) dist_nonneg

/-- The plot of `p`. -/
def plot (F : Finset ℝ²) (p : ℝ²) : Set ℝ² := {z | dist z p < 1 ∧ z 1 ≤ √3 / 4 ∧ ∀ q ∈ F, q ≠ p → dist z p < dist z q}

theorem measurableSet_plot (F : Finset ℝ²) (p : ℝ²) : MeasurableSet (plot F p) := by
  have h : plot F p = {z | dist z p < 1} ∩ ({z | z 1 ≤ √3 / 4} ∩ ⋂ q ∈ F.erase p, {z : ℝ² | dist z p < dist z q}) := by
    ext z
    simp only [plot, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase]
    tauto
  have c1 : Continuous fun z : ℝ² => z 1 := by fun_prop
  rw [h]
  exact (measurableSet_lt (by fun_prop) measurable_const).inter ((measurableSet_le c1.measurable measurable_const).inter
    (Finset.measurableSet_biInter _ fun q _ => measurableSet_lt (by fun_prop) (by fun_prop)))

theorem plot_disjoint {F : Finset ℝ²} {p q : ℝ²} (hp : p ∈ F) (hq : q ∈ F) (hne : p ≠ q) : Disjoint (plot F p) (plot F q) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact lt_asymm (h1.2.2 q hq (Ne.symm hne)) (h2.2.2 p hp hne)

theorem plot_subset_ball (F : Finset ℝ²) (p : ℝ²) : plot F p ⊆ Metric.ball p 1 := fun _ hz => hz.1

theorem volume_plot_ne_top (F : Finset ℝ²) (p : ℝ²) : volume (plot F p) ≠ ⊤ :=
  ((measure_mono (plot_subset_ball F p)).trans_lt measure_ball_lt_top).ne

/-- Coordinates round `p`. -/
def about (p : ℝ²) (w : ℝ × ℝ) : ℝ² := p + !₂[w.1, w.2]

theorem about_zero (p : ℝ²) (w : ℝ × ℝ) : about p w 0 = p 0 + w.1 := by simp [about]
theorem about_one (p : ℝ²) (w : ℝ × ℝ) : about p w 1 = p 1 + w.2 := by simp [about]

theorem mp_about (p : ℝ²) : MeasurePreserving (about p) volume volume := (measurePreserving_add_left volume p).comp mp_coords

theorem dist_about_sq (p q : ℝ²) (w : ℝ × ℝ) : dist (about p w) q ^ 2 = (w.1 - (q 0 - p 0)) ^ 2 + (w.2 - (q 1 - p 1)) ^ 2 := by
  rw [dist_sq_eq, about_zero, about_one]
  ring

theorem about_near {p q : ℝ²} {w : ℝ × ℝ} (h : 2 * (w.1 * (q 0 - p 0) + w.2 * (q 1 - p 1)) < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) :
    dist (about p w) p < dist (about p w) q := by
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [dist_about_sq, dist_about_sq]
  nlinarith

theorem about_lt_one {p : ℝ²} {w : ℝ × ℝ} (h : w.1 ^ 2 + w.2 ^ 2 < 1) : dist (about p w) p < 1 := by
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [dist_about_sq]
  nlinarith

theorem sqrt3_bounds : 1.732 < √3 ∧ √3 < 1.7321 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- **Every plot has area at least `√3/2`.** -/
theorem volume_plot_ge {F : Finset ℝ²} (hF : Sep (F : Set ℝ²)) (hy : ∀ q ∈ F, q 1 ≤ 0) {p : ℝ²} (hp : p ∈ F) :
    ENNReal.ofReal (√3 / 2) ≤ volume (plot F p) := by
  classical
  obtain ⟨h31, h32⟩ := sqrt3_bounds
  set d := -p 1 with hd
  have hd0 : 0 ≤ d := by linarith [hy p hp]
  set t := d + √3 / 4 with ht
  have ht0 : 0 < t := by linarith
  set v : ℝ² → ℝ × ℝ := fun q => (q 0 - p 0, q 1 - p 1) with hv
  set Y := (F.erase p).image v with hY
  have memY : ∀ q ∈ F, q ≠ p → v q ∈ Y := fun q hq hne => Finset.mem_image_of_mem v (Finset.mem_erase.2 ⟨hne, hq⟩)
  have sq_of : ∀ q ∈ F, ∀ q' ∈ F, q ≠ q' → 1 ≤ (q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2 := by
    intro q hq q' hq' hne
    rw [← dist_sq_eq]
    exact one_le_pow₀ (hF q hq q' hq' hne)
  have hY1 : ∀ y ∈ Y, 1 ≤ nsq y := by
    intro y hy'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy'
    exact sq_of q (Finset.mem_of_mem_erase hq) p hp (Finset.ne_of_mem_erase hq)
  have hY2 : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ nsq (y₁ - y₂) := by
    intro y₁ h1 y₂ h2 hne
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.1 h2
    have h := sq_of q₁ (Finset.mem_of_mem_erase hq₁) q₂ (Finset.mem_of_mem_erase hq₂) fun h => hne (by rw [h])
    simp only [hv, nsq, Prod.fst_sub, Prod.snd_sub]
    nlinarith
  have hY3 : ∀ y ∈ Y, y.2 ≤ d := by
    intro y hy'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy'
    have := hy q (Finset.mem_of_mem_erase hq)
    simp only [hv]
    linarith
  rw [← (mp_about p).measure_preimage (measurableSet_plot F p).nullMeasurableSet]
  rcases le_or_gt (1 / 2 - √3 / 4) d with hcase | hcase
  · -- the mirror image of `p` in the line `y = √3/4` as one more neighbour
    have g : nsq (0, 2 * t) = 4 * t ^ 2 := by simp only [nsq]; ring
    have far : ∀ y ∈ Y, 1 ≤ y.1 ^ 2 + (y.2 - 2 * t) ^ 2 := by
      intro y hy'
      have h1 := hY1 y hy'
      have h2 := hY3 y hy'
      simp only [nsq] at h1
      nlinarith [mul_nonneg ht0.le (show 0 ≤ t - y.2 by linarith)]
    refine (volume_cellSet_ge (Y := insert (0, 2 * t) Y) ?_ ?_).trans (measure_mono ?_)
    · intro y hy'
      rcases Finset.mem_insert.1 hy' with rfl | h
      · rw [g]
        nlinarith
      · exact hY1 y h
    · intro y₁ h1 y₂ h2 hne
      rcases Finset.mem_insert.1 h1 with rfl | h1 <;> rcases Finset.mem_insert.1 h2 with rfl | h2
      · exact absurd rfl hne
      · have := far y₂ h2
        simp only [nsq, Prod.fst_sub, Prod.snd_sub]
        nlinarith
      · have := far y₁ h1
        simp only [nsq, Prod.fst_sub, Prod.snd_sub]
        nlinarith
      · exact hY2 y₁ h1 y₂ h2 hne
    · rintro w ⟨h1, h2⟩
      simp only [nsq] at h1
      refine ⟨about_lt_one (by linarith), ?_, fun q hq hne => about_near ?_⟩
      · have h3 := h2 _ (Finset.mem_insert_self _ _)
        rw [g] at h3
        have h4 : w.2 < t := by
          by_contra h
          rw [not_lt] at h
          nlinarith
        rw [about_one]
        linarith
      · exact h2 _ (Finset.mem_insert_of_mem (memY q hq hne))
  · -- the lower half cell and a rectangle
    have htu : t ≤ 1 / 2 := by linarith
    have htd : t * d ≤ 1 / 20 := by nlinarith
    have htd0 : 0 ≤ t * d := by positivity
    set b := 1 / 2 - t * d with hb
    set R : Set (ℝ × ℝ) := Set.Ioo (-b) b ×ˢ Set.Ico 0 t with hR
    have hRm : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ico
    have hRv : ENNReal.ofReal (√3 / 4) ≤ volume R := by
      rw [hR, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ico, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : t * (t * d) ≤ 1 / 2 * (1 / 2 * d) :=
        mul_le_mul htu (mul_le_mul_of_nonneg_right htu hd0) htd0 (by norm_num)
      nlinarith
    have hdis : Disjoint (cellSet Y ∩ {z | z.2 < 0}) R := by
      rw [Set.disjoint_left]
      rintro z ⟨-, h1⟩ ⟨-, h2⟩
      exact absurd h1 (not_lt.2 h2.1)
    have hsub : (cellSet Y ∩ {z | z.2 < 0}) ∪ R ⊆ about p ⁻¹' plot F p := by
      rintro w (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
      · simp only [nsq] at h1
        refine ⟨about_lt_one (by linarith), ?_, fun q hq hne => about_near (h2 _ (memY q hq hne))⟩
        have h3' : w.2 < 0 := h3
        rw [about_one]
        linarith
      · obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨h2a, h2b⟩ := h2
        have hw : |w.1| < b := abs_lt.2 ⟨h1a, h1b⟩
        refine ⟨about_lt_one ?_, ?_, fun q hq hne => about_near ?_⟩
        · nlinarith [sq_abs w.1, abs_nonneg w.1]
        · rw [about_one]
          linarith
        · have k1 := hY1 _ (memY q hq hne)
          have k2 := hY3 _ (memY q hq hne)
          simp only [hv, nsq] at k1 k2
          generalize q 0 - p 0 = α at *
          generalize q 1 - p 1 = β at *
          have k3 : w.1 * α ≤ |w.1| * |α| := (le_abs_self _).trans (abs_mul _ _).le
          have k4 : w.2 * β ≤ t * d := by
            rcases le_total β 0 with h | h
            · exact (mul_nonpos_of_nonneg_of_nonpos h2a h).trans htd0
            · exact mul_le_mul h2b.le k2 h ht0.le
          rw [← sq_abs α] at k1 ⊢
          have hα := abs_nonneg α
          generalize |α| = A at *
          rcases hα.eq_or_lt with h0 | h0
          · subst h0
            nlinarith
          have k5 : |w.1| * A < b * A := mul_lt_mul_of_pos_right hw h0
          have k6 : w.1 * α + w.2 * β < 1 / 2 * A + t * d * (1 - A) := by
            rw [hb] at k5
            linarith
          rcases le_total A 1 with h | h
          · nlinarith
          · nlinarith [mul_nonneg htd0 (sub_nonneg.2 h)]
    calc ENNReal.ofReal (√3 / 2) = ENNReal.ofReal (√3 / 4) + ENNReal.ofReal (√3 / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ volume (cellSet Y ∩ {z | z.2 < 0}) + volume R := add_le_add (volume_halfCell_ge hY1 hY2) hRv
      _ = volume ((cellSet Y ∩ {z | z.2 < 0}) ∪ R) := (measure_union hdis hRm).symm
      _ ≤ _ := measure_mono hsub

theorem real_plot_ge {F : Finset ℝ²} (hF : Sep (F : Set ℝ²)) (hy : ∀ q ∈ F, q 1 ≤ 0) {p : ℝ²} (hp : p ∈ F) :
    √3 / 2 ≤ volume.real (plot F p) := by
  rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (volume_plot_ne_top F p)]
  exact volume_plot_ge hF hy hp

/-- A closed box. -/
def box (x₀ x₁ y₀ y₁ : ℝ) : Set ℝ² := {z | (x₀ ≤ z 0 ∧ z 0 ≤ x₁) ∧ y₀ ≤ z 1 ∧ z 1 ≤ y₁}

theorem measurableSet_box (x₀ x₁ y₀ y₁ : ℝ) : MeasurableSet (box x₀ x₁ y₀ y₁) := by
  have c0 : Continuous fun z : ℝ² => z 0 := by fun_prop
  have c1 : Continuous fun z : ℝ² => z 1 := by fun_prop
  exact ((measurableSet_le measurable_const c0.measurable).inter (measurableSet_le c0.measurable measurable_const)).inter
    ((measurableSet_le measurable_const c1.measurable).inter (measurableSet_le c1.measurable measurable_const))

theorem coords_preimage_box (x₀ x₁ y₀ y₁ : ℝ) :
    (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) ⁻¹' box x₀ x₁ y₀ y₁ = Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁ := rfl

theorem volume_box (x₀ x₁ y₀ y₁ : ℝ) : volume (box x₀ x₁ y₀ y₁) = ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) := by
  rw [← mp_coords.measure_preimage (measurableSet_box _ _ _ _).nullMeasurableSet, coords_preimage_box, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]

/-- A box `a × b` holds at most `2(a + 2)(b + 2)` points of a 1-separated set in `{y ≤ 0}`. -/
theorem card_le_box {F S : Finset ℝ²} (hF : Sep (F : Set ℝ²)) (hy : ∀ q ∈ F, q 1 ≤ 0) (hS : S ⊆ F) {x₀ a y₀ b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hin : ∀ p ∈ S, (x₀ ≤ p 0 ∧ p 0 ≤ x₀ + a) ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + b) : (S.card : ℝ) ≤ 2 * (a + 2) * (b + 2) := by
  have h1 : (S.card : ℝ≥0∞) * ENNReal.ofReal (√3 / 2) ≤ ENNReal.ofReal ((a + 2) * (b + 2)) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (√3 / 2) = ∑ _p ∈ S, ENNReal.ofReal (√3 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, volume (plot F p) := Finset.sum_le_sum fun p hp => volume_plot_ge hF hy (hS hp)
      _ = volume (⋃ p ∈ S, plot F p) := (measure_biUnion_finset (fun p hp q hq hne => plot_disjoint (hS hp) (hS hq) hne)
          fun p _ => measurableSet_plot F p).symm
      _ ≤ volume (box (x₀ - 1) (x₀ + a + 1) (y₀ - 1) (y₀ + b + 1)) := by
          refine measure_mono (Set.iUnion₂_subset fun p hp z hz => ?_)
          have h0 := abs_lt.1 ((abs_coord0_le z p).trans_lt hz.1)
          have h1 := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
          obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hin p hp
          exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith [h1.1], by linarith [h1.2]⟩
      _ = ENNReal.ofReal ((a + 2) * (b + 2)) := by
          rw [volume_box, ← ENNReal.ofReal_mul (by linarith)]
          congr 1
          ring
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 := sqrt3_bounds.1
  nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]

end

end E99Hoop.WallPack
