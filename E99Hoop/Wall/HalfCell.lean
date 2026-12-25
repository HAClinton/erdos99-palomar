module

public import E99Hoop.Interfaces.WallCosts
public import Reduction.DensityBound

@[expose] public section

/-!
# The half cell lemma (Lean push HWALL, helper D)

A point 0 of a 1-separated set; the part of its Voronoi cell inside the disk of radius `1/√3` and below the horizontal line through it has area at least `√3/4`,
half of the area of a cell of the lattice. (`volume_halfCell_ge`.)

The proof goes circle by circle. On the circle of radius `r < 1/√3` a direction is *bad* when the point there is at least as near to a neighbour as to 0.
Put `ψ = arccos(1/(2r))`. Two bad directions with one owner differ by at most `2ψ` (`same_owner`), two with different owners by at least `π/3 - 2ψ` (`two_owner`);
so in a window of 60° the bad directions have measure at most `2ψ` (`volume_le_of_owners`, `volume_bad_le`). A half turn is three windows, and
`∫ r (π - 6ψ(r)) dr = √3/4`.

Credit: `cellSet`, `nsq`, `tdot`, `mem_cellSet_ray`, `measurableSet_cellSet` and the use of polar coordinates are from the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, vendored `Reduction/DensityBound.lean`, Apache-2.0).
-/

open scoped EuclideanGeometry ENNReal
open Real MeasureTheory
open E99.DensityBound (cellSet nsq tdot mem_cellSet_ray measurableSet_cellSet)

namespace E99Hoop.WallPack

noncomputable section

/-- Two neighbours at distance ≥ 1 from 0 and from each other: if the first is as near to `r·e(-δ)` as 0 is, and the second to `r·e(δ)`, then `1 ≤ 2r cos(π/6 - δ)`. -/
theorem two_owner {a₁ b₁ a₂ b₂ c s r : ℝ} (hs : 0 ≤ s) (hsc : √3 * s ≤ c) (hr : 0 ≤ r)
    (h1 : 1 ≤ a₁ ^ 2 + b₁ ^ 2) (h2 : 1 ≤ a₂ ^ 2 + b₂ ^ 2) (h12 : 1 ≤ (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2)
    (m1 : a₁ ^ 2 + b₁ ^ 2 ≤ 2 * r * (c * a₁ - s * b₁)) (m2 : a₂ ^ 2 + b₂ ^ 2 ≤ 2 * r * (c * a₂ + s * b₂)) :
    1 ≤ r * (√3 * c + s) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : 0 ≤ c := (mul_nonneg h3.le hs).trans hsc
  by_contra hlt
  rw [not_le] at hlt
  set k := √3 * c + s with hk
  have hk0 : 0 ≤ k := by positivity
  have p1 : 0 < c * a₁ - s * b₁ := by
    by_contra h
    nlinarith [mul_nonneg hr (neg_nonneg.2 (not_lt.1 h))]
  have p2 : 0 < c * a₂ + s * b₂ := by
    by_contra h
    nlinarith [mul_nonneg hr (neg_nonneg.2 (not_lt.1 h))]
  have q1 : k * (a₁ ^ 2 + b₁ ^ 2) < 2 * (c * a₁ - s * b₁) := by
    have h4 := mul_le_mul_of_nonneg_left m1 hk0
    have h5 := mul_lt_mul_of_pos_right hlt p1
    nlinarith
  have q2 : k * (a₂ ^ 2 + b₂ ^ 2) < 2 * (c * a₂ + s * b₂) := by
    have h4 := mul_le_mul_of_nonneg_left m2 hk0
    have h5 := mul_lt_mul_of_pos_right hlt p2
    nlinarith
  have hμ : 0 ≤ √3 * c / 3 + s := by positivity
  have hν : 0 ≤ √3 * c / 3 - s := by nlinarith
  have r1 := mul_nonneg hμ (show 0 ≤ (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) - 2 by linarith)
  have r2 := mul_nonneg hν (show 0 ≤ (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 - 1 by linarith)
  have key : (2 * (c * a₁ - s * b₁) - k * (a₁ ^ 2 + b₁ ^ 2)) + (2 * (c * a₂ + s * b₂) - k * (a₂ ^ 2 + b₂ ^ 2)) +
      (√3 * c / 3 + s) * ((a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) - 2) + (√3 * c / 3 - s) * ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 - 1) =
      -(√3 * c / 3 * ((a₁ + a₂ - √3) ^ 2 + (b₁ + b₂) ^ 2) + s * ((a₂ - a₁) ^ 2 + (b₂ - b₁ - 1) ^ 2)) := by
    rw [hk]
    linear_combination (√3 * c / 3 - 2 * c / 3 * (a₁ + a₂)) * h33
  have r3 : 0 ≤ √3 * c / 3 * ((a₁ + a₂ - √3) ^ 2 + (b₁ + b₂) ^ 2) + s * ((a₂ - a₁) ^ 2 + (b₂ - b₁ - 1) ^ 2) := by positivity
  linarith

/-- One neighbour at distance ≥ 1 as near to `r·e(-δ)` and to `r·e(δ)` as 0 is: `1 ≤ 2r cos δ`. -/
theorem same_owner {a b c s r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (h1 : 1 ≤ a ^ 2 + b ^ 2)
    (m1 : a ^ 2 + b ^ 2 ≤ 2 * r * (c * a - s * b)) (m2 : a ^ 2 + b ^ 2 ≤ 2 * r * (c * a + s * b)) : 1 ≤ 2 * r * c := by
  set n := a ^ 2 + b ^ 2 with hn
  have h2 : n ≤ 2 * r * c * a := by linarith
  have h3 : n ^ 2 ≤ (2 * r * c) ^ 2 * n := by
    have h4 : n ^ 2 ≤ (2 * r * c * a) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have h5 : (2 * r * c) ^ 2 * a ^ 2 ≤ (2 * r * c) ^ 2 * n := mul_le_mul_of_nonneg_left (by rw [hn]; nlinarith [sq_nonneg b]) (sq_nonneg _)
    nlinarith
  have h6 : 1 ≤ (2 * r * c) ^ 2 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  exact (one_le_sq_iff₀ (by positivity)).1 h6

/-- **Points with owners in a window of length `L`**: points with one owner lie within `L - g`, points with different owners at least `g` apart. Then the
measure is at most `L - g`. -/
theorem volume_le_of_owners {ι : Type*} {S : Set ℝ} {a L g : ℝ} (hg : 0 ≤ g) (hS : S ⊆ Set.Icc a (a + L)) (own : ℝ → ι → Prop)
    (hown : ∀ x ∈ S, ∃ i, own x i) (same : ∀ x ∈ S, ∀ y ∈ S, ∀ i, own x i → own y i → |x - y| ≤ L - g)
    (diff : ∀ x ∈ S, ∀ y ∈ S, ∀ i j, i ≠ j → own x i → own y j → g ≤ |x - y|) : volume S ≤ ENNReal.ofReal (L - g) := by
  by_cases h : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ L - g
  · refine (Real.volume_le_diam S).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy)
  have h' : ∃ x ∈ S, ∃ y ∈ S, x ≤ y ∧ L - g < |x - y| := by
    push Not at h
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    rcases le_total x y with hle | hle
    · exact ⟨x, hx, y, hy, hle, hxy⟩
    · exact ⟨y, hy, x, hx, hle, by rwa [abs_sub_comm]⟩
  obtain ⟨x, hx, y, hy, hxy, hbig⟩ := h'
  obtain ⟨i, hi⟩ := hown x hx
  obtain ⟨j, hj⟩ := hown y hy
  have hij : i ≠ j := by
    rintro rfl
    exact absurd (same x hx y hy i hi hj) (not_le.2 hbig)
  set A : Set ℝ := {t | t ∈ S ∧ t ≤ y ∧ own t i} with hA
  have hxA : x ∈ A := ⟨hx, hxy, hi⟩
  have hbdd : BddAbove A := ⟨y, fun t ht => ht.2.1⟩
  set t := sSup A with ht
  have hty : t + g ≤ y := by
    have h1 : t ≤ y - g := csSup_le ⟨x, hxA⟩ fun u hu => by
      have h2 := diff u hu.1 y hy i j hij hu.2.2 hj
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2.1])] at h2
      linarith
    linarith
  have hxt : x ≤ t := le_csSup hbdd hxA
  have hsub : S ⊆ Set.Icc a (a + L) \ Set.Ioo t (t + g) := by
    intro z hz
    refine ⟨hS hz, fun hz' => ?_⟩
    obtain ⟨u, hu, hzu⟩ := exists_lt_of_lt_csSup ⟨x, hxA⟩ (show z - g < sSup A by linarith [hz'.2])
    have hut : u ≤ t := le_csSup hbdd hu
    obtain ⟨m, hm⟩ := hown z hz
    have him : i = m := by
      by_contra hne
      have h2 := diff u hu.1 z hz i m hne hu.2.2 hm
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hz'.1])] at h2
      linarith
    subst him
    have hzA : z ∈ A := ⟨hz, by linarith [hz'.2], hm⟩
    exact absurd (le_csSup hbdd hzA) (not_le.2 hz'.1)
  have hin : Set.Ioo t (t + g) ⊆ Set.Icc a (a + L) := fun z hz => ⟨by linarith [(hS hx).1, hz.1], by linarith [(hS hy).2, hz.2]⟩
  calc volume S ≤ volume (Set.Icc a (a + L) \ Set.Ioo t (t + g)) := measure_mono hsub
    _ = ENNReal.ofReal L - ENNReal.ofReal g := by
        rw [measure_sdiff hin measurableSet_Ioo.nullMeasurableSet (by simp), Real.volume_Icc, Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left]
    _ = ENNReal.ofReal (L - g) := (ENNReal.ofReal_sub _ hg).symm

/-- `ψ(r) = arccos(1/(2r))`, half of the arc that one neighbour at distance 1 takes from the circle of radius `r`. -/
def psi (r : ℝ) : ℝ := Real.arccos (2 * r)⁻¹

theorem psi_nonneg (r : ℝ) : 0 ≤ psi r := Real.arccos_nonneg _

theorem psi_le {r : ℝ} (hr : 0 < r) (hr3 : r ^ 2 ≤ 1 / 3) : psi r ≤ π / 6 := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : √3 * r ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have h2 : √3 / 2 ≤ (2 * r)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity), inv_div, le_div_iff₀ h3]
    linarith
  have h4 := Real.arccos_le_arccos h2
  rwa [← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h4

theorem le_psi {r δ : ℝ} (hr : 0 < r) (h0 : 0 ≤ δ) (hπ : δ ≤ π) (h : 1 ≤ 2 * r * Real.cos δ) : δ ≤ psi r := by
  have h1 : (2 * r)⁻¹ ≤ Real.cos δ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have h2 := Real.arccos_le_arccos h1
  rwa [Real.arccos_cos h0 hπ] at h2

/-- The bad directions on the circle of radius `r`. -/
def bad (Y : Finset (ℝ × ℝ)) (r : ℝ) : Set ℝ := {θ | ∃ y ∈ Y, nsq y ≤ 2 * r * tdot θ y}

theorem tdot_mid (θ₁ θ₂ : ℝ) (y : ℝ × ℝ) :
    tdot θ₁ y = Real.cos ((θ₂ - θ₁) / 2) * tdot ((θ₁ + θ₂) / 2) y -
      Real.sin ((θ₂ - θ₁) / 2) * (-Real.sin ((θ₁ + θ₂) / 2) * y.1 + Real.cos ((θ₁ + θ₂) / 2) * y.2) ∧
    tdot θ₂ y = Real.cos ((θ₂ - θ₁) / 2) * tdot ((θ₁ + θ₂) / 2) y +
      Real.sin ((θ₂ - θ₁) / 2) * (-Real.sin ((θ₁ + θ₂) / 2) * y.1 + Real.cos ((θ₁ + θ₂) / 2) * y.2) := by
  have h1 : θ₁ = (θ₁ + θ₂) / 2 - (θ₂ - θ₁) / 2 := by ring
  have h2 : θ₂ = (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 := by ring
  constructor
  · conv_lhs => rw [h1]
    simp only [tdot]
    rw [Real.cos_sub, Real.sin_sub]
    ring
  · conv_lhs => rw [h2]
    simp only [tdot]
    rw [Real.cos_add, Real.sin_add]
    ring

theorem nsq_turn (m : ℝ) (y : ℝ × ℝ) : nsq y = tdot m y ^ 2 + (-Real.sin m * y.1 + Real.cos m * y.2) ^ 2 := by
  simp only [nsq, tdot]
  linear_combination (-(y.1 ^ 2 + y.2 ^ 2)) * Real.sin_sq_add_cos_sq m

theorem nsq_turn_sub (m : ℝ) (y z : ℝ × ℝ) : nsq (y - z) = (tdot m y - tdot m z) ^ 2 +
    ((-Real.sin m * y.1 + Real.cos m * y.2) - (-Real.sin m * z.1 + Real.cos m * z.2)) ^ 2 := by
  simp only [nsq, tdot, Prod.fst_sub, Prod.snd_sub]
  linear_combination (-((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2)) * Real.sin_sq_add_cos_sq m

variable {Y : Finset (ℝ × ℝ)}

/-- **In a window of 60° the bad directions have measure at most `2ψ(r)`.** -/
theorem volume_bad_le (hY1 : ∀ y ∈ Y, 1 ≤ nsq y) (hY2 : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ nsq (y₁ - y₂)) {r : ℝ} (hr : 0 < r)
    (hr3 : r ^ 2 ≤ 1 / 3) (a : ℝ) : volume (bad Y r ∩ Set.Icc a (a + π / 3)) ≤ ENNReal.ofReal (2 * psi r) := by
  have hπ := Real.pi_pos
  have hψ := psi_le hr hr3
  have e1 : 2 * psi r = π / 3 - (π / 3 - 2 * psi r) := by ring
  rw [e1]
  -- the two facts for `x ≤ y`
  have S : ∀ x ∈ Set.Icc a (a + π / 3), ∀ y ∈ Set.Icc a (a + π / 3), x ≤ y → ∀ i ∈ Y, nsq i ≤ 2 * r * tdot x i → nsq i ≤ 2 * r * tdot y i →
      y - x ≤ 2 * psi r := by
    intro x hx y hy hxy i hi h1 h2
    have hδ : (y - x) / 2 ≤ π / 6 := by linarith [hx.1, hy.2]
    obtain ⟨t1, t2⟩ := tdot_mid x y i
    rw [t1, nsq_turn ((x + y) / 2) i] at h1
    rw [t2, nsq_turn ((x + y) / 2) i] at h2
    have h3 := hY1 i hi
    rw [nsq_turn ((x + y) / 2) i] at h3
    have h4 := same_owner (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) hr.le h3 h1 h2
    linarith [le_psi hr (by linarith) (by linarith) h4]
  have D : ∀ x ∈ Set.Icc a (a + π / 3), ∀ y ∈ Set.Icc a (a + π / 3), x ≤ y → ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → nsq i ≤ 2 * r * tdot x i →
      nsq j ≤ 2 * r * tdot y j → π / 3 - 2 * psi r ≤ y - x := by
    intro x hx y hy hxy i hi j hj hij h1 h2
    have hδ : (y - x) / 2 ≤ π / 6 := by linarith [hx.1, hy.2]
    have hδ0 : 0 ≤ (y - x) / 2 := by linarith
    rw [(tdot_mid x y i).1, nsq_turn ((x + y) / 2) i] at h1
    rw [(tdot_mid x y j).2, nsq_turn ((x + y) / 2) j] at h2
    have h3 := hY1 i hi
    have h4 := hY1 j hj
    have h5 := hY2 i hi j hj hij
    rw [nsq_turn ((x + y) / 2)] at h3 h4
    rw [nsq_turn_sub ((x + y) / 2)] at h5
    have hs0 : 0 ≤ Real.sin ((y - x) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
    have hsc : √3 * Real.sin ((y - x) / 2) ≤ Real.cos ((y - x) / 2) := by
      have h6 : Real.sin ((y - x) / 2) ≤ 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hδ
      have h7 : √3 / 2 ≤ Real.cos ((y - x) / 2) := by
        rw [← Real.cos_pi_div_six]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith) hδ
      nlinarith [Real.sqrt_nonneg 3]
    have h8 := two_owner hs0 hsc hr.le h3 h4 h5 h1 h2
    have h9 : 1 ≤ 2 * r * Real.cos (π / 6 - (y - x) / 2) := by
      rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
      linarith
    linarith [le_psi hr (by linarith) (by linarith) h9]
  refine volume_le_of_owners (by linarith) Set.inter_subset_right (fun θ y => y ∈ Y ∧ nsq y ≤ 2 * r * tdot θ y) (fun x hx => hx.1) ?_ ?_
  · rintro x ⟨-, hx⟩ y ⟨-, hy⟩ i ⟨hi, h1⟩ ⟨-, h2⟩
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [S x hx y hy h i hi h1 h2]
    · rw [abs_of_nonneg (by linarith)]
      linarith [S y hy x hx h i hi h2 h1]
  · rintro x ⟨-, hx⟩ y ⟨-, hy⟩ i j hij ⟨hi, h1⟩ ⟨hj, h2⟩
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact D x hx y hy h i hi j hj hij h1 h2
    · rw [abs_of_nonneg (by linarith)]
      exact D y hy x hx h j hj i hi (Ne.symm hij) h2 h1

/-- Over a half turn the good directions have measure at least `π - 6ψ(r)`. -/
theorem volume_good_ge (hY1 : ∀ y ∈ Y, 1 ≤ nsq y) (hY2 : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ nsq (y₁ - y₂)) {r : ℝ} (hr : 0 < r)
    (hr3 : r ^ 2 ≤ 1 / 3) : ENNReal.ofReal (π - 6 * psi r) ≤ volume (Set.Ioo (-π) 0 \ bad Y r) := by
  have hψ := psi_nonneg r
  have b := volume_bad_le hY1 hY2 hr hr3
  have h1 : volume (Set.Ioo (-π) 0) ≤ volume (Set.Ioo (-π) 0 \ bad Y r) + ENNReal.ofReal (6 * psi r) := by
    have hsub : Set.Ioo (-π) 0 ⊆ (Set.Ioo (-π) 0 \ bad Y r) ∪ ((bad Y r ∩ Set.Icc (-π) (-π + π / 3)) ∪
        ((bad Y r ∩ Set.Icc (-π + π / 3) (-π + π / 3 + π / 3)) ∪ (bad Y r ∩ Set.Icc (-(π / 3)) (-(π / 3) + π / 3)))) := by
      intro x hx
      by_cases hb : x ∈ bad Y r
      · right
        rcases le_total x (-π + π / 3) with h | h
        · exact Or.inl ⟨hb, hx.1.le, h⟩
        rcases le_total x (-(π / 3)) with h' | h'
        · exact Or.inr (Or.inl ⟨hb, h, by linarith⟩)
        · exact Or.inr (Or.inr ⟨hb, h', by linarith [hx.2]⟩)
      · exact Or.inl ⟨hx, hb⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    refine (measure_union_le _ _).trans ((add_le_add (b _) ((measure_union_le _ _).trans (add_le_add (b _) (b _)))).trans ?_)
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [Real.volume_Ioo, zero_sub, neg_neg] at h1
  rw [ENNReal.ofReal_sub _ (by linarith)]
  exact tsub_le_iff_right.2 h1

/- ### The integral over the radius -/

theorem psi_of_le_half {r : ℝ} (hr : 0 < r) (h : r ≤ 1 / 2) : psi r = 0 := by
  rw [psi, Real.arccos_eq_zero, one_le_inv₀ (by positivity)]
  linarith

theorem hasDerivAt_prim {r : ℝ} (hr : 1 / 2 < r) :
    HasDerivAt (fun r => r ^ 2 * (π - 6 * psi r) / 2 + 3 * √(4 * r ^ 2 - 1) / 4) (r * (π - 6 * psi r)) r := by
  have hr0 : 0 < r := by linarith
  have hq : 0 < 4 * r ^ 2 - 1 := by nlinarith
  have hsq : 0 < √(4 * r ^ 2 - 1) := Real.sqrt_pos.2 hq
  have hi1 : (2 * r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hi0 : 0 < (2 * r)⁻¹ := by positivity
  have h1 : HasDerivAt (fun r : ℝ => (2 * r)⁻¹) (-2 / (2 * r) ^ 2) r := by
    exact HasDerivAt.inv (c := fun r : ℝ => 2 * r) (c' := 2) (by simpa using (hasDerivAt_id r).const_mul 2) (by positivity)
  have h2 : HasDerivAt psi (-(1 / √(1 - ((2 * r)⁻¹) ^ 2)) * (-2 / (2 * r) ^ 2)) r :=
    (Real.hasDerivAt_arccos (by linarith) hi1.ne).comp r h1
  have h3 : √(1 - ((2 * r)⁻¹) ^ 2) = √(4 * r ^ 2 - 1) / (2 * r) := by
    rw [show 1 - ((2 * r)⁻¹) ^ 2 = (4 * r ^ 2 - 1) / (2 * r) ^ 2 by field_simp; ring, Real.sqrt_div hq.le, Real.sqrt_sq (by positivity)]
  have h4 : HasDerivAt (fun r : ℝ => √(4 * r ^ 2 - 1)) (4 * (2 * r) / (2 * √(4 * r ^ 2 - 1))) r := by
    have h := (((hasDerivAt_pow 2 r).const_mul 4).sub_const 1).sqrt hq.ne'
    simpa using h
  have h5 := (((hasDerivAt_pow 2 r).mul ((h2.const_mul 6).const_sub π)).div_const 2).add ((h4.const_mul 3).div_const 4)
  refine h5.congr_deriv ?_
  rw [h3]
  field_simp
  ring

theorem integral_radius : ∫ r in (1 / 2 : ℝ)..(1 / √3), r * (π - 6 * psi r) = √3 / 4 - π / 8 := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle : (1 / 2 : ℝ) ≤ 1 / √3 := by
    apply one_div_le_one_div_of_le h3
    nlinarith
  have hψc : ContinuousOn psi (Set.Icc (1 / 2) (1 / √3)) := by
    refine Real.continuous_arccos.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)
    have := hx.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => r ^ 2 * (π - 6 * psi r) / 2 + 3 * √(4 * r ^ 2 - 1) / 4) hle
    (by fun_prop) (fun r hr => hasDerivAt_prim hr.1)
    (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hle]; fun_prop))]
  have e1 : psi (1 / √3) = π / 6 := by
    rw [psi, show (2 * (1 / √3))⁻¹ = √3 / 2 by field_simp, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have e2 : psi (1 / 2) = 0 := psi_of_le_half (by norm_num) le_rfl
  have e3 : √(4 * (1 / √3) ^ 2 - 1) = 1 / √3 := by
    rw [show 4 * (1 / √3) ^ 2 - 1 = (1 / √3) ^ 2 by rw [div_pow, h33]; norm_num, Real.sqrt_sq (by positivity)]
  have e4 : √(4 * (1 / 2 : ℝ) ^ 2 - 1) = 0 := by norm_num
  have e5 : 1 / √3 = √3 / 3 := by
    rw [div_eq_div_iff h3.ne' (by norm_num)]
    nlinarith
  simp only [e1, e2, e3, e4]
  rw [e5]
  ring

theorem radius_nonneg {r : ℝ} (hr : 0 < r) (hr3 : r ^ 2 ≤ 1 / 3) : 0 ≤ r * (π - 6 * psi r) :=
  mul_nonneg hr.le (by linarith [psi_le hr hr3])

theorem lintegral_radius : ENNReal.ofReal (√3 / 4) ≤ ∫⁻ r in Set.Ioc 0 (1 / √3), ENNReal.ofReal (r * (π - 6 * psi r)) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hπ := Real.pi_pos
  have hle : (1 / 2 : ℝ) ≤ 1 / √3 := by
    apply one_div_le_one_div_of_le h3
    nlinarith
  have hsq : ∀ r : ℝ, 0 < r → r ≤ 1 / √3 → r ^ 2 ≤ 1 / 3 := by
    intro r h0 h1
    calc r ^ 2 ≤ (1 / √3) ^ 2 := pow_le_pow_left₀ h0.le h1 2
      _ = 1 / 3 := by rw [div_pow, h33]; norm_num
  have hψc : ContinuousOn psi (Set.Icc (1 / 2) (1 / √3)) := by
    refine Real.continuous_arccos.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)
    have := hx.1
    positivity
  have h1 : ∫⁻ r in Set.Ioc 0 (1 / 2 : ℝ), ENNReal.ofReal (r * (π - 6 * psi r)) = ENNReal.ofReal (π / 8) := by
    have e : ∫⁻ r in Set.Ioc 0 (1 / 2 : ℝ), ENNReal.ofReal (r * (π - 6 * psi r)) = ∫⁻ r in Set.Ioc 0 (1 / 2 : ℝ), ENNReal.ofReal (r * π) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      simp only [psi_of_le_half hr.1 hr.2, mul_zero, sub_zero]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_mul_const, integral_id]
      congr 1
      ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact mul_nonneg hr.1.le hπ.le
  have h2 : ∫⁻ r in Set.Ioc (1 / 2) (1 / √3), ENNReal.ofReal (r * (π - 6 * psi r)) = ENNReal.ofReal (√3 / 4 - π / 8) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le hle, integral_radius]
    · exact (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have h0 : 0 < r := by linarith [hr.1]
      exact radius_nonneg h0 (hsq r h0 hr.2)
  have hpos : 0 ≤ √3 / 4 - π / 8 := by
    rw [← integral_radius]
    refine intervalIntegral.integral_nonneg hle fun r hr => ?_
    have h0 : 0 < r := by linarith [hr.1]
    exact radius_nonneg h0 (hsq r h0 hr.2)
  rw [← Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ 1 / 2 by norm_num) hle, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), h1, h2,
    ← ENNReal.ofReal_add (by positivity) hpos]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The half cell lemma.** `Y`: the neighbours of 0, at distance at least 1 from 0 and from each other. The points below 0, within `1/√3` of 0 and nearer to 0 than
to every neighbour, have area at least `√3/4`. -/
theorem volume_halfCell_ge (hY1 : ∀ y ∈ Y, 1 ≤ nsq y) (hY2 : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ nsq (y₁ - y₂)) :
    ENNReal.ofReal (√3 / 4) ≤ volume (cellSet Y ∩ {z | z.2 < 0}) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmeas : MeasurableSet (cellSet Y ∩ {z : ℝ × ℝ | z.2 < 0}) := (measurableSet_cellSet Y).inter (measurableSet_lt measurable_snd measurable_const)
  set H := cellSet Y ∩ {z : ℝ × ℝ | z.2 < 0} with hH
  have hmeas2 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact (measurable_one.indicator hmeas).comp (by fun_prop)
  have hpolar : volume H = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-π) π,
      ENNReal.ofReal r * H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r * Real.cos θ, r * Real.sin θ) := by
    rw [← lintegral_indicator_one hmeas, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have e : (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p)) =
        fun q : ℝ × ℝ => ENNReal.ofReal q.1 * H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := by
      funext p
      rw [polarCoord_symm_apply, smul_eq_mul]
    rw [e, lintegral_prod _ hmeas2.aemeasurable]
  rw [hpolar]
  refine lintegral_radius.trans ((lintegral_mono_ae ?_).trans (lintegral_mono_set (Set.Ioc_subset_Ioi_self)))
  -- the radius `1/√3` itself is a null set
  have hne : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 (1 / √3))), r ≠ 1 / √3 := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with r hr hr1
  have hr0 : 0 < r := hr.1
  have hlt : r < 1 / √3 := lt_of_le_of_ne hr.2 hr1
  have hr3 : r ^ 2 < 1 / 3 := by
    calc r ^ 2 < (1 / √3) ^ 2 := pow_lt_pow_left₀ hlt hr0.le two_ne_zero
      _ = 1 / 3 := by rw [div_pow, h33]; norm_num
  have hbm : MeasurableSet (bad Y r) := by
    have : bad Y r = ⋃ y ∈ Y, {θ | nsq y ≤ 2 * r * tdot θ y} := by
      ext θ
      simp [bad]
    rw [this]
    exact Finset.measurableSet_biUnion Y fun y _ => measurableSet_le measurable_const (by unfold E99.DensityBound.tdot; fun_prop)
  rw [ENNReal.ofReal_mul hr0.le]
  calc ENNReal.ofReal r * ENNReal.ofReal (π - 6 * psi r) ≤ ENNReal.ofReal r * volume (Set.Ioo (-π) 0 \ bad Y r) :=
        mul_le_mul_right (volume_good_ge hY1 hY2 hr0 hr3.le) _
    _ = ∫⁻ θ in Set.Ioo (-π) 0 \ bad Y r, ENNReal.ofReal r := by rw [setLIntegral_const]
    _ ≤ ∫⁻ θ in Set.Ioo (-π) 0 \ bad Y r, ENNReal.ofReal r * H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r * Real.cos θ, r * Real.sin θ) := by
        refine setLIntegral_mono' (measurableSet_Ioo.diff hbm) fun θ hθ => ?_
        have hin : (r * Real.cos θ, r * Real.sin θ) ∈ H := by
          refine ⟨(mem_cellSet_ray Y r θ).2 ⟨hr3, fun y hy => ?_⟩, ?_⟩
          · by_contra h
            exact hθ.2 ⟨y, hy, not_lt.1 h⟩
          · exact mul_neg_of_pos_of_neg hr0 (Real.sin_neg_of_neg_of_neg_pi_lt hθ.1.2 hθ.1.1)
        rw [Set.indicator_of_mem hin, Pi.one_apply, mul_one]
    _ ≤ _ := by
        refine lintegral_mono_set ?_
        rintro θ hθ
        exact ⟨hθ.1.1, hθ.1.2.trans Real.pi_pos⟩

end

end E99Hoop.WallPack
