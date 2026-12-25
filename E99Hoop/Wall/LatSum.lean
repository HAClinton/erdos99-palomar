module

public import E99Hoop.Wall.Statements
public import E99Hoop.Wall.LatSumCell

@[expose] public section

/-!
# Lattice sums of a function of the height (Lean push HWALL, helper A)

* `card_rect_le`, `ncard_rect_le`: a 1-separated set has at most `(4/3)(a + 1)(b + 1)` points in a rectangle `a × b`; `rect_finite`: finitely many.
* `latSum : LatSum`, and `latSum_explicit` with the constant 6.

The proof compares the sum with the integral by the symmetric cell kernel of `LatSumCell.lean`.
-/

open scoped EuclideanGeometry ENNReal
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- A closed rectangle with sides along the axes. -/
def rect (x₀ x₁ y₀ y₁ : ℝ) : Set ℝ² := {z | (x₀ ≤ z 0 ∧ z 0 ≤ x₁) ∧ y₀ ≤ z 1 ∧ z 1 ≤ y₁}

theorem measurableSet_rect (x₀ x₁ y₀ y₁ : ℝ) : MeasurableSet (rect x₀ x₁ y₀ y₁) := by
  have c0 : Measurable fun z : ℝ² => z 0 := by fun_prop
  have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
  exact (c0 (measurableSet_Icc (a := x₀) (b := x₁))).inter (c1 (measurableSet_Icc (a := y₀) (b := y₁)))

theorem volume_rect (x₀ x₁ y₀ y₁ : ℝ) : volume (rect x₀ x₁ y₀ y₁) = ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) := by
  have hpre : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) ⁻¹' rect x₀ x₁ y₀ y₁ = Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁ := by
    ext p
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
    rfl
  rw [← mp_coords.measure_preimage (measurableSet_rect _ _ _ _).nullMeasurableSet, hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

theorem isBounded_rect (x₀ x₁ y₀ y₁ : ℝ) : Bornology.IsBounded (rect x₀ x₁ y₀ y₁) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := (|x₀| + |x₁|) + (|y₀| + |y₁|))).subset ?_
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h5 : |p 0| ≤ |x₀| + |x₁| := abs_le.2 ⟨by linarith [neg_abs_le x₀, abs_nonneg x₁], by linarith [le_abs_self x₁, abs_nonneg x₀]⟩
  have h6 : |p 1| ≤ |y₀| + |y₁| := abs_le.2 ⟨by linarith [neg_abs_le y₀, abs_nonneg y₁], by linarith [le_abs_self y₁, abs_nonneg y₀]⟩
  have h7 : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
    rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
    nlinarith [mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
  have h8 := abs_le_of_sq_le_sq' h7 (by positivity)
  linarith [h8.2]

theorem rect_finite {X : Set ℝ²} (hs : Sep X) (x₀ x₁ y₀ y₁ : ℝ) : (X ∩ rect x₀ x₁ y₀ y₁).Finite := hs.finite_inter (isBounded_rect _ _ _ _)

/-- **Points of a 1-separated set in a rectangle**, for a finite set. -/
theorem card_rect_le {S : Finset ℝ²} (hs : Sep (S : Set ℝ²)) {x₀ y₀ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ p ∈ S, p ∈ rect x₀ (x₀ + a) y₀ (y₀ + b)) : (S.card : ℝ) ≤ 4 / 3 * ((a + 1) * (b + 1)) := by
  have h1 : volume (⋃ p ∈ S, Metric.ball p (1 / 2)) = ∑ p ∈ S, volume (Metric.ball p (1 / 2)) :=
    measure_biUnion_finset (fun p hp q hq hne => Metric.ball_disjoint_ball (by have := hs p hp q hq hne; linarith)) fun p _ => measurableSet_ball
  have h2 : (⋃ p ∈ S, Metric.ball p (1 / 2)) ⊆ rect (x₀ - 1 / 2) (x₀ + a + 1 / 2) (y₀ - 1 / 2) (y₀ + b + 1 / 2) := by
    refine Set.iUnion₂_subset fun p hp z hz => ?_
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h p hp
    rw [Metric.mem_ball, dist_eq_norm] at hz
    obtain ⟨h3, h4⟩ := LatK.abs_coord_le (z - p)
    rw [PiLp.sub_apply] at h3 h4
    have h5 := abs_le.1 (h3.trans hz.le)
    have h6 := abs_le.1 (h4.trans hz.le)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have h3 := measure_mono (μ := volume) h2
  have h4 : ∀ p : ℝ², ENNReal.ofReal (3 / 4) ≤ volume (Metric.ball p (1 / 2)) := by
    intro p
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [Real.pi_gt_three]
  have h5 : ENNReal.ofReal (S.card * (3 / 4)) ≤ ENNReal.ofReal ((a + 1) * (b + 1)) := by
    calc ENNReal.ofReal (S.card * (3 / 4)) = ∑ _p ∈ S, ENNReal.ofReal (3 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ∑ p ∈ S, volume (Metric.ball p (1 / 2)) := Finset.sum_le_sum fun p _ => h4 p
      _ ≤ _ := by
          rw [← h1]
          refine h3.trans (le_of_eq ?_)
          rw [volume_rect, ← ENNReal.ofReal_mul (by linarith)]
          congr 1
          ring
  have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  linarith

/-- **Points of a 1-separated set in a rectangle.** -/
theorem ncard_rect_le {X : Set ℝ²} (hs : Sep X) (x₀ y₀ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((X ∩ rect x₀ (x₀ + a) y₀ (y₀ + b)).ncard : ℝ) ≤ 4 / 3 * ((a + 1) * (b + 1)) := by
  have hf := rect_finite hs x₀ (x₀ + a) y₀ (y₀ + b)
  rw [Set.ncard_eq_toFinset_card _ hf]
  refine card_rect_le (x₀ := x₀) (y₀ := y₀) (hs.mono fun p hp => ?_) ha hb fun p hp => ?_
  · exact ((hf.mem_toFinset).1 hp).1
  · exact ((hf.mem_toFinset).1 hp).2

/-- A function of the height over a stretch: Fubini. -/
theorem integral_stretch (φ : ℝ → ℝ) (hφ : Measurable φ) (s : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∫ z : ℝ², (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * φ (z 1) = N * ∫ y, φ y := by
  have c0 : Measurable fun z : ℝ² => z 0 := by fun_prop
  have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
  have hi : Measurable ((Set.Ico s (s + N)).indicator fun _ => (1 : ℝ)) := measurable_const.indicator measurableSet_Ico
  have h := integral_map (μ := (volume : Measure (ℝ × ℝ))) mp_coords.measurable.aemeasurable
    (f := fun z : ℝ² => (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * φ (z 1)) ((hi.comp c0).mul (hφ.comp c1)).aestronglyMeasurable
  rw [mp_coords.map_eq] at h
  rw [h, Measure.volume_eq_prod]
  have h2 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) ((Set.Ico s (s + N)).indicator fun _ => (1 : ℝ)) φ
  have h3 : ∫ x, (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) x = N := by
    rw [integral_indicator measurableSet_Ico, setIntegral_const, measureReal_def, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hN, smul_eq_mul, mul_one]
  rw [h3] at h2
  rw [← h2]
  rfl

/-- **Lattice sums**, with the constant 6. -/
theorem latSum_explicit (τ : ℝ) (o : ℝ²) (φ : ℝ → ℝ) (L A B : ℝ) (kinks : Finset ℝ) (s N : ℝ) (hL0 : 0 ≤ L) (hAB : A ≤ B) (hN : 0 ≤ N)
    (hL : ∀ y z, |φ y - φ z| ≤ L * |y - z|) (h1 : ∀ y, |φ y| ≤ 1) (h0 : ∀ y, y ∉ Set.Icc A B → φ y = 0)
    (haff : ∀ y, (∀ k ∈ kinks, 2 < |y - k|) → ∃ a b : ℝ, ∀ z, |z - y| ≤ 2 → φ z = a * z + b) :
    |√3 / 2 * (∑ᶠ p ∈ latStretch τ o s N, φ (p 1)) - N * ∫ y, φ y| ≤ 6 * (L * kinks.card * (N + 1) + (B - A + 1)) := by
  classical
  have c0 : Measurable fun z : ℝ² => z 0 := by fun_prop
  have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
  have hφ : Continuous φ := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun y z => by
    rw [Real.dist_eq, Real.dist_eq]
    exact hL y z).continuous
  have h3 : √3 ≤ 9 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  -- the sites that matter
  have hfin : {p ∈ latStretch τ o s N | A - 1 ≤ p 1 ∧ p 1 ≤ B + 1}.Finite := by
    refine (rect_finite (sep_unitLattice τ o) s (s + N) (A - 1) (B + 1)).subset ?_
    rintro p ⟨⟨hp, h4, h5⟩, h6⟩
    exact ⟨hp, ⟨h4, h5.le⟩, h6⟩
  set S := hfin.toFinset with hSdef
  have hS : ∀ q, q ∈ S ↔ (q ∈ unitLattice τ o ∧ s ≤ q 0 ∧ q 0 < s + N) ∧ A - 1 ≤ q 1 ∧ q 1 ≤ B + 1 := fun q => by
    rw [hSdef, Set.Finite.mem_toFinset]
    rfl
  have hSΛ : ∀ q ∈ S, q ∈ unitLattice τ o := fun q hq => ((hS q).1 hq).1.1
  have hsum : ∑ᶠ p ∈ latStretch τ o s N, φ (p 1) = ∑ q ∈ S, φ (q 1) := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext q
    simp only [Set.mem_inter_iff, Finset.mem_coe, Function.mem_support]
    refine and_congr_left fun hq => ?_
    have hq1 : q 1 ∈ Set.Icc A B := by
      by_contra hc
      exact hq (h0 _ hc)
    rw [hS]
    exact ⟨fun h => ⟨h, by linarith [hq1.1], by linarith [hq1.2]⟩, fun h => h.1⟩
  -- the mean over the cell of a site
  set m : ℝ² → ℝ := fun q => ∫ z, LatK.ker τ (z - q) * φ (z 1) with hm
  have hint : ∀ q : ℝ², Integrable fun z : ℝ² => LatK.ker τ (z - q) * φ (z 1) := fun q =>
    ((LatK.integrable_ker τ).comp_sub_right q).mul_bdd (c := 1) (hφ.measurable.comp c1).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact h1 _)
  have hm2 : ∀ q : ℝ², m q = ∫ w, LatK.ker τ w * φ (q 1 + w 1) := fun q => by
    change ∫ z, LatK.ker τ (z - q) * φ (z 1) = _
    rw [← integral_sub_right_eq_self (fun w : ℝ² => LatK.ker τ w * φ (q 1 + w 1)) q]
    congr 1
    funext z
    rw [PiLp.sub_apply, add_sub_cancel]
  -- the sites near a kink
  have near : ∀ k : ℝ, ((S.filter fun q => |q 1 - k| ≤ 2).card : ℝ) ≤ 4 / 3 * ((N + 1) * (4 + 1)) := fun k => by
    refine card_rect_le (x₀ := s) (y₀ := k - 2) (((sep_unitLattice τ o)).mono fun q hq => ?_) hN (by norm_num) fun q hq => ?_
    · exact hSΛ q (Finset.mem_filter.1 hq).1
    · obtain ⟨hq, hk⟩ := Finset.mem_filter.1 hq
      obtain ⟨⟨-, h4, h5⟩, -⟩ := (hS q).1 hq
      have := abs_le.1 hk
      exact ⟨⟨h4, h5.le⟩, by linarith [this.1], by linarith [this.2]⟩
  have E1 : |∑ q ∈ S, (√3 / 2 * φ (q 1) - m q)| ≤ 6 * (L * kinks.card * (N + 1)) := by
    have hle : ∀ q ∈ S, |√3 / 2 * φ (q 1) - m q| ≤ ∑ k ∈ kinks, if |q 1 - k| ≤ 2 then √3 / 2 * L else 0 := by
      intro q _
      have hnn : ∀ k ∈ kinks, 0 ≤ if |q 1 - k| ≤ 2 then √3 / 2 * L else 0 := fun k _ => by split_ifs <;> positivity
      by_cases hk : ∃ k ∈ kinks, |q 1 - k| ≤ 2
      · obtain ⟨k, hk, hk2⟩ := hk
        refine le_trans ?_ (Finset.single_le_sum hnn hk)
        rw [if_pos hk2, hm2]
        exact LatK.abs_mean_sub_le τ hφ hL hL0 _
      · push Not at hk
        obtain ⟨a, b, hab⟩ := haff (q 1) hk
        rw [hm2, LatK.mean_eq τ hab, sub_self, abs_zero]
        exact Finset.sum_nonneg hnn
    calc |∑ q ∈ S, (√3 / 2 * φ (q 1) - m q)| ≤ ∑ q ∈ S, |√3 / 2 * φ (q 1) - m q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ S, ∑ k ∈ kinks, (if |q 1 - k| ≤ 2 then √3 / 2 * L else 0) := Finset.sum_le_sum hle
      _ = ∑ k ∈ kinks, ((S.filter fun q => |q 1 - k| ≤ 2).card : ℝ) * (√3 / 2 * L) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _k ∈ kinks, 6 * (L * (N + 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h4 : 0 ≤ L * (N + 1) := by positivity
          calc ((S.filter fun q => |q 1 - k| ≤ 2).card : ℝ) * (√3 / 2 * L) ≤ 4 / 3 * ((N + 1) * (4 + 1)) * (√3 / 2 * L) :=
                mul_le_mul_of_nonneg_right (near k) (by positivity)
            _ = 10 / 3 * √3 * (L * (N + 1)) := by ring
            _ ≤ 6 * (L * (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) h4
      _ = 6 * (L * kinks.card * (N + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  -- the ends of the stretch
  set I : ℝ → ℝ := (Set.Ico s (s + N)).indicator fun _ => (1 : ℝ) with hI
  have hIm : Measurable I := measurable_const.indicator measurableSet_Ico
  set R₁ := rect (s - 1) (s + 1) A B with hR₁
  set R₂ := rect (s + N - 1) (s + N + 1) A B with hR₂
  have hvol : ∀ x : ℝ, volume (rect (x - 1) (x + 1) A B) = ENNReal.ofReal (2 * (B - A)) := fun x => by
    rw [volume_rect, ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  have hRi : ∀ x : ℝ, Integrable ((rect (x - 1) (x + 1) A B).indicator fun _ => (1 : ℝ)) := fun x =>
    (integrable_indicator_iff (measurableSet_rect _ _ _ _)).2 (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
  have hRint : ∀ x : ℝ, ∫ z, (rect (x - 1) (x + 1) A B).indicator (fun _ => (1 : ℝ)) z = 2 * (B - A) := fun x => by
    rw [integral_indicator (measurableSet_rect _ _ _ _), setIntegral_const, measureReal_def, hvol, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
  have key : ∀ z : ℝ², |(∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1)| ≤ R₁.indicator (fun _ => (1 : ℝ)) z + R₂.indicator (fun _ => (1 : ℝ)) z := by
    intro z
    have n1 : 0 ≤ R₁.indicator (fun _ => (1 : ℝ)) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have n2 : 0 ≤ R₂.indicator (fun _ => (1 : ℝ)) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hz : z 1 ∈ Set.Icc A B
    swap
    · rw [h0 _ hz, mul_zero, abs_zero]
      exact add_nonneg n1 n2
    have hI01 : 0 ≤ I (z 0) ∧ I (z 0) ≤ 1 := by
      rw [hI]
      by_cases h : z 0 ∈ Set.Ico s (s + N)
      · rw [Set.indicator_of_mem h]
        norm_num
      · rw [Set.indicator_of_notMem h]
        norm_num
    have hK0 := LatK.ksum_nonneg τ S z
    have hK1 := LatK.ksum_le_one hSΛ z
    have hle : |(∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.2 ⟨by linarith [hI01.2], by linarith [hI01.1]⟩) (abs_nonneg _) (h1 _)
    by_cases r1 : z ∈ R₁
    · rw [Set.indicator_of_mem r1]
      linarith
    by_cases r2 : z ∈ R₂
    · rw [Set.indicator_of_mem r2]
      linarith
    -- far from both ends the sum and the indicator agree
    have hdiff : ∑ q ∈ S, LatK.ker τ (z - q) - I (z 0) = 0 := by
      have close : ∀ q : ℝ², ‖z - q‖ ≤ 1 → |z 0 - q 0| ≤ 1 ∧ |z 1 - q 1| ≤ 1 := fun q hq => by
        obtain ⟨h4, h5⟩ := LatK.abs_coord_le (z - q)
        rw [PiLp.sub_apply] at h4 h5
        exact ⟨h4.trans hq, h5.trans hq⟩
      by_cases hin : s + 1 < z 0 ∧ z 0 < s + N - 1
      · have hmem : z 0 ∈ Set.Ico s (s + N) := ⟨by linarith [hin.1], by linarith [hin.2]⟩
        rw [LatK.ksum_eq_one hSΛ fun q hq hqz => ?_, hI, Set.indicator_of_mem hmem, sub_self]
        obtain ⟨h4, h5⟩ := close q hqz
        rw [abs_le] at h4 h5
        exact (hS q).2 ⟨⟨hq, by linarith [hin.1, h4.2], by linarith [hin.2, h4.1]⟩, by linarith [hz.1, h5.2], by linarith [hz.2, h5.1]⟩
      · have hout : z 0 < s - 1 ∨ s + N + 1 < z 0 := by
          by_contra hc
          push Not at hc
          by_cases h4 : z 0 ≤ s + 1
          · exact r1 ⟨⟨hc.1, h4⟩, hz⟩
          · push Not at h4
            refine r2 ⟨⟨?_, hc.2⟩, hz⟩
            by_contra h5
            push Not at h5
            exact hin ⟨h4, h5⟩
        rw [LatK.ksum_eq_zero fun q hq => ?_, hI, Set.indicator_of_notMem, sub_self]
        · rintro ⟨h4, h5⟩
          rcases hout with h | h <;> linarith
        · by_contra hc
          push Not at hc
          have h4 := abs_le.1 (close q hc).1
          obtain ⟨⟨-, h5, h6⟩, -⟩ := (hS q).1 hq
          rcases hout with h | h
          · linarith [h4.1]
          · linarith [h4.2]
    rw [hdiff, zero_mul, abs_zero]
    exact add_nonneg n1 n2
  have hsumint : Integrable fun z : ℝ² => ∑ q ∈ S, LatK.ker τ (z - q) * φ (z 1) := integrable_finsetSum _ fun q _ => hint q
  have hGi : Integrable fun z : ℝ² => (∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1) := by
    refine ((hRi s).add (hRi (s + N))).mono' ?_ (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact key z)
    refine (((Finset.measurable_sum _ fun q _ => (LatK.measurable_ker τ).comp (measurable_id.sub_const q)).sub (hIm.comp c0)).mul
      (hφ.measurable.comp c1)).aestronglyMeasurable
  have hsplit : ∑ q ∈ S, m q - N * ∫ y, φ y = ∫ z : ℝ², (∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1) := by
    have h4 : (fun z : ℝ² => I (z 0) * φ (z 1)) =
        fun z => ∑ q ∈ S, LatK.ker τ (z - q) * φ (z 1) - (∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1) := by
      funext z
      rw [← Finset.sum_mul]
      ring
    have h5 := integral_stretch φ hφ.measurable s hN
    change ∫ z : ℝ², I (z 0) * φ (z 1) = _ at h5
    rw [h4, integral_sub hsumint hGi, integral_finsetSum _ fun q _ => hint q] at h5
    rw [← h5]
    ring
  have E2 : |∑ q ∈ S, m q - N * ∫ y, φ y| ≤ 4 * (B - A) := by
    rw [hsplit, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hRi s).add (hRi (s + N))) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact key z)).trans (le_of_eq ?_)
    have h4 := integral_add (hRi s) (hRi (s + N))
    rw [hRint, hRint] at h4
    refine Eq.trans h4 ?_
    ring
  have hfinal : √3 / 2 * (∑ q ∈ S, φ (q 1)) - N * ∫ y, φ y = ∑ q ∈ S, (√3 / 2 * φ (q 1) - m q) + (∑ q ∈ S, m q - N * ∫ y, φ y) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [hsum, hfinal]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **`LatSum` holds.** -/
theorem latSum : LatSum :=
  ⟨6, by norm_num, fun τ o φ L A B kinks s N hL0 hAB hN hL h1 h0 haff => latSum_explicit τ o φ L A B kinks s N hL0 hAB hN hL h1 h0 haff⟩

end

end E99Hoop
