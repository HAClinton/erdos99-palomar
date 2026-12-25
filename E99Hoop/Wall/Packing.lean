module

public import E99Hoop.Wall.PackCell

@[expose] public section

/-!
# Walls cost at least 0 (Lean push HWALL, helper D)

`wallPacking : WallPacking`, the lower half of Lemma 4.2 of the text, by areas in place of Oler's inequality. The plots of the points of a wall (`PackCell.lean`) are disjoint,
lie in `{y ≤ √3/4}` and have area at least `√3/2`. The ramp sum is compared with the integral of the ramp over the plots:

* a plot at depth ≤ T - 1 sees only the value 1;
* a plot of a site with all sites within 2 of it in the lattice part is symmetric in its point, and the ramp is affine on it, so there is no error (`plot_symm`);
* every other point costs at most `1/K`, and there are at most `C(N + T + K + 1)` of them (`card_le_box`).

`packing_sum` is the finite inequality with its constants. Then `w_nonneg : 0 ≤ w τ`, `bddBelow_wallCosts` and `w_le_eRim`.
-/

open scoped EuclideanGeometry ENNReal
open Real MeasureTheory

namespace E99Hoop.WallPack

noncomputable section

theorem continuous_ramp (T K : ℝ) : Continuous (ramp T K) := by
  unfold ramp
  fun_prop

theorem ramp_step {T K x y : ℝ} (hK : 0 < K) (h : y ≤ x + 1) : ramp T K x - 1 / K ≤ ramp T K y := by
  have h0 : 0 < 1 / K := by positivity
  have h1 : (T + K - x) / K - 1 / K ≤ (T + K - y) / K := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hK.le
  rw [sub_le_iff_le_add]
  refine max_le (add_nonneg (ramp_nonneg _ _ _) h0.le) ?_
  rcases le_total 1 ((T + K - y) / K) with h2 | h2
  · refine (min_le_left _ _).trans ?_
    rw [ramp, min_eq_left h2, max_eq_right zero_le_one]
    linarith
  · refine (min_le_right _ _).trans ?_
    have h3 : (T + K - y) / K ≤ ramp T K y := by
      rw [ramp, min_eq_right h2]
      exact le_max_right _ _
    linarith

theorem ramp_mid {T K x : ℝ} (hK : 0 < K) (h1 : T ≤ x) (h2 : x ≤ T + K) : ramp T K x = (T + K - x) / K := by
  rw [ramp, min_eq_right ((div_le_one hK).2 (by linarith)), max_eq_right (div_nonneg (by linarith) hK.le)]

/-- The ramp as a function on the plane. -/
def rampAt (T K : ℝ) (z : ℝ²) : ℝ := ramp T K (-z 1)

theorem continuous_rampAt (T K : ℝ) : Continuous (rampAt T K) := (continuous_ramp T K).comp (by fun_prop)

theorem integrableOn_rampAt (T K : ℝ) {S : Set ℝ²} (hS : volume S ≠ ⊤) : IntegrableOn (rampAt T K) S := by
  refine Measure.integrableOn_of_bounded (M := 1) hS (continuous_rampAt T K).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, rampAt, abs_of_nonneg (ramp_nonneg _ _ _)]
    exact ramp_le_one _ _ _

section
variable {F : Finset ℝ²} (hF : Sep (F : Set ℝ²)) (hy : ∀ q ∈ F, q 1 ≤ 0) {T K : ℝ} {p : ℝ²} (hp : p ∈ F)
include hF hy hp

/-- If the ramp is at least `c ≥ 0` on the plot, its integral there is at least `(√3/2)·c`. -/
theorem plot_const {c : ℝ} (hc : 0 ≤ c) (h : ∀ z ∈ plot F p, c ≤ rampAt T K z) : √3 / 2 * c ≤ ∫ z in plot F p, rampAt T K z := by
  have hfin := volume_plot_ne_top F p
  calc √3 / 2 * c ≤ volume.real (plot F p) * c := mul_le_mul_of_nonneg_right (real_plot_ge hF hy hp) hc
    _ = ∫ _z in plot F p, c := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ z in plot F p, rampAt T K z :=
        setIntegral_mono_on (integrableOn_const hfin) (integrableOn_rampAt T K hfin) (measurableSet_plot F p) h

/-- Any point: the error is at most `1/K`. -/
theorem plot_any (hK : 0 < K) : √3 / 2 * rampAt T K p ≤ (∫ z in plot F p, rampAt T K z) + 1 / K := by
  have h0 : 0 < 1 / K := by positivity
  have h1 := plot_const (T := T) (K := K) (c := max 0 (rampAt T K p - 1 / K)) hF hy hp (le_max_left _ _) fun z hz => by
    refine max_le (ramp_nonneg _ _ _) (ramp_step hK ?_)
    have := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
    linarith [this.1]
  have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (rampAt T K p - 1 / K)) (show 0 ≤ √3 / 2 by positivity)
  have h3 : √3 / 2 * (1 / K) ≤ 1 / K := by
    have := sqrt3_bounds.2
    nlinarith
  linarith

/-- A point above the ramp: no error. -/
theorem plot_top (hK : 0 < K) (h : -p 1 ≤ T - 1) : √3 / 2 * rampAt T K p ≤ ∫ z in plot F p, rampAt T K z := by
  have e : rampAt T K p = 1 := ramp_eq_one hK (by linarith)
  rw [e]
  refine plot_const hF hy hp zero_le_one fun z hz => ?_
  have := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
  exact (ramp_eq_one hK (by linarith [this.1])).ge

/-- A point in the middle of the ramp, round which the set is symmetric: no error. -/
theorem plot_symm (hK : 0 < K) (hT : 0 ≤ T) (h1 : T + 2 ≤ -p 1) (h2 : -p 1 ≤ T + K - 2) (hsym : ∀ q ∈ F, dist p q < 2 → p + p - q ∈ F) :
    √3 / 2 * rampAt T K p ≤ ∫ z in plot F p, rampAt T K z := by
  have hfin := volume_plot_ne_top F p
  have hint := integrableOn_rampAt T K hfin
  set σ : ℝ² → ℝ² := fun z => p + p - z with hσ
  have dσ : ∀ z w : ℝ², dist (σ z) (σ w) = dist z w := fun z w => by
    simp only [hσ]
    rw [dist_sub_left]
  have σp : σ p = p := add_sub_cancel_right p p
  have σσ : ∀ z, σ (σ z) = z := fun z => sub_sub_cancel _ _
  have maps : ∀ z ∈ plot F p, σ z ∈ plot F p := by
    intro z hz
    have hd : dist (σ z) p = dist z p := by
      conv_lhs => rw [← σp]
      exact dσ z p
    refine ⟨by rw [hd]; exact hz.1, ?_, fun q hq hne => ?_⟩
    · have h3 := abs_lt.1 ((abs_coord1_le (σ z) p).trans_lt (by rw [hd]; exact hz.1))
      linarith [h3.2, Real.sqrt_nonneg 3]
    · rw [hd]
      rcases lt_or_ge (dist p q) 2 with h | h
      · have h4 := hz.2.2 _ (hsym q hq h) fun h5 => hne (by
          have h6 : σ (σ q) = σ p := congrArg σ h5
          rwa [σσ, σp] at h6)
        have h7 : dist (σ z) q = dist z (σ q) := by
          rw [← dσ (σ z) q, σσ]
        rw [h7]
        exact h4
      · have h4 := dist_triangle p (σ z) q
        rw [dist_comm p (σ z), hd] at h4
        linarith [hz.1]
  have pre : σ ⁻¹' plot F p = plot F p := by
    ext z
    exact ⟨fun h => by have := maps _ h; rwa [σσ] at this, fun h => maps z h⟩
  have mp : MeasurePreserving σ volume volume := Measure.measurePreserving_sub_left volume (p + p)
  have emb : MeasurableEmbedding σ := (Homeomorph.subLeft (p + p)).measurableEmbedding
  have e1 : ∫ z in plot F p, rampAt T K (σ z) = ∫ z in plot F p, rampAt T K z := by
    have h := mp.setIntegral_preimage_emb emb (rampAt T K) (plot F p)
    rwa [pre] at h
  have hint2 : IntegrableOn (fun z => rampAt T K (σ z)) (plot F p) := by
    have h := (mp.integrableOn_comp_preimage emb (f := rampAt T K) (s := plot F p)).2 hint
    rwa [pre] at h
  have e2 : (∫ z in plot F p, rampAt T K z) + ∫ z in plot F p, rampAt T K (σ z) = ∫ _z in plot F p, 2 * rampAt T K p := by
    rw [← integral_add hint hint2]
    refine setIntegral_congr_fun (measurableSet_plot F p) fun z hz => ?_
    have h3 := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
    have h4 : (σ z) 1 = p 1 + p 1 - z 1 := by simp [hσ]
    simp only [rampAt]
    rw [h4, ramp_mid hK (by linarith [h3.2]) (by linarith [h3.1]), ramp_mid hK (by linarith [h3.1]) (by linarith [h3.2]),
      ramp_mid hK (by linarith) (by linarith)]
    field_simp
    ring
  rw [e1, setIntegral_const, smul_eq_mul] at e2
  have h5 := mul_le_mul_of_nonneg_right (real_plot_ge hF hy hp) (ramp_nonneg T K (-p 1))
  have e3 : rampAt T K p = ramp T K (-p 1) := rfl
  rw [e3] at e2 ⊢
  linarith

end

/-- The integral of the ramp over the heights up to `√3/4`. -/
theorem integral_ramp {T K : ℝ} (hK : 0 < K) (hT : 0 ≤ T) :
    ∫ y in Set.Icc (-(T + K + 1)) (√3 / 4), ramp T K (-y) = √3 / 4 + T + K / 2 := by
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hc : Continuous fun y => ramp T K (-y) := (continuous_ramp T K).comp continuous_neg
  have hi : ∀ a b, IntervalIntegrable (fun y => ramp T K (-y)) volume a b := fun a b => hc.intervalIntegrable a b
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ (-(T + K))) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(T + K)) (-T)) (hi _ _)]
  have i1 : ∫ y in (-(T + K + 1))..(-(T + K)), ramp T K (-y) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact ramp_eq_zero hK (by linarith [hy.2])
  have i2 : ∫ y in (-(T + K))..(-T), ramp T K (-y) = K / 2 := by
    rw [intervalIntegral.integral_congr (g := fun y => (T + K + y) / K)]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (T + K + y) ^ 2 / (2 * K))]
      · field_simp
        ring
      · intro y _
        have h5 : HasDerivAt (fun y : ℝ => T + K + y) 1 y := (hasDerivAt_id y).const_add (T + K)
        refine ((h5.pow 2).div_const (2 * K)).congr_deriv ?_
        field_simp
        norm_num
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      simp only
      rw [ramp_mid hK (by linarith [hy.2]) (by linarith [hy.1]), sub_neg_eq_add]
  have i3 : ∫ y in (-T)..(√3 / 4), ramp T K (-y) = √3 / 4 + T := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact ramp_eq_one hK (by linarith [hy.1])
  rw [i1, i2, i3]
  ring

theorem integral_box {T K N : ℝ} (hK : 0 < K) (hT : 0 ≤ T) (hN : 0 ≤ N) :
    ∫ z in box (-1) (N + 1) (-(T + K + 1)) (√3 / 4), rampAt T K z = (N + 2) * (√3 / 4 + T + K / 2) := by
  have emb : MeasurableEmbedding (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) := by
    refine mp_coords.measurable.measurableEmbedding fun p q h => ?_
    have h0 := congrFun (congrArg (fun v : ℝ² => (v : Fin 2 → ℝ)) h) 0
    have h1 := congrFun (congrArg (fun v : ℝ² => (v : Fin 2 → ℝ)) h) 1
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  rw [← mp_coords.setIntegral_preimage_emb emb, coords_preimage_box]
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ => ramp T K (-y))
    (Set.Icc (-1) (N + 1)) (Set.Icc (-(T + K + 1)) (√3 / 4))
  rw [integral_ramp hK hT, setIntegral_const, Real.volume_real_Icc_of_le (by linarith)] at h
  simp only [one_mul, smul_eq_mul, mul_one] at h
  rw [Measure.volume_eq_prod]
  refine Eq.trans ?_ (h.trans (by ring))
  rfl

/-- The reflection of a site in a site is a site. -/
theorem lattice_reflect {τ : ℝ} {o p q : ℝ²} (hp : p ∈ unitLattice τ o) (hq : q ∈ unitLattice τ o) : p + p - q ∈ unitLattice τ o := by
  rw [mem_unitLattice] at *
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨c, d, rfl⟩ := hq
  refine ⟨2 * a - c, 2 * b - d, ?_⟩
  push_cast
  module

open Classical in
/-- 1 where `P` holds, else 0. -/
def ci (P : ℝ² → Prop) (p : ℝ²) : ℝ := if P p then 1 else 0

theorem ci_nonneg (P : ℝ² → Prop) (p : ℝ²) : 0 ≤ ci P p := by
  unfold ci
  split_ifs <;> norm_num

theorem ci_eq_one {P : ℝ² → Prop} {p : ℝ²} (h : P p) : ci P p = 1 := if_pos h

open Classical in
theorem sum_ci (P : ℝ² → Prop) (S : Finset ℝ²) : ∑ p ∈ S, ci P p = ((S.filter P).card : ℝ) := by
  unfold ci
  rw [Finset.sum_boole]

/-- At most `2(a + 2)(b + 2)` points have the property `P`, if all of them lie in a box `a × b`. -/
theorem sum_ci_le {F S : Finset ℝ²} (hF : Sep (F : Set ℝ²)) (hy : ∀ q ∈ F, q 1 ≤ 0) (hS : S ⊆ F) {P : ℝ² → Prop} {x₀ a y₀ b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hin : ∀ p ∈ S, P p → (x₀ ≤ p 0 ∧ p 0 ≤ x₀ + a) ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + b) : ∑ p ∈ S, ci P p ≤ 2 * (a + 2) * (b + 2) := by
  classical
  rw [sum_ci]
  refine card_le_box (x₀ := x₀) (y₀ := y₀) hF hy ((Finset.filter_subset _ _).trans hS) ha hb fun p hp => ?_
  exact hin p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2

/-- **The packing inequality for a finite piece of a wall**, with constants. -/
theorem packing_sum {τ N K T : ℝ} {o : ℝ²} {X : Set ℝ²} (hN : 0 < N) (hK : 0 < K) (hT : 0 ≤ T) (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0)
    (hl : ∀ p : ℝ², 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ o)) :
    √3 / 2 * ∑ᶠ p ∈ strip X 0 N (T + K), ramp T K (-p 1) ≤
      (N + 2) * (√3 / 4 + T + K / 2) + (18 * (N + 2) + 16 * (T + K + 2)) * (1 / K) := by
  classical
  have h0K : 0 < 1 / K := by positivity
  have hfS := strip_finite hs hy 0 N (T + K)
  have hfF := strip_finite hs hy (-3) (N + 6) (T + K + 3)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfS]
  set S := hfS.toFinset with hS
  set F := hfF.toFinset with hFdef
  have mS : ∀ p, p ∈ S ↔ p ∈ X ∧ 0 ≤ p 0 ∧ p 0 < 0 + N ∧ -(T + K) ≤ p 1 := fun p => by rw [hS, Set.Finite.mem_toFinset]; rfl
  have mF : ∀ p, p ∈ F ↔ p ∈ X ∧ -3 ≤ p 0 ∧ p 0 < -3 + (N + 6) ∧ -(T + K + 3) ≤ p 1 := fun p => by rw [hFdef, Set.Finite.mem_toFinset]; rfl
  have hSF : S ⊆ F := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := (mS p).1 hp
    exact (mF p).2 ⟨h1, by linarith, by linarith, by linarith⟩
  have hFs : Sep (F : Set ℝ²) := hs.mono fun p hp => ((mF p).1 hp).1
  have hFy : ∀ q ∈ F, q 1 ≤ 0 := fun q hq => hy q ((mF q).1 hq).1
  -- the four kinds of points with an error
  set P1 : ℝ² → Prop := fun p => T - 1 ≤ -p 1 ∧ -p 1 ≤ T + 2 with hP1
  set P2 : ℝ² → Prop := fun p => T + K - 2 ≤ -p 1 with hP2
  set P3 : ℝ² → Prop := fun p => p 0 ≤ 2 with hP3
  set P4 : ℝ² → Prop := fun p => N - 2 ≤ p 0 with hP4
  have term : ∀ p ∈ S, √3 / 2 * ramp T K (-p 1) ≤ (∫ z in plot F p, rampAt T K z) +
      (ci P1 p + ci P2 p + ci P3 p + ci P4 p) * (1 / K) := by
    intro p hp
    obtain ⟨hpX, hp1, hp2, hp3⟩ := (mS p).1 hp
    have i1 := ci_nonneg P1 p
    have i2 := ci_nonneg P2 p
    have i3 := ci_nonneg P3 p
    have i4 := ci_nonneg P4 p
    have any := plot_any (T := T) (K := K) hFs hFy (hSF hp) hK
    change √3 / 2 * rampAt T K p ≤ _
    by_cases hbad : P1 p ∨ P2 p ∨ P3 p ∨ P4 p
    · have h1 : (1 : ℝ) ≤ ci P1 p + ci P2 p + ci P3 p + ci P4 p := by
        rcases hbad with h | h | h | h
        · rw [ci_eq_one h]
          linarith
        · rw [ci_eq_one h]
          linarith
        · rw [ci_eq_one h]
          linarith
        · rw [ci_eq_one h]
          linarith
      have h2 := mul_le_mul_of_nonneg_right h1 h0K.le
      linarith
    · simp only [hP1, hP2, hP3, hP4, not_or, not_and_or, not_le] at hbad
      obtain ⟨b1, b2, b3, b4⟩ := hbad
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by linarith) h0K.le))
      rcases b1 with b1 | b1
      · exact plot_top hFs hFy (hSF hp) hK b1.le
      · refine plot_symm hFs hFy (hSF hp) hK hT b1.le b2.le fun q hq hd => ?_
        have d0 := abs_lt.1 ((abs_coord0_le p q).trans_lt hd)
        have d1 := abs_lt.1 ((abs_coord1_le p q).trans_lt hd)
        have hqX := ((mF q).1 hq).1
        have hpL := (hl p (by linarith) (by linarith) (by linarith) (by linarith)).1 hpX
        have hqL := (hl q (by linarith [d0.2]) (by linarith [d0.1]) (by linarith [d1.2]) (by linarith [d1.1])).1 hqX
        have e0 : (p + p - q) 0 = p 0 + p 0 - q 0 := by simp
        have e1 : (p + p - q) 1 = p 1 + p 1 - q 1 := by simp
        have g1 : 0 ≤ (p + p - q) 0 := by rw [e0]; linarith [d0.1]
        have g2 : (p + p - q) 0 < N := by rw [e0]; linarith [d0.2]
        have g3 : -(T + K) ≤ (p + p - q) 1 := by rw [e1]; linarith [d1.1]
        have g4 : (p + p - q) 1 < -T := by rw [e1]; linarith [d1.2]
        exact (mF _).2 ⟨(hl _ g1 g2 g3 g4).2 (lattice_reflect hpL hqL), by linarith, by linarith, by linarith⟩
  -- the number of points of each kind
  have n1 : ∑ p ∈ S, ci P1 p ≤ 2 * (N + 2) * (3 + 2) := by
    refine sum_ci_le (x₀ := 0) (y₀ := -(T + 2)) hFs hFy hSF hN.le (by norm_num) fun p hp h => ?_
    obtain ⟨-, g1, g2, g3⟩ := (mS p).1 hp
    obtain ⟨h1, h2⟩ : T - 1 ≤ -p 1 ∧ -p 1 ≤ T + 2 := h
    exact ⟨⟨g1, g2.le⟩, by linarith, by linarith⟩
  have n2 : ∑ p ∈ S, ci P2 p ≤ 2 * (N + 2) * (2 + 2) := by
    refine sum_ci_le (x₀ := 0) (y₀ := -(T + K)) hFs hFy hSF hN.le (by norm_num) fun p hp h => ?_
    obtain ⟨-, g1, g2, g3⟩ := (mS p).1 hp
    have h1 : T + K - 2 ≤ -p 1 := h
    exact ⟨⟨g1, g2.le⟩, by linarith, by linarith⟩
  have n3 : ∑ p ∈ S, ci P3 p ≤ 2 * (2 + 2) * (T + K + 2) := by
    refine sum_ci_le (x₀ := 0) (y₀ := -(T + K)) hFs hFy hSF (by norm_num) (by linarith) fun p hp h => ?_
    obtain ⟨g0, g1, g2, g3⟩ := (mS p).1 hp
    have h1 : p 0 ≤ 2 := h
    exact ⟨⟨g1, by linarith⟩, by linarith, by linarith [hy p g0]⟩
  have n4 : ∑ p ∈ S, ci P4 p ≤ 2 * (2 + 2) * (T + K + 2) := by
    refine sum_ci_le (x₀ := N - 2) (y₀ := -(T + K)) hFs hFy hSF (by norm_num) (by linarith) fun p hp h => ?_
    obtain ⟨g0, g1, g2, g3⟩ := (mS p).1 hp
    exact ⟨⟨h, by linarith⟩, by linarith, by linarith [hy p g0]⟩
  -- the integrals over the plots
  have big : ∑ p ∈ S, ∫ z in plot F p, rampAt T K z ≤ (N + 2) * (√3 / 4 + T + K / 2) := by
    rw [← integral_biUnion_finset S (fun p _ => measurableSet_plot F p) (fun p hp q hq hne => plot_disjoint (hSF hp) (hSF hq) hne)
      (fun p _ => integrableOn_rampAt T K (volume_plot_ne_top F p)), ← integral_box hK hT hN.le]
    have hbox : volume (box (-1) (N + 1) (-(T + K + 1)) (√3 / 4)) ≠ ⊤ := by
      rw [volume_box]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine setIntegral_mono_set (integrableOn_rampAt T K hbox) (Filter.Eventually.of_forall fun z => ramp_nonneg _ _ _) ?_
    refine LE.le.eventuallySubset (Set.iUnion₂_subset fun p hp z hz => ?_)
    obtain ⟨-, g1, g2, g3⟩ := (mS p).1 hp
    have d0 := abs_lt.1 ((abs_coord0_le z p).trans_lt hz.1)
    have d1 := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
    exact ⟨⟨by linarith [d0.1], by linarith [d0.2]⟩, by linarith [d1.1], hz.2.1⟩
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add big (mul_le_mul_of_nonneg_right ?_ h0K.le)
  linarith

end

end E99Hoop.WallPack

namespace E99Hoop

/-- **Walls cost at least 0**, in the finite form: the lower half of Lemma 4.2. -/
theorem wallPacking : WallPacking := by
  intro τ δ hδ
  refine ⟨max 1 (18 / δ), 70, fun N K T o X hN hK hK0 hT hs hy hl => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK0
  have hK2 : 18 / δ ≤ K := (le_max_right _ _).trans hK0
  have h1 := WallPack.packing_sum hN hK hT hs hy hl
  have h3 := WallPack.sqrt3_bounds.2
  have h4 : 18 * N * (1 / K) ≤ δ * N := by
    rw [div_le_iff₀ hδ] at hK2
    rw [mul_one_div, div_le_iff₀ hK]
    nlinarith
  have h5 : (36 + 16 * (T + K + 2)) * (1 / K) ≤ 36 + 16 * (T + K + 2) :=
    mul_le_of_le_one_right (by linarith) (by rw [div_le_one hK]; exact hK1)
  have h6 : (18 * (N + 2) + 16 * (T + K + 2)) * (1 / K) = 18 * N * (1 / K) + (36 + 16 * (T + K + 2)) * (1 / K) := by ring
  unfold stretchCost
  linarith

/-- **`0 ≤ w(τ)`** at every tilt. -/
theorem w_nonneg (τ : ℝ) : 0 ≤ w τ := wallPacking.w_nonneg τ

theorem bddBelow_wallCosts (τ : ℝ) : BddBelow (wallCosts τ) := wallPacking.bddBelow τ

theorem w_le_eRim (τ : ℝ) : w τ ≤ eRim τ := wallPacking.w_le_eRim τ

end E99Hoop
