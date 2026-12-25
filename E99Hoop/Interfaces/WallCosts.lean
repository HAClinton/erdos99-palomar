module

public import E99Hoop.Interfaces.WallFacts
public import E99Hoop.Delaunay.Area

@[expose] public section

/-!
# The costs of walls are real numbers: `w`, `eRim`, `cStar` are infima of nonempty sets

`w τ` and `eRim τ` are `sInf`s of sets of real numbers, and Lean gives the value 0 to `sInf ∅`. `costLE_of_wall`: every wall over a unit lattice has a finite cost.
So `wallCosts τ` and `rimCosts τ` are nonempty at every tilt (`wallCosts_nonempty`, `rimCosts_nonempty`). That they are bounded below is part of `WallBasics` (Lemma 4.2).
`WallBound.le_w`: the finite form of a lower bound for walls gives the lower bound for `w`.
-/

open scoped EuclideanGeometry ENNReal
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- The two unit triangles over the site `p`, together the cell of `p`. -/
def cell (τ : ℝ) (p : ℝ²) : Set ℝ² :=
  convexHull ℝ {p, p + e τ, p + (e τ + e (τ + π / 3))} ∪ convexHull ℝ {p, p + e (τ + π / 3), p + (e τ + e (τ + π / 3))}

theorem cross_basis (τ : ℝ) : cross (e τ) (e (τ + π / 3)) = √3 / 2 := by
  rw [cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]

theorem volume_cell (τ : ℝ) (p : ℝ²) : volume (cell τ p) ≤ ENNReal.ofReal (√3 / 2) := by
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h1 : triArea p (p + e τ) (p + (e τ + e (τ + π / 3))) = √3 / 4 := by
    rw [triArea, add_sub_cancel_left, add_sub_cancel_left, cross_add_right, cross_self, zero_add, cross_basis, abs_of_nonneg (by positivity)]
    ring
  have h2 : triArea p (p + e (τ + π / 3)) (p + (e τ + e (τ + π / 3))) = √3 / 4 := by
    rw [triArea, add_sub_cancel_left, add_sub_cancel_left, cross_add_right, cross_self, add_zero, cross_swap, cross_basis, abs_neg,
      abs_of_nonneg (by positivity)]
    ring
  refine (measure_union_le _ _).trans ?_
  rw [volume_convexHull_tri, volume_convexHull_tri, h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem measurableSet_cell (τ : ℝ) (p : ℝ²) : MeasurableSet (cell τ p) := by
  refine MeasurableSet.union ?_ ?_ <;> exact (Set.Finite.isCompact_convexHull ℝ (Set.toFinite _)).isClosed.measurableSet

theorem dist_of_mem_cell {τ : ℝ} {p z : ℝ²} (hz : z ∈ cell τ p) : dist z p ≤ 2 := by
  have h2 : ‖e τ + e (τ + π / 3)‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_e, norm_e]; norm_num)
  have key : ∀ α : ℝ, convexHull ℝ {p, p + e α, p + (e τ + e (τ + π / 3))} ⊆ Metric.closedBall p 2 := by
    intro α
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro q (rfl | rfl | rfl)
    · simp
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_e]
      norm_num
    · rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  rcases hz with hz | hz
  · exact key _ hz
  · exact key _ hz

/-- The cells cover the plane. -/
theorem exists_cell (τ : ℝ) (o z : ℝ²) : ∃ p ∈ unitLattice τ o, z ∈ cell τ p := by
  set u := e τ with hu
  set v := e (τ + π / 3) with hv
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hD : cross u v = √3 / 2 := cross_basis τ
  set s := cross (z - o) v / (√3 / 2) with hs
  set t := cross u (z - o) / (√3 / 2) with ht
  have hz : z = o + (s • u + t • v) := by
    have h1 : cross u v • (z - o) = cross (z - o) v • u + cross u (z - o) • v := by
      apply ext2 <;> simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
    rw [hD] at h1
    have h2 : z - o = s • u + t • v := by
      have h4 : z - o = (√3 / 2)⁻¹ • ((√3 / 2) • (z - o)) := (inv_smul_smul₀ (by positivity) _).symm
      rw [h1, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div] at h4
      exact h4
    rw [← h2]
    abel
  set α := Int.fract s with hα
  set β := Int.fract t with hβ
  have hα0 := Int.fract_nonneg s
  have hα1 := (Int.fract_lt_one s).le
  have hβ0 := Int.fract_nonneg t
  have hβ1 := (Int.fract_lt_one t).le
  refine ⟨o + ((⌊s⌋ : ℝ) • u + (⌊t⌋ : ℝ) • v), ⟨⌊s⌋, ⌊t⌋, rfl⟩, ?_⟩
  set p := o + ((⌊s⌋ : ℝ) • u + (⌊t⌋ : ℝ) • v) with hp
  have hzp : z = p + (α • u + β • v) := by
    have h1 : s = ⌊s⌋ + α := (Int.floor_add_fract s).symm
    have h2 : t = ⌊t⌋ + β := (Int.floor_add_fract t).symm
    rw [hz, hp]
    nth_rewrite 1 [h1]
    nth_rewrite 1 [h2]
    module
  have comb : ∀ (q : ℝ²) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b ≤ 1 → z = p + (a • q + b • (u + v)) → z ∈ convexHull ℝ {p, p + q, p + (u + v)} := by
    intro q a b ha hb hab h
    have hc : Convex ℝ (convexHull ℝ ({p, p + q, p + (u + v)} : Set ℝ²)) := convex_convexHull ℝ _
    have m1 : p ∈ convexHull ℝ ({p, p + q, p + (u + v)} : Set ℝ²) := subset_convexHull ℝ _ (by simp)
    have m2 : p + q ∈ convexHull ℝ ({p, p + q, p + (u + v)} : Set ℝ²) := subset_convexHull ℝ _ (by simp)
    have m3 : p + (u + v) ∈ convexHull ℝ ({p, p + q, p + (u + v)} : Set ℝ²) := subset_convexHull ℝ _ (by simp)
    have h4 := hc.sum_mem (t := Finset.univ) (w := ![1 - a - b, a, b]) (z := ![p, p + q, p + (u + v)])
      (by intro i _; fin_cases i <;> simp <;> linarith) (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) (by intro i _; fin_cases i <;> simpa)
    convert h4 using 1
    rw [h, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  rcases le_total β α with h | h
  · exact Or.inl (comb u (α - β) β (by linarith) hβ0 (by linarith) (by rw [hzp]; module))
  · exact Or.inr (comb v (β - α) α (by linarith) hα0 (by linarith) (by rw [hzp]; module))

theorem mp_coords : MeasurePreserving (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) volume volume := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have h2 : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) = (WithLp.toLp 2) ∘ ⇑(MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
    funext p
    apply ext2 <;> rfl
  rw [h2]
  exact h

theorem strip_finite {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (s N D : ℝ) : (strip X s N D).Finite := by
  have hb : Bornology.IsBounded {p : ℝ² | s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0} := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := |s| + |N| + |D|)).subset ?_
    rintro p ⟨h1, h2, h3, h4⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h5 : |p 0| ≤ |s| + |N| := abs_le.2 ⟨by linarith [neg_abs_le s, abs_nonneg N], by linarith [le_abs_self s, le_abs_self N]⟩
    have h6 : |p 1| ≤ |D| := abs_le.2 ⟨by linarith [le_abs_self D], by linarith [abs_nonneg D]⟩
    have h7 : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
      rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
    have h8 := abs_le_of_sq_le_sq' h7 (by positivity)
    linarith [h8.2]
  refine (hs.finite_inter hb).subset ?_
  rintro p ⟨hp, h1, h2, h3⟩
  exact ⟨hp, h1, h2, h3, hy p hp⟩

/-- **A wall has at least as many points as its lattice**, by the ramp count, up to a bounded number per unit of length. -/
theorem ramp_sum_ge {τ : ℝ} {o : ℝ²} {X : Set ℝ²} {T K N : ℝ} (h : IsWallBelow (unitLattice τ o) X T) (hK : 5 ≤ K) :
    (N - 5) * ((K - 5) ^ 2 / (2 * K)) ≤ √3 / 2 * ∑ᶠ p ∈ strip X 0 N (T + K), ramp T K (-p 1) := by
  have hK0 : 0 < K := by linarith
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hfin := strip_finite h.1 h.2.1 0 N (T + K)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  set S := hfin.toFinset with hS
  set A : Set ℝ² := {z | 2 ≤ z 0 ∧ z 0 ≤ N - 3 ∧ -(T + K - 2) ≤ z 1 ∧ z 1 ≤ -(T + 3)} with hA
  set G : ℝ → ℝ := fun y => (K - 2 + y + T) / K with hG
  have hGm : Measurable G := by fun_prop
  have c0 : Continuous fun z : ℝ² => z 0 := by fun_prop
  have c1 : Continuous fun z : ℝ² => z 1 := by fun_prop
  have hAm : MeasurableSet A := by
    refine (measurableSet_le measurable_const c0.measurable).inter ((measurableSet_le c0.measurable measurable_const).inter
      ((measurableSet_le measurable_const c1.measurable).inter (measurableSet_le c1.measurable measurable_const)))
  -- from above: every point of `A` lies in the cell of a point of the strip with a ramp at least as large
  have up : ∫⁻ z in A, ENNReal.ofReal (G (z 1)) ≤ ENNReal.ofReal (√3 / 2 * ∑ p ∈ S, ramp T K (-p 1)) := by
    calc ∫⁻ z in A, ENNReal.ofReal (G (z 1))
        ≤ ∫⁻ z in A, ∑ p ∈ S, (cell τ p).indicator (fun _ => ENNReal.ofReal (ramp T K (-p 1))) z := by
          refine setLIntegral_mono' hAm fun z hz => ?_
          obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
          obtain ⟨p, hp, hzp⟩ := exists_cell τ o z
          have hd := dist_of_mem_cell hzp
          have hd2 : (z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2 ≤ 2 ^ 2 := by
            rw [← dist_sq_eq]
            exact pow_le_pow_left₀ dist_nonneg hd 2
          have d0 := abs_le.1 (abs_le_of_sq_le_sq (a := z 0 - p 0) (b := 2) (by nlinarith [sq_nonneg (z 1 - p 1)]) (by norm_num))
          have d1 := abs_le.1 (abs_le_of_sq_le_sq (a := z 1 - p 1) (b := 2) (by nlinarith [sq_nonneg (z 0 - p 0)]) (by norm_num))
          have hpX : p ∈ X := (h.2.2 p (by linarith [d1.1])).2 hp
          have hpS : p ∈ S := by
            rw [hS, Set.Finite.mem_toFinset]
            exact ⟨hpX, by linarith [d0.2], by linarith [d0.1], by linarith [d1.2]⟩
          refine le_trans ?_ (Finset.single_le_sum (f := fun p => (cell τ p).indicator (fun _ => ENNReal.ofReal (ramp T K (-p 1))) z)
            (fun _ _ => zero_le) hpS)
          rw [Set.indicator_of_mem hzp]
          refine ENNReal.ofReal_le_ofReal ((le_min ?_ ?_).trans (le_max_right _ _))
          · rw [hG, div_le_one hK0]
            linarith
          · exact div_le_div_of_nonneg_right (by linarith [d1.1]) hK0.le
      _ ≤ ∫⁻ z, ∑ p ∈ S, (cell τ p).indicator (fun _ => ENNReal.ofReal (ramp T K (-p 1))) z := setLIntegral_le_lintegral _ _
      _ = ∑ p ∈ S, ENNReal.ofReal (ramp T K (-p 1)) * volume (cell τ p) := by
          rw [lintegral_finsetSum _ fun p _ => measurable_const.indicator (measurableSet_cell τ p)]
          exact Finset.sum_congr rfl fun p _ => lintegral_indicator_const (measurableSet_cell τ p) _
      _ ≤ ∑ p ∈ S, ENNReal.ofReal (√3 / 2 * ramp T K (-p 1)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [mul_comm (√3 / 2), ENNReal.ofReal_mul (ramp_nonneg _ _ _)]
          exact mul_le_mul_right (volume_cell τ p) _
      _ = ENNReal.ofReal (√3 / 2 * ∑ p ∈ S, ramp T K (-p 1)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (by positivity) (ramp_nonneg _ _ _), Finset.mul_sum]
  -- the integral itself
  have low : ∫⁻ z in A, ENNReal.ofReal (G (z 1)) = ENNReal.ofReal ((N - 5) * ((K - 5) ^ 2 / (2 * K))) := by
    have hpre : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) ⁻¹' A = Set.Icc 2 (N - 3) ×ˢ Set.Icc (-(T + K - 2)) (-(T + 3)) := by
      ext p
      change (2 ≤ p.1 ∧ p.1 ≤ N - 3 ∧ -(T + K - 2) ≤ p.2 ∧ p.2 ≤ -(T + 3)) ↔ _
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
      tauto
    have e1 := mp_coords.setLIntegral_comp_preimage hAm (f := fun z : ℝ² => ENNReal.ofReal (G (z 1))) (hGm.comp c1.measurable).ennreal_ofReal
    rw [← e1, hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
    have e2 : ∫⁻ y in Set.Icc (-(T + K - 2)) (-(T + 3)), ENNReal.ofReal (G y) = ENNReal.ofReal ((K - 5) ^ 2 / (2 * K)) := by
      have hle : -(T + K - 2) ≤ -(T + 3) := by linarith
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (K - 2 + y + T) ^ 2 / (2 * K))]
        · field_simp
          ring
        · intro y _
          have h5 : HasDerivAt (fun y : ℝ => K - 2 + y + T) 1 y := ((hasDerivAt_id y).const_add (K - 2)).add_const T
          refine ((h5.pow 2).div_const (2 * K)).congr_deriv ?_
          rw [hG]
          field_simp
          norm_num
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        exact div_nonneg (by linarith [hy.1]) hK0.le
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [lintegral_const, e2, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [low] at up
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _))).1 up

/-- **Every wall over a unit lattice has a finite cost.** -/
theorem costLE_of_wall {τ : ℝ} {o : ℝ²} {X : Set ℝ²} {T : ℝ} (h : IsWallBelow (unitLattice τ o) X T) (hT : 0 ≤ T) :
    CostLE (unitLattice τ o) X (T + 9) := by
  intro δ hδ M
  set K := max M 5 with hK
  have hK5 : 5 ≤ K := le_max_right _ _
  have hP : 0 < T + K + 1 := by linarith
  set N := max M 5 * (T + K + 1) with hNdef
  have hN1 : 5 * (T + K + 1) ≤ N := mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le
  have hN5 : 5 ≤ N := by linarith
  refine ⟨T, K, 0, N, hT, by linarith, by linarith, le_max_left _ _, mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le, h, ?_⟩
  have h1 := ramp_sum_ge (N := N) h hK5
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h4 : K / 2 - 5 ≤ (K - 5) ^ 2 / (2 * K) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ N - 5 by linarith)
  unfold stretchCost
  nlinarith [mul_nonneg hδ.le (show 0 ≤ N by linarith), mul_le_mul_of_nonneg_left h3 (show 0 ≤ N by linarith)]

theorem wallCosts_nonempty (τ : ℝ) : (wallCosts τ).Nonempty := by
  have h : IsWallBelow (unitLattice τ 0) {p | p ∈ unitLattice τ 0 ∧ p 1 ≤ 0} 0 :=
    ⟨(sep_unitLattice τ 0).mono fun p hp => hp.1, fun p hp => hp.2, fun p hp => ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩⟩
  exact ⟨_, 0, _, costLE_of_wall h le_rfl⟩

theorem rimCosts_nonempty (τ : ℝ) : (rimCosts τ).Nonempty := by
  set X : Set ℝ² := {p | (∃ m : ℤ, p = !₂[(m : ℝ), 0]) ∨ (p ∈ unitLattice τ 0 ∧ p 1 ≤ -1)} with hX
  have far : ∀ p q : ℝ², p 1 = 0 → q 1 ≤ -1 → 1 ≤ dist p q := by
    intro p q hp hq
    have h1 := dist_sq_eq p q
    have h2 : (1 : ℝ) ≤ dist p q ^ 2 := by
      rw [h1, hp]
      nlinarith [sq_nonneg (p 0 - q 0)]
    exact (one_le_sq_iff₀ dist_nonneg).1 h2
  have hs : Sep X := by
    rintro p (⟨m, rfl⟩ | ⟨hp, hp1⟩) q (⟨k, rfl⟩ | ⟨hq, hq1⟩) hne
    · have hmk : m ≠ k := fun h => hne (by rw [h])
      have h1 : (1 : ℝ) ≤ dist (!₂[(m : ℝ), 0] : ℝ²) !₂[(k : ℝ), 0] ^ 2 := by
        rw [dist_sq_eq]
        have h2 : (1 : ℤ) ≤ (m - k) ^ 2 := by
          have h4 : m - k ≠ 0 := sub_ne_zero.2 hmk
          have h5 : 0 < (m - k) ^ 2 := by positivity
          linarith [Int.add_one_le_of_lt h5]
        have h3 : (1 : ℝ) ≤ ((m : ℝ) - k) ^ 2 := by exact_mod_cast h2
        simpa using h3
      exact (one_le_sq_iff₀ dist_nonneg).1 h1
    · exact far _ _ (by simp) hq1
    · rw [dist_comm]
      exact far _ _ (by simp) hp1
    · exact sep_unitLattice τ 0 p hp q hq hne
  have h : IsWallBelow (unitLattice τ 0) X 1 := by
    refine ⟨hs, ?_, fun p hp => ⟨?_, fun h => Or.inr ⟨h, hp.le⟩⟩⟩
    · rintro p (⟨m, rfl⟩ | ⟨-, hp⟩)
      · simp
      · linarith
    · rintro (⟨m, rfl⟩ | ⟨h, -⟩)
      · simp at hp
        linarith
      · exact h
  exact ⟨_, 0, X, fun m => Or.inl ⟨m, rfl⟩, costLE_of_wall h zero_le_one⟩

/-- The cost of a stretch doesn't change when set and stretch are moved along the wall. -/
theorem stretchCost_shift (X : Set ℝ²) (T K s N : ℝ) : stretchCost {p | p + s • e 0 ∈ X} T K 0 N = stretchCost X T K s N := by
  unfold stretchCost
  congr 2
  have c0 : ∀ p : ℝ², (p + s • e 0) 0 = p 0 + s := fun p => by simp
  have c1 : ∀ p : ℝ², (p + s • e 0) 1 = p 1 := fun p => by simp
  refine finsum_mem_eq_of_bijOn (fun p => p + s • e 0) ⟨?_, ?_, ?_⟩ fun p _ => by rw [c1]
  · rintro p ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by rw [c0]; linarith, by rw [c0]; linarith, by rw [c1]; exact h4⟩
  · intro p _ q _ h
    exact add_right_cancel h
  · rintro q ⟨h1, h2, h3, h4⟩
    have hq : q - s • e 0 + s • e 0 = q := sub_add_cancel _ _
    have d0 := c0 (q - s • e 0)
    have d1 := c1 (q - s • e 0)
    rw [hq] at d0 d1
    refine ⟨q - s • e 0, ⟨?_, by linarith, by linarith, by linarith⟩, hq⟩
    change q - s • e 0 + s • e 0 ∈ X
    rwa [hq]

/-- **A finite lower bound for walls is a lower bound for every cost, so for `w`.** -/
theorem WallBound.le_cost {τ c c' : ℝ} (h : WallBound τ c) (hc : c' ∈ wallCosts τ) : c ≤ c' := by
  obtain ⟨o, X, hX⟩ := hc
  by_contra hlt
  rw [not_le] at hlt
  set δ := (c - c') / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨K₀, C, hKC⟩ := h δ hδ0
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hw, hcost⟩ := hX δ hδ0 (max K₀ (|C| / δ + 1))
  have hP : 0 < T + K + 1 := by linarith
  have c0 : ∀ p : ℝ², (p + s • e 0) 0 = p 0 + s := fun p => by simp
  have c1 : ∀ p : ℝ², (p + s • e 0) 1 = p 1 := fun p => by simp
  have h1 := hKC N K T (o - s • e 0) {p | p + s • e 0 ∈ X} hN hK ((le_max_left _ _).trans hMK) hT
    (fun p hp q hq hne => by
      have := hw.1 _ hp _ hq fun h => hne (add_right_cancel h)
      rwa [dist_add_right] at this)
    (fun p hp => by rw [← c1]; exact hw.2.1 _ hp)
    (fun p _ _ _ hp => by
      rw [Set.mem_ofPred_eq, hw.2.2 _ (by rw [c1]; exact hp), mem_unitLattice, mem_unitLattice]
      refine exists_congr fun a => exists_congr fun b => ?_
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq])
  rw [stretchCost_shift] at h1
  have h2 : (|C| / δ + 1) * (T + K + 1) ≤ N := (mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le).trans hMN
  have h3 : |C| * (T + K + 1) + δ * (T + K + 1) ≤ δ * N := by
    have := mul_le_mul_of_nonneg_left h2 hδ0.le
    rwa [show δ * ((|C| / δ + 1) * (T + K + 1)) = |C| * (T + K + 1) + δ * (T + K + 1) by field_simp] at this
  have h4 : C * (T + K + 1) ≤ |C| * (T + K + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) hP.le
  have h5 : c = c' + 4 * δ := by rw [hδ]; ring
  have h6 : 0 < δ * (T + K + 1) := mul_pos hδ0 hP
  have h7 : (c - δ) * N - C * (T + K + 1) ≤ (c' + δ) * N := h1.trans hcost
  rw [h5] at h7
  nlinarith

theorem WallBound.le_w {τ c : ℝ} (h : WallBound τ c) : c ≤ w τ := le_csInf (wallCosts_nonempty τ) fun _ hc => h.le_cost hc

theorem WallBound.le_eRim {τ c : ℝ} (h : WallBound τ c) : c ≤ eRim τ := le_csInf (rimCosts_nonempty τ) fun _ hc => h.le_cost (rimCosts_subset τ hc)

/-- What is left of `0 ≤ w` (the lower half of Lemma 4.2): finite walls cost at least 0. -/
def WallPacking : Prop := ∀ τ, WallBound τ 0

theorem WallPacking.w_nonneg (h : WallPacking) (τ : ℝ) : 0 ≤ w τ := (h τ).le_w

theorem WallPacking.bddBelow (h : WallPacking) (τ : ℝ) : BddBelow (wallCosts τ) := ⟨0, fun _ hc => (h τ).le_cost hc⟩

theorem WallPacking.w_le_eRim (h : WallPacking) (τ : ℝ) : w τ ≤ eRim τ :=
  csInf_le_csInf (h.bddBelow τ) (rimCosts_nonempty τ) (rimCosts_subset τ)

end

end E99Hoop
