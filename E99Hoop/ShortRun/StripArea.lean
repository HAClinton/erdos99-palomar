module

public import E99Hoop.ShortRun.Parts
public import E99Hoop.Lattice.Main
public import E99Hoop.Limit.Classes

@[expose] public section

/-!
# The price of a boundary in a rectangle, 1: the area where one lattice does not fit (Lean push HRIM, helper B)

`St.area_le`: on `V n` one lattice of direction `t n` fits up to `σ_a` with misfit `m (R n)²`; `V n` contains the copy of the open set `U` at the scale `R n`. The points of `U`
round which, on every small disk, lattices fit that are turned against `t n` by more than `K/(sR)` have area at most `200 π m`.

Proof as in `Cl.area_far` (`Box/BoxLimitArea.lean`, push HBOX, helper A), from which the text is adapted: disjoint small disks (Besicovitch, Mathlib), the misfits add up, and
Theorem D5 (`latticeUnique`, push HD2) on one of the disks. `St.sum_card_le` is copied from there.
Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.ShortRun

noncomputable section

namespace St

/-- The parts of a finite set in disjoint sets have together at most as many points as the set. -/
theorem sum_card_le {β : Type*} (J : Finset β) {D : β → Set ℝ²} (hD : (J : Set β).PairwiseDisjoint D) (B : Finset ℝ²) [∀ j, DecidablePred (· ∈ D j)] :
    ∑ j ∈ J, ((B.filter (· ∈ D j)).card : ℝ) ≤ B.card := by
  classical
  have h1 : (J : Set β).PairwiseDisjoint fun j => B.filter (· ∈ D j) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.2 fun z h1 h2 => ?_
    exact Set.disjoint_left.1 (hD hi hj hij) (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have h2 := Finset.card_biUnion h1
  have h3 : (J.biUnion fun j => B.filter (· ∈ D j)).card ≤ B.card := Finset.card_le_card fun z hz => by
    obtain ⟨j, -, h⟩ := Finset.mem_biUnion.1 hz
    exact (Finset.mem_filter.1 h).1
  rw [h2] at h3
  exact_mod_cast h3

theorem mem_scaled_ball {R : ℝ} (hR : 0 < R) {x p : ℝ²} {s : ℝ} : p ∈ Metric.closedBall (R • x) (R * s) ↔ R⁻¹ • p ∈ Metric.closedBall x s := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm]
  have h1 : p - R • x = R • (R⁻¹ • p - x) := by rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [h1, norm_smul, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_iff_right₀ hR

/-- On the disk of radius `s` round `z`, at the scales `R n`, lattices fit that are turned against `t n` by more than `K / (s R n)`. -/
def Far (R : ℕ → ℝ) (Y : ℕ → Finset ℝ²) (t : ℕ → ℝ) (σ K : ℝ) (z : ℝ²) (s : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) (Y n : Set ℝ²) (Metric.closedBall (R n • z) (R n * s)) σ (1 / 100 * (R n * s) ^ 2) ∧
    K / s < R n * tiltDist θ (t n)

/-- **The area where other lattices fit** is small, if one lattice fits on the whole up to a small misfit. -/
theorem area_le : ∃ σa > 0, ∃ K : ℝ, ∀ {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {t : ℕ → ℝ} {U P : Set ℝ²} {V : ℕ → Set ℝ²} {m : ℝ}, Tendsto R atTop atTop →
    (∀ n, Sep (Y n : Set ℝ²)) → IsOpen U → P ⊆ U → (∀ n, scaled (R n) U ⊆ V n) →
    (∀ n, ∃ oL : ℝ², Fits (unitLattice (t n) oL) (Y n : Set ℝ²) (V n) σa (m * R n ^ 2)) →
    (∀ᵐ z, z ∈ P → ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → Far R Y t σa K z s) → volume P ≤ ENNReal.ofReal (200 * π * m) := by
  classical
  obtain ⟨σa, hσa, Ha, C, hD⟩ := latticeUnique
  refine ⟨σa, hσa, C * σa, fun {R Y t U P V m} hR hsep hU hPU hV hfit hfar => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  -- the points with lattices on all small disks
  let S' : Set ℝ² := {z | ∃ δ > 0, ∀ s, 0 < s → s < δ → Metric.closedBall z s ⊆ U ∧ Far R Y t σa (C * σa) z s}
  have hSS' : volume P ≤ volume S' := by
    refine measure_mono_ae ?_
    filter_upwards [hfar] with z hz hzP
    obtain ⟨s₀, hs₀, h1⟩ := hz hzP
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hU z (hPU hzP)
    refine ⟨min s₀ δ, lt_min hs₀ hδ, fun s hs hsm => ⟨?_, ?_⟩⟩
    · exact (Metric.closedBall_subset_ball (hsm.trans_le (min_le_right _ _))).trans h2
    · exact h1 s hs (hsm.le.trans (min_le_left _ _))
  have hS'ex : ∀ z ∈ S', ∃ δ > 0, ∀ s, 0 < s → s < δ → Metric.closedBall z s ⊆ U ∧ Far R Y t σa (C * σa) z s := fun z hz => hz
  choose! δ hδ hball using hS'ex
  obtain ⟨T, r, hTc, hTS, hr, hcov, hdisj⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae (volume : Measure ℝ²) (fun _ => Set.univ) S'
    (fun z _ ε hε => ⟨ε / 2, Set.mem_univ _, by constructor <;> linarith⟩) δ hδ
  have hr0 : ∀ z ∈ T, 0 < r z := fun z hz => (hr z hz).2.1
  have hrδ : ∀ z ∈ T, r z < δ z := fun z hz => (hr z hz).2.2
  have : Countable T := hTc.to_subtype
  -- finitely many of the disks have enough area
  have h1 : volume S' ≤ ∑' z : T, volume (Metric.closedBall (z : ℝ²) (r z)) := by
    calc volume S' ≤ volume (S' \ ⋃ z ∈ T, Metric.closedBall z (r z)) + volume (⋃ z ∈ T, Metric.closedBall z (r z)) :=
          (measure_mono (by intro z hz; by_cases h : z ∈ ⋃ z ∈ T, Metric.closedBall z (r z); exacts [Or.inr h, Or.inl ⟨hz, h⟩])).trans (measure_union_le _ _)
      _ ≤ _ := by
          rw [hcov, zero_add]
          exact measure_biUnion_le _ hTc _
  have h2 := hcon.trans_le (hSS'.trans h1)
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at h2
  obtain ⟨J, hJ⟩ := h2
  have hJ' : 200 * π * m < ∑ z ∈ J, π * r z ^ 2 := by
    have h3 : ∑ z ∈ J, volume (Metric.closedBall (z : ℝ²) (r z)) = ENNReal.ofReal (∑ z ∈ J, π * r z ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => by positivity]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← ofReal_measureReal measure_closedBall_lt_top.ne, Dens.volume_real_closedBall _ (hr0 z z.2).le]
    rw [h3] at hJ
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hJ).1
  -- one large `n` for all the disks
  have hev : ∀ᶠ n in atTop, ∀ z ∈ J, (∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) (Y n : Set ℝ²) (Metric.closedBall (R n • (z : ℝ²)) (R n * r z)) σa
      (1 / 100 * (R n * r z) ^ 2) ∧ C * σa / r z < R n * tiltDist θ (t n)) ∧ Ha / r z ≤ R n := by
    refine (Finset.eventually_all J).2 fun z _ => ?_
    exact ((hball z (hTS z.2) (r z) (hr0 z z.2) (hrδ z z.2)).2).and (hR.eventually_ge_atTop _)
  obtain ⟨n, hn, hRn⟩ := (hev.and (hR.eventually_gt_atTop 0)).exists
  obtain ⟨oL, B, B', hB, hB', hYL, hLY⟩ := hfit n
  let D : T → Set ℝ² := fun z => Metric.closedBall (R n • (z : ℝ²)) (R n * r z)
  have hDd : (J : Set T).PairwiseDisjoint D := by
    intro z _ w _ hzw
    refine Set.disjoint_left.2 fun p h1 h2 => ?_
    exact Set.disjoint_left.1 (hdisj z.2 w.2 fun h => hzw (Subtype.ext h)) ((mem_scaled_ball hRn).1 h1) ((mem_scaled_ball hRn).1 h2)
  -- on one disk the lattice of the whole has a small misfit
  obtain ⟨z, hz, h3, h4⟩ : ∃ z ∈ J, ((B.filter (· ∈ D z)).card : ℝ) ≤ (R n * r z) ^ 2 / 100 ∧ ((B'.filter (· ∈ D z)).card : ℝ) ≤ (R n * r z) ^ 2 / 100 := by
    by_contra! hno
    have h5 : ∑ z ∈ J, (R n * r z) ^ 2 / 100 ≤ ∑ z ∈ J, (((B.filter (· ∈ D z)).card : ℝ) + ((B'.filter (· ∈ D z)).card : ℝ)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have h6 : (0 : ℝ) ≤ (B.filter (· ∈ D z)).card := Nat.cast_nonneg _
      have h7 : (0 : ℝ) ≤ (B'.filter (· ∈ D z)).card := Nat.cast_nonneg _
      by_cases h8 : ((B.filter (· ∈ D z)).card : ℝ) ≤ (R n * r z) ^ 2 / 100
      · linarith [hno z hz h8]
      · linarith [not_le.1 h8]
    rw [Finset.sum_add_distrib] at h5
    have h6 := sum_card_le J hDd B
    have h7 := sum_card_le J hDd B'
    have h8 : ∑ z ∈ J, (R n * r z) ^ 2 / 100 = R n ^ 2 * (∑ z ∈ J, π * r z ^ 2) / (100 * π) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      field_simp
    have h9 : R n ^ 2 * (∑ z ∈ J, π * r z ^ 2) / (100 * π) ≤ 2 * (m * R n ^ 2) := by linarith
    rw [div_le_iff₀ (by positivity)] at h9
    have h10 := mul_lt_mul_of_pos_left hJ' (show 0 < R n ^ 2 by positivity)
    linarith
  -- Theorem D5 there
  obtain ⟨⟨θ, o, h5, h6⟩, h8⟩ := hn z hz
  have hrz := hr0 z z.2
  have h7 : D z ⊆ V n := fun p hp => hV n ((hball z (hTS z.2) (r z) hrz (hrδ z z.2)).1 ((mem_scaled_ball hRn).1 hp))
  have h9 : Fits (unitLattice (t n) oL) (Y n : Set ℝ²) (D z) σa ((R n * r z) ^ 2 / 100) := by
    refine ⟨B.filter (· ∈ D z), B'.filter (· ∈ D z), h3, h4, fun y hy hyB => ?_, fun y hy hyB => ?_⟩
    · exact hYL y ⟨hy.1, h7 hy.2⟩ fun h => hyB (Finset.mem_filter.2 ⟨h, hy.2⟩)
    · exact hLY y ⟨hy.1, h7 hy.2⟩ fun h => hyB (Finset.mem_filter.2 ⟨h, hy.2⟩)
  have h10 := hD (Y n) (R n • (z : ℝ²)) (R n * r z) σa θ (t n) o oL ((div_le_iff₀ hrz).1 h8) (by positivity) hσa.le le_rfl (hsep n)
    (h5.mono subset_rfl le_rfl (by linarith)) h9
  have h11 := mul_le_mul_of_nonneg_left h10 hRn.le
  have h12 : R n * (C * σa / (R n * r z)) = C * σa / r z := by field_simp
  rw [h12] at h11
  exact absurd h6 (not_lt.2 h11)

end St

end

end E99Hoop.ShortRun
