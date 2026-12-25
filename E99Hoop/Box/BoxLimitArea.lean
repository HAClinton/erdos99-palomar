module

public import E99Hoop.Box.Classes

@[expose] public section

/-!
# The limit of good boxes, 3: the area of the classes far from the lattice of a collar (Lean push HBOX, helper A)

`Cl.area_far`: sets `V n` that contain, for large `n`, the scaled copies of all closed disks in the open set `U`; on `V n` one lattice of direction within `A/R n` of `t n` fits up to
`σ ≤ σ_a` with misfit `m (R n)²`. Then the points of `U` in classes whose directions leave `t n` faster than `1/R n` have area at most `200 π m`.

Proof. Otherwise finitely many disjoint small disks round such points, inside `U`, have a larger total area (Besicovitch, Mathlib), and each carries lattices near
the direction of its class. The misfits of the lattice of `V n` add up over disjoint disks, so on one of them its misfit is at most `(sR)²/100`; Theorem D5 puts its direction
near that of the class, for one large `n`, which is too large for the class: a contradiction.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Cl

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

theorem tendsto_of_near {R d d' t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, 0 ≤ R n) (h : Limit.Near R d d')
    (h' : Tendsto (fun n => R n * tiltDist (d' n) (t n)) atTop atTop) : Tendsto (fun n => R n * tiltDist (d n) (t n)) atTop atTop := by
  obtain ⟨C, hC⟩ := h
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-C) h')
  filter_upwards [hR, hC] with n h0 h1
  have h2 := mul_le_mul_of_nonneg_left (tiltDist_triangle (d' n) (d n) (t n)) h0
  rw [tiltDist_comm (d' n) (d n)] at h2
  linarith

/-- **The area of the classes far from the direction of a lattice that fits on a collar.** -/
theorem area_far : ∃ σa > 0, ∀ {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {μ : Measure ℝ²} (K : Classes G R Y o μ), Tendsto R atTop atTop →
    (∀ n, Sep (Y n : Set ℝ²)) → ∀ {U : Set ℝ²}, IsOpen U → ∀ {V : ℕ → Set ℝ²}, (∀ y s, Metric.closedBall y s ⊆ U → ∀ᶠ n in atTop, disk (R n) (o n) y s ⊆ V n) →
      ∀ {t : ℕ → ℝ} {A σ m : ℝ}, σ ≤ σa →
        (∀ n, ∃ (θ : ℝ) (oL : ℝ²), tiltDist θ (t n) ≤ A / R n ∧ Fits (unitLattice θ oL) (Y n : Set ℝ²) (V n) σ (m * R n ^ 2)) →
        volume {z | z ∈ U ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop} ≤ ENNReal.ofReal (200 * π * m) := by
  classical
  obtain ⟨σa, hσa, Ha, C, hD⟩ := latticeUnique
  refine ⟨σa, hσa, fun {G R Y o μ} K hR hsep {U} hU {V} hV {t A σ m} hσ hfit => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  set S : Set ℝ² := {z | z ∈ U ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop} with hS
  have hR0 : ∀ᶠ n in atTop, 0 ≤ R n := hR.eventually_ge_atTop 0
  -- the points with lattices on all small disks
  let S' : Set ℝ² := {z | ∃ δ > 0, ∀ s, 0 < s → s < δ → Metric.closedBall z s ⊆ U ∧
    ∃ d : ℕ → ℝ, FitsAt R Y o σa (1 / 100) d z s ∧ Tendsto (fun n => R n * tiltDist (d n) (t n)) atTop atTop}
  have hSS' : volume S ≤ volume S' := by
    refine measure_mono_ae ?_
    filter_upwards [K.fits] with z hz
    rintro ⟨hzU, i, hi, hfar⟩
    obtain ⟨s₀, hs₀, h1⟩ := hz i hi σa hσa (1 / 100) (by norm_num)
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hU z hzU
    refine ⟨min s₀ δ, lt_min hs₀ hδ, fun s hs hsm => ⟨?_, ?_⟩⟩
    · exact (Metric.closedBall_subset_ball (hsm.trans_le (min_le_right _ _))).trans h2
    · obtain ⟨d, h3, h4⟩ := h1 s hs (hsm.le.trans (min_le_left _ _))
      exact ⟨d, h3, tendsto_of_near hR0 h4 hfar⟩
  have hS'ex : ∀ z ∈ S', ∃ δ > 0, ∀ s, 0 < s → s < δ → Metric.closedBall z s ⊆ U ∧
    ∃ d : ℕ → ℝ, FitsAt R Y o σa (1 / 100) d z s ∧ Tendsto (fun n => R n * tiltDist (d n) (t n)) atTop atTop := fun z hz => hz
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
  -- the lattices on these disks
  have hex : ∀ z : T, ∃ d : ℕ → ℝ, FitsAt R Y o σa (1 / 100) d z (r z) ∧ Tendsto (fun n => R n * tiltDist (d n) (t n)) atTop atTop := fun z =>
    (hball z (hTS z.2) (r z) (hr0 z z.2) (hrδ z z.2)).2
  choose d hdfit hdfar using hex
  have hev : ∀ᶠ n in atTop, ∀ z ∈ J, (∃ oL : ℝ², Fits (unitLattice (d z n) oL) (Y n : Set ℝ²) (disk (R n) (o n) z (r z)) σa (1 / 100 * (R n * r z) ^ 2)) ∧
      C * σa / r z + A < R n * tiltDist (d z n) (t n) ∧ disk (R n) (o n) z (r z) ⊆ V n ∧ Ha / r z ≤ R n := by
    refine (Finset.eventually_all J).2 fun z _ => ?_
    exact (hdfit z).and (((hdfar z).eventually_gt_atTop _).and
      ((hV z (r z) (hball z (hTS z.2) (r z) (hr0 z z.2) (hrδ z z.2)).1).and (hR.eventually_ge_atTop _)))
  obtain ⟨n, hn, hRn⟩ := (hev.and (hR.eventually_gt_atTop 0)).exists
  obtain ⟨θ, oL, hθ, B, B', hB, hB', hYL, hLY⟩ := hfit n
  let D : T → Set ℝ² := fun z => disk (R n) (o n) z (r z)
  have hDd : (J : Set T).PairwiseDisjoint D := by
    intro z _ w _ hzw
    refine Set.disjoint_left.2 fun p h1 h2 => ?_
    exact Set.disjoint_left.1 (hdisj z.2 w.2 fun h => hzw (Subtype.ext h)) ((mem_disk hRn).1 h1) ((mem_disk hRn).1 h2)
  -- on one disk the lattice of the collar has a small misfit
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
  obtain ⟨⟨oL', h5⟩, h6, h7, h8⟩ := hn z hz
  have hrz := hr0 z z.2
  have h9 : Fits (unitLattice θ oL) (Y n : Set ℝ²) (disk (R n) (o n) z (r z)) σa ((R n * r z) ^ 2 / 100) := by
    refine ⟨B.filter (· ∈ D z), B'.filter (· ∈ D z), h3, h4, fun y hy hyB => ?_, fun y hy hyB => ?_⟩
    · obtain ⟨p, hp, hp'⟩ := hYL y ⟨hy.1, h7 hy.2⟩ fun h => hyB (Finset.mem_filter.2 ⟨h, hy.2⟩)
      exact ⟨p, hp, hp'.trans hσ⟩
    · obtain ⟨p, hp, hp'⟩ := hLY y ⟨hy.1, h7 hy.2⟩ fun h => hyB (Finset.mem_filter.2 ⟨h, hy.2⟩)
      exact ⟨p, hp, hp'.trans hσ⟩
  have h10 := hD (Y n) (o n + R n • (z : ℝ²)) (R n * r z) σa (d z n) θ oL' oL ((div_le_iff₀ hrz).1 h8) (by positivity) hσa.le le_rfl (hsep n)
    (h5.mono subset_rfl le_rfl (by linarith)) h9
  have h11 := mul_le_mul_of_nonneg_left ((tiltDist_triangle (d z n) θ (t n)).trans (add_le_add h10 hθ)) hRn.le
  have h12 : R n * (C * σa / (R n * r z) + A / R n) = C * σa / r z + A := by field_simp
  rw [h12] at h11
  exact absurd h6 (not_lt.2 h11)

end Cl

end

end E99Hoop.Box
