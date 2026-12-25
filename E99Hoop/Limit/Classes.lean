module

public import E99Hoop.Limit.Local
public import E99Hoop.Interfaces.PairStructure

@[expose] public section

/-!
# P0 at the hoops: `ClassesIso` (Lean push HLIM)

`classesIso`: **`ClassesIso` from Theorems D2 and D5**: a disk whose double lies in the open unit disk is filled by one class of the limit object, up
to a constant times the square of the mass of the double. For every limit object, from its fields only.

Proof. Let `M = μ(B̄(x, 2r))`, `k` a small constant. If `M > k r`, the area of the disk is small enough. Otherwise leave out the points `z` of `B(x, r)` that
are centres of a disk of radius `t ≤ r` with mass `≥ k t`: their area is at most `25π (M/k)²` (Vitali, push HDENS's `area_heavy_le`). At almost every
other `z` the disks `B̄(z, r 2^(-m))` all carry lattices whose directions stay together, by halving, and stay with that on `B̄(x, 2r)`; for large
`m` they stay with the direction of the class of `z` (field `fits`). Two classes with this property are one, by the field `far`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Limit

noncomputable section

/-- From the field `fits`: at almost every point of a class there are lattices on all small concentric disks, near the direction of the class. -/
theorem _root_.E99Hoop.HoopLimit.exists_fitsAt_class {A : ℕ → Finset ℝ²} (L : HoopLimit A) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∀ᵐ x, ∀ i, x ∈ L.E i → ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ →
      ∃ d, FitsAt A L.o σ ε d x s ∧ Near (fun n => radius (A n)) d (L.dir i) := by
  rw [ae_all_iff]
  intro i
  filter_upwards [L.fits i] with x hx hxi
  obtain ⟨s₀, hs₀, h⟩ := hx hxi σ hσ ε hε
  refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
  obtain ⟨C, hC⟩ := h x s hs hss (by rw [dist_self]; linarith)
  classical
  let d : ℕ → ℝ := fun n => if hn : ∃ (θL : ℝ) (oL : ℝ²),
      Fits (unitLattice θL oL) (A n : Set ℝ²) (Metric.closedBall (L.o n + radius (A n) • x) (radius (A n) * s)) σ (ε * (radius (A n) * s) ^ 2) ∧
      radius (A n) * tiltDist θL (L.dir i n) ≤ C then hn.choose else 0
  have hd : ∀ᶠ n in atTop, ∃ oL : ℝ²,
      Fits (unitLattice (d n) oL) (A n : Set ℝ²) (Metric.closedBall (L.o n + radius (A n) • x) (radius (A n) * s)) σ (ε * (radius (A n) * s) ^ 2) ∧
      radius (A n) * tiltDist (d n) (L.dir i n) ≤ C := by
    filter_upwards [hC] with n hn
    simp only [d, dif_pos hn]
    exact hn.choose_spec
  exact ⟨d, hd.mono fun n ⟨oL, h1, _⟩ => ⟨oL, h1⟩, C, hd.mono fun n ⟨_, _, h2⟩ => h2⟩

/-- Two classes near one sequence of directions are one class. -/
theorem _root_.E99Hoop.HoopLimit.eq_of_near {A : ℕ → Finset ℝ²} (hA : HoopSeq A) (L : HoopLimit A) {d : ℕ → ℝ} {i j : L.ι}
    (hi : Near (fun n => radius (A n)) d (L.dir i)) (hj : Near (fun n => radius (A n)) d (L.dir j)) : i = j := by
  by_contra hij
  exact (hi.symm.trans (hA.radius_top.eventually_ge_atTop 0) hj).not_tendsto (L.far i j hij)

/-- **P0 at the hoops**, from Theorems D2 and D5. -/
theorem _root_.E99Hoop.classesIso (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) : ClassesIso := by
  intro A hA L
  have h := hA.limData L
  have hR0 : ∀ᶠ n in atTop, 0 ≤ (fun n => radius (A n)) n := hA.radius_top.eventually_ge_atTop 0
  obtain ⟨σa, hσa, hnear⟩ := exists_near D5
  have hε : (0 : ℝ) < 1 / 1000 := by norm_num
  obtain ⟨k, hk, hfit⟩ := h.exists_fitsAt D2 hσa hε
  have hpi := Real.pi_pos
  refine ⟨25 * π / k ^ 2, by positivity, fun x r hr hG => ?_⟩
  set M := L.μ.real (Metric.closedBall x (2 * r)) with hM
  -- a class exists
  obtain ⟨i₀⟩ : Nonempty L.ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := L.cover
    rw [Set.iUnion_of_empty, Set.sdiff_empty] at h1
    exact (Metric.measure_ball_pos volume (0 : ℝ²) one_pos).ne' h1
  by_cases hMr : k * r < M
  · refine ⟨i₀, ?_⟩
    have h1 : volume.real (Metric.ball x r \ L.E i₀) ≤ π * r ^ 2 := by
      rw [← Dens.volume_real_ball x hr.le]
      exact measureReal_mono Set.sdiff_subset measure_ball_lt_top.ne
    refine h1.trans ?_
    have h2 : (k * r) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hMr.le 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hpi.le, sq_nonneg M]
  rw [not_lt] at hMr
  -- the centres of heavy disks
  let T : Set ℝ² := {z | z ∈ Metric.ball x r ∧ ∃ t, 0 < t ∧ t ≤ r ∧ k * t ≤ L.μ.real (Metric.closedBall z t)}
  have hsub : ∀ z ∈ Metric.ball x r, ∀ t ≤ r, Metric.closedBall z t ⊆ Metric.closedBall x (2 * r) := fun z hz t ht =>
    Metric.closedBall_subset_closedBall' (by have := Metric.mem_ball.1 hz; linarith)
  have hT : volume T ≤ ENNReal.ofReal (25 * π / k ^ 2 * M ^ 2) := by
    refine Dens.area_heavy_le (R := r) hk ?_
    rintro z ⟨hz, t, ht0, htr, hm⟩
    exact ⟨t, ht0, htr, hsub z hz t htr, hm⟩
  -- the lattices on the double
  obtain ⟨D, hD⟩ := hfit x (2 * r) (by linarith) hG (by have := mul_pos hk hr; linarith)
  -- almost every other point has a class near them
  have hcov : ∀ᵐ z, z ∈ Metric.ball (0 : ℝ²) 1 → ∃ i, z ∈ L.E i := by
    rw [ae_iff]
    refine measure_mono_null ?_ L.cover
    intro z hz
    simp only [Set.mem_ofPred_eq, Classical.not_imp, not_exists] at hz
    exact ⟨hz.1, by simpa using hz.2⟩
  have hgood : ∀ᵐ z, z ∈ Metric.ball x r \ T → ∃ i, z ∈ L.E i ∧ Near (fun n => radius (A n)) D (L.dir i) := by
    filter_upwards [hcov, L.exists_fitsAt_class hσa hε] with z h1 h2 hz
    obtain ⟨hzr, hzT⟩ := hz
    have hlight : ∀ t, 0 < t → t ≤ r → L.μ.real (Metric.closedBall z t) < k * t := by
      intro t ht0 htr
      by_contra hcon
      exact hzT ⟨hzr, t, ht0, htr, not_lt.1 hcon⟩
    have hzG : ∀ t ≤ r, Metric.closedBall z t ⊆ Metric.ball 0 1 := fun t ht => (hsub z hzr t ht).trans hG
    obtain ⟨i, hi⟩ := h1 (hzG r le_rfl (Metric.mem_closedBall_self hr.le))
    refine ⟨i, hi, ?_⟩
    have hhalf : ∀ m : ℕ, ∃ d, FitsAt A L.o σa (1 / 1000) d z (r / 2 ^ m) ∧ Near (fun n => radius (A n)) D d := by
      intro m
      induction m with
      | zero =>
        obtain ⟨d, hd⟩ := hfit z r hr (hzG r le_rfl) (hlight r hr le_rfl)
        refine ⟨d, by simpa using hd, ?_⟩
        exact hnear h hD hd hr (hsub z hzr r le_rfl) subset_rfl (by nlinarith) (by nlinarith)
      | succ m ih =>
        obtain ⟨d, hd, hDd⟩ := ih
        have h3 : 0 < r / 2 ^ (m + 1) := by positivity
        have h4 : r / 2 ^ (m + 1) ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
        have h5 : r / 2 ^ m = 2 * (r / 2 ^ (m + 1)) := by rw [pow_succ]; field_simp
        obtain ⟨d', hd'⟩ := hfit z _ h3 (hzG _ h4) (hlight _ h3 h4)
        refine ⟨d', hd', hDd.trans hR0 ?_⟩
        refine hnear h hd hd' h3 (Metric.closedBall_subset_closedBall (by linarith)) subset_rfl ?_ (by nlinarith)
        rw [h5]
        nlinarith
    obtain ⟨s₀, hs₀, h6⟩ := h2 i hi
    obtain ⟨m, hm⟩ := exists_nat_gt (r / s₀)
    have h7 : 0 < r / 2 ^ m := by positivity
    have h8 : r / 2 ^ m ≤ s₀ := by
      have h9 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hs₀).1 (hm.trans h9)
      linarith
    obtain ⟨d, hd, hDd⟩ := hhalf m
    obtain ⟨d', hd', hdi⟩ := h6 _ h7 h8
    exact (hDd.trans hR0 (hnear h hd hd' h7 subset_rfl subset_rfl (by nlinarith) (by nlinarith))).trans hR0 hdi
  -- all these classes are one
  obtain ⟨i, hi⟩ : ∃ i, ∀ᵐ z, z ∈ Metric.ball x r \ T → z ∈ L.E i := by
    by_cases hex : ∃ i, Near (fun n => radius (A n)) D (L.dir i)
    · obtain ⟨i, hi⟩ := hex
      refine ⟨i, hgood.mono fun z hz hz' => ?_⟩
      obtain ⟨j, hj, hj'⟩ := hz hz'
      rwa [L.eq_of_near hA hi hj']
    · refine ⟨i₀, hgood.mono fun z hz hz' => ?_⟩
      obtain ⟨j, -, hj'⟩ := hz hz'
      exact absurd ⟨j, hj'⟩ hex
  refine ⟨i, ?_⟩
  have h1 : volume (Metric.ball x r \ L.E i) ≤ volume T := by
    refine measure_mono_ae ?_
    filter_upwards [hi] with z hz
    intro hz'
    by_contra hzT
    exact hz'.2 (hz ⟨hz'.1, hzT⟩)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans hT)

end

end E99Hoop.Limit
