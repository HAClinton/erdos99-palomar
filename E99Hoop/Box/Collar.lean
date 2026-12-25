module

public import E99Hoop.Box.Local
public import E99Hoop.Price.CollarGrid
public import E99Hoop.Price.ToLimit
public import E99Hoop.Dens.Pair
public import E99Hoop.Lattice.Main

@[expose] public section

/-!
# Boxes: the collars (helper B of Lean push HBOX)

**`collarFits : CollarFits`**, Lemma 2.3 (i) for one rectangle and any open set `G`, from Corollary D3′ and Theorem D5. The proof is push HPRICE's
(`Price/Collar.lean`), carried over from the hoops to `Lim` and `Classes`; `exists_grid`, `volume_slab`, `inv_smul_mem_slab` are theirs.

* `Co.chain_fits`: a chain of disks of one radius `r` in `G`, each of mass less than `ϑr`, carries for large `n` one lattice.
* `Co.disk_fits`: the same for one disk.
* `Co.near_class`: near a light point of a class the directions of lattices that fit well stay within `O(1/R)` of those of the class.

Rows proposed (the registry holds the reviewed verdict): none of its own; it serves `GAINR:BOX`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Co

open Price Price.Col

/-- **One lattice on a chain of disks of the limit**, from Corollary D3′. -/
theorem chain_fits (D3 : OneLatticeChain) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (N : ℕ) :
    ∃ ϑ > 0, ∀ {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ],
      Lim G R Y o tri μ → ∀ (y : ℕ → ℝ²) (r : ℝ), 0 < r → (∀ j < N, Metric.closedBall (y j) r ⊆ G) →
      (∀ j < N, 0 < j → ∃ i < j, dist (y i) (y j) ≤ r / 2) → (∀ j < N, μ.real (Metric.closedBall (y j) r) < ϑ * r) →
      ∃ d : ℕ → ℝ, ∀ᶠ n in atTop, ∃ oL : ℝ²,
        Fits (unitLattice (d n) oL) (Y n : Set ℝ²) (⋃ j < N, disk (R n) (o n) (y j) r) σ (ε * (R n * r) ^ 2) := by
  obtain ⟨ϑ, hϑ, hD⟩ := D3 σ hσ ε hε (1 / 2) (by norm_num) N
  refine ⟨ϑ, hϑ, fun {G R Y o tri μ} _ h y r hr hG hch hm => ?_⟩
  have h1 : ∀ᶠ n in atTop, ∀ j ∈ Set.Iio N, CleanOn (tri n) (disk (R n) (o n) (y j) r) ∧
      exMeet (tri n) (disk (R n) (o n) (y j) r) ≤ ϑ * (R n * r) := by
    refine (eventually_all_finite (Set.finite_Iio N)).2 fun j hj => ?_
    filter_upwards [h.clean (y j) r hr.le (hG j hj), h.exMeet_lt (y := y j) hr.le (sub_pos.2 (hm j hj)) (hG j hj)] with n h2 h3
    refine ⟨h2, h3.le.trans (le_of_eq ?_)⟩
    ring
  have key : ∀ᶠ n in atTop, ∃ (θ : ℝ) (oL : ℝ²),
      Fits (unitLattice θ oL) (Y n : Set ℝ²) (⋃ j < N, disk (R n) (o n) (y j) r) σ (ε * (R n * r) ^ 2) := by
    filter_upwards [h1, h.top.eventually_ge_atTop (1 / ϑ / r), h.top.eventually_gt_atTop 0] with n h2 h3 hR
    have hH : 0 < R n * r := mul_pos hR hr
    refine hD (Y n) (tri n) (fun j => o n + R n • y j) (fun _ => R n * r) (R n * r) ((div_le_iff₀ hr).1 h3)
      (h.sep n) (h.del n) (fun j _ => ⟨by linarith, le_rfl⟩) (fun j hj hj0 => ?_) fun j hj => h2 j hj
    obtain ⟨i, hi, hd⟩ := hch j hj hj0
    refine ⟨i, hi, o n + R n • y j, Set.subset_inter (Metric.closedBall_subset_closedBall' ?_)
      (Metric.closedBall_subset_closedBall (by linarith))⟩
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hR.le, dist_comm]
    have := mul_le_mul_of_nonneg_left hd hR.le
    linarith
  classical
  refine ⟨fun n => if hn : ∃ (θ : ℝ) (oL : ℝ²),
      Fits (unitLattice θ oL) (Y n : Set ℝ²) (⋃ j < N, disk (R n) (o n) (y j) r) σ (ε * (R n * r) ^ 2)
    then hn.choose else 0, key.mono fun n hn => ?_⟩
  simp only [dif_pos hn]
  exact hn.choose_spec

/-- One disk: a disk of mass less than `ϑr` in `G` carries lattices, with one `ϑ` for all limits. -/
theorem disk_fits (D3 : OneLatticeChain) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ ϑ > 0, ∀ {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ],
      Lim G R Y o tri μ → ∀ (y : ℝ²) (r : ℝ), 0 < r → Metric.closedBall y r ⊆ G → μ.real (Metric.closedBall y r) < ϑ * r →
      ∃ d : ℕ → ℝ, FitsAt R Y o σ ε d y r := by
  obtain ⟨ϑ, hϑ, hc⟩ := chain_fits D3 hσ hε 1
  refine ⟨ϑ, hϑ, fun {G R Y o tri μ} _ h y r hr hG hm => ?_⟩
  obtain ⟨d, hd⟩ := hc h (fun _ => y) r hr (fun _ _ => hG) (fun j hj hj0 => absurd hj (by omega)) fun _ _ => hm
  exact ⟨d, hd.mono fun n ⟨oL, hn⟩ =>
    ⟨oL, hn.mono (fun w hw => Set.mem_iUnion₂.2 ⟨0, one_pos, hw⟩) le_rfl le_rfl⟩⟩

/-- **The direction at a light point of a class**, from Corollary D3′ (for one disk) and Theorem D5. -/
theorem near_class (D3 : OneLatticeChain) (D5 : LatticeUnique) : ∃ σa > 0, ∃ k > 0, ∀ {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²}
    {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ], Lim G R Y o tri μ → ∀ (K : Classes G R Y o μ)
    (i : K.ι) {z y : ℝ²} {r s ε : ℝ} {d : ℕ → ℝ}, 0 < r → Metric.closedBall z r ⊆ G →
    (∀ t, 0 < t → t ≤ r → μ.real (Metric.closedBall z t) < k * t) →
    (∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ d', FitsAt R Y o σa (1 / 1000) d' z s ∧ Limit.Near R d' (K.dir i)) →
    FitsAt R Y o σa ε d y s → Metric.closedBall z r ⊆ Metric.closedBall y s → ε * s ^ 2 ≤ r ^ 2 / 100 →
    Limit.Near R d (K.dir i) := by
  obtain ⟨σa, hσa, hnear⟩ := exists_near D5
  obtain ⟨k, hk, hfit⟩ := disk_fits D3 hσa (show (0 : ℝ) < 1 / 1000 by norm_num)
  refine ⟨σa, hσa, k, hk, fun {G R Y o tri μ} _ h K i {z y r s ε d} hr hG hlight hcl hd hsub hε => ?_⟩
  have hR0 : ∀ᶠ n in atTop, 0 ≤ R n := h.top.eventually_ge_atTop 0
  have hzG : ∀ t ≤ r, Metric.closedBall z t ⊆ G := fun t ht => (Metric.closedBall_subset_closedBall ht).trans hG
  have hhalf : ∀ m : ℕ, ∃ d', FitsAt R Y o σa (1 / 1000) d' z (r / 2 ^ m) ∧ Limit.Near R d d' := by
    intro m
    induction m with
    | zero =>
      obtain ⟨d', hd'⟩ := hfit h z r hr hG (hlight r hr le_rfl)
      refine ⟨d', by simpa using hd', ?_⟩
      exact hnear h.top h.sep hd hd' hr hsub subset_rfl hε (by nlinarith)
    | succ m ih =>
      obtain ⟨d₁, hd₁, hDd⟩ := ih
      have h3 : 0 < r / 2 ^ (m + 1) := by positivity
      have h4 : r / 2 ^ (m + 1) ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
      have h5 : r / 2 ^ m = 2 * (r / 2 ^ (m + 1)) := by rw [pow_succ]; field_simp
      obtain ⟨d', hd'⟩ := hfit h z _ h3 (hzG _ h4) (hlight _ h3 h4)
      refine ⟨d', hd', hDd.trans hR0 ?_⟩
      refine hnear h.top h.sep hd₁ hd' h3 (Metric.closedBall_subset_closedBall (by linarith)) subset_rfl ?_ (by nlinarith)
      rw [h5]
      nlinarith
  obtain ⟨s₀, hs₀, h6⟩ := hcl
  obtain ⟨m, hm⟩ := exists_nat_gt (r / s₀)
  have h7 : 0 < r / 2 ^ m := by positivity
  have h8 : r / 2 ^ m ≤ s₀ := by
    have h9 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hs₀).1 (hm.trans h9)
    linarith
  obtain ⟨d₁, hd₁, hDd⟩ := hhalf m
  obtain ⟨d₂, hd₂, hdi⟩ := h6 _ h7 h8
  exact (hDd.trans hR0 (hnear h.top h.sep hd₁ hd₂ h7 subset_rfl subset_rfl (by nlinarith) (by nlinarith))).trans hR0 hdi

/-- A slab is bounded, so its area is finite. -/
theorem volume_slab_ne_top (x : ℝ²) (φ l a c : ℝ) : volume (slab x φ l a c) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := x) (r := l + (|a| + |c|))).ne (measure_mono fun z hz => ?_)
  exact mem_ball_of_slab hz (k := |a| + |c|) (by linarith [neg_abs_le a, abs_nonneg c]) (by linarith [le_abs_self c, abs_nonneg a]) le_rfl

end Co

open Co Price Price.Col

/-- **`CollarFits`** from D3′ and D5. -/
theorem collarFits_of (D3 : OneLatticeChain) (D5 : LatticeUnique) : CollarFits := by
  intro l a c κ hl hac hκ σ hσ ε hε
  obtain ⟨σa, hσa, k, hk, hnear⟩ := near_class D3 D5
  obtain ⟨N, hgrid⟩ := exists_grid hl hac hκ
  have hσ₁ : 0 < min σ σa := lt_min hσ hσa
  have hε₁ : 0 < min (ε / κ ^ 2) (1 / 1000) := lt_min (by positivity) (by norm_num)
  obtain ⟨ϑ₃, hϑ₃, hchain⟩ := chain_fits D3 hσ₁ hε₁ N
  have hpi := Real.pi_pos
  have hV : 0 < l * (c - a) := mul_pos hl (by linarith)
  refine ⟨min (ϑ₃ * κ) (min 1 (k ^ 2 * (l * (c - a)) / (25 * π))), lt_min (by positivity) (lt_min one_pos (by positivity)), ?_⟩
  set ϑ := min (ϑ₃ * κ) (min 1 (k ^ 2 * (l * (c - a)) / (25 * π))) with hϑdef
  have hϑ0 : 0 < ϑ := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hϑ1 : ϑ ≤ ϑ₃ * κ := min_le_left _ _
  have hϑ2 : ϑ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hϑ3 : 25 * π / k ^ 2 * ϑ ≤ l * (c - a) := by
    have h1 : ϑ ≤ k ^ 2 * (l * (c - a)) / (25 * π) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  clear_value ϑ
  intro G R Y o tri μ _ h K x φ ρ hρ hB hM
  set S := slab x φ (l * ρ) (a * ρ) (c * ρ) with hS
  set W := slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ) with hW
  obtain ⟨y, hy1, hy2, hy3⟩ := hgrid x φ ρ hρ
  have hr : 0 < κ * ρ := mul_pos hκ hρ
  have hdisk : ∀ z ∈ S, ∃ j < N, Metric.closedBall z (κ * ρ / 2) ⊆ Metric.closedBall (y j) (κ * ρ) := by
    intro z hz
    obtain ⟨j, hj, hd⟩ := hy3 z hz
    exact ⟨j, hj, Metric.closedBall_subset_closedBall' (by linarith)⟩
  -- the lattice on the grid
  obtain ⟨d, hd⟩ := hchain h y (κ * ρ) hr (fun j hj => (hy1 j hj).trans hB) hy2 fun j hj => by
    refine lt_of_le_of_lt (measureReal_mono (hy1 j hj) (measure_ne_top _ _)) (hM.trans_le ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hϑ1 hρ.le
  refine ⟨d, ?_, fun i hE => ?_⟩
  · filter_upwards [hd, h.top.eventually_gt_atTop 0] with n ⟨oL, hn⟩ hR
    refine ⟨oL, hn.mono (fun w hw => ?_) (min_le_left _ _) ?_⟩
    · obtain ⟨j, hj, hj'⟩ := hdisk _ (inv_smul_mem_slab hR hw)
      exact Set.mem_iUnion₂.2 ⟨j, hj, (mem_disk hR).2 (hj' (Metric.mem_closedBall_self (by positivity)))⟩
    · have h1 : min (ε / κ ^ 2) (1 / 1000) * κ ^ 2 ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
      calc min (ε / κ ^ 2) (1 / 1000) * (R n * (κ * ρ)) ^ 2 = min (ε / κ ^ 2) (1 / 1000) * κ ^ 2 * (R n * ρ) ^ 2 := by ring
        _ ≤ ε * (R n * ρ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  -- the heavy points
  let T : Set ℝ² := {z | ∃ t, 0 < t ∧ t ≤ κ * ρ / 2 ∧ Metric.closedBall z t ⊆ W ∧ k * t ≤ μ.real (Metric.closedBall z t)}
  have hT : volume T ≤ ENNReal.ofReal (25 * π / k ^ 2 * μ.real W ^ 2) := Dens.area_heavy_le hk fun z hz => hz
  have hTlt : volume.real T < l * (c - a) * ρ ^ 2 := by
    refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (by positivity) hT) ?_
    have h1 : μ.real W ^ 2 < (ϑ * ρ) ^ 2 := pow_lt_pow_left₀ hM measureReal_nonneg two_ne_zero
    have h2 : (ϑ * ρ) ^ 2 ≤ ϑ * ρ ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    calc 25 * π / k ^ 2 * μ.real W ^ 2 < 25 * π / k ^ 2 * (ϑ * ρ ^ 2) := mul_lt_mul_of_pos_left (h1.trans_le h2) (by positivity)
      _ = 25 * π / k ^ 2 * ϑ * ρ ^ 2 := by ring
      _ ≤ l * (c - a) * ρ ^ 2 := mul_le_mul_of_nonneg_right hϑ3 (sq_nonneg _)
  -- a light point of the class
  obtain ⟨z, hzS, hzT, hzc⟩ : ∃ z ∈ S, z ∉ T ∧ ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ →
      ∃ d', FitsAt R Y o σa (1 / 1000) d' z s ∧ Limit.Near R d' (K.dir i) := by
    by_contra hcon
    push Not at hcon
    have hTtop : volume T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
    have hStop : volume S ≠ ⊤ := volume_slab_ne_top x φ _ _ _
    have h1 : volume S ≤ volume (S \ K.E i ∪ T) := by
      refine measure_mono_ae ?_
      filter_upwards [K.fits] with z hz
      intro hzS
      by_contra hz₀
      have hz' : z ∉ S \ K.E i ∧ z ∉ T := not_or.1 hz₀
      have hzE : z ∈ K.E i := by
        by_contra hzE
        exact hz'.1 ⟨hzS, hzE⟩
      obtain ⟨s₀, hs₀, h2⟩ := hz i hzE σa hσa (1 / 1000) (by norm_num)
      obtain ⟨s, hs, hs', h3⟩ := hcon z hzS hz'.2 s₀ hs₀
      obtain ⟨d', hd1, hd2⟩ := h2 s hs hs'
      exact h3 d' hd1 hd2
    have h2 : volume (S \ K.E i) ≠ ⊤ := ne_top_of_le_ne_top hStop (measure_mono Set.sdiff_subset)
    have h3 : volume.real S ≤ volume.real (S \ K.E i) + volume.real T := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_add h2 hTtop]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h2, hTtop⟩) (h1.trans (measure_union_le _ _))
    rw [hS, volume_slab x φ (by positivity) (mul_le_mul_of_nonneg_right hac.le hρ.le), ← hS] at h3
    have h4 : 2 * (l * ρ) * (c * ρ - a * ρ) = 2 * (l * (c - a) * ρ ^ 2) := by ring
    rw [h4] at h3
    linarith
  obtain ⟨j, hj, hj'⟩ := hdisk z hzS
  have hfit : FitsAt R Y o σa (min (ε / κ ^ 2) (1 / 1000)) d (y j) (κ * ρ) :=
    hd.mono fun n ⟨oL, hn⟩ => ⟨oL, hn.mono (Set.subset_iUnion₂ (s := fun j (_ : j < N) => disk (R n) (o n) (y j) (κ * ρ)) j hj) (min_le_right _ _) le_rfl⟩
  refine hnear h K i (r := κ * ρ / 2) (by positivity) (hj'.trans ((hy1 j hj).trans hB)) (fun t ht0 ht => ?_) hzc hfit hj' ?_
  · by_contra hcon
    exact hzT ⟨t, ht0, ht, (Metric.closedBall_subset_closedBall ht).trans (hj'.trans (hy1 j hj)), not_lt.1 hcon⟩
  · have h1 : min (ε / κ ^ 2) (1 / 1000) ≤ 1 / 1000 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (κ * ρ)), sq_nonneg (κ * ρ)]

/-- **Lemma 2.3 (i)** for one rectangle: a slab whose neighbourhood is light carries one lattice, with a direction near that of every class that fills half of it. -/
theorem collarFits : CollarFits := collarFits_of oneLatticeChain latticeUnique

end

end E99Hoop.Box
