module

public import E99Hoop.Lattice.Statements
public import E99Hoop.Delaunay.Main

@[expose] public section

/-!
# One lattice on a clean disk: nets of points (Lean push HD2, task G)

- `card_le_of_sep`: a finite 1-separated set in a closed disk of radius `ρ` has at most `(2ρ + 1)²` points (disjoint disks of radius 1/2).
- `nd_sub`, `nd_mem`: the nodes of the grid are sites of a unit lattice; `hN_le_dist`, `dist_nd_le_hN`: the hexagonal norm against the distance from the centre.
- `netFacts : NetFacts`: the net of nodes is 1-separated, covers the inscribed disk up to 1, lies in a disk of radius `3r/5`, and different nodes are different points.
- `transfer : Transfer`: fits pass from one 1-separated net to another, with the constant 225.
- `fitsOfGood : FitsOfGood`: from fits at the nodes to `Fits` on a disk, with the constant 9.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### Counting -/

/-- **Few points in a disk.** A 1-separated finite set in a closed disk of radius `ρ` has at most `(2ρ + 1)²` points. -/
theorem card_le_of_sep {s : Finset ℝ²} (hs : Sep (s : Set ℝ²)) {z : ℝ²} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ p ∈ s, dist p z ≤ ρ) :
    (s.card : ℝ) ≤ (2 * ρ + 1) ^ 2 := by
  have hd : Set.PairwiseDisjoint (s : Set ℝ²) fun p => Metric.ball p (1 / 2 : ℝ) := by
    intro p hp q hq hne
    refine Metric.ball_disjoint_ball ?_
    have := hs p hp q hq hne
    linarith
  have h1 := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hd (fun p _ => Metric.isOpen_ball.measurableSet)
  have h2 : (⋃ p ∈ s, Metric.ball p (1 / 2 : ℝ)) ⊆ Metric.ball z (ρ + 1 / 2) := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.1 hw
    rw [Metric.mem_ball] at hwp ⊢
    linarith [dist_triangle w p z, h p hp]
  have h3 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) h2
  rw [h1] at h3
  simp only [EuclideanSpace.volume_ball_fin_two] at h3
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : ((s.card : ℝ) * (1 / 2) ^ 2) * π ≤ (ρ + 1 / 2) ^ 2 * π := by linarith
  have h5 := le_of_mul_le_mul_right h4 Real.pi_pos
  nlinarith

/- ### The nodes as sites of a unit lattice -/

theorem dv_zero (θ : ℝ) : dv θ 0 = e (θ + π / 2) := by
  rw [dv]
  congr 1
  simp

theorem dv_one (θ : ℝ) : dv θ 1 = e (θ + π / 2 + π / 3) - e (θ + π / 2) := by
  rw [← e_add_two_pi_div_three, dv]
  congr 1
  simp
  ring

/-- The difference of two nodes in lattice coordinates. -/
theorem nd_sub (θ : ℝ) (x : ℝ²) (n m : G) : nd θ x n - nd θ x m =
    ((n.1 : ℝ) - m.1 - (n.2 - m.2)) • e (θ + π / 2) + ((n.2 : ℝ) - m.2) • e (θ + π / 2 + π / 3) := by
  rw [nd, nd, dv_zero, dv_one]
  module

theorem nd_sub_center (θ : ℝ) (x : ℝ²) (n : G) : nd θ x n - x =
    ((n.1 : ℝ) - n.2) • e (θ + π / 2) + (n.2 : ℝ) • e (θ + π / 2 + π / 3) := by
  rw [nd, dv_zero, dv_one]
  module

theorem dist_nd_sq (θ : ℝ) (x : ℝ²) (n : G) : dist (nd θ x n) x ^ 2 = (n.1 : ℝ) ^ 2 - n.1 * n.2 + (n.2 : ℝ) ^ 2 := by
  rw [dist_eq_norm, nd_sub_center, norm_sq_lat]
  ring

theorem nd_mem (θ : ℝ) (x : ℝ²) (n : G) : nd θ x n ∈ unitLattice (θ + π / 2) x := by
  refine ⟨n.1 - n.2, n.2, ?_⟩
  rw [← sub_eq_iff_eq_add', nd_sub_center]
  push_cast
  rfl

theorem exists_nd_of_mem {θ : ℝ} {x p : ℝ²} (hp : p ∈ unitLattice (θ + π / 2) x) : ∃ n : G, nd θ x n = p := by
  obtain ⟨a, b, rfl⟩ := hp
  refine ⟨(a + b, b), ?_⟩
  rw [← sub_eq_iff_eq_add', nd_sub_center]
  push_cast
  module

theorem nd_injective (θ : ℝ) (x : ℝ²) : Function.Injective (nd θ x) := by
  intro n m h
  have h1 := nd_sub_center θ x n
  rw [h, nd_sub_center] at h1
  obtain ⟨h2, h3⟩ := lat_coord_unique h1
  have h4 : (m.1 : ℝ) = n.1 := by linarith
  exact Prod.ext (by exact_mod_cast h4.symm) (by exact_mod_cast h3.symm)

/-- `hN n ≤ 2|nd n - x|`. -/
theorem hN_le_dist (θ : ℝ) (x : ℝ²) (n : G) : (hN n : ℝ) ≤ 2 * dist (nd θ x n) x := by
  have h := dist_nd_sq θ x n
  have h0 : 0 ≤ 2 * dist (nd θ x n) x := by positivity
  have key : ∀ y : ℝ, y ^ 2 ≤ 4 * dist (nd θ x n) x ^ 2 → |y| ≤ 2 * dist (nd θ x n) x := by
    intro y hy
    refine abs_le_of_sq_le_sq ?_ h0
    linarith
  rw [← mem_HX, mem_HX_iff]
  refine ⟨key _ ?_, key _ ?_, key _ ?_⟩ <;> rw [h]
  · nlinarith [sq_nonneg (n.2 : ℝ)]
  · nlinarith [sq_nonneg (n.1 : ℝ)]
  · nlinarith [sq_nonneg ((n.1 : ℝ) - n.2)]

/-- A sum-zero triple bounded by `m` has sum of squares at most `2m²`. -/
theorem sq_add_le {p q m : ℝ} (hp : |p| ≤ m) (hq : |q| ≤ m) (hs : |p + q| ≤ m) : p ^ 2 + p * q + q ^ 2 ≤ m ^ 2 := by
  have h1 := sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
  have h2 := sq_le_sq' (abs_le.1 hq).1 (abs_le.1 hq).2
  have h3 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  rcases le_total 0 (p * q) with h | h
  · nlinarith
  · rcases le_total 0 (p * (p + q)) with h' | h'
    · nlinarith
    · nlinarith

/-- `|nd n - x| ≤ (3/5)·hN n`. -/
theorem dist_nd_le_hN (θ : ℝ) (x : ℝ²) (n : G) : dist (nd θ x n) x ≤ 3 / 5 * hN n := by
  have h := dist_nd_sq θ x n
  have h0 : (0 : ℝ) ≤ hN n := by exact_mod_cast hN_nonneg n
  obtain ⟨a1, a2, a3⟩ := mem_HX_iff.1 (mem_HX.2 (le_refl (hN n : ℝ)))
  have h1 := sq_add_le a1 a2 (by rwa [show 2 * (n.1 : ℝ) - n.2 + (2 * n.2 - n.1) = n.1 + n.2 by ring])
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h]
  nlinarith

theorem mem_net {θ : ℝ} {x : ℝ²} {r : ℝ} {p : ℝ²} : p ∈ net θ x r ↔ ∃ n ∈ HX r, nd θ x n = p := by
  classical
  rw [net]
  exact Finset.mem_image

theorem card_net (θ : ℝ) (x : ℝ²) (r : ℝ) : (net θ x r).card = (HX r).card := by
  classical
  rw [net]
  exact Finset.card_image_of_injective _ (nd_injective θ x)

theorem sep_net (θ : ℝ) (x : ℝ²) (r : ℝ) : Sep (net θ x r : Set ℝ²) := by
  refine (sep_unitLattice (θ + π / 2) x).mono ?_
  intro p hp
  obtain ⟨n, -, rfl⟩ := mem_net.1 (Finset.mem_coe.1 hp)
  exact nd_mem θ x n

/-- Any set of nodes, as points, is 1-separated. -/
theorem sep_image_nd [DecidableEq ℝ²] (θ : ℝ) (x : ℝ²) (s : Finset G) : Sep ((s.image (nd θ x) : Finset ℝ²) : Set ℝ²) := by
  refine (sep_unitLattice (θ + π / 2) x).mono ?_
  intro p hp
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
  exact nd_mem θ x n

/-- **The net of nodes.** -/
theorem netFacts : NetFacts := by
  intro θ x r
  refine ⟨sep_net θ x r, ?_, ?_, nd_injective θ x⟩
  · intro w hw
    obtain ⟨s, hs, hd⟩ := unitLattice_cover (θ + π / 2) x w
    obtain ⟨n, rfl⟩ := exists_nd_of_mem hs
    refine ⟨_, mem_net.2 ⟨n, mem_HX.2 ?_, rfl⟩, hd⟩
    have h1 := hN_le_dist θ x n
    have h2 := dist_triangle_left (nd θ x n) x w
    linarith
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_net.1 ha
    have h1 := dist_nd_le_hN θ x n
    have h2 := mem_HX.1 hn
    linarith

/- ### Fits pass between nets -/

/-- **Transfer.** -/
theorem transfer : Transfer := by
  classical
  refine ⟨225, by norm_num, ?_⟩
  rintro Y θ o A B m - hB hcov ⟨D, hD, hm⟩
  refine ⟨fun z => ∑ a ∈ A with dist a z ≤ 7, D a, ?_, ?_⟩
  · intro z hz
    have hnn : ∀ a ∈ A.filter (fun a => dist a z ≤ 7), 0 ≤ D a := fun a ha => (hD a (Finset.mem_filter.1 ha).1).1
    have hsub : ∀ w : ℝ², dist w z ≤ 5 → ∃ a ∈ A, dist w a ≤ 5 ∧ D a ≤ ∑ a ∈ A with dist a z ≤ 7, D a := by
      intro w hw
      obtain ⟨a, ha, hwa⟩ := hcov z hz w (by linarith)
      refine ⟨a, ha, by linarith, Finset.single_le_sum (f := D) hnn (Finset.mem_filter.2 ⟨ha, ?_⟩)⟩
      linarith [dist_triangle_left a z w]
    refine ⟨Finset.sum_nonneg hnn, ?_, ?_⟩
    · intro y hy hyz
      obtain ⟨a, ha, h5, hle⟩ := hsub y hyz
      obtain ⟨p, hp, hd⟩ := (hD a ha).2.1 y hy h5
      exact ⟨p, hp, hd.trans hle⟩
    · intro p hp hpz
      obtain ⟨a, ha, h5, hle⟩ := hsub p hpz
      obtain ⟨y, hy, hd⟩ := (hD a ha).2.2 p hp h5
      exact ⟨y, hy, hd.trans hle⟩
  · simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ a ∈ A, ∑ z ∈ B, (if dist a z ≤ 7 then D a else 0) ≤ 225 * D a := by
      intro a ha
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hD a ha).1
      have h2 := card_le_of_sep (s := B.filter fun z => dist a z ≤ 7) (z := a) (ρ := 7)
        (hB.mono (by exact_mod_cast Finset.filter_subset _ B)) (by norm_num)
        (fun p hp => by rw [dist_comm]; exact (Finset.mem_filter.1 hp).2)
      norm_num at h2 ⊢
      exact h2
    calc _ ≤ ∑ a ∈ A, 225 * D a := Finset.sum_le_sum h1
      _ = 225 * ∑ a ∈ A, D a := by rw [Finset.mul_sum]
      _ ≤ 225 * m := by linarith

/-- The points of a 1-separated set in a disk that lie within 1 of a bad point of a net: a finite set, at most 9 for each bad point; the other points have a
good point of the net within 1. -/
theorem exists_bad_net {X : Set ℝ²} (hX : Sep X) {N : Finset ℝ²} {D : ℝ² → ℝ} (hD : ∀ a ∈ N, 0 ≤ D a) {m σ ρ : ℝ} (hσ : 0 < σ)
    (hm : ∑ a ∈ N, D a ≤ m) {x : ℝ²} (hcov : ∀ w : ℝ², dist w x ≤ ρ → ∃ a ∈ N, dist w a ≤ 1) :
    ∃ B : Finset ℝ², (B.card : ℝ) ≤ 9 * m / σ ∧ ∀ y ∈ X ∩ Metric.closedBall x ρ, y ∉ B → ∃ a ∈ N, dist y a ≤ 1 ∧ D a ≤ σ := by
  classical
  have hfin : (X ∩ Metric.closedBall x ρ).Finite := hX.finite_inter Metric.isBounded_closedBall
  set F := hfin.toFinset with hF
  set Bd := N.filter fun a => σ < D a with hBd
  have hFX : (F : Set ℝ²) ⊆ X := by
    rw [hF, hfin.coe_toFinset]
    exact Set.inter_subset_left
  refine ⟨Bd.biUnion fun a => F.filter fun y => dist y a ≤ 1, ?_, ?_⟩
  · have h1 : ((Bd.biUnion fun a => F.filter fun y => dist y a ≤ 1).card : ℝ) ≤ ∑ a ∈ Bd, ((F.filter fun y => dist y a ≤ 1).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ a ∈ Bd, ((F.filter fun y => dist y a ≤ 1).card : ℝ) ≤ 9 := by
      intro a _
      have h3 := card_le_of_sep (s := F.filter fun y => dist y a ≤ 1) (z := a) (ρ := 1)
        (hX.mono (fun y hy => hFX (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1))) (by norm_num)
        (fun p hp => (Finset.mem_filter.1 hp).2)
      norm_num at h3 ⊢
      exact h3
    have h4 : (Bd.card : ℝ) * σ ≤ m := by
      calc (Bd.card : ℝ) * σ = ∑ a ∈ Bd, σ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Bd, D a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2.le
        _ ≤ ∑ a ∈ N, D a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ => hD a ha
        _ ≤ m := hm
    have h5 := Finset.sum_le_sum h2
    rw [Finset.sum_const, nsmul_eq_mul] at h5
    rw [le_div_iff₀ hσ]
    have h6 := mul_le_mul_of_nonneg_right (h1.trans h5) hσ.le
    linarith
  · intro y hy hyB
    obtain ⟨a, ha, hya⟩ := hcov y (Metric.mem_closedBall.1 hy.2)
    refine ⟨a, ha, hya, ?_⟩
    by_contra hlt
    exact hyB (Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, not_le.1 hlt⟩, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hy, hya⟩⟩)

/-- **From fits at the nodes to the fit of the interface.** -/
theorem fitsOfGood : FitsOfGood := by
  refine ⟨9, by norm_num, ?_⟩
  rintro Y θ₁ θ o x r ρ m σ hY hσ hρ ⟨D, hD, hm⟩
  have hcov : ∀ w : ℝ², dist w x ≤ ρ → ∃ a ∈ net θ₁ x r, dist w a ≤ 1 := fun w hw => (netFacts θ₁ x r).2.1 w (by linarith)
  obtain ⟨B, hB, h1⟩ := exists_bad_net hY (fun a ha => (hD a ha).1) hσ hm hcov
  obtain ⟨B', hB', h2⟩ := exists_bad_net (sep_unitLattice θ o) (fun a ha => (hD a ha).1) hσ hm hcov
  refine ⟨B, B', hB, hB', fun y hy hyB => ?_, fun p hp hpB => ?_⟩
  · obtain ⟨a, ha, hya, hle⟩ := h1 y hy hyB
    obtain ⟨p, hp, hd⟩ := (hD a ha).2.1 y hy.1 (by linarith)
    exact ⟨p, hp, hd.trans hle⟩
  · obtain ⟨a, ha, hya, hle⟩ := h2 p hp hpB
    obtain ⟨y, hy, hd⟩ := (hD a ha).2.2 p hp.1 (by linarith)
    exact ⟨y, hy, hd.trans hle⟩

end

end E99Hoop.Lat
