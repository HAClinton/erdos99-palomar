module

public import E99Hoop.Lattice.Statements
public import E99Hoop.Delaunay.Main

@[expose] public section

/-!
# One lattice on a clean disk: two lattices that fit the same set on the same disk (Lean push HD2, task F, part 1)

- `exists_bad`: if `L` and `L'` fit `Y` on a disk with misfits `m`, `m'`, all but `m + m'` sites of `L` a little inside the disk are within `2σ` of a site of `L'`.
- `exists_shift`: for a lattice vector `u` of length 1 and any `d ≤ M`, `M` about a quarter of the radius, some site `p` and the site `p + d u` are both good (counting).
- `slope`: if every multiple `d u`, `d ≤ M`, is within `4σ` of a lattice vector of `L'`, then `u` is within `4σ/M` of a unit vector of `L'`. (By induction on `d`; this
  replaces the exponential sum of the text.)
- `dir_close`: so each unit vector of `L` is within `17σ/ρ` of one of `L'`.
- `site_close`: so every site `p` of `L`, anywhere in the plane, is within `(36σ/ρ)(ρ + |p - z|)` of a site of `L'`.
- `latticeUnique`: **Theorem D5**, the statement `LatticeUnique` of `Interfaces/OneLattice.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### Good sites -/

private theorem exists_bad {L L' Y : Set ℝ²} {z : ℝ²} {ρ σ m m' : ℝ} (hL : Sep L) (hσ1 : σ ≤ 1 / 4)
    (h : Fits L Y (Metric.closedBall z ρ) σ m) (h' : Fits L' Y (Metric.closedBall z ρ) σ m') :
    ∃ A : Finset ℝ², (A.card : ℝ) ≤ m + m' ∧ ∀ p ∈ L, dist p z ≤ ρ - 1 → p ∉ A → ∃ p' ∈ L', dist p p' ≤ 2 * σ := by
  classical
  obtain ⟨B, B', -, hB', -, h4⟩ := h
  obtain ⟨C, C', hC, -, h3, -⟩ := h'
  have hg : ∀ y : ℝ², ∃ q, (∃ p ∈ L, dist p y ≤ σ) → q ∈ L ∧ dist q y ≤ σ := by
    intro y
    by_cases hy : ∃ p ∈ L, dist p y ≤ σ
    · obtain ⟨p, hp, hd⟩ := hy
      exact ⟨p, fun _ => ⟨hp, hd⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hg
  refine ⟨B' ∪ C.image g, ?_, ?_⟩
  · have h1 : ((B' ∪ C.image g).card : ℝ) ≤ B'.card + C.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    linarith
  · intro p hp hd hA
    rw [Finset.mem_union, not_or] at hA
    obtain ⟨y, hy, hpy⟩ := h4 p ⟨hp, by rw [Metric.mem_closedBall]; linarith⟩ hA.1
    have hyz : y ∈ Metric.closedBall z ρ := by
      rw [Metric.mem_closedBall]
      have := dist_triangle_left y z p
      linarith
    by_cases hyC : y ∈ C
    · exfalso
      obtain ⟨hq, hqy⟩ := hg y ⟨p, hp, hpy⟩
      have h5 : p = g y := by
        refine hL.eq_of_dist_lt hp hq ?_
        have := dist_triangle_right p (g y) y
        linarith
      exact hA.2 (Finset.mem_image.2 ⟨y, hyC, h5.symm⟩)
    · obtain ⟨p', hp', hq⟩ := h3 y ⟨hy, hyz⟩ hyC
      refine ⟨p', hp', ?_⟩
      have := dist_triangle p y p'
      linarith

private theorem exists_shift {θ : ℝ} {o z : ℝ²} {ρ : ℝ} {A : Finset ℝ²} {M : ℕ} (hA : 2 * A.card < M ^ 2) (hM : 3 * (M : ℝ) + 2 ≤ ρ)
    {u : ℝ²} (hu : u ∈ latVec θ) (hu1 : ‖u‖ = 1) {d : ℕ} (hd : d ≤ M) :
    ∃ p ∈ unitLattice θ o, dist p z ≤ ρ - 1 ∧ p ∉ A ∧ p + (d : ℝ) • u ∈ unitLattice θ o ∧ dist (p + (d : ℝ) • u) z ≤ ρ - 1 ∧ p + (d : ℝ) • u ∉ A := by
  classical
  obtain ⟨s, hs, hsz⟩ := unitLattice_cover θ o z
  set F : ℕ × ℕ → ℝ² := fun q => s + (((q.1 : ℝ)) • e θ + ((q.2 : ℝ)) • e (θ + π / 3)) with hF
  have hFinj : Function.Injective F := by
    intro q q' h
    have h1 := lat_coord_unique (add_left_cancel h)
    exact Prod.ext (by exact_mod_cast h1.1) (by exact_mod_cast h1.2)
  have hFL : ∀ q, F q ∈ unitLattice θ o := fun q => add_mem_unitLattice hs ⟨q.1, q.2, by push_cast; rfl⟩
  have hdu : (d : ℝ) • u ∈ latVec θ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hu d
  have hdn : ‖(d : ℝ) • u‖ ≤ M := by
    rw [norm_smul, hu1, mul_one, Real.norm_natCast]
    exact_mod_cast hd
  have hex : ∃ q ∈ Finset.range M ×ˢ Finset.range M, F q ∉ A ∧ F q + (d : ℝ) • u ∉ A := by
    by_contra hno
    push Not at hno
    have hsub : Finset.range M ×ˢ Finset.range M ⊆ (Finset.range M ×ˢ Finset.range M).filter (fun q => F q ∈ A) ∪
        (Finset.range M ×ˢ Finset.range M).filter (fun q => F q + (d : ℝ) • u ∈ A) := by
      intro q hq
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : F q ∈ A
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, hno q hq h1⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : ((Finset.range M ×ˢ Finset.range M).filter (fun q => F q ∈ A)).card ≤ A.card :=
      Finset.card_le_card_of_injOn F (fun q hq => (Finset.mem_filter.1 hq).2) (hFinj.injOn)
    have h3 : ((Finset.range M ×ˢ Finset.range M).filter (fun q => F q + (d : ℝ) • u ∈ A)).card ≤ A.card :=
      Finset.card_le_card_of_injOn (fun q => F q + (d : ℝ) • u) (fun q hq => (Finset.mem_filter.1 hq).2)
        (fun a _ b _ hab => hFinj (add_right_cancel hab))
    rw [Finset.card_product, Finset.card_range] at h1
    nlinarith
  obtain ⟨q, hq, h1, h2⟩ := hex
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
  have hq1 : (q.1 : ℝ) ≤ M := by exact_mod_cast hq.1.le
  have hq2 : (q.2 : ℝ) ≤ M := by exact_mod_cast hq.2.le
  have hds : dist (F q) z ≤ 2 * M + 1 := by
    have h3 : dist (F q) s ≤ 2 * M := by
      rw [dist_eq_norm, hF]
      simp only [add_sub_cancel_left]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_e, norm_e, Real.norm_natCast, Real.norm_natCast]
      linarith
    have := dist_triangle (F q) s z
    rw [dist_comm] at hsz
    linarith
  refine ⟨F q, hFL q, by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)], h1, add_mem_unitLattice (hFL q) hdu, ?_, h2⟩
  have h4 : dist (F q + (d : ℝ) • u) (F q) ≤ M := by rw [dist_eq_norm, add_sub_cancel_left]; exact hdn
  have := dist_triangle (F q + (d : ℝ) • u) (F q) z
  linarith

/- ### The slope -/

/-- A lattice vector of length near 1 has length 1. -/
private theorem norm_eq_one_of_near {θ : ℝ} {v : ℝ²} (hv : v ∈ latVec θ) (h1 : 9 / 10 ≤ ‖v‖) (h2 : ‖v‖ ≤ 11 / 10) : ‖v‖ = 1 := by
  obtain ⟨a, b, rfl⟩ := hv
  have h := norm_sq_lat θ a b
  set n := ‖(a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3)‖
  have h3 : (0 : ℝ) < ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) := by push_cast; nlinarith
  have h4 : ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; nlinarith
  have h5 : a ^ 2 + a * b + b ^ 2 = 1 := by
    have h3' : 0 < a ^ 2 + a * b + b ^ 2 := by exact_mod_cast h3
    have h4' : a ^ 2 + a * b + b ^ 2 < 2 := by exact_mod_cast h4
    linarith [Int.add_one_le_iff.2 h3', Int.lt_add_one_iff.1 (show a ^ 2 + a * b + b ^ 2 < 1 + 1 by linarith)]
  have h6 : (a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2 = 1 := by exact_mod_cast h5
  rw [h6] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

private theorem slope {θ' σ : ℝ} {u : ℝ²} {M : ℕ} (hσ : σ ≤ 1 / 100) (hM : 1 ≤ M) (hu : ‖u‖ = 1)
    (h : ∀ d : ℕ, d ≤ M → ∃ v ∈ latVec θ', ‖(d : ℝ) • u - v‖ ≤ 4 * σ) :
    ∃ w ∈ latVec θ', ‖w‖ = 1 ∧ ‖u - w‖ ≤ 4 * σ / M := by
  obtain ⟨w, hw, hw1⟩ := h 1 hM
  rw [Nat.cast_one, one_smul] at hw1
  have hind : ∀ d : ℕ, d ≤ M → ‖(d : ℝ) • u - (d : ℝ) • w‖ ≤ 4 * σ := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using (norm_nonneg _).trans hw1
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      obtain ⟨v, hv, hv1⟩ := h (d + 1) hd
      have h2 : ((d + 1 : ℕ) : ℝ) • w ∈ latVec θ' := by
        rw [Nat.cast_smul_eq_nsmul]
        exact nsmul_mem hw _
      have h3 : ((d + 1 : ℕ) : ℝ) • w = v := by
        by_contra hne
        have h4 := one_le_norm_of_mem_latVec (sub_mem h2 hv) (sub_ne_zero.2 hne)
        have h5 : ((d + 1 : ℕ) : ℝ) • w - v = (((d + 1 : ℕ) : ℝ) • u - v) - ((d : ℝ) • u - (d : ℝ) • w) - (u - w) := by
          push_cast
          module
        have h6 : ‖((d + 1 : ℕ) : ℝ) • w - v‖ ≤ 4 * σ + 4 * σ + 4 * σ := by
          rw [h5]
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hv1 h1)) hw1)
        linarith
      rw [h3]
      exact hv1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨w, hw, norm_eq_one_of_near hw ?_ ?_, ?_⟩
  · have := norm_sub_norm_le u w
    linarith
  · have := norm_sub_norm_le w u
    rw [norm_sub_rev] at this
    linarith
  · have h1 := hind M le_rfl
    rw [← smul_sub, norm_smul, Real.norm_natCast] at h1
    rw [le_div_iff₀ hM0]
    linarith

/- ### Two lattices that fit -/

section two

variable {Y : Set ℝ²} {z o o' : ℝ²} {ρ σ θ θ' : ℝ}

/-- The common input: the bad set and the number `M`. -/
private theorem setup (hρ : 100 ≤ ρ) (hσ1 : σ ≤ 1 / 100)
    (h : Fits (unitLattice θ o) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100))
    (h' : Fits (unitLattice θ' o') Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) :
    ∃ (A : Finset ℝ²) (M : ℕ), 2 * A.card < M ^ 2 ∧ 3 * (M : ℝ) + 2 ≤ ρ ∧ 24 / 100 * ρ ≤ M ∧
      ∀ p ∈ unitLattice θ o, dist p z ≤ ρ - 1 → p ∉ A → ∃ p' ∈ unitLattice θ' o', dist p p' ≤ 2 * σ := by
  obtain ⟨A, hA, hg⟩ := exists_bad (sep_unitLattice θ o) (by linarith) h h'
  have h1 : (⌊ρ / 4⌋₊ : ℝ) ≤ ρ / 4 := Nat.floor_le (by linarith)
  have h2 : ρ / 4 < ⌊ρ / 4⌋₊ + 1 := Nat.lt_floor_add_one _
  refine ⟨A, ⌊ρ / 4⌋₊, ?_, by linarith, by linarith, hg⟩
  have h3 : (2 : ℝ) * A.card < (⌊ρ / 4⌋₊ : ℝ) ^ 2 := by nlinarith
  exact_mod_cast h3

theorem dir_close (hρ : 100 ≤ ρ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 100)
    (h : Fits (unitLattice θ o) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100))
    (h' : Fits (unitLattice θ' o') Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) {u : ℝ²} (hu : u ∈ latVec θ) (hu1 : ‖u‖ = 1) :
    ∃ w ∈ latVec θ', ‖w‖ = 1 ∧ ‖u - w‖ ≤ 17 * σ / ρ := by
  obtain ⟨A, M, hA, hM, hM1, hg⟩ := setup hρ hσ1 h h'
  have hM0 : (0 : ℝ) < M := by linarith
  have hM2 : 1 ≤ M := by exact_mod_cast hM0
  obtain ⟨w, hw, hw1, hw2⟩ := slope (θ' := θ') hσ1 hM2 hu1 (by
    intro d hd
    obtain ⟨p, hp, hpz, hpA, hq, hqz, hqA⟩ := exists_shift (o := o) (z := z) hA hM hu hu1 hd
    obtain ⟨p', hp', h1⟩ := hg p hp hpz hpA
    obtain ⟨q', hq', h2⟩ := hg _ hq hqz hqA
    refine ⟨q' - p', sub_mem_latVec hq' hp', ?_⟩
    rw [dist_eq_norm] at h1 h2
    have h3 : (d : ℝ) • u - (q' - p') = (p + (d : ℝ) • u - q') - (p - p') := by module
    rw [h3]
    have := norm_sub_le (p + (d : ℝ) • u - q') (p - p')
    linarith)
  refine ⟨w, hw, hw1, hw2.trans ?_⟩
  rw [div_le_div_iff₀ hM0 (by linarith)]
  nlinarith

theorem site_close (hρ : 100 ≤ ρ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 100)
    (h : Fits (unitLattice θ o) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100))
    (h' : Fits (unitLattice θ' o') Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) :
    ∀ p ∈ unitLattice θ o, ∃ p' ∈ unitLattice θ' o', dist p p' ≤ 36 * σ / ρ * (ρ + dist p z) := by
  have hu1 : e θ ∈ latVec θ := ⟨1, 0, by simp⟩
  have hu2 : e (θ + π / 3) ∈ latVec θ := ⟨0, 1, by simp⟩
  obtain ⟨w₁, hw₁, -, h1⟩ := dir_close hρ hσ hσ1 h h' hu1 (norm_e _)
  obtain ⟨w₂, hw₂, -, h2⟩ := dir_close hρ hσ hσ1 h h' hu2 (norm_e _)
  obtain ⟨A, M, hA, hM, hM1, hg⟩ := setup hρ hσ1 h h'
  obtain ⟨q, hq, hqz, hqA, -⟩ := exists_shift (o := o) (z := z) hA hM hu1 (norm_e _) (Nat.zero_le _)
  obtain ⟨q', hq', h3⟩ := hg q hq hqz hqA
  intro p hp
  obtain ⟨a, b, hab⟩ := sub_mem_latVec hp hq
  have hv : (a : ℝ) • w₁ + (b : ℝ) • w₂ ∈ latVec θ' := by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact add_mem (zsmul_mem hw₁ a) (zsmul_mem hw₂ b)
  refine ⟨q' + ((a : ℝ) • w₁ + (b : ℝ) • w₂), add_mem_unitLattice hq' hv, ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 ≤ σ / ρ := by positivity
  have h4 : |(a : ℝ)| + |(b : ℝ)| ≤ 2 * ‖p - q‖ := by
    have h5 := norm_sq_lat θ a b
    rw [← hab] at h5
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h6 : 2 * (|(a : ℝ)| * |(b : ℝ)|) ≤ a ^ 2 + b ^ 2 := by
      nlinarith [sq_nonneg (|(a : ℝ)| - |(b : ℝ)|), sq_abs (a : ℝ), sq_abs (b : ℝ)]
    have h7 : -(|(a : ℝ)| * |(b : ℝ)|) ≤ a * b := by
      rw [← abs_mul]
      exact neg_abs_le _
    nlinarith [sq_abs (a : ℝ), sq_abs (b : ℝ)]
  have h8 : ‖p - q‖ ≤ dist p z + ρ := by
    rw [← dist_eq_norm]
    have := dist_triangle_right p q z
    linarith
  have h9 : p - (q' + ((a : ℝ) • w₁ + (b : ℝ) • w₂)) = (q - q') + ((a : ℝ) • (e θ - w₁) + (b : ℝ) • (e (θ + π / 3) - w₂)) := by
    have : p = q + ((a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3)) := by rw [← hab]; abel
    rw [this]
    module
  rw [dist_eq_norm, h9]
  have h10 : ‖(a : ℝ) • (e θ - w₁)‖ ≤ |(a : ℝ)| * (17 * σ / ρ) := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have h11 : ‖(b : ℝ) • (e (θ + π / 3) - w₂)‖ ≤ |(b : ℝ)| * (17 * σ / ρ) := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  rw [dist_eq_norm] at h3
  have h12 := norm_add_le (q - q') ((a : ℝ) • (e θ - w₁) + (b : ℝ) • (e (θ + π / 3) - w₂))
  have h13 := norm_add_le ((a : ℝ) • (e θ - w₁)) ((b : ℝ) • (e (θ + π / 3) - w₂))
  have h14 : (|(a : ℝ)| + |(b : ℝ)|) * (17 * σ / ρ) ≤ 2 * (dist p z + ρ) * (17 * σ / ρ) := by
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    positivity
  have h15 : 2 * σ ≤ 2 * (σ / ρ) * (ρ + dist p z) := by
    have : 2 * (σ / ρ) * (ρ + dist p z) = 2 * σ + 2 * (σ / ρ) * dist p z := by field_simp
    rw [this]
    have : 0 ≤ 2 * (σ / ρ) * dist p z := by positivity
    linarith
  have h16 : 36 * σ / ρ * (ρ + dist p z) = 2 * (σ / ρ) * (ρ + dist p z) + 2 * (dist p z + ρ) * (17 * σ / ρ) := by ring
  linarith

end two

/- ### Theorem D5 -/

private theorem tiltDist_add_mul (α β : ℝ) (k : ℤ) : tiltDist (α + k * (π / 3)) β = tiltDist α β := by
  rw [tiltDist, tiltDist, show α + k * (π / 3) - β = α - β + k • (π / 3) by rw [zsmul_eq_mul]; ring, AddCircle.coe_add,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- The angle is at most `π/2` times the chord. -/
private theorem tiltDist_le_chord (α β : ℝ) : tiltDist α β ≤ π / 2 * ‖e α - e β‖ := by
  set k : ℤ := round ((α - β) / (2 * π)) with hk
  set ψ : ℝ := α - β - k * (2 * π) with hψ
  have hπ := Real.pi_pos
  have h1 : |ψ| ≤ π := by
    have h2 := abs_sub_round ((α - β) / (2 * π))
    have h3 : ψ = ((α - β) / (2 * π) - k) * (2 * π) := by
      rw [hψ]
      field_simp
    rw [h3, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
    nlinarith
  have h4 : tiltDist α β ≤ |ψ| := by
    have h5 := tiltDist_add_mul α β (-(6 * k))
    rw [← h5]
    refine (tiltDist_le_abs _ _).trans (le_of_eq ?_)
    congr 1
    rw [hψ]
    push_cast
    ring
  have h6 : ‖e α - e β‖ ^ 2 = (2 * Real.sin (ψ / 2)) ^ 2 := by
    have h7 : Real.cos ψ = Real.cos (α - β) := by rw [hψ, Real.cos_sub_int_mul_two_pi]
    have h8 : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
      have := Real.cos_two_mul (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (ψ / 2)]
    rw [norm_sub_sq_real, norm_e, norm_e, inner_e_e, ← h7, h8]
    ring
  have h9 : ‖e α - e β‖ = 2 * |Real.sin (ψ / 2)| := by
    rw [← abs_of_nonneg (norm_nonneg (e α - e β)), (sq_eq_sq_iff_abs_eq_abs _ _).1 h6, abs_mul, abs_two]
  have h10 := Real.mul_abs_le_abs_sin (x := ψ / 2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at h10
  rw [h9]
  refine h4.trans ?_
  calc |ψ| = π / 2 * (2 * (2 / π * (|ψ| / 2))) := by field_simp
    _ ≤ _ := by gcongr

/-- **Theorem D5.** -/
theorem latticeUnique : LatticeUnique := by
  refine ⟨1 / 100, by norm_num, 100, 34, ?_⟩
  intro Y c H σ θ θ' o o' hH hH0 hσ hσ1 _ h h'
  obtain ⟨w, hw, hw1, hw2⟩ := dir_close hH hσ hσ1 h h' (u := e θ) ⟨1, 0, by simp⟩ (norm_e _)
  obtain ⟨k, -, rfl⟩ := exists_e_of_mem_latVec hw hw1
  have h1 := tiltDist_le_chord θ (θ' + k * (π / 3))
  rw [tiltDist_comm, show ((k : ℕ) : ℝ) = ((k : ℤ) : ℝ) by push_cast; rfl, tiltDist_add_mul, tiltDist_comm] at h1
  refine h1.trans ?_
  have h2 : π / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have h3 : ((k : ℤ) : ℝ) = ((k : ℕ) : ℝ) := by push_cast; rfl
  rw [h3]
  calc _ ≤ 2 * (17 * σ / H) := mul_le_mul h2 hw2 (norm_nonneg _) (by norm_num)
    _ = 34 * σ / H := by ring

end

end E99Hoop.Lat
