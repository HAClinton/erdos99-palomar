module

public import E99Hoop.Wall.Near30Block
public import E99Hoop.Wall.Near30Mean

@[expose] public section

/-!
# Walls near 30°, part 6: blocks side by side

* `block_cost`: the ramp cost of a set over one block, from the block's line and the number of its points above the line.
* `glue`, `glue_wall`: the blocks `[βW, βW + W)`, `β ∈ ℤ`, together are a wall.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Near30

noncomputable section

theorem cost_arith {W T K D n S : ℝ} (hW : 2 ≤ W) (hK : 1 ≤ K) (hD0 : 0 ≤ D) (hT : 0 ≤ T)
    (h : n + (W / √3 - 1) * (2 * (T - D) + K + 1 / 2 - 1 / (16 * K)) ≤ S) :
    W * (√3 / 4 + T + K / 2) - √3 / 2 * S ≤ W * (C0 + D) - √3 / 2 * n + 2 * (T + K + 1) + W / K := by
  have h30 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hK0 : 0 < K := by linarith
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ √3 / 2 by positivity)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * (T - D) + K + 1 / 2 - 1 / (16 * K) := ⟨_, rfl⟩
  rw [← hZ] at h1
  have hh : √3 / 2 * (W / √3) = W / 2 := by field_simp
  have e1 : √3 / 2 * (n + (W / √3 - 1) * Z) = √3 / 2 * n + W / 2 * Z - √3 / 2 * Z := by linear_combination Z * hh
  have h2 : 0 ≤ 1 / (16 * K) := by positivity
  have h3 : √3 / 2 * Z ≤ 2 * (T + K + 1) := by
    have a1 := mul_le_mul_of_nonneg_left (show Z ≤ 2 * (T + K + 1) by linarith) (show 0 ≤ √3 / 2 by positivity)
    have a2 := mul_le_mul_of_nonneg_right (show √3 / 2 ≤ 1 by linarith) (show 0 ≤ 2 * (T + K + 1) by linarith)
    linarith
  have e2 : W / 2 * Z = W * T - W * D + W * K / 2 + W / 4 - W / K / 32 := by
    rw [hZ]
    field_simp
    ring
  have h4 : 0 ≤ W / K := by positivity
  rw [e1, e2] at h1
  unfold C0
  linarith

/-- **The cost over one block.** -/
theorem block_cost {x T η c W K R : ℝ} {U : Set ℝ²} {q : ℝ²} (hB : Blk x T η c W U q) (hx : Sm x R η) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hT : 0 ≤ T)
    (hR : W + 2 * (T + K) + 10 ≤ R) (hW : 2 ≤ W) (hK : 1 ≤ K) {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hUX : U ⊆ X)
    (hLX : ∀ p ∈ unitLattice (π / 6 + x) 0, c ≤ p 0 → p 0 < c + W → cross (e x) (p - q) ≤ 0 → p ∈ X) :
    stretchCost X T K c W ≤ W * (C0 - q 1 + η) - √3 / 2 * U.ncard + 2 * (T + K + 1) + W / K := by
  classical
  have hK0 : 0 < K := by linarith
  have hcos : 0 < Real.cos x := by linarith [hx.half]
  have hqup := hB.qup
  have hqlow := hB.qlow
  have hfin := strip_finite hs hy c W (T + K)
  obtain ⟨I, hI1, hI2⟩ : ∃ I : ℕ, 2 * (T + K) < I ∧ (I : ℝ) ≤ 2 * (T + K) + 2 := by
    refine ⟨⌈2 * (T + K)⌉₊ + 1, ?_, ?_⟩
    · push_cast
      linarith [Nat.le_ceil (2 * (T + K))]
    · push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * (T + K) by linarith)]
  have hlow : ∀ p ∈ low x q c W I, p ∈ unitLattice (π / 6 + x) 0 ∧ c ≤ p 0 ∧ p 0 < c + W ∧ cross (e x) (p - q) ≤ 0 := by
    intro p hp
    obtain ⟨i, -, b, hb, rfl⟩ := mem_low.1 hp
    rw [mem_col hcos] at hb
    refine ⟨?_, hb.1, hb.2, ?_⟩
    · rw [← unitLattice_eq_of_mem hB.site]
      exact pt_mem _ _ _
    · rw [cross_pt]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      simp only
      linarith
  have hsum : (U.ncard : ℝ) + (W / √3 - 1) * (2 * (T - (-q 1 + η)) + K + 1 / 2 - 1 / (16 * K)) ≤ ∑ᶠ p ∈ strip X c W (T + K), ramp T K (-p 1) := by
    have a1 : (U.ncard : ℝ) = ∑ p ∈ hB.fin.toFinset, ramp T K (-p 1) := by
      rw [Set.ncard_eq_toFinset_card _ hB.fin, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Set.Finite.mem_toFinset] at hp
      rw [ramp_eq_one hK0 (by linarith [(hB.udep p hp).1])]
    have a2 := low_sum_ge (q := q) (c := c) (T := T) (D := -q 1 + η) (I := I) hcos hW hK (by linarith) (by linarith) (by
      intro i hi b hb
      rw [mem_col hcos] at hb
      have hi' : (i : ℝ) < I := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h1 := hx.height (by linarith) (v := pt x q (i, b) - q) (by
        rw [PiLp.sub_apply, abs_le]
        constructor <;> linarith [hB.qcol.1, hB.qcol.2]) (by
        rw [cross_pt, abs_le]
        simp only
        constructor <;> linarith)
      rw [cross_pt, PiLp.sub_apply] at h1
      have h2 := (abs_le.1 h1).1
      simp only at h2
      linarith)
    have hdis : Disjoint hB.fin.toFinset (low x q c W I) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Set.Finite.mem_toFinset] at hp
      obtain ⟨h1, -, -, h2⟩ := hlow p hp'
      have := hB.far p hp p h1 h2
      rw [dist_self] at this
      linarith
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc _ ≤ ∑ p ∈ hB.fin.toFinset ∪ low x q c W I, ramp T K (-p 1) := by
          rw [Finset.sum_union hdis, ← a1]
          linarith
      _ = ∑ p ∈ (hB.fin.toFinset ∪ low x q c W I).filter (fun p => p ∈ strip X c W (T + K)), ramp T K (-p 1) := by
          refine (Finset.sum_filter_of_ne fun p hp hne => ?_).symm
          have h1 : p ∈ X ∧ c ≤ p 0 ∧ p 0 < c + W := by
            rw [Finset.mem_union, Set.Finite.mem_toFinset] at hp
            rcases hp with hp | hp
            · have := hB.ucol p hp
              exact ⟨hUX hp, by linarith, by linarith⟩
            · obtain ⟨h1, h2, h3, h4⟩ := hlow p hp
              exact ⟨hLX p h1 h2 h3 h4, h2, h3⟩
          refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
          by_contra hlt
          exact hne (ramp_eq_zero hK0 (by linarith))
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ramp_nonneg _ _ _
          rw [Set.Finite.mem_toFinset]
          exact (Finset.mem_filter.1 hp).2
  have h1 := cost_arith hW hK (by linarith) hT hsum
  unfold stretchCost
  rw [show C0 - q 1 + η = C0 + (-q 1 + η) by ring]
  exact h1

/-- All blocks together. -/
def glue (x W : ℝ) (U : ℤ → Set ℝ²) (q : ℤ → ℝ²) : Set ℝ² :=
  {p | ∃ β : ℤ, β * W ≤ p 0 ∧ p 0 < β * W + W ∧ (p ∈ U β ∨ (p ∈ unitLattice (π / 6 + x) 0 ∧ cross (e x) (p - q β) ≤ 0))}

theorem block_unique {W t : ℝ} (hW : 0 < W) {β β' : ℤ} (h1 : β * W ≤ t) (h2 : t < β * W + W) (h3 : β' * W ≤ t) (h4 : t < β' * W + W) : β = β' := by
  have a1 : (β : ℝ) < β' + 1 := lt_of_mul_lt_mul_right (by linarith) hW.le
  have a2 : (β' : ℝ) < β + 1 := lt_of_mul_lt_mul_right (by linarith) hW.le
  have b1 : β < β' + 1 := by exact_mod_cast a1
  have b2 : β' < β + 1 := by exact_mod_cast a2
  linarith [Int.lt_add_one_iff.1 b1, Int.lt_add_one_iff.1 b2]

theorem exists_block {W : ℝ} (hW : 0 < W) (t : ℝ) : ∃ β : ℤ, β * W ≤ t ∧ t < β * W + W := by
  have h1 := Int.floor_le (t / W)
  have h2 := Int.lt_floor_add_one (t / W)
  rw [le_div_iff₀ hW] at h1
  rw [div_lt_iff₀ hW] at h2
  exact ⟨⌊t / W⌋, h1, by linarith⟩

/-- **The blocks together are a wall.** -/
theorem glue_wall {x T η W R : ℝ} {U : ℤ → Set ℝ²} {q : ℤ → ℝ²} (h : ∀ β : ℤ, Blk x T η (β * W) W (U β) (q β)) (hx : Sm x R η) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hW : 2 ≤ W) (hR : W ≤ R) : IsWallBelow (unitLattice (π / 6 + x) 0) (glue x W U q) T := by
  have hW0 : 0 < W := by linarith
  have side : ∀ β β' : ℤ, β ≠ β' → ∀ u ∈ U β, ∀ p : ℝ², β' * W ≤ p 0 → p 0 < β' * W + W → 1 ≤ dist u p := by
    intro β β' hne u hu p h1 h2
    obtain ⟨h3, h4⟩ := (h β).ucol u hu
    have h5 := abs_zero_le (u - p)
    rw [PiLp.sub_apply, ← dist_eq_norm] at h5
    refine le_trans ?_ h5
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((β : ℝ) + 1) * W ≤ β' * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hW0.le
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have : ((β' : ℝ) + 1) * W ≤ β * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hW0.le
      exact le_trans (by linarith) (le_abs_self _)
  have hcol : ∀ β : ℤ, ∀ p : ℝ², β * W ≤ p 0 → p 0 < β * W + W → |(p - q β) 0| ≤ R := by
    intro β p h1 h2
    obtain ⟨h3, h4⟩ := (h β).qcol
    rw [PiLp.sub_apply, abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨β, a1, a2, hp⟩ p' ⟨β', b1, b2, hp'⟩ hne
    by_cases hβ : β = β'
    · subst hβ
      rcases hp with hp | ⟨hp, hpc⟩
      · rcases hp' with hp' | ⟨hp', hpc'⟩
        · exact (h β).sep p hp p' hp' hne
        · exact (h β).far p hp p' hp' hpc'
      · rcases hp' with hp' | ⟨hp', hpc'⟩
        · rw [dist_comm]
          exact (h β).far p' hp' p hp hpc
        · exact sep_unitLattice _ _ p hp p' hp' hne
    · rcases hp with hp | ⟨hp, -⟩
      · exact side β β' hβ p hp p' b1 b2
      · rcases hp' with hp' | ⟨hp', -⟩
        · rw [dist_comm]
          exact side β' β (Ne.symm hβ) p' hp' p a1 a2
        · exact sep_unitLattice _ _ p hp p' hp' hne
  · rintro p ⟨β, a1, a2, hp | ⟨-, hpc⟩⟩
    · exact ((h β).udep p hp).2
    · have h1 := hx.low (hcol β p a1 a2) hpc
      rw [PiLp.sub_apply] at h1
      linarith [(h β).qup]
  · intro p hpT
    constructor
    · rintro ⟨β, a1, a2, hp | ⟨hp, -⟩⟩
      · linarith [((h β).udep p hp).1]
      · exact hp
    · intro hp
      obtain ⟨β, a1, a2⟩ := exists_block hW0 (p 0)
      refine ⟨β, a1, a2, Or.inr ⟨hp, ?_⟩⟩
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨k, hk⟩ := cross_latVec (sub_mem_latVec hp (h β).site)
      rw [hk] at hcon
      have hk1 : (1 : ℝ) ≤ k := by
        have h1 : (0 : ℝ) < k := by linarith
        have h2 : (0 : ℤ) < k := by exact_mod_cast h1
        exact_mod_cast h2
      have h1 := hx.up (by linarith) (hcol β p a1 a2) (by rw [hk]; linarith)
      rw [PiLp.sub_apply] at h1
      linarith [(h β).qlow]

end

end E99Hoop.Near30
