module

public import E99Hoop.Wall.Near30Sum
public import E99Hoop.Wall.BareRim

@[expose] public section

/-!
# Walls near 30° (Lemma X4 of Section 9.1.1)

`wallNear30`: for `x ≠ 0` tending to 0 the free walls at tilt `30° + x` cost at most `c_* - (c_* - C0)²` in the limit: the full gain, not only the half that
`WallNear30Half` asks for. Hypotheses: `WallPacking` (walls cost at least 0) and `C0 ≤ c_*` (a part of `CStarFloor b`; without it the way of the proof gives only
`w ≤ c_*` in the limit). `c_* ≤ C0 + 1/2` comes from helper A's `cStarUpper`.

The proof follows the text (Lemmas X2, X3, X4), with counts in place of paths: `exists_rimSet`, `rows`, `heights` for X2, `rim_block`, `bare_block` for X3, `glue_wall`,
`block_cost`, `mean_saving` for X4. Uses `costLE_of_stretches` and `stretchCost_add` of helper A.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

namespace Near30

theorem stretchCost_zero (X : Set ℝ²) (T K s : ℝ) : stretchCost X T K s 0 = 0 := by
  have h : strip X s 0 (T + K) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨-, h1, h2, -⟩
    linarith
  rw [stretchCost, h, finsum_mem_empty]
  ring

theorem stretchCost_blocks {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K : ℝ) {W : ℝ} (hW : 0 ≤ W) (b : ℤ) (B : ℕ) :
    stretchCost X T K (b * W) (B * W) = ∑ i ∈ Finset.range B, stretchCost X T K (((b + i : ℤ) : ℝ) * W) W := by
  induction B with
  | zero => simp [stretchCost_zero]
  | succ B ih =>
    rw [Finset.sum_range_succ, ← ih, show ((B + 1 : ℕ) : ℝ) * W = B * W + W by push_cast; ring, ← stretchCost_add hs hy T K (b * W) (by positivity) hW]
    congr 2
    push_cast
    ring

/-- One block at a given place, the cheaper of the two kinds. -/
theorem exists_block_at {η x R T W : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hT : 10 ≤ T) (hW : 2 ≤ W) (hR : W + T + 10 ≤ R) (hx : Sm x R η)
    (hrim : ∀ c : ℝ, ∃ (U : Set ℝ²) (q : ℝ²), Blk x T η c W U q ∧ W * (C0 - q 1 + η) - √3 / 2 * U.ncard ≤ (cStar + 12 * η) * W) (c : ℝ) :
    ∃ (U : Set ℝ²) (q : ℝ²), Blk x T η c W U q ∧ W * (C0 - q 1 + η) - √3 / 2 * U.ncard ≤
      (cStar - sv (cStar - C0) (Int.fract (-(2 * (c + W / 2) * Real.sin x + 4 * η))) + 12 * η) * W := by
  by_cases h : cStar - C0 - Int.fract (-(2 * (c + W / 2) * Real.sin x + 4 * η)) / 2 ≤ 0
  · obtain ⟨U, q, h1, h2⟩ := hrim c
    refine ⟨U, q, h1, ?_⟩
    rw [sv, max_eq_left h, sub_zero]
    exact h2
  · obtain ⟨q, h1, h2⟩ := bare_block hη hη1 hT hW hR hx c
    refine ⟨∅, q, h1, ?_⟩
    rw [sv, max_eq_right (by linarith), Set.ncard_empty, Nat.cast_zero, mul_zero, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end Near30

open Near30

/-- **Lemma X4, with the full gain**: near 30°, but not at 30°, free walls cost at most `c_* - (c_* - C0)²`, up to `ε`. -/
theorem wallNear30 (hP : WallPacking) (hF : C0 ≤ cStar) : WallNear30 := by
  intro ε hε
  have hU := cStarUpper hP
  have hC0 : 0 ≤ C0 := by
    have : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    unfold C0
    linarith
  have ha0 : 0 ≤ cStar - C0 := by linarith
  have ha : cStar - C0 ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    unfold CStarUpper at hU
    unfold C0
    linarith
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 100 ∧ 69 * η ≤ ε :=
    ⟨min (1 / 100) (ε / 69), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 100) (ε / 69)]⟩
  obtain ⟨T, hT, hrim⟩ := rim_block hη hη1 (by linarith)
  obtain ⟨K, hKη⟩ : ∃ K : ℝ, K = 1 / η := ⟨_, rfl⟩
  have hKη1 : K * η = 1 := by
    rw [hKη]
    field_simp
  have hK : 1 ≤ K := by
    rw [hKη, le_div_iff₀ hη]
    linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨W, hWM, -, hrim⟩ := hrim (max 2 (2 * (T + K + 1) / η))
  have hW : 2 ≤ W := (le_max_left _ _).trans hWM
  have hW0 : 0 < W := by linarith
  have hWη : 2 * (T + K + 1) ≤ W * η := by
    have := (le_max_right _ _).trans hWM
    rwa [div_le_iff₀ hη] at this
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = W + 2 * (T + K) + 10 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by linarith
  refine ⟨η / (8 * R), by positivity, fun x hx0 hxR => ?_⟩
  have hx := sm_of (by linarith) hR1 hxR
  -- the blocks
  have hblk := fun β : ℤ => exists_block_at hη hη1 hT hW (by linarith) hx (hrim x R (by linarith) hx) (β * W)
  choose U q hB hcost using hblk
  have hwall := glue_wall hB hx hη hη1 hW (by linarith)
  set X := glue x W U q with hX
  have hone : ∀ β : ℤ, stretchCost X T K (β * W) W ≤
      (cStar - sv (cStar - C0) (Int.fract (-(W * Real.sin x + 4 * η) + -(2 * W * Real.sin x) * β)) + 14 * η) * W := by
    intro β
    have h1 := block_cost (hB β) hx hη hη1 (by linarith) (K := K) (by linarith) hW hK hwall.1 hwall.2.1 (X := X) (fun u hu => by
      have := (hB β).ucol u hu
      exact ⟨β, by linarith, by linarith, Or.inl hu⟩) (fun p hp h1 h2 h3 => ⟨β, h1, h2, Or.inr ⟨hp, h3⟩⟩)
    have h2 := hcost β
    rw [show -(2 * ((β : ℝ) * W + W / 2) * Real.sin x + 4 * η) = -(W * Real.sin x + 4 * η) + -(2 * W * Real.sin x) * β by ring] at h2
    have h3 : W / K = W * η := by
      rw [hKη]
      field_simp
    rw [h3] at h1
    linarith
  -- the step of the gap from block to block
  have hsin : Real.sin x ≠ 0 := by
    have h1 : |x| ≤ 1 := hxR.trans (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 := Real.pi_gt_three
    intro h0
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)] at h0
    rw [h0, abs_zero] at hx0
    exact lt_irrefl _ hx0
  have hθ0 : -(2 * W * Real.sin x) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by positivity) hsin)
  have hθ : |-(2 * W * Real.sin x)| ≤ η := by
    rw [abs_neg, abs_mul, abs_of_pos (show 0 < 2 * W by positivity)]
    have h1 := hx.sin
    have h2 := mul_le_mul_of_nonneg_left (show W ≤ R by linarith) (abs_nonneg (Real.sin x))
    linarith
  -- long stretches
  have hlong : ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ stretchCost X T K s N ≤ (cStar - (cStar - C0) ^ 2 + 15 * η) * N := by
    intro M
    obtain ⟨M', hM'⟩ := exists_nat_ge M
    obtain ⟨b, B, hB1, hB2⟩ := mean_saving ha0 ha hθ0 (lt_of_le_of_lt hθ (by linarith)) (-(W * Real.sin x + 4 * η)) M'
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have hMB : M ≤ B := hM'.trans (by exact_mod_cast hB1)
    refine ⟨b * W, B * W, hMB.trans (by nlinarith), ?_⟩
    rw [stretchCost_blocks hwall.1 hwall.2.1 T K hW0.le]
    calc _ ≤ ∑ i ∈ Finset.range B, (cStar + 14 * η -
            sv (cStar - C0) (Int.fract (-(W * Real.sin x + 4 * η) + -(2 * W * Real.sin x) * (b + i)))) * W := by
          refine Finset.sum_le_sum fun i _ => (hone (b + i)).trans (le_of_eq ?_)
          push_cast
          ring
      _ = (B * (cStar + 14 * η) - ∑ i ∈ Finset.range B, sv (cStar - C0) (Int.fract (-(W * Real.sin x + 4 * η) + -(2 * W * Real.sin x) * (b + i)))) * W := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (B * (cStar - (cStar - C0) ^ 2 + 15 * η)) * W := by
          refine mul_le_mul_of_nonneg_right ?_ hW0.le
          have h1 := mul_le_mul_of_nonneg_left hθ hB0
          linarith
      _ = _ := by ring
  have hc := costLE_of_stretches hwall (by linarith) le_rfl hK hlong
  have h1 : w (π / 6 + x) ≤ cStar - (cStar - C0) ^ 2 + 15 * η + 54 / K := csInf_le (hP.bddBelow _) ⟨0, X, hc⟩
  have h2 : 54 / K = 54 * η := by
    rw [hKη]
    field_simp
  linarith

/-- **`WallNear30Half`**, the statement the last step needs. -/
theorem wallNear30Half (hP : WallPacking) (hF : C0 ≤ cStar) : WallNear30Half := (wallNear30 hP hF).half

/-- The same from the floor of `c_*` as the skeleton has it. -/
theorem wallNear30_of_floor (hP : WallPacking) (hF : CStarFloor 0.2044) : WallNear30 := wallNear30 hP (C0_lt_cStar hF).le

end

end E99Hoop
