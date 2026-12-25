module

public import E99Hoop.Wall.Statements

@[expose] public section

/-!
# Small tools for `Repeat.lean` and `Measurable.lean`: how many points a 1-separated set has in a rectangle

`Rep.card_le`: at most `4(A + 1)(B + 1)` in a rectangle `A × B` (a grid of side 1/2). `Rep.rampSum X T K s N` is the ramp sum of `stretchCost`; `Rep.rampSum_le` bounds
it from above, `Rep.le_stretchCost` gives the lower bound of `stretchCost`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

namespace Rep

/-- **A 1-separated set has at most `4(A + 1)(B + 1)` points in a rectangle `A × B`.** -/
theorem card_le {F : Finset ℝ²} (hF : Sep (F : Set ℝ²)) {a b A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ p ∈ F, a ≤ p 0 ∧ p 0 ≤ a + A ∧ b ≤ p 1 ∧ p 1 ≤ b + B) : (F.card : ℝ) ≤ 4 * (A + 1) * (B + 1) := by
  set f : ℝ² → ℕ × ℕ := fun p => (⌊2 * (p 0 - a)⌋₊, ⌊2 * (p 1 - b)⌋₊) with hf
  have hinj : Set.InjOn f (F : Set ℝ²) := by
    intro p hp q hq hpq
    obtain ⟨p1, -, p3, -⟩ := h p hp
    obtain ⟨q1, -, q3, -⟩ := h q hq
    have e1 : ⌊2 * (p 0 - a)⌋₊ = ⌊2 * (q 0 - a)⌋₊ := congrArg Prod.fst hpq
    have e2 : ⌊2 * (p 1 - b)⌋₊ = ⌊2 * (q 1 - b)⌋₊ := congrArg Prod.snd hpq
    refine hF.eq_of_dist_lt hp hq ?_
    have a1 := Nat.floor_le (show 0 ≤ 2 * (p 0 - a) by linarith)
    have a2 := Nat.lt_floor_add_one (2 * (p 0 - a))
    have a3 := Nat.floor_le (show 0 ≤ 2 * (q 0 - a) by linarith)
    have a4 := Nat.lt_floor_add_one (2 * (q 0 - a))
    have b1 := Nat.floor_le (show 0 ≤ 2 * (p 1 - b) by linarith)
    have b2 := Nat.lt_floor_add_one (2 * (p 1 - b))
    have b3 := Nat.floor_le (show 0 ≤ 2 * (q 1 - b) by linarith)
    have b4 := Nat.lt_floor_add_one (2 * (q 1 - b))
    rw [← e1] at a3 a4
    rw [← e2] at b3 b4
    have h1 : dist p q ^ 2 < 1 ^ 2 := by
      rw [dist_sq_eq]
      have c1 : (p 0 - q 0) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have c2 : (p 1 - q 1) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h1
  have hmap : ∀ p ∈ F, f p ∈ Finset.range (⌊2 * A⌋₊ + 1) ×ˢ Finset.range (⌊2 * B⌋₊ + 1) := by
    intro p hp
    obtain ⟨p1, p2, p3, p4⟩ := h p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith)), Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))⟩
  have h1 := Finset.card_le_card_of_injOn f hmap hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h1
  have h2 : (F.card : ℝ) ≤ ((⌊2 * A⌋₊ : ℝ) + 1) * ((⌊2 * B⌋₊ : ℝ) + 1) := by exact_mod_cast h1
  have h3 := Nat.floor_le (show 0 ≤ 2 * A by linarith)
  have h4 := Nat.floor_le (show 0 ≤ 2 * B by linarith)
  have h5 : ((⌊2 * A⌋₊ : ℝ) + 1) * ((⌊2 * B⌋₊ : ℝ) + 1) ≤ (2 * A + 1) * (2 * B + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  nlinarith [mul_nonneg hA hB]

/-- The ramp sum in `stretchCost`. -/
def rampSum (X : Set ℝ²) (T K s N : ℝ) : ℝ := ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1)

theorem stretchCost_eq (X : Set ℝ²) (T K s N : ℝ) : stretchCost X T K s N = N * (√3 / 4 + T + K / 2) - √3 / 2 * rampSum X T K s N := rfl

/-- The points of a stretch down to a depth, as a finite set. -/
def pts (X : Set ℝ²) (s N D : ℝ) : Finset ℝ² := by
  classical exact if h : (strip X s N D).Finite then h.toFinset else ∅

theorem mem_pts {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {s N D : ℝ} {p : ℝ²} :
    p ∈ pts X s N D ↔ p ∈ X ∧ s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 := by
  rw [pts, dif_pos (strip_finite hs hy s N D), Set.Finite.mem_toFinset]
  rfl

theorem rampSum_eq {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K s N : ℝ) :
    rampSum X T K s N = ∑ p ∈ pts X s N (T + K), ramp T K (-p 1) := by
  rw [rampSum, finsum_mem_eq_finite_toFinset_sum _ (strip_finite hs hy s N (T + K)), pts, dif_pos (strip_finite hs hy s N (T + K))]

theorem card_pts_le {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {s N D : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D) :
    ((pts X s N D).card : ℝ) ≤ 4 * (N + 1) * (D + 1) := by
  refine card_le (a := s) (b := -D) (hs.mono fun p hp => ((mem_pts hs hy).1 hp).1) hN hD fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := (mem_pts hs hy).1 hp
  exact ⟨h2, h3.le, h4, by linarith [hy p h1]⟩

theorem rampSum_nonneg {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K s N : ℝ) : 0 ≤ rampSum X T K s N := by
  rw [rampSum_eq hs hy]
  exact Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _

theorem sum_ramp_le_card (F : Finset ℝ²) (T K : ℝ) : ∑ p ∈ F, ramp T K (-p 1) ≤ F.card :=
  (Finset.sum_le_card_nsmul F _ 1 fun p _ => ramp_le_one _ _ _).trans (by simp)

theorem rampSum_le {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K s N : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ T + K) :
    rampSum X T K s N ≤ 4 * (N + 1) * (T + K + 1) := by
  rw [rampSum_eq hs hy]
  exact (sum_ramp_le_card _ _ _).trans (card_pts_le hs hy hN hD)

theorem sqrt3_le : √3 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- **A stretch costs at least `-4(N + 1)(T + K + 1)`.** (Crude; no packing.) -/
theorem le_stretchCost {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K s N : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    -(4 * (N + 1) * (T + K + 1)) ≤ stretchCost X T K s N := by
  rw [stretchCost_eq]
  have h1 := rampSum_le (s := s) hs hy hN (add_nonneg hT hK)
  have h2 := rampSum_nonneg hs hy T K s N
  have h3 := sqrt3_le
  have h4 : 0 ≤ N * (√3 / 4 + T + K / 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 h2]

/-- More points in a stretch, a smaller cost. -/
theorem stretchCost_anti {X Y : Set ℝ²} (hs : Sep Y) (hy : ∀ p ∈ Y, p 1 ≤ 0) (hXY : X ⊆ Y) (T K s N : ℝ) :
    stretchCost Y T K s N ≤ stretchCost X T K s N := by
  rw [stretchCost_eq, stretchCost_eq, rampSum_eq hs hy, rampSum_eq (hs.mono hXY) fun p hp => hy p (hXY hp)]
  have h1 : ∑ p ∈ pts X s N (T + K), ramp T K (-p 1) ≤ ∑ p ∈ pts Y s N (T + K), ramp T K (-p 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ramp_nonneg _ _ _
    obtain ⟨h1, h2⟩ := (mem_pts (hs.mono hXY) fun p hp => hy p (hXY hp)).1 hp
    exact (mem_pts hs hy).2 ⟨hXY h1, h2⟩
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ √3 / 2 by positivity)
  linarith

/-- The ramp falls by at most `u / K` when the depth grows by at most `u`. -/
theorem ramp_ge_sub {T K d d' u : ℝ} (hK : 0 < K) (hu : 0 ≤ u) (h : d' ≤ d + u) : ramp T K d - u / K ≤ ramp T K d' := by
  have h0 : 0 ≤ u / K := by positivity
  have h1 : (T + K - d) / K - u / K ≤ (T + K - d') / K := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hK.le
  unfold ramp
  rcases le_total (min 1 ((T + K - d) / K)) 0 with h2 | h2
  · rw [max_eq_left h2]
    linarith [le_max_left 0 (min 1 ((T + K - d') / K))]
  · rw [max_eq_right h2]
    refine le_trans (le_min ?_ ?_) (le_max_right _ _)
    · linarith [min_le_left 1 ((T + K - d) / K)]
    · linarith [min_le_right 1 ((T + K - d) / K)]

end Rep

end

end E99Hoop
