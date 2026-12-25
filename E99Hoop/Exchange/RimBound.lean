module

public import E99Hoop.Exchange.Sum
public import E99Hoop.Exchange.Rates
public import E99Hoop.Exchange.RimCount

@[expose] public section

/-!
# The exchange: how many blocks of each kind (the end of 5.5; Lean push HEXCH)

`rim_bound`: the cost of the rim by cells of directions. The round of the directions of the sides is cut into `Q` cells; the cells in `U` may carry walls, those in `M`
don't, and every block in another cell belongs to a kept window (`In`). A cell holds at most `(R·2π/Q + o(R))/N + 1` blocks (`card_block_directions_le`).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Exchange

noncomputable section

/-- The cell of the block `j`. -/
def cellOf (α : ℤ → ℝ) (N Q j : ℕ) : ℕ := ⌊(bd α N j - α 0) / (2 * π / Q)⌋₊

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α φ : ℤ → ℝ} {N Q : ℕ}

theorem cellOf_spec (hα : IsAngles k v α) (hQ : 0 < Q) {j : ℕ} (hj : j < k / N) : cellOf α N Q j < Q ∧
    α 0 + cellOf α N Q j * (2 * π / Q) ≤ bd α N j ∧ bd α N j < α 0 + (cellOf α N Q j + 1) * (2 * π / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL : 0 < 2 * π / Q := by have := Real.pi_pos; positivity
  obtain ⟨h1, h2⟩ := bd_mem_round hα hj
  have h0 : 0 ≤ (bd α N j - α 0) / (2 * π / Q) := div_nonneg (by linarith) hL.le
  refine ⟨?_, ?_, ?_⟩
  · rw [cellOf, Nat.floor_lt h0, div_lt_iff₀ hL, mul_div_cancel₀ _ hQ'.ne']
    linarith
  · have := (le_div_iff₀ hL).1 (Nat.floor_le h0)
    rw [cellOf]
    linarith
  · have := (div_lt_iff₀ hL).1 (Nat.lt_floor_add_one ((bd α N j - α 0) / (2 * π / Q)))
    rw [cellOf]
    linarith

/-- What `TiltRates4` gives for one lattice direction `θ`: the cell `q` of directions, if `g q`, has pieces of wall at the rate `c q`. -/
def CellWalls (a θ : ℝ) (N Q : ℕ) (B η : ℝ) (c : ℕ → ℝ) (g : ℕ → Prop) : Prop :=
  ∀ q < Q, g q → ∀ x : ℝ, a + q * (2 * π / Q) ≤ x → x ≤ a + (q + 1) * (2 * π / Q) → ∀ (o : ℝ²) (P : Set ℝ²), Tile (θ - (x + π)) P →
    ∃ V : Finset ℝ², InBox N B V ∧ volume.real (blockBad (θ - (x + π)) o P N B η V) ≤ √3 / 2 * (V.card : ℝ) + N * (c q - √3 / 4)

/-- The most blocks a cell can hold. -/
def perCell (D : ℝ) (N Q : ℕ) : ℝ := (D / 2 * (2 * π / Q) + 10 * (D / √√D)) / N + 1

/-- **The cost of the rim by cells of directions.** -/
theorem rim_bound {n : ℕ} {o : ℝ²} {B η β θ : ℝ} (h : Hoop A k v) (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset ℝ²)} (h𝒯 : IsDelaunay A 𝒯)
    (hα : IsAngles k v α) (hφ : IsPolar A v α o φ) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) {P : Set ℝ²} (hP : Tile θ P) (o₀ : ℝ²)
    (hN : 4 ≤ N) (hB0 : 0 ≤ B) (hη0 : 0 < η) (hη : η ≤ 1 / 8) (hβ : 0 < β) (hB : Blocks A v α N B η β) (hQ : 0 < Q)
    {c : ℕ → ℝ} {g : ℕ → Prop} (hc : ∀ q, 0 ≤ c q ∧ c q ≤ 9) (hc9 : ∀ q < Q, ¬ g q → c q = 9) (hw : CellWalls (α 0) θ N Q B η c g)
    {U M In : Finset ℕ} (hIn : ∀ j < k / N, j ∈ In ∨ cellOf α N Q j ∈ U ∨ cellOf α N Q j ∈ M)
    {K : Finset ℝ²} (hKs : Sep (K : Set ℝ²)) (hKi : ∀ p ∈ K, p ∈ interior (convexHull ℝ (A : Set ℝ²)))
    (hKw : ∀ j < k / N, cellOf α N Q j ∈ U → ∀ p, 1 ≤ bf v α N η j p 0 → bf v α N η j p 0 ≤ N - 1 → -B ≤ bf v α N η j p 1 → bf v α N η j p 1 ≤ 0 →
      ∀ q ∈ K, 1 ≤ dist p q) {Kb : Set ℝ²} (hKb : volume Kb ≠ ⊤)
    (hK1 : ∀ z ∈ convexHull ℝ (A : Set ℝ²), ∀ x ∈ unitLattice θ o₀, z - x ∈ P → (∃ p ∈ K, dist x p < 1) → z ∈ Kb)
    (hK2 : ∀ z ∈ convexHull ℝ (A : Set ℝ²), ∀ x ∈ unitLattice θ o₀, z - x ∈ P → x ∉ interior (convexHull ℝ (A : Set ℝ²)) → ∀ j ∈ In, j < k / N →
      dist z (bv v N j) ≤ N + 8 → z ∈ Kb) :
    Ex 𝒯 ≤ N * perCell (Metric.diam (A : Set ℝ²)) N Q * (∑ q ∈ U, c q + 9 * M.card) + 5 * (N + 8) ^ 2 * (2 * π / β + 1) +
      (volume.real Kb - √3 / 2 * K.card + √3 / 4 * (N * In.card)) + 1 := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set m := perCell (Metric.diam (A : Set ℝ²)) N Q with hm
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL : 0 < 2 * π / Q := by positivity
  -- the blocks of a cell
  set J := Finset.range (k / N) with hJ
  have hcount : ∀ q, q < Q → ((J.filter fun j => cellOf α N Q j = q).card : ℝ) ≤ m := by
    intro q hq
    have h1 := card_block_directions_le h hα hφ hD (N := N) (by omega) (a := α 0 + q * (2 * π / Q)) (b := α 0 + (q + 1) * (2 * π / Q))
      (by nlinarith) (by
        have : 2 * π / Q ≤ 2 * π := div_le_self (by positivity) (by exact_mod_cast hQ)
        nlinarith)
    have h2 : α 0 + (q + 1) * (2 * π / Q) - (α 0 + q * (2 * π / Q)) = 2 * π / Q := by ring
    rw [h2] at h1
    refine le_trans ?_ h1
    refine Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)
    · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      obtain ⟨-, h3, h4⟩ := cellOf_spec hα hQ (Finset.mem_range.1 hj1)
      rw [hj2] at h3 h4
      exact Finset.mem_filter.2 ⟨hj1, h3, h4⟩
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans (hcount 0 hQ)
  -- the good blocks and their walls
  set G := J.filter fun j => (Flat α N β j ∧ j ∉ In) ∧ cellOf α N Q j ∈ U ∧ g (cellOf α N Q j) with hG
  have mG : ∀ {j}, j ∈ G → j < k / N ∧ (Flat α N β j ∧ j ∉ In) ∧ cellOf α N Q j ∈ U ∧ g (cellOf α N Q j) := fun hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    exact ⟨Finset.mem_range.1 h1, h2⟩
  have hV : ∀ j, ∃ V : Finset ℝ², j ∈ G → InBox N B V ∧
      volume.real (jBad v α N B η θ o₀ P V j) ≤ √3 / 2 * (V.card : ℝ) + N * (c (cellOf α N Q j) - √3 / 4) := by
    intro j
    by_cases hj : j ∈ G
    · obtain ⟨h1, -, -, h4⟩ := mG hj
      obtain ⟨h5, h6, h7⟩ := cellOf_spec hα hQ h1
      have ht : Tile (θ - (bd α N j + π)) (rot (-(bd α N j + π)) '' P) := by
        rw [sub_eq_add_neg]
        exact hP.rot _
      obtain ⟨V, h8, h9⟩ := hw _ h5 h4 _ h6 h7.le (bf v α N η j o₀) _ ht
      exact ⟨V, fun _ => ⟨h8, h9⟩⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose V hV using hV
  set Ba := J.filter fun j => (cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)) ∨ cellOf α N Q j ∈ M with hBa
  set St := J.filter fun j => ¬ Flat α N β j with hSt
  have hStc : (St.card : ℝ) ≤ 2 * π / β := card_not_flat_le hα N hβ
  have hmain := rim_sum h hA h𝒯 hP o₀ hN hB0 hη0 hη hB (G := G) (V := V) (fun j hj => ⟨(mG hj).1, (mG hj).2.1.1⟩) (fun j hj => (hV j hj).1)
    (r := fun j => c (cellOf α N Q j)) (fun j hj => (hV j hj).2) (Ba := Ba) (St := St) (In := In)
    (fun j hj => by
      have hjJ : j ∈ J := Finset.mem_range.2 hj
      by_cases h1 : j ∈ In
      · exact Or.inr (Or.inr (Or.inr h1))
      by_cases h2 : Flat α N β j
      · rcases hIn j hj with h3 | h3 | h3
        · exact absurd h3 h1
        · by_cases h4 : g (cellOf α N Q j)
          · exact Or.inl (Finset.mem_filter.2 ⟨hjJ, ⟨h2, h1⟩, h3, h4⟩)
          · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hjJ, Or.inl ⟨h3, h4⟩⟩))
        · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hjJ, Or.inr h3⟩))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.2 ⟨hjJ, h2⟩))))
    (fun j hj h2 => Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h2⟩)) hKs hKi
    (fun p hp q hq => by
      obtain ⟨j, hj, q', hq', rfl⟩ := mem_walls.1 hq
      obtain ⟨h1, -, h3, -⟩ := mG hj
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (hV j hj).1.2 q' hq'
      rw [dist_comm]
      exact hKw j h1 h3 _ (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) p hp) hKb hK1
    (fun z hz x hx hzx hxi j hj _ hjk hd => hK2 z hz x hx hzx hxi j hj hjk hd)
  -- the sums over the cells
  have s1 : ∑ j ∈ G, (N : ℝ) * c (cellOf α N Q j) + 9 * N * Ba.card ≤ N * m * (∑ q ∈ U, c q + 9 * M.card) := by
    have e1 : ∑ j ∈ G, (N : ℝ) * c (cellOf α N Q j) + 9 * N * Ba.card ≤
        ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ U), (N : ℝ) * c (cellOf α N Q j) + 9 * N * (J.filter fun j => cellOf α N Q j ∈ M).card := by
      have b1 : Ba ⊆ (J.filter fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)) ∪ J.filter fun j => cellOf α N Q j ∈ M := by
        intro j hj
        obtain ⟨h1, h2 | h2⟩ := Finset.mem_filter.1 hj
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2⟩)
      have b2 : (Ba.card : ℝ) ≤ (J.filter fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)).card + (J.filter fun j => cellOf α N Q j ∈ M).card := by
        exact_mod_cast (Finset.card_le_card b1).trans (Finset.card_union_le _ _)
      have b3 : ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)), (N : ℝ) * c (cellOf α N Q j) =
          9 * N * (J.filter fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)).card := by
        rw [Finset.sum_congr rfl (g := fun _ => (N : ℝ) * 9) fun j hj => ?_, Finset.sum_const, nsmul_eq_mul]
        · ring
        · obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hj
          rw [hc9 _ (cellOf_spec hα hQ (Finset.mem_range.1 h1)).1 h3]
      have b4 : Disjoint G (J.filter fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.1 h2).2.2 (mG h1).2.2.2
      have b5 : ∑ j ∈ G, (N : ℝ) * c (cellOf α N Q j) + ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)), (N : ℝ) * c (cellOf α N Q j) ≤
          ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ U), (N : ℝ) * c (cellOf α N Q j) := by
        rw [← Finset.sum_union b4]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => mul_nonneg hN0.le (hc _).1
        rcases Finset.mem_union.1 hj with h1 | h1
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (mG h1).1, (mG h1).2.2.1⟩
        · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h1).2.1⟩
      have b6 := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ 9 * N by positivity)
      rw [mul_add] at b6
      linarith
    have cell : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ q, 0 ≤ f q) → ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ S), f (cellOf α N Q j) ≤ m * ∑ q ∈ S, f q := by
      intro S f hf
      rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := fun j => cellOf α N Q j) (fun j hj => (Finset.mem_filter.1 hj).2), Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => f q) fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hf q)
      by_cases hq : q < Q
      · refine le_trans ?_ (hcount q hq)
        refine Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩
      · rw [Finset.card_eq_zero.2, Nat.cast_zero]
        · exact hm0
        · refine Finset.eq_empty_of_forall_notMem fun j hj => hq ?_
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
          rw [← h2]
          exact (cellOf_spec hα hQ (Finset.mem_range.1 (Finset.mem_filter.1 h1).1)).1
    have e2 := cell U (fun q => N * c q) fun q => mul_nonneg hN0.le (hc q).1
    have e3 := cell M (fun _ => 1) fun _ => zero_le_one
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at e3
    have e5 : m * ∑ q ∈ U, (N : ℝ) * c q = N * m * ∑ q ∈ U, c q := by
      rw [← Finset.mul_sum]
      ring
    rw [e5] at e2
    have e4 := mul_le_mul_of_nonneg_left e3 (show (0 : ℝ) ≤ 9 * N by positivity)
    refine e1.trans ((add_le_add e2 e4).trans (le_of_eq (by ring)))
  have s2 : 5 * ((N : ℝ) + 8) ^ 2 * (St.card + 1) ≤ 5 * (N + 8) ^ 2 * (2 * π / β + 1) := by gcongr
  linarith

end

end E99Hoop.Exchange
