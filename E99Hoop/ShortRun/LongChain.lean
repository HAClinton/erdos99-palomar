module

public import E99Hoop.ShortRun.LongLevels
public import E99Hoop.ShortRun.LongHalf

@[expose] public section

/-!
# Case (T) of 6.7, part 4: the lattices along a chain of runs, and the sum of the costs (Lean push HRIM)

* `Lg.chain`: if all runs of the levels `0, …, q` that contain the leaf `j` are clean, with lattices of directions `Λ l k`, the direction at the leaf is within `η/n` of that at level `q`
  (one lattice fits two runs of consecutive levels, by (6.1) their directions differ by at most `η/(2·2^l n)`: a geometric sum);
* `Lg.cost_split`: the costs of some leaves, the rims of some runs of level `q` that contain none of these leaves, and the excess at larger depths add up to at most the cost of the run.

Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace ShortRun

namespace Lg

open Rim Price

noncomputable section

variable {A : Finset ℝ²}

/-- The lattice `(θ, p)` fits the run `(a, N)` at the depths from `ιN/32` to `4ιN`. -/
def WideFit (H : RimData A) (ι σ : ℝ) (a : ℤ) (N : ℕ) (θ : ℝ) (p : ℝ²) : Prop :=
  Fits (unitLattice θ p) (A : Set ℝ²) (H.band a N (ι / 32 * N) (4 * ι * N) ∩ H.ends a N) σ (σ * ι ^ 2 / 8 * (N : ℝ) ^ 2)

theorem WideFit.strip {H : RimData A} {ι σ : ℝ} {a : ℤ} {N : ℕ} {θ : ℝ} {p : ℝ²} (h : WideFit H ι σ a N θ p) (hι : 0 < ι) (hσ : 0 < σ) :
    H.FitsStrip ι σ a N θ p := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 : 0 ≤ ι * N := by positivity
  have h2 : 0 ≤ σ * ι ^ 2 * (N : ℝ) ^ 2 := by positivity
  exact Fits.mono h (Set.inter_subset_inter_left _ (band_sub H le_rfl le_rfl (by linarith) (by linarith))) le_rfl (by linarith)

/-- The lattice of a run fits the strip of each half. -/
theorem WideFit.strip_half {H : RimData A} {ι σ : ℝ} {a a' : ℤ} {N N' : ℕ} {θ : ℝ} {p : ℝ²} (h : WideFit H ι σ a N θ p) (hι : 0 < ι) (hσ : 0 < σ)
    (h1 : a ≤ a') (h2 : a' + N' ≤ a + N) (hN : N = 2 * N') (hD : (N : ℝ) ≤ H.D / 100) : H.FitsStrip ι σ a' N' θ p := by
  have hN0 : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
  have e : (N : ℝ) = 2 * N' := by exact_mod_cast hN
  have h3 : 0 ≤ ι * N' := by positivity
  have h4 : 0 ≤ σ * ι ^ 2 * (N' : ℝ) ^ 2 := by positivity
  refine fits_sub H h1 h2 hD ?_ ?_ le_rfl ?_ h
  · rw [e]; linarith
  · rw [e]; linarith
  · rw [e]; nlinarith

theorem node_step (a : ℤ) (n l k : ℕ) : node a n (l + 1) (k / 2) ≤ node a n l k ∧ node a n l k + (2 ^ l * n : ℕ) ≤ node a n (l + 1) (k / 2) + (2 ^ (l + 1) * n : ℕ) := by
  unfold node
  have h1 : k / 2 * (2 ^ (l + 1) * n) = k / 2 * 2 * (2 ^ l * n) := by rw [pow_succ]; ring
  have h2 : 2 ^ (l + 1) * n = 2 * (2 ^ l * n) := by rw [pow_succ]; ring
  have h3 : k / 2 * 2 ≤ k := Nat.div_mul_le_self k 2
  have h4 : k + 1 ≤ k / 2 * 2 + 2 := by omega
  have h5 := Nat.mul_le_mul_right (2 ^ l * n) h3
  have h6 := Nat.mul_le_mul_right (2 ^ l * n) h4
  rw [h1, h2]
  rw [add_mul, add_mul, one_mul] at h6
  have h5' : ((k / 2 * 2 * (2 ^ l * n) : ℕ) : ℤ) ≤ (k * (2 ^ l * n) : ℕ) := Nat.cast_le.2 h5
  have h6' : ((k * (2 ^ l * n) + 2 ^ l * n : ℕ) : ℤ) ≤ (k / 2 * 2 * (2 ^ l * n) + 2 * (2 ^ l * n) : ℕ) := Nat.cast_le.2 h6
  rw [Nat.cast_add, Nat.cast_add] at h6'
  constructor <;> linarith

theorem chain {H : RimData A} {ι σ η N₀ : ℝ} (hι : 0 < ι) (hσ : 0 < σ) (hη : 0 < η) (hU : Unique ι σ η N₀) {a : ℤ} {n q : ℕ} (hn : 1 ≤ n) (hN₀ : N₀ ≤ n)
    (hD : (2 ^ q * n : ℝ) ≤ H.D / 1000) {Λ : ℕ → ℕ → ℝ} {p : ℕ → ℕ → ℝ²} {j : ℕ}
    (hΛ : ∀ l ≤ q, WideFit H ι σ (node a n l (j / 2 ^ l)) (2 ^ l * n) (Λ l (j / 2 ^ l)) (p l (j / 2 ^ l))) :
    tiltDist (Λ q (j / 2 ^ q)) (Λ 0 (j / 2 ^ 0)) ≤ η / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 := H.D_ge
  have key : ∀ l ≤ q, tiltDist (Λ l (j / 2 ^ l)) (Λ 0 (j / 2 ^ 0)) ≤ η / n * (1 - 1 / 2 ^ l) := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      have h1 := ih (by omega)
      have hdiv : j / 2 ^ (l + 1) = j / 2 ^ l / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      have h2 := hΛ (l + 1) hl
      rw [hdiv] at h2 ⊢
      set k := j / 2 ^ l with hk
      have h3 := hΛ l (by omega)
      rw [← hk] at h3
      have hpow : ∀ m ≤ q, ((2 ^ m * n : ℕ) : ℝ) ≤ H.D / 1000 := by
        intro m hm
        have : (2 : ℝ) ^ m ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hm
        push_cast
        exact (mul_le_mul_of_nonneg_right this hn0.le).trans hD
      have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      have hN₀' : N₀ ≤ ((2 ^ l * n : ℕ) : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_right h2l hn0.le
        linarith
      obtain ⟨g1, g2⟩ := node_step a n l k
      have h4 := hU A H (node a n l k) (2 ^ l * n) hN₀' (hpow l (by omega)) _ _ _ _
        (h2.strip_half hι hσ g1 g2 (by rw [pow_succ]; ring) ((hpow _ hl).trans (by linarith))) (h3.strip hι hσ)
      have h5 := tiltDist_triangle (Λ (l + 1) (k / 2)) (Λ l k) (Λ 0 (j / 2 ^ 0))
      refine h5.trans ((add_le_add h4 h1).trans (le_of_eq ?_))
      push_cast
      rw [pow_succ]
      field_simp
      ring
  refine (key q le_rfl).trans ?_
  have h1 : (0 : ℝ) ≤ 1 / 2 ^ q := by positivity
  have h2 : 0 ≤ η / n := by positivity
  nlinarith

/-- Two runs of the grid, one after the other. -/
theorem grid_disj (H : RimData A) {a : ℤ} {N u v u' v' : ℕ} (hN : (N : ℝ) ≤ H.D / 100) (h : u + v ≤ u') (h' : u' + v' ≤ N) {lo hi lo' hi' : ℝ} {z : ℝ²} :
    (z ∈ H.band (a + (u : ℕ)) v lo hi → z ∉ H.band (a + (u' : ℕ)) v' lo' hi') ∧ (z ∈ H.band (a + (u' : ℕ)) v' lo' hi' → z ∉ H.band (a + (u : ℕ)) v lo hi) := by
  have h1 : z ∈ H.band (a + (u : ℕ)) v lo hi → z ∉ H.band (a + (u' : ℕ)) v' lo' hi' := by
    refine fun hz => band_disj H (b := a + N) (by omega) (by omega) ?_ hz
    push_cast
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    linarith
  exact ⟨h1, fun hz hz' => h1 hz' hz⟩

theorem cost_split (H : RimData A) {ι X Y : ℝ} {a : ℤ} {N K q n : ℕ} (hι : 0 < ι) (hN : (N : ℝ) ≤ H.D / 100) (hKn : K * 2 ^ q * n ≤ N) (W G : Finset ℕ)
    (hW : ∀ k ∈ W, k < K) (hG : ∀ j ∈ G, j < K * 2 ^ q ∧ j / 2 ^ q ∉ W) (hX1 : 3 * ι * n ≤ X) (hX2 : ι * (2 ^ q * n : ℕ) / 2 ≤ X) (hXY : X < Y) (hX3 : X ≤ 3 * ι * N) :
    ∑ j ∈ G, H.cost ι (node a n 0 j) n + ∑ k ∈ W, exIn H.tri (H.band (node a n q k) (2 ^ q * n) 0 (ι * (2 ^ q * n : ℕ) / 2)) +
      exIn H.tri (H.band a N Y (3 * ι * N)) ≤ H.cost ι a N := by
  classical
  have h0 : ∀ j, node a n 0 j = a + ((j * n : ℕ) : ℤ) := fun j => by rw [node, pow_zero, one_mul]
  have hq : ∀ k, node a n q k = a + ((k * (2 ^ q * n) : ℕ) : ℤ) := fun k => rfl
  have hend0 : ∀ j ∈ G, j * n + n ≤ N := fun j hj => by
    have h1 := Nat.mul_le_mul_right n (hG j hj).1
    rw [Nat.succ_mul] at h1
    omega
  have hendq : ∀ k ∈ W, k * (2 ^ q * n) + 2 ^ q * n ≤ N := fun k hk => by
    have h1 := Nat.mul_le_mul_right (2 ^ q * n) (hW k hk)
    rw [Nat.succ_mul, ← mul_assoc K] at h1
    omega
  -- leaves and runs of level q: disjoint intervals of sides
  have hint : ∀ j ∈ G, ∀ k ∈ W, j * n + n ≤ k * (2 ^ q * n) ∨ k * (2 ^ q * n) + 2 ^ q * n ≤ j * n := by
    intro j hj k hk
    have hne : j / 2 ^ q ≠ k := fun h => (hG j hj).2 (h ▸ hk)
    have hpos : 0 < 2 ^ q := by positivity
    rcases lt_or_gt_of_ne hne with h1 | h1
    · left
      have h2 : j + 1 ≤ k * 2 ^ q := (Nat.div_lt_iff_lt_mul hpos).1 h1
      have h3 := Nat.mul_le_mul_right n h2
      rw [add_mul, one_mul, mul_assoc] at h3
      exact h3
    · right
      have h2 : (k + 1) * 2 ^ q ≤ j := (Nat.le_div_iff_mul_le hpos).1 h1
      have h3 := Nat.mul_le_mul_right n h2
      rw [mul_assoc, add_mul, one_mul] at h3
      exact h3
  have hsum : ∑ j ∈ G, H.cost ι (node a n 0 j) n + ∑ k ∈ W, exIn H.tri (H.band (node a n q k) (2 ^ q * n) 0 (ι * (2 ^ q * n : ℕ) / 2)) ≤ exIn H.tri (H.band a N 0 X) := by
    have h1 := sum_exIn_le H (G.disjSum W)
      (Sum.elim (fun j => H.band (node a n 0 j) n 0 (3 * ι * n)) fun k => H.band (node a n q k) (2 ^ q * n) 0 (ι * (2 ^ q * n : ℕ) / 2)) (H.band a N 0 X) ?_ ?_
    · rw [Finset.sum_disjSum] at h1
      exact h1
    · rintro (j | k) hi
      · have hj := Finset.inl_mem_disjSum.1 hi
        have h2 := hend0 j hj
        exact band_sub H (by rw [h0]; omega) (by rw [h0]; omega) le_rfl hX1
      · have hk := Finset.inr_mem_disjSum.1 hi
        have h2 := hendq k hk
        exact band_sub H (by rw [hq]; omega) (by rw [hq]; omega) le_rfl hX2
    · rintro (j | k) hi (j' | k') hi' hne z hz
      · have hj := Finset.inl_mem_disjSum.1 hi
        have hj' := Finset.inl_mem_disjSum.1 hi'
        simp only [Sum.elim_inl, h0] at hz ⊢
        rcases lt_or_gt_of_ne (show j ≠ j' from fun h => hne (by rw [h])) with h2 | h2
        · have h3 := Nat.mul_le_mul_right n h2
          rw [Nat.succ_mul] at h3
          exact (grid_disj H hN h3 (hend0 j' hj')).1 hz
        · have h3 := Nat.mul_le_mul_right n h2
          rw [Nat.succ_mul] at h3
          exact (grid_disj H hN h3 (hend0 j hj)).2 hz
      · have hj := Finset.inl_mem_disjSum.1 hi
        have hk' := Finset.inr_mem_disjSum.1 hi'
        simp only [Sum.elim_inl, Sum.elim_inr, h0, hq] at hz ⊢
        rcases hint j hj k' hk' with h2 | h2
        · exact (grid_disj H hN h2 (hendq k' hk')).1 hz
        · exact (grid_disj H hN h2 (hend0 j hj)).2 hz
      · have hk := Finset.inr_mem_disjSum.1 hi
        have hj' := Finset.inl_mem_disjSum.1 hi'
        simp only [Sum.elim_inl, Sum.elim_inr, h0, hq] at hz ⊢
        rcases hint j' hj' k hk with h2 | h2
        · exact (grid_disj H hN h2 (hendq k hk)).2 hz
        · exact (grid_disj H hN h2 (hend0 j' hj')).1 hz
      · have hk := Finset.inr_mem_disjSum.1 hi
        have hk' := Finset.inr_mem_disjSum.1 hi'
        simp only [Sum.elim_inr, hq] at hz ⊢
        rcases lt_or_gt_of_ne (show k ≠ k' from fun h => hne (by rw [h])) with h2 | h2
        · have h3 := Nat.mul_le_mul_right (2 ^ q * n) h2
          rw [Nat.succ_mul] at h3
          exact (grid_disj H hN h3 (hendq k' hk')).1 hz
        · have h3 := Nat.mul_le_mul_right (2 ^ q * n) h2
          rw [Nat.succ_mul] at h3
          exact (grid_disj H hN h3 (hendq k hk)).2 hz
  have h2 : exIn H.tri (H.band a N 0 X) + exIn H.tri (H.band a N Y (3 * ι * N)) ≤ H.cost ι a N := by
    have hX0 : 0 ≤ X := le_trans (by positivity) hX1
    refine exIn_add_le H (fun z hz hz' => ?_) (band_sub H le_rfl le_rfl le_rfl hX3) (band_sub H le_rfl le_rfl (hX0.trans hXY.le) le_rfl)
    exact absurd (hz'.2.2.1.trans hz.2.2.2) (not_le.2 hXY)
  linarith

end

end Lg

end ShortRun

end E99Hoop
