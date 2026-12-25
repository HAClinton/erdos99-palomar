module

public import E99Hoop.ShortRun.LongBands

@[expose] public section

/-!
# Case (T) of 6.7, part 3: scales (Lean push HRIM)

* `Lg.levels_mult`: the depth bands `[c 2^l / 64, 6 c 2^l]` meet each depth at most 9 times, so their excess adds up to at most 9 times the whole (`Lg.levels_le`);
* `Lg.exists_scale`: a sum over many blocks of levels, one of which carries at most the share `1/S`; the block that starts at `m` has length `q m`, `q` any function;
* `Lg.bad_card`: the leaves `j < K 2^q` below an unclean run at some level `l ≤ q` are at most `∑ 2^l · (number of the unclean runs at level l)`; `Lg.bad_le`: so they have
  length at most (excess of the bands)/ϑ. No factor `q` enters.

This takes the place of the density points of the limit measure in (T3) of the text.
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

theorem levels_mult {c d : ℝ} (hc : 0 < c) (t : Finset ℕ) (h : ∀ l ∈ t, c * 2 ^ l / 64 ≤ d ∧ d ≤ 6 * (c * 2 ^ l)) : t.card ≤ 9 := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp
  set l₀ := t.min' hne with hl₀
  have h0 := (h l₀ (t.min'_mem hne)).2
  have hsub : t ⊆ Finset.Icc l₀ (l₀ + 8) := by
    intro l hl
    refine Finset.mem_Icc.2 ⟨t.min'_le l hl, ?_⟩
    by_contra hcon
    have h1 : l₀ + 9 ≤ l := by omega
    have h2 := (h l hl).1
    have h3 : (2 : ℝ) ^ (l₀ + 9) ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) h1
    rw [pow_add] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 : 0 < c * 2 ^ l₀ := by positivity
    norm_num at h4
    linarith
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  omega

/-- The band of level `l`: depths of the order of `c 2^l`. -/
def lev (H : RimData A) (a : ℤ) (N : ℕ) (c : ℝ) (l : ℕ) : Set ℝ² := H.band a N (c * 2 ^ l / 64) (6 * (c * 2 ^ l))

theorem levels_le (H : RimData A) (a : ℤ) (N : ℕ) {c X : ℝ} (hc : 0 < c) (s : Finset ℕ) (hs : ∀ l ∈ s, 6 * (c * 2 ^ l) ≤ X) :
    ∑ l ∈ s, exIn H.tri (lev H a N c l) ≤ 9 * exIn H.tri (H.band a N 0 X) := by
  have h := level_sum_le H s (lev H a N c) (H.band a N 0 X) 9 (fun l hl => band_sub H le_rfl le_rfl (by positivity) (hs l hl))
    fun z t _ hz => levels_mult hc (d := depth A z) t fun l hl => (hz l hl).2.2
  exact_mod_cast h

/-- The start of block `s`: blocks `[m, m + q m]`, one after the other. -/
def start (q : ℕ → ℕ) (m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | s + 1 => start q m₀ s + q (start q m₀ s) + 1

theorem start_mono (q : ℕ → ℕ) (m₀ : ℕ) : Monotone (start q m₀) := monotone_nat_of_le_succ fun s => by rw [start]; omega

/-- **One of `S` blocks of levels carries at most the share `1/S`.** -/
theorem exists_scale (q : ℕ → ℕ) (m₀ S : ℕ) (hS : 0 < S) {f : ℕ → ℝ} {B : ℝ} (hB : ∑ t ∈ Finset.Ico m₀ (start q m₀ S), f t ≤ B) :
    ∃ s < S, ∑ t ∈ Finset.Icc (start q m₀ s) (start q m₀ s + q (start q m₀ s)), f t ≤ B / S := by
  have hsum : ∀ S, ∑ s ∈ Finset.range S, ∑ t ∈ Finset.Icc (start q m₀ s) (start q m₀ s + q (start q m₀ s)), f t = ∑ t ∈ Finset.Ico m₀ (start q m₀ S), f t := by
    intro S
    induction S with
    | zero => simp [start]
    | succ S ih =>
      rw [Finset.sum_range_succ, ih, start]
      have h1 : Finset.Icc (start q m₀ S) (start q m₀ S + q (start q m₀ S)) = Finset.Ico (start q m₀ S) (start q m₀ S + q (start q m₀ S) + 1) := by
        ext t
        rw [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [h1]
      exact Finset.sum_Ico_consecutive f (start_mono q m₀ (Nat.zero_le S)) (by omega)
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.2 hS
  obtain ⟨s, hs, h⟩ := Finset.exists_le_of_sum_le (s := Finset.range S) (Finset.nonempty_range_iff.2 hS.ne')
    (f := fun s => ∑ t ∈ Finset.Icc (start q m₀ s) (start q m₀ s + q (start q m₀ s)), f t) (g := fun _ => B / S) (by
      rw [hsum S, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hS0.ne']
      exact hB)
  exact ⟨s, Finset.mem_range.1 hs, h⟩

open Classical in
theorem bad_card (K q : ℕ) (u : ℕ → ℕ → Prop) : ((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, u l (j / 2 ^ l)).card ≤
    ∑ l ∈ Finset.range (q + 1), 2 ^ l * ((Finset.range (K * 2 ^ (q - l))).filter fun k => u l k).card := by
  have h1 : ((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, u l (j / 2 ^ l)) ⊆
      (Finset.range (q + 1)).biUnion fun l => (Finset.range (K * 2 ^ q)).filter fun j => u l (j / 2 ^ l) := by
    intro j hj
    obtain ⟨h1, l, hl, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 (by omega), Finset.mem_filter.2 ⟨h1, h2⟩⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l hl => ?_))
  have hl : l ≤ q := by have := Finset.mem_range.1 hl; omega
  have hpos : 0 < 2 ^ l := by positivity
  have hpow : K * 2 ^ q = K * 2 ^ (q - l) * 2 ^ l := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hl]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun j => j / 2 ^ l) (fun j hj => ?_) _ fun k _ => ?_
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h3⟩
    rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]
    exact Finset.mem_range.1 h2
  · have h2 : ((Finset.range (K * 2 ^ q)).filter fun j => u l (j / 2 ^ l)).filter (fun j => j / 2 ^ l = k) ⊆ Finset.Ico (k * 2 ^ l) (k * 2 ^ l + 2 ^ l) := by
      intro j hj
      have h3 := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_Ico]
      have h4 := Nat.div_add_mod j (2 ^ l)
      have h5 := Nat.mod_lt j hpos
      rw [h3] at h4
      have h6 := Nat.zero_le (j % 2 ^ l)
      rw [mul_comm] at h4
      constructor <;> linarith
    refine (Finset.card_le_card h2).trans ?_
    rw [Nat.card_Ico]
    omega

/-- The run `k` of level `l`: `2^l n` sides from the side `a + k 2^l n` on. -/
def node (a : ℤ) (n l k : ℕ) : ℤ := a + (k * (2 ^ l * n) : ℕ)

open Classical in
/-- **The leaves under unclean runs are short.** `Cl l k`: the run `k` of level `l` is clean. -/
theorem bad_le (H : RimData A) (a : ℤ) (N K q n : ℕ) (hn : K * 2 ^ q * n ≤ N) (hN : (N : ℝ) ≤ H.D / 100) {ι ϑ : ℝ} (Cl : ℕ → ℕ → Prop)
    (hCl : ∀ l k, l ≤ q → k < K * 2 ^ (q - l) → ¬ Cl l k →
      ϑ * (2 ^ l * n) ≤ exIn H.tri (H.band (node a n l k) (2 ^ l * n) (ι * n * 2 ^ l / 64) (6 * (ι * n * 2 ^ l)))) (hϑ : 0 < ϑ) :
    ϑ * (n * ((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, ¬ Cl l (j / 2 ^ l)).card) ≤ ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * n) l) := by
  have h1 : ((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, ¬ Cl l (j / 2 ^ l)).card ≤
      ∑ l ∈ Finset.range (q + 1), 2 ^ l * ((Finset.range (K * 2 ^ (q - l))).filter fun k => ¬ Cl l k).card := by
    convert bad_card K q fun l k => ¬ Cl l k
  have h2 : ((((Finset.range (K * 2 ^ q)).filter fun j => ∃ l ≤ q, ¬ Cl l (j / 2 ^ l)).card : ℕ) : ℝ) ≤
      ∑ l ∈ Finset.range (q + 1), (2 : ℝ) ^ l * ((Finset.range (K * 2 ^ (q - l))).filter fun k => ¬ Cl l k).card := by
    exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)) hϑ.le
  refine h3.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl : l ≤ q := by have := Finset.mem_range.1 hl; omega
  set B := (Finset.range (K * 2 ^ (q - l))).filter fun k => ¬ Cl l k with hB
  have hend : ∀ k ∈ B, (k + 1) * (2 ^ l * n) ≤ N := by
    intro k hk
    have h4 : k + 1 ≤ K * 2 ^ (q - l) := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    have h5 : K * 2 ^ (q - l) * (2 ^ l * n) = K * 2 ^ q * n := by
      rw [← mul_assoc, mul_assoc K, ← pow_add, Nat.sub_add_cancel hl]
    exact (Nat.mul_le_mul_right _ h4).trans (h5.trans_le hn)
  have h4 : ∑ k ∈ B, exIn H.tri (H.band (node a n l k) (2 ^ l * n) (ι * n * 2 ^ l / 64) (6 * (ι * n * 2 ^ l))) ≤ exIn H.tri (lev H a N (ι * n) l) := by
    refine sum_exIn_le H B _ _ (fun k hk => ?_) fun k hk k' hk' hne z hz => ?_
    · refine band_sub H ?_ ?_ le_rfl le_rfl
      · unfold node; omega
      · have h5 := hend k hk
        rw [add_mul, one_mul] at h5
        unfold node
        have h6 : ((k * (2 ^ l * n) + 2 ^ l * n : ℕ) : ℤ) ≤ (N : ℕ) := Nat.cast_le.2 h5
        push_cast at h6 ⊢
        linarith
    · have hcase : ∀ i j, i ∈ B → j ∈ B → i < j → node a n l i + (2 ^ l * n : ℕ) ≤ node a n l j ∧ node a n l j + (2 ^ l * n : ℕ) ≤ a + N ∧ a ≤ node a n l i := by
        intro i j hi hj hij
        have h5 := hend j hj
        have h6 : (i + 1) * (2 ^ l * n) ≤ j * (2 ^ l * n) := Nat.mul_le_mul_right _ hij
        rw [add_mul, one_mul] at h5 h6
        unfold node
        have h7 : ((j * (2 ^ l * n) + 2 ^ l * n : ℕ) : ℤ) ≤ (N : ℕ) := Nat.cast_le.2 h5
        have h8 : ((i * (2 ^ l * n) + 2 ^ l * n : ℕ) : ℤ) ≤ (j * (2 ^ l * n) : ℕ) := Nat.cast_le.2 h6
        rw [Nat.cast_add] at h7 h8
        refine ⟨by linarith, by linarith, by have := Int.natCast_nonneg (i * (2 ^ l * n)); linarith⟩
      have hwide : ∀ x : ℤ, a ≤ x → ((a + N : ℤ) : ℝ) - x ≤ H.D / 100 := by
        intro x hx
        have : (a : ℝ) ≤ x := Int.cast_le.2 hx
        push_cast
        linarith
      rcases lt_or_gt_of_ne hne with h5 | h5
      · obtain ⟨g1, g2, g3⟩ := hcase k k' hk hk' h5
        exact band_disj H g1 g2 (hwide _ g3) hz
      · obtain ⟨g1, g2, g3⟩ := hcase k' k hk' hk h5
        exact fun hz' => band_disj H g1 g2 (hwide _ g3) hz' hz
  refine le_trans ?_ h4
  have h5 : ∑ _k ∈ B, ϑ * ((2 : ℝ) ^ l * n) ≤ ∑ k ∈ B, exIn H.tri (H.band (node a n l k) (2 ^ l * n) (ι * n * 2 ^ l / 64) (6 * (ι * n * 2 ^ l))) :=
    Finset.sum_le_sum fun k hk => hCl l k hl (Finset.mem_range.1 (Finset.mem_filter.1 hk).1) (Finset.mem_filter.1 hk).2
  refine le_trans (le_of_eq ?_) h5
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end

end Lg

end ShortRun

end E99Hoop
