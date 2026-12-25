module

public import E99Hoop.Rim.StripGeom
public import E99Hoop.Lattice.Main
public import E99Hoop.Price.CollarGrid

@[expose] public section

/-!
# (6.1), part 2: one lattice for a strip (Lean push HFLAT, helper D)

`stripLattice : StripLattice`, the first claim of (6.1) of the text for the strip of depths `[lo N, hi N]` of a run of `N` sides.

Proof. The disks of radius `κN` round a grid of points `W i s` lie in the hull and, with the triangles that meet them, in the wider strip whose excess is at most `ϑN`. The
grid has `K²` points with `K` independent of the hoop, and neighbours are at distance at most `κN/2`, so Corollary D3′ (`oneLatticeChain`, push HD2) gives one lattice for all of them.
A point of the strip that no disk covers is under a corner at most `κ'N` sides away from one of the two ends of the run; there are at most `εN²/2` such points and sites.

* `chain_enum`: a grid with small steps, enumerated row by row, is a chain; `fits_add`: a fit on a larger set, when few separated points are in the difference;
* `mem_band_W`, `cleanOn_W`, `exMeet_W`: the disk round `W i s` in the column of the run.

Used: `oneLatticeChain` (push HD2), `Price.Col.exists_round` (push HPRICE), `Rim/StripGeom.lean`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

namespace St

noncomputable section

/- ### Two general tools -/

/-- A grid with steps at most `r`, enumerated row by row: every point after the first is at distance at most `r` from an earlier one. -/
theorem chain_enum {y : ℕ → ℕ → ℝ²} {K : ℕ} (hK : 0 < K) {r : ℝ} (h1 : ∀ n m, n + 1 < K → m < K → dist (y n m) (y (n + 1) m) ≤ r)
    (h2 : ∀ n m, n < K → m + 1 < K → dist (y n m) (y n (m + 1)) ≤ r) {j : ℕ} (hj : j < K * K) (hj0 : 0 < j) :
    ∃ i < j, dist (y (i / K) (i % K)) (y (j / K) (j % K)) ≤ r := by
  have g1 : j / K < K := Nat.div_lt_of_lt_mul hj
  have g2 : j % K < K := Nat.mod_lt _ hK
  by_cases h : j % K = 0
  · have h3 : K ≤ j := Nat.le_of_dvd hj0 (Nat.dvd_of_mod_eq_zero h)
    have h4 : j / K = (j - K) / K + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel h3, Nat.add_div_right _ hK]
    have h5 : j % K = (j - K) % K := by
      conv_lhs => rw [← Nat.sub_add_cancel h3, Nat.add_mod_right]
    refine ⟨j - K, by omega, ?_⟩
    rw [h4] at g1
    rw [h4, h5]
    exact h1 _ _ g1 (Nat.mod_lt _ hK)
  · have h6 : j - 1 = j % K - 1 + K * (j / K) := by
      have := Nat.div_add_mod j K
      omega
    have h3 : (j - 1) / K = j / K := by
      rw [h6, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt (by omega), zero_add]
    have h4 : (j - 1) % K = j % K - 1 := by
      conv_lhs => rw [h6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    refine ⟨j - 1, by omega, ?_⟩
    rw [h3, h4]
    have h5 := h2 (j / K) (j % K - 1) g1 (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h5

/-- A fit on `V` is a fit on `U`, when every finite separated subset of `U \ V` has at most `m'` points. -/
theorem fits_add {L Y U V : Set ℝ²} {σ m m' : ℝ} (h : Fits L Y V σ m) (hL : Sep L) (hY : Sep Y) (hU : Bornology.IsBounded U)
    (hc : ∀ F : Finset ℝ², Sep (F : Set ℝ²) → (∀ p ∈ F, p ∈ U ∧ p ∉ V) → (F.card : ℝ) ≤ m') : Fits L Y U σ (m + m') := by
  classical
  have key : ∀ X : Set ℝ², Sep X → ∃ F : Finset ℝ², (F.card : ℝ) ≤ m' ∧ ∀ p ∈ X, p ∈ U → p ∉ F → p ∈ V := by
    intro X hX
    refine ⟨(hX.finite_inter hU).toFinset.filter fun p => p ∉ V, hc _ (hX.mono fun p hp => ?_) fun p hp => ?_, fun p h1 h2 h3 => ?_⟩
    · exact ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1).1
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact ⟨((Set.Finite.mem_toFinset _).1 h1).2, h2⟩
    · by_contra h4
      exact h3 (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩, h4⟩)
  obtain ⟨B, B', b1, b2, b3, b4⟩ := h
  obtain ⟨F, f1, f2⟩ := key Y hY
  obtain ⟨F', f3, f4⟩ := key L hL
  have hu : ∀ S T : Finset ℝ², ((S ∪ T).card : ℝ) ≤ S.card + T.card := fun S T => by exact_mod_cast Finset.card_union_le S T
  refine ⟨B ∪ F, B' ∪ F', (hu _ _).trans (add_le_add b1 f1), (hu _ _).trans (add_le_add b2 f3), fun p hp hpB => ?_, fun p hp hpB => ?_⟩
  · rw [Finset.mem_union, not_or] at hpB
    exact b3 p ⟨hp.1, f2 p hp.1 hp.2 hpB.2⟩ hpB.1
  · rw [Finset.mem_union, not_or] at hpB
    exact b4 p ⟨hp.1, f4 p hp.1 hp.2 hpB.2⟩ hpB.1

/- ### The disk round `W i s` in the column -/

variable {A : Finset ℝ²} (H : RimData A)

theorem mem_band_W {a i : ℤ} {N : ℕ} (hN : (N : ℝ) ≤ H.D / 100) {s r l h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ H.D / 40) (hr : 0 ≤ r) (h1 : 4 * r < (i : ℝ) - a)
    (h2 : 4 * r < (a : ℝ) + N - i) (hl : l ≤ 4 / 5 * s - r) (hh : s + r ≤ h) {z : ℝ²} (hz : z ∈ hull A) (hd : dist z (W H i s) ≤ r) :
    z ∈ H.band a N l h := by
  have hD := D_pos H
  obtain ⟨h3, h4⟩ := depth_W H i hs (by linarith [radius_lo H i])
  have h5 := depth_lip (A := A) z (W H i s)
  have h6 := depth_lip (A := A) (W H i s) z
  rw [dist_comm] at h6
  exact ⟨hz, mem_sector_W H hN hs' hr h1 h2 hd, by linarith, by linarith⟩

theorem cleanOn_W (i : ℤ) {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ H.D / 40) (hr : r ≤ 4 / 5 * s) : CleanOn H.tri (Metric.closedBall (W H i s) r) := by
  have hD := D_pos H
  refine ⟨fun T hT _ => H.adm T hT, ?_⟩
  rw [H.del.cover]
  exact (Metric.closedBall_subset_closedBall hr).trans (ball_W H i hs (by linarith [radius_lo H i]))

theorem exMeet_W {a i : ℤ} {N : ℕ} (hN : (N : ℝ) ≤ H.D / 100) {s r l h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ H.D / 40) (hr : 0 ≤ r)
    (h1 : 4 * (r + 2) < (i : ℝ) - a) (h2 : 4 * (r + 2) < (a : ℝ) + N - i) (hl : l ≤ 4 / 5 * s - (r + 2)) (hh : s + (r + 2) ≤ h) :
    exMeet H.tri (Metric.closedBall (W H i s) r) ≤ exIn H.tri (H.band a N l h) := by
  classical
  unfold exMeet exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) (fun T hT _ => (H.adm T (Finset.mem_filter.1 hT).1).exF_nonneg)
  rw [Finset.mem_filter] at hT ⊢
  obtain ⟨hT, w, hw, hwr⟩ := hT
  have h3 := H.del.triple T hT
  have h4 := Price.centroid_mem_hull h3.2.1
  refine ⟨hT, mem_band_W H hN hs hs' (by linarith) h1 h2 hl hh (convexHull_mono (Finset.coe_subset.2 h3.1) h4) ?_⟩
  have h5 := (H.adm T hT).dist_le_two_of_mem h4 hw
  have h6 := Metric.mem_closedBall.1 hwr
  linarith [dist_triangle (centroid T) w (W H i s)]

/-- **A point of a strip**: it is within 5 of a `W i u` with `u` between the depths of the strip, up to 10 and 30 per cent. -/
theorem exists_W_strip {a : ℤ} {N : ℕ} {l h : ℝ} (hl : 50 ≤ l) (hh : 125 ≤ h) {z : ℝ²} (hz : z ∈ H.band a N l h) :
    ∃ i, a ≤ i ∧ i < a + N ∧ ∃ u : ℝ, 9 / 10 * l ≤ u ∧ u ≤ 13 / 10 * h ∧ dist z (W H i u) ≤ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨i, hi1, hi2, u, hu0, hu1, hd⟩ := exists_W H h1 h2
  obtain ⟨h5, h6⟩ := depth_W H i hu0 hu1
  have h7 := depth_lip (A := A) z (W H i u)
  have h8 := depth_lip (A := A) (W H i u) z
  rw [dist_comm] at h8
  exact ⟨i, hi1, hi2, u, by linarith, by linarith, hd⟩

/-- **What the disks don't cover**: a separated set near the two end radii. -/
theorem card_rest {a : ℤ} {N : ℕ} {F : Finset ℝ²} (hF : Sep (F : Set ℝ²)) {m U : ℝ} (hm : 11 ≤ m) (hU : 0 ≤ U) (hU' : U ≤ H.D / 40)
    (hUN : U + 4 * m + 11 ≤ N)
    (key : ∀ z ∈ F, (∃ i : ℤ, |(i : ℝ) - a| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist z (W H i u) ≤ 5) ∨
      ∃ i : ℤ, |(i : ℝ) - (a + N : ℤ)| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist z (W H i u) ≤ 5) : (F.card : ℝ) ≤ 40 * (m * N) := by
  classical
  have hs : ∀ P : ℝ² → Prop, Sep ((F.filter P : Finset ℝ²) : Set ℝ²) := fun P => hF.mono fun z hz => (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
  have hsub : F ⊆ (F.filter fun z => ∃ i : ℤ, |(i : ℝ) - a| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist z (W H i u) ≤ 5) ∪
      F.filter fun z => ∃ i : ℤ, |(i : ℝ) - (a + N : ℤ)| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist z (W H i u) ≤ 5 := by
    intro z hz
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact (key z hz).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  have c1 := card_end_le H (hs _) a (m := m) (by linarith) hU hU' fun z hz => (Finset.mem_filter.1 hz).2
  have c2 := card_end_le H (hs _) (a + N) (m := m) (by linarith) hU hU' fun z hz => (Finset.mem_filter.1 hz).2
  have h2 := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at h2
  have c4 : 4 * (4 * m + 11) ≤ 20 * m := by linarith
  have c6 := mul_le_mul c4 hUN (by linarith) (by linarith : 0 ≤ 20 * m)
  linarith

/- ### The grid -/

/-- The corner of the grid with number `n`. -/
def idx (a : ℤ) (κ' : ℝ) (N K : ℕ) (n : ℕ) : ℤ := a + ⌈κ' * N + (1 - 2 * κ') * N / K * n⌉

theorem idx_bounds (a : ℤ) {κ' : ℝ} (h0 : 0 < κ') (h1 : κ' ≤ 1 / 10) (N : ℕ) {K n : ℕ} (hn : n < K) :
    κ' * N ≤ (idx a κ' N K n : ℝ) - a ∧ κ' * N - 1 ≤ (a : ℝ) + N - idx a κ' N K n := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h2 := Int.le_ceil (κ' * N + (1 - 2 * κ') * N / K * n)
  have h3 := Int.ceil_lt_add_one (κ' * N + (1 - 2 * κ') * N / K * n)
  have h4 : (0 : ℝ) ≤ (1 - 2 * κ') * N := mul_nonneg (by linarith) (by positivity)
  have h5 : (n : ℝ) ≤ K := by exact_mod_cast hn.le
  have h6 : (1 - 2 * κ') * N / K * n ≤ (1 - 2 * κ') * N := by
    calc (1 - 2 * κ') * N / K * n ≤ (1 - 2 * κ') * N / K * K := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := div_mul_cancel₀ _ hK.ne'
  have h7 : 0 ≤ (1 - 2 * κ') * N / K * n := by positivity
  rw [idx]
  push_cast
  constructor <;> linarith

theorem idx_step (a : ℤ) (κ' : ℝ) (N K n : ℕ) (x : ℝ) :
    |x - idx a κ' N K n| ≤ |x - a - κ' * N - (1 - 2 * κ') * N / K * n| + 1 := by
  have h2 := Int.le_ceil (κ' * N + (1 - 2 * κ') * N / K * n)
  have h3 := Int.ceil_lt_add_one (κ' * N + (1 - 2 * κ') * N / K * n)
  rw [idx]
  push_cast
  have h4 := abs_le.1 (le_refl |x - a - κ' * N - (1 - 2 * κ') * N / K * n|)
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2]

theorem idx_next (a : ℤ) {κ' : ℝ} (h0 : 0 < κ') (h1 : κ' ≤ 1 / 10) (N K n : ℕ) :
    |(idx a κ' N K n : ℝ) - idx a κ' N K (n + 1)| ≤ (N : ℝ) / K + 1 := by
  have h2 := Int.le_ceil (κ' * N + (1 - 2 * κ') * N / K * n)
  have h3 := Int.ceil_lt_add_one (κ' * N + (1 - 2 * κ') * N / K * n)
  have h4 := Int.le_ceil (κ' * N + (1 - 2 * κ') * N / K * ((n + 1 : ℕ) : ℝ))
  have h5 := Int.ceil_lt_add_one (κ' * N + (1 - 2 * κ') * N / K * ((n + 1 : ℕ) : ℝ))
  have h6 : (1 - 2 * κ') * N / K * ((n + 1 : ℕ) : ℝ) = (1 - 2 * κ') * N / K * n + (1 - 2 * κ') * N / K := by
    push_cast
    ring
  have h7 : (1 - 2 * κ') * N / K ≤ (N : ℝ) / K := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have h8 : 0 ≤ (1 - 2 * κ') * N / K := div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  simp only [idx, Int.cast_add]
  rw [abs_le]
  constructor <;> linarith

/-- **The grid** of `K²` points `W i s` over a run and a strip of depths: neighbours are near, and every `W i u` is near a point of the grid. -/
theorem exists_grid_W {κ κ' lo hi : ℝ} (hκ0 : 0 < κ) (hκ'0 : 0 < κ') (hκ'1 : κ' ≤ 1 / 10) (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi ≤ 1 / 50)
    {K : ℕ} (hK : 8 / κ < K) (a : ℤ) (N : ℕ) (hN : 100 ≤ κ * N) (hND : (N : ℝ) ≤ H.D / 1000) : ∃ (I : ℕ → ℤ) (S : ℕ → ℝ),
    (∀ j < K * K, κ' * N ≤ (I j : ℝ) - a ∧ κ' * N - 1 ≤ (a : ℝ) + N - I j ∧ 9 / 10 * (lo * N) ≤ S j ∧ S j ≤ 13 / 10 * (hi * N)) ∧
    (∀ j < K * K, 0 < j → ∃ i < j, dist (W H (I i) (S i)) (W H (I j) (S j)) ≤ κ * N / 2) ∧
    ∀ (i : ℤ) (u : ℝ), κ' * N ≤ (i : ℝ) - a → κ' * N ≤ (a : ℝ) + N - i → 9 / 10 * (lo * N) ≤ u → u ≤ 13 / 10 * (hi * N) →
      ∃ j < K * K, dist (W H i u) (W H (I j) (S j)) ≤ κ * N / 2 := by
  have hK' : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hK'
  have hN1 : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : 0 < κ * N) hκ0.le
  have n5 : lo * N < hi * N := mul_lt_mul_of_pos_right hlh hN1
  have n6 : hi * N ≤ 1 / 50 * N := mul_le_mul_of_nonneg_right hhi hN1.le
  have n9 : 0 < lo * N := by positivity
  have n7 : (N : ℝ) / K ≤ κ * N / 8 := by
    rw [div_lt_iff₀ hκ0] at hK
    rw [div_le_iff₀ hK']
    nlinarith
  set b : ℝ := 13 / 10 * (hi * N) - 9 / 10 * (lo * N) with hb
  have hb0 : 0 < b := by linarith
  have hbN : b ≤ N := by linarith
  have hbK : b / K ≤ κ * N / 8 := (div_le_div_of_nonneg_right hbN hK'.le).trans n7
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ m, s m = 9 / 10 * (lo * N) + b / K * m := ⟨_, fun _ => rfl⟩
  have s1 : ∀ m, 9 / 10 * (lo * N) ≤ s m := fun m => by
    have : 0 ≤ b / K * m := by positivity
    linarith [hs m]
  have s2 : ∀ m < K, s m ≤ 13 / 10 * (hi * N) := fun m hm => by
    have h1 : (m : ℝ) ≤ K := by exact_mod_cast hm.le
    have h2 : b / K * m ≤ b := by
      calc b / K * m ≤ b / K * K := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = b := div_mul_cancel₀ _ hK'.ne'
    linarith [hs m]
  have s3 : ∀ m < K, s m ≤ H.D / 40 := fun m hm => by linarith [s2 m hm]
  have s0 : ∀ m, 0 ≤ s m := fun m => by linarith [s1 m]
  refine ⟨fun j => idx a κ' N K (j / K), fun j => s (j % K), fun j hj => ?_, fun j hj hj0 => ?_, fun i u h1 h2 h3 h4 => ?_⟩
  · obtain ⟨g3, g4⟩ := idx_bounds a hκ'0 hκ'1 N (Nat.div_lt_of_lt_mul hj)
    exact ⟨g3, g4, s1 _, s2 _ (Nat.mod_lt _ hK0)⟩
  · refine chain_enum (y := fun n m => W H (idx a κ' N K n) (s m)) hK0 (fun n m _ hm => ?_) (fun n m _ hm => ?_) hj hj0
    · have h1 := dist_W_W H (idx a κ' N K n) (idx a κ' N K (n + 1)) (s m) (s0 m) (s3 m hm)
      rw [sub_self, abs_zero, add_zero] at h1
      linarith [idx_next a hκ'0 hκ'1 N K n]
    · have h1 := dist_W_W H (idx a κ' N K n) (idx a κ' N K n) (s m) (s0 (m + 1)) (s3 (m + 1) hm)
      have h2 : s m - s (m + 1) = -(b / K) := by
        rw [hs, hs]
        push_cast
        ring
      rw [sub_self, abs_zero, mul_zero, zero_add, h2, abs_neg, abs_of_pos (by positivity)] at h1
      linarith
  · have e0 : κ' * N ≤ 1 / 10 * N := mul_le_mul_of_nonneg_right hκ'1 hN1.le
    have e1 : 0 < (1 - 2 * κ') * N := by linarith
    obtain ⟨n, hn, hn'⟩ := Price.Col.exists_round (b := (1 - 2 * κ') * N) (t := i - a - κ' * N) e1 hK0 (by linarith) (by linarith)
    obtain ⟨m, hm, hm'⟩ := Price.Col.exists_round (b := b) (t := u - 9 / 10 * (lo * N)) hb0 hK0 (by linarith) (by linarith)
    have e2 := idx_step a κ' N K n i
    have e3 : (1 - 2 * κ') * N / K ≤ (N : ℝ) / K := div_le_div_of_nonneg_right (by nlinarith) hK'.le
    have e4 := dist_W_W H i (idx a κ' N K n) u (s0 m) (s3 m hm)
    have e5 : u - s m = u - 9 / 10 * (lo * N) - b / K * m := by
      rw [hs]
      ring
    rw [e5] at e4
    have e6 : (K * n + m) / K = n := by
      rw [add_comm, Nat.add_mul_div_left _ _ hK0, Nat.div_eq_of_lt hm, zero_add]
    have e7 : (K * n + m) % K = m := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
    refine ⟨K * n + m, by nlinarith, ?_⟩
    simp only [e6, e7]
    linarith

end

end St

noncomputable section

open St

/-- **(6.1), the first claim: one lattice for the strip of a run whose wider strip has little excess.** -/
theorem stripLattice : StripLattice := by
  intro lo hi hlo hlh hhi σ hσ ε hε
  -- the constants
  obtain ⟨κ', hκ'0, hκ'1, hκ'2⟩ : ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ 1 / 10 ∧ κ' ≤ ε / 100 :=
    ⟨min (1 / 10) (ε / 100), lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨κ, hκ0, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ' / 10 ∧ κ ≤ lo / 10 :=
    ⟨min (κ' / 10) (lo / 10), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / κ)
  obtain ⟨ϑ, hϑ, hchain⟩ := oneLatticeChain σ hσ (ε / 2) (by positivity) (1 / 2) (by norm_num) (K * K)
  refine ⟨ϑ * κ, by positivity, max (1 / ϑ / κ) (100 / κ), fun A H a N hN hND hex => ?_⟩
  have hD := D_pos H
  have n1 : 1 / ϑ ≤ κ * N := by
    have := (div_le_iff₀ hκ0).1 ((le_max_left _ _).trans hN)
    linarith
  have n2 : 100 ≤ κ * N := by
    have := (div_le_iff₀ hκ0).1 ((le_max_right _ _).trans hN)
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have n3 : 10 * (κ * N) ≤ κ' * N := by nlinarith
  have n4 : 10 * (κ * N) ≤ lo * N := by nlinarith
  have n5 : lo * N ≤ hi * N := mul_le_mul_of_nonneg_right hlh.le hN0
  have n6 : hi * N ≤ 1 / 50 * N := mul_le_mul_of_nonneg_right hhi hN0
  have n8 : κ' * N ≤ 1 / 10 * N := mul_le_mul_of_nonneg_right hκ'1 hN0
  obtain ⟨I, S, g1, g2, g3⟩ := exists_grid_W H hκ0 hκ'0 hκ'1 hlo hlh hhi hK a N n2 hND
  -- one lattice on the disks
  obtain ⟨θ, p, hfit⟩ := hchain A H.tri (fun j => W H (I j) (S j)) (fun _ => κ * N) (κ * N) n1 H.hoop.sep H.del
    (fun j _ => ⟨by linarith, le_rfl⟩)
    (fun j hj hj0 => by
      obtain ⟨i, hi, hd⟩ := g2 j hj hj0
      refine ⟨i, hi, W H (I j) (S j), Set.subset_inter (Metric.closedBall_subset_closedBall' ?_) (Metric.closedBall_subset_closedBall (by linarith))⟩
      rw [dist_comm]
      linarith)
    (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := g1 j hj
      refine ⟨cleanOn_W H _ (by linarith) (by linarith) (by linarith), ?_⟩
      refine (exMeet_W H (a := a) (N := N) (l := lo * N / 2) (h := 3 / 2 * hi * N) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)).trans (hex.trans (le_of_eq (by ring))))
  refine ⟨θ, p, ?_⟩
  -- the rest
  have hbd : Bornology.IsBounded (H.band a N (lo * N) (hi * N) ∩ H.ends a N) :=
    ((Set.Finite.isCompact_convexHull ℝ A.finite_toSet).isBounded).subset fun z hz => hz.1.1
  refine (fits_add (m' := ε / 2 * (N : ℝ) ^ 2) hfit (sep_unitLattice θ p) H.hoop.sep hbd fun F hF hFU => ?_).mono subset_rfl le_rfl ?_
  · refine (card_rest H (a := a) (N := N) hF (m := κ' * N) (U := 13 / 10 * (hi * N)) (by linarith) (by linarith) (by linarith) (by linarith)
      fun z hz => ?_).trans ?_
    -- a point that is not covered is near one of the ends
    · obtain ⟨hzU, hzV⟩ := hFU z hz
      obtain ⟨i, i1, i2, u, u1, u2, hd⟩ := exists_W_strip H (by linarith) (by linarith) hzU.1
      have i3 : (a : ℝ) ≤ i := by exact_mod_cast i1
      have i4 : (i : ℝ) < a + N := by exact_mod_cast i2
      rcases le_or_gt ((i : ℝ) - a) (κ' * N) with h1 | h1
      · exact Or.inl ⟨i, by rwa [abs_of_nonneg (by linarith)], u, by linarith, u2, hd⟩
      rcases le_or_gt ((a : ℝ) + N - i) (κ' * N) with h2 | h2
      · refine Or.inr ⟨i, ?_, u, by linarith, u2, hd⟩
        push_cast
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        exact h2
      · obtain ⟨j, hj, hj'⟩ := g3 i u h1.le h2.le u1 u2
        refine absurd (Set.mem_iUnion₂.2 ⟨j, hj, Metric.mem_closedBall.2 ?_⟩) hzV
        linarith [dist_triangle z (W H i u) (W H (I j) (S j))]
    · have c7 : κ' * N * N ≤ ε / 100 * N * N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ'2 hN0) hN0
      have c8 : 0 ≤ ε * (N : ℝ) ^ 2 := by positivity
      linarith
  · have h1 : (κ * N) ^ 2 ≤ (N : ℝ) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      linarith
    nlinarith

end

end Rim

end E99Hoop
