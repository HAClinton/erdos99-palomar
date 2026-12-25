module

public import E99Hoop.Wall.RepeatTools

@[expose] public section

/-!
# The blocks of Lemma 4.4: a stretch of a wall over `Λ`, repeated over a lattice `L`

`X` is a wall over `Λ` with skin depth `T`; the part of `X` over `[1, N - 1)` is laid down again and again, `P` apart, by slides `t j` along the wall. `φ j` is the
motion that carries `Λ` to `L` and that near the stretch is the slide by `t j`, lowered by `δ`, up to `ε` (`Slid`). The new set `slidY` takes, over each block, the
slid points of `X` down to depth `T`, then the slid sites whose partner (image under `φ j`) has depth `≤ T + 3`, and all sites of `L` of depth `> T + 3`.

* `isWall_slidY`: it is a wall over `L` with skin depth `T + 5`.
* `blocks_le_rampSum`: over `M` blocks its ramp sum is at least `M` times that of `X` over `[1, N - 1)`, less `4(N + 1)(K + 6)(δ + ε)/K` for each block.
* `isWall_slidY_row`: the unit row may be added, if the slides are integers and `X` keeps its distance from the row.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

namespace Rep

theorem one_le_dist_zero {p q : ℝ²} (h : 1 ≤ |p 0 - q 0|) : 1 ≤ dist p q := by
  refine (one_le_sq_iff₀ dist_nonneg).1 ?_
  rw [dist_sq_eq]
  nlinarith [sq_abs (p 0 - q 0), sq_nonneg (p 1 - q 1), sq_nonneg (|p 0 - q 0| - 1)]

theorem one_le_dist_one {p q : ℝ²} (h : 1 ≤ |p 1 - q 1|) : 1 ≤ dist p q := by
  refine (one_le_sq_iff₀ dist_nonneg).1 ?_
  rw [dist_sq_eq]
  nlinarith [sq_abs (p 1 - q 1), sq_nonneg (p 0 - q 0), sq_nonneg (|p 1 - q 1| - 1)]

theorem abs_coord_zero_le (v : ℝ²) : |v 0| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _) |> fun h => h
  rw [norm_sq_eq]
  nlinarith [sq_nonneg (v 1)]

theorem abs_coord_one_le (v : ℝ²) : |v 1| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _) |> fun h => h
  rw [norm_sq_eq]
  nlinarith [sq_nonneg (v 0)]

/-- The slides `t j` and the motions `φ j` from `Λ` to `L`. `D` is the depth down to which the motions are controlled. -/
structure Slid (Λ L : Set ℝ²) (D N P δ ε : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ² → ℝ²) : Prop where
  iso : ∀ j p q, dist (φ j p) (φ j q) = dist p q
  maps : ∀ j, ∀ p ∈ Λ, φ j p ∈ L
  near : ∀ j, ∀ p : ℝ², 0 ≤ p 0 → p 0 ≤ N → -D ≤ p 1 → p 1 ≤ 0 → ‖φ j p - p - !₂[t j, -δ]‖ ≤ ε
  lo : ∀ j : ℕ, j * P + 2 ≤ t j
  hi : ∀ j : ℕ, t j + N ≤ (j + 1) * P - 2

/-- The rule by which a point of `X` is laid down as it is. -/
def Keep (T : ℝ) (φ : ℕ → ℝ² → ℝ²) (j : ℕ) (x : ℝ²) : Prop := -T ≤ x 1 ∨ (-(T + 5) ≤ x 1 ∧ -(T + 3) ≤ (φ j x) 1)

/-- The new points of block `j`. -/
def slidU (X : Set ℝ²) (T N : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ² → ℝ²) (j : ℕ) : Set ℝ² :=
  {p | ∃ x ∈ X, 1 ≤ x 0 ∧ x 0 < N - 1 ∧ Keep T φ j x ∧ p = x + !₂[t j, 0]}

/-- The new wall. -/
def slidY (X L : Set ℝ²) (T N : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ² → ℝ²) : Set ℝ² :=
  {p | (p ∈ L ∧ p 1 < -(T + 3)) ∨ ∃ j, p ∈ slidU X T N t φ j}

section Blocks

variable {X Λ L : Set ℝ²} {T D N P δ ε : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ² → ℝ²}

theorem Slid.coords (h : Slid Λ L D N P δ ε t φ) {j : ℕ} {p : ℝ²} (h0 : 0 ≤ p 0) (h1 : p 0 ≤ N) (h2 : -D ≤ p 1) (h3 : p 1 ≤ 0) :
    |φ j p 0 - p 0 - t j| ≤ ε ∧ |φ j p 1 - p 1 + δ| ≤ ε := by
  have h4 := h.near j p h0 h1 h2 h3
  have h5 := (abs_coord_zero_le _).trans h4
  have h6 := (abs_coord_one_le _).trans h4
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_neg_eq_add] at h5 h6
  exact ⟨h5, h6⟩

/-- **A slid point that is kept has distance at least 1 from every deep site of `L`.** This is where the lattice must lie `δ` lower. -/
theorem Slid.far (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hD : T + 5 ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) {j : ℕ} {x q : ℝ²} (hx : x ∈ X) (h1 : 0 ≤ x 0) (h2 : x 0 ≤ N) (hk : Keep T φ j x)
    (hq : q ∈ L) (hq1 : q 1 < -(T + 3)) : 1 ≤ dist (x + !₂[t j, 0]) q := by
  by_cases hT : -T ≤ x 1
  · refine one_le_dist_one ?_
    have h3 : (x + !₂[t j, 0]) 1 = x 1 := by simp
    rw [h3]
    exact le_trans (by linarith) (le_abs_self _)
  · obtain ⟨k1, k2⟩ := hk.resolve_left hT
    have hxL := h.maps j x ((hX.2.2 x (not_le.1 hT)).1 hx)
    have hnear := h.near j x h1 h2 (by linarith) (hX.2.1 x hx)
    set d := φ j x - q with hd
    have hd1 : 0 < d 1 := by
      rw [hd, PiLp.sub_apply]
      linarith
    have hne : φ j x ≠ q := by
      intro h3
      rw [hd, h3, sub_self] at hd1
      simp at hd1
    have hd2 : 1 ≤ ‖d‖ := by
      rw [hd, ← dist_eq_norm]
      exact hL _ hxL _ hq hne
    have h4 : 1 + ε ≤ ‖d + !₂[0, δ]‖ := by
      refine (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 (hδε.trans ?_)
      have h5 : ‖d + !₂[0, δ]‖ ^ 2 = ‖d‖ ^ 2 + 2 * δ * d 1 + δ ^ 2 := by
        rw [norm_sq_eq, norm_sq_eq]
        simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [h5]
      have h6 : 0 ≤ δ * d 1 := mul_nonneg hδ hd1.le
      nlinarith
    have h7 : x + !₂[t j, 0] - q = (d + !₂[0, δ]) - (φ j x - x - !₂[t j, -δ]) := by
      rw [hd]
      apply ext2
      · simp
        ring
      · simp
    rw [dist_eq_norm, h7]
    have h8 := norm_sub_norm_le (d + !₂[0, δ]) (φ j x - x - !₂[t j, -δ])
    linarith

theorem Slid.block_le (h : Slid Λ L D N P δ ε t φ) (hP : 0 ≤ P) {j k : ℕ} (hjk : j < k) : t j + N + 4 ≤ t k := by
  have h1 := h.hi j
  have h2 := h.lo k
  have h3 : ((j : ℝ) + 1) * P ≤ k * P := mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hP
  linarith

/-- **The new set is a wall over `L` with skin depth `T + 5`.** -/
theorem Slid.isWall (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hD : T + 5 ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) (hT : 0 ≤ T) (hP : 0 ≤ P) : IsWallBelow L (slidY X L T N t φ) (T + 5) := by
  have UU : ∀ j k : ℕ, j < k → ∀ x y : ℝ², x 0 < N - 1 → 1 ≤ y 0 → 1 ≤ dist (x + !₂[t j, 0]) (y + !₂[t k, 0]) := by
    intro j k hjk x y hx hy
    have h1 := h.block_le hP hjk
    refine one_le_dist_zero ?_
    have e1 : (x + !₂[t j, 0]) 0 = x 0 + t j := by simp
    have e2 : (y + !₂[t k, 0]) 0 = y 0 + t k := by simp
    rw [e1, e2, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨?_, ?_, ?_⟩
  · rintro p (⟨hp, hp1⟩ | ⟨j, x, hx, x1, x2, xk, rfl⟩) q (⟨hq, hq1⟩ | ⟨k, y, hy, y1, y2, yk, rfl⟩) hne
    · exact hL p hp q hq hne
    · rw [dist_comm]
      exact h.far hX hL hD hδ hε hδε hy (by linarith) (by linarith) yk hp hp1
    · exact h.far hX hL hD hδ hε hδε hx (by linarith) (by linarith) xk hq hq1
    · rcases lt_trichotomy j k with hjk | rfl | hjk
      · exact UU j k hjk x y x2 y1
      · rw [dist_add_right]
        exact hX.1 x hx y hy fun h => hne (by rw [h])
      · rw [dist_comm]
        exact UU k j hjk y x y2 x1
  · rintro p (⟨hp, hp1⟩ | ⟨j, x, hx, x1, x2, xk, rfl⟩)
    · linarith
    · simpa using hX.2.1 x hx
  · intro p hp
    constructor
    · rintro (⟨h1, h2⟩ | ⟨j, x, hx, x1, x2, xk, rfl⟩)
      · exact h1
      · have h3 : (x + !₂[t j, 0]) 1 = x 1 := by simp
        rw [h3] at hp
        rcases xk with h4 | ⟨h4, -⟩ <;> linarith
    · exact fun h1 => Or.inl ⟨h1, by linarith⟩

/-- **The unit row may be added**, if the slides are integers and the slid points of `X` over `[1, N - 1)` keep their distance from the row over `[0, N)`. -/
theorem Slid.isWall_row (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hD : T + 5 ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) (hT : 0 ≤ T) (hP : 0 ≤ P) (ht : ∀ j, ∃ m : ℤ, t j = m)
    (hrow : ∀ x ∈ X, 1 ≤ x 0 → x 0 < N - 1 → -(T + 5) ≤ x 1 → ∀ m : ℤ, 0 ≤ (m : ℝ) → (m : ℝ) < N → x ≠ !₂[(m : ℝ), 0] → 1 ≤ dist x !₂[(m : ℝ), 0]) :
    IsWallBelow L (slidY X L T N t φ ∪ {p | ∃ m : ℤ, p = !₂[(m : ℝ), 0]}) (T + 5) := by
  have hY := h.isWall hX hL hD hδ hε hδε hT hP
  have key : ∀ p ∈ slidY X L T N t φ, ∀ m : ℤ, p ≠ !₂[(m : ℝ), 0] → 1 ≤ dist p !₂[(m : ℝ), 0] := by
    rintro p (⟨hp, hp1⟩ | ⟨j, x, hx, x1, x2, xk, rfl⟩) m hne
    · refine one_le_dist_one ?_
      rw [show (!₂[(m : ℝ), 0] : ℝ²) 1 = 0 by simp, sub_zero, abs_of_neg (by linarith)]
      linarith
    · obtain ⟨n, hn⟩ := ht j
      have e1 : (!₂[(m : ℝ), 0] : ℝ²) = !₂[((m - n : ℤ) : ℝ), 0] + !₂[t j, 0] := by
        apply ext2 <;> simp [hn]
      rw [e1] at hne ⊢
      rw [dist_add_right]
      have hne' : x ≠ !₂[((m - n : ℤ) : ℝ), 0] := fun h => hne (by rw [← h])
      by_cases h1 : 0 ≤ ((m - n : ℤ) : ℝ) ∧ ((m - n : ℤ) : ℝ) < N
      · exact hrow x hx x1 x2 (by rcases xk with h4 | ⟨h4, -⟩ <;> linarith) (m - n) h1.1 h1.2 hne'
      · refine one_le_dist_zero ?_
        rw [show (!₂[((m - n : ℤ) : ℝ), 0] : ℝ²) 0 = ((m - n : ℤ) : ℝ) by simp]
        rcases not_and_or.1 h1 with h2 | h2
        · exact le_trans (by linarith) (le_abs_self _)
        · rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
  refine ⟨?_, ?_, ?_⟩
  · rintro p (hp | ⟨m, rfl⟩) q (hq | ⟨n, rfl⟩) hne
    · exact hY.1 p hp q hq hne
    · exact key p hp n hne
    · rw [dist_comm]
      exact key q hq m hne.symm
    · refine one_le_dist_zero ?_
      have hmn : m ≠ n := fun h => hne (by rw [h])
      have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.2 hmn)
      have h2 : (1 : ℝ) ≤ |(m : ℝ) - n| := by exact_mod_cast h1
      simpa using h2
  · rintro p (hp | ⟨m, rfl⟩)
    · exact hY.2.1 p hp
    · simp
  · intro p hp
    rw [← hY.2.2 p hp]
    refine ⟨?_, Or.inl⟩
    rintro (h1 | ⟨m, rfl⟩)
    · exact h1
    · simp at hp
      linarith

open Classical in
/-- Where a point of `X` goes in block `j`. -/
def move (T : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ² → ℝ²) (j : ℕ) (x : ℝ²) : ℝ² := if Keep T φ j x then x + !₂[t j, 0] else φ j x

theorem Slid.not_keep (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    {j : ℕ} {x : ℝ²} (hx : x ∈ X) (h1 : 0 ≤ x 0) (h2 : x 0 ≤ N) (h3 : -D ≤ x 1) (hk : ¬Keep T φ j x) : x 1 < -T ∧ φ j x 1 < -(T + 3) := by
  obtain ⟨-, c1⟩ := h.coords (j := j) (p := x) h1 h2 h3 (hX.2.1 x hx)
  rw [abs_le] at c1
  constructor
  · by_contra h4
    exact hk (Or.inl (not_lt.1 h4))
  · by_contra h4
    exact hk (Or.inr ⟨by linarith, not_lt.1 h4⟩)

/-- What is needed of `move` for one point. -/
theorem Slid.move_facts (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {K : ℝ} (hK : 0 < K)
    {j : ℕ} {x : ℝ²} (hx : x ∈ X) (h1 : 1 ≤ x 0) (h2 : x 0 < N - 1) (h3 : -D ≤ x 1) :
    move T t φ j x ∈ slidY X L T N t φ ∧ (j * P ≤ move T t φ j x 0 ∧ move T t φ j x 0 < (j + 1) * P) ∧
      ramp (T + 5) K (-x 1) - (if x 1 < -T then (δ + ε) / K else 0) ≤ ramp (T + 5) K (-move T t φ j x 1) := by
  obtain ⟨c0, c1⟩ := h.coords (j := j) (p := x) (by linarith) (by linarith) h3 (hX.2.1 x hx)
  rw [abs_le] at c0 c1
  have hlo := h.lo j
  have hhi := h.hi j
  have hs : 0 ≤ (δ + ε) / K := by positivity
  by_cases hk : Keep T φ j x
  · rw [move, if_pos hk]
    have e0 : (x + !₂[t j, 0]) 0 = x 0 + t j := by simp
    have e1 : (x + !₂[t j, 0]) 1 = x 1 := by simp
    rw [e0, e1]
    refine ⟨Or.inr ⟨j, x, hx, h1, h2, hk, rfl⟩, ⟨by linarith, by linarith⟩, ?_⟩
    split_ifs <;> linarith
  · obtain ⟨hT, hd⟩ := h.not_keep hX hε1 hδ hx (by linarith) (by linarith) h3 hk
    rw [move, if_neg hk]
    refine ⟨Or.inl ⟨h.maps j x ((hX.2.2 x hT).1 hx), hd⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rw [if_pos hT]
    exact ramp_ge_sub hK (by linarith) (by linarith)

theorem Slid.move_inj (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hD : T + 5 ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) {j : ℕ} {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ X) (x1 : 0 ≤ x 0) (x2 : x 0 ≤ N) (x3 : -D ≤ x 1)
    (y1 : 0 ≤ y 0) (y2 : y 0 ≤ N) (y3 : -D ≤ y 1) (hxy : move T t φ j x = move T t φ j y) : x = y := by
  have mixed : ∀ x y : ℝ², x ∈ X → y ∈ X → 0 ≤ x 0 → x 0 ≤ N → 0 ≤ y 0 → y 0 ≤ N → -D ≤ y 1 → Keep T φ j x → ¬Keep T φ j y →
      x + !₂[t j, 0] ≠ φ j y := by
    intro x y hx hy x1 x2 y1 y2 y3 xk yk heq
    obtain ⟨hT, hd⟩ := h.not_keep hX hε1 hδ hy y1 y2 y3 yk
    have h5 := h.far hX hL hD hδ hε hδε hx x1 x2 xk (h.maps j y ((hX.2.2 y hT).1 hy)) hd
    rw [heq, dist_self] at h5
    linarith
  by_cases xk : Keep T φ j x <;> by_cases yk : Keep T φ j y
  · rw [move, move, if_pos xk, if_pos yk] at hxy
    exact add_right_cancel hxy
  · rw [move, move, if_pos xk, if_neg yk] at hxy
    exact absurd hxy (mixed x y hx hy x1 x2 y1 y2 y3 xk yk)
  · rw [move, move, if_neg xk, if_pos yk] at hxy
    exact absurd hxy.symm (mixed y x hy hx y1 y2 x1 x2 x3 yk xk)
  · rw [move, move, if_neg xk, if_neg yk] at hxy
    have h1 := h.iso j x y
    rw [hxy, dist_self] at h1
    exact dist_eq_zero.1 h1.symm

/-- **The count over `M` blocks.** -/
theorem Slid.blocks_le (h : Slid Λ L D N P δ ε t φ) (hX : IsWallBelow Λ X T) (hL : Sep L) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2) (hT : 0 ≤ T) (hP : 0 < P) (hN : 0 ≤ N) {K : ℝ} (hK : 0 < K) (hD : T + 5 + K ≤ D) (M : ℕ) :
    M * (rampSum X (T + 5) K 1 (N - 2) - 4 * (N + 1) * (K + 6) * ((δ + ε) / K)) ≤ rampSum (slidY X L T N t φ) (T + 5) K 0 (M * P) := by
  classical
  have hD5 : T + 5 ≤ D := by linarith
  have hs : 0 ≤ (δ + ε) / K := by positivity
  have hY := h.isWall hX hL hD5 hδ hε hδε hT hP.le
  rw [rampSum_eq hX.1 hX.2.1, rampSum_eq hY.1 hY.2.1]
  set F := pts X 1 (N - 2) (T + 5 + K) with hF
  have memF : ∀ x ∈ F, x ∈ X ∧ 1 ≤ x 0 ∧ x 0 < N - 1 ∧ -D ≤ x 1 ∧ -(T + 5 + K) ≤ x 1 := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := (mem_pts hX.1 hX.2.1).1 hx
    exact ⟨h1, h2, by linarith, by linarith, h4⟩
  -- the loss in one block
  have loss : ∑ x ∈ F, (if x 1 < -T then (δ + ε) / K else 0) ≤ 4 * (N + 1) * (K + 6) * ((δ + ε) / K) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hs
    have h1 := card_le (F := F.filter fun x => x 1 < -T) (a := 0) (b := -(T + 5 + K)) (A := N) (B := K + 5)
      (hX.1.mono fun p hp => (memF p (Finset.mem_filter.1 hp).1).1) hN (by linarith) (fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        obtain ⟨-, h4, h5, -, h6⟩ := memF p h1
        exact ⟨by linarith, by linarith, h6, by linarith⟩)
    linarith
  have one : ∀ j : ℕ, ∑ x ∈ F, ramp (T + 5) K (-x 1) - 4 * (N + 1) * (K + 6) * ((δ + ε) / K) ≤ ∑ x ∈ F, ramp (T + 5) K (-move T t φ j x 1) := by
    intro j
    have h1 : ∑ x ∈ F, (ramp (T + 5) K (-x 1) - (if x 1 < -T then (δ + ε) / K else 0)) ≤ ∑ x ∈ F, ramp (T + 5) K (-move T t φ j x 1) := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨h1, h2, h3, h4, -⟩ := memF x hx
      exact (h.move_facts (L := L) hX hδ hε hε1 hK h1 h2 h3 h4).2.2
    rw [Finset.sum_sub_distrib] at h1
    linarith
  -- all blocks together
  set f : ℕ × ℝ² → ℝ² := fun c => move T t φ c.1 c.2 with hf
  have hinj : Set.InjOn f (Finset.range M ×ˢ F : Finset (ℕ × ℝ²)) := by
    rintro ⟨j, x⟩ hc ⟨k, y⟩ hc' hxy
    obtain ⟨-, hx⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hc)
    obtain ⟨-, hy⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hc')
    obtain ⟨x0, x1, x2, x3, -⟩ := memF x hx
    obtain ⟨y0, y1, y2, y3, -⟩ := memF y hy
    have hxy' : move T t φ j x = move T t φ k y := hxy
    obtain ⟨a1, a2⟩ := (h.move_facts (L := L) (j := j) hX hδ hε hε1 hK x0 x1 x2 x3).2.1
    obtain ⟨b1, b2⟩ := (h.move_facts (L := L) (j := k) hX hδ hε hε1 hK y0 y1 y2 y3).2.1
    rw [hxy'] at a1 a2
    have h1 : (j : ℝ) < k + 1 := lt_of_mul_lt_mul_right (a1.trans_lt b2) hP.le
    have h2 : (k : ℝ) < j + 1 := lt_of_mul_lt_mul_right (b1.trans_lt a2) hP.le
    have h1' : j < k + 1 := by exact_mod_cast h1
    have h2' : k < j + 1 := by exact_mod_cast h2
    have hjk : j = k := by omega
    subst hjk
    rw [h.move_inj hX hL hD5 hδ hε hε1 hδε x0 y0 (by linarith) (by linarith) x3 (by linarith) (by linarith) y3 hxy']
  calc (M : ℝ) * (∑ x ∈ F, ramp (T + 5) K (-x 1) - 4 * (N + 1) * (K + 6) * ((δ + ε) / K))
      = ∑ _j ∈ Finset.range M, (∑ x ∈ F, ramp (T + 5) K (-x 1) - 4 * (N + 1) * (K + 6) * ((δ + ε) / K)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range M, ∑ x ∈ F, ramp (T + 5) K (-move T t φ j x 1) := Finset.sum_le_sum fun j _ => one j
    _ = ∑ c ∈ Finset.range M ×ˢ F, ramp (T + 5) K (-f c 1) := by rw [Finset.sum_product]
    _ = ∑ p ∈ (Finset.range M ×ˢ F).image f, ramp (T + 5) K (-p 1) :=
        (Finset.sum_image (f := fun p : ℝ² => ramp (T + 5) K (-p 1)) hinj).symm
    _ = ∑ p ∈ (Finset.range M ×ˢ F).image f with ramp (T + 5) K (-p 1) ≠ 0, ramp (T + 5) K (-p 1) := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ p ∈ pts (slidY X L T N t φ) 0 (M * P) (T + 5 + K), ramp (T + 5) K (-p 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ramp_nonneg _ _ _
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨⟨j, x⟩, hc, rfl⟩ := Finset.mem_image.1 hp1
        obtain ⟨hj, hx⟩ := Finset.mem_product.1 hc
        obtain ⟨x0, x1, x2, x3, -⟩ := memF x hx
        obtain ⟨g1, ⟨g2, g3⟩, -⟩ := h.move_facts (L := L) (j := j) hX hδ hε hε1 hK x0 x1 x2 x3
        refine (mem_pts hY.1 hY.2.1).2 ⟨g1, le_trans (by positivity) g2, ?_, ?_⟩
        · rw [zero_add]
          have hj' : j + 1 ≤ M := Finset.mem_range.1 hj
          have hj2 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hj'
          exact g3.trans_le (mul_le_mul_of_nonneg_right hj2 hP.le)
        · by_contra h1
          exact hp2 (ramp_eq_zero hK (by linarith))

end Blocks

end Rep

end

end E99Hoop
