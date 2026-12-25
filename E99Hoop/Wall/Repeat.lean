module

public import E99Hoop.Wall.RepeatCore
public import E99Hoop.Wall.Ramp
public import E99Hoop.Wall.Slides

@[expose] public section

/-!
# A good stretch gives walls at all near tilts (the heart of Lemma 4.4)

* `Rep.pieceWall`: a finite piece of a wall, its two ends cut off, on the whole lattice below: a wall (`Rep.isWall_pieceWall`) that costs little more over the stretch.
* `Rep.costLE_blocks`: the numbers. Blocks (`RepeatCore.lean`) of a finite piece of cost `c·N` give a wall of cost at most
  `c + 56(δ + ε) + 162/K + (436 + 14Q)(T + K + 1)/N`, where the blocks are `N + Q` long.
* `repeatWall : RepeatWall`, with `C = 162` and `S = 492 + 14·S₁`, `S₁` the length of slides that serves the error `ε`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

namespace Rep

/-- The piece `X` over `[1, N - 1)` down to depth `T`, and the whole lattice below. -/
def pieceWall (X Λ : Set ℝ²) (T N : ℝ) : Set ℝ² := {p | (p ∈ X ∧ -T ≤ p 1 ∧ 1 ≤ p 0 ∧ p 0 < N - 1) ∨ (p ∈ Λ ∧ p 1 < -T)}

theorem isWall_pieceWall {X Λ : Set ℝ²} {T K N : ℝ} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hΛ : Sep Λ) (hT : 0 ≤ T) (hK : 1 ≤ K)
    (hl : ∀ p : ℝ², 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ Λ)) : IsWallBelow Λ (pieceWall X Λ T N) T := by
  have cross : ∀ p ∈ X, -T ≤ p 1 → 1 ≤ p 0 → p 0 < N - 1 → ∀ q ∈ Λ, q 1 < -T → 1 ≤ dist p q := by
    intro p hp p1 p2 p3 q hq q1
    by_contra hlt
    rw [not_le, dist_eq_norm] at hlt
    have h0 := (abs_coord_zero_le (p - q)).trans hlt.le
    have h1 := (abs_coord_one_le (p - q)).trans hlt.le
    rw [PiLp.sub_apply, abs_le] at h0 h1
    have hqX : q ∈ X := (hl q (by linarith) (by linarith) (by linarith) q1).2 hq
    have h2 := hs p hp q hqX (fun h => by rw [h] at p1; linarith)
    rw [dist_eq_norm] at h2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro p (⟨hp, p1, p2, p3⟩ | ⟨hp, p1⟩) q (⟨hq, q1, q2, q3⟩ | ⟨hq, q1⟩) hne
    · exact hs p hp q hq hne
    · exact cross p hp p1 p2 p3 q hq q1
    · rw [dist_comm]
      exact cross q hq q1 q2 q3 p hp p1
    · exact hΛ p hp q hq hne
  · rintro p (⟨hp, -⟩ | ⟨-, p1⟩)
    · exact hy p hp
    · linarith
  · intro p hp
    constructor
    · rintro (⟨-, p1, -⟩ | ⟨h, -⟩)
      · linarith
      · exact h
    · exact fun h => Or.inr ⟨h, hp⟩

/-- Ramp sums grow with the set of points. -/
theorem rampSum_mono {X Y : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hs' : Sep Y) (hy' : ∀ p ∈ Y, p 1 ≤ 0) {T K s N s' N' : ℝ}
    (h : ∀ p ∈ X, s ≤ p 0 → p 0 < s + N → -(T + K) ≤ p 1 → p ∈ Y ∧ s' ≤ p 0 ∧ p 0 < s' + N') : rampSum X T K s N ≤ rampSum Y T K s' N' := by
  rw [Rep.rampSum_eq hs hy, Rep.rampSum_eq hs' hy']
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ramp_nonneg _ _ _
  obtain ⟨h1, h2, h3, h4⟩ := (mem_pts hs hy).1 hp
  obtain ⟨g1, g2, g3⟩ := h p h1 h2 h3 h4
  exact (mem_pts hs' hy').2 ⟨g1, g2, g3, h4⟩

/-- The two ends of a stretch, cut off, hold at most `16(T + K + 1)` points. -/
theorem rampSum_trim {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K N : ℝ} (hD : 0 ≤ T + K) :
    rampSum X T K 0 N ≤ rampSum X T K 1 (N - 2) + 16 * (T + K + 1) := by
  classical
  have h1 := rampSum_le (T := T) (K := K) (s := 0) hs hy zero_le_one hD
  have h2 := rampSum_le (T := T) (K := K) (s := N - 1) hs hy zero_le_one hD
  have h3 : rampSum X T K 0 N ≤ rampSum X T K 1 (N - 2) + rampSum X T K 0 1 + rampSum X T K (N - 1) 1 := by
    rw [Rep.rampSum_eq hs hy, Rep.rampSum_eq hs hy, Rep.rampSum_eq hs hy, Rep.rampSum_eq hs hy]
    have nn : ∀ F : Finset ℝ², 0 ≤ ∑ p ∈ F, ramp T K (-p 1) := fun F => Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _
    have un : ∀ F G : Finset ℝ², ∑ p ∈ F ∪ G, ramp T K (-p 1) ≤ ∑ p ∈ F, ramp T K (-p 1) + ∑ p ∈ G, ramp T K (-p 1) := by
      intro F G
      rw [← Finset.sum_union_inter]
      linarith [nn (F ∩ G)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (pts X 1 (N - 2) (T + K) ∪ pts X 0 1 (T + K)) ∪ pts X (N - 1) 1 (T + K)) (fun p hp => ?_)
      fun p _ _ => ramp_nonneg _ _ _).trans ((un _ _).trans (add_le_add_left (un _ _) _))
    obtain ⟨g1, g2, g3, g4⟩ := (mem_pts hs hy).1 hp
    rw [Finset.mem_union, Finset.mem_union, mem_pts hs hy, mem_pts hs hy, mem_pts hs hy]
    rcases lt_or_ge (p 0) 1 with h5 | h5
    · exact Or.inl (Or.inr ⟨g1, g2, by linarith, g4⟩)
    · rcases lt_or_ge (p 0) (N - 1) with h6 | h6
      · exact Or.inl (Or.inl ⟨g1, h5, by linarith, g4⟩)
      · exact Or.inr ⟨g1, h6, by linarith, g4⟩
  linarith

/-- **The numbers of Lemma 4.4.** A finite piece `X` of cost at most `c·N`, laid down in blocks of length `N + Q` over the lattice `L = unitLattice τ o'`, gives walls `Z`
(at least the points of `slidY`) of cost at most `c + 56(δ + ε) + 162/K + (436 + 14Q)(T + K + 1)/N`. -/
theorem costLE_blocks {X Z : Set ℝ²} {τ₀ τ : ℝ} {o o' : ℝ²} {T K N Q c δ ε : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ² → ℝ²} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hQ : 0 ≤ Q) (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0)
    (hl : ∀ p : ℝ², 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ₀ o)) (hc : stretchCost X T K 0 N ≤ c * N)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2)
    (h : Slid (unitLattice τ₀ o) (unitLattice τ o') (T + 5 + K) N (N + Q) δ ε t φ)
    (hZ : IsWallBelow (unitLattice τ o') Z (T + 5)) (hsub : slidY (pieceWall X (unitLattice τ₀ o) T N) (unitLattice τ o') T N t φ ⊆ Z) :
    CostLE (unitLattice τ o') Z (c + 56 * (δ + ε) + 162 / K + (436 + 14 * Q) * (T + K + 1) / N) := by
  have hK0 : 0 < K := by linarith
  have hN0 : 0 < N := by linarith
  have h3 := sqrt3_le
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hX₁ := isWall_pieceWall hs hy (sep_unitLattice τ₀ o) hT hK hl
  set X₁ := pieceWall X (unitLattice τ₀ o) T N with hX₁def
  set E := T + K + 1 with hE
  have hE1 : 1 ≤ E := by linarith
  set u := δ + ε with hu
  have hu0 : 0 ≤ u := by linarith
  set P := N + Q with hP
  have hP0 : 0 < P := by linarith
  -- step 1: the trimmed piece as a wall
  have s1 : stretchCost X₁ T K 0 N ≤ c * N + 16 * E := by
    have a1 := rampSum_trim (T := T) (K := K) (N := N) hs hy (by linarith)
    have a2 : rampSum X T K 1 (N - 2) ≤ rampSum X₁ T K 0 N := by
      refine rampSum_mono hs hy hX₁.1 hX₁.2.1 fun p hp p1 p2 p3 => ⟨?_, by linarith, by linarith⟩
      rcases lt_or_ge (p 1) (-T) with h5 | h5
      · exact Or.inr ⟨(hl p (by linarith) (by linarith) p3 h5).1 hp, h5⟩
      · exact Or.inl ⟨hp, h5, p1, by linarith⟩
    rw [stretchCost_eq] at hc ⊢
    have a3 : √3 / 2 * (rampSum X T K 0 N) ≤ √3 / 2 * (rampSum X₁ T K 0 N + 16 * E) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a4 : √3 / 2 * (16 * E) ≤ 1 * (16 * E) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  -- step 2: another ramp
  have s2 : stretchCost X₁ (T + 5) K 0 N ≤ c * N + 108 * (N / K) + 340 * E := by
    have a1 := (abs_le.1 (stretchChange_explicit (T := T) (K := K) (T' := T + 5) (K' := K) 0 hX₁ hT le_rfl (by linarith) hK hK hN0.le)).1
    have a2 : 54 * (N * (1 / K + 1 / K) + (T + K + (T + 5) + K + 1)) ≤ 108 * (N / K) + 324 * E := by
      have : 54 * (N * (1 / K + 1 / K)) = 108 * (N / K) := by ring
      linarith
    linarith
  -- step 3: one block
  set R := rampSum X₁ (T + 5) K 1 (N - 2) - 4 * (N + 1) * (K + 6) * (u / K) with hR
  set B := P * (√3 / 4 + (T + 5) + K / 2) - √3 / 2 * R with hB
  have s3 : B ≤ c * N + 108 * (N / K) + 56 * u * N + (436 + 6 * Q) * E := by
    have a1 := rampSum_trim (T := T + 5) (K := K) (N := N) hX₁.1 hX₁.2.1 (by linarith)
    have a2 : 4 * (N + 1) * (K + 6) * (u / K) ≤ 56 * u * N := by
      have b1 : 4 * (N + 1) * (K + 6) * (u / K) = 4 * (N + 1) * u * ((K + 6) / K) := by ring
      have b2 : (K + 6) / K ≤ 7 := by
        rw [div_le_iff₀ hK0]
        linarith
      rw [b1]
      calc 4 * (N + 1) * u * ((K + 6) / K) ≤ 4 * (N + 1) * u * 7 := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ ≤ 56 * u * N := by nlinarith
    have a3 : Q * (√3 / 4 + (T + 5) + K / 2) ≤ Q * (6 * E) := mul_le_mul_of_nonneg_left (by linarith) hQ
    have a4 : rampSum X₁ (T + 5) K 0 N ≤ R + (96 * E + 56 * u * N) := by linarith
    have a5 : 0 ≤ 96 * E + 56 * u * N := by positivity
    have a6 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ √3 / 2 by positivity)
    have a7 : √3 / 2 * (96 * E + 56 * u * N) ≤ 1 * (96 * E + 56 * u * N) := mul_le_mul_of_nonneg_right (by linarith) a5
    rw [stretchCost_eq] at s2
    have a8 : B = N * (√3 / 4 + (T + 5) + K / 2) + Q * (√3 / 4 + (T + 5) + K / 2) - √3 / 2 * R := by rw [hB, hP]; ring
    rw [a8]
    linarith
  -- step 4: `c` isn't very negative
  have s4 : -(8 * E) ≤ c := by
    have a1 := (le_stretchCost (T := T) (K := K) (s := 0) hs hy hN0.le hT hK0.le).trans hc
    by_contra h5
    rw [not_le] at h5
    have a2 : c * N < -(8 * E) * N := mul_lt_mul_of_pos_right h5 hN0
    nlinarith
  -- step 5: per unit of length
  set c₁ := c + 56 * u + 108 / K + (436 + 14 * Q) * E / N with hc₁
  have s5 : B ≤ c₁ * P := by
    have a1 : (436 + 14 * Q) * E ≤ (436 + 14 * Q) * E / N * P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 : -(8 * E) * Q ≤ c * Q := mul_le_mul_of_nonneg_right s4 hQ
    have a3 : 108 * (N / K) ≤ 108 / K * P := by
      rw [show 108 * (N / K) = 108 / K * N by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a4 : 56 * u * N ≤ 56 * u * P := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a5 : c₁ * P = c * N + c * Q + 56 * u * P + 108 / K * P + (436 + 14 * Q) * E / N * P := by rw [hc₁, hP]; ring
    rw [a5]
    linarith
  -- step 6: many blocks
  have hw := h.isWall hX₁ (sep_unitLattice τ o') (by linarith) hδ hε hδε hT hP0.le
  have s6 : ∀ M : ℕ, stretchCost Z (T + 5) K 0 (M * P) ≤ c₁ * (M * P) := by
    intro M
    refine (stretchCost_anti hZ.1 hZ.2.1 hsub _ _ _ _).trans ?_
    have a1 := h.blocks_le hX₁ (sep_unitLattice τ o') hδ hε hε1 hδε hT hP0 hN0.le hK0 le_rfl M
    have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ √3 / 2 by positivity)
    have a3 := mul_le_mul_of_nonneg_left s5 (Nat.cast_nonneg (α := ℝ) M)
    rw [stretchCost_eq]
    have a4 : (M : ℝ) * B = M * P * (√3 / 4 + (T + 5) + K / 2) - √3 / 2 * (M * R) := by rw [hB]; ring
    linarith
  have s7 := costLE_of_stretches (c := c₁) hZ (by linarith) le_rfl hK fun M => by
    refine ⟨0, (⌈M⌉₊ : ℝ) * P, ?_, s6 _⟩
    have a1 := Nat.le_ceil M
    have a2 : (⌈M⌉₊ : ℝ) * 1 ≤ ⌈M⌉₊ * P := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have e1 : c + 56 * u + 162 / K + (436 + 14 * Q) * E / N = c₁ + 54 / K := by rw [hc₁]; ring
  rw [e1]
  exact s7

/-- The choice of `δ` and `ε`. -/
theorem exists_delta {η : ℝ} (hη : 0 < η) : ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ (1 + ε) ^ 2 ≤ 1 + δ ^ 2 ∧ 56 * (δ + ε) ≤ η := by
  set δ := min 1 (η / 112) with hδ
  have h0 : 0 < δ := lt_min one_pos (by positivity)
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ η / 112 := min_le_right _ _
  have h3 : δ ^ 2 ≤ δ := by nlinarith
  have h4 : 0 < δ ^ 2 := by positivity
  refine ⟨δ, δ ^ 2 / 4, h0, h1, by positivity, by linarith, ?_, by linarith⟩
  nlinarith

/-- **The motions**: near a good tilt, slides of length at most `S` in every block bring the lattice at tilt `τ₀` to within `ε` of a lattice at tilt `τ`, raised by `δ`. -/
theorem exists_slid {τ₀ : ℝ} (hτ : GoodTilt τ₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (o : ℝ²) (δ D N : ℝ), 0 ≤ δ → δ ≤ 1 → 0 ≤ D → 0 ≤ N → ∃ r > 0, ∀ τ : ℝ, |τ - τ₀| ≤ r →
      ∃ (t : ℕ → ℝ) (φ : ℕ → ℝ² → ℝ²), Slid (unitLattice τ₀ o) (unitLattice τ 0) D N (N + (S + 4)) δ ε t φ := by
  obtain ⟨S, hS, hslide⟩ := slides_from hτ (half_pos hε)
  refine ⟨S, hS, fun o δ D N hδ hδ1 hD hN => ?_⟩
  have hW : 0 < N + D + S + 8 := by linarith
  refine ⟨ε / 2 / (N + D + S + 8), by positivity, fun τ hr => ?_⟩
  set P := N + (S + 4) with hP
  -- a site of the new lattice near the start of each block
  have hq : ∀ j : ℕ, ∃ q ∈ unitLattice τ 0, dist (!₂[(j : ℝ) * P, 0] : ℝ²) q ≤ 2 := fun j => by
    obtain ⟨q, hq, hz⟩ := exists_cell τ 0 !₂[(j : ℝ) * P, 0]
    exact ⟨q, hq, dist_of_mem_cell hz⟩
  choose q hqL hqd using hq
  have ht : ∀ j : ℕ, ∃ t : ℝ, (j * P + 2 ≤ t ∧ t ≤ j * P + 2 + S) ∧ ∃ l ∈ latVec τ₀, ‖(!₂[t, 0] : ℝ²) - (q j + !₂[0, δ] - o) - l‖ ≤ ε / 2 := fun j => by
    obtain ⟨t, h1, h2, h3⟩ := hslide (j * P + 2) (q j + !₂[0, δ] - o)
    exact ⟨t, ⟨h1, h2⟩, h3⟩
  choose t ht1 l hl hlt using ht
  refine ⟨t, fun j x => q j + rot (τ - τ₀) (x - o + l j), ?_, ?_, ?_, fun j => (ht1 j).1, fun j => ?_⟩
  · intro j p p'
    rw [dist_add_left, dist_rot, dist_add_right, dist_sub_right]
  · intro j p hp
    refine add_mem_unitLattice (hqL j) ?_
    have h1 : p - o + l j ∈ latVec τ₀ := add_mem (mem_unitLattice_iff_sub.1 hp) (hl j)
    obtain ⟨a, b, hab⟩ := h1
    rw [hab]
    refine ⟨a, b, ?_⟩
    rw [rot_add, rot_smul, rot_smul, rot_e, rot_e, show τ₀ + (τ - τ₀) = τ by ring, show τ₀ + π / 3 + (τ - τ₀) = τ + π / 3 by ring]
  · intro j x x0 x1 x2 x3
    set g := (!₂[t j, 0] : ℝ²) - (q j + !₂[0, δ] - o) - l j with hg
    set v := x - o + l j with hv
    have e1 : q j + rot (τ - τ₀) v - x - !₂[t j, -δ] = (rot (τ - τ₀) v - v) - g := by
      have e2 : (!₂[t j, -δ] : ℝ²) = !₂[t j, 0] - !₂[0, δ] := by apply ext2 <;> simp
      rw [hg, hv, e2]
      abel
    have e3 : v = x + (!₂[t j, 0] - !₂[(j : ℝ) * P, 0]) + (!₂[(j : ℝ) * P, 0] - q j) - !₂[0, δ] - g := by
      rw [hg, hv]
      abel
    have n1 : ‖x‖ ≤ N + D := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      rw [norm_sq_eq]
      nlinarith [mul_nonneg hN hD]
    have n2 : ‖(!₂[t j, 0] : ℝ²) - !₂[(j : ℝ) * P, 0]‖ ≤ S + 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      rw [norm_sq_eq]
      have := ht1 j
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith
    have n3 : ‖(!₂[(j : ℝ) * P, 0] : ℝ²) - q j‖ ≤ 2 := by
      rw [← dist_eq_norm]
      exact hqd j
    have n4 : ‖(!₂[0, δ] : ℝ²)‖ ≤ 1 := by
      refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
      rw [norm_sq_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith
    have n5 : ‖v‖ ≤ N + D + S + 8 := by
      rw [e3]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _).trans ?_
      have := hlt j
      linarith
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have n6 : ‖rot (τ - τ₀) v - v‖ ≤ ε / 2 := by
      refine (norm_rot_sub_le _ _).trans ?_
      calc |τ - τ₀| * ‖v‖ ≤ ε / 2 / (N + D + S + 8) * (N + D + S + 8) := mul_le_mul hr n5 (norm_nonneg _) (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ hW.ne'
    have := hlt j
    linarith
  · have := (ht1 j).2
    rw [hP] at this ⊢
    linarith

end Rep

/-- **The heart of Lemma 4.4**: a good finite stretch at a good tilt gives walls at all near tilts. -/
theorem repeatWall : RepeatWall := by
  intro τ₀ hτ
  refine ⟨162, fun η hη => ?_⟩
  obtain ⟨δ, ε, hδ, hδ1, hε, hε1, hδε, hη1⟩ := Rep.exists_delta hη
  obtain ⟨S, hS, hslid⟩ := Rep.exists_slid hτ hε hε1
  refine ⟨436 + 14 * (S + 4), by positivity, fun T K N c o X hT hK hN hs hy hl hc => ?_⟩
  obtain ⟨r, hr, h⟩ := hslid o δ (T + 5 + K) N hδ.le hδ1 (by linarith) (by linarith)
  refine ⟨r, hr, fun τ hτr => ?_⟩
  obtain ⟨t, φ, hsl⟩ := h τ hτr
  have hX₁ := Rep.isWall_pieceWall hs hy (sep_unitLattice τ₀ o) hT (by linarith) hl
  have hZ := hsl.isWall hX₁ (sep_unitLattice τ 0) (by linarith) hδ.le hε.le hδε hT (by linarith)
  refine ⟨_, ⟨0, _, Rep.costLE_blocks hT (by linarith) hN (by linarith) hs hy hl hc hδ.le hε.le hε1 hδε hsl hZ subset_rfl⟩, ?_⟩
  linarith

end

end E99Hoop
