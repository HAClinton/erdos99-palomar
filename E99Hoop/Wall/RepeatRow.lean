module

public import E99Hoop.Wall.Repeat
public import E99Hoop.Wall.Measurable

@[expose] public section

/-!
# The finite form of the rim structures at exactly 30°: `RowFinite`

At 30° the lattice has the period `√3` along the wall. The integers are dense modulo `√3`, with bounded gaps (`Rep.exists_int_slide`); so integer slides, which keep the
unit row, bring the lattice back to itself up to `ε`. The blocks of `RepeatCore.lean` then stand over the same lattice lowered by `δ`, and the whole row is added.

* `Rep.rowRepeat`: a finite piece with the row, of cost `c·N`, gives a rim structure at 30° of cost at most `c + η + 162/K + S(T + K + 1)/N`.
* `rowFinite_of (hb : WallPacking) : RowFinite`.
* `measurable_w_of_packing`, `wallFinite_of_packing`: `Measurable.lean` with `repeatWall` put in, so that `WallPacking` is the only hypothesis left.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

namespace Rep

/-- **Integers near multiples of `√3`** have bounded gaps. -/
theorem exists_int_slide {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ : ℝ, ∃ n k : ℤ, t₀ ≤ n ∧ (n : ℝ) ≤ t₀ + S ∧ |(k : ℝ) * √3 - n| ≤ ε := by
  have h3 : (1 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h30 : 0 < √3 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (1 / ε))
  have hm1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hmε : 1 / ε < m := (le_max_right _ _).trans_lt hm
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le √3 hm0
  set u : ℝ := j - k * √3 with hu
  have hu1 : |u| ≤ 1 / ((m : ℝ) + 1) := by
    rw [hu, abs_sub_comm]
    exact hjk
  have huε : |u| ≤ ε := by
    refine hu1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at hmε
    nlinarith
  have hu2 : |u| ≤ 1 / 2 := by
    refine hu1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hu0 : u ≠ 0 := by
    intro h
    have hirr : Irrational √3 := by
      have := Nat.Prime.irrational_sqrt Nat.prime_three
      simpa using this
    refine hirr ⟨(j : ℚ) / k, ?_⟩
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    push_cast
    rw [div_eq_iff hk]
    linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hj : (0 : ℝ) < j := by
    have h1 := (abs_le.1 hu2).1
    nlinarith
  have hau : 0 < |u| := abs_pos.2 hu0
  refine ⟨1 + (√3 / |u|) * j, by positivity, fun t₀ => ?_⟩
  set a : ℝ := ⌈t₀⌉ - ⌊(⌈t₀⌉ : ℝ) / √3⌋ * √3 with ha
  have a0 : 0 ≤ a := by
    have := Int.floor_le ((⌈t₀⌉ : ℝ) / √3)
    rw [le_div_iff₀ h30] at this
    linarith
  have a1 : a < √3 := by
    have := Int.lt_floor_add_one ((⌈t₀⌉ : ℝ) / √3)
    rw [div_lt_iff₀ h30] at this
    linarith
  have c0 := Int.le_ceil t₀
  have c1 := (Int.ceil_lt_add_one t₀).le
  -- `i` steps of `j`, at most `√3/|u|`, bring the remainder within `|u|` of a multiple of `√3`
  have step : ∀ (i : ℕ) (b : ℤ), (i : ℝ) ≤ √3 / |u| → |a + i * u - b * √3| ≤ |u| →
      ∃ n k : ℤ, t₀ ≤ n ∧ (n : ℝ) ≤ t₀ + (1 + √3 / |u| * j) ∧ |(k : ℝ) * √3 - n| ≤ ε := by
    intro i b hi hb
    refine ⟨⌈t₀⌉ + i * j, ⌊(⌈t₀⌉ : ℝ) / √3⌋ + i * k + b, ?_, ?_, ?_⟩
    · push_cast
      have : 0 ≤ (i : ℝ) * j := by positivity
      linarith
    · push_cast
      have := mul_le_mul_of_nonneg_right hi hj.le
      linarith
    · rw [abs_sub_comm]
      refine le_trans (le_of_eq ?_) (hb.trans huε)
      congr 1
      rw [ha, hu]
      push_cast
      ring
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · have e1 : |u| = -u := abs_of_neg hneg
    have f0 := Nat.floor_le (show 0 ≤ a / |u| by positivity)
    have f1 := Nat.lt_floor_add_one (a / |u|)
    refine step ⌊a / |u|⌋₊ 0 (f0.trans (div_le_div_of_nonneg_right a1.le hau.le)) ?_
    rw [le_div_iff₀ hau] at f0
    rw [div_lt_iff₀ hau] at f1
    rw [e1] at f0 f1 ⊢
    rw [Int.cast_zero, zero_mul, sub_zero, abs_le]
    constructor <;> linarith
  · have e1 : |u| = u := abs_of_pos hpos
    have f0 := Nat.floor_le (show 0 ≤ (√3 - a) / |u| from div_nonneg (by linarith) hau.le)
    have f1 := Nat.lt_floor_add_one ((√3 - a) / |u|)
    refine step ⌊(√3 - a) / |u|⌋₊ 1 (f0.trans (div_le_div_of_nonneg_right (by linarith) hau.le)) ?_
    rw [le_div_iff₀ hau] at f0
    rw [div_lt_iff₀ hau] at f1
    rw [e1] at f0 f1 ⊢
    rw [Int.cast_one, one_mul, abs_le]
    constructor <;> linarith

/-- The multiples of `(√3, 0)` are vectors of the lattice at 30°. -/
theorem sqrt3_mem_latVec (k : ℤ) : (!₂[(k : ℝ) * √3, 0] : ℝ²) ∈ latVec (π / 6) := by
  refine ⟨2 * k, -k, ?_⟩
  have h1 : π / 6 + π / 3 = π / 2 := by ring
  rw [h1]
  apply ext2
  · simp [Real.cos_pi_div_six]
    ring
  · simp [Real.sin_pi_div_six]
    ring

/-- The motions at exactly 30°, with integer slides. -/
theorem exists_slid_row {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (o : ℝ²) (δ D N : ℝ), 0 ≤ N → ∃ (t : ℕ → ℝ) (φ : ℕ → ℝ² → ℝ²),
      Slid (unitLattice (π / 6) o) (unitLattice (π / 6) (o + !₂[0, -δ])) D N (N + (S + 4)) δ ε t φ ∧ ∀ j, ∃ m : ℤ, t j = m := by
  obtain ⟨S, hS, h⟩ := exists_int_slide hε
  refine ⟨S, hS, fun o δ D N hN => ?_⟩
  set P := N + (S + 4) with hP
  choose n k h1 h2 h3 using fun j : ℕ => h (j * P + 2)
  refine ⟨fun j => n j, fun j x => x + (!₂[(k j : ℝ) * √3, 0] + !₂[0, -δ]), ⟨?_, ?_, ?_, h1, ?_⟩, fun j => ⟨n j, rfl⟩⟩
  · intro j p q
    exact dist_add_right _ _ _
  · intro j p hp
    rw [mem_unitLattice_iff_sub] at hp ⊢
    have h4 : p + (!₂[(k j : ℝ) * √3, 0] + !₂[0, -δ]) - (o + !₂[0, -δ]) = p - o + !₂[(k j : ℝ) * √3, 0] := by abel
    rw [h4]
    exact add_mem hp (sqrt3_mem_latVec (k j))
  · intro j p _ _ _ _
    have h4 : p + (!₂[(k j : ℝ) * √3, 0] + !₂[0, -δ]) - p - !₂[(n j : ℝ), -δ] = !₂[(k j : ℝ) * √3 - n j, 0] := by
      apply ext2 <;> simp
    rw [h4]
    refine abs_le_of_sq_le_sq' ?_ hε.le |>.2
    rw [norm_sq_eq]
    have h5 := sq_le_sq' (abs_le.1 (h3 j)).1 (abs_le.1 (h3 j)).2
    simpa using h5
  · intro j
    have := h2 j
    rw [hP] at this ⊢
    linarith

/-- **The finite pieces that carry the row, repeated at 30°.** -/
theorem rowRepeat {η : ℝ} (hη : 0 < η) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (T K N c : ℝ) (o : ℝ²) (X : Set ℝ²), 0 ≤ T → 5 ≤ K → 1 ≤ N → Sep X → (∀ p ∈ X, p 1 ≤ 0) →
      (∀ m : ℤ, 0 ≤ (m : ℝ) → (m : ℝ) < N → (!₂[(m : ℝ), 0] : ℝ²) ∈ X) →
      (∀ p : ℝ², 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice (π / 6) o)) → stretchCost X T K 0 N ≤ c * N →
      ∃ c' ∈ rimCosts (π / 6), c' ≤ c + η + 162 / K + S * (T + K + 1) / N := by
  obtain ⟨δ, ε, hδ, hδ1, hε, hε1, hδε, hη1⟩ := exists_delta hη
  obtain ⟨S, hS, hslid⟩ := exists_slid_row hε
  refine ⟨436 + 14 * (S + 4), by positivity, fun T K N c o X hT hK hN hs hy hrow hl hc => ?_⟩
  obtain ⟨t, φ, hsl, ht⟩ := hslid o δ (T + 5 + K) N (by linarith)
  have hX₁ := isWall_pieceWall hs hy (sep_unitLattice (π / 6) o) hT (by linarith) hl
  have hZ := hsl.isWall_row hX₁ (sep_unitLattice (π / 6) _) (by linarith) hδ.le hε.le hδε hT (by linarith) ht (by
    intro x hx x1 x2 x3 m m0 m1 hne
    refine hs x ?_ _ (hrow m m0 m1) hne
    rcases hx with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · exact (hl x (by linarith) (by linarith) (by linarith) h2).2 h1)
  refine ⟨_, ⟨_, _, fun m => Or.inr ⟨m, rfl⟩, costLE_blocks hT (by linarith) hN (by linarith) hs hy hl hc hδ.le hε.le hε1 hδε hsl hZ
    Set.subset_union_left⟩, ?_⟩
  linarith

end Rep

/-- **`RowFinite`**: every finite wall at exactly 30° that carries the unit row costs at least `c_* - δ` per unit of length, up to a constant times its depth. -/
theorem rowFinite_of (hb : WallPacking) : RowFinite := by
  intro δ hδ
  obtain ⟨S, hS0, hS⟩ := Rep.rowRepeat (half_pos hδ)
  refine ⟨max 5 (324 / δ), S + |cStar| + 8, fun N K T o X hN hK hK0 hT hs hy hrow hl => ?_⟩
  have hK5 : 5 ≤ K := (le_max_left _ _).trans hK0
  have hP : 1 ≤ T + K + 1 := by linarith
  have hw := le_abs_self cStar
  rcases le_or_gt 1 N with hN1 | hN1
  · obtain ⟨c', hc', hle⟩ := hS T K N (stretchCost X T K 0 N / N) o X hT hK5 hN1 hs hy hrow hl (div_mul_cancel₀ _ hN.ne').ge
    have h1 : cStar ≤ c' := csInf_le ((hb.bddBelow (π / 6)).mono (rimCosts_subset _)) hc'
    have h2 : 162 / K ≤ δ / 2 := by
      have h3 := (le_max_right 5 (324 / δ)).trans hK0
      rw [div_le_iff₀ hδ] at h3
      rw [div_le_iff₀ hK]
      linarith
    have h3 : cStar - δ ≤ (stretchCost X T K 0 N + S * (T + K + 1)) / N := by
      rw [add_div]
      linarith
    rw [le_div_iff₀ hN] at h3
    have h4 : 0 ≤ (|cStar| + 8) * (T + K + 1) := by positivity
    linarith
  · have h1 := Rep.le_stretchCost (s := 0) hs hy hN.le hT hK.le
    have h2 : (cStar - δ) * N ≤ |cStar| * (T + K + 1) := by
      have h3 : cStar * N ≤ |cStar| * N := mul_le_mul_of_nonneg_right hw hN.le
      have h4 : |cStar| * N ≤ |cStar| * (T + K + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      nlinarith [mul_pos hδ hN]
    have h3 : 4 * (N + 1) * (T + K + 1) ≤ 8 * (T + K + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 0 ≤ S * (T + K + 1) := by positivity
    linarith

/-- **`w` is measurable**, from `WallPacking` alone. -/
theorem measurable_w_of_packing (hb : WallPacking) : Measurable w := measurable_w repeatWall hb

/-- **`WallFinite`**, from `WallPacking` alone. -/
theorem wallFinite_of_packing (hb : WallPacking) : WallFinite := wallFinite_of repeatWall hb

end

end E99Hoop
