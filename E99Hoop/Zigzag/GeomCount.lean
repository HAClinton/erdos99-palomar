module

public import E99Hoop.Zigzag.GeomBase
public import E99Hoop.Zigzag.WallCount

@[expose] public section

/-!
# The count of a wall made of equal periods (Lean push HZIG, helper E)

* `eRim_le_of_periods`: let the uncovered set lie in the union of sets `Z i`, `i ∈ ℤ`, let `n` points of `W` belong to each `i`, both within `E` of the abscissa `i M`, and let the
  area of `Z i` be at most `√3/2·n + B`. Then `eRim τ ≤ B / M`.

The periods that a long stretch `[0, N]` cuts are at most `4E/M + 2` in number, so they cost a constant. From `wallCount` (helper D).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

namespace Ge

noncomputable section

variable {τ : ℝ} {P₀ P₁ : Set ℝ²} {g : ℝ² → ℝ} {W : Set ℝ²} {D : ℝ}

/-- **The count of a wall made of equal periods.** -/
theorem eRim_le_of_periods (h0 : Exchange.Tile 0 P₀) (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h1 : Exchange.Tile τ P₁) (hS : SawData g W D) {M E B : ℝ} {n : ℕ}
    (hM : 0 < M) (hE : 0 ≤ E) (hB : 0 ≤ B) (Z : ℤ → Set ℝ²) (w : ℤ → Finset ℝ²) (hW : ∀ i, ∀ x ∈ w i, x ∈ W) (hn : ∀ i, (w i).card = n)
    (hd : ∀ i j, i ≠ j → Disjoint (w i) (w j)) (hw : ∀ i, ∀ x ∈ w i, |x 0 - i * M| ≤ E) (hZ : ∀ z ∈ unc τ P₀ P₁ g W, ∃ i, z ∈ Z i)
    (hZw : ∀ i, ∀ z ∈ Z i, |z 0 - i * M| ≤ E) (hZv : ∀ i, volume (Z i) ≤ ENNReal.ofReal (√3 / 2 * n + B)) : eRim τ ≤ B / M := by
  classical
  set u : ℝ := √3 / 2 * n with hu
  have hu0 : 0 ≤ u := by positivity
  set q : ℝ := 2 * (E / M) + 1 with hq
  have hEM : 0 ≤ E / M := by positivity
  refine wallCount τ P₀ P₁ g W D (B / M) (q * (u + B) + u * q) h0 hP h1 hS fun N hN => ?_
  have hNM : 0 ≤ N / M := by positivity
  set R : Finset ℤ := Finset.Icc ⌈-(E / M)⌉ ⌊N / M + E / M⌋ with hR
  set I : Finset ℤ := Finset.Ico ⌈E / M⌉ ⌈N / M - E / M⌉ with hI
  have cR : (R.card : ℝ) ≤ N / M + q := by
    have a1 : ((⌊N / M + E / M⌋ + 1 - ⌈-(E / M)⌉ : ℤ) : ℝ) ≤ N / M + q := by
      push_cast
      linarith [Int.floor_le (N / M + E / M), Int.le_ceil (-(E / M))]
    have a2 : ((R.card : ℤ) : ℝ) = ((max (⌊N / M + E / M⌋ + 1 - ⌈-(E / M)⌉) 0 : ℤ) : ℝ) := by rw [hR, Int.card_Icc, Int.toNat_eq_max]
    rw [Int.cast_natCast] at a2
    rw [a2, Int.cast_max, Int.cast_zero]
    exact max_le a1 (by linarith)
  have cI : N / M - q ≤ (I.card : ℝ) := by
    have a1 : N / M - q ≤ ((⌈N / M - E / M⌉ - ⌈E / M⌉ : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil (N / M - E / M), Int.ceil_lt_add_one (E / M)]
    have a2 : ((I.card : ℤ) : ℝ) = ((max (⌈N / M - E / M⌉ - ⌈E / M⌉) 0 : ℤ) : ℝ) := by rw [hI, Int.card_Ico, Int.toNat_eq_max]
    rw [Int.cast_natCast] at a2
    rw [a2, Int.cast_max]
    exact a1.trans (le_max_left _ _)
  -- the area
  have hsub : unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N} ⊆ ⋃ i ∈ R, Z i := by
    rintro z ⟨hz, h2, h3⟩
    obtain ⟨i, hi⟩ := hZ z hz
    obtain ⟨h4, h5⟩ := abs_le.1 (hZw i z hi)
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, hi⟩
    · rw [← neg_div, div_le_iff₀ hM]; linarith
    · rw [← add_div, le_div_iff₀ hM]; linarith
  have area : volume.real (unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N}) ≤ R.card * (u + B) := by
    have a1 : volume (unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N}) ≤ ENNReal.ofReal (R.card * (u + B)) := by
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hZv i).trans ?_))
      rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) a1
  -- the points
  have fW : {p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.Finite := by
    refine (rect_finite hS.sep 0 N (-D) 0).subset ?_
    rintro p ⟨hp, h2, h3⟩
    exact ⟨hp, ⟨h2, h3.le⟩, by linarith [hS.high p hp], by linarith [hS.deep p hp]⟩
  have pts : (I.card * n : ℕ) ≤ {p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard := by
    have a1 : (I.biUnion w).card = I.card * n := by
      rw [Finset.card_biUnion fun i _ j _ hij => hd i j hij, Finset.sum_congr rfl fun i _ => hn i, Finset.sum_const, smul_eq_mul]
    rw [← a1, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx => ?_) fW
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    obtain ⟨h4, h5⟩ := abs_le.1 (hw i x hx)
    obtain ⟨h6, h7⟩ := Finset.mem_Ico.1 hi
    have h8 := Int.ceil_le.1 h6
    have h9 := Int.lt_ceil.1 h7
    rw [div_le_iff₀ hM] at h8
    rw [← sub_div, lt_div_iff₀ hM] at h9
    exact ⟨hW i x hx, by linarith, by linarith⟩
  have pts' : (I.card : ℝ) * n ≤ ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) := by exact_mod_cast pts
  have b1 := mul_le_mul_of_nonneg_right cR (show 0 ≤ u + B by linarith)
  have b2 := mul_le_mul_of_nonneg_left pts' (show 0 ≤ √3 / 2 by positivity)
  have b3 := mul_le_mul_of_nonneg_right cI hu0
  have b4 : √3 / 2 * (I.card * n) = I.card * u := by rw [hu]; ring
  have b5 : B / M * N = N / M * B := by ring
  rw [b4] at b2
  rw [b5]
  linarith

end

end Ge

end Zigzag

end E99Hoop
