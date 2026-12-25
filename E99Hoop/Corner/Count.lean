module

public import E99Hoop.Corner.Final
public import E99Hoop.Corner.Rows

@[expose] public section

/-!
# E99Hoop, Section 1.9: counting sides and blocks (Lean push HCORNER)

* `sum_blocks`: a sum over `T B` sides, block by block.
* `eta_le`: a thickening of `Z` with small measure in a period has a small radius.
* `finite_window`, `card_near_le`: at most `z₁ (2 (η + ε) R + 1)` sides of the cell have a normal within `η` of `Z`.
* `card_window_ge`: at least `w R / (4 B) - 1` blocks of `B` sides start with a normal in `[θ₀ - w/2, θ₀ + w/2]` (mod a full turn).
-/

open scoped EuclideanGeometry
open scoped Classical
open MeasureTheory

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

namespace Count

theorem sum_blocks (f : ℕ → ℕ) (B T : ℕ) : ∑ i ∈ Finset.range (T * B), f i = ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range B, f (t * B + j) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- A set of natural numbers in a real interval. -/
theorem card_le_window {S : Finset ℕ} {lo hi : ℝ} (hlh : lo ≤ hi) (hS : ∀ i ∈ S, lo ≤ (i : ℝ) ∧ (i : ℝ) ≤ hi) : (S.card : ℝ) ≤ hi - lo + 1 := by
  have h1 := card_le_of_growth (S := S) (f := fun i => (i : ℝ)) (c := 1) one_pos hlh (fun i _ j _ _ => by simp) hS
  rwa [div_one] at h1

theorem exists_shift_mem {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) {z : ℝ} (hz : z ∈ Z) :
    ∃ k : ℤ, z + k * (2 * Real.pi) ∈ Z ∧ 0 ≤ z + k * (2 * Real.pi) ∧ z + k * (2 * Real.pi) < 2 * Real.pi := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z 0
  rw [zsmul_eq_mul] at hk
  exact ⟨k, (mem_add_int_mul hZper k z).1 hz, hk.1, by linarith [hk.2]⟩

theorem eta_le {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (hne : Z.Nonempty) {η δ : ℝ} (hη : 0 < η) (hδ : δ < 1)
    (h : volume.real (Metric.thickening η Z ∩ Set.Icc 0 (2 * Real.pi)) ≤ δ) : η ≤ δ := by
  have hpi := Real.pi_gt_three
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨k, hz, h0, h1⟩ := exists_shift_mem hZper hz₀
  set z := z₀ + k * (2 * Real.pi)
  set η' := min η 1 with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη'2 : η' ≤ η := min_le_left _ _
  have hfin : volume (Metric.thickening η Z ∩ Set.Icc 0 (2 * Real.pi)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
  have key : η' ≤ δ := by
    rcases le_total z Real.pi with h2 | h2
    · have hsub : Set.Ico z (z + η') ⊆ Metric.thickening η Z ∩ Set.Icc 0 (2 * Real.pi) := by
        intro x hx
        refine ⟨Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩, by linarith [hx.1], by linarith [hx.2]⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      have h3 := measureReal_mono hsub hfin
      rw [Real.volume_real_Ico_of_le (by linarith)] at h3
      linarith
    · have hsub : Set.Ioc (z - η') z ⊆ Metric.thickening η Z ∩ Set.Icc 0 (2 * Real.pi) := by
        intro x hx
        refine ⟨Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩, by linarith [hx.1], by linarith [hx.2]⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      have h3 := measureReal_mono hsub hfin
      rw [Real.volume_real_Ioc_of_le (by linarith)] at h3
      linarith
  rcases min_choice η 1 with h3 | h3
  · rw [← h3]
    exact key
  · rw [hη', h3] at key
    linarith

/-- `Z` is finite in every bounded window; here `[-1, 14]`. -/
theorem finite_window {Z : Set ℝ} (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) :
    (Z ∩ Set.Icc (-1) 14).Finite := by
  have hpi := Real.pi_gt_three
  have hfin : (⋃ k ∈ Set.Icc (-3 : ℤ) 3, (fun x : ℝ => x - k * (2 * Real.pi)) '' (Z ∩ Set.Icc 0 (2 * Real.pi))).Finite :=
    (Set.finite_Icc (-3 : ℤ) 3).biUnion fun k _ => hZ.image _
  refine hfin.subset ?_
  rintro x ⟨hx, hx1, hx2⟩
  obtain ⟨k, h1, h2, h3⟩ := exists_shift_mem hZper hx
  have h4 : -3 ≤ k := by
    by_contra hc
    have h5 : (k : ℝ) ≤ -4 := by exact_mod_cast (by omega : k ≤ -4)
    nlinarith
  have h5 : k ≤ 3 := by
    by_contra hc
    have h6 : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
    nlinarith
  exact Set.mem_biUnion (Set.mem_Icc.2 ⟨h4, h5⟩) ⟨x + k * (2 * Real.pi), ⟨h1, h2, h3.le⟩, by ring⟩

variable {X : Finset ℝ²} {o : ℝ²} {R ε : ℝ} {v : ℕ → ℝ²} {φ : ℕ → ℝ}

theorem angle_near (w : Walk X o R ε v φ) {i : ℕ} (hi : i ≤ 2 * X.card) : |φ i - φ 0 - i / R| ≤ ε := by
  have h1 := w.lin 0 i (Nat.zero_le _) (by omega)
  simpa using h1

theorem card_near (w : Walk X o R ε v φ) : |2 * Real.pi - X.card / R| ≤ ε := by
  have h1 := angle_near w (show X.card ≤ 2 * X.card by omega)
  have h2 := w.per_φ 0
  rw [zero_add] at h2
  rwa [h2, add_sub_cancel_left] at h1

/-- Few sides have a normal near `Z`. -/
theorem card_near_le (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {Z : Set ℝ} {F : Finset ℝ} (hF : ∀ z ∈ Z, -1 ≤ z → z ≤ 14 → z ∈ F)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1) :
    (((Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening η Z)).card : ℝ) ≤ F.card * (2 * (η + ε) * R + 1) := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsub : (Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening η Z) ⊆
      F.biUnion (fun z => (Finset.range X.card).filter (fun i => |φ i - z| < η)) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨z, hz, hzi⟩ := Metric.mem_thickening_iff.1 h2
    rw [Real.dist_eq] at hzi
    have h3 := abs_lt.1 hzi
    have h4 := w.mono (Nat.zero_le i)
    have h5 := w.mono (Finset.mem_range.1 h1).le
    have h6 := w.per_φ 0
    rw [zero_add] at h6
    have h7 := w.start
    exact Finset.mem_biUnion.2 ⟨z, hF z hz (by linarith [h7.1]) (by linarith [h7.2]), Finset.mem_filter.2 ⟨h1, hzi⟩⟩
  have h1 : (((Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening η Z)).card : ℝ) ≤
      ∑ z ∈ F, (((Finset.range X.card).filter (fun i => |φ i - z| < η)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine h1.trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  have h2 := card_le_window (S := (Finset.range X.card).filter (fun i => |φ i - z| < η)) (lo := (z - φ 0 - (η + ε)) * R) (hi := (z - φ 0 + (η + ε)) * R)
    (mul_le_mul_of_nonneg_right (by linarith) hR.le) ?_
  · calc _ ≤ _ := h2
      _ = _ := by ring
  · intro i hi
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hi
    have h5 := abs_le.1 (angle_near w (show i ≤ 2 * X.card by have := Finset.mem_range.1 h3; omega))
    have h6 := abs_lt.1 h4
    constructor
    · rw [← le_div_iff₀ hR]
      linarith [h5.1, h5.2, h6.1, h6.2]
    · rw [← div_le_iff₀ hR]
      linarith [h5.1, h5.2, h6.1, h6.2]

/-- Many blocks start with a normal in a given window. -/
theorem card_window_ge (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {B : ℕ} (hB : 0 < B) {θ₀ ω : ℝ} (hω : 0 < ω) (hω1 : ω < Real.pi / 4)
    (hsm : 3 * ε + B / R ≤ ω / 4) :
    ω * R / (4 * B) - 1 ≤ (((Finset.range (X.card / B)).filter
      (fun t => ∃ k : ℤ, φ (t * B) + k * (2 * Real.pi) ∈ Set.Icc (θ₀ - ω / 2) (θ₀ + ω / 2))).card : ℝ) := by
  have hpi := Real.pi_pos
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ₀ (φ 0)
  rw [zsmul_eq_mul] at hk
  obtain ⟨x, hx0, hx1, hx2, hx3⟩ : ∃ x : ℝ, 0 ≤ x ∧ x + ω / 2 ≤ 2 * Real.pi ∧ θ₀ - ω / 2 ≤ x + φ 0 - k * (2 * Real.pi) ∧
      x + ω / 2 + φ 0 - k * (2 * Real.pi) ≤ θ₀ + ω / 2 := by
    rcases le_total Real.pi (θ₀ + k * (2 * Real.pi) - φ 0) with h1 | h1
    · exact ⟨θ₀ + k * (2 * Real.pi) - φ 0 - ω / 2, by linarith, by linarith [hk.2], by linarith, by linarith⟩
    · exact ⟨θ₀ + k * (2 * Real.pi) - φ 0, by linarith [hk.1], by linarith, by linarith, by linarith⟩
  set lo := (x + ε) * R / B with hlo
  set up := (x + ω / 2 - 2 * ε - B / R) * R / B with hup
  have hBR : 0 < B / R := by positivity
  have hup0 : 0 ≤ up := by
    rw [hup]
    apply div_nonneg (mul_nonneg _ hR.le) hB0.le
    linarith
  have hsub : Finset.Icc ⌈lo⌉₊ ⌊up⌋₊ ⊆ (Finset.range (X.card / B)).filter
      (fun t => ∃ k : ℤ, φ (t * B) + k * (2 * Real.pi) ∈ Set.Icc (θ₀ - ω / 2) (θ₀ + ω / 2)) := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
    have h3 : lo ≤ t := (Nat.le_ceil lo).trans (by exact_mod_cast h1)
    have h4 : (t : ℝ) ≤ up := (Nat.le_floor_iff hup0).1 h2
    have h5 : x + ε ≤ (t * B : ℕ) / R := by
      rw [le_div_iff₀ hR]
      rw [hlo, div_le_iff₀ hB0] at h3
      push_cast
      exact h3
    have h6 : ((t * B : ℕ) : ℝ) / R ≤ x + ω / 2 - 2 * ε - B / R := by
      rw [div_le_iff₀ hR]
      rw [hup, le_div_iff₀ hB0] at h4
      push_cast
      exact h4
    have h7 := abs_le.1 (card_near w)
    have h8 : (t + 1) * B ≤ X.card := by
      have h9 : (((t + 1) * B : ℕ) : ℝ) / R ≤ X.card / R := by
        have h10 : (((t + 1) * B : ℕ) : ℝ) / R = ((t * B : ℕ) : ℝ) / R + B / R := by
          push_cast
          ring
        rw [h10]
        linarith [h7.2]
      have h11 := (div_le_div_iff_of_pos_right hR).1 h9
      exact_mod_cast h11
    have h9 := abs_le.1 (angle_near w (show t * B ≤ 2 * X.card by nlinarith))
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Nat.le_div_iff_mul_le hB).2 h8), -k, ?_⟩
    push_cast
    constructor
    · linarith [h9.1]
    · linarith [h9.2]
  have h1 : ((Finset.Icc ⌈lo⌉₊ ⌊up⌋₊).card : ℝ) ≤ _ := Nat.cast_le.2 (Finset.card_le_card hsub)
  refine le_trans ?_ h1
  rw [Nat.card_Icc]
  have h2 : (⌊up⌋₊ : ℝ) + 1 - ⌈lo⌉₊ ≤ ((⌊up⌋₊ + 1 - ⌈lo⌉₊ : ℕ) : ℝ) := by
    have h3 : ⌊up⌋₊ + 1 ≤ (⌊up⌋₊ + 1 - ⌈lo⌉₊) + ⌈lo⌉₊ := by omega
    have h4 : ((⌊up⌋₊ + 1 : ℕ) : ℝ) ≤ (((⌊up⌋₊ + 1 - ⌈lo⌉₊) + ⌈lo⌉₊ : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  have h3 := Nat.lt_floor_add_one up
  have h4 := Nat.ceil_lt_add_one (show 0 ≤ lo by positivity)
  have h5 : ω * R / (4 * B) ≤ up - lo := by
    have h6 : up - lo = (ω / 2 - 3 * ε - B / R) * R / B := by
      rw [hup, hlo]
      ring
    rw [h6]
    have h7 : ω * R / (4 * B) = ω / 4 * R / B := by
      field_simp
    rw [h7]
    apply div_le_div_of_nonneg_right _ hB0.le
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  linarith

end Count

end E99Hoop.Corner
