module

public import E99Hoop.Rim.FlatRun

@[expose] public section

/-!
# Lemma 6.2 for runs that are short against `√D` (Lean push HFLAT, helper C)

**`shortRun : ShortRun`**, from `flatRun : FlatRun` with `h := ι`. A run of `N ≤ s₀ √D` sides that turns by at most `K N/D` stays within `N · K N/D ≤ |K| s₀²` of its chord
(`exists_chord`), and all its sides are within `η/N` of the direction of the chord.

Used: `Rim/FlatRun.lean`, `Rim/Hull.lean` (`exists_angle`), `IsAngles.le_inner_chord` (push HPOLY).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace Rim

namespace Fr

noncomputable section

variable {A : Finset ℝ²}

/-- **The chord of a run that turns little**: its direction is between those of the sides, up to a small `δ`, and the corners are near it. -/
theorem exists_chord (H : RimData A) {a : ℤ} {N : ℕ} (hN1 : 1 ≤ N) {δ T : ℝ} (hδ : 0 < δ) (hT : H.turn a N + δ ≤ T) (hT1 : T ≤ 1) :
    ∃ β d : ℝ, 0 < d ∧ H.c (a + N) - H.c a = d • e β ∧ (∀ i, a ≤ i → i < a + N → |H.α i - β| ≤ T) ∧
      ∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ N * T := by
  have hpi := Real.pi_gt_three
  have hrun : ∀ i, a ≤ i → i < a + N → H.α a ≤ H.α i ∧ H.α i ≤ H.α (a + N - 1) := fun i h1 h2 =>
    ⟨H.α_mono.monotone h1, H.α_mono.monotone (by omega)⟩
  have hturn : H.turn a N = H.α (a + N - 1) - H.α a := rfl
  rw [hturn] at hT
  have hle := (hrun a le_rfl (by omega)).2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  -- the chord is on the left of the direction `α a - δ` and on the right of the last side
  have k1 := H.angles.le_inner_chord (e (H.α a - δ + π / 2)) (Real.sin δ) a N fun i i1 i2 => by
    obtain ⟨h1, h2⟩ := hrun i i1 i2
    rw [inner_normal, cross_e_e]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have k2 := H.angles.le_inner_chord (-e (H.α (a + N - 1) + π / 2)) 0 a N fun i i1 i2 => by
    obtain ⟨h1, h2⟩ := hrun i i1 i2
    rw [inner_neg_right, inner_normal, cross_e_e, ← Real.sin_neg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  change _ ≤ inner ℝ (H.c (a + N) - H.c a) _ at k1 k2
  rw [inner_normal] at k1
  rw [mul_zero, inner_neg_right, inner_normal, ← cross_swap] at k2
  obtain ⟨d, hd, β, b1, b2, hβ⟩ := exists_angle (by linarith) (by linarith) (lt_of_lt_of_le (mul_pos hN0 hsinδ) k1) k2
  have hang : ∀ i, a ≤ i → i < a + N → |H.α i - β| ≤ T := fun i i1 i2 => by
    obtain ⟨h1, h2⟩ := hrun i i1 i2
    rw [abs_le]
    constructor <;> linarith
  refine ⟨β, d, hd, hβ, hang, fun i i1 i2 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = a + n := ⟨(i - a).toNat, by omega⟩
  have hn : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
  have hT0 : 0 ≤ T := by linarith
  have hnT : (n : ℝ) * T ≤ N * T := mul_le_mul_of_nonneg_right hn hT0
  have hsin : ∀ j, a ≤ j → j < a + n → |Real.sin (H.α j - β)| ≤ T := fun j j1 j2 => (Real.abs_sin_le_abs).trans (hang j j1 (by omega))
  have m1 := H.angles.le_inner_chord (e (β + π / 2)) (-T) a n fun j j1 j2 => by
    rw [inner_normal, cross_e_e]
    exact (abs_le.1 (hsin j j1 j2)).1
  have m2 := H.angles.le_inner_chord (-e (β + π / 2)) (-T) a n fun j j1 j2 => by
    rw [inner_neg_right, inner_normal, cross_e_e]
    linarith [(abs_le.1 (hsin j j1 j2)).2]
  change _ ≤ inner ℝ (H.c (a + n) - H.c a) _ at m1 m2
  rw [inner_normal] at m1
  rw [inner_neg_right, inner_normal] at m2
  rw [abs_le]
  constructor <;> linarith

/-- The direction of the lattice, against the chord in place of the side `i`. -/
theorem tilt_chord {θ β τ α x y : ℝ} (h1 : tiltDist τ (α - θ) ≤ x) (h2 : |α - β| ≤ y) : tiltDist θ (β - τ) ≤ x + y := by
  have h3 : tiltDist θ (β - τ) = tiltDist τ (β - θ) := by
    unfold tiltDist
    congr 2
    ring
  rw [h3]
  refine (tiltDist_triangle τ (α - θ) (β - θ)).trans (add_le_add h1 ((tiltDist_le_abs _ _).trans ?_))
  rwa [show α - θ - (β - θ) = α - β by ring]

/-- How short the run has to be. -/
theorem exists_short {η : ℝ} (hη : 0 < η) (K : ℝ) : ∃ s₀ > 0, s₀ ≤ 1 ∧ ∀ D N : ℝ, 400 ≤ D → 1 ≤ N → N ≤ s₀ * √D → N ≤ D / 4 ∧ K * N / D ≤ η / (2 * N) := by
  have hK : 0 < 2 * (|K| + 1) := by positivity
  refine ⟨min 1 √(η / (2 * (|K| + 1))), lt_min one_pos (Real.sqrt_pos.2 (by positivity)), min_le_left _ _, fun D N hD hN h => ?_⟩
  set s₀ := min 1 √(η / (2 * (|K| + 1))) with hs
  have hs0 : 0 ≤ s₀ := le_min zero_le_one (Real.sqrt_nonneg _)
  have hs1 : s₀ ≤ 1 := min_le_left _ _
  have hs2 : s₀ ^ 2 * (2 * (|K| + 1)) ≤ η := by
    have h1 : s₀ ^ 2 ≤ η / (2 * (|K| + 1)) := by
      have := pow_le_pow_left₀ hs0 (min_le_right 1 √(η / (2 * (|K| + 1)))) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rwa [le_div_iff₀ hK] at h1
  obtain ⟨q1, q2⟩ := sqrt_facts hD
  have hD0 : 0 < D := by linarith
  constructor
  · have h1 : s₀ * √D ≤ 1 * √D := mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
    nlinarith
  · have h2 : N ^ 2 ≤ s₀ ^ 2 * D := by
      have := pow_le_pow_left₀ (by linarith) h 2
      rwa [mul_pow, q2] at this
    rw [div_le_div_iff₀ hD0 (by linarith)]
    have h3 : K * N ^ 2 ≤ (|K| + 1) * N ^ 2 := mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (sq_nonneg _)
    have h4 : (|K| + 1) * N ^ 2 ≤ (|K| + 1) * (s₀ ^ 2 * D) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : s₀ ^ 2 * (2 * (|K| + 1)) * D ≤ η * D := mul_le_mul_of_nonneg_right hs2 hD0.le
    linarith

end

end Fr

open Fr in
/-- **Lemma 6.2 for short runs**, as case (F) of 6.7 uses it. -/
theorem shortRun : ShortRun := by
  obtain ⟨C, ηf, hηf, hF⟩ := flatRun
  refine ⟨C, min ηf (1 / 10), lt_min hηf (by norm_num), fun ι hι0 hι η hη0 hη τ₀ hτ₀ => ?_⟩
  obtain ⟨r, hr, R₁, hR⟩ := hF τ₀ hτ₀ η hη0 (hη.trans (min_le_left _ _))
  refine ⟨r, hr, max (max 1 R₁) (max (110 / ι) (5 * η / r)), fun K => ?_⟩
  obtain ⟨s₀, hs0, -, hs⟩ := exists_short hη0 K
  refine ⟨s₀, hs0, ?_⟩
  intro A H a N i θ τ p hN hNs hturn hfit i1 i2 hi hτ hτi
  have hN1 : (1 : ℝ) ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : R₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : 110 / ι ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 5 * η / r ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hη1 : η ≤ 1 / 10 := hη.trans (min_le_right _ _)
  obtain ⟨g1, g2⟩ := hs H.D N H.D_ge hN1 hNs
  have hηN : η / N ≤ 1 / 10 := (div_le_self hη0.le hN1).trans hη1
  have hhalf : η / (2 * N) + η / (2 * N) = η / N := by
    field_simp
    norm_num
  have hhalf0 : 0 < η / (2 * N) := by positivity
  obtain ⟨β, d, hd, hc, hang, hlev⟩ := exists_chord H (a := a) (N := N) (by exact_mod_cast hN1) (δ := η / (2 * N)) (T := η / N) hhalf0
    (by linarith) (by linarith)
  have hNT : N * (η / N) = η := mul_div_cancel₀ _ hN0.ne'
  rw [hNT] at hlev
  have hrN : 5 * η / N ≤ r := by
    rw [div_le_iff₀ hr] at hN4
    rw [div_le_iff₀ hN0]
    linarith
  have hfit' : Fits (unitLattice θ p) (A : Set ℝ²) (H.band a N (ι * N) (2 * ι * N) ∩ H.ends a N) η (η * ι * (N : ℝ) ^ 2) := by
    refine Fits.mono hfit subset_rfl (by nlinarith) ?_
    have h1 : ι * η * ι ^ 2 ≤ η * ι := by
      have : ι ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_pos hη0 hι0]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  refine hR A H a N ι β d τ θ p hN2 g1 hι0 (by linarith) ?_ hd hc hlev hfit' hτ ?_ ?_
  · rwa [div_le_iff₀ hι0, mul_comm] at hN3
  · linarith [tiltDist_triangle τ (H.α i - θ) τ₀]
  · refine (tilt_chord hτi (hang i i1 i2)).trans ?_
    have : 5 * η / N + η / N = 6 * (η / N) := by ring
    have h2 : 10 * η / N = 10 * (η / N) := by ring
    have h3 : 0 ≤ η / N := by positivity
    linarith

end Rim

end E99Hoop
