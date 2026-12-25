module

public import E99Hoop.Rim.Example

@[expose] public section

/-!
# Real instances of the hypotheses of Section 6: clean runs, flat runs, short runs, blocks (Lean push HFLAT, helper E)

Non-vacuity only: no optimality is claimed. All runs start at the corner 0 of the filled regular polygon of `Rim/Example.lean`; the number of sides of the polygon is chosen
after the length `N` of the run (or `N` after it), the direction of the lattice after the polygon, and the side `1 + δ` of the filling lattice last.
* `Ex.exists_clean_run`: the hypotheses of `RunLattice` (and of `StripLattice` for the depths of a clean run);
* `Ex.exists_flat_run`: every hypothesis of `FlatRun` (Lemma 6.2) with `τ = τ₀`; `Ex.flatRun_applies` feeds them to the statement;
* `Ex.exists_short_run`, `Ex.shortRun_applies`: the same for `ShortRun`, with `K = 4`;
* `Ex.exists_block_run`, `Ex.blockPrice_applies`: the same for `BlockPrice b`, with `K = 4`, `Λ = 2`, `B = 0`.
In the `applies` theorems the statements of Section 6 are hypotheses, so these theorems check only that the bundles fit.

Used: `Ex.exists_filled_reg` (`Rim/Example.lean`), `St.norm_c_sub_le` (`Rim/StripGeom.lean`).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

namespace Ex

noncomputable section

variable {A : Finset ℝ²} {k : ℕ}

/-- An odd number of sides as large as one likes. -/
theorem exists_odd (x : ℝ) : ∃ k : ℕ, Odd k ∧ 2800 ≤ k ∧ x ≤ k := by
  obtain ⟨m, hm⟩ := exists_nat_ge x
  refine ⟨2 * (m + 1400) + 1, ⟨m + 1400, rfl⟩, by omega, ?_⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The diameter of the regular polygon from above. -/
theorem diam_reg_le (hk : 3 ≤ k) : Real.cos (th k / 2) / Real.sin (th k) ≤ k / 2 := by
  have h0 := th_pos hk
  have h1 := th_le hk
  have hs := sin_th_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 := Real.mul_le_sin h0.le (by linarith [pi_pos])
  have h3 : 2 / π * th k * k = 2 := by
    rw [mul_assoc, th_mul hk, div_mul_cancel₀ _ pi_pos.ne']
  have h4 := mul_le_mul_of_nonneg_right h2 hk0.le
  rw [div_le_iff₀ hs]
  linarith [Real.cos_le_one (th k / 2)]

/-- The chords of the regular polygon. -/
theorem chord_reg (hk : 3 ≤ k) (i : ℤ) :
    regV k (i : ZMod k) - regV k ((0 : ℤ) : ZMod k) = (Real.sin (th k * i) / Real.sin (th k)) • e (th k * i + π / 2) := by
  have hs := sin_th_pos hk
  rw [regV_int hk, regV_int hk, ← smul_sub, e_sub_e, smul_smul]
  have e1 : (2 * th k * (i : ℝ) - 2 * th k * ((0 : ℤ) : ℝ)) / 2 = th k * i := by
    push_cast
    ring
  have e2 : (2 * th k * ((0 : ℤ) : ℝ) + 2 * th k * (i : ℝ)) / 2 = th k * i := by
    push_cast
    ring
  rw [e1, e2]
  congr 1
  field_simp

/-- The fit at depth 5 gives the fit of every band at depth 5. -/
theorem fits_band {H : RimData A} {θ ε σ m lo hi : ℝ} (h : Fits (unitLattice θ 0) (A : Set ℝ²) {z | z ∈ hull A ∧ 5 ≤ depth A z} ε 0) (hσ : ε ≤ σ) (hm : 0 ≤ m)
    (hlo : 5 ≤ lo) (a : ℤ) (N : ℕ) : Fits (unitLattice θ 0) (A : Set ℝ²) (H.band a N lo hi ∩ H.ends a N) σ m :=
  h.mono (fun _ hz => ⟨hz.1.1, hlo.trans hz.1.2.2.1⟩) hσ hm

/-- The excess at depth 8 bounds that of every band at depth 8. -/
theorem exIn_band {H : RimData A} {ε lo hi : ℝ} (h : exIn H.tri {z | 8 ≤ depth A z} ≤ ε) (hlo : 8 ≤ lo) (a : ℤ) (N : ℕ) : exIn H.tri (H.band a N lo hi) ≤ ε :=
  (exIn_mono' (U := H.band a N lo hi) (V := {z | 8 ≤ depth A z}) H.del H.adm fun _ _ hz => hlo.trans hz.2.2.1).trans h

/-- One run on the filled regular polygon: clean, with a lattice of any direction that fits its strip, of small turning. -/
theorem exists_reg_run (hodd : Odd k) (hk : 2800 ≤ k) {ι ϑ σ : ℝ} (hι : 0 < ι) (hϑ : 0 < ϑ) (hσ : 0 < σ) {N : ℕ} (hN : 16 ≤ ι * N) (θ : ℝ) :
    ∃ (A : Finset ℝ²) (H : RimData A), (∀ i, H.α i = th k * (2 * i + 1) + π / 2) ∧ H.D = Real.cos (th k / 2) / Real.sin (th k) ∧
      H.Clean ι ϑ 0 N ∧ H.FitsStrip ι σ 0 N θ 0 ∧ H.turn 0 N ≤ 4 * N / H.D := by
  have hN0 : (0 : ℝ) < N := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hι.le (not_lt.1 hc)
    linarith
  obtain ⟨A, H, -, -, h3, h4, h5, h6, -⟩ := exists_filled_reg hodd hk θ (ε := min σ (ϑ * N)) (by positivity)
  refine ⟨A, H, h3, h4, exIn_band (h6.trans (min_le_right _ _)) (by linarith) 0 N, fits_band h5 (min_le_left _ _) (by positivity) (by linarith) 0 N, ?_⟩
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hD := H.D_ge
  have hD2 : H.D ≤ k / 2 := by
    rw [h4]
    exact diam_reg_le hk3
  have h7 : H.turn 0 N = th k * (2 * (N - 1)) := by
    rw [RimData.turn, h3, h3]
    push_cast
    ring
  have h0 := th_pos hk3
  rw [h7, le_div_iff₀ (by linarith)]
  have h8 : th k * H.D ≤ π / 2 := by
    have := mul_le_mul_of_nonneg_left hD2 h0.le
    have h9 := th_mul hk3
    linarith
  have h10 : 0 ≤ th k * H.D := by positivity
  nlinarith [Real.pi_lt_d4]

/-- **Task 2, with a lattice.** Clean runs of any length, on polygons as large as (6.1) asks, with a lattice of any direction that fits their strip as well as one likes. -/
theorem exists_clean_run' {ι ϑ σ : ℝ} (hι : 0 < ι) (hϑ : 0 < ϑ) (hσ : 0 < σ) (N₀ θ : ℝ) :
    ∃ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (p : ℝ²), N₀ ≤ N ∧ (N : ℝ) ≤ H.D / 1000 ∧ H.Clean ι ϑ a N ∧ H.FitsStrip ι σ a N θ p := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max N₀ (16 / ι))
  obtain ⟨k, hodd, hk, hkN⟩ := exists_odd (7000 * N)
  have h1 : 16 ≤ ι * N := by
    have := (div_le_iff₀ hι).1 ((le_max_right _ _).trans hN)
    linarith
  obtain ⟨A, H, -, h4, h5, h6, -⟩ := exists_reg_run hodd hk hι hϑ hσ h1 θ
  refine ⟨A, H, 0, N, 0, (le_max_left _ _).trans hN, ?_, h5, h6⟩
  have h7 := le_diam_reg (k := k) (by omega)
  rw [h4]
  linarith

/-- **Task 2.** The hypotheses of (6.1) hold together: clean runs of any length. -/
theorem exists_clean_run {ι ϑ : ℝ} (hι : 0 < ι) (_hι' : ι ≤ 1 / 100) (hϑ : 0 < ϑ) (N₀ : ℝ) :
    ∃ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N ∧ (N : ℝ) ≤ H.D / 1000 ∧ H.Clean ι ϑ a N := by
  obtain ⟨A, H, a, N, -, h1, h2, h3, -⟩ := exists_clean_run' hι hϑ one_pos N₀ 0
  exact ⟨A, H, a, N, h1, h2, h3⟩

/-- **Task 3.** Every hypothesis of `FlatRun` (Lemma 6.2) holds together, for every good tilt `τ₀`, with `τ = τ₀`, however small `η`, `r` and however large `R₁` are. -/
theorem exists_flat_run {τ₀ : ℝ} (hτ₀ : GoodTilt τ₀) {η h r : ℝ} (hη : 0 < η) (hh0 : 0 < h) (hh : h ≤ 1 / 8) (hr : 0 < r) (R₁ : ℝ) :
    ∃ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (β d τ θ : ℝ) (p : ℝ²), R₁ ≤ N ∧ (N : ℝ) ≤ H.D / 4 ∧ 0 < h ∧ h ≤ 1 / 8 ∧ 110 ≤ h * N ∧
      0 < d ∧ H.c (a + N) - H.c a = d • e β ∧ (∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ η) ∧
      Fits (unitLattice θ p) (A : Set ℝ²) (H.band a N (h * N) (2 * h * N) ∩ H.ends a N) η (η * h * (N : ℝ) ^ 2) ∧
      GoodTilt τ ∧ tiltDist τ τ₀ ≤ 2 * r ∧ tiltDist θ (β - τ) ≤ 10 * η / N ∧ τ = τ₀ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max R₁ (110 / h))
  have hhN : 110 ≤ h * N := by
    have := (div_le_iff₀ hh0).1 ((le_max_right _ _).trans hN)
    linarith
  have hN0 : (0 : ℝ) < N := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hh0.le (not_lt.1 hc)
    linarith
  obtain ⟨k, hodd, hk, hkN⟩ := exists_odd (max (28 * N) (4 * (N : ℝ) ^ 2 / η))
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : 28 * (N : ℝ) ≤ k := (le_max_left _ _).trans hkN
  have hk2 : 4 * (N : ℝ) ^ 2 ≤ k * η := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hkN)
  have h0 := th_pos hk3
  have hs := sin_th_pos hk3
  have hthN : th k * N < π := by
    rw [← th_mul hk3]
    exact mul_lt_mul_of_pos_left (by linarith) h0
  -- the rise of the arc over its chord
  have hrise : N * (th k * N) ≤ η := by
    have h1 : N * (th k * N) * k = π * (N : ℝ) ^ 2 := by
      rw [← th_mul hk3]
      ring
    have h2 : π * (N : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) (sq_nonneg _)
    refine le_of_mul_le_mul_right (a := (k : ℝ)) ?_ hk0
    linarith
  obtain ⟨A, H, -, h2, -, h4, h5, -, -⟩ := exists_filled_reg hodd hk (th k * N + π / 2 - τ₀) hη
  have hc : ∀ i : ℤ, H.c i - H.c 0 = (Real.sin (th k * i) / Real.sin (th k)) • e (th k * i + π / 2) := fun i => by
    rw [h2, h2]
    exact chord_reg hk3 i
  refine ⟨A, H, 0, N, th k * N + π / 2, Real.sin (th k * N) / Real.sin (th k), τ₀, th k * N + π / 2 - τ₀, 0, (le_max_left _ _).trans hN, ?_, hh0, hh, hhN, ?_, ?_, ?_,
    fits_band h5 le_rfl (by positivity) (by linarith) 0 N, hτ₀, ?_, ?_, rfl⟩
  · have := le_diam_reg hk3
    rw [h4]
    linarith
  · exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hthN) hs
  · rw [zero_add, hc, Int.cast_natCast]
  · intro i hi0 hi1
    rw [zero_add] at hi1
    have g0 : (0 : ℝ) ≤ i := by exact_mod_cast hi0
    have g1 : (i : ℝ) ≤ N := by exact_mod_cast hi1
    have g2 := St.norm_c_sub_le H i 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg g0] at g2
    rw [hc, norm_smul, norm_e, mul_one, Real.norm_eq_abs] at g2
    rw [hc, cross_smul_right, cross_e_e, abs_mul]
    have g3 : |Real.sin (th k * i + π / 2 - (th k * N + π / 2))| ≤ th k * N := by
      refine Real.abs_sin_le_abs.trans ?_
      have g4 := mul_le_mul_of_nonneg_left g1 h0.le
      have g5 := mul_nonneg h0.le g0
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_mul (g2.trans g1) g3 (abs_nonneg _) hN0.le).trans hrise
  · rw [tiltDist_self]
    linarith
  · rw [tiltDist_self]
    positivity

/-- The bundle of `exists_flat_run` is that of `FlatRun`: the statement applies to it. -/
theorem flatRun_applies (hF : FlatRun) : ∃ C : ℝ, ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η h M : ℝ, 0 < η → η ≤ η₀ → 0 < h → h ≤ 1 / 8 →
    ∃ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), M ≤ N ∧ (w τ₀ - C * (h + √η)) * N ≤ H.cost h a N := by
  obtain ⟨C, η₀, hη₀, hF⟩ := hF
  refine ⟨C, η₀, hη₀, fun τ₀ hτ₀ η h M hη hη' hh0 hh => ?_⟩
  obtain ⟨r, hr, R₁, hF⟩ := hF τ₀ hτ₀ η hη hη'
  obtain ⟨A, H, a, N, β, d, τ, θ, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl⟩ := exists_flat_run hτ₀ hη hh0 hh hr (max M R₁)
  exact ⟨A, H, a, N, (le_max_left _ _).trans h1, hF A H a N h β d τ θ p ((le_max_right _ _).trans h1) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12⟩

/-- Every hypothesis of `ShortRun` that speaks of the hoop holds together, with `K = 4`, `i = a` and `τ = τ₀ = α i - θ`; the run is clean too. -/
theorem exists_short_run {ι ϑ σ s₀ : ℝ} (hι : 0 < ι) (hϑ : 0 < ϑ) (hσ : 0 < σ) (hs₀ : 0 < s₀) (τ₀ N₀ : ℝ) :
    ∃ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ : ℝ) (p : ℝ²), N₀ ≤ N ∧ (N : ℝ) ≤ s₀ * √H.D ∧ H.turn a N ≤ 4 * N / H.D ∧ H.Clean ι ϑ a N ∧
      H.FitsStrip ι σ a N θ p ∧ a ≤ i ∧ i < a + N ∧ H.α i - θ = τ₀ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max N₀ (16 / ι))
  obtain ⟨k, hodd, hk, hkN⟩ := exists_odd (7 * (N / s₀) ^ 2)
  have h1 : 16 ≤ ι * N := by
    have := (div_le_iff₀ hι).1 ((le_max_right _ _).trans hN)
    linarith
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at h1
      linarith
    · exact h0
  obtain ⟨A, H, h3, h4, h5, h6, h7⟩ := exists_reg_run hodd hk hι hϑ hσ h1 (th k * (2 * ((0 : ℤ) : ℝ) + 1) + π / 2 - τ₀)
  refine ⟨A, H, 0, N, 0, _, 0, (le_max_left _ _).trans hN, ?_, h7, h5, h6, le_rfl, by omega, by rw [h3]; ring⟩
  have h8 := le_diam_reg (k := k) (by omega)
  have h9 : N / s₀ ≤ √H.D := by
    apply Real.le_sqrt_of_sq_le
    rw [h4]
    linarith
  rwa [div_le_iff₀' hs₀] at h9

/-- The bundle of `exists_short_run` is that of `ShortRun`. -/
theorem shortRun_applies (hS : ShortRun) : ∃ C : ℝ, ∃ η₀ > 0, ∀ ι η τ₀ M : ℝ, 0 < ι → ι ≤ 1 / 100 → 0 < η → η ≤ η₀ → GoodTilt τ₀ →
    ∃ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), M ≤ N ∧ (w τ₀ - C * (ι + √η)) * N ≤ H.cost ι a N := by
  obtain ⟨C, η₀, hη₀, hS⟩ := hS
  refine ⟨C, η₀, hη₀, fun ι η τ₀ M hι hι' hη hη' hτ₀ => ?_⟩
  obtain ⟨r, hr, N₀, hS⟩ := hS ι hι hι' η hη hη' τ₀ hτ₀
  obtain ⟨s₀, hs₀, hS⟩ := hS 4
  obtain ⟨A, H, a, N, i, θ, p, h1, h2, h3, -, h5, h6, h7, h8⟩ := exists_short_run hι one_pos (mul_pos hι hη) hs₀ τ₀ (max M N₀)
  refine ⟨A, H, a, N, (le_max_left _ _).trans h1, hS A H a N i θ τ₀ p ((le_max_right _ _).trans h1) h2 h3 h5 h6 h7 ?_ hτ₀ ?_⟩
  · rw [h8, tiltDist_self]
    exact hr.le
  · rw [h8, tiltDist_self]
    positivity

/-- Every hypothesis of `BlockPrice` that speaks of the hoop holds together, with `K = 4`, `Λ = 2`, `B = 0`, `i = a` and `τ = τ₀ = α i - θ`. -/
theorem exists_block_run {ι ϑ σ : ℝ} (hι : 0 < ι) (hϑ : 0 < ϑ) (hσ : 0 < σ) (τ₀ D₀ : ℝ) :
    ∃ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ : ℝ) (p : ℝ²), D₀ ≤ H.D ∧ √H.D ≤ 2 * N ∧ (N : ℝ) ≤ 2 * √H.D ∧ H.turn a N ≤ 4 * N / H.D ∧
      H.Clean ι ϑ a N ∧ H.FitsStrip ι σ a N θ p ∧ a ≤ i ∧ i < a + N ∧ H.α i - θ = τ₀ := by
  obtain ⟨k, hodd, hk, hkN⟩ := exists_odd (7 * max D₀ ((16 / ι) ^ 2))
  have h8 := le_diam_reg (k := k) (by omega)
  have hk' : (2800 : ℝ) ≤ k := by exact_mod_cast hk
  set D := Real.cos (th k / 2) / Real.sin (th k) with hD
  have h9 : max D₀ ((16 / ι) ^ 2) ≤ D := by linarith
  have h10 : 1 ≤ √D := Real.one_le_sqrt.2 (by linarith)
  have h11 : 16 / ι ≤ √D := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans h9)
  have h12 := Nat.le_ceil √D
  have h13 := Nat.ceil_lt_add_one (show 0 ≤ √D by linarith)
  have h1 : 16 ≤ ι * (⌈√D⌉₊ : ℕ) := by
    have := (div_le_iff₀ hι).1 (h11.trans h12)
    linarith
  have hN0 : 0 < ⌈√D⌉₊ := Nat.ceil_pos.2 (by linarith)
  obtain ⟨A, H, h3, h4, h5, h6, h7⟩ := exists_reg_run hodd hk hι hϑ hσ h1 (th k * (2 * ((0 : ℤ) : ℝ) + 1) + π / 2 - τ₀)
  refine ⟨A, H, 0, ⌈√D⌉₊, 0, _, 0, ?_, ?_, ?_, h7, h5, h6, le_rfl, by omega, by rw [h3]; ring⟩
  · rw [h4]
    exact (le_max_left _ _).trans h9
  · rw [h4]
    linarith
  · rw [h4]
    linarith

/-- The bundle of `exists_block_run` is that of `BlockPrice`. -/
theorem blockPrice_applies {b : ℝ} (hB : BlockPrice b) : ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η τ₀ M : ℝ, 0 < η → η ≤ η₀ → GoodTilt τ₀ →
    NoCoincidence τ₀ → ∃ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), M ≤ H.D ∧ (min (w τ₀) (√3 * b) - C * (ι + √η)) * N ≤ H.cost ι a N := by
  obtain ⟨C, hB⟩ := hB
  refine ⟨C, fun ι hι hι' => ?_⟩
  obtain ⟨η₀, hη₀, hB⟩ := hB ι hι hι'
  refine ⟨η₀, hη₀, fun η τ₀ M hη hη' hτ₀ hτ₀' => ?_⟩
  obtain ⟨r, hr, ϑ, hϑ, hB⟩ := hB η hη hη' τ₀ hτ₀ hτ₀'
  obtain ⟨D₀, hB⟩ := hB 4 2 0
  obtain ⟨A, H, a, N, i, θ, p, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_block_run hι hϑ (mul_pos hι hη) τ₀ (max M D₀)
  refine ⟨A, H, a, N, (le_max_left _ _).trans h1, hB A H a N i θ τ₀ p ((le_max_right _ _).trans h1) h2 h3 h4 h5 h6 h7 h8 ?_ hτ₀ ?_⟩
  · rw [h9, tiltDist_self]
    exact hr.le
  · rw [h9, tiltDist_self, mul_zero]

end

end Ex

end Rim

end E99Hoop
