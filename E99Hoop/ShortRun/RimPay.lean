module

public import E99Hoop.ShortRun.RimPayWindow

@[expose] public section

/-!
# The rim over a long clean run costs at least `b` a side, whatever its lattice (Lean push HRIM, helper C)

`rimPay_of : RimWindowPrice b → Rim.StripLattice → RimPay b`, part (T1) of case (T) of 6.7, with the constant `C = 2b + C₁/4` (`C₁` the constant of `RimWindowPrice`).
* `Fl.abs_lt_of_tilt`: two directions near each other whose tilts against one lattice are small differ by little;
* `Fl.few_parallel`: the sides of a run within `ζ` of a row of the lattice lie in one interval of at most `2 + 4Dζ` sides (`Hoop.flat_run`, which rests on the partners of the corners);
* `Fl.two_windows`: this interval is cut out; `Fl.window_pay` on both sides of it, and the sum;
* `rimPay_of`: the constants. With `ζ = Z/N` the interval has at most `2 + 4DZ/N ≤ 2 + 4ZN/Λ` sides, as `N ≥ Λ√D`.

Used: `Poly/Angles.lean` (push HPOLY: `Hoop.flat_run`), `Rim/Hull.lean` (push HFLAT). Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace ShortRun

open Rim Price

noncomputable section

namespace Fl

variable {A : Finset ℝ²} {H : RimData A} {a : ℤ} {N : ℕ}

theorem abs_lt_of_tilt {x y θ ζ : ℝ} (hxy : |x - y| ≤ 1 / 100) (hζ : ζ ≤ 1 / 200) (hx : tiltDist x θ < ζ) (hy : tiltDist y θ < ζ) : |x - y| < 2 * ζ := by
  have h1 : tiltDist x y < 2 * ζ := by
    have := tiltDist_triangle x θ y
    rw [tiltDist_comm θ y] at this
    linarith
  obtain ⟨t, k, h2, h3⟩ := exists_offset x y
  rw [h3] at h1
  have hk : k = 0 := by
    by_contra hk
    have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h5 : (k : ℝ) * (π / 3) = (x - y) - t := by linarith
    have h6 : |(k : ℝ) * (π / 3)| ≤ |x - y| + |t| := by
      rw [h5]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / 3)] at h6
    nlinarith [Real.pi_gt_three]
  rw [hk, Int.cast_zero, zero_mul, add_zero] at h2
  rwa [h2, add_sub_cancel_left]

/-- **The sides nearly parallel to a row are few,** and they lie in one short interval. -/
theorem few_parallel {κ ζ θ : ℝ} (hF : Flat H κ a N) (hκ : κ ≤ 1 / 100) (hζ0 : 0 < ζ) (hζ : ζ ≤ 1 / 200) :
    ∃ u w : ℕ, u ≤ w ∧ w ≤ N ∧ (w : ℝ) - u ≤ 2 + 4 * H.D * ζ ∧ (∀ j : ℕ, j < u → ζ ≤ tiltDist (H.α (a + j)) θ) ∧
      ∀ j : ℕ, w ≤ j → j < N → ζ ≤ tiltDist (H.α (a + j)) θ := by
  classical
  have hD : 0 < H.D := by linarith [H.D_ge]
  set P := (Finset.range N).filter fun j : ℕ => tiltDist (H.α (a + j)) θ < ζ with hP
  have hmem : ∀ j : ℕ, j ∈ P ↔ j < N ∧ tiltDist (H.α (a + j)) θ < ζ := fun j => by rw [hP, Finset.mem_filter, Finset.mem_range]
  rcases P.eq_empty_or_nonempty with h0 | h0
  · refine ⟨N, N, le_rfl, le_rfl, by rw [sub_self]; positivity, fun j hj => ?_, fun j h1 h2 => absurd h2 (by omega)⟩
    by_contra hc
    have := (hmem j).2 ⟨hj, not_le.1 hc⟩
    rw [h0] at this
    simp at this
  obtain ⟨m1, m2⟩ := (hmem _).1 (P.min'_mem h0)
  obtain ⟨n1, n2⟩ := (hmem _).1 (P.max'_mem h0)
  have hmn : P.min' h0 ≤ P.max' h0 := P.min'_le _ (P.max'_mem h0)
  set m := P.min' h0
  set n := P.max' h0
  refine ⟨m, n + 1, by omega, by omega, ?_, fun j hj => ?_, fun j h1 h2 => ?_⟩
  · have s1 := hF.side m m1.le
    have s2 := hF.side n n1.le
    have h1 : |H.α (a + n) - H.α (a + m)| ≤ 1 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := (abs_lt.1 (abs_lt_of_tilt h1 hζ n2 m2)).2
    have h3 := H.hoop.flat_run H.angles (a := a + m) (b := a + n) (by omega) (Δ := 2 * ζ) (by linarith) h2.le
    change _ ≤ 2 + H.D * (2 * ζ) / Real.cos (2 * ζ) at h3
    have h4 : 1 / 2 ≤ Real.cos (2 * ζ) := by
      have := Real.one_sub_sq_div_two_le_cos (x := 2 * ζ)
      nlinarith
    have h5 : H.D * (2 * ζ) / Real.cos (2 * ζ) ≤ 4 * H.D * ζ := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ 4 * H.D * ζ := by positivity
      nlinarith
    push_cast at h3 ⊢
    linarith
  · by_contra hc
    have := P.min'_le j ((hmem j).2 ⟨by omega, not_le.1 hc⟩)
    omega
  · by_contra hc
    have := P.le_max' j ((hmem j).2 ⟨h2, not_le.1 hc⟩)
    omega

/-- The excess of two disjoint sets inside a third one. -/
theorem exIn_add_le {𝒯 : Finset (Finset ℝ²)} {Y : Finset ℝ²} (hd : IsDelaunay Y 𝒯) (ha : ∀ T ∈ 𝒯, AdmissibleF T) {U V W : Set ℝ²} (hUV : ∀ z, z ∈ U → z ∉ V)
    (hU : ∀ z ∈ hull Y, z ∈ U → z ∈ W) (hV : ∀ z ∈ hull Y, z ∈ V → z ∈ W) : exIn 𝒯 U + exIn 𝒯 V ≤ exIn 𝒯 W := by
  classical
  have h1 : exIn 𝒯 U + exIn 𝒯 V = exIn 𝒯 (U ∪ V) := by
    unfold exIn
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_union, Finset.mem_filter, Set.mem_union]
      tauto
    · refine Finset.disjoint_left.2 fun T h2 h3 => ?_
      exact hUV _ (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h3).2
  rw [h1]
  exact exIn_mono' hd ha fun z hz h => h.elim (hU z hz) (hV z hz)

/-- **Both sides of the interval of nearly parallel sides,** with all errors. -/
theorem two_windows {b σ₀ C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hR : RW b σ₀ C) {κ ι σ m ζ θ : ℝ} {o : ℝ²} (hF : Flat H κ a N) (hκ : 0 < κ) (hκι : κ ≤ ι / 64)
    (hι : ι ≤ 1 / 200) (hN : 800 ≤ ι * N) (hσ : 0 ≤ σ) (hσ₀ : σ ≤ σ₀) (hm : 0 ≤ m) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 200)
    (hfit : Fits (unitLattice θ o) A (H.band a N (ι / 32 * N) (2 * ι / 3 * N) ∩ H.ends a N) σ m) :
    b * (N - (2 + 4 * H.D * ζ) - 4 * (κ * N + 11)) - 2 * b * (ι * N) - 2 * C * (1 / ζ + σ * N + m / (ι * N / 8) + ι * N / 8 + 1) ≤
      exIn H.tri (H.band a N 0 (ι * N / 2)) := by
  obtain ⟨u, w, huw, hwN, hcount, h1, h2⟩ := few_parallel (θ := θ) hF (by linarith) hζ hζ1
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hκN : κ * N ≤ ι * N / 64 := by nlinarith
  have hκN0 : 0 ≤ κ * N := by positivity
  have hιN : ι * N ≤ N / 200 := by nlinarith
  have huw' : (u : ℝ) ≤ w := by exact_mod_cast huw
  have hwN' : (w : ℝ) ≤ N := by exact_mod_cast hwN
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have hsub : ((N - w : ℕ) : ℝ) = N - w := Nat.cast_sub hwN
  have p1 := window_pay hb hC hR hF hκ hκι hι hN hσ hσ₀ hm hζ hfit (u := 0) (v := u) (by omega) fun i i1 i2 => by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = a + j := ⟨(i - a).toNat, by omega⟩
    exact h1 j (by omega)
  have p2 := window_pay hb hC hR hF hκ hκι hι hN hσ hσ₀ hm hζ hfit (u := w) (v := N - w) (by omega) fun i i1 i2 => by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = a + j := ⟨(i - a).toNat, by omega⟩
    exact h2 j (by omega) (by omega)
  have hband : ∀ z ∈ hull A, κ * N ≤ E99Hoop.pos (H.c a) (H.α a) z → E99Hoop.pos (H.c a) (H.α a) z ≤ N - κ * N → lvl (H.c a) (H.α a) z ≤ 3 * (ι * N / 8) →
      z ∈ H.band a N 0 (ι * N / 2) := by
    intro z hz z1 z2 z3
    have := hF.shallow 0 N z (3 * (ι * N / 8)) (by omega) (by push_cast; linarith) (by push_cast; linarith) hz z3 (by linarith) (by linarith)
    rw [Nat.cast_zero, add_zero] at this
    exact ⟨this.1, this.2.1, this.2.2.1, by linarith [this.2.2.2]⟩
  have p3 := exIn_add_le H.del H.adm (W := H.band a N 0 (ι * N / 2))
    (U := win (H.c a) (H.α a) ((0 : ℕ) + (κ * N + 11)) ((0 : ℕ) + u - (κ * N + 11)) (-(ι * N / 64)) (3 * (ι * N / 8)))
    (V := win (H.c a) (H.α a) (w + (κ * N + 11)) (w + (N - w : ℕ) - (κ * N + 11)) (-(ι * N / 64)) (3 * (ι * N / 8)))
    (fun z z1 z2 => by linarith [z1.1.2, z2.1.1, (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)])
    (fun z hz z1 => hband z hz (by linarith [z1.1.1, (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)]) (by linarith [z1.1.2, (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)]) z1.2.2)
    (fun z hz z1 => hband z hz (by linarith [z1.1.1]) (by linarith [z1.1.2]) z1.2.2)
  rw [hsub] at p2
  have p4 := mul_le_mul_of_nonneg_left (show (N : ℝ) - (2 + 4 * H.D * ζ) - 4 * (κ * N + 11) ≤ (u - 2 * (κ * N + 11)) + (N - w - 2 * (κ * N + 11)) by linarith) hb
  rw [mul_add b] at p4
  linarith [hsub ▸ p3]

/- ### The constants -/

theorem misfit_eq {ι κ B n : ℝ} (hι : ι ≠ 0) (hB : B ≠ 0) (hn : n ≠ 0) : ι * κ / (160 * B) * n ^ 2 / (ι * n / 8) = κ / (20 * B) * n := by
  field_simp
  ring

/-- `D ζ` for `ζ = Z/n` and `n ≥ L √D`. -/
theorem count_error {L D Z n : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hn : 0 < n) (h : L * √D ≤ n) : D * (Z / n) ≤ Z / L * n := by
  have hL0 : 0 < L := by linarith
  have h4 : (L * √D) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt hD] at h4
  have h5 : L * D ≤ L ^ 2 * D := mul_le_mul_of_nonneg_right (by nlinarith) hD
  have h6 := mul_le_mul_of_nonneg_left (h5.trans h4) hZ
  rw [← mul_div_assoc, div_le_iff₀ hn, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hL0]
  linarith

theorem sum_errors {b C B κ n k Z σ L D ι : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hCB : C ≤ B) (hB0 : 0 < B) (hκ : 0 < κ) (hN0 : 0 < n) (hk0 : 0 < k)
    (hZ0 : 0 < Z) (hσ0 : 0 < σ) (hL : 0 < L) (hk2 : B * k ≤ κ / 40) (hZ1 : B / Z = κ / 20) (hσ2 : B * σ ≤ κ / 20) (hL2 : B * Z / L ≤ κ / 40)
    (e3 : D * (Z / n) ≤ Z / L * n) (hN5 : 460 * B ≤ κ * n) :
    (b - (2 * b + C / 4) * ι - κ) * n ≤
      b * (n - (2 + 4 * D * (Z / n)) - 4 * (k * n + 11)) - 2 * b * (ι * n) - 2 * C * (n / Z + σ * n + κ / (20 * B) * n + ι * n / 8 + 1) := by
  have f1 : b * (4 * (D * (Z / n))) ≤ κ / 10 * n := by
    have g1 : b * (4 * (D * (Z / n))) ≤ b * (4 * (Z / L * n)) := mul_le_mul_of_nonneg_left (by linarith) hb
    have g0 : b * (4 * (Z / L * n)) ≤ B * (4 * (Z / L * n)) := mul_le_mul_of_nonneg_right hbB (by positivity)
    have g2 := mul_le_mul_of_nonneg_right hL2 hN0.le
    have g3 : B * (4 * (Z / L * n)) = 4 * (B * Z / L * n) := by ring
    linarith
  have f2 : b * (4 * (k * n)) ≤ κ / 10 * n := by
    have g1 := mul_le_mul_of_nonneg_right hbB (by positivity : 0 ≤ 4 * (k * n))
    have g2 := mul_le_mul_of_nonneg_right hk2 hN0.le
    linarith
  have f3 : C * (n / Z) ≤ κ / 20 * n := by
    have g1 := mul_le_mul_of_nonneg_right hCB (by positivity : 0 ≤ n / Z)
    have g2 : B * (n / Z) = κ / 20 * n := by rw [← hZ1]; ring
    linarith
  have f4 : C * (σ * n) ≤ κ / 20 * n := by
    have g1 := mul_le_mul_of_nonneg_right hCB (by positivity : 0 ≤ σ * n)
    have g2 := mul_le_mul_of_nonneg_right hσ2 hN0.le
    linarith
  have f5 : C * (κ / (20 * B) * n) ≤ κ / 20 * n := by
    have g1 := mul_le_mul_of_nonneg_right hCB (by positivity : 0 ≤ κ / (20 * B) * n)
    have g2 : B * (κ / (20 * B) * n) = κ / 20 * n := by field_simp
    linarith
  have f6 : 0 ≤ κ * n := by positivity
  linarith

end Fl

/-- **(T1).** -/
theorem rimPay_of {b : ℝ} (h1 : RimWindowPrice b) (h2 : Rim.StripLattice) : RimPay b := by
  rcases lt_or_ge b 0 with hb | hb
  · refine ⟨0, le_rfl, fun ι _ _ κ hκ => ⟨1, one_pos, 0, 1, one_pos, 0, fun A H a N _ _ _ _ => ?_⟩⟩
    refine le_trans ?_ (exIn_nonneg' H.adm _)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) N.cast_nonneg
  obtain ⟨σ₀, hσ₀, C, hC, hR⟩ := Fl.exists_RW h1
  refine ⟨2 * b + C / 4, by positivity, fun ι hι0 hι κ hκ => ?_⟩
  -- the constants
  obtain ⟨B, hB⟩ : ∃ B, B = b + C + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have hbB : b ≤ B := by linarith
  have hCB : C ≤ B := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = min (ι / 64) (κ / (40 * B)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k ≤ ι / 64 := hk ▸ min_le_left _ _
  have hk2 : B * k ≤ κ / 40 := by
    have := mul_le_mul_of_nonneg_left (hk ▸ min_le_right (ι / 64) (κ / (40 * B)) : k ≤ κ / (40 * B)) hB0.le
    rwa [show B * (κ / (40 * B)) = κ / 40 by field_simp] at this
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 20 * B / κ := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hZ1 : B / Z = κ / 20 := by rw [hZ]; field_simp
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min σ₀ (κ / (20 * B)) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ2 : B * σ ≤ κ / 20 := by
    have := mul_le_mul_of_nonneg_left (hσ ▸ min_le_right σ₀ (κ / (20 * B)) : σ ≤ κ / (20 * B)) hB0.le
    rwa [show B * (κ / (20 * B)) = κ / 20 by field_simp] at this
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ι * κ / (160 * B) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 40 * B * Z / κ + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL, le_add_iff_nonneg_left]; positivity
  have hL2 : B * Z / L ≤ κ / 40 := by
    rw [div_le_iff₀ (by linarith), hL]
    have : κ / 40 * (40 * B * Z / κ + 1) = B * Z + κ / 40 := by field_simp
    linarith
  obtain ⟨ϑ, hϑ, N₁, hstrip⟩ := h2 (ι / 32) (2 * ι / 3) (by positivity) (by linarith) (by linarith) σ hσ0 ε hε0
  obtain ⟨ρ₀, hρ₀, N₂, hflat⟩ := flatWindow k hk0 (by linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = |N₁| + |N₂| + 800 / ι + 200 * Z + 460 * B / κ := ⟨_, rfl⟩
  have x1 := abs_nonneg N₁
  have x2 := abs_nonneg N₂
  have x3 : 0 < 800 / ι := by positivity
  have x4 : 0 < 460 * B / κ := by positivity
  refine ⟨ϑ, hϑ, L, min ρ₀ (1 / 1000), by positivity, X ^ 2, fun A H a N hD hNL hNρ hex => ?_⟩
  have hD0 : 0 < H.D := by linarith [H.D_ge]
  have hsq : √H.D ^ 2 = H.D := Real.sq_sqrt hD0.le
  have hsX : X ≤ √H.D := Real.le_sqrt_of_sq_le hD
  have hs0 : 0 < √H.D := Real.sqrt_pos.2 hD0
  have hNs : √H.D ≤ N := le_trans (by nlinarith) hNL
  have hNX : X ≤ N := hsX.trans hNs
  have hN0 : (0 : ℝ) < N := hs0.trans_le hNs
  have hN1 : N₁ ≤ N := by linarith [le_abs_self N₁]
  have hN2 : N₂ ≤ N := by linarith [le_abs_self N₂]
  have hN3 : 800 ≤ ι * N := by
    have := (div_le_iff₀ hι0).1 (show 800 / ι ≤ N by linarith)
    linarith
  have hN4 : 200 * Z ≤ N := by linarith
  have hN5 : 460 * B ≤ κ * N := by
    have := (div_le_iff₀ hκ).1 (show 460 * B / κ ≤ N by linarith)
    linarith
  have hNρ₀ : (N : ℝ) ≤ ρ₀ * H.D := hNρ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le)
  have hND : (N : ℝ) ≤ H.D / 1000 := by
    have := hNρ.trans (mul_le_mul_of_nonneg_right (min_le_right ρ₀ (1 / 1000)) hD0.le)
    linarith
  obtain ⟨θ, p, hfit⟩ := hstrip A H a N hN1 hND (by
    rw [show ι / 32 * N / 2 = ι * N / 64 by ring, show 3 / 2 * (2 * ι / 3) * N = ι * N by ring]
    exact hex)
  have key := Fl.two_windows (ζ := Z / N) hb hC hR (hflat A H a N hN2 hNρ₀) hk0 hk1 hι hN3 hσ0.le (hσ ▸ min_le_left _ _) (by positivity) (by positivity)
    (by rw [div_le_iff₀ hN0]; linarith) hfit
  refine le_trans ?_ key
  have e2 : ε * (N : ℝ) ^ 2 / (ι * N / 8) = κ / (20 * B) * N := by
    rw [hε]
    exact Fl.misfit_eq hι0.ne' hB0.ne' hN0.ne'
  rw [one_div_div, e2]
  exact Fl.sum_errors hb hbB hCB hB0 hκ hN0 hk0 hZ0 hσ0 (by linarith) hk2 hZ1 hσ2 hL2 (Fl.count_error hL1 hD0.le hZ0.le hN0 hNL) hN5

end

end ShortRun

end E99Hoop
