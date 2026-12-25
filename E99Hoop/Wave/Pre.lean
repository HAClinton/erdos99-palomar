module

public import E99Hoop.Wave.Bound

@[expose] public section

/-!
# All of CHAIN2 Proposition 3.3 but (C), for a table of waves, in the standard frame

`PreWave Φ P C`: antisymmetric, bounded, Lipschitz near unit length, the frame law (b), the turned lattice (c), chains (c′), with one
constant `C`, for the frame lattice `unitLattice 0 0`. One wave has it (`exists_preWave`), sums have it (`PreWave.add`), so a table has it
(`exists_preWave_table`): this part of the proposition needs no certificate.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/-- What Proposition 3.3 gives without (C), in the frame `unitLattice 0 0`. -/
structure PreWave (Φ : ℝ² → ℝ² → ℝ) (P : ℝ²) (C : ℝ) : Prop where
  odd : ∀ p q, Φ q p = -Φ p q
  bdd : ∀ p q, dist p q ≤ 2 → |Φ p q| ≤ C
  lip : ∀ p q p' q', dist p q ∈ Set.Icc (3 / 4) (5 / 4) → dist p' q' ∈ Set.Icc (3 / 4) (5 / 4) →
    |Φ p q - Φ p' q'| ≤ C * (dist p p' + dist q q')
  frame : ∀ p ∈ unitLattice 0 0, ∀ q ∈ unitLattice 0 0, dist p q = 1 → Φ p q = inner ℝ P (J (q - p))
  /-- (c), in the form for every unit step in a direction of the turned lattice, wherever it stands -/
  turned : ∀ θ : ℝ, 0 < tiltDist θ 0 →
    ∃ f : ℝ² → ℝ, (∀ z, |f z| ≤ C / tiltDist θ 0) ∧ ∀ (p : ℝ²) (m : ℤ), Φ p (p + e (θ + m * (π / 3))) = f (p + e (θ + m * (π / 3))) - f p
  chain : ∀ (z : ℕ → ℝ²) (t : ℕ → ℝ) (m : ℕ) (ζ : ℝ), 0 < ζ → (∀ j < m, z (j + 1) = z j + e (t j)) →
    (∀ i j, i ≤ j → j < m → t i ≤ t j) → (∀ j < m, t j ≤ t 0 + 2 * π) → (∀ j < m, ζ ≤ tiltDist (t j) 0) →
    ∀ ψ : ℕ → ℝ, |∑ j ∈ Finset.range m, ψ j * Φ (z j) (z (j + 1))| ≤
      C / ζ * (|ψ 0| + ∑ j ∈ Finset.range m, |ψ (j + 1) - ψ j|)

namespace PreWave

variable {Φ Ψ : ℝ² → ℝ² → ℝ} {P Q : ℝ²} {C D : ℝ}

theorem nonneg (h : PreWave Φ P C) : 0 ≤ C := (abs_nonneg _).trans (h.bdd 0 0 (by simp))

theorem mono (h : PreWave Φ P C) (hD : C ≤ D) : PreWave Φ P D where
  odd := h.odd
  bdd p q hpq := (h.bdd p q hpq).trans hD
  lip p q p' q' h1 h2 := (h.lip p q p' q' h1 h2).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  frame := h.frame
  turned θ hθ := by
    obtain ⟨f, hf, h1⟩ := h.turned θ hθ
    exact ⟨f, fun z => (hf z).trans (div_le_div_of_nonneg_right hD hθ.le), h1⟩
  chain z t m ζ hζ h1 h2 h3 h4 ψ := (h.chain z t m ζ hζ h1 h2 h3 h4 ψ).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hζ.le) (by positivity))

theorem zero : PreWave (fun _ _ => 0) 0 0 where
  odd _ _ := by simp
  bdd _ _ _ := by simp
  lip _ _ _ _ _ _ := by simp
  frame _ _ _ _ _ := by simp
  turned _ _ := ⟨fun _ => 0, by simp, by simp⟩
  chain _ _ _ _ _ _ _ _ _ _ := by simp

theorem add (h : PreWave Φ P C) (k : PreWave Ψ Q D) : PreWave (fun p q => Φ p q + Ψ p q) (P + Q) (C + D) where
  odd p q := by rw [h.odd, k.odd]; ring
  bdd p q hpq := (abs_add_le _ _).trans (add_le_add (h.bdd p q hpq) (k.bdd p q hpq))
  lip p q p' q' h1 h2 := by
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.lip p q p' q' h1 h2) (k.lip p q p' q' h1 h2))
  frame p hp q hq h1 := by rw [h.frame p hp q hq h1, k.frame p hp q hq h1, inner_add_left]
  turned θ hθ := by
    obtain ⟨f, hf, h1⟩ := h.turned θ hθ
    obtain ⟨g, hg, h2⟩ := k.turned θ hθ
    refine ⟨fun z => f z + g z, fun z => ?_, fun p m => ?_⟩
    · rw [add_div]
      exact (abs_add_le _ _).trans (add_le_add (hf z) (hg z))
    · rw [h1, h2]; ring
  chain z t m ζ hζ h1 h2 h3 h4 ψ := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← mul_add, add_div, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.chain z t m ζ hζ h1 h2 h3 h4 ψ) (k.chain z t m ζ hζ h1 h2 h3 h4 ψ))

end PreWave

namespace WaveCoef

variable (w : WaveCoef)

/-- `Σ_j (|α_j| + |β_j|)`. -/
def coefA : ℝ := ∑ j ∈ Finset.range w.deg, (‖w.α j‖ + ‖w.β j‖)
/-- A Lipschitz constant of the trigonometric part. -/
def coefL : ℝ := ∑ j ∈ Finset.range w.deg, ((6 * (j + 1) : ℕ) : ℝ) * (‖w.α j‖ + ‖w.β j‖)

theorem coefA_nonneg : 0 ≤ w.coefA := Finset.sum_nonneg fun _ _ => by positivity
theorem coefL_nonneg : 0 ≤ w.coefL := Finset.sum_nonneg fun _ _ => by positivity

theorem one_le_inv_of_tilt {t ζ : ℝ} (hζ : 0 < ζ) (h : ζ ≤ tiltDist t 0) : 1 ≤ 1 / ζ := by
  rw [le_div_iff₀ hζ, one_mul]
  have := tiltDist_le_pi_div_six t 0
  linarith [Real.pi_lt_four]

theorem norm_kappa_le' (t : ℝ) : ‖w.kappa t‖ ≤ ‖w.c‖ * |cot3 t| + w.coefA := by
  rw [kappa]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)

/-- `|κ_k(t)| ≤ (|c_k| + a_k)/ζ` at distance `≥ ζ` from the rows. -/
theorem norm_kappa_le {t ζ : ℝ} (hζ : 0 < ζ) (h : ζ ≤ tiltDist t 0) : ‖w.kappa t‖ ≤ (‖w.c‖ + w.coefA) * (1 / ζ) := by
  refine (w.norm_kappa_le' t).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_cot3_le' hζ h) (norm_nonneg _))
    (le_mul_of_one_le_right w.coefA_nonneg (one_le_inv_of_tilt hζ h))

theorem norm_kappa_sub_le (s t : ℝ) : ‖w.kappa t - w.kappa s‖ ≤ ‖w.c‖ * |cot3 t - cot3 s| + w.coefL * |t - s| := by
  have h1 : w.kappa t - w.kappa s = w.c * ((cot3 t - cot3 s : ℝ) : ℂ) + ∑ j ∈ Finset.range w.deg,
      (w.α j * ((Real.cos ((6 * (j + 1) : ℕ) * t) - Real.cos ((6 * (j + 1) : ℕ) * s) : ℝ) : ℂ) +
        w.β j * ((Real.sin ((6 * (j + 1) : ℕ) * t) - Real.sin ((6 * (j + 1) : ℕ) * s) : ℝ) : ℂ)) := by
    rw [kappa, kappa, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_sub, Complex.ofReal_sub]
      ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [coefL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_)
    have hn : ∀ x y : ℝ, |((6 * (j + 1) : ℕ) : ℝ) * x - ((6 * (j + 1) : ℕ) : ℝ) * y| = ((6 * (j + 1) : ℕ) : ℝ) * |x - y| := fun x y => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hc := Real.abs_cos_sub_cos_le (((6 * (j + 1) : ℕ) : ℝ) * t) (((6 * (j + 1) : ℕ) : ℝ) * s)
    have hs := Real.abs_sin_sub_sin_le (((6 * (j + 1) : ℕ) : ℝ) * t) (((6 * (j + 1) : ℕ) : ℝ) * s)
    rw [hn] at hc hs
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ ‖w.α j‖ * (((6 * (j + 1) : ℕ) : ℝ) * |t - s|) + ‖w.β j‖ * (((6 * (j + 1) : ℕ) : ℝ) * |t - s|) :=
          add_le_add (mul_le_mul_of_nonneg_left hc (norm_nonneg _)) (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
      _ = _ := by ring

/-- The variation of `κ_k` along increasing directions within a full turn. -/
theorem sum_norm_kappa_sub_le {ζ : ℝ} (hζ : 0 < ζ) (t : ℕ → ℝ) (n : ℕ) (hmono : ∀ j < n, t j ≤ t (j + 1))
    (hturn : t n ≤ t 0 + 2 * π) (hd : ∀ j ≤ n, ζ ≤ tiltDist (t j) 0) :
    ∑ j ∈ Finset.range n, ‖w.kappa (t (j + 1)) - w.kappa (t j)‖ ≤ (26 * ‖w.c‖ + 2 * π * w.coefL) * (1 / ζ) := by
  have h1 := sum_abs_cot3_sub_le hζ t n hmono hturn hd
  have h2 : ∑ j ∈ Finset.range n, |t (j + 1) - t j| ≤ 2 * π := by
    have : ∑ j ∈ Finset.range n, |t (j + 1) - t j| = ∑ j ∈ Finset.range n, (t (j + 1) - t j) :=
      Finset.sum_congr rfl fun j hj => abs_of_nonneg (sub_nonneg.2 (hmono j (Finset.mem_range.1 hj)))
    rw [this, Finset.sum_range_sub]
    linarith
  calc _ ≤ ∑ j ∈ Finset.range n, (‖w.c‖ * |cot3 (t (j + 1)) - cot3 (t j)| + w.coefL * |t (j + 1) - t j|) :=
        Finset.sum_le_sum fun j _ => w.norm_kappa_sub_le _ _
    _ = ‖w.c‖ * ∑ j ∈ Finset.range n, |cot3 (t (j + 1)) - cot3 (t j)| + w.coefL * ∑ j ∈ Finset.range n, |t (j + 1) - t j| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ‖w.c‖ * (26 / ζ) + w.coefL * (2 * π) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left h2 w.coefL_nonneg)
    _ ≤ ‖w.c‖ * (26 / ζ) + w.coefL * (2 * π) * (1 / ζ) :=
        add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg w.coefL_nonneg (by positivity)) (one_le_inv_of_tilt hζ (hd 0 (Nat.zero_le _))))
    _ = _ := by ring

theorem abs_re_div_two_I_le (x : ℂ) : |(x / (2 * Complex.I)).re| ≤ ‖x‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  linarith [norm_nonneg x]

theorem phi_turned {θ : ℝ} (hθ : 0 < tiltDist θ 0) :
    ∃ f : ℝ² → ℝ, (∀ z, |f z| ≤ (‖w.c‖ + w.coefA) / tiltDist θ 0) ∧
      ∀ (p : ℝ²) (m : ℤ), w.phi p (p + e (θ + m * (π / 3))) = f (p + e (θ + m * (π / 3))) - f p := by
  refine ⟨fun z => (w.kappa θ * w.E z / (2 * Complex.I)).re, fun z => ?_, fun p m => ?_⟩
  · refine (abs_re_div_two_I_le _).trans ?_
    rw [norm_mul, norm_E, mul_one, div_eq_mul_one_div]
    exact w.norm_kappa_le hθ le_rfl
  · have ht : Real.sin (3 * (θ + m * (π / 3))) ≠ 0 := fun h => sin_three_ne_zero hθ ((sin_three_add_int θ m).1 h)
    rw [w.phi_step p ht, kappa_add_int, ← Complex.sub_re]
    congr 1
    ring

theorem phi_chain (z : ℕ → ℝ²) (t : ℕ → ℝ) (m : ℕ) (ζ : ℝ) (hζ : 0 < ζ) (hz : ∀ j < m, z (j + 1) = z j + e (t j))
    (hmono : ∀ i j, i ≤ j → j < m → t i ≤ t j) (hturn : ∀ j < m, t j ≤ t 0 + 2 * π) (hd : ∀ j < m, ζ ≤ tiltDist (t j) 0) (ψ : ℕ → ℝ) :
    |∑ j ∈ Finset.range m, ψ j * w.phi (z j) (z (j + 1))| ≤
      (3 * (‖w.c‖ + w.coefA) + (26 * ‖w.c‖ + 2 * π * w.coefL)) / ζ * (|ψ 0| + ∑ j ∈ Finset.range m, |ψ (j + 1) - ψ j|) := by
  have hc0 := norm_nonneg w.c
  have hA0 := w.coefA_nonneg
  have hL0 := w.coefL_nonneg
  have hS : 0 ≤ (3 * (‖w.c‖ + w.coefA) + (26 * ‖w.c‖ + 2 * π * w.coefL)) / ζ := by positivity
  cases m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
    positivity
  | succ n =>
    have h1 : ∑ j ∈ Finset.range (n + 1), ψ j * w.phi (z j) (z (j + 1)) =
        ((∑ j ∈ Finset.range (n + 1), (ψ j * w.kappa (t j)) * (w.E (z (j + 1)) - w.E (z j))) / (2 * Complex.I)).re := by
      rw [Finset.sum_div, Complex.re_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [hz j hj, w.phi_step _ (sin_three_ne_zero (hζ.trans_le (hd j hj))), ← Complex.re_ofReal_mul]
      congr 1
      ring
    rw [h1]
    refine (abs_re_div_two_I_le _).trans ?_
    have h2 := norm_abel_weight_le (fun j => w.kappa (t j)) (fun j => w.E (z j)) (fun j => (w.norm_E _).le) ψ n
      (fun j hj => w.norm_kappa_le hζ (hd j (Nat.lt_succ_of_le hj)))
      (w.sum_norm_kappa_sub_le hζ t n (fun j hj => hmono j (j + 1) (Nat.le_succ j) (Nat.succ_lt_succ hj)) (hturn n (Nat.lt_succ_self n))
        fun j hj => hd j (Nat.lt_succ_of_le hj))
    refine h2.trans ?_
    rw [show 3 * ((‖w.c‖ + w.coefA) * (1 / ζ)) + (26 * ‖w.c‖ + 2 * π * w.coefL) * (1 / ζ) =
      (3 * (‖w.c‖ + w.coefA) + (26 * ‖w.c‖ + 2 * π * w.coefL)) / ζ by ring]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hS
    rw [Finset.sum_range_succ]
    linarith [abs_nonneg (ψ (n + 1) - ψ n)]

/-- **One wave has all of Proposition 3.3 but (C).** -/
theorem exists_preWave : ∃ C, PreWave w.phi w.vecP C := by
  obtain ⟨M, hM0, hM⟩ := w.exists_phi_bdd
  obtain ⟨K, hK0, hK⟩ := w.exists_phi_lip
  have hc0 := norm_nonneg w.c
  have hA0 := w.coefA_nonneg
  have hL0 := w.coefL_nonneg
  set T := 3 * (‖w.c‖ + w.coefA) + (26 * ‖w.c‖ + 2 * π * w.coefL) with hT
  have hL1 : 0 ≤ 2 * π * w.coefL := by positivity
  have hT0 : 0 ≤ T := by linarith
  refine ⟨M + K + T, ⟨fun p q => w.phi_neg p q, fun p q h => (hM p q h).trans (by linarith), fun p q p' q' h h' => ?_,
    fun p hp q hq h => w.phi_frame hp hq h, fun θ hθ => ?_, fun z t m ζ hζ h1 h2 h3 h4 ψ => ?_⟩⟩
  · exact (hK p q p' q' h h').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · obtain ⟨f, hf, h1⟩ := w.phi_turned hθ
    exact ⟨f, fun z => (hf z).trans (div_le_div_of_nonneg_right (by linarith) hθ.le), h1⟩
  · exact (w.phi_chain z t m ζ hζ h1 h2 h3 h4 ψ).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hζ.le) (by positivity))

end WaveCoef

/-- **`Φ` of a table of waves**, formula (3.4). -/
def tablePhi (ws : List WaveCoef) (p q : ℝ²) : ℝ := (ws.map fun w => w.phi p q).sum
/-- **`P` of a table of waves.** -/
def tableP (ws : List WaveCoef) : ℝ² := (ws.map fun w => w.vecP).sum

/-- **Proposition 3.3 without (C), for any table of waves.** -/
theorem exists_preWave_table (ws : List WaveCoef) : ∃ C, PreWave (tablePhi ws) (tableP ws) C := by
  induction ws with
  | nil => exact ⟨0, PreWave.zero⟩
  | cons w ws ih =>
    obtain ⟨C, hC⟩ := w.exists_preWave
    obtain ⟨D, hD⟩ := ih
    have h1 : tablePhi (w :: ws) = fun p q => w.phi p q + tablePhi ws p q := by
      funext p q
      simp [tablePhi]
    have h2 : tableP (w :: ws) = w.vecP + tableP ws := by simp [tableP]
    rw [h1, h2]
    exact ⟨C + D, hC.add hD⟩

end

end E99Hoop
