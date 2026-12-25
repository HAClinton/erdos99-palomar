module

public import E99Hoop.Sound.Consts

@[expose] public section

/-!
# The positions (push HSOUND, helper POS; `cert/CERT_READY.md`, 10)

`positionLemma`: the changed table on the 48 × 48 positions bounds the table itself everywhere, at a fixed shape and turn.

The kernel is `D(x) = |Σ_j s_j e(jx)|² / Σ_j s_j² ≥ 0`, of degree 43. For `|p| ≤ 4` the mean over 48 points gives
`(1/48) Σ_i D(x - i/48) e(p i/48) = b_|p| e(px)` (`ker_sum`), as `43 + 4 < 48`. So the sum round the triangle at `O = x·e 0 + y·e 60°` is the mean of
the changed one over the positions, with weights `≥ 0` of sum 1.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

namespace Pos

/- ### The characters -/

/-- `exp(2πix)`. -/
def ep (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

theorem ep_add (x y : ℝ) : ep (x + y) = ep x * ep y := by
  rw [ep, ep, ep, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ep_zero : ep 0 = 1 := by simp [ep]

theorem ep_conj (x : ℝ) : (starRingEnd ℂ) (ep x) = ep (-x) := by
  rw [ep, ep, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem ep_nat_mul (n : ℕ) (x : ℝ) : ep (n * x) = ep x ^ n := by
  rw [ep, ep, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ep_eq_one_iff (x : ℝ) : ep x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [ep, Complex.exp_eq_one_iff]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((2 * π * x : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]
      push_cast
      ring
    have h2 : 2 * π * x = n * (2 * π) := by exact_mod_cast h1
    exact mul_left_cancel₀ hpi (by rw [h2]; ring)
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- The sum of a character over the 48 points. -/
theorem sum_ep (n : ℤ) (h : n.natAbs < 48) : ∑ i ∈ Finset.range 48, ep (n * ((i : ℝ) / 48)) = if n = 0 then 48 else 0 := by
  split_ifs with h0
  · subst h0
    simp [ep_zero]
  · have h1 : ∀ i ∈ Finset.range 48, ep (n * ((i : ℝ) / 48)) = ep ((n : ℝ) / 48) ^ i := fun i _ => by
      rw [← ep_nat_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl h1]
    have h2 : ep ((n : ℝ) / 48) ≠ 1 := by
      rw [Ne, ep_eq_one_iff]
      rintro ⟨m, hm⟩
      have h3 : (n : ℝ) = 48 * m := by
        rw [← hm]
        ring
      have h4 : n = 48 * m := by exact_mod_cast h3
      omega
    have h5 : ep ((n : ℝ) / 48) ^ 48 = 1 := by
      rw [← ep_nat_mul, ep_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    have h6 := geom_sum_mul (ep ((n : ℝ) / 48)) 48
    rw [h5, sub_self] at h6
    exact (mul_eq_zero.1 h6).resolve_right (sub_ne_zero.2 h2)

/- ### The kernel -/

/-- `Σ_j s_j·s_(j+n)`. -/
def num (n : ℕ) : ℤ := ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum

theorem kerB_num (n : ℕ) : kerB n = (num n : ℝ) / (num 0 : ℝ) := rfl

theorem num_zero_pos : 0 < num 0 := by
  rw [num]
  decide +kernel

/-- The pairs with the difference `p`. -/
theorem num_pairs (p : ℤ) (hp : p.natAbs ≤ 4) :
    (∑ j ∈ Finset.range 44, ∑ l ∈ Finset.range 44, if p - ((j : ℤ) - (l : ℤ)) = 0 then kerS.getD j 0 * kerS.getD l 0 else 0) = num p.natAbs := by
  have h : ∀ q ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ),
      (∑ j ∈ Finset.range 44, ∑ l ∈ Finset.range 44, if q - ((j : ℤ) - (l : ℤ)) = 0 then kerS.getD j 0 * kerS.getD l 0 else 0) =
        ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + q.natAbs) 0).sum := by decide +kernel
  refine h p ?_
  have h1 : -4 ≤ p ∧ p ≤ 4 := by omega
  obtain ⟨h2, h3⟩ := h1
  interval_cases p <;> simp

/-- `Σ_j s_j e(jx)`. -/
def amp (x : ℝ) : ℂ := ∑ j ∈ Finset.range 44, ((kerS.getD j 0 : ℤ) : ℂ) * ep (j * x)

/-- The weight of the point `i/48` for the coordinate `x`: `D(x - i/48)/48`. -/
def ker (x : ℝ) (i : ℕ) : ℝ := Complex.normSq (amp (x - (i : ℝ) / 48)) / (48 * (num 0 : ℝ))

theorem ker_nonneg (x : ℝ) (i : ℕ) : 0 ≤ ker x i := by
  have h : (0 : ℝ) < (num 0 : ℝ) := by exact_mod_cast num_zero_pos
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

theorem normSq_amp (u : ℝ) : ((Complex.normSq (amp u) : ℝ) : ℂ) =
    ∑ j ∈ Finset.range 44, ∑ l ∈ Finset.range 44, ((kerS.getD j 0 * kerS.getD l 0 : ℤ) : ℂ) * ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * u) := by
  rw [← Complex.mul_conj, amp, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_intCast, ep_conj, show (((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * u = j * u + -(l * u) by push_cast; ring, ep_add]
  push_cast
  ring

/-- One pair of the kernel against one character. -/
theorem pair_sum (p : ℤ) (hp : p.natAbs ≤ 4) (x : ℝ) {j l : ℕ} (hj : j < 44) (hl : l < 44) :
    ∑ i ∈ Finset.range 48, ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * (x - (i : ℝ) / 48)) * ep (p * ((i : ℝ) / 48)) =
      if p - ((j : ℤ) - (l : ℤ)) = 0 then 48 * ep (p * x) else 0 := by
  have h1 : ∀ i ∈ Finset.range 48, ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * (x - (i : ℝ) / 48)) * ep (p * ((i : ℝ) / 48)) =
      ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * x) * ep (((p - ((j : ℤ) - (l : ℤ)) : ℤ) : ℝ) * ((i : ℝ) / 48)) := fun i _ => by
    rw [← ep_add, ← ep_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_ep _ (by omega)]
  split_ifs with h
  · rw [show ((j : ℤ) - (l : ℤ)) = p by omega, mul_comm]
  · rw [mul_zero]

/-- **The kernel reproduces the characters of degree at most 4, up to the factor `b_|p|`.** -/
theorem ker_sum (p : ℤ) (hp : p.natAbs ≤ 4) (x : ℝ) :
    ∑ i ∈ Finset.range 48, (ker x i : ℂ) * ep (p * ((i : ℝ) / 48)) = (kerB p.natAbs : ℂ) * ep (p * x) := by
  have h0 : ((num 0 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast num_zero_pos.ne'
  have h1 : ∑ i ∈ Finset.range 48, ((Complex.normSq (amp (x - (i : ℝ) / 48)) : ℝ) : ℂ) * ep (p * ((i : ℝ) / 48)) =
      48 * ((num p.natAbs : ℤ) : ℂ) * ep (p * x) := by
    simp only [normSq_amp, Finset.sum_mul]
    rw [Finset.sum_comm, ← num_pairs p hp, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, pair_sum p hp x (Finset.mem_range.1 hj) (Finset.mem_range.1 hl)]
    split_ifs
    · ring
    · simp
  have h2 : ∀ i ∈ Finset.range 48, (ker x i : ℂ) * ep (p * ((i : ℝ) / 48)) =
      ((Complex.normSq (amp (x - (i : ℝ) / 48)) : ℝ) : ℂ) * ep (p * ((i : ℝ) / 48)) * (1 / (48 * ((num 0 : ℤ) : ℂ))) := fun i _ => by
    rw [ker]
    push_cast
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, h1, kerB_num]
  push_cast
  field_simp

/-- The weights have the sum 1. -/
theorem ker_total (x : ℝ) : ∑ i ∈ Finset.range 48, ker x i = 1 := by
  have h0 : (num 0 : ℝ) ≠ 0 := by exact_mod_cast num_zero_pos.ne'
  have h := ker_sum 0 (by norm_num) x
  simp only [Int.cast_zero, zero_mul, ep_zero, mul_one, Int.natAbs_zero] at h
  rw [kerB_num, div_self h0] at h
  exact_mod_cast h

/- ### The changed wave -/

theorem W_changed (w : WaveCoef) (u : ℝ²) : (changed w).W u = w.W u / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
  have h1 : (changed w).trigU u = w.trigU u / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
    rw [WaveCoef.trigU, WaveCoef.trigU, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [changed]
    ring
  rw [WaveCoef.W, WaveCoef.W, h1, k_changed]
  simp only [changed]
  ring

theorem E_changed (w : WaveCoef) (z : ℝ²) : (changed w).E z = w.E z := rfl

theorem chord_changed (w : WaveCoef) (α A ψ : ℝ) :
    (changed w).chord α A ψ = w.chord α A ψ / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
  rw [WaveCoef.chord, WaveCoef.chord, WaveCoef.shape, WaveCoef.shape, W_changed, W_changed, E_changed, k_changed]
  ring

theorem E_ep (w : WaveCoef) (x y : ℝ) : w.E (x • e 0 + y • e (π / 3)) = ep (w.p * x) * ep (w.q * y) := by
  rw [w.E_cell, ← ep_add, ep]

/-- One wave: the mean of the changed wave over the positions is the wave. -/
theorem wave_mean (w : WaveCoef) (hp : w.p.natAbs ≤ 4) (hq : w.q.natAbs ≤ 4) (X : ℂ) (x y : ℝ) :
    ∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, ker x i * ker y j *
      (X / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) * w.E (gridPt i j)).re = (X * w.E (x • e 0 + y • e (π / 3))).re := by
  have hb1 : (kerB w.p.natAbs : ℂ) ≠ 0 := by exact_mod_cast (kerB_mem hp).1.ne'
  have hb2 : (kerB w.q.natAbs : ℂ) ≠ 0 := by exact_mod_cast (kerB_mem hq).1.ne'
  have h1 : ∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, ((ker x i * ker y j : ℝ) : ℂ) *
      (X / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) * w.E (gridPt i j)) = X * w.E (x • e 0 + y • e (π / 3)) := by
    have h2 : ∀ i ∈ Finset.range 48, ∀ j ∈ Finset.range 48, ((ker x i * ker y j : ℝ) : ℂ) *
        (X / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) * w.E (gridPt i j)) =
        X / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) *
          (((ker x i : ℂ) * ep (w.p * ((i : ℝ) / 48))) * ((ker y j : ℂ) * ep (w.q * ((j : ℝ) / 48)))) := fun i _ j _ => by
      rw [gridPt, E_ep]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (h2 i hi)]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, ker_sum _ hp, ker_sum _ hq, E_ep]
    push_cast
    field_simp
  rw [← h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => (Complex.re_ofReal_mul _ _).symm

/-- The table: the mean of the changed sum round the triangle over the positions is the sum itself. -/
theorem table_mean (ws : List WaveCoef) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (α A₁ A₂ ω x y : ℝ) :
    ∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, ker x i * ker y j *
      circSum (tablePhi (ws.map changed)) (gridPt i j) ω α A₁ (π - A₁ - A₂) =
      circSum (tablePhi ws) (x • e 0 + y • e (π / 3)) ω α A₁ (π - A₁ - A₂) := by
  have hs : A₁ + A₂ + (π - A₁ - A₂) = π := by ring
  simp only [circSum_eq _ _ ω α A₁ A₂ (π - A₁ - A₂) hs]
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h1 := ih fun v hv => hws v (List.mem_cons_of_mem _ hv)
    obtain ⟨hp, hq⟩ := hws w List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [h1, ← wave_mean w hp hq _ x y]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [chord_changed, chord_changed, chord_changed, E_changed, ← add_div, ← add_div]

/-- Every point is `x·e 0 + y·e 60°`. -/
theorem exists_cell (O : ℝ²) : ∃ x y : ℝ, O = x • e 0 + y • e (π / 3) := by
  have h3 : √3 ≠ 0 := by positivity
  refine ⟨O 0 - O 1 / √3, 2 * O 1 / √3, ext2 ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_zero, Real.cos_pi_div_three]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_zero, Real.sin_pi_div_three]
    field_simp
    ring

end Pos

/-- **Between the positions:** the changed table on the 48 × 48 positions bounds the table itself everywhere, at a fixed turn. -/
theorem positionLemma (ws : List WaveCoef) : PositionLemma ws := by
  intro hws α A₁ A₂ ω c h O
  obtain ⟨x, y, rfl⟩ := Pos.exists_cell O
  rw [← Pos.table_mean ws hws]
  calc _ ≤ ∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, Pos.ker x i * Pos.ker y j * c :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (h i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)) (mul_nonneg (Pos.ker_nonneg x i) (Pos.ker_nonneg y j))
    _ = c := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, Pos.ker_total, one_mul, mul_one]

end

end E99Hoop.Sound
