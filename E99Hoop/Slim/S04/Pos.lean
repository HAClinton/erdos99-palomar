module

public import E99Hoop.Slim.S04.LevelStmt
public import E99Hoop.Sound.Position

@[expose] public section

/-!
# The level design: the position grids

* `posStmt : PosStmt`: for any list `s` of integers with `s.length + D ≤ N` the changed table on the `N × N` positions bounds the table itself everywhere.
  The proof is that of `E99Hoop/Sound/Position.lean` (there `N = 48`, 44 entries, `D = 4`) with the numbers replaced by letters. The
  kernel is `D(x) = |Σ_j s_j e(jx)|² / Σ_j s_j² ≥ 0`, of degree `s.length - 1`.
* `fourBounds_chg`: constants for the table changed by `s` from constants for the table changed by the 44 entries of `kerS`, at the price of a factor.
* `s24` (21 entries, for 24 positions), `s32` (29 entries, for 32 positions), degree at most 3 each: their sums, `ratio_s24`, `ratio_s32`.
* `chg_factor`: the coefficients of the changed wave are those of the wave times a rational number.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

namespace Pos_

/-- `I_n = Σ_j s_j·s_(j+n)`. -/
def num (s : List ℤ) (n : ℕ) : ℤ := ((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD (j + n) 0).sum

theorem kb_num (s : List ℤ) (n : ℕ) : kb s n = (num s n : ℝ) / (num s 0 : ℝ) := rfl

theorem list_sum (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem num_eq (s : List ℤ) (n : ℕ) : num s n = ∑ j ∈ Finset.range s.length, s.getD j 0 * s.getD (j + n) 0 := list_sum _ _

theorem num_zero_pos {s : List ℤ} (h : 0 < kb s 0) : 0 < num s 0 := by
  have h1 : 0 ≤ num s 0 := by
    rw [num_eq]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine lt_of_le_of_ne h1 fun h2 => ?_
  rw [kb_num, ← h2] at h
  simp at h

/- ### The characters on `N` points -/

/-- The sum of a character over the `N` points. -/
theorem sum_ep {N : ℕ} (hN : 0 < N) (n : ℤ) (h : n.natAbs < N) :
    ∑ i ∈ Finset.range N, Pos.ep (n * ((i : ℝ) / (N : ℝ))) = if n = 0 then (N : ℂ) else 0 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs with h0
  · subst h0
    simp [Pos.ep_zero]
  · have h1 : ∀ i ∈ Finset.range N, Pos.ep (n * ((i : ℝ) / (N : ℝ))) = Pos.ep ((n : ℝ) / (N : ℝ)) ^ i := fun i _ => by
      rw [← Pos.ep_nat_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl h1]
    have h2 : Pos.ep ((n : ℝ) / (N : ℝ)) ≠ 1 := by
      rw [Ne, Pos.ep_eq_one_iff]
      rintro ⟨m, hm⟩
      have h3 : (n : ℝ) = (m : ℝ) * (N : ℝ) := (div_eq_iff hNr).1 hm
      have h4 : n = m * (N : ℤ) := by exact_mod_cast h3
      have h5 : n.natAbs = m.natAbs * N := by rw [h4, Int.natAbs_mul, Int.natAbs_natCast]
      rcases Nat.eq_zero_or_pos m.natAbs with h6 | h6
      · rw [h6, zero_mul] at h5
        exact h0 (Int.natAbs_eq_zero.1 h5)
      · have h7 : N ≤ m.natAbs * N := Nat.le_mul_of_pos_left N h6
        omega
    have h5 : Pos.ep ((n : ℝ) / (N : ℝ)) ^ N = 1 := by
      rw [← Pos.ep_nat_mul, Pos.ep_eq_one_iff]
      exact ⟨n, by field_simp⟩
    have h6 := geom_sum_mul (Pos.ep ((n : ℝ) / (N : ℝ))) N
    rw [h5, sub_self] at h6
    exact (mul_eq_zero.1 h6).resolve_right (sub_ne_zero.2 h2)

/- ### The kernel -/

/-- One row of the pairs with a given difference. -/
theorem row_sum (s : List ℤ) (j n : ℕ) :
    (∑ l ∈ Finset.range s.length, if l = j + n then s.getD j 0 * s.getD l 0 else 0) = s.getD j 0 * s.getD (j + n) 0 := by
  rw [Finset.sum_ite_eq' (Finset.range s.length) (j + n) fun l : ℕ => s.getD j 0 * s.getD l 0]
  split_ifs with h
  · rfl
  · have h1 : s.length ≤ j + n := by simpa using h
    rw [List.getD_eq_default _ _ h1, mul_zero]

/-- The pairs with the difference `p`. -/
theorem num_pairs (s : List ℤ) (p : ℤ) :
    (∑ j ∈ Finset.range s.length, ∑ l ∈ Finset.range s.length, if p - ((j : ℤ) - (l : ℤ)) = 0 then s.getD j 0 * s.getD l 0 else 0) =
      num s p.natAbs := by
  rw [num_eq]
  rcases le_total 0 p with hp | hp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← row_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = l + p.natAbs
    · rw [if_pos h, if_pos (by omega), mul_comm]
    · rw [if_neg h, if_neg (by omega)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← row_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = j + p.natAbs
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

/-- `Σ_j s_j e(jx)`. -/
def amp (s : List ℤ) (x : ℝ) : ℂ := ∑ j ∈ Finset.range s.length, ((s.getD j 0 : ℤ) : ℂ) * Pos.ep (j * x)

/-- The weight of the point `i/N` for the coordinate `x`: `D(x - i/N)/N`. -/
def ker (s : List ℤ) (N : ℕ) (x : ℝ) (i : ℕ) : ℝ := Complex.normSq (amp s (x - (i : ℝ) / (N : ℝ))) / ((N : ℝ) * (num s 0 : ℝ))

theorem ker_nonneg {s : List ℤ} (h0 : 0 < num s 0) (N : ℕ) (x : ℝ) (i : ℕ) : 0 ≤ ker s N x i := by
  have h : (0 : ℝ) < (num s 0 : ℝ) := by exact_mod_cast h0
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

theorem normSq_amp (s : List ℤ) (u : ℝ) : ((Complex.normSq (amp s u) : ℝ) : ℂ) =
    ∑ j ∈ Finset.range s.length, ∑ l ∈ Finset.range s.length,
      ((s.getD j 0 * s.getD l 0 : ℤ) : ℂ) * Pos.ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * u) := by
  rw [← Complex.mul_conj, amp, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_intCast, Pos.ep_conj, show (((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * u = j * u + -(l * u) by push_cast; ring, Pos.ep_add]
  push_cast
  ring

/-- One pair of the kernel against one character. -/
theorem pair_sum {L N : ℕ} (hN : 0 < N) (p : ℤ) (hp : L + p.natAbs ≤ N) (x : ℝ) {j l : ℕ} (hj : j < L) (hl : l < L) :
    ∑ i ∈ Finset.range N, Pos.ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * (x - (i : ℝ) / (N : ℝ))) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) =
      if p - ((j : ℤ) - (l : ℤ)) = 0 then (N : ℂ) * Pos.ep (p * x) else 0 := by
  have h1 : ∀ i ∈ Finset.range N, Pos.ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * (x - (i : ℝ) / (N : ℝ))) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) =
      Pos.ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * x) * Pos.ep (((p - ((j : ℤ) - (l : ℤ)) : ℤ) : ℝ) * ((i : ℝ) / (N : ℝ))) := fun i _ => by
    rw [← Pos.ep_add, ← Pos.ep_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_ep hN _ (by omega)]
  split_ifs with h
  · rw [show ((j : ℤ) - (l : ℤ)) = p by omega, mul_comm]
  · rw [mul_zero]

/-- **The kernel reproduces the characters of degree at most `N - s.length`, up to the factor `b_|p|`.** -/
theorem ker_sum {s : List ℤ} {N : ℕ} (hN : 0 < N) (h00 : 0 < num s 0) (p : ℤ) (hp : s.length + p.natAbs ≤ N) (x : ℝ) :
    ∑ i ∈ Finset.range N, (ker s N x i : ℂ) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) = (kb s p.natAbs : ℂ) * Pos.ep (p * x) := by
  have h0 : ((num s 0 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h00.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : ∑ i ∈ Finset.range N, ((Complex.normSq (amp s (x - (i : ℝ) / (N : ℝ))) : ℝ) : ℂ) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) =
      (N : ℂ) * ((num s p.natAbs : ℤ) : ℂ) * Pos.ep (p * x) := by
    simp only [normSq_amp, Finset.sum_mul]
    rw [Finset.sum_comm, ← num_pairs s p, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, pair_sum hN p hp x (Finset.mem_range.1 hj) (Finset.mem_range.1 hl)]
    split_ifs
    · ring
    · simp
  have h2 : ∀ i ∈ Finset.range N, (ker s N x i : ℂ) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) =
      ((Complex.normSq (amp s (x - (i : ℝ) / (N : ℝ))) : ℝ) : ℂ) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) *
        (1 / ((N : ℂ) * ((num s 0 : ℤ) : ℂ))) := fun i _ => by
    rw [ker]
    push_cast
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, h1, kb_num]
  push_cast
  field_simp

/-- The weights have the sum 1. -/
theorem ker_total {s : List ℤ} {N : ℕ} (hN : 0 < N) (h00 : 0 < num s 0) (hs : s.length ≤ N) (x : ℝ) : ∑ i ∈ Finset.range N, ker s N x i = 1 := by
  have h0 : (num s 0 : ℝ) ≠ 0 := by exact_mod_cast h00.ne'
  have h := ker_sum hN h00 0 (by simpa using hs) x
  simp only [Int.cast_zero, zero_mul, Pos.ep_zero, mul_one, Int.natAbs_zero] at h
  rw [kb_num, div_self h0] at h
  exact_mod_cast h

/- ### The changed wave -/

theorem k_chg (s : List ℤ) (w : WaveCoef) : (chg s w).k = w.k := rfl

theorem E_chg (s : List ℤ) (w : WaveCoef) (z : ℝ²) : (chg s w).E z = w.E z := rfl

theorem trigU_chg (s : List ℤ) (w : WaveCoef) (u : ℝ²) :
    (chg s w).trigU u = w.trigU u / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  rw [WaveCoef.trigU, WaveCoef.trigU, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [chg]
  ring

theorem W_chg (s : List ℤ) (w : WaveCoef) (u : ℝ²) : (chg s w).W u = w.W u / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  rw [WaveCoef.W, WaveCoef.W, trigU_chg, k_chg]
  simp only [chg]
  ring

theorem chord_chg (s : List ℤ) (w : WaveCoef) (α A ψ : ℝ) :
    (chg s w).chord α A ψ = w.chord α A ψ / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  rw [WaveCoef.chord, WaveCoef.chord, WaveCoef.shape, WaveCoef.shape, W_chg, W_chg, E_chg, k_chg]
  ring

/-- One wave: the mean of the changed wave over the positions is the wave. -/
theorem wave_mean {s : List ℤ} {N : ℕ} (hN : 0 < N) (h00 : 0 < num s 0) (w : WaveCoef) (hp : s.length + w.p.natAbs ≤ N)
    (hq : s.length + w.q.natAbs ≤ N) (hb1 : 0 < kb s w.p.natAbs) (hb2 : 0 < kb s w.q.natAbs) (X : ℂ) (x y : ℝ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ker s N x i * ker s N y j *
      (X / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) * w.E (gridN N i j)).re = (X * w.E (x • e 0 + y • e (π / 3))).re := by
  have hc1 : (kb s w.p.natAbs : ℂ) ≠ 0 := by exact_mod_cast hb1.ne'
  have hc2 : (kb s w.q.natAbs : ℂ) ≠ 0 := by exact_mod_cast hb2.ne'
  have h1 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ((ker s N x i * ker s N y j : ℝ) : ℂ) *
      (X / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) * w.E (gridN N i j)) = X * w.E (x • e 0 + y • e (π / 3)) := by
    have h2 : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, ((ker s N x i * ker s N y j : ℝ) : ℂ) *
        (X / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) * w.E (gridN N i j)) =
        X / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) *
          (((ker s N x i : ℂ) * Pos.ep (w.p * ((i : ℝ) / (N : ℝ)))) * ((ker s N y j : ℂ) * Pos.ep (w.q * ((j : ℝ) / (N : ℝ))))) :=
      fun i _ j _ => by
        rw [gridN, Pos.E_ep]
        push_cast
        ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (h2 i hi)]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, ker_sum hN h00 _ hp, ker_sum hN h00 _ hq, Pos.E_ep]
    push_cast
    field_simp
  rw [← h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => (Complex.re_ofReal_mul _ _).symm

/-- The table: the mean of the changed sum round the triangle over the positions is the sum itself. -/
theorem table_mean {s : List ℤ} {N D : ℕ} (hN : 0 < N) (h00 : 0 < num s 0) (hsN : s.length + D ≤ N) (hb : ∀ i ≤ D, 0 < kb s i)
    (ws : List WaveCoef) (hws : ∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) (α A₁ A₂ ω x y : ℝ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ker s N x i * ker s N y j *
      circSum (tablePhi (ws.map (chg s))) (gridN N i j) ω α A₁ (π - A₁ - A₂) =
      circSum (tablePhi ws) (x • e 0 + y • e (π / 3)) ω α A₁ (π - A₁ - A₂) := by
  have hs : A₁ + A₂ + (π - A₁ - A₂) = π := by ring
  simp only [circSum_eq _ _ ω α A₁ A₂ (π - A₁ - A₂) hs]
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h1 := ih fun v hv => hws v (List.mem_cons_of_mem _ hv)
    obtain ⟨hp, hq⟩ := hws w List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [h1, ← wave_mean hN h00 w (by omega) (by omega) (hb _ hp) (hb _ hq) _ x y]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [chord_chg, chord_chg, chord_chg, E_chg, ← add_div, ← add_div]

end Pos_

/-- **Between the positions:** the changed table on the `N × N` positions bounds the table itself everywhere, at a fixed turn. -/
theorem posStmt : PosStmt := by
  intro s N D hsN hb ws hws α A₁ A₂ ω c h O
  have h00 : 0 < Pos_.num s 0 := Pos_.num_zero_pos (hb 0 (Nat.zero_le D))
  have hs : 0 < s.length := by
    rcases Nat.eq_zero_or_pos s.length with h1 | h1
    · rw [Pos_.num_eq, h1] at h00
      simp at h00
    · exact h1
  have hN : 0 < N := by omega
  obtain ⟨x, y, rfl⟩ := Pos.exists_cell O
  rw [← Pos_.table_mean hN h00 hsN hb ws hws]
  calc _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, Pos_.ker s N x i * Pos_.ker s N y j * c :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (h i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))
            (mul_nonneg (Pos_.ker_nonneg h00 N x i) (Pos_.ker_nonneg h00 N y j))
    _ = c := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, Pos_.ker_total hN h00 (show s.length ≤ N by omega), one_mul, mul_one]

/-- `b_n` from the two integer sums. -/
theorem kb_eq (s : List ℤ) (n : ℕ) (a b : ℤ) (ha : ((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD (j + n) 0).sum = a)
    (hb : ((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD j 0).sum = b) : kb s n = (a : ℝ) / (b : ℝ) := by
  rw [kb, ha, hb]

/- ### The constants of the changed table -/

/-- The eleven `c`-constants times `κ`; the `a`-constants (of the table itself) as they are. -/
def scaleC (κ : ℝ) (C : StepConst) : StepConst where
  a20 := C.a20
  a10 := C.a10
  a11 := C.a11
  a02 := C.a02
  a01 := C.a01
  c40 := κ * C.c40
  c31 := κ * C.c31
  c22 := κ * C.c22
  c21 := κ * C.c21
  c13 := κ * C.c13
  c12 := κ * C.c12
  c11 := κ * C.c11
  c04 := κ * C.c04
  c03 := κ * C.c03
  c02 := κ * C.c02
  c01 := κ * C.c01

/-- Larger constants serve too. -/
theorem FourBounds.mono {ws : List WaveCoef} {C C' : StepConst} (h : FourBounds ws C) (h40 : C.c40 ≤ C'.c40) (h31 : C.c31 ≤ C'.c31)
    (h22 : C.c22 ≤ C'.c22) (h21 : C.c21 ≤ C'.c21) (h13 : C.c13 ≤ C'.c13) (h12 : C.c12 ≤ C'.c12) (h11 : C.c11 ≤ C'.c11) (h04 : C.c04 ≤ C'.c04)
    (h03 : C.c03 ≤ C'.c03) (h02 : C.c02 ≤ C'.c02) (h01 : C.c01 ≤ C'.c01) : FourBounds ws C' :=
  ⟨fun t => (h.k40 t).trans h40, fun t => (h.k31 t).trans h31, fun t => (h.k22 t).trans h22, fun t => (h.k21 t).trans h21,
    fun t => (h.k13 t).trans h13, fun t => (h.k12 t).trans h12, fun t => (h.k11 t).trans h11, fun t => (h.k04 t).trans h04,
    fun t => (h.k03 t).trans h03, fun t => (h.k02 t).trans h02, fun t => (h.k01 t).trans h01⟩

namespace Pos_

theorem wt_chg (s : List ℤ) (w : WaveCoef) (t : ℝ) : wt (chg s w) t = wt w t / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  rw [wt, wt, W_chg]

theorem iteratedDeriv_wt_chg (s : List ℤ) (w : WaveCoef) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (wt (chg s w)) t = iteratedDeriv j (wt w) t / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  induction j generalizing t with
  | zero => simp only [iteratedDeriv_zero, wt_chg]
  | succ j ih =>
    have h := (hasDerivAt_wt w j t).div_const ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ)
    rw [iteratedDeriv_succ, show iteratedDeriv j (wt (chg s w)) = fun x : ℝ => iteratedDeriv j (wt w) x /
      ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) from funext ih]
    exact h.deriv

/-- The condition on the numbers of one wave. -/
def Rat (s : List ℤ) (κ : ℝ) (w : WaveCoef) : Prop :=
  0 < kb s w.p.natAbs * kb s w.q.natAbs ∧ 0 < kerB w.p.natAbs * kerB w.q.natAbs ∧
    kerB w.p.natAbs * kerB w.q.natAbs ≤ κ * (kb s w.p.natAbs * kb s w.q.natAbs)

theorem derivSum_chg_le {ws : List WaveCoef} (s : List ℤ) (κ : ℝ) (h : ∀ w ∈ ws, Rat s κ w) (j i : ℕ) (t : ℝ) :
    derivSum (ws.map (chg s)) j i t ≤ κ * derivSum (ws.map changed) j i t := by
  rw [derivSum_eq, derivSum_eq, List.map_map, List.map_map, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun w hw => ?_
  obtain ⟨h1, h2, h3⟩ := h w hw
  simp only [Function.comp_apply, k_changed, k_chg, iteratedDeriv_wt_changed, iteratedDeriv_wt_chg]
  rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1, abs_of_pos h2, mul_left_comm]
  have hpi := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
  calc _ ≤ ‖iteratedDeriv j (wt w) t‖ * (κ * (kb s w.p.natAbs * kb s w.q.natAbs)) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = _ := by ring

end Pos_

/-- **Constants for the table changed by `s`** from constants for the table changed by the 44 entries of `kerS`. (`0 ≤ κ` is needed for the empty
table only.) -/
theorem fourBounds_chg {ws : List WaveCoef} {C : StepConst} (s : List ℤ) (κ : ℝ) (hκ : 0 ≤ κ)
    (h : ∀ w ∈ ws, 0 < kb s w.p.natAbs * kb s w.q.natAbs ∧ 0 < kerB w.p.natAbs * kerB w.q.natAbs ∧
      kerB w.p.natAbs * kerB w.q.natAbs ≤ κ * (kb s w.p.natAbs * kb s w.q.natAbs))
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s)) (scaleC κ C) := by
  have k := Pos_.derivSum_chg_le s κ h
  have m : ∀ {x y : ℝ}, x ≤ y → κ * x ≤ κ * y := fun hxy => mul_le_mul_of_nonneg_left hxy hκ
  exact ⟨fun t => (k _ _ t).trans (m (hF.k40 t)), fun t => (k _ _ t).trans (m (hF.k31 t)), fun t => (k _ _ t).trans (m (hF.k22 t)),
    fun t => (k _ _ t).trans (m (hF.k21 t)), fun t => (k _ _ t).trans (m (hF.k13 t)), fun t => (k _ _ t).trans (m (hF.k12 t)),
    fun t => (k _ _ t).trans (m (hF.k11 t)), fun t => (k _ _ t).trans (m (hF.k04 t)), fun t => (k _ _ t).trans (m (hF.k03 t)),
    fun t => (k _ _ t).trans (m (hF.k02 t)), fun t => (k _ _ t).trans (m (hF.k01 t))⟩

/- ### The two lists -/

/-- The integers nearest to `1000·sin(πj/22)`, `j = 1, …, 21`: for `N = 24` positions a side and `D = 3`. -/
def s24 : List ℤ := [142, 282, 415, 541, 655, 756, 841, 910, 959, 990, 1000, 990, 959, 910, 841, 756, 655, 541, 415, 282, 142]

/-- The integers nearest to `1000·sin(πj/30)`, `j = 1, …, 29`: for `N = 32` positions a side and `D = 3`. -/
def s32 : List ℤ := [105, 208, 309, 407, 500, 588, 669, 743, 809, 866, 914, 951, 978, 995, 1000, 995, 978, 951, 914, 866, 809, 743, 669, 588, 500, 407,
  309, 208, 105]

theorem s24_length : s24.length + 3 = 24 := rfl
theorem s32_length : s32.length + 3 = 32 := rfl

namespace Pos_

theorem kerB_0 : kerB 0 = ((22501250 : ℤ) : ℝ) / ((22501250 : ℤ) : ℝ) := kerB_eq _ _ _ (by decide +kernel) (by decide +kernel)
theorem kerB_1 : kerB 1 = ((22446435 : ℤ) : ℝ) / ((22501250 : ℤ) : ℝ) := kerB_eq _ _ _ (by decide +kernel) (by decide +kernel)
theorem kerB_2 : kerB 2 = ((22287166 : ℤ) : ℝ) / ((22501250 : ℤ) : ℝ) := kerB_eq _ _ _ (by decide +kernel) (by decide +kernel)
theorem kerB_3 : kerB 3 = ((22029001 : ℤ) : ℝ) / ((22501250 : ℤ) : ℝ) := kerB_eq _ _ _ (by decide +kernel) (by decide +kernel)
theorem num24_0 : num s24 0 = 11000634 := by decide +kernel
theorem num24_1 : num s24 1 = 10888660 := by decide +kernel
theorem num24_2 : num s24 2 = 10575194 := by decide +kernel
theorem num24_3 : num s24 3 = 10086614 := by decide +kernel
theorem kb24_0 : kb s24 0 = ((11000634 : ℤ) : ℝ) / ((11000634 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb24_1 : kb s24 1 = ((10888660 : ℤ) : ℝ) / ((11000634 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb24_2 : kb s24 2 = ((10575194 : ℤ) : ℝ) / ((11000634 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb24_3 : kb s24 3 = ((10086614 : ℤ) : ℝ) / ((11000634 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem num32_0 : num s32 0 = 15003032 := by decide +kernel
theorem num32_1 : num s32 1 = 14920842 := by decide +kernel
theorem num32_2 : num s32 2 = 14686203 := by decide +kernel
theorem num32_3 : num s32 3 = 14312410 := by decide +kernel
theorem kb32_0 : kb s32 0 = ((15003032 : ℤ) : ℝ) / ((15003032 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb32_1 : kb s32 1 = ((14920842 : ℤ) : ℝ) / ((15003032 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb32_2 : kb s32 2 = ((14686203 : ℤ) : ℝ) / ((15003032 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb32_3 : kb s32 3 = ((14312410 : ℤ) : ℝ) / ((15003032 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)

end Pos_

theorem kb_s24_pos : ∀ i ≤ 3, 0 < kb s24 i := by
  intro i hi
  interval_cases i <;> simp only [Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3] <;> norm_num

/-- **The ratios** `b_i·b_j` of the 44 entries over those of `s24`; rounded up:

| `|p|`, `|q|` | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 0 | 1.0000 | 1.0079 | 1.0304 | 1.0678 |
| 1 | 1.0079 | 1.0158 | 1.0384 | 1.0761 |
| 2 | 1.0304 | 1.0384 | 1.0616 | 1.1002 |
| 3 | 1.0678 | 1.0761 | 1.1002 | 1.1401 |

The least factor of three decimals for all pairs. -/
theorem ratio_s24 : ∀ i ≤ 3, ∀ j ≤ 3, kerB i * kerB j ≤ 1141 / 1000 * (kb s24 i * kb s24 j) := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> simp only [Pos_.kerB_0, Pos_.kerB_1, Pos_.kerB_2, Pos_.kerB_3, Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3] <;> norm_num

/-- The least factor of three decimals for all pairs but `(3, 3)`, which no wave of the tables has. -/
theorem ratio_s24' : ∀ i ≤ 3, ∀ j ≤ 3, i + j ≤ 5 → kerB i * kerB j ≤ 1101 / 1000 * (kb s24 i * kb s24 j) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> first
    | (exfalso; omega)
    | (simp only [Pos_.kerB_0, Pos_.kerB_1, Pos_.kerB_2, Pos_.kerB_3, Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3]; norm_num)

/-- `fourBounds_chg` for `s24` and any table with `|p|, |q| ≤ 3`. -/
theorem fourBounds_s24 {ws : List WaveCoef} {C : StepConst} (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3)
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s24)) (scaleC (1141 / 1000) C) :=
  fourBounds_chg s24 _ (by norm_num) (fun w hw => ⟨mul_pos (kb_s24_pos _ (hws w hw).1) (kb_s24_pos _ (hws w hw).2),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.trans (by norm_num))).1,
    ratio_s24 _ (hws w hw).1 _ (hws w hw).2⟩) hF

/-- The same with the smaller factor, for a table without a wave `|p| = |q| = 3`. -/
theorem fourBounds_s24' {ws : List WaveCoef} {C : StepConst}
    (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5)
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s24)) (scaleC (1101 / 1000) C) :=
  fourBounds_chg s24 _ (by norm_num) (fun w hw => ⟨mul_pos (kb_s24_pos _ (hws w hw).1) (kb_s24_pos _ (hws w hw).2.1),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.1.trans (by norm_num))).1,
    ratio_s24' _ (hws w hw).1 _ (hws w hw).2.1 (hws w hw).2.2⟩) hF

theorem kb_s32_pos : ∀ i ≤ 3, 0 < kb s32 i := by
  intro i hi
  interval_cases i <;> simp only [Pos_.kb32_0, Pos_.kb32_1, Pos_.kb32_2, Pos_.kb32_3] <;> norm_num

/-- **The ratios** `b_i·b_j` of the 44 entries over those of `s32`; rounded up:

| `|p|`, `|q|` | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 0 | 1.0000 | 1.0031 | 1.0119 | 1.0263 |
| 1 | 1.0031 | 1.0062 | 1.0150 | 1.0294 |
| 2 | 1.0119 | 1.0150 | 1.0239 | 1.0385 |
| 3 | 1.0263 | 1.0294 | 1.0385 | 1.0532 |

The least factor of three decimals for all pairs. -/
theorem ratio_s32 : ∀ i ≤ 3, ∀ j ≤ 3, kerB i * kerB j ≤ 1054 / 1000 * (kb s32 i * kb s32 j) := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> simp only [Pos_.kerB_0, Pos_.kerB_1, Pos_.kerB_2, Pos_.kerB_3, Pos_.kb32_0, Pos_.kb32_1, Pos_.kb32_2, Pos_.kb32_3] <;> norm_num

/-- The least factor of three decimals for all pairs but `(3, 3)`, which no wave of the tables has. -/
theorem ratio_s32' : ∀ i ≤ 3, ∀ j ≤ 3, i + j ≤ 5 → kerB i * kerB j ≤ 1039 / 1000 * (kb s32 i * kb s32 j) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> first
    | (exfalso; omega)
    | (simp only [Pos_.kerB_0, Pos_.kerB_1, Pos_.kerB_2, Pos_.kerB_3, Pos_.kb32_0, Pos_.kb32_1, Pos_.kb32_2, Pos_.kb32_3]; norm_num)

/-- `fourBounds_chg` for `s32` and any table with `|p|, |q| ≤ 3`. -/
theorem fourBounds_s32 {ws : List WaveCoef} {C : StepConst} (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3)
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s32)) (scaleC (1054 / 1000) C) :=
  fourBounds_chg s32 _ (by norm_num) (fun w hw => ⟨mul_pos (kb_s32_pos _ (hws w hw).1) (kb_s32_pos _ (hws w hw).2),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.trans (by norm_num))).1,
    ratio_s32 _ (hws w hw).1 _ (hws w hw).2⟩) hF

/-- The same with the smaller factor, for a table without a wave `|p| = |q| = 3`. -/
theorem fourBounds_s32' {ws : List WaveCoef} {C : StepConst}
    (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5)
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s32)) (scaleC (1039 / 1000) C) :=
  fourBounds_chg s32 _ (by norm_num) (fun w hw => ⟨mul_pos (kb_s32_pos _ (hws w hw).1) (kb_s32_pos _ (hws w hw).2.1),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.1.trans (by norm_num))).1,
    ratio_s32' _ (hws w hw).1 _ (hws w hw).2.1 (hws w hw).2.2⟩) hF


/- ### The coefficients of the changed wave -/

namespace Pos_

theorem fac (a b c : ℝ) (x : ℂ) : x / ((a / b * (c / b) : ℝ) : ℂ) = ((b ^ 2 / (a * c) : ℝ) : ℂ) * x := by
  rw [div_mul_div_comm, div_eq_mul_inv, ← Complex.ofReal_inv, inv_div, ← pow_two, mul_comm]

end Pos_

/-- **The coefficients of the changed wave** are those of the wave times the rational number `I_0² / (I_|p|·I_|q|)`, `I_n = Σ_j s_j·s_(j+n)`
(`Pos_.num`; the values for `s24` and `s32`: `Pos_.num24_0`, …, `Pos_.num32_3`). -/
theorem chg_factor (s : List ℤ) (r : IntWave) :
    (chg s r.toCoef).p = r.p ∧ (chg s r.toCoef).q = r.q ∧ (chg s r.toCoef).deg = r.α.length ∧
    (chg s r.toCoef).c =
      (((Pos_.num s 0 : ℝ) ^ 2 / ((Pos_.num s r.p.natAbs : ℝ) * (Pos_.num s r.q.natAbs : ℝ)) : ℝ) : ℂ) * coef20 r.c ∧
    (∀ j : ℕ, (chg s r.toCoef).α j =
      (((Pos_.num s 0 : ℝ) ^ 2 / ((Pos_.num s r.p.natAbs : ℝ) * (Pos_.num s r.q.natAbs : ℝ)) : ℝ) : ℂ) * coef20 (r.α.getD j (0, 0))) ∧
    ∀ j : ℕ, (chg s r.toCoef).β j =
      (((Pos_.num s 0 : ℝ) ^ 2 / ((Pos_.num s r.p.natAbs : ℝ) * (Pos_.num s r.q.natAbs : ℝ)) : ℝ) : ℂ) * coef20 (r.β.getD j (0, 0)) :=
  ⟨rfl, rfl, rfl, Pos_.fac _ _ _ _, fun _ => Pos_.fac _ _ _ _, fun _ => Pos_.fac _ _ _ _⟩

end

end E99Hoop.Slim.S04
