module

public import E99Hoop.Cert.Spec

@[expose] public section

/-!
# Rounding, first part: nodes, turns, offsets and the weights of the interpolation (push PAIRCERT, helper D)

* `Par.Good` in numbers: `nn = mm·n`, `st·n = 12·2^20`; `node_modEq`: the node `I`, `j` turns later, is `I + mm·j` (mod `nn`);
* `cnd`: the sums over nodes as complex numbers;
* `weights`: the four weights of `interp` against the Lagrange weights;
* `lag4_eq`: `lag4` at `2πj/n + fine β + 2πk`; `dirErr`: one direction, integers against `lag4`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/- ### The parameters -/

namespace Par.Good

variable {P : Par} (h : P.Good)

omit h in
theorem rd_nn_pos' (P : Par) : 0 < P.nn := by
  have : 0 < 2 ^ P.L := by positivity
  unfold Par.nn
  omega

include h

theorem rd_n_pos : 0 < P.n := Nat.mul_pos (by have := h.c_lo; omega) h.nc_pos

theorem rd_nn_eq : P.nn = P.mm * P.n := (Nat.div_mul_cancel h.nodes).symm

theorem rd_st_eq : P.st * P.n = 12 * 2 ^ 20 := Nat.div_mul_cancel h.turns

theorem rd_nn_pos : 0 < P.nn := (fun _ => rd_nn_pos' P) h

theorem rd_mm_pos : 0 < P.mm := by
  have h1 := h.rd_nn_pos
  rw [h.rd_nn_eq] at h1
  exact Nat.pos_of_mul_pos_right h1

theorem rd_st_pos : 0 < P.st := by
  have h1 := h.rd_st_eq
  rcases Nat.eq_zero_or_pos P.st with h0 | h0
  · rw [h0] at h1
    norm_num at h1
  · exact h0

theorem rd_F_pos : 0 < P.F := by
  have := h.su_hi
  omega

end Par.Good

namespace Round

/-- The node `I`, read `j` turns later. -/
theorem node_modEq {P : Par} (h : P.Good) (I j : ℕ) :
    I % P.nn % P.mm + P.mm * ((j + I % P.nn / P.mm) % P.n) ≡ I + P.mm * j [MOD P.nn] := by
  have h1 : P.mm * ((j + I % P.nn / P.mm) % P.n) ≡ P.mm * (j + I % P.nn / P.mm) [MOD P.mm * P.n] := (Nat.mod_modEq _ _).mul_left' _
  rw [← h.rd_nn_eq] at h1
  have h2 := h1.add_left (I % P.nn % P.mm)
  refine h2.trans ?_
  have h3 : I % P.nn % P.mm + P.mm * (j + I % P.nn / P.mm) = I % P.nn + P.mm * j := by
    have := Nat.mod_add_div (I % P.nn) P.mm
    rw [mul_add]
    omega
  rw [h3]
  exact (Nat.mod_modEq _ _).add_right _

/- ### Functions with the period `2π` -/

/-- Period `2π`. -/
def Per (g : ℝ → ℂ) : Prop := ∀ (β : ℝ) (k : ℤ), g (β + k * (2 * π)) = g β

theorem e_per (β : ℝ) (k : ℤ) : e (β + k * (2 * π)) = e β := by
  apply ext2
  · simp only [e_zero_coord, Real.cos_add_int_mul_two_pi]
  · simp only [e_one_coord, Real.sin_add_int_mul_two_pi]

theorem gw_per (w : WaveCoef) : Per (gw w) := by
  intro β k
  simp only [gw, e_per]

theorem Per.congr {g : ℝ → ℂ} (hg : Per g) {N : ℕ} (hN : 0 < N) {a b : ℕ} (h : a ≡ b [MOD N]) : g (2 * π * (a : ℝ) / N) = g (2 * π * (b : ℝ) / N) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.1 h)
  have h1 : (b : ℝ) = a + N * k := by
    have : (b : ℤ) = a + N * k := by linarith
    exact_mod_cast this
  rw [h1, ← hg (2 * π * (a : ℝ) / N) k]
  congr 1
  field_simp

/- ### Sums over nodes as complex numbers -/

/-- `Σ w·(digit)` over nodes. -/
def cnd (P : Par) (z : ℕ → ℕ → ℂ) (l : List Node) (j : ℕ) : ℂ := (l.map fun nd : Node => (nd.w : ℂ) * z nd.r ((j + nd.s / P.F) % P.n)).sum

/-- A pair of integers as a complex number. -/
def cz (z : ℤ × ℤ) : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩

theorem cnd_append (P : Par) (z : ℕ → ℕ → ℂ) (l m : List Node) (j : ℕ) : cnd P z (l ++ m) j = cnd P z l j + cnd P z m j := by
  simp [cnd]

theorem cnd_cz (P : Par) (f : ℕ → ℕ → ℤ × ℤ) (l : List Node) (j : ℕ) :
    cnd P (fun r j => cz (f r j)) l j = cz (ndSum P (fun r j => (f r j).1) l j, ndSum P (fun r j => (f r j).2) l j) := by
  induction l with
  | nil => apply Complex.ext <;> simp [cnd, ndSum, cz]
  | cons nd l ih =>
    simp only [cnd, ndSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    apply Complex.ext <;> simp [cz]

theorem appL_eq {α : Type} (l m : List α) : appL l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a :: appL l m = _
    rw [ih]
    rfl

/-- One node against `g`. -/
theorem node_term {P : Par} (h : P.Good) (z : ℕ → ℕ → ℂ) (I w j : ℕ) :
    ((nodeAt P.con I w).w : ℂ) * z (nodeAt P.con I w).r ((j + (nodeAt P.con I w).s / P.F) % P.n) =
      (w : ℂ) * z (I % P.nn % P.mm) ((j + I % P.nn / P.mm) % P.n) := by
  have h1 : (nodeAt P.con I w).s / P.F = I % P.nn / P.mm := by
    change P.F * (I % P.nn / P.mm) / P.F = _
    exact Nat.mul_div_cancel_left _ h.rd_F_pos
  rw [h1]
  rfl

/- ### The weights -/

theorem natdiv (N M : ℕ) : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M ∧ (N : ℝ) / M < ((N / M : ℕ) : ℝ) + 1 := by
  rw [← Nat.floor_div_eq_div (K := ℝ) N M]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

/-- The first weight (its sign is minus). -/
def L0 (x : ℝ) : ℝ := x * (1 - x) * (2 - x) / 6
/-- The second weight. -/
def L1 (x : ℝ) : ℝ := (1 + x) * (1 - x) * (2 - x) / 2
/-- The third weight. -/
def L2 (x : ℝ) : ℝ := (1 + x) * x * (2 - x) / 2
/-- The fourth weight (its sign is minus). -/
def L3 (x : ℝ) : ℝ := (1 + x) * x * (1 - x) / 6

theorem L_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ L0 x ∧ 0 ≤ L1 x ∧ 0 ≤ L2 x ∧ 0 ≤ L3 x := by
  have h2 : 0 ≤ 1 - x := by linarith
  have h3 : 0 ≤ 2 - x := by linarith
  have h4 : 0 ≤ 1 + x := by linarith
  unfold L0 L1 L2 L3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

theorem L_sum (x : ℝ) : L1 x = 1 + L0 x + L3 x - L2 x := by
  unfold L0 L1 L2 L3
  ring

theorem L_small (x : ℝ) : L0 x + L3 x ≤ 1 / 8 := by
  unfold L0 L3
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- The weights of `interp`: `t` the fraction in units of `1/D`, `D = 2^τ`. -/
theorem weights (τ s t : ℕ) (hs : s ≤ 3 * τ) (ht : t < 2 ^ τ) :
    let u0 : ℕ := t * (2 ^ τ - t) * (2 * 2 ^ τ - t) / (6 * 2 ^ (3 * τ - s)) + 1
    let u3 : ℕ := (2 ^ τ + t) * t * (2 ^ τ - t) / (6 * 2 ^ (3 * τ - s)) + 1
    let u2 : ℕ := (2 ^ τ + t) * t * (2 * 2 ^ τ - t) / (2 * 2 ^ (3 * τ - s))
    let x : ℝ := (t : ℝ) / 2 ^ τ
    |(u0 : ℝ) - 2 ^ s * L0 x| ≤ 1 ∧ |((2 ^ s + u0 + u3 - u2 : ℕ) : ℝ) - 2 ^ s * L1 x| ≤ 3 ∧ |(u2 : ℝ) - 2 ^ s * L2 x| ≤ 1 ∧ |(u3 : ℝ) - 2 ^ s * L3 x| ≤ 1 ∧
      u2 ≤ 2 ^ s + u0 + u3 := by
  intro u0 u3 u2 x
  have hD : (0 : ℝ) < 2 ^ τ := by positivity
  have hM : (0 : ℝ) < 2 ^ (3 * τ - s) := by positivity
  have hW : (0 : ℝ) < 2 ^ s := by positivity
  have hDM : (2 : ℝ) ^ (3 * τ - s) * 2 ^ s = (2 ^ τ) ^ 3 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have htx : (t : ℝ) = x * 2 ^ τ := by
    change (t : ℝ) = (t : ℝ) / 2 ^ τ * 2 ^ τ
    field_simp
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have : (t : ℝ) < 2 ^ τ := by exact_mod_cast ht
    exact (div_le_one hD).2 this.le
  have e1 : ((2 ^ τ - t : ℕ) : ℝ) = 2 ^ τ - t := by
    rw [Nat.cast_sub ht.le]
    push_cast
    ring
  have e2 : ((2 * 2 ^ τ - t : ℕ) : ℝ) = 2 * 2 ^ τ - t := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have a0 : ((t * (2 ^ τ - t) * (2 * 2 ^ τ - t) : ℕ) : ℝ) / ((6 * 2 ^ (3 * τ - s) : ℕ) : ℝ) = 2 ^ s * L0 x := by
    rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
    push_cast
    rw [div_eq_iff (by positivity), htx]
    unfold L0
    linear_combination (-(x * (1 - x) * (2 - x))) * hDM
  have a3 : (((2 ^ τ + t) * t * (2 ^ τ - t) : ℕ) : ℝ) / ((6 * 2 ^ (3 * τ - s) : ℕ) : ℝ) = 2 ^ s * L3 x := by
    rw [Nat.cast_mul, Nat.cast_mul, e1]
    push_cast
    rw [div_eq_iff (by positivity), htx]
    unfold L3
    linear_combination (-((1 + x) * x * (1 - x))) * hDM
  have a2 : (((2 ^ τ + t) * t * (2 * 2 ^ τ - t) : ℕ) : ℝ) / ((2 * 2 ^ (3 * τ - s) : ℕ) : ℝ) = 2 ^ s * L2 x := by
    rw [Nat.cast_mul, Nat.cast_mul, e2]
    push_cast
    rw [div_eq_iff (by positivity), htx]
    unfold L2
    linear_combination (-((1 + x) * x * (2 - x))) * hDM
  have b0 := natdiv (t * (2 ^ τ - t) * (2 * 2 ^ τ - t)) (6 * 2 ^ (3 * τ - s))
  have b3 := natdiv ((2 ^ τ + t) * t * (2 ^ τ - t)) (6 * 2 ^ (3 * τ - s))
  have b2 := natdiv ((2 ^ τ + t) * t * (2 * 2 ^ τ - t)) (2 * 2 ^ (3 * τ - s))
  rw [a0] at b0
  rw [a3] at b3
  rw [a2] at b2
  have c0 : (u0 : ℝ) = ((t * (2 ^ τ - t) * (2 * 2 ^ τ - t) / (6 * 2 ^ (3 * τ - s)) : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have c3 : (u3 : ℝ) = (((2 ^ τ + t) * t * (2 ^ τ - t) / (6 * 2 ^ (3 * τ - s)) : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have c2 : (u2 : ℝ) = (((2 ^ τ + t) * t * (2 * 2 ^ τ - t) / (2 * 2 ^ (3 * τ - s)) : ℕ) : ℝ) := rfl
  rw [← c2] at b2
  have hL := L_nonneg hx0 hx1
  have hs1 : (2 : ℝ) ^ s * L1 x = 2 ^ s + 2 ^ s * L0 x + 2 ^ s * L3 x - 2 ^ s * L2 x := by
    rw [L_sum]
    ring
  have hL1 : 0 ≤ (2 : ℝ) ^ s * L1 x := mul_nonneg hW.le hL.2.1
  have hle : u2 ≤ 2 ^ s + u0 + u3 := by
    have : (u2 : ℝ) ≤ 2 ^ s + u0 + u3 := by linarith [b0.2, b3.2, b2.1]
    exact_mod_cast this
  have c1 : ((2 ^ s + u0 + u3 - u2 : ℕ) : ℝ) = 2 ^ s + u0 + u3 - u2 := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [c1, hs1]
  refine ⟨?_, ?_, ?_, ?_, hle⟩ <;> rw [abs_le] <;> constructor <;> linarith [b0.1, b0.2, b3.1, b3.2, b2.1, b2.2]

/- ### `lag4` at the node numbers -/

/-- `lag4` when the integer part `m` and the fraction `x` are known. -/
theorem lag4_of (N : ℕ) (g : ℝ → ℂ) (β : ℝ) (m : ℤ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (h : β * N / (2 * π) = m + x) :
    lag4 N g β = -((L0 x : ℝ) : ℂ) * g (2 * π * ((m : ℝ) - 1) / N) + ((L1 x : ℝ) : ℂ) * g (2 * π * (m : ℝ) / N) + ((L2 x : ℝ) : ℂ) * g (2 * π * ((m : ℝ) + 1) / N) -
      ((L3 x : ℝ) : ℂ) * g (2 * π * ((m : ℝ) + 2) / N) := by
  have hf : ⌊β * N / (2 * π)⌋ = m := by
    rw [h, Int.floor_eq_iff]
    constructor <;> linarith
  have hx : β * N / (2 * π) - ((⌊β * N / (2 * π)⌋ : ℤ) : ℝ) = x := by
    rw [hf, h]
    ring
  simp only [lag4]
  rw [hx, hf]
  simp only [L0, L1, L2, L3]
  push_cast
  ring

/-- The number of the second node, `j` turns later. -/
def mid (P : Par) (β j : ℕ) : ℕ := β / 2 ^ P.tau + P.nn + P.mm * j

/-- The fraction between the nodes. -/
def frac (P : Par) (β : ℕ) : ℝ := ((β % 2 ^ P.tau : ℕ) : ℝ) / 2 ^ P.tau

theorem frac_mem (P : Par) (β : ℕ) : 0 ≤ frac P β ∧ frac P β < 1 := by
  have hD : (0 : ℝ) < 2 ^ P.tau := by positivity
  have h1 : β % 2 ^ P.tau < 2 ^ P.tau := Nat.mod_lt _ (by positivity)
  refine ⟨by unfold frac; positivity, ?_⟩
  unfold frac
  rw [div_lt_one hD]
  exact_mod_cast h1

/-- The value of `g` at the node `ν`. -/
def nv (P : Par) (g : ℝ → ℂ) (ν : ℕ) : ℂ := g (2 * π * (ν : ℝ) / P.nn)

theorem fine_nodes {P : Par} (h : P.Good) (β j : ℕ) (k : ℤ) :
    (2 * π * j / P.n + fine P β + k * (2 * π)) * P.nn / (2 * π) = ((((β / 2 ^ P.tau + P.mm * j : ℕ) : ℤ) + k * P.nn : ℤ) : ℝ) + frac P β := by
  have hpi := Real.pi_pos
  have hD : (0 : ℝ) < 2 ^ P.tau := by positivity
  have hn : (0 : ℝ) < P.n := by exact_mod_cast h.rd_n_pos
  have h1 : (β : ℝ) = 2 ^ P.tau * ((β / 2 ^ P.tau : ℕ) : ℝ) + ((β % 2 ^ P.tau : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod β (2 ^ P.tau)).symm
  have h2 : (P.nn : ℝ) = P.mm * P.n := by exact_mod_cast h.rd_nn_eq
  have h3 : (2 : ℝ) ^ (20 + P.ff) = 2 ^ P.tau * 2 ^ P.L := by
    rw [← pow_add]
    congr 1
    have := h.L_hi
    unfold Par.tau
    omega
  have h4 : (P.nn : ℝ) = 12 * 2 ^ P.L := by
    unfold Par.nn
    push_cast
    ring
  have h5 : fine P β * P.nn / (2 * π) = (β : ℝ) / 2 ^ P.tau := by
    unfold fine
    rw [h3, h4]
    field_simp
    ring
  have h6 : 2 * π * j / P.n * P.nn / (2 * π) = P.mm * j := by
    rw [h2]
    field_simp
  have h7 : (β : ℝ) / 2 ^ P.tau = ((β / 2 ^ P.tau : ℕ) : ℝ) + frac P β := by
    unfold frac
    rw [div_eq_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne']
    linarith
  have h8 : (k : ℝ) * (2 * π) * P.nn / (2 * π) = k * P.nn := by
    field_simp
  rw [add_mul, add_mul, add_div, add_div, h5, h6, h7, h8]
  generalize β / 2 ^ P.tau = q
  push_cast
  ring

theorem lag4_eq {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (β j : ℕ) (k : ℤ) :
    lag4 P.nn g (2 * π * j / P.n + fine P β + k * (2 * π)) =
      -((L0 (frac P β) : ℝ) : ℂ) * nv P g (mid P β j - 1) + ((L1 (frac P β) : ℝ) : ℂ) * nv P g (mid P β j) + ((L2 (frac P β) : ℝ) : ℂ) * nv P g (mid P β j + 1) -
        ((L3 (frac P β) : ℝ) : ℂ) * nv P g (mid P β j + 2) := by
  have hnn : (P.nn : ℝ) ≠ 0 := by
    have := h.rd_nn_pos
    positivity
  have hx := frac_mem P β
  rw [lag4_of P.nn g _ _ _ hx.1 hx.2 (fine_nodes h β j k)]
  have hm : 1 ≤ mid P β j := by
    have := h.rd_nn_pos
    unfold mid
    generalize β / 2 ^ P.tau = q
    omega
  have key : ∀ (c : ℝ) (ν : ℕ), (ν : ℝ) = (mid P β j : ℝ) + c →
      g (2 * π * (((((β / 2 ^ P.tau + P.mm * j : ℕ) : ℤ) + k * P.nn : ℤ) : ℝ) + c) / P.nn) = nv P g ν := by
    intro c ν hν
    unfold nv
    rw [hν, ← hg (2 * π * ((mid P β j : ℝ) + c) / P.nn) (k - 1)]
    congr 1
    unfold mid
    generalize β / 2 ^ P.tau = q
    push_cast
    field_simp
    ring
  have k0 := key (-1) (mid P β j - 1) (by rw [Nat.cast_sub hm]; push_cast; ring)
  have k1 := key 0 (mid P β j) (by ring)
  have k2 := key 1 (mid P β j + 1) (by push_cast; ring)
  have k3 := key 2 (mid P β j + 2) (by push_cast; ring)
  rw [← k0, ← k1, ← k2, ← k3, add_zero, ← sub_eq_add_neg]

/- ### One direction -/

/-- What the errors of the weights cost. -/
def nodeQ (P : Par) (β j : ℕ) (g : ℝ → ℂ) : ℝ :=
  ‖nv P g (mid P β j - 1)‖ + 3 * ‖nv P g (mid P β j)‖ + ‖nv P g (mid P β j + 1)‖ + ‖nv P g (mid P β j + 2)‖

/-- A bound of the interpolated value. -/
def nodeB (P : Par) (β j : ℕ) (g : ℝ → ℂ) : ℝ :=
  L0 (frac P β) * ‖nv P g (mid P β j - 1)‖ + L1 (frac P β) * ‖nv P g (mid P β j)‖ + L2 (frac P β) * ‖nv P g (mid P β j + 1)‖ + L3 (frac P β) * ‖nv P g (mid P β j + 2)‖

theorem norm_lag4_le {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (β j : ℕ) (k : ℤ) :
    ‖lag4 P.nn g (2 * π * j / P.n + fine P β + k * (2 * π))‖ ≤ nodeB P β j g := by
  have hx := frac_mem P β
  obtain ⟨h0, h1, h2, h3⟩ := L_nonneg hx.1 hx.2.le
  rw [lag4_eq h hg]
  refine (norm_sub_le _ _).trans ?_
  unfold nodeB
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]

/-- One term: the weight `u` for `W·L`, the digit `z` for `S·v`. -/
theorem term_err {u S W L c : ℝ} {z v : ℂ} (hu : 0 ≤ u) (hS : 0 ≤ S) (h1 : |u - W * L| ≤ c) (h2 : ‖z - S * v‖ ≤ √2) :
    ‖(u : ℂ) * z - (S : ℂ) * W * (L * v)‖ ≤ √2 * u + S * (c * ‖v‖) := by
  have e1 : (u : ℂ) * z - (S : ℂ) * W * (L * v) = (u : ℂ) * (z - S * v) + (S : ℂ) * (((u - W * L : ℝ) : ℂ) * v) := by
    push_cast
    ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hu
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hS, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hS

/-- **One direction:** the sums over the nodes of `interp` against `lag4`. -/
theorem dirErr {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (z : ℕ → ℕ → ℂ)
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖z r j - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (r + P.mm * j)‖ ≤ √2) (β j : ℕ) (k : ℤ) :
    ‖cnd P z (interp P.con β).1 j - cnd P z (interp P.con β).2 j -
        ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * lag4 P.nn g (2 * π * j / P.n + fine P β + k * (2 * π))‖ ≤
      √2 * (5 / 4 * 2 ^ P.sw + 4) + 2 ^ P.sm * nodeQ P β j g := by
  have hD : 0 < 2 ^ P.tau := by positivity
  have hw := weights P.tau P.sw (β % 2 ^ P.tau) h.tau_sw (Nat.mod_lt _ hD)
  simp only at hw
  set t : ℕ := β % 2 ^ P.tau with ht
  set u0 : ℕ := t * (2 ^ P.tau - t) * (2 * 2 ^ P.tau - t) / (6 * 2 ^ (3 * P.tau - P.sw)) + 1 with hu0
  set u3 : ℕ := (2 ^ P.tau + t) * t * (2 ^ P.tau - t) / (6 * 2 ^ (3 * P.tau - P.sw)) + 1 with hu3
  set u2 : ℕ := (2 ^ P.tau + t) * t * (2 * 2 ^ P.tau - t) / (2 * 2 ^ (3 * P.tau - P.sw)) with hu2
  set u1 : ℕ := 2 ^ P.sw + u0 + u3 - u2 with hu1
  have hfr : ((t : ℕ) : ℝ) / 2 ^ P.tau = frac P β := rfl
  rw [hfr] at hw
  obtain ⟨w0, w1, w2, w3, hle⟩ := hw
  set I : ℕ := β / 2 ^ P.tau + P.nn with hI
  have hnn := h.rd_nn_pos
  have hint : interp P.con β = ([nodeAt P.con I u1, nodeAt P.con (I + 1) u2], [nodeAt P.con (I - 1) u0, nodeAt P.con (I + 2) u3]) := by
    have hs : Nat.shiftRight β P.tau = β / 2 ^ P.tau := Nat.shiftRight_eq_div_pow β P.tau
    rw [hI, ← hs]
    rfl
  -- a digit against the node
  have hd : ∀ J : ℕ, ‖z (J % P.nn % P.mm) ((j + J % P.nn / P.mm) % P.n) - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (J + P.mm * j)‖ ≤ √2 := by
    intro J
    have h1 := hz (J % P.nn % P.mm) (Nat.mod_lt _ h.rd_mm_pos) ((j + J % P.nn / P.mm) % P.n) (Nat.mod_lt _ h.rd_n_pos)
    have h2 : nv P g (J % P.nn % P.mm + P.mm * ((j + J % P.nn / P.mm) % P.n)) = nv P g (J + P.mm * j) := hg.congr hnn (node_modEq h J j)
    rwa [h2] at h1
  have hS : (0 : ℝ) ≤ 2 ^ P.sm := by positivity
  have t0 := term_err (Nat.cast_nonneg u0) hS w0 (hd (I - 1))
  have t1 := term_err (Nat.cast_nonneg u1) hS w1 (hd I)
  have t2 := term_err (Nat.cast_nonneg u2) hS w2 (hd (I + 1))
  have t3 := term_err (Nat.cast_nonneg u3) hS w3 (hd (I + 2))
  have m0 : I - 1 + P.mm * j = mid P β j - 1 := by
    unfold mid
    rw [hI]
    generalize β / 2 ^ P.tau = q
    omega
  have m1 : I + P.mm * j = mid P β j := rfl
  have m2 : I + 1 + P.mm * j = mid P β j + 1 := by
    unfold mid
    omega
  have m3 : I + 2 + P.mm * j = mid P β j + 2 := by
    unfold mid
    omega
  rw [m0] at t0
  rw [m1] at t1
  rw [m2] at t2
  rw [m3] at t3
  rw [hint, lag4_eq h hg]
  simp only [cnd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, node_term h]
  -- the total weight
  have hx := frac_mem P β
  have hsum : (u0 : ℝ) + u1 + u2 + u3 ≤ 5 / 4 * 2 ^ P.sw + 4 := by
    have h1 : (u1 : ℝ) = 2 ^ P.sw + u0 + u3 - u2 := by
      rw [hu1, Nat.cast_sub hle]
      push_cast
      ring
    have a0 := (abs_le.1 w0).2
    have a3 := (abs_le.1 w3).2
    have hW : (0 : ℝ) < 2 ^ P.sw := by positivity
    have a4 := mul_le_mul_of_nonneg_left (L_small (frac P β)) hW.le
    rw [h1]
    linarith
  have hsum2 := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg 2)
  unfold nodeQ
  set Z0 : ℂ := z ((I - 1) % P.nn % P.mm) ((j + (I - 1) % P.nn / P.mm) % P.n)
  set Z1 : ℂ := z (I % P.nn % P.mm) ((j + I % P.nn / P.mm) % P.n)
  set Z2 : ℂ := z ((I + 1) % P.nn % P.mm) ((j + (I + 1) % P.nn / P.mm) % P.n)
  set Z3 : ℂ := z ((I + 2) % P.nn % P.mm) ((j + (I + 2) % P.nn / P.mm) % P.n)
  set V0 : ℂ := nv P g (mid P β j - 1)
  set V1 : ℂ := nv P g (mid P β j)
  set V2 : ℂ := nv P g (mid P β j + 1)
  set V3 : ℂ := nv P g (mid P β j + 2)
  set x : ℝ := frac P β
  simp only [Complex.ofReal_natCast] at t0 t1 t2 t3
  have e1 : (u1 : ℂ) * Z1 + (u2 : ℂ) * Z2 - ((u0 : ℂ) * Z0 + (u3 : ℂ) * Z3) -
      ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (-((L0 x : ℝ) : ℂ) * V0 + ((L1 x : ℝ) : ℂ) * V1 + ((L2 x : ℝ) : ℂ) * V2 - ((L3 x : ℝ) : ℂ) * V3) =
      (((u1 : ℂ) * Z1 - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (((L1 x : ℝ) : ℂ) * V1)) +
        ((u2 : ℂ) * Z2 - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (((L2 x : ℝ) : ℂ) * V2))) -
      (((u0 : ℂ) * Z0 - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (((L0 x : ℝ) : ℂ) * V0)) +
        ((u3 : ℂ) * Z3 - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (((L3 x : ℝ) : ℂ) * V3))) := by
    ring
  rw [e1]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) ((norm_add_le _ _).trans (add_le_add t0 t3))).trans ?_)
  linarith

end Round

end

end E99Hoop.PairCert
