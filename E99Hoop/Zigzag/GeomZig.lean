module

public import E99Hoop.Zigzag.GeomSides

@[expose] public section

/-!
# The broken line of the sawtooth (Lean push HZIG, helper E)

Two directions `φ₁`, `φ₂` with `S = sin(φ₂ - φ₁) > 0` and weights with `lam e φ₁ + lam' e φ₂ = e 0`. One period of the line is `a = M lam` along `e φ₁`, then `b = M lam'` along `e φ₂`;
it starts at `(i M, -D₀)`. With `H₁`, `H₂` the levels over the two directions at `(0, -D₀)`, the height is `g = sup_i min (H₁ - i β, H₂ + (i + 1) α)`, `α = a S`, `β = b S`.

* `lvl_ct`, `lvl_cf`, `turn_ct`, `turn_cf`: the levels and positions on the sides in terms of `H₁`, `H₂`.
* `ZD.sides`: this line fulfils `Sides`, once `α` and `β` are large against the heights of the pieces.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

namespace Ge

noncomputable section

/-- The numbers of the broken line. -/
structure ZD where
  φ₁ : ℝ
  φ₂ : ℝ
  lam : ℝ
  lam' : ℝ
  M : ℝ
  D₀ : ℝ

namespace ZD

variable (Q : ZD)

def S : ℝ := Real.sin (Q.φ₂ - Q.φ₁)
def α : ℝ := Q.M * Q.lam * Q.S
def β : ℝ := Q.M * Q.lam' * Q.S
def o : ℝ² := !₂[0, -Q.D₀]
def H₁ (z : ℝ²) : ℝ := lvl Q.o Q.φ₁ z
def H₂ (z : ℝ²) : ℝ := lvl Q.o Q.φ₂ z

/-- The corner where the first side of the period `i` starts. -/
def ct (i : ℤ) : ℝ² := !₂[(i : ℝ) * Q.M, -Q.D₀]

/-- The corner where the second side of the period `i` starts. -/
def cf (i : ℤ) : ℝ² := Q.ct i + (Q.M * Q.lam) • e Q.φ₁

/-- Above both sides of the period `i`. -/
def f (i : ℤ) (z : ℝ²) : ℝ := min (Q.H₁ z - i * Q.β) (Q.H₂ z + (i + 1) * Q.α)

/-- The signed height over the line. -/
def g (z : ℝ²) : ℝ := ⨆ i : ℤ, Q.f i z

structure Ok : Prop where
  s : Q.lam * Real.sin Q.φ₁ + Q.lam' * Real.sin Q.φ₂ = 0
  c : Q.lam * Real.cos Q.φ₁ + Q.lam' * Real.cos Q.φ₂ = 1
  S0 : 0 < Q.S
  l0 : 0 < Q.lam
  l0' : 0 < Q.lam'
  M0 : 0 < Q.M

variable {Q}

theorem Ok.sin₁ (h : Q.Ok) : Real.sin Q.φ₁ = -(Q.lam' * Q.S) := by
  rw [S, Real.sin_sub]
  linear_combination -Real.sin Q.φ₁ * h.c + Real.cos Q.φ₁ * h.s

theorem Ok.sin₂ (h : Q.Ok) : Real.sin Q.φ₂ = Q.lam * Q.S := by
  rw [S, Real.sin_sub]
  linear_combination -Real.sin Q.φ₂ * h.c + Real.cos Q.φ₂ * h.s

theorem Ok.α0 (h : Q.Ok) : 0 < Q.α := mul_pos (mul_pos h.M0 h.l0) h.S0
theorem Ok.β0 (h : Q.Ok) : 0 < Q.β := mul_pos (mul_pos h.M0 h.l0') h.S0

theorem H₁_eq (z : ℝ²) : Q.H₁ z = -z 0 * Real.sin Q.φ₁ + (z 1 + Q.D₀) * Real.cos Q.φ₁ := by
  rw [H₁, Price.lvl_eq]
  change -(z 0 - 0) * _ + (z 1 - -Q.D₀) * _ = _
  ring

theorem H₂_eq (z : ℝ²) : Q.H₂ z = -z 0 * Real.sin Q.φ₂ + (z 1 + Q.D₀) * Real.cos Q.φ₂ := by
  rw [H₂, Price.lvl_eq]
  change -(z 0 - 0) * _ + (z 1 - -Q.D₀) * _ = _
  ring

theorem ct_zero (i : ℤ) : Q.ct i 0 = i * Q.M := rfl
theorem ct_one (i : ℤ) : Q.ct i 1 = -Q.D₀ := rfl

theorem cf_zero (i : ℤ) : Q.cf i 0 = i * Q.M + Q.M * Q.lam * Real.cos Q.φ₁ := by
  rw [cf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ct_zero, e_zero_coord]

theorem cf_one (i : ℤ) : Q.cf i 1 = -Q.D₀ + Q.M * Q.lam * Real.sin Q.φ₁ := by
  rw [cf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ct_one, e_one_coord]

theorem lvl_ct (h : Q.Ok) (i : ℤ) (z : ℝ²) : lvl (Q.ct i) Q.φ₁ z = Q.H₁ z - i * Q.β := by
  rw [H₁_eq, Price.lvl_eq, ct_zero, ct_one, β]
  linear_combination i * Q.M * h.sin₁

theorem lvl_cf (h : Q.Ok) (i : ℤ) (z : ℝ²) : lvl (Q.cf i) Q.φ₂ z = Q.H₂ z + (i + 1) * Q.α := by
  have hS : Q.S = Real.sin Q.φ₂ * Real.cos Q.φ₁ - Real.cos Q.φ₂ * Real.sin Q.φ₁ := by rw [S, Real.sin_sub]
  rw [H₂_eq, Price.lvl_eq, cf_zero, cf_one, α]
  linear_combination i * Q.M * h.sin₂ - Q.M * Q.lam * hS

theorem turn_ct (h : Q.Ok) (i : ℤ) (z : ℝ²) :
    Q.H₂ z + i * Q.α = -Q.S * pos (Q.ct i) Q.φ₁ z + Real.cos (Q.φ₂ - Q.φ₁) * lvl (Q.ct i) Q.φ₁ z := by
  have h1 := Real.sin_sq_add_cos_sq Q.φ₁
  have h2 : i * Q.α = i * Q.M * Real.sin Q.φ₂ := by rw [h.sin₂, α]; ring
  rw [h2, H₂_eq, Price.lvl_eq, Price.pos_eq, ct_zero, ct_one, S, Real.sin_sub, Real.cos_sub]
  linear_combination ((z 0 - i * Q.M) * Real.sin Q.φ₂ - (z 1 + Q.D₀) * Real.cos Q.φ₂) * h1

theorem turn_cf (h : Q.Ok) (i : ℤ) (z : ℝ²) :
    Q.H₁ z - i * Q.β = Q.S * pos (Q.cf i) Q.φ₂ z + Real.cos (Q.φ₂ - Q.φ₁) * lvl (Q.cf i) Q.φ₂ z := by
  have h1 := Real.sin_sq_add_cos_sq Q.φ₂
  have h2 : i * Q.β = -(i * Q.M * Real.sin Q.φ₁) := by rw [h.sin₁, β]; ring
  rw [h2, H₁_eq, Price.lvl_eq, Price.pos_eq, cf_zero, cf_one, S, Real.sin_sub, Real.cos_sub]
  linear_combination ((z 0 - i * Q.M) * Real.sin Q.φ₁ - (z 1 + Q.D₀) * Real.cos Q.φ₁) * h1

/-- The height over the horizontal. -/
theorem height (h : Q.Ok) (z : ℝ²) : Q.lam * Q.H₁ z + Q.lam' * Q.H₂ z = z 1 + Q.D₀ := by
  rw [H₁_eq, H₂_eq]
  linear_combination -z 0 * h.s + (z 1 + Q.D₀) * h.c

theorem f_le (h : Q.Ok) (i : ℤ) (z : ℝ²) : Q.f i z ≤ max (Q.H₁ z) (Q.H₂ z) := by
  rcases le_or_gt 0 i with hi | hi
  · have h1 : (0 : ℝ) ≤ i := by exact_mod_cast hi
    exact (min_le_left _ _).trans ((sub_le_self _ (mul_nonneg h1 h.β0.le)).trans (le_max_left _ _))
  · have h1 : (i : ℝ) + 1 ≤ 0 := by exact_mod_cast hi
    exact (min_le_right _ _).trans (le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h1 h.α0.le)) (le_max_right _ _))

theorem bdd (h : Q.Ok) (z : ℝ²) : BddAbove (Set.range fun i : ℤ => Q.f i z) := ⟨_, by rintro _ ⟨i, rfl⟩; exact f_le h i z⟩

theorem f_le_g (h : Q.Ok) (i : ℤ) (z : ℝ²) : Q.f i z ≤ Q.g z := le_ciSup (bdd h z) i

theorem g_le {z : ℝ²} {x : ℝ} (h : ∀ i, Q.f i z ≤ x) : Q.g z ≤ x := ciSup_le h

theorem g_lip (h : Q.Ok) (p q : ℝ²) : |Q.g p - Q.g q| ≤ dist p q := by
  have key : ∀ p q : ℝ², Q.g p ≤ Q.g q + dist p q := fun p q => by
    refine g_le fun i => ?_
    have h1 := (abs_le.1 (Price.abs_lvl_sub_le Q.o Q.φ₁ p q)).2
    have h2 := (abs_le.1 (Price.abs_lvl_sub_le Q.o Q.φ₂ p q)).2
    have h3 : Q.f i p ≤ Q.f i q + dist p q := by
      rw [f, f, ← min_add_add_right]
      refine min_le_min ?_ ?_
      · change Q.H₁ p - Q.H₁ q ≤ _ at h1; linarith
      · change Q.H₂ p - Q.H₂ q ≤ _ at h2; linarith
    linarith [f_le_g h i q]
  rw [abs_le]
  have h1 := key p q
  have h2 := key q p
  rw [dist_comm] at h2
  constructor <;> linarith

/-- An integer multiple within less than one step. -/
theorem int_eq_of_near {b x L : ℝ} (hb : 2 * L < b) {i j : ℤ} (h1 : |x - i * b| ≤ L) (h2 : |x - j * b| ≤ L) : i = j := by
  rw [abs_le] at h1 h2
  have hL : 0 ≤ L := by linarith
  have b0 : 0 < b := by linarith
  have a1 : ((i : ℝ) - j) * b < 1 * b := by linarith
  have a2 : ((j : ℝ) - i) * b < 1 * b := by linarith
  have a3 := lt_of_mul_lt_mul_right a1 b0.le
  have a4 := lt_of_mul_lt_mul_right a2 b0.le
  have a5 : i - j < 1 := by exact_mod_cast a3
  have a6 : j - i < 1 := by exact_mod_cast a4
  omega

/-- On the region of the first side of the period `i`. -/
theorem on_ct (h : Q.Ok) {L m : ℝ} (hm : 3 * L ≤ Q.S * m) {i : ℤ} {z : ℝ²} (h1 : m ≤ pos (Q.ct i) Q.φ₁ z) (h2 : pos (Q.ct i) Q.φ₁ z ≤ Q.M * Q.lam - m)
    (h3 : |lvl (Q.ct i) Q.φ₁ z| ≤ L) : |Q.H₁ z - i * Q.β| ≤ L ∧ Q.H₂ z + i * Q.α ≤ -(2 * L) ∧ 2 * L ≤ Q.H₂ z + (i + 1) * Q.α := by
  have t := turn_ct h i z
  have c1 : |Real.cos (Q.φ₂ - Q.φ₁) * lvl (Q.ct i) Q.φ₁ z| ≤ L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h3
  rw [abs_le] at c1
  have a1 := mul_le_mul_of_nonneg_left h1 h.S0.le
  have a2 := mul_le_mul_of_nonneg_left h2 h.S0.le
  have a3 : Q.S * (Q.M * Q.lam - m) = Q.α - Q.S * m := by rw [α]; ring
  rw [a3] at a2
  rw [lvl_ct h] at h3
  exact ⟨h3, by linarith, by linarith⟩

/-- On the region of the second side of the period `i`. -/
theorem on_cf (h : Q.Ok) {L m : ℝ} (hm : 3 * L ≤ Q.S * m) {i : ℤ} {z : ℝ²} (h1 : m ≤ pos (Q.cf i) Q.φ₂ z) (h2 : pos (Q.cf i) Q.φ₂ z ≤ Q.M * Q.lam' - m)
    (h3 : |lvl (Q.cf i) Q.φ₂ z| ≤ L) : |Q.H₂ z + (i + 1) * Q.α| ≤ L ∧ 2 * L ≤ Q.H₁ z - i * Q.β ∧ Q.H₁ z - (i + 1) * Q.β ≤ -(2 * L) := by
  have t := turn_cf h i z
  have c1 : |Real.cos (Q.φ₂ - Q.φ₁) * lvl (Q.cf i) Q.φ₂ z| ≤ L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h3
  rw [abs_le] at c1
  have a1 := mul_le_mul_of_nonneg_left h1 h.S0.le
  have a2 := mul_le_mul_of_nonneg_left h2 h.S0.le
  have a3 : Q.S * (Q.M * Q.lam' - m) = Q.β - Q.S * m := by rw [β]; ring
  rw [a3] at a2
  rw [lvl_cf h] at h3
  exact ⟨h3, by linarith, by linarith⟩

theorem mono_mul {b : ℝ} (hb : 0 ≤ b) {i j : ℤ} (h : i ≤ j) : (i : ℝ) * b ≤ j * b := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hb

theorem g_on_ct (h : Q.Ok) {L : ℝ} (hL : 0 ≤ L) {i : ℤ} {z : ℝ²}
    (H : |Q.H₁ z - i * Q.β| ≤ L ∧ Q.H₂ z + i * Q.α ≤ -(2 * L) ∧ 2 * L ≤ Q.H₂ z + (i + 1) * Q.α) : Q.g z = Q.H₁ z - i * Q.β := by
  obtain ⟨h1, h2, h3⟩ := H
  rw [abs_le] at h1
  refine le_antisymm (g_le fun j => ?_) (le_trans (le_min le_rfl (by linarith)) (f_le_g h i z))
  rcases le_or_gt i j with hj | hj
  · exact (min_le_left _ _).trans (by linarith [mono_mul h.β0.le hj])
  · have h4 := mono_mul h.α0.le (show j + 1 ≤ i by omega)
    push_cast at h4
    exact (min_le_right _ _).trans (by linarith)

theorem g_on_cf (h : Q.Ok) {L : ℝ} (hL : 0 ≤ L) {i : ℤ} {z : ℝ²}
    (H : |Q.H₂ z + (i + 1) * Q.α| ≤ L ∧ 2 * L ≤ Q.H₁ z - i * Q.β ∧ Q.H₁ z - (i + 1) * Q.β ≤ -(2 * L)) : Q.g z = Q.H₂ z + (i + 1) * Q.α := by
  obtain ⟨h1, h2, h3⟩ := H
  rw [abs_le] at h1
  refine le_antisymm (g_le fun j => ?_) (le_trans (le_min (by linarith) le_rfl) (f_le_g h i z))
  rcases le_or_gt j i with hj | hj
  · have h4 := mono_mul h.α0.le (show j + 1 ≤ i + 1 by omega)
    push_cast at h4
    exact (min_le_right _ _).trans (by linarith)
  · have h4 := mono_mul h.β0.le (show i + 1 ≤ j by omega)
    push_cast at h4
    exact (min_le_left _ _).trans (by linarith)

theorem g_top (h : Q.Ok) (hD : 2 + (Q.lam + Q.lam') / 2 ≤ Q.D₀) {z : ℝ²} (hz : -2 ≤ z 1) : 1 / 2 ≤ Q.g z := by
  have b0 := h.β0
  set i := ⌊(Q.H₁ z - 1 / 2) / Q.β⌋ with hi
  have h1 := (le_div_iff₀ b0).1 (Int.floor_le ((Q.H₁ z - 1 / 2) / Q.β))
  have h2 := (div_lt_iff₀ b0).1 (Int.lt_floor_add_one ((Q.H₁ z - 1 / 2) / Q.β))
  rw [← hi] at h1 h2
  refine le_trans (le_min (by linarith) ?_) (f_le_g h i z)
  have h3 := height h z
  have h4 : Q.lam' * Q.α = Q.lam * Q.β := by rw [α, β]; ring
  have h5 := mul_lt_mul_of_pos_left h2 h.l0
  have h6 : Q.lam' * (1 / 2) ≤ Q.lam' * (Q.H₂ z + (i + 1) * Q.α) := by
    have e1 : Q.lam' * (Q.H₂ z + (i + 1) * Q.α) = Q.lam' * Q.H₂ z + (i + 1) * (Q.lam * Q.β) := by rw [← h4]; ring
    have e2 : Q.lam * ((i + 1) * Q.β) = (i + 1) * (Q.lam * Q.β) := by ring
    rw [e1]
    rw [e2] at h5
    linarith
  exact le_of_mul_le_mul_left h6 h.l0'

theorem g_bot (h : Q.Ok) {z : ℝ²} (hz : z 1 ≤ -(Q.D₀ + Q.lam * Q.β + (Q.lam + Q.lam') / 2)) : Q.g z ≤ -(1 / 2) := by
  refine g_le fun i => ?_
  by_contra hlt
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (not_le.1 hlt)
  have h3 := height h z
  have h4 : Q.lam' * Q.α = Q.lam * Q.β := by rw [α, β]; ring
  have h5 := mul_lt_mul_of_pos_left h1 h.l0
  have h6 := mul_lt_mul_of_pos_left h2 h.l0'
  have e1 : Q.lam' * (Q.H₂ z + (i + 1) * Q.α) = Q.lam' * Q.H₂ z + (i + 1) * (Q.lam * Q.β) := by rw [← h4]; ring
  rw [e1] at h6
  linarith

theorem dep_ct (h : Q.Ok) {L : ℝ} (hL : 0 ≤ L) {i : ℤ} {z : ℝ²}
    (H : |Q.H₁ z - i * Q.β| ≤ L ∧ Q.H₂ z + i * Q.α ≤ -(2 * L) ∧ 2 * L ≤ Q.H₂ z + (i + 1) * Q.α) :
    -(Q.lam * L + Q.lam * Q.β) ≤ z 1 + Q.D₀ ∧ z 1 + Q.D₀ ≤ Q.lam * L := by
  obtain ⟨h1, h2, h3⟩ := H
  rw [abs_le] at h1
  have h4 : Q.lam' * Q.α = Q.lam * Q.β := by rw [α, β]; ring
  have e1 : z 1 + Q.D₀ = Q.lam * (Q.H₁ z - i * Q.β) + Q.lam' * (Q.H₂ z + i * Q.α) := by rw [← height h z]; linear_combination -(i : ℝ) * h4
  have a1 := mul_le_mul_of_nonneg_left h1.1 h.l0.le
  have a2 := mul_le_mul_of_nonneg_left h1.2 h.l0.le
  have a3 : Q.lam' * (Q.H₂ z + i * Q.α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.l0'.le (by linarith)
  have a4 : Q.lam' * (-Q.α) ≤ Q.lam' * (Q.H₂ z + i * Q.α) := mul_le_mul_of_nonneg_left (by linarith) h.l0'.le
  rw [e1]
  constructor <;> linarith

theorem dep_cf (h : Q.Ok) {L : ℝ} (hL : 0 ≤ L) {i : ℤ} {z : ℝ²}
    (H : |Q.H₂ z + (i + 1) * Q.α| ≤ L ∧ 2 * L ≤ Q.H₁ z - i * Q.β ∧ Q.H₁ z - (i + 1) * Q.β ≤ -(2 * L)) :
    -(Q.lam' * L + Q.lam * Q.β) ≤ z 1 + Q.D₀ ∧ z 1 + Q.D₀ ≤ Q.lam' * L := by
  obtain ⟨h1, h2, h3⟩ := H
  rw [abs_le] at h1
  have h4 : Q.lam' * Q.α = Q.lam * Q.β := by rw [α, β]; ring
  have e1 : z 1 + Q.D₀ = Q.lam * (Q.H₁ z - (i + 1) * Q.β) + Q.lam' * (Q.H₂ z + (i + 1) * Q.α) := by
    rw [← height h z]; linear_combination -((i : ℝ) + 1) * h4
  have a1 := mul_le_mul_of_nonneg_left h1.1 h.l0'.le
  have a2 := mul_le_mul_of_nonneg_left h1.2 h.l0'.le
  have a3 : Q.lam * (Q.H₁ z - (i + 1) * Q.β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.l0.le (by linarith)
  have a4 : Q.lam * (-Q.β) ≤ Q.lam * (Q.H₁ z - (i + 1) * Q.β) := mul_le_mul_of_nonneg_left (by linarith) h.l0.le
  rw [e1]
  constructor <;> linarith

/-- **Where the height is small one is at a side.** -/
theorem cover (h : Q.Ok) {m : ℝ} (hα : 4 ≤ Q.α) (hβ : 4 ≤ Q.β) (hm : 4 ≤ Q.S * m) {z : ℝ²} (hz : |Q.g z| ≤ 3 / 2) :
    ∃ i : ℤ, ((-m ≤ pos (Q.ct i) Q.φ₁ z ∧ pos (Q.ct i) Q.φ₁ z ≤ Q.M * Q.lam + m) ∧ |lvl (Q.ct i) Q.φ₁ z| ≤ 2) ∨
      ((-m ≤ pos (Q.cf i) Q.φ₂ z ∧ pos (Q.cf i) Q.φ₂ z ≤ Q.M * Q.lam' + m) ∧ |lvl (Q.cf i) Q.φ₂ z| ≤ 2) := by
  rw [abs_le] at hz
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show -2 < ⨆ i : ℤ, Q.f i z from lt_of_lt_of_le (by norm_num) hz.1)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hi
  have le2 : ∀ j, Q.f j z < 2 := fun j => ((f_le_g h j z).trans hz.2).trans_lt (by norm_num)
  have S0 := h.S0
  have cosb : ∀ t : ℝ, |t| ≤ 2 → |Real.cos (Q.φ₂ - Q.φ₁) * t| ≤ 2 := fun t ht => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ht
  refine ⟨i, ?_⟩
  rcases min_lt_iff.1 (le2 i) with h3 | h3
  · left
    have h4 : Q.H₂ z + i * Q.α < 2 := by
      rcases min_lt_iff.1 (le2 (i - 1)) with h5 | h5
      · push_cast at h5; linarith
      · push_cast at h5; linarith
    have l1 : |lvl (Q.ct i) Q.φ₁ z| ≤ 2 := by rw [lvl_ct h]; exact abs_le.2 ⟨h1.le, h3.le⟩
    have t := turn_ct h i z
    have c1 := abs_le.1 (cosb _ l1)
    refine ⟨⟨le_of_mul_le_mul_left (?_ : Q.S * _ ≤ Q.S * _) S0, le_of_mul_le_mul_left (?_ : Q.S * _ ≤ Q.S * _) S0⟩, l1⟩
    · linarith
    · have e1 : Q.S * (Q.M * Q.lam + m) = Q.α + Q.S * m := by rw [α]; ring
      rw [e1]
      linarith
  · right
    have h4 : Q.H₁ z - i * Q.β < Q.β + 2 := by
      rcases min_lt_iff.1 (le2 (i + 1)) with h5 | h5
      · push_cast at h5; linarith
      · push_cast at h5; linarith
    have l1 : |lvl (Q.cf i) Q.φ₂ z| ≤ 2 := by rw [lvl_cf h]; exact abs_le.2 ⟨h2.le, h3.le⟩
    have t := turn_cf h i z
    have c1 := abs_le.1 (cosb _ l1)
    refine ⟨⟨le_of_mul_le_mul_left (?_ : Q.S * _ ≤ Q.S * _) S0, le_of_mul_le_mul_left (?_ : Q.S * _ ≤ Q.S * _) S0⟩, l1⟩
    · linarith
    · have e1 : Q.S * (Q.M * Q.lam' + m) = Q.β + Q.S * m := by rw [β]; ring
      rw [e1]
      linarith

/-- The kinds, lengths and corners of the two sides of a period. -/
def len (Q : ZD) (b : Bool) : ℝ := bif b then Q.M * Q.lam else Q.M * Q.lam'
def cor (Q : ZD) (i : ℤ) (b : Bool) : ℝ² := bif b then Q.ct i else Q.cf i

/-- **The broken line of the sawtooth fulfils `Sides`.** `L` bounds the heights of both pieces. -/
theorem sides (h : Q.Ok) {K : Bool → Kind} (h1 : (K true).φ = Q.φ₁) (h2 : (K false).φ = Q.φ₂) {L m : ℝ} (hL2 : 2 ≤ L)
    (hL : ∀ b, 4 * (K b).k + (K b).R + 3 ≤ L) (hm : Q.S * m = 3 * L) (hα : 2 * L < Q.α) (hβ : 2 * L < Q.β) (hD : 5 + (Q.lam + Q.lam') * (L + 1) ≤ Q.D₀) :
    Sides Q.g K Q.len Q.cor m Q.M (Q.M * Q.lam) (Q.D₀ + Q.lam * Q.β + (Q.lam + Q.lam') * (L + 1) + 2) := by
  have L0 : 0 ≤ L := by linarith
  have S0 := h.S0
  have l0 := h.l0
  have l0' := h.l0'
  have M0 := h.M0
  have m0 : 0 ≤ m := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg S0 (not_le.1 hneg)
    linarith
  have p1 : 0 < Q.lam * L := mul_pos l0 (by linarith)
  have p2 : 0 < Q.lam' * L := mul_pos l0' (by linarith)
  have p3 : 0 < Q.lam * Q.β := mul_pos l0 h.β0
  have ex : (Q.lam + Q.lam') * (L + 1) = Q.lam * L + Q.lam' * L + (Q.lam + Q.lam') := by ring
  rw [ex] at hD ⊢
  have rt : ∀ {i z}, z ∈ reg K Q.len Q.cor m i true → |Q.H₁ z - i * Q.β| ≤ L ∧ Q.H₂ z + i * Q.α ≤ -(2 * L) ∧ 2 * L ≤ Q.H₂ z + (i + 1) * Q.α := by
    rintro i z ⟨⟨a1, a2⟩, a3⟩
    rw [h1] at a1 a2 a3
    exact on_ct h hm.ge a1 a2 (a3.trans (hL true))
  have rf : ∀ {i z}, z ∈ reg K Q.len Q.cor m i false → |Q.H₂ z + (i + 1) * Q.α| ≤ L ∧ 2 * L ≤ Q.H₁ z - i * Q.β ∧ Q.H₁ z - (i + 1) * Q.β ≤ -(2 * L) := by
    rintro i z ⟨⟨a1, a2⟩, a3⟩
    rw [h2] at a1 a2 a3
    exact on_cf h hm.ge a1 a2 (a3.trans (hL false))
  -- the regions of a first and a second side
  have cross_ne : ∀ {i i' z}, z ∈ reg K Q.len Q.cor m i true → z ∈ reg K Q.len Q.cor m i' false → False := by
    intro i i' z hz hz'
    obtain ⟨-, b2, b3⟩ := rt hz
    obtain ⟨c1, -, -⟩ := rf hz'
    rw [abs_le] at c1
    have d1 : (i : ℝ) * Q.α < (i' + 1) * Q.α := by linarith
    have d2 : ((i' : ℝ) + 1) * Q.α < (i + 1) * Q.α := by linarith
    have d3 := lt_of_mul_lt_mul_right d1 h.α0.le
    have d4 := lt_of_mul_lt_mul_right d2 h.α0.le
    have d5 : i < i' + 1 := by exact_mod_cast d3
    have d6 : i' + 1 < i + 1 := by exact_mod_cast d4
    omega
  refine ⟨g_lip h, fun p hp => g_top h (by linarith) hp, fun p hp => g_bot h (by linarith), by linarith, m0, ?_, M0, (mul_pos M0 l0).le, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact (mul_pos M0 l0').le
    · exact (mul_pos M0 l0).le
  · rintro i (_ | _) z hz
    · rw [h2]
      exact (g_on_cf h L0 (rf hz)).trans (lvl_cf h i z).symm
    · rw [h1]
      exact (g_on_ct h L0 (rt hz)).trans (lvl_ct h i z).symm
  · rintro i (_ | _) i' (_ | _) z hz hz'
    · refine ⟨?_, rfl⟩
      have a1 := (rf hz).1
      have a2 := (rf hz').1
      have := int_eq_of_near (b := Q.α) (x := -Q.H₂ z) (L := L) hα (i := i + 1) (j := i' + 1)
        (by rw [← abs_neg]; push_cast; convert a1 using 2; ring) (by rw [← abs_neg]; push_cast; convert a2 using 2; ring)
      omega
    · exact (cross_ne hz' hz).elim
    · exact (cross_ne hz hz').elim
    · exact ⟨int_eq_of_near hβ (rt hz).1 (rt hz').1, rfl⟩
  · rintro i (_ | _) z hz
    · obtain ⟨a1, a2⟩ := dep_cf h L0 (rf hz)
      constructor <;> linarith
    · obtain ⟨a1, a2⟩ := dep_ct h L0 (rt hz)
      constructor <;> linarith
  · intro z hz
    obtain ⟨i, hi | hi⟩ := cover h (m := m) (by linarith) (by linarith) (by linarith) hz
    · exact ⟨i, true, by rw [h1]; exact hi⟩
    · exact ⟨i, false, by rw [h2]; exact hi⟩
  · rintro i (_ | _)
    · change |Q.cf i 0 - _| ≤ _
      rw [cf_zero, add_sub_cancel_left, abs_mul, abs_of_pos (mul_pos M0 l0)]
      exact mul_le_of_le_one_right (mul_pos M0 l0).le (Real.abs_cos_le_one _)
    · change |Q.ct i 0 - _| ≤ _
      rw [ct_zero, sub_self, abs_zero]
      exact (mul_pos M0 l0).le

end ZD

end

end Ge

end Zigzag

end E99Hoop
