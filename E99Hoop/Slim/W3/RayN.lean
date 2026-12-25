module

public import E99Hoop.Slim.W3.RayQ
public import E99Hoop.Slim.W3.ThreeTab

@[expose] public section

/-!
# The rays' test with whole numbers

`unitB` computes with exact fractions in `ℚ`, whose numbers grow long. Here a slightly greater bound is computed with natural numbers over `2^80`, every step rounded to the safe side: up, and a denominator down.

* `Up q n`: `0 ≤ q ≤ n / 2^80`; every step of the bound keeps it (`Up.add`, `Up.mul`, `Up.sq`, `mkV_up`, `rayN_up`, …);
* `unitN`: the test with whole numbers; **`unitB_of_N`**: if it passes, then `unitB` does;
* `kRN`, `kAN`: the constants of the two tables, rounded up.
-/

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W3.N

noncomputable section

/-- The scale. Irreducible, so that no tactic counts it down. -/
@[irreducible] def D : ℕ := 1208925819614629174706176

/-- `q` is at least 0 and at most `n / 2^80`. -/
def Up (q : ℚ) (n : ℕ) : Prop := 0 ≤ q ∧ q * (D : ℚ) ≤ (n : ℚ)

theorem D0 : (0 : ℚ) < (D : ℚ) := by norm_num [D]

/- ### The steps -/

def mu (a b : ℕ) : ℕ := a * b / D + 1
/-- `dv` is `n / l`, `fr` below is `k * n / l`, `mu` above is `a * b / D`; each is rounded up, or one more. -/
def dv (n l : ℕ) : ℕ := n / l + 1
def fr (k l n : ℕ) : ℕ := k * n / l + 1

theorem div_up (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℚ) / (b : ℚ) ≤ ((a / b + 1 : ℕ) : ℚ) := by
  have h : a < (a / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  exact_mod_cast h.le

theorem Up.add {p q : ℚ} {a b : ℕ} (h : Up p a) (k : Up q b) : Up (p + q) (a + b) := by
  refine ⟨add_nonneg h.1 k.1, ?_⟩
  rw [add_mul, Nat.cast_add]
  exact add_le_add h.2 k.2

theorem Up.mul {p q : ℚ} {a b : ℕ} (h : Up p a) (k : Up q b) : Up (p * q) (mu a b) := by
  refine ⟨mul_nonneg h.1 k.1, ?_⟩
  have h1 : p * (D : ℚ) * (q * (D : ℚ)) ≤ (a : ℚ) * (b : ℚ) := mul_le_mul h.2 k.2 (mul_nonneg k.1 D0.le) (Nat.cast_nonneg _)
  have h2 := div_up (a * b) (b := D) (by norm_num [D])
  refine le_trans ?_ h2
  rw [le_div_iff₀ D0, Nat.cast_mul]
  linarith

theorem Up.lit {k : ℕ} [k.AtLeastTwo] {q : ℚ} {n : ℕ} (h : Up q n) : Up ((OfNat.ofNat k : ℚ) * q) (OfNat.ofNat k * n) := by
  have hk : (0 : ℚ) ≤ (OfNat.ofNat k : ℚ) := (Nat.ofNat_pos (n := k)).le
  refine ⟨mul_nonneg hk h.1, ?_⟩
  rw [mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left h.2 hk

theorem Up.frac (k l : ℕ) (hl : 0 < l) {c q : ℚ} {n : ℕ} (hc : c = (k : ℚ) / (l : ℚ)) (h : Up q n) : Up (c * q) (fr k l n) := by
  have hl' : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl
  rw [hc]
  refine ⟨mul_nonneg (by positivity) h.1, le_trans ?_ (div_up (k * n) hl)⟩
  have h3 := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℚ) k)
  rw [Nat.cast_mul, le_div_iff₀ hl']
  calc (k : ℚ) / (l : ℚ) * q * (D : ℚ) * (l : ℚ) = (k : ℚ) * (q * (D : ℚ)) * ((l : ℚ) / (l : ℚ)) := by ring
    _ = (k : ℚ) * (q * (D : ℚ)) := by rw [div_self hl'.ne', mul_one]
    _ ≤ _ := h3

theorem Up.dv (l : ℕ) (hl : 0 < l) {c q : ℚ} {n : ℕ} (hc : c = (l : ℚ)) (h : Up q n) : Up (q / c) (dv n l) := by
  have hl' : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl
  rw [hc]
  refine ⟨div_nonneg h.1 hl'.le, le_trans ?_ (div_up n hl)⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h.2 hl'.le

theorem Up.mul1 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q * 1) n := by rwa [mul_one]
theorem Up.p2 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q ^ 2) (mu n n) := by rw [pow_two]; exact h.mul h
theorem Up.p3 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q ^ 3) (mu (mu n n) n) := by rw [pow_succ]; exact h.p2.mul h
theorem Up.p5 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q ^ 5) (mu (mu (mu n n) n) (mu n n)) := by rw [show q ^ 5 = q ^ 3 * q ^ 2 by ring]; exact h.p3.mul h.p2
theorem Up.zero : Up 0 0 := ⟨le_rfl, by norm_num⟩
theorem Up.one : Up 1 D := ⟨zero_le_one, by rw [one_mul]⟩
@[irreducible] def Hf : ℕ := 604462909807314587353088
theorem Up.half : Up (1 / 2) Hf := ⟨by norm_num, by norm_num [D, Hf]⟩
theorem Up.p4 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q ^ 4) (mu (mu n n) (mu n n)) := by rw [show q ^ 4 = q ^ 2 * q ^ 2 by ring]; exact h.p2.mul h.p2
theorem Up.mono {q : ℚ} {m n : ℕ} (h : Up q m) (k : m ≤ n) : Up q n := ⟨h.1, h.2.trans (by exact_mod_cast k)⟩

/-- An inverse from a lower bound. -/
theorem Up.inv {q : ℚ} {m : ℕ} (hm : 0 < m) (h : (m : ℚ) ≤ q * (D : ℚ)) : Up q⁻¹ (D * D / m + 1) := by
  have h0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hq : 0 < q := (mul_pos_iff_of_pos_right D0).1 (h0.trans_le h)
  refine ⟨(inv_pos.2 hq).le, le_trans ?_ (div_up (D * D) hm)⟩
  rw [le_div_iff₀ h0, Nat.cast_mul]
  calc q⁻¹ * (D : ℚ) * (m : ℚ) ≤ q⁻¹ * (D : ℚ) * (q * (D : ℚ)) := mul_le_mul_of_nonneg_left h (mul_nonneg (inv_pos.2 hq).le D0.le)
    _ = (q⁻¹ * q) * ((D : ℚ) * (D : ℚ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hq.ne', one_mul]

/- ### Newton's step for the root -/

theorem g_mono_x {x x' y : ℚ} (hy : 0 ≤ y) (h : y ≤ x) (hx : x ≤ x') (h0 : 0 < x) :
    x + 5 / 12 * y + (x ^ 2 + y ^ 2) / (x + 5 / 12 * y) ≤ x' + 5 / 12 * y + (x' ^ 2 + y ^ 2) / (x' + 5 / 12 * y) := by
  obtain ⟨d, rfl⟩ : ∃ d, x' = x + d := ⟨x' - x, by ring⟩
  have hd : 0 ≤ d := by linarith
  have r0 : 0 < x + 5 / 12 * y := by positivity
  have r1 : 0 < x + d + 5 / 12 * y := by positivity
  rw [← sub_nonneg]
  have e : x + d + 5 / 12 * y + ((x + d) ^ 2 + y ^ 2) / (x + d + 5 / 12 * y) - (x + 5 / 12 * y + (x ^ 2 + y ^ 2) / (x + 5 / 12 * y)) =
      d * ((x + 5 / 12 * y) * (x + d + 5 / 12 * y) + (2 * x + d) * (x + 5 / 12 * y) - (x ^ 2 + y ^ 2)) / ((x + 5 / 12 * y) * (x + d + 5 / 12 * y)) := by
    field_simp
    ring
  rw [e]
  have h1 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy h 2
  refine div_nonneg (mul_nonneg hd ?_) (by positivity)
  nlinarith [mul_nonneg h0.le hy, mul_nonneg h0.le hd, mul_nonneg hy hd, sq_nonneg y]

theorem g_mono_y {x y y' : ℚ} (hy : 0 ≤ y) (h : y ≤ y') (hx : y' ≤ x) (h0 : 0 < x) :
    x + 5 / 12 * y + (x ^ 2 + y ^ 2) / (x + 5 / 12 * y) ≤ x + 5 / 12 * y' + (x ^ 2 + y' ^ 2) / (x + 5 / 12 * y') := by
  obtain ⟨d, rfl⟩ : ∃ d, y' = y + d := ⟨y' - y, by ring⟩
  have hd : 0 ≤ d := by linarith
  have r0 : 0 < x + 5 / 12 * y := by positivity
  have r1 : 0 < x + 5 / 12 * (y + d) := by positivity
  rw [← sub_nonneg]
  have e : x + 5 / 12 * (y + d) + (x ^ 2 + (y + d) ^ 2) / (x + 5 / 12 * (y + d)) - (x + 5 / 12 * y + (x ^ 2 + y ^ 2) / (x + 5 / 12 * y)) =
      d * (5 / 12 * ((x + 5 / 12 * y) * (x + 5 / 12 * (y + d))) + (2 * y + d) * (x + 5 / 12 * y) - 5 / 12 * (x ^ 2 + y ^ 2)) /
        ((x + 5 / 12 * y) * (x + 5 / 12 * (y + d))) := by
    field_simp
    ring
  rw [e]
  refine div_nonneg (mul_nonneg hd ?_) (by positivity)
  have h1 : y * y ≤ y * x := mul_le_mul_of_nonneg_left (by linarith) hy
  nlinarith [mul_nonneg h0.le hy, mul_nonneg h0.le hd, mul_nonneg hy hd, mul_nonneg hy hy]

theorem sq_mono {x y x' y' : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ x') (k : y ≤ y') : sq x y ≤ sq x' y' := by
  obtain ⟨a, ha⟩ : ∃ a, a = max x y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min x y := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a, a = max x' y' := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b, b = min x' y' := ⟨_, rfl⟩
  have e : x ^ 2 + y ^ 2 = a ^ 2 + b ^ 2 := by
    rw [ha, hb]
    rcases le_total x y with t | t
    · rw [max_eq_right t, min_eq_left t, add_comm]
    · rw [max_eq_left t, min_eq_right t]
  have e' : x' ^ 2 + y' ^ 2 = a' ^ 2 + b' ^ 2 := by
    rw [ha', hb']
    rcases le_total x' y' with t | t
    · rw [max_eq_right t, min_eq_left t, add_comm]
    · rw [max_eq_left t, min_eq_right t]
  have b0 : 0 ≤ b := hb ▸ le_min hx hy
  have ba : b ≤ a := by rw [ha, hb]; exact min_le_max
  have ba' : b' ≤ a' := by rw [ha', hb']; exact min_le_max
  have aa : a ≤ a' := by rw [ha, ha']; exact max_le_max h k
  have bb : b ≤ b' := by rw [hb, hb']; exact min_le_min h k
  simp only [sq]
  rw [← ha, ← hb, ← ha', ← hb', e, e']
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rcases (b0.trans ba).eq_or_lt with h0 | h0
  · have hb0 : b = 0 := le_antisymm (ba.trans h0.symm.le) b0
    rw [← h0, hb0]
    have a0 : 0 ≤ a' := h0.le.trans aa
    have b1 : 0 ≤ b' := b0.trans bb
    norm_num
    positivity
  · exact (g_mono_x b0 ba aa h0).trans (g_mono_y b0 bb ba' (h0.trans_le aa))

/-- `sq` with whole numbers. -/
def sqN (x y : ℕ) : ℕ :=
  letN (12 * Nat.max x y + 5 * Nat.min x y) fun r => (r + 144 * (x * x + y * y) / r + 1) / 24 + 1

theorem Up.sq {p q : ℚ} {a b : ℕ} (h : Up p a) (k : Up q b) : Up (sq p q) (sqN a b) := by
  have hp : 0 ≤ (a : ℚ) / D := div_nonneg (Nat.cast_nonneg _) D0.le
  have hq : 0 ≤ (b : ℚ) / D := div_nonneg (Nat.cast_nonneg _) D0.le
  have h1 := sq_mono h.1 k.1 ((le_div_iff₀ D0).2 h.2) ((le_div_iff₀ D0).2 k.2)
  have h0 : 0 ≤ W3.sq p q := by
    have m1 : 0 ≤ max p q := h.1.trans (le_max_left _ _)
    have m2 : 0 ≤ min p q := le_min h.1 k.1
    have m3 := h.1
    have m4 := k.1
    simp only [W3.sq]
    positivity
  refine ⟨h0, (mul_le_mul_of_nonneg_right h1 D0.le).trans ?_⟩
  rw [sqN, letN_eq]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 12 * Nat.max a b + 5 * Nat.min a b := ⟨_, rfl⟩
  rw [← hr]
  replace hr : r = 12 * max a b + 5 * min a b := hr
  have er : max ((a : ℚ) / D) ((b : ℚ) / D) + 5 / 12 * min ((a : ℚ) / D) ((b : ℚ) / D) = (r : ℚ) / (12 * D) := by
    rw [max_div_div_right D0.le, min_div_div_right D0.le, hr]
    push_cast
    ring
  have e : W3.sq ((a : ℚ) / D) ((b : ℚ) / D) * D = ((r : ℚ) + ((144 * (a * a + b * b) : ℕ) : ℚ) / (r : ℚ)) / 24 := by
    simp only [W3.sq]
    rw [er]
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0]
      simp
    · have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
      have hD := D0.ne'
      push_cast
      field_simp
      ring
  rw [e]
  have h2 : ((144 * (a * a + b * b) : ℕ) : ℚ) / (r : ℚ) ≤ ((144 * (a * a + b * b) / r + 1 : ℕ) : ℚ) := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact Nat.cast_nonneg _
    · exact div_up _ h0
  refine le_trans ?_ (div_up (r + 144 * (a * a + b * b) / r + 1) (b := 24) (by norm_num))
  rw [Nat.cast_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [add_assoc, Nat.cast_add]
  exact add_le_add le_rfl h2

/- ### The sides -/

/-- Upper bounds for the numbers of a side. -/
structure SUp (x : SB ℚ) (n : SB ℕ) : Prop where
  U : Up x.U n.U
  H1 : Up x.H1 n.H1
  H2 : Up x.H2 n.H2
  H3 : Up x.H3 n.H3
  e2 : Up x.e2 n.e2
  e3 : Up x.e3 n.e3

/-- `1 / slow r U` with the guess `r = g / 1000`; `U < 1`. -/
def invS (g U : ℕ) : ℕ := dv (mu (g * D / 1000 + 1) (D * D / (D - mu U U) + 1) + (1000 * D / g + 1)) 2

/-- `mkSB` with `slow`, whole numbers; the parts are evaluated first. -/
def mkV (g u0 y1 y2 H3 z2 : ℕ) : SB ℕ :=
  letN H3 fun H3 => letN (y2 + H3) fun H2 => letN (y1 + H2) fun H1 => letN (u0 + H1) fun U =>
  letN (invS g U) fun i => letN (mu i i) fun i2 => letN (mu i2 i) fun i3 => letN (mu H1 H1) fun hh =>
  letN (mu H3 i + mu (mu (mu (3 * U) H1) H2) i3 + mu (mu (mu hh H1) (D + 2 * mu U U)) (mu i3 i2)) fun e3 => letN (z2 + e3) fun e2 => ⟨U, H1, H2, H3, e2, e3⟩

/-- A side's numbers, evaluated once. -/
def letS {α : Type} (n : SB ℕ) (f : SB ℕ → α) : α :=
  letN n.U fun U => letN n.H1 fun H1 => letN n.H2 fun H2 => letN n.H3 fun H3 => letN n.e2 fun e2 => letN n.e3 fun e3 => f ⟨U, H1, H2, H3, e2, e3⟩

theorem letS_eq {α : Type} (n : SB ℕ) (f : SB ℕ → α) : letS n f = f n := by
  rw [letS, letN_eq, letN_eq, letN_eq, letN_eq, letN_eq, letN_eq]

theorem invS_up {g : ℕ} (hg : 0 < g) {u : ℚ} {U : ℕ} (h : Up u U) (h1 : mu U U < D) : Up (slow ((g : ℚ) / 1000) u)⁻¹ (invS g U) := by
  have h2 := h.p2
  have g0 : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg
  have hm : ((D - mu U U : ℕ) : ℚ) ≤ (1 - u ^ 2) * (D : ℚ) := by
    rw [Nat.cast_sub h1.le, sub_mul, one_mul]
    exact sub_le_sub_left h2.2 _
  have hq := Up.inv (Nat.sub_pos_of_lt h1) hm
  have q0 : 0 < 1 - u ^ 2 := by
    have : (0 : ℚ) < ((D - mu U U : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt h1
    exact (mul_pos_iff_of_pos_right D0).1 (this.trans_le hm)
  have hr : Up ((g : ℚ) / 1000) (g * D / 1000 + 1) := by
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_up (g * D) (b := 1000) (by norm_num))⟩
    push_cast
    ring
  have hi : Up ((g : ℚ) / 1000)⁻¹ (1000 * D / g + 1) := by
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_up (1000 * D) hg)⟩
    push_cast
    field_simp
  have e : (slow ((g : ℚ) / 1000) u)⁻¹ = ((g : ℚ) / 1000 * (1 - u ^ 2)⁻¹ + ((g : ℚ) / 1000)⁻¹) / 2 := by
    simp only [slow]
    have := q0.ne'
    field_simp
  rw [e]
  exact Up.dv 2 (by norm_num) (by norm_num) ((hr.mul hq).add hi)

theorem e3_up {i u h1 h2 h3 : ℚ} {I U H1 H2 H3 : ℕ} (hi : Up i⁻¹ I) (hu : Up u U) (a1 : Up h1 H1) (a2 : Up h2 H2) (a3 : Up h3 H3) :
    Up (e3F i u h1 h2 h3) (mu H3 I + mu (mu (mu (3 * U) H1) H2) (mu (mu I I) I) + mu (mu (mu (mu H1 H1) H1) (D + 2 * mu U U)) (mu (mu (mu I I) I) (mu I I))) := by
  have e : e3F i u h1 h2 h3 = h3 * i⁻¹ + 3 * u * h1 * h2 * i⁻¹ ^ 3 + h1 ^ 3 * (1 + 2 * u ^ 2) * i⁻¹ ^ 5 := by
    simp only [e3F, div_eq_mul_inv, inv_pow]
  rw [e]
  have t1 : Up (3 * u) (3 * U) := Up.lit (k := 3) hu
  have t2 : Up (2 * u ^ 2) (2 * mu U U) := Up.lit (k := 2) hu.p2
  have s1 := a3.mul hi
  have s2 := ((t1.mul a1).mul a2).mul hi.p3
  have s3 := (a1.p3.mul (Up.one.add t2)).mul hi.p5
  exact (s1.add s2).add s3

theorem mkV_up {g : ℕ} (hg : 0 < g) {u0 y1 y2 H3 z2 : ℚ} {n0 n1 n2 n3 m2 : ℕ} (a0 : Up u0 n0) (a1 : Up y1 n1) (a2 : Up y2 n2) (a3 : Up H3 n3) (b2 : Up z2 m2)
    (hU : mu (mkV g n0 n1 n2 n3 m2).U (mkV g n0 n1 n2 n3 m2).U < D) :
    SUp (mkSB (slow ((g : ℚ) / 1000) (u0 + (y1 + (y2 + H3)))) u0 y1 y2 H3 z2) (mkV g n0 n1 n2 n3 m2) := by
  have h2 := a2.add a3
  have h1 := a1.add h2
  have hu := a0.add h1
  simp only [mkV, letN_eq] at hU ⊢
  have hi := invS_up hg hu hU
  have h3 := e3_up hi hu h1 h2 a3
  exact ⟨hu, h1, h2, a3, b2.add h3, h3⟩

/-- `sU` with whole numbers. -/
def sideV (W b g : ℕ) : SB ℕ :=
  letN (mu b b) fun bb => letN (mu bb b) fun b3 => letN (mu W W) fun ww =>
  mkV 866 Hf (fr 28868 100000 b) (mu b (dv (4 * g) 9 + dv b 18))
    (dv (mu (fr 5334 1000 ww) b + fr 634 1000 b3 + mu (b3 + fr 619 100 (mu ww W) + mu (fr 4206 1000 W) bb) b) 2) (mu (fr 5133 10000 b) g)

theorem sideV_up {W b g : ℚ} {nW nb ng : ℕ} (hW : Up W nW) (hb : Up b nb) (hg : Up g ng) (hU : mu (sideV nW nb ng).U (sideV nW nb ng).U < D) :
    SUp (sU W b g) (sideV nW nb ng) := by
  simp only [sideV, letN_eq] at hU ⊢
  have e : sU W b g = mkSB (slow (((866 : ℕ) : ℚ) / 1000) (1 / 2 + (28868 / 100000 * b + (b * (4 * g / 9 + b / 18) +
      (5334 / 1000 * W ^ 2 * b + 634 / 1000 * b ^ 3 + (b ^ 3 + 619 / 100 * W ^ 3 + 4206 / 1000 * W * b ^ 2) * b) / 2)))) (1 / 2) (28868 / 100000 * b)
      (b * (4 * g / 9 + b / 18)) ((5334 / 1000 * W ^ 2 * b + 634 / 1000 * b ^ 3 + (b ^ 3 + 619 / 100 * W ^ 3 + 4206 / 1000 * W * b ^ 2) * b) / 2)
      (5133 / 10000 * b * g) := by
    simp only [sU, sideU, mkSB, Nat.cast_ofNat]
  rw [e]
  have t1 : Up (28868 / 100000 * b) _ := Up.frac 28868 100000 (by norm_num) (by norm_num) hb
  have t2 : Up (4 * g / 9) _ := Up.dv 9 (by norm_num) (by norm_num) (Up.lit (k := 4) hg)
  have t3 : Up (b / 18) _ := Up.dv 18 (by norm_num) (by norm_num) hb
  have t4 : Up (5334 / 1000 * W ^ 2) _ := Up.frac 5334 1000 (by norm_num) (by norm_num) hW.p2
  have t5 : Up (634 / 1000 * b ^ 3) _ := Up.frac 634 1000 (by norm_num) (by norm_num) hb.p3
  have t6 : Up (619 / 100 * W ^ 3) _ := Up.frac 619 100 (by norm_num) (by norm_num) hW.p3
  have t7 : Up (4206 / 1000 * W) _ := Up.frac 4206 1000 (by norm_num) (by norm_num) hW
  have t8 : Up (5133 / 10000 * b) _ := Up.frac 5133 10000 (by norm_num) (by norm_num) hb
  have s2 := hb.mul (t2.add t3)
  have s3 := Up.dv 2 (by norm_num) (c := 2) (by norm_num) (((t4.mul hb).add t5).add (((hb.p3.add t6).add (t7.mul hb.p2)).mul hb))
  exact mkV_up (g := 866) (by norm_num) .half t1 s2 s3 (t8.mul hg) hU

theorem sideU_lt {W b g : ℚ} {n : SB ℕ} (h : SUp (sU W b g) n) (hU' : n.U + 1 ≤ D) : (sideU 1 W b g).U < 1 := by
  have hU : n.U < D := hU'
  have h1 : (sideU 1 W b g).U * (D : ℚ) ≤ (n.U : ℚ) := h.U.2
  have h2 : (n.U : ℚ) < 1 * (D : ℚ) := by rw [one_mul]; exact_mod_cast hU
  exact lt_of_mul_lt_mul_right (h1.trans_lt h2) D0.le

/- ### The bound of the third derivative -/

/-- Upper bounds for the nine constants. -/
structure KUp (K : K3 ℚ) (k : K3 ℕ) : Prop where
  c30 : Up K.c30 k.c30
  c21 : Up K.c21 k.c21
  c12 : Up K.c12 k.c12
  c03 : Up K.c03 k.c03
  c20 : Up K.c20 k.c20
  c11 : Up K.c11 k.c11
  c02 : Up K.c02 k.c02
  c10 : Up K.c10 k.c10
  c01 : Up K.c01 k.c01

def prN (K : K3 ℕ) (T b a r e2 e3 C2 C3 : ℕ) : ℕ :=
  letN T fun T => letN b fun b => letN a fun a => letN r fun r => letN (mu T T) fun tt => letN (mu r r) fun rr => letN (mu b b) fun bb => letN (2 * C2 + e2 + bb) fun c =>
  mu (2 * K.c30) (mu tt T) + mu (mu (6 * K.c21) tt) r + mu (mu (6 * K.c12) T) rr + mu (mu (2 * K.c03) (a + b)) rr + mu (mu (6 * K.c20) T) e2 +
    mu (6 * K.c11) (mu e2 r + mu T c) + mu (mu (6 * K.c02) r) c + mu (2 * K.c10) e3 + mu (2 * K.c01) (2 * C3 + e3 + mu (3 * b) e2 + mu bb b)

theorem prN_up {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {T b a r e2 e3 C2 C3 : ℚ} {nT nb na nr n2 n3 m2 m3 : ℕ} (hT : Up T nT) (hb : Up b nb) (ha : Up a na) (hr : Up r nr)
    (h2 : Up e2 n2) (h3 : Up e3 n3) (c2 : Up C2 m2) (c3 : Up C3 m3) : Up (pr K T b a r e2 e3 C2 C3) (prN k nT nb na nr n2 n3 m2 m3) := by
  simp only [prN, letN_eq, pr]
  have c := (c2.lit (k := 2).add h2).add hb.p2
  exact (((((((((hK.c30.lit (k := 2)).mul hT.p3).add (((hK.c21.lit (k := 6)).mul hT.p2).mul hr)).add (((hK.c12.lit (k := 6)).mul hT).mul hr.p2)).add
    (((hK.c03.lit (k := 2)).mul (ha.add hb)).mul hr.p2)).add (((hK.c20.lit (k := 6)).mul hT).mul h2)).add ((hK.c11.lit (k := 6)).mul ((h2.mul hr).add (hT.mul c)))).add
    (((hK.c02.lit (k := 6)).mul hr).mul c)).add ((hK.c10.lit (k := 2)).mul h3)).add ((hK.c01.lit (k := 2)).mul ((((c3.lit (k := 2)).add h3).add ((hb.lit (k := 3)).mul h2)).add hb.p3))

def sidePN (K : K3 ℕ) (n o : SB ℕ) (q tp tm : ℕ) : ℕ :=
  letN (mu o.U q) fun uq => letN (mu q q) fun qq => letN (2 * sqN o.H1 uq) fun a => letN (tp + n.e2) fun p => letN (tm + n.e2) fun m =>
  letN (o.H2 + mu (2 * o.H1) q + mu o.U qq) fun C2 => letN (o.H3 + mu (3 * o.H2) q + mu (3 * o.H1) qq + mu o.U (mu qq q)) fun C3 =>
  dv (prN K p m a (sqN a m) n.e2 n.e3 C2 C3 + prN K m p a (sqN a p) n.e2 n.e3 C2 C3) 2

theorem sidePN_up {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {n o : SB ℚ} {n' o' : SB ℕ} (hn : SUp n n') (ho : SUp o o') {q tp tm : ℚ} {q' p' m' : ℕ} (hq : Up q q')
    (hp : Up tp p') (hm : Up tm m') : Up (sideP K n o q tp tm) (sidePN k n' o' q' p' m') := by
  simp only [sidePN, letN_eq, sideP]
  have a := (ho.H1.sq (ho.U.mul hq)).lit (k := 2)
  have p := hp.add hn.e2
  have m := hm.add hn.e2
  have c2 := (ho.H2.add (ho.H1.lit (k := 2).mul hq)).add (ho.U.mul hq.p2)
  have c3 := ((ho.H3.add (ho.H2.lit (k := 3).mul hq)).add (ho.H1.lit (k := 3).mul hq.p2)).add (ho.U.mul hq.p3)
  exact Up.dv 2 (by norm_num) (by norm_num) ((prN_up hK p m a (a.sq m) hn.e2 hn.e3 c2 c3).add (prN_up hK m p a (a.sq p) hn.e2 hn.e3 c2 c3))

def x3N (m n : SB ℕ) (q : ℕ) : ℕ :=
  letN (mu q q) fun qq =>
  2 * (mu m.H3 n.U + 3 * mu m.H2 n.H1 + 3 * mu m.H1 n.H2 + mu m.U n.H3 + 3 * mu (mu m.H2 n.U + 2 * mu m.H1 n.H1 + mu m.U n.H2) q +
    3 * mu (mu m.H1 n.U + mu m.U n.H1) qq + mu (mu m.U n.U) (mu qq q))

theorem x3N_up {m n : SB ℚ} {m' n' : SB ℕ} (hm : SUp m m') (hn : SUp n n') {q : ℚ} {q' : ℕ} (hq : Up q q') : Up (x3F m n q) (x3N m' n' q') := by
  simp only [x3N, letN_eq, x3F]
  have a1 := (((hm.H3.mul hn.U).add ((hm.H2.mul hn.H1).lit (k := 3))).add ((hm.H1.mul hn.H2).lit (k := 3))).add (hm.U.mul hn.H3)
  have a2 := (((hm.H2.mul hn.U).add ((hm.H1.mul hn.H1).lit (k := 2))).add (hm.U.mul hn.H2)).mul hq
  have a3 := ((hm.H1.mul hn.U).add (hm.U.mul hn.H1)).mul hq.p2
  have a4 := (hm.U.mul hn.U).mul hq.p3
  exact Up.lit (k := 2) (((a1.mul1.add (a2.lit (k := 3))).add (a3.lit (k := 3))).add a4)

def rayN (K : K3 ℕ) (n1 n2 n3 : SB ℕ) (q1 q2 q3 l3 t1p t1m t2p t2m : ℕ) : ℕ :=
  letN (l3 + n3.e2) fun z => prN K z z 0 z n3.e2 n3.e3 0 0 + sidePN K n1 n2 q1 t1p t1m + sidePN K n2 n1 q2 t2p t2m + x3N n1 n2 q3

theorem rayN_up {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {x : RN ℚ} {n1 n2 n3 : SB ℕ} {q1 q2 q3 l3 a b c d : ℕ} (h1 : SUp x.n1 n1) (h2 : SUp x.n2 n2) (h3 : SUp x.n3 n3)
    (k1 : Up x.q1 q1) (k2 : Up x.q2 q2) (k3 : Up x.q3 q3) (kl : Up x.l3 l3) (ha : Up x.t1p a) (hb : Up x.t1m b) (hc : Up x.t2p c) (hd : Up x.t2m d) :
    Up (rayP K x) (rayN k n1 n2 n3 q1 q2 q3 l3 a b c d) := by
  simp only [rayN, letN_eq, rayP]
  have z := kl.add h3.e2
  exact (((prN_up hK z z .zero z h3.e2 h3.e3 .zero .zero).add (sidePN_up hK h1 h2 k1 ha hb)).add (sidePN_up hK h2 h1 k2 hc hd)).add (x3N_up h1 h2 k3)

/- ### Angles -/

/-- `θq * k`, and a third of it. -/
def th (k : ℕ) : ℕ := 3141593 * (k * D) / 6291456000000 + 1
def th3 (k : ℕ) : ℕ := 3141593 * (k * D) / 18874368000000 + 1

theorem th_up (k : ℕ) : Up (θq * (k : ℚ)) (th k) := by
  refine ⟨by rw [θq]; positivity, le_trans (le_of_eq ?_) (div_up (3141593 * (k * D)) (b := 6291456000000) (by norm_num))⟩
  rw [θq]
  push_cast
  ring

theorem th3_up {q : ℚ} {k : ℕ} (h0 : 0 ≤ q) (h : 3 * q ≤ (k : ℚ)) : Up (θq * q) (th3 k) := by
  have h1 : (0 : ℚ) ≤ θq := by rw [θq]; norm_num
  refine ⟨mul_nonneg h1 h0, le_trans ?_ (div_up (3141593 * (k * D)) (b := 18874368000000) (by norm_num))⟩
  have h2 := mul_le_mul_of_nonneg_right h D0.le
  rw [θq]
  push_cast at h2 ⊢
  linarith

/-- `|a - b|`. -/
def ds (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem ds_eq (a b : ℕ) : ((ds a b : ℕ) : ℚ) = |(a : ℚ) - (b : ℚ)| := by
  rcases le_total a b with h | h
  · have h' : (a : ℚ) ≤ b := by exact_mod_cast h
    rw [ds, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have h' : (b : ℚ) ≤ a := by exact_mod_cast h
    rw [ds, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

theorem max_up {x y : ℚ} {a b c d : ℕ} (h1 : 3 * x = (a : ℚ) - (b : ℚ)) (h2 : 3 * y = (c : ℚ) - (d : ℚ)) : Up (θq * max |x| |y|) (th3 (Nat.max (ds a b) (ds c d))) := by
  refine th3_up (le_max_of_le_left (abs_nonneg _)) ?_
  rw [show Nat.max (ds a b) (ds c d) = max (ds a b) (ds c d) from rfl, Nat.cast_max, ds_eq, ds_eq, ← h1, ← h2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 3),
    mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 3)]

/- ### The leaf -/

/-- `leafU` with whole numbers. -/
def leafN (K : K3 ℕ) (S : Cov_.RT) (w₀ w₁ k x u₀ u₁ v₀ v₁ : ℕ) : Bool :=
  andB (andB (Nat.ble k 128) (Nat.ble (u₀ + v₀) (3 * w₁))) <|
  letN (th w₁) fun W => letN (3 * w₁) fun ww =>
  letS (sideV W (th u₁) (th (ww - u₀))) fun n1 => letS (sideV W (th v₁) (th (ww - v₀))) fun n2 => letS (sideV W (th (ww - (u₀ + v₀))) (th (u₁ + v₁))) fun n3 =>
  andB (andB (andB (Nat.ble (mu n1.U n1.U + 1) D) (Nat.ble (mu n2.U n2.U + 1) D)) (Nat.ble (mu n3.U n3.U + 1) D)) <|
  andB (andB (andB (Nat.ble (n1.U + 1) D) (Nat.ble (n2.U + 1) D)) (Nat.ble (n3.U + 1) D)) <|
  letN (rayN K n1 n2 n3 (th3 (Nat.max (ds (3 * u₀) ww) (ds (3 * u₁) ww))) (th3 (Nat.max (ds (3 * v₀) ww) (ds (3 * v₁) ww)))
    (th3 (Nat.max (ds (3 * (u₀ + v₀)) (6 * w₁)) (ds (3 * (u₁ + v₁)) (6 * w₁)))) (dv (th (ww - (u₀ + v₀))) 3)
    (th3 (Nat.max (ds ww (3 * v₁ + u₁)) (ds ww (3 * v₀ + u₀)))) (th3 (Nat.max (ds (ww + u₀) (3 * v₁)) (ds (ww + u₁) (3 * v₀))))
    (th3 (Nat.max (ds (3 * u₀) (ww + v₁)) (ds (3 * u₁) (ww + v₀)))) (th3 (Nat.max (ds (3 * u₀ + v₀) ww) (ds (3 * u₁ + v₁) ww)))) fun R =>
  letN ((w₁ - w₀) * D / w₁ + 1) fun s => letN (mu (dv (mu s s) 24) R * 1152921504606846976) fun L =>
  andB (Cov_.hasT S (1048576 - w₁) u₀ u₁ v₀ v₁ ((128 - k) * (128 - k) * L / (4096 * D) + 1))
    (twoT S (1048576 - w₀) (u₀ * w₀ / w₁) (cdN (u₁ * w₀) w₁) (v₀ * w₀ / w₁) (cdN (v₁ * w₀) w₁) (k * k * L * w₀ / (4096 * w₁ * D) + 1) x)

def unitTN (K : K3 ℕ) (S : Cov_.RT) (w₀ w₁ : ℕ) : BT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, u₀, _, v₀, v₁ => orB (Nat.ble (v₁ + 1) u₀) (Nat.ble (3 * w₁ + 1) (u₀ + 2 * v₀))
  | .l k x, u₀, u₁, v₀, v₁ => leafN K S w₀ w₁ k x u₀ u₁ v₀ v₁
  | .u x a b, u₀, u₁, v₀, v₁ => andB (unitTN K S w₀ w₁ a u₀ x v₀ v₁) (unitTN K S w₀ w₁ b x u₁ v₀ v₁)
  | .v x a b, u₀, u₁, v₀, v₁ => andB (unitTN K S w₀ w₁ a u₀ u₁ v₀ x) (unitTN K S w₀ w₁ b u₀ u₁ x v₁)

/-- `unitB` with whole numbers. -/
def unitN (K : K3 ℕ) (S : Cov_.RT) (w₀ w₁ : ℕ) (T : BT) : Bool :=
  andB (andB (Nat.ble 1 w₀) (Nat.ble (w₀ + 1) w₁)) (andB (Nat.ble (25 * (3141593 * w₁)) 6291456000000) (unitTN K S w₀ w₁ T 0 w₁ 0 (Ray_.hw w₁)))

/- ### It implies the test over the rationals -/

theorem findR_mono {h a u₀ u₁ v₀ v₁ m m' : ℕ} (hm : m ≤ m') : ∀ t : Cov_.RT, Cov_.findR t h a u₀ u₁ v₀ v₁ m' = true → Cov_.findR t h a u₀ u₁ v₀ v₁ m = true
  | .nil, hf => hf
  | .node h' a' p₀ p₁ q₀ q₁ n l r, hf => by
    have e : ∀ m : ℕ, Cov_.findR (.node h' a' p₀ p₁ q₀ q₁ n l r) h a u₀ u₁ v₀ v₁ m =
        @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (Cov_.findR r h a u₀ u₁ v₀ v₁ m) (Cov_.findR l h a u₀ u₁ v₀ v₁ m) (Nat.ble h h'))
          (orB (andB (andB (Nat.beq a a') (Nat.ble m n)) (andB (andB (Nat.ble p₀ u₀) (Nat.ble u₁ p₁)) (andB (Nat.ble q₀ v₀) (Nat.ble v₁ q₁))))
            (Cov_.findR l h a u₀ u₁ v₀ v₁ m)) (Nat.beq h h') := fun _ => rfl
    rw [e] at hf ⊢
    cases h1 : Nat.beq h h'
    · rw [h1] at hf
      cases h2 : Nat.ble h h'
      · rw [h2] at hf
        exact findR_mono hm r hf
      · rw [h2] at hf
        exact findR_mono hm l hf
    · rw [h1] at hf
      refine orB_iff.2 ((orB_iff.1 hf).imp (fun hn => ?_) (findR_mono hm l))
      obtain ⟨k1, k2⟩ := andB_iff.1 hn
      obtain ⟨k3, k4⟩ := andB_iff.1 k1
      exact andB_iff.2 ⟨andB_iff.2 ⟨k3, ble_iff.2 (hm.trans (ble_iff.1 k4))⟩, k2⟩

theorem hasT_mono {S : Cov_.RT} {a u₀ u₁ v₀ v₁ m m' : ℕ} (hm : m ≤ m') (h : Cov_.hasT S a u₀ u₁ v₀ v₁ m' = true) : Cov_.hasT S a u₀ u₁ v₀ v₁ m = true := by
  simp only [Cov_.hasT, letN_eq] at h ⊢
  exact findR_mono hm S h

theorem twoT_mono {S : Cov_.RT} {a u₀ u₁ v₀ v₁ m m' x : ℕ} (hm : m ≤ m') (h : twoT S a u₀ u₁ v₀ v₁ m' x = true) : twoT S a u₀ u₁ v₀ v₁ m x = true := by
  simp only [twoT, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  exact h.imp (hasT_mono hm) fun h => ⟨hasT_mono hm h.1, hasT_mono hm h.2⟩

theorem upN_le {q : ℚ} (h0 : 0 ≤ q) {a b : ℕ} (hb : 0 < b) (h : q ≤ (a : ℚ) / (b : ℚ)) : upN q ≤ a / b + 1 := by
  rw [upN]
  refine Nat.succ_le_succ ((Nat.le_div_iff_mul_le hb).2 ?_)
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have h1 : ((q.num.toNat / q.den : ℕ) : ℚ) ≤ q := by
    refine Nat.cast_div_le.trans ?_
    have h2 : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)
    rw [h2, Rat.num_div_den]
  have h3 : ((q.num.toNat / q.den : ℕ) : ℚ) * (b : ℚ) ≤ (a : ℚ) := (le_div_iff₀ hb').1 (h1.trans h)
  exact_mod_cast h3

/-- The margin of a ray's outer end from a bound `n` of the loss. -/
theorem mar1 {q : ℚ} {n k : ℕ} (hk : k ≤ 128) (L : Up q n) : upN ((2 - (k : ℚ) / 64) ^ 2 * (q * 2 ^ 60)) ≤ (128 - k) * (128 - k) * (n * 1152921504606846976) / (4096 * D) + 1 := by
  have L2 : q ≤ (n : ℚ) / (D : ℚ) := (le_div_iff₀ D0).2 L.2
  have L0 := L.1
  refine upN_le (by positivity) (by norm_num [D]) ?_
  have e : (((128 - k) * (128 - k) * (n * 1152921504606846976) : ℕ) : ℚ) / ((4096 * D : ℕ) : ℚ) = (2 - (k : ℚ) / 64) ^ 2 * ((n : ℚ) / (D : ℚ) * 2 ^ 60) := by
    have := D0.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_mul]
    field_simp
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2 (by norm_num)) (_root_.sq_nonneg _)

/-- The same for its inner end at the part `w₀ / w₁`. -/
theorem mar0 {q : ℚ} {n k w₀ w₁ : ℕ} (w1 : 0 < w₁) (L : Up q n) :
    upN (((k : ℚ) / 64) ^ 2 * (q * 2 ^ 60) * ((w₀ : ℚ) / (w₁ : ℚ))) ≤ k * k * (n * 1152921504606846976) * w₀ / (4096 * w₁ * D) + 1 := by
  have w1' : (0 : ℚ) < (w₁ : ℚ) := by exact_mod_cast w1
  have L2 : q ≤ (n : ℚ) / (D : ℚ) := (le_div_iff₀ D0).2 L.2
  have L0 := L.1
  refine upN_le (by positivity) (Nat.mul_pos (Nat.mul_pos (by norm_num) w1) (by norm_num [D])) ?_
  have e : ((k * k * (n * 1152921504606846976) * w₀ : ℕ) : ℚ) / ((4096 * w₁ * D : ℕ) : ℚ) =
      ((k : ℚ) / 64) ^ 2 * ((n : ℚ) / (D : ℚ) * 2 ^ 60) * ((w₀ : ℚ) / (w₁ : ℚ)) := by
    have := D0.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2 (by norm_num)) (_root_.sq_nonneg _)) (by positivity)

/-- `1 - w₀ / w₁`. -/
theorem part_up {w₀ w₁ : ℕ} (h1 : w₀ < w₁) : Up (1 - (w₀ : ℚ) / (w₁ : ℚ)) ((w₁ - w₀) * D / w₁ + 1) := by
  have w1 : 0 < w₁ := (Nat.zero_le _).trans_lt h1
  have w1' : (0 : ℚ) < (w₁ : ℚ) := by exact_mod_cast w1
  have e : 1 - (w₀ : ℚ) / (w₁ : ℚ) = ((w₁ - w₀ : ℕ) : ℚ) / (w₁ : ℚ) := by rw [Nat.cast_sub h1.le, sub_div, div_self w1'.ne']
  rw [e]
  refine ⟨by positivity, le_trans (le_of_eq ?_) (div_up ((w₁ - w₀) * D) w1)⟩
  rw [Nat.cast_mul]
  ring

/-- The two margins of a leaf from a bound `n` of its loss. -/
theorem leaf_marg {K : K3 ℚ} {S : Cov_.RT} {w₀ w₁ k x u₀ u₁ v₀ v₁ n : ℕ} (w1 : 0 < w₁) (hk : k ≤ 128)
    (L : Up ((1 - (w₀ : ℚ) / (w₁ : ℚ)) ^ 2 / 24 * rayP K (rnU θq (w₁ : ℚ) (u₀ : ℚ) (u₁ : ℚ) (v₀ : ℚ) (v₁ : ℚ))) n)
    (t1 : Cov_.hasT S (1048576 - w₁) u₀ u₁ v₀ v₁ ((128 - k) * (128 - k) * (n * 1152921504606846976) / (4096 * D) + 1) = true)
    (t0 : twoT S (1048576 - w₀) (u₀ * w₀ / w₁) (cdN (u₁ * w₀) w₁) (v₀ * w₀ / w₁) (cdN (v₁ * w₀) w₁) (k * k * (n * 1152921504606846976) * w₀ / (4096 * w₁ * D) + 1) x = true) :
    Cov_.hasT S (1048576 - w₁) u₀ u₁ v₀ v₁ (upN ((2 - (k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁)) = true ∧
      twoT S (1048576 - w₀) (u₀ * w₀ / w₁) (cdN (u₁ * w₀) w₁) (v₀ * w₀ / w₁) (cdN (v₁ * w₀) w₁)
        (upN (((k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁ * ((w₀ : ℚ) / (w₁ : ℚ)))) x = true :=
  ⟨hasT_mono (mar1 hk L) t1, twoT_mono (mar0 w1 L) t0⟩

/-- The leaf's test over the rationals. -/
theorem leaf_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {w₀ w₁ k x u₀ u₁ v₀ v₁ : ℕ} (h1 : w₀ < w₁)
    (h : leafN k' S w₀ w₁ k x u₀ u₁ v₀ v₁ = true) : leafU K S w₀ w₁ k x u₀ u₁ v₀ v₁ = true := by
  simp only [leafN, letN_eq, letS_eq, andB_iff, ble_iff] at h
  obtain ⟨⟨hk, hs⟩, ⟨⟨m1, m2⟩, m3⟩, ⟨⟨l1, l2⟩, l3⟩, t1, t0⟩ := h
  have w1 : 0 < w₁ := (Nat.zero_le _).trans_lt h1
  have w1' : (0 : ℚ) < (w₁ : ℚ) := by exact_mod_cast w1
  have hu : u₀ ≤ 3 * w₁ := (Nat.le_add_right _ _).trans hs
  have hv : v₀ ≤ 3 * w₁ := (Nat.le_add_left _ _).trans hs
  have eu : (3 * (w₁ : ℚ) - (u₀ : ℚ)) = ((3 * w₁ - u₀ : ℕ) : ℚ) := by rw [Nat.cast_sub hu]; push_cast; rfl
  have ev : (3 * (w₁ : ℚ) - (v₀ : ℚ)) = ((3 * w₁ - v₀ : ℕ) : ℚ) := by rw [Nat.cast_sub hv]; push_cast; rfl
  have es : (3 * (w₁ : ℚ) - (u₀ : ℚ) - (v₀ : ℚ)) = ((3 * w₁ - (u₀ + v₀) : ℕ) : ℚ) := by rw [Nat.cast_sub hs]; push_cast; ring
  have ea : ((u₁ : ℚ) + (v₁ : ℚ)) = ((u₁ + v₁ : ℕ) : ℚ) := by push_cast; rfl
  have n1 := sideV_up (th_up w₁) (th_up u₁) (th_up (3 * w₁ - u₀)) m1
  have n2 := sideV_up (th_up w₁) (th_up v₁) (th_up (3 * w₁ - v₀)) m2
  have n3 := sideV_up (th_up w₁) (th_up (3 * w₁ - (u₀ + v₀))) (th_up (u₁ + v₁)) m3
  have R := rayN_up hK (x := rnU θq (w₁ : ℚ) (u₀ : ℚ) (u₁ : ℚ) (v₀ : ℚ) (v₁ : ℚ)) (n1 := sideV (th w₁) (th u₁) (th (3 * w₁ - u₀)))
    (n2 := sideV (th w₁) (th v₁) (th (3 * w₁ - v₀))) (n3 := sideV (th w₁) (th (3 * w₁ - (u₀ + v₀))) (th (u₁ + v₁)))
    (by simp only [rnU]; rw [eu]; exact n1) (by simp only [rnU]; rw [ev]; exact n2) (by simp only [rnU]; rw [es, ea]; exact n3)
    (max_up (a := 3 * u₀) (b := 3 * w₁) (c := 3 * u₁) (d := 3 * w₁) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * v₀) (b := 3 * w₁) (c := 3 * v₁) (d := 3 * w₁) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * (u₀ + v₀)) (b := 6 * w₁) (c := 3 * (u₁ + v₁)) (d := 6 * w₁) (by push_cast; ring) (by push_cast; ring))
    (l3 := dv (th (3 * w₁ - (u₀ + v₀))) 3) (by simp only [rnU]; rw [es]; exact Up.dv 3 (by norm_num) (by norm_num) (th_up _))
    (max_up (a := 3 * w₁) (b := 3 * v₁ + u₁) (c := 3 * w₁) (d := 3 * v₀ + u₀) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * w₁ + u₀) (b := 3 * v₁) (c := 3 * w₁ + u₁) (d := 3 * v₀) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * u₀) (b := 3 * w₁ + v₁) (c := 3 * u₁) (d := 3 * w₁ + v₀) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * u₀ + v₀) (b := 3 * w₁) (c := 3 * u₁ + v₁) (d := 3 * w₁) (by push_cast; ring) (by push_cast; ring))
  have s := part_up h1
  have L := (Up.dv 24 (by norm_num) (c := 24) (by norm_num) s.p2).mul R
  obtain ⟨r1, r0⟩ := leaf_marg w1 hk L t1 t0
  have g1 : (sideU 1 (θq * (w₁ : ℚ)) (θq * (u₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ)))).U < 1 := by
    rw [eu]
    exact sideU_lt n1 l1
  have g2 : (sideU 1 (θq * (w₁ : ℚ)) (θq * (v₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (v₀ : ℚ)))).U < 1 := by
    rw [ev]
    exact sideU_lt n2 l2
  have g3 : (sideU 1 (θq * (w₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ) - (v₀ : ℚ))) (θq * ((u₁ : ℚ) + (v₁ : ℚ)))).U < 1 := by
    rw [es, ea]
    exact sideU_lt n3 l3
  rw [leafU, halfU, decide_eq_true g1, decide_eq_true g2, decide_eq_true g3, r1, r0]
  rfl

theorem unitT_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {w₀ w₁ : ℕ} (h1 : w₀ < w₁) :
    ∀ (T : BT) (u₀ u₁ v₀ v₁ : ℕ), unitTN k' S w₀ w₁ T u₀ u₁ v₀ v₁ = true → unitT K S w₀ w₁ T u₀ u₁ v₀ v₁ = true
  | .o, u₀, u₁, v₀, v₁, h => by
    simp only [unitTN, orB_iff, ble_iff] at h
    simp only [unitT, Bool.or_eq_true, decide_eq_true_eq]
    exact h
  | .l k x, u₀, u₁, v₀, v₁, h => leaf_of_N hK h1 h
  | .u x a b, u₀, u₁, v₀, v₁, h => by
    simp only [unitTN, andB_iff] at h
    simp only [unitT, Bool.and_eq_true]
    exact ⟨unitT_of_N hK h1 a _ _ _ _ h.1, unitT_of_N hK h1 b _ _ _ _ h.2⟩
  | .v x a b, u₀, u₁, v₀, v₁, h => by
    simp only [unitTN, andB_iff] at h
    simp only [unitT, Bool.and_eq_true]
    exact ⟨unitT_of_N hK h1 a _ _ _ _ h.1, unitT_of_N hK h1 b _ _ _ _ h.2⟩

/-- **The test with whole numbers gives the test over the rationals.** -/
theorem unitB_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {w₀ w₁ : ℕ} {T : BT} (h : unitN k' S w₀ w₁ T = true) : unitB K S w₀ w₁ T = true := by
  simp only [unitN, andB_iff, ble_iff] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  simp only [unitB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨h0, h1⟩, ?_⟩, unitT_of_N hK h1 T _ _ _ _ h3⟩
  have h4 : 25 * (3141593 * (w₁ : ℚ)) ≤ 6291456000000 := by exact_mod_cast h2
  rw [θq]
  linarith

/-- The constants of table R, rounded up. -/
def kRN : K3 ℕ := ⟨1511 * D / 10 + 1, 6413 * D / 100 + 1, 323 * D / 10 + 1, 4433 * D / 100 + 1, 1164 * D / 100 + 1, 4947 * D / 1000 + 1, 6737 * D / 1000 + 1,
  884 * D / 1000 + 1, 1205 * D / 1000 + 1⟩

theorem kRN_up : KUp kRq kRN := by
  constructor <;> refine ⟨by norm_num [kRq], ?_⟩ <;> simp only [kRq, kRN, D] <;> norm_num

/-- The constants of table A, rounded up. -/
def kAN : K3 ℕ := ⟨1243 * D / 10 + 1, 6571 * D / 100 + 1, 3799 * D / 100 + 1, 5481 * D / 100 + 1, 9668 * D / 1000 + 1, 5136 * D / 1000 + 1, 7852 * D / 1000 + 1,
  793 * D / 1000 + 1, 1307 * D / 1000 + 1⟩

theorem kAN_up : KUp kAq kAN := by
  constructor <;> refine ⟨by norm_num [kAq], ?_⟩ <;> simp only [kAq, kAN, D] <;> norm_num

end

end E99Hoop.Slim.W3.N
