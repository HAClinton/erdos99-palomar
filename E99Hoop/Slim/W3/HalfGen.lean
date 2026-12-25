module

public import E99Hoop.Slim.W3.Stmt
public import E99Hoop.Slim.S04.V2.Paths
public import E99Hoop.Slim.S04.V2.Chains

@[expose] public section

/-!
# A half length along a ray: the general part

* `side_of`: from a chain `c` of `f` on `[0, 1]`, the values at 0 and one bound of the third derivative to `SideBd f (mkSB …)`;
* `chA`: the chain of `(cos βs + κ(a₀ + ps)·sin βs)/2`, `κ = cot`; `chB`: that of `cos α·cos σs + (R(α) - sin α)·sin σs`, `α = a₀ + ps`;
  `chA3_le`, `chB3_le`: the bounds of their third derivatives.
-/

open Real E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S04.V2 E99Hoop.Slim.S04.V2.Paths_

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

namespace Half_

/- ### Small tools -/

theorem mvt {F F' : ℝ → ℝ} {M : ℝ} (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → HasDerivAt F (F' s) s) (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |F' s| ≤ M)
    (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : |F s - F 0| ≤ M := by
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F') (C := M) (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := s)
    (fun x hx => (h x hx.1 hx.2).hasDerivWithinAt) (fun x hx => hM x hx.1 hx.2) (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg h0] at h2
  have h3 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl zero_le_one)
  exact h2.trans (mul_le_of_le_one_right h3 h1)

theorem mb {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem pb {x X : ℝ} (hx : |x| ≤ X) (n : ℕ) : |x ^ n| ≤ X ^ n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx n

theorem grow {x y Y M : ℝ} (h : |x - y| ≤ M) (hy : |y| ≤ Y) : |x| ≤ Y + M := by
  have h1 := abs_le.1 h
  have h2 := abs_le.1 hy
  exact abs_le.2 ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩

/-- The bound of the third derivative of the angle is monotone. -/
theorem aB3_le {c : ℕ → ℝ} {S U H1 H2 H3 : ℝ} (hS0 : 0 < S) (hS : S ^ 2 ≤ 1 - U ^ 2) (h0 : |c 0| ≤ U) (h1 : |c 1| ≤ H1) (h2 : |c 2| ≤ H2) (h3 : |c 3| ≤ H3) :
    S18.aB c 3 ≤ e3F S U H1 H2 H3 := by
  have e0 : c 0 ^ 2 ≤ U ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hq : S ≤ √(1 - c 0 ^ 2) := Real.le_sqrt_of_sq_le (by linarith only [hS, e0])
  have k3 : 0 ≤ H3 := (abs_nonneg _).trans h3
  have k1 : 0 ≤ H1 := (abs_nonneg _).trans h1
  have m := mb (mb h0 h1) h2
  have m0 : 0 ≤ U * H1 * H2 := (abs_nonneg _).trans m
  rw [aB3, e3F]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact div_le_div₀ k3 h3 hS0 hq
  · refine div_le_div₀ ?_ ?_ (pow_pos hS0 3) (pow_le_pow_left₀ hS0.le hq 3)
    · linarith only [m0]
    · linarith only [m]
  · refine div_le_div₀ (by positivity) ?_ (pow_pos hS0 5) (pow_le_pow_left₀ hS0.le hq 5)
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 3) (by linarith only [e0]) (by positivity) (by positivity)

/- ### From the chain to the numbers of a side -/

/-- **The general lemma.** `i0 = 1/√(1 - c(0)²)`. -/
theorem side_of {f : ℝ → ℝ} {c : ℝ → ℕ → ℝ} (hc : S18.IsCh 0 1 c) {S u0 y1 y2 H3 z2 b1 i0 : ℝ} (hf : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f s = c s 0)
    (hS0 : 0 < S) (hS : S ^ 2 ≤ 1 - (mkSB S u0 y1 y2 H3 z2).U ^ 2) (h0 : |c 0 0| ≤ u0) (h1 : |c 0 1| ≤ y1) (h2 : |c 0 2| ≤ y2)
    (h3 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 3| ≤ H3) (hi0 : 0 < i0) (hi : i0 ^ 2 * (1 - c 0 0 ^ 2) = 1) (hb1 : -(c 0 1 * i0) = b1) (hz : |c 0 2 * i0 + c 0 0 * c 0 1 ^ 2 * i0 ^ 3| ≤ z2) :
    SideBd f (mkSB S u0 y1 y2 H3 z2) b1 := by
  obtain ⟨H2, eH2⟩ : ∃ x : ℝ, x = y2 + H3 := ⟨_, rfl⟩
  obtain ⟨H1, eH1⟩ : ∃ x : ℝ, x = y1 + H2 := ⟨_, rfl⟩
  obtain ⟨U, eU⟩ : ∃ x : ℝ, x = u0 + H1 := ⟨_, rfl⟩
  obtain ⟨e3, ee⟩ : ∃ x : ℝ, x = e3F S U H1 H2 H3 := ⟨_, rfl⟩
  have eM : mkSB S u0 y1 y2 H3 z2 = ⟨U, H1, H2, H3, z2 + e3, e3⟩ := by
    subst ee eU eH1 eH2
    rfl
  rw [eM] at hS ⊢
  replace hS : S ^ 2 ≤ 1 - U ^ 2 := hS
  have hc' : S18.ChainOn 0 1 (fun a : ℝ => c a 0) (fun a : ℝ => c a 1) (fun a : ℝ => c a 2) (fun a : ℝ => c a 3) (fun a : ℝ => c a 4) := hc
  have k2 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 2| ≤ H2 := fun s a b => by
    rw [eH2]
    exact grow (mvt hc'.d3 h3 s a b) h2
  have k1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 1| ≤ H1 := fun s a b => by
    rw [eH1]
    exact grow (mvt hc'.d2 k2 s a b) h1
  have k0 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 0| ≤ U := fun s a b => by
    rw [eU]
    exact grow (mvt hc'.d1 k1 s a b) h0
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (k0 0 le_rfl zero_le_one)
  have hU1 : U < 1 := by nlinarith only [pow_pos hS0 2, hS, hU0]
  have hlt : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 0| < 1 := fun s a b => (k0 s a b).trans_lt hU1
  obtain ⟨B2, B3, B4, hB, bB⟩ := arcPathStmt 0 1 c hc' hlt
  have j3 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |B3 s| ≤ e3 := fun s a b => by
    rw [ee]
    exact (bB s a b).2.1.trans (aB3_le hS0 hS (k0 s a b) (k1 s a b) (k2 s a b) (h3 s a b))
  have l0 : |c 0 0| < 1 := hlt 0 le_rfl zero_le_one
  have ei : iv c 0 = i0 := by
    have h4 : iv c 0 ^ 2 = i0 ^ 2 := mul_right_cancel₀ (one_sub_pos l0).ne' ((iv_sq l0).trans hi.symm)
    exact (pow_left_inj₀ (iv_pos l0).le hi0.le two_ne_zero).1 h4
  have e2 : B2 0 = b2 c 0 := by
    have d0 : HasDerivAt (fun x : ℝ => c x 0) (c 0 1) 0 := hc'.d1 0 le_rfl zero_le_one
    have d1 : HasDerivAt (fun x : ℝ => c x 1) (c 0 2) 0 := hc'.d2 0 le_rfl zero_le_one
    have di := d_iv l0 d0
    refine (hB.d2 0 le_rfl zero_le_one).unique ?_
    rw [show (fun x : ℝ => S18.aB (c x) 1) = fun x : ℝ => -(c x 1 * iv c x) from funext fun x => by rw [aB1, iv, div_eq_mul_inv]]
    refine ((d1.mul di).neg).congr_deriv ?_
    rw [b2]
    ring
  have j20 : |B2 0| ≤ z2 := by
    rw [e2, b2, ei, abs_neg]
    refine le_trans (le_of_eq (congrArg _ ?_)) hz
    ring
  have j2 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |B2 s| ≤ z2 + e3 := fun s a b => grow (mvt hB.d3 j3 s a b) j20
  have eb : S18.aB (c 0) 1 = b1 := by
    rw [aB1, ← hb1, ← ei, iv, div_eq_mul_inv]
  have j1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |S18.aB (c s) 1 - b1| ≤ z2 + e3 := fun s a b => by
    rw [← eb]
    exact mvt hB.d2 j2 s a b
  obtain ⟨G, G1, G2, G3, G4, cG, eG⟩ := extendStmt 0 1 _ _ _ _ _ zero_le_one hc'
  obtain ⟨A, A1, A2, A3, A4, cA, eA⟩ := extendStmt 0 1 _ _ _ _ _ zero_le_one hB
  refine ⟨G, G1, G2, G3, G4, A, A1, A2, A3, A4, cG, cA, fun s a b => ?_⟩
  obtain ⟨g0, g1, g2, g3, -⟩ := eG s a b
  obtain ⟨a0, a1, a2, a3, -⟩ := eA s a b
  rw [g0, g1, g2, g3, a0, a1, a2, a3, hf s a b]
  exact ⟨rfl, rfl, hlt s a b, k0 s a b, k1 s a b, k2 s a b, h3 s a b, j1 s a b, j2 s a b, j3 s a b⟩

/- ### The first chain -/

/-- `(cos βs + κ sin βs)/2` and its derivatives in `s`, `κ = cot(a₀ + ps)`. -/
def chA (a₀ p β s : ℝ) : ℕ → ℝ
  | 0 => (Real.cos (β * s) + S18.kD (a₀ + p * s) 0 * Real.sin (β * s)) / 2
  | 1 => (-(β * Real.sin (β * s)) + p * S18.kD (a₀ + p * s) 1 * Real.sin (β * s) + β * S18.kD (a₀ + p * s) 0 * Real.cos (β * s)) / 2
  | 2 => (-(β ^ 2 * Real.cos (β * s)) + p ^ 2 * S18.kD (a₀ + p * s) 2 * Real.sin (β * s) + 2 * p * β * S18.kD (a₀ + p * s) 1 * Real.cos (β * s) -
      β ^ 2 * S18.kD (a₀ + p * s) 0 * Real.sin (β * s)) / 2
  | 3 => (β ^ 3 * Real.sin (β * s) + p ^ 3 * S18.kD (a₀ + p * s) 3 * Real.sin (β * s) + 3 * p ^ 2 * β * S18.kD (a₀ + p * s) 2 * Real.cos (β * s) -
      3 * p * β ^ 2 * S18.kD (a₀ + p * s) 1 * Real.sin (β * s) - β ^ 3 * S18.kD (a₀ + p * s) 0 * Real.cos (β * s)) / 2
  | 4 => (β ^ 4 * Real.cos (β * s) + p ^ 4 * S18.kD (a₀ + p * s) 4 * Real.sin (β * s) + 4 * p ^ 3 * β * S18.kD (a₀ + p * s) 3 * Real.cos (β * s) -
      6 * p ^ 2 * β ^ 2 * S18.kD (a₀ + p * s) 2 * Real.sin (β * s) - 4 * p * β ^ 3 * S18.kD (a₀ + p * s) 1 * Real.cos (β * s) +
      β ^ 4 * S18.kD (a₀ + p * s) 0 * Real.sin (β * s)) / 2
  | _ => 0

theorem lin_d (a₀ p s : ℝ) : HasDerivAt (fun x : ℝ => a₀ + p * x) p s := (((hasDerivAt_id' s).const_mul p).const_add a₀).congr_deriv (mul_one p)
theorem mul_d (p s : ℝ) : HasDerivAt (fun x : ℝ => p * x) p s := ((hasDerivAt_id' s).const_mul p).congr_deriv (mul_one p)
theorem sinl_d (β s : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (β * x)) (Real.cos (β * s) * β) s := (mul_d β s).sin
theorem cosl_d (β s : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (β * x)) (-Real.sin (β * s) * β) s := (mul_d β s).cos

/-- A derivative along `a₀ + ps`. -/
theorem along {F : ℝ → ℝ} {F' a₀ p s : ℝ} (h : HasDerivAt F F' (a₀ + p * s)) : HasDerivAt (fun x : ℝ => F (a₀ + p * x)) (F' * p) s := h.comp s (lin_d a₀ p s)

theorem isCh_A {a₀ p β : ℝ} (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sin (a₀ + p * s) ≠ 0) : S18.IsCh 0 1 (chA a₀ p β) := by
  refine ⟨fun s a b => ?_, fun s a b => ?_, fun s a b => ?_, fun s a b => ?_⟩
  all_goals
    have hs := h s a b
    have k0 := along (Chains.k0 hs)
    have k1 := along (Chains.k1 hs)
    have k2 := along (Chains.k2 hs)
    have k3 := along (Chains.k3 hs)
    have S := sinl_d β s
    have C := cosl_d β s
    simp only [chA]
  · refine ((C.add (k0.mul S)).div_const 2).congr_deriv ?_
    ring
  · refine ((((S.const_mul β).neg.add ((k1.const_mul p).mul S)).add ((k0.const_mul β).mul C)).div_const 2).congr_deriv ?_
    ring
  · refine (((((C.const_mul (β ^ 2)).neg.add ((k2.const_mul (p ^ 2)).mul S)).add ((k1.const_mul (2 * p * β)).mul C)).sub ((k0.const_mul (β ^ 2)).mul S)).div_const
      2).congr_deriv ?_
    ring
  · refine (((((((S.const_mul (β ^ 3)).add ((k3.const_mul (p ^ 3)).mul S)).add ((k2.const_mul (3 * p ^ 2 * β)).mul C)).sub ((k1.const_mul (3 * p * β ^ 2)).mul S)).sub
      ((k0.const_mul (β ^ 3)).mul C))).div_const 2).congr_deriv ?_
    ring

/-- `|sin βs| ≤ b` on `[0, 1]`. -/
theorem sin_le_b {β b s : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ b) (s0 : 0 ≤ s) (s1 : s ≤ 1) : |Real.sin (β * s)| ≤ b := by
  have h2 : 0 ≤ β * s := mul_nonneg h0 s0
  have h3 : β * s ≤ β := mul_le_of_le_one_right h0 s1
  have h4 := Real.sin_le h2
  have h6 : -(β * s) ≤ Real.sin (β * s) := by
    rcases le_or_gt (β * s) 1 with h | h
    · have h7 := Real.sin_nonneg_of_nonneg_of_le_pi h2 (by linarith only [h, Real.pi_gt_three])
      linarith only [h2, h7]
    · linarith only [h, Real.neg_one_le_sin (β * s)]
  exact abs_le.2 ⟨by linarith only [h6, h3, h1], by linarith only [h4, h3, h1]⟩

/-- `cot` and its derivatives from bounds of `cot`. -/
theorem kD_le {a k K0 K1 K2 K3 : ℝ} (h0 : 0 ≤ S18.kt a) (h : S18.kt a ≤ k) (e0 : k ≤ K0) (e1 : 1 + k ^ 2 ≤ K1) (e2 : 2 * k * (1 + k ^ 2) ≤ K2)
    (e3 : 2 * (1 + k ^ 2) * (1 + 3 * k ^ 2) ≤ K3) :
    |S18.kD a 0| ≤ K0 ∧ |S18.kD a 1| ≤ K1 ∧ |S18.kD a 2| ≤ K2 ∧ |S18.kD a 3| ≤ K3 := by
  have hq : S18.kt a ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ h0 h 2
  have k0 : 0 ≤ k := h0.trans h
  have q0 : 0 ≤ S18.kt a ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |S18.kt a| ≤ K0
    rw [abs_of_nonneg h0]
    exact h.trans e0
  · show |-(1 + S18.kt a ^ 2)| ≤ K1
    rw [abs_neg, abs_of_nonneg (by linarith only [q0])]
    linarith only [hq, e1]
  · show |2 * S18.kt a * (1 + S18.kt a ^ 2)| ≤ K2
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul (by linarith only [h]) (by linarith only [hq]) (by positivity) (by positivity)).trans e2
  · show |-(2 * (1 + S18.kt a ^ 2) * (1 + 3 * S18.kt a ^ 2))| ≤ K3
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (by linarith only [hq]) (by linarith only [hq]) (by positivity) (by positivity)).trans e3

/-- The third derivative of the first chain. -/
theorem chA3_le {a₀ p β s P b K0 K1 K2 K3 : ℝ} (hp : |p| ≤ P) (h0 : 0 ≤ β) (h1 : β ≤ b) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hk : |S18.kD (a₀ + p * s) 0| ≤ K0 ∧ |S18.kD (a₀ + p * s) 1| ≤ K1 ∧ |S18.kD (a₀ + p * s) 2| ≤ K2 ∧ |S18.kD (a₀ + p * s) 3| ≤ K3) :
    |chA a₀ p β s 3| ≤ (3 * K2 * P ^ 2 * b + K0 * b ^ 3 + (b ^ 3 + K3 * P ^ 3 + 3 * K1 * P * b ^ 2) * b) / 2 := by
  obtain ⟨k0, k1, k2, k3⟩ := hk
  have hb : |β| ≤ b := by rwa [abs_of_nonneg h0]
  have hS := sin_le_b h0 h1 s0 s1
  have hC := Real.abs_cos_le_one (β * s)
  have t1 := abs_le.1 (mb (pb hb 3) hS)
  have t2 := abs_le.1 (mb (mb (pb hp 3) k3) hS)
  have t3 := abs_le.1 (mb (mb (mb (pb hp 2) hb) k2) hC)
  have t4 := abs_le.1 (mb (mb (mb hp (pb hb 2)) k1) hS)
  have t5 := abs_le.1 (mb (mb (pb hb 3) k0) hC)
  simp only [chA]
  exact abs_le.2 ⟨by linarith only [t1.1, t2.1, t3.1, t4.2, t5.2], by linarith only [t1.2, t2.2, t3.2, t4.1, t5.1]⟩

/- ### The second chain -/

/-- `R - sin` and its derivatives. -/
def gD (a : ℝ) : ℕ → ℝ
  | 0 => S18.rD a 0 - Real.sin a
  | 1 => S18.rD a 1 - Real.cos a
  | 2 => S18.rD a 2 + Real.sin a
  | 3 => S18.rD a 3 + Real.cos a
  | 4 => S18.rD a 4 - Real.sin a
  | _ => 0

theorem gD_d {a : ℝ} (h : 0 < Real.sin a) : HasDerivAt (fun x : ℝ => gD x 0) (gD a 1) a ∧ HasDerivAt (fun x : ℝ => gD x 1) (gD a 2) a ∧
    HasDerivAt (fun x : ℝ => gD x 2) (gD a 3) a ∧ HasDerivAt (fun x : ℝ => gD x 3) (gD a 4) a := by
  have hr : S18.IsCh a a S18.rD := (levelChains.1 a a fun x h0 h1 => by rwa [le_antisymm h1 h0]).1
  have r1 : HasDerivAt (fun x : ℝ => S18.rD x 0) (S18.rD a 1) a := hr.d1 a le_rfl le_rfl
  have r2 : HasDerivAt (fun x : ℝ => S18.rD x 1) (S18.rD a 2) a := hr.d2 a le_rfl le_rfl
  have r3 : HasDerivAt (fun x : ℝ => S18.rD x 2) (S18.rD a 3) a := hr.d3 a le_rfl le_rfl
  have r4 : HasDerivAt (fun x : ℝ => S18.rD x 3) (S18.rD a 4) a := hr.d4 a le_rfl le_rfl
  have S := Real.hasDerivAt_sin a
  have C := Real.hasDerivAt_cos a
  simp only [gD]
  exact ⟨r1.sub S, (r2.sub C).congr_deriv (by ring), r3.add S, (r4.add C).congr_deriv (by ring)⟩

/-- `cos α·cos σs + (R(α) - sin α)·sin σs` and its derivatives in `s`, `α = a₀ + ps`. -/
def chB (a₀ p σ s : ℝ) : ℕ → ℝ
  | 0 => Real.cos (a₀ + p * s) * Real.cos (σ * s) + gD (a₀ + p * s) 0 * Real.sin (σ * s)
  | 1 => -(p * Real.sin (a₀ + p * s) * Real.cos (σ * s)) - σ * Real.cos (a₀ + p * s) * Real.sin (σ * s) + p * gD (a₀ + p * s) 1 * Real.sin (σ * s) +
      σ * gD (a₀ + p * s) 0 * Real.cos (σ * s)
  | 2 => -(p ^ 2 * Real.cos (a₀ + p * s) * Real.cos (σ * s)) + 2 * p * σ * Real.sin (a₀ + p * s) * Real.sin (σ * s) -
      σ ^ 2 * Real.cos (a₀ + p * s) * Real.cos (σ * s) + p ^ 2 * gD (a₀ + p * s) 2 * Real.sin (σ * s) + 2 * p * σ * gD (a₀ + p * s) 1 * Real.cos (σ * s) -
      σ ^ 2 * gD (a₀ + p * s) 0 * Real.sin (σ * s)
  | 3 => p ^ 3 * Real.sin (a₀ + p * s) * Real.cos (σ * s) + 3 * p ^ 2 * σ * Real.cos (a₀ + p * s) * Real.sin (σ * s) +
      3 * p * σ ^ 2 * Real.sin (a₀ + p * s) * Real.cos (σ * s) + σ ^ 3 * Real.cos (a₀ + p * s) * Real.sin (σ * s) +
      p ^ 3 * gD (a₀ + p * s) 3 * Real.sin (σ * s) + 3 * p ^ 2 * σ * gD (a₀ + p * s) 2 * Real.cos (σ * s) -
      3 * p * σ ^ 2 * gD (a₀ + p * s) 1 * Real.sin (σ * s) - σ ^ 3 * gD (a₀ + p * s) 0 * Real.cos (σ * s)
  | 4 => p ^ 4 * Real.cos (a₀ + p * s) * Real.cos (σ * s) - 4 * p ^ 3 * σ * Real.sin (a₀ + p * s) * Real.sin (σ * s) +
      6 * p ^ 2 * σ ^ 2 * Real.cos (a₀ + p * s) * Real.cos (σ * s) - 4 * p * σ ^ 3 * Real.sin (a₀ + p * s) * Real.sin (σ * s) +
      σ ^ 4 * Real.cos (a₀ + p * s) * Real.cos (σ * s) + p ^ 4 * gD (a₀ + p * s) 4 * Real.sin (σ * s) + 4 * p ^ 3 * σ * gD (a₀ + p * s) 3 * Real.cos (σ * s) -
      6 * p ^ 2 * σ ^ 2 * gD (a₀ + p * s) 2 * Real.sin (σ * s) - 4 * p * σ ^ 3 * gD (a₀ + p * s) 1 * Real.cos (σ * s) +
      σ ^ 4 * gD (a₀ + p * s) 0 * Real.sin (σ * s)
  | _ => 0

theorem isCh_B {a₀ p σ : ℝ} (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < Real.sin (a₀ + p * s)) : S18.IsCh 0 1 (chB a₀ p σ) := by
  refine ⟨fun s a b => ?_, fun s a b => ?_, fun s a b => ?_, fun s a b => ?_⟩
  all_goals
    obtain ⟨r0, r1, r2, r3⟩ := gD_d (h s a b)
    have g0 := along r0
    have g1 := along r1
    have g2 := along r2
    have g3 := along r3
    have x := along (Real.hasDerivAt_sin (a₀ + p * s))
    have y := along (Real.hasDerivAt_cos (a₀ + p * s))
    have S := sinl_d σ s
    have C := cosl_d σ s
    simp only [chB]
  · refine ((y.mul C).add (g0.mul S)).congr_deriv ?_
    ring
  · refine (((((x.const_mul p).mul C).neg.sub ((y.const_mul σ).mul S)).add ((g1.const_mul p).mul S)).add ((g0.const_mul σ).mul C)).congr_deriv ?_
    ring
  · refine (((((((y.const_mul (p ^ 2)).mul C).neg.add ((x.const_mul (2 * p * σ)).mul S)).sub ((y.const_mul (σ ^ 2)).mul C)).add ((g2.const_mul (p ^ 2)).mul S)).add
      ((g1.const_mul (2 * p * σ)).mul C)).sub ((g0.const_mul (σ ^ 2)).mul S)).congr_deriv ?_
    ring
  · refine (((((((((x.const_mul (p ^ 3)).mul C).add ((y.const_mul (3 * p ^ 2 * σ)).mul S)).add ((x.const_mul (3 * p * σ ^ 2)).mul C)).add
      ((y.const_mul (σ ^ 3)).mul S)).add ((g3.const_mul (p ^ 3)).mul S)).add ((g2.const_mul (3 * p ^ 2 * σ)).mul C)).sub ((g1.const_mul (3 * p * σ ^ 2)).mul S)).sub
      ((g0.const_mul (σ ^ 3)).mul C)).congr_deriv ?_
    ring

/-- The third derivative of the second chain. -/
theorem chB3_le {a₀ p σ s P t X Y G0 G1 G2 G3 : ℝ} (hp : |p| ≤ P) (h0 : 0 ≤ σ) (h1 : σ ≤ t) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hX : |Real.sin (a₀ + p * s)| ≤ X) (hY : |Real.cos (a₀ + p * s)| ≤ Y)
    (hg : |gD (a₀ + p * s) 0| ≤ G0 ∧ |gD (a₀ + p * s) 1| ≤ G1 ∧ |gD (a₀ + p * s) 2| ≤ G2 ∧ |gD (a₀ + p * s) 3| ≤ G3) :
    |chB a₀ p σ s 3| ≤ X * P ^ 3 + 3 * G2 * P ^ 2 * t + 3 * X * P * t ^ 2 + G0 * t ^ 3 +
      (G3 * P ^ 3 * t + 3 * Y * P ^ 2 * t ^ 2 + 3 * G1 * P * t ^ 3 + Y * t ^ 4) := by
  obtain ⟨g0, g1, g2, g3⟩ := hg
  have hb : |σ| ≤ t := by rwa [abs_of_nonneg h0]
  have hS := sin_le_b h0 h1 s0 s1
  have hC := Real.abs_cos_le_one (σ * s)
  have t1 := abs_le.1 (mb (mb (pb hp 3) hX) hC)
  have t2 := abs_le.1 (mb (mb (mb (pb hp 2) hb) hY) hS)
  have t3 := abs_le.1 (mb (mb (mb hp (pb hb 2)) hX) hC)
  have t4 := abs_le.1 (mb (mb (pb hb 3) hY) hS)
  have t5 := abs_le.1 (mb (mb (pb hp 3) g3) hS)
  have t6 := abs_le.1 (mb (mb (mb (pb hp 2) hb) g2) hC)
  have t7 := abs_le.1 (mb (mb (mb hp (pb hb 2)) g1) hS)
  have t8 := abs_le.1 (mb (mb (pb hb 3) g0) hC)
  simp only [chB]
  exact abs_le.2 ⟨by linarith only [t1.1, t2.1, t3.1, t4.1, t5.1, t6.1, t7.2, t8.2], by linarith only [t1.2, t2.2, t3.2, t4.2, t5.2, t6.2, t7.1, t8.1]⟩

end Half_

end

end E99Hoop.Slim.W3
