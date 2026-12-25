module

public import E99Hoop.Slim.S18.Lev2Stmt

@[expose] public section

/-!
# The derivatives in the level (the statement is S18's)

`levelChains : S18.LevelChainsStmt`: the closed forms `rD`, `cS`, `mS`, `cF`, `mF` are the derivatives in `a` of `R`, `R·sin(a + b)`, `R·cos(a + b)`, `R·sin(2a + s)`,
`R·cos(2a + s)`, `R = circR a`, up to the fourth, where `sin a > 0`. All comes from `κ' = -(1 + κ²)` and `R' = -Rκ` for `κ = cot a`.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S04.V2

open E99Hoop.Slim.S18

namespace Chains

variable {a : ℝ}

theorem kt_d (h : Real.sin a ≠ 0) : HasDerivAt kt (-(1 + kt a ^ 2)) a :=
  ((Real.hasDerivAt_cos a).div (Real.hasDerivAt_sin a) h).congr_deriv (by
    unfold kt
    field_simp
    ring)

theorem kt2_d (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kt a ^ 2) (2 * kt a * -(1 + kt a ^ 2)) a :=
  ((kt_d h).mul (kt_d h)).congr_deriv (by ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => sq (kt x))

theorem circ_d (h : Real.sin a ≠ 0) : HasDerivAt circR (-(circR a * kt a)) a :=
  ((hasDerivAt_const a (1 : ℝ)).div ((Real.hasDerivAt_sin a).const_mul 2) (mul_ne_zero two_ne_zero h)).congr_deriv (by
    unfold circR kt
    field_simp
    ring)

theorem k0 (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kD a 0) (kD a 1) a := kt_d h
theorem k1 (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kD a 1) (kD a 2) a :=
  ((kt2_d h).const_add 1).neg.congr_deriv (by simp only [kD]; ring)
theorem k2 (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kD a 2) (kD a 3) a :=
  (((kt_d h).const_mul 2).mul ((kt2_d h).const_add 1)).congr_deriv (by simp only [kD]; ring)
theorem k3 (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kD a 3) (kD a 4) a :=
  ((((kt2_d h).const_add 1).const_mul 2).mul (((kt2_d h).const_mul 3).const_add 1)).neg.congr_deriv (by simp only [kD]; ring)

theorem sin_d (s : ℝ) : HasDerivAt (fun a : ℝ => Real.sin (a + s)) (Real.cos (a + s)) a :=
  ((hasDerivAt_id a).add_const s).sin.congr_deriv (mul_one _)
theorem cos_d (s : ℝ) : HasDerivAt (fun a : ℝ => Real.cos (a + s)) (-Real.sin (a + s)) a :=
  ((hasDerivAt_id a).add_const s).cos.congr_deriv (mul_one _)

theorem first (h : Real.sin a ≠ 0) (b : ℝ) : circR a * Real.sin (a + b) = (Real.cos b + kt a * Real.sin b) / 2 ∧
    circR a * Real.cos (a + b) = (kt a * Real.cos b - Real.sin b) / 2 := by
  rw [Real.sin_add, Real.cos_add]
  unfold circR kt
  constructor <;> field_simp

end Chains

open Chains

theorem levelChains : S18.LevelChainsStmt := by
  refine ⟨fun p q hs => ?_, fun a h => ⟨fun b => first h.ne' b, fun s => ?_⟩⟩
  · replace hs : ∀ a : ℝ, p ≤ a → a ≤ q → Real.sin a ≠ 0 := fun a h1 h2 => (hs a h1 h2).ne'
    refine ⟨⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩, fun b => ⟨⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩,
      ⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩⟩, fun s => ⟨⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩,
      ⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩⟩⟩ <;> have h := hs a h1 h2
    -- `R`
    · exact circ_d h
    · exact ((circ_d h).mul (kt_d h)).neg.congr_deriv (by simp only [rD]; ring)
    · exact ((circ_d h).mul (((kt2_d h).const_mul 2).const_add 1)).congr_deriv (by simp only [rD]; ring)
    · exact (((circ_d h).mul (kt_d h)).mul (((kt2_d h).const_mul 6).const_add 5)).neg.congr_deriv (by simp only [rD, Pi.mul_apply]; ring)
    -- a short side
    · exact (((k0 h).mul_const (Real.sin b)).const_add (Real.cos b)).div_const 2
    · exact ((k1 h).mul_const (Real.sin b)).div_const 2
    · exact ((k2 h).mul_const (Real.sin b)).div_const 2
    · exact ((k3 h).mul_const (Real.sin b)).div_const 2
    · exact (((k0 h).mul_const (Real.cos b)).sub_const (Real.sin b)).div_const 2
    · exact ((k1 h).mul_const (Real.cos b)).div_const 2
    · exact ((k2 h).mul_const (Real.cos b)).div_const 2
    · exact ((k3 h).mul_const (Real.cos b)).div_const 2
    -- the far side
    · exact (((cos_d s).add ((k0 h).mul (sin_d s))).div_const 2).congr_deriv (by simp only [cF]; ring)
    · exact ((((sin_d s).neg.add ((k1 h).mul (sin_d s))).add ((k0 h).mul (cos_d s))).div_const 2).congr_deriv (by simp only [cF]; ring)
    · exact (((((cos_d s).neg.add ((k2 h).mul (sin_d s))).add (((k1 h).const_mul 2).mul (cos_d s))).sub ((k0 h).mul (sin_d s))).div_const 2).congr_deriv
        (by simp only [cF]; ring)
    · exact ((((((sin_d s).add ((k3 h).mul (sin_d s))).add (((k2 h).const_mul 3).mul (cos_d s))).sub (((k1 h).const_mul 3).mul (sin_d s))).sub
        ((k0 h).mul (cos_d s))).div_const 2).congr_deriv (by simp only [cF]; ring)
    · exact ((((k0 h).mul (cos_d s)).sub (sin_d s)).div_const 2).congr_deriv (by simp only [mF]; ring)
    · exact ((((cos_d s).neg.add ((k1 h).mul (cos_d s))).sub ((k0 h).mul (sin_d s))).div_const 2).congr_deriv (by simp only [mF]; ring)
    · exact (((((sin_d s).add ((k2 h).mul (cos_d s))).sub (((k1 h).const_mul 2).mul (sin_d s))).sub ((k0 h).mul (cos_d s))).div_const 2).congr_deriv
        (by simp only [mF]; ring)
    · exact ((((((cos_d s).add ((k3 h).mul (cos_d s))).sub (((k2 h).const_mul 3).mul (sin_d s))).sub (((k1 h).const_mul 3).mul (cos_d s))).add
        ((k0 h).mul (sin_d s))).div_const 2).congr_deriv (by simp only [mF]; ring)
  · rw [show 2 * a + s = a + (a + s) by ring]
    exact first h.ne' (a + s)

end E99Hoop.Slim.S04.V2
