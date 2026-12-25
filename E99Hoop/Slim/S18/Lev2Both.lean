module

public import E99Hoop.Slim.S18.Lev2Stmt

@[expose] public section

/-!
# Version two of the level design: what both kinds of sides need

* `prod_chain`: four derivatives of a product, the fourth at most `prod4` (the share of the excess);
* `const_chain`; `nsq`: the square of the length of `x·e(t) + y·J e(β) + z·J e(γ)`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

theorem const_chain (k : ℝ) : TurnH.Chain4 (fun _ : ℝ => k) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) :=
  ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _⟩

/-- **A product of two chains**: the fourth derivative at a point where the ten values are `c 0 … c 4`, `m 0 … m 4`. -/
theorem prod_chain {F F1 F2 F3 F4 H H1 H2 H3 H4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) (k : TurnH.Chain4 H H1 H2 H3 H4) :
    ∃ P1 P2 P3 P4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => F s * H s) P1 P2 P3 P4 ∧ ∀ (s : ℝ) (c m : ℕ → ℝ),
      (F s = c 0 ∧ F1 s = c 1 ∧ F2 s = c 2 ∧ F3 s = c 3 ∧ F4 s = c 4) → (H s = m 0 ∧ H1 s = m 1 ∧ H2 s = m 2 ∧ H3 s = m 3 ∧ H4 s = m 4) →
        |P4 s| ≤ prod4 c m := by
  refine ⟨fun s => F1 s * H s + F s * H1 s, fun s => F2 s * H s + 2 * (F1 s * H1 s) + F s * H2 s,
    fun s => F3 s * H s + 3 * (F2 s * H1 s) + 3 * (F1 s * H2 s) + F s * H3 s,
    fun s => F4 s * H s + 4 * (F3 s * H1 s) + 6 * (F2 s * H2 s) + 4 * (F1 s * H3 s) + F s * H4 s, ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩, ?_⟩
  · exact (h.d1 s).mul (k.d1 s)
  · exact (((h.d2 s).mul (k.d1 s)).add ((h.d1 s).mul (k.d2 s))).congr_deriv (by ring)
  · exact ((((h.d3 s).mul (k.d1 s)).add (((h.d2 s).mul (k.d2 s)).const_mul 2)).add ((h.d1 s).mul (k.d3 s))).congr_deriv (by ring)
  · exact (((((h.d4 s).mul (k.d1 s)).add (((h.d3 s).mul (k.d2 s)).const_mul 3)).add (((h.d2 s).mul (k.d3 s)).const_mul 3)).add
      ((h.d1 s).mul (k.d4 s))).congr_deriv (by ring)
  · rintro s c m ⟨a0, a1, a2, a3, a4⟩ ⟨b0, b1, b2, b3, b4⟩
    show |F4 s * H s + 4 * (F3 s * H1 s) + 6 * (F2 s * H2 s) + 4 * (F1 s * H3 s) + F s * H4 s| ≤ prod4 c m
    rw [a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, prod4]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [neg_abs_le (c 4 * m 0), neg_abs_le (c 3 * m 1), neg_abs_le (c 2 * m 2), neg_abs_le (c 1 * m 3), neg_abs_le (c 0 * m 4)]
    · linarith only [le_abs_self (c 4 * m 0), le_abs_self (c 3 * m 1), le_abs_self (c 2 * m 2), le_abs_self (c 1 * m 3), le_abs_self (c 0 * m 4)]

theorem nsq (a b c t β γ : ℝ) : ‖a • e t + (b • J (e β) + c • J (e γ))‖ ^ 2 =
    a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b * Real.sin (β - t) - 2 * a * c * Real.sin (γ - t) + 2 * b * c * Real.cos (β - γ) := by
  rw [norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, J_zero_coord, J_one_coord, Real.sin_sub, Real.cos_sub]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq t + b ^ 2 * Real.sin_sq_add_cos_sq β + c ^ 2 * Real.sin_sq_add_cos_sq γ

end

end E99Hoop.Slim.S18
