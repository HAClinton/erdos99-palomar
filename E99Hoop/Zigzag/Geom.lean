module

public import E99Hoop.Zigzag.GeomZig

@[expose] public section

/-!
# The geometry of the sawtooth (Lean push HZIG, helper E)

* `SawGeom'`: `SawGeom` of `Setup.lean` with one more hypothesis for each piece, `|lvl 0 φ p| ≤ 4k - 2` on `V`. Without it the statement is false (`GeomFalse.lean`).
* `flat`: one straight side: a piece with the normal `e_y` gives `eRim τ ≤ (A + 48k)/ℓ`.
* `zig`: two sides in turn, `0 < sin(φ' - φ)`.
* **`sawGeom' : SawGeom'`**, with `C = 48`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

noncomputable section

/-- **The geometry of the sawtooth**, repaired: the points of the pieces stay 2 below the upper and above the lower edge of the rectangles. -/
def SawGeom' : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (P₀ P₁ : Set ℝ²) (φ φ' ℓ ℓ' k k' R A A' lam lam' : ℝ) (V V' : Finset ℝ²) (G G' : ℝ² → Prop),
    Exchange.Tile 0 P₀ → (∀ z ∈ P₀, |z 1| ≤ √3 / 2) → Exchange.Tile τ P₁ → 1 ≤ ℓ → 1 ≤ ℓ' → 0 ≤ R → R + 10 ≤ k → R + 10 ≤ k' → 0 ≤ A → 0 ≤ A' →
    Piece τ P₀ P₁ φ ℓ k R A V G → Piece τ P₀ P₁ φ' ℓ' k' R A' V' G' →
    (∀ p ∈ V, |lvl 0 φ p| ≤ 4 * k - 2) → (∀ p ∈ V', |lvl 0 φ' p| ≤ 4 * k' - 2) →
    0 ≤ lam → 0 ≤ lam' → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * ((A + C * k) / ℓ) + lam' * ((A' + C * k') / ℓ')

namespace Ge

variable {τ : ℝ} {P₀ P₁ : Set ℝ²}

/-- A bound with an error `E/M` for all large `M` holds without the error. -/
theorem le_of_large {x y E M₁ : ℝ} (h : ∀ M, 0 < M → M₁ ≤ M → x ≤ y + E / M) : x ≤ y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : 0 < max 1 (max M₁ (E / ε)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine (h _ h1 ((le_max_left _ _).trans (le_max_right _ _))).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ h1]
  have h2 : E / ε ≤ max 1 (max M₁ (E / ε)) := (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hε] at h2
  linarith

/-- **One straight side.** -/
theorem flat (h0 : Exchange.Tile 0 P₀) (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h1 : Exchange.Tile τ P₁) {K : Kind} (hK : K.Ok τ P₀ P₁)
    (hφ : e (K.φ + π / 2) = e (π / 2)) : eRim τ ≤ (K.A + 48 * K.k) / K.ℓ := by
  have hk := hK.hk
  have hR := hK.hR
  have p0 := hK.p_pos
  have s0 : Real.sin K.φ = 0 := by
    have := congrArg (fun v : ℝ² => v 0) hφ
    simpa [Real.cos_add_pi_div_two] using this
  have c0 : Real.cos K.φ = 1 := by
    have := congrArg (fun v : ℝ² => v 1) hφ
    simpa [Real.sin_add_pi_div_two] using this
  set T : ℝ := 4 * K.k + K.R + 3 with hT
  set D₀ : ℝ := T + 3 with hD₀
  refine le_of_large (E := 4 * (4 * 1 + K.p)) (M₁ := 0) fun M hM _ => ?_
  set c : ℤ → Unit → ℝ² := fun i _ => !₂[(i : ℝ) * M, -D₀] with hc
  have ep : ∀ i z, pos (c i ()) K.φ z = z 0 - i * M := fun i z => by
    rw [Price.pos_eq, s0, c0]
    change (z 0 - i * M) * 1 + _ * 0 = _
    ring
  have el : ∀ i z, lvl (c i ()) K.φ z = z 1 + D₀ := fun i z => by
    rw [Price.lvl_eq, s0, c0]
    change _ * 0 + (z 1 - -D₀) * 1 = _
    ring
  have hS : Sides (fun z => z 1 + D₀) (fun _ : Unit => K) (fun _ => M) c 1 M 0 (D₀ + T + 2) := by
    refine ⟨fun p q => ?_, fun p hp => ?_, fun p hp => ?_, by linarith, zero_le_one, fun _ => hM.le, hM, le_rfl, fun i _ z _ => (el i z).symm, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_add_right_eq_sub, ← PiLp.sub_apply, dist_eq_norm]
      exact (LatK.abs_coord_le (p - q)).2
    · linarith
    · linarith
    · rintro i u i' u' z ⟨⟨a1, a2⟩, -⟩ ⟨⟨b1, b2⟩, -⟩
      rw [ep] at a1 a2 b1 b2
      have d1 : (i : ℝ) * M < (i' + 1) * M := by linarith
      have d2 : (i' : ℝ) * M < (i + 1) * M := by linarith
      have d3 : i < i' + 1 := by exact_mod_cast lt_of_mul_lt_mul_right d1 hM.le
      have d4 : i' < i + 1 := by exact_mod_cast lt_of_mul_lt_mul_right d2 hM.le
      exact ⟨by omega, rfl⟩
    · rintro i u z ⟨-, a3⟩
      rw [el, abs_le] at a3
      constructor <;> linarith [a3.1, a3.2]
    · intro z hz
      have f1 := (le_div_iff₀ hM).1 (Int.floor_le (z 0 / M))
      have f2 := (div_lt_iff₀ hM).1 (Int.lt_floor_add_one (z 0 / M))
      refine ⟨⌊z 0 / M⌋, (), ?_⟩
      rw [ep, el]
      exact ⟨⟨by linarith, by linarith⟩, hz.trans (by norm_num)⟩
    · intro i u
      change |(i : ℝ) * M - i * M| ≤ 0
      rw [sub_self, abs_zero]
  have main := hS.eRim_le h0 hP h1 fun _ => hK
  rw [Fintype.sum_unique, add_div, mul_div_cancel_left₀ _ hM.ne'] at main
  exact main

/-- **Two sides in turn.** -/
theorem zig (h0 : Exchange.Tile 0 P₀) (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h1 : Exchange.Tile τ P₁) {K₁ K₂ : Kind} (hK₁ : K₁.Ok τ P₀ P₁) (hK₂ : K₂.Ok τ P₀ P₁)
    {lam lam' : ℝ} (hl : 0 < lam) (hl' : 0 < lam') (hs : lam * Real.sin K₁.φ + lam' * Real.sin K₂.φ = 0) (hc : lam * Real.cos K₁.φ + lam' * Real.cos K₂.φ = 1)
    (hS : 0 < Real.sin (K₂.φ - K₁.φ)) : eRim τ ≤ lam * ((K₁.A + 48 * K₁.k) / K₁.ℓ) + lam' * ((K₂.A + 48 * K₂.k) / K₂.ℓ) := by
  set K : Bool → Kind := fun b => bif b then K₁ else K₂ with hKdef
  have hK : ∀ b, (K b).Ok τ P₀ P₁ := by rintro (_ | _); exacts [hK₂, hK₁]
  have a1 := hK₁.hk; have a2 := hK₁.hR; have a3 := hK₂.hk; have a4 := hK₂.hR
  have p1 := hK₁.p_pos; have p2 := hK₂.p_pos
  set S := Real.sin (K₂.φ - K₁.φ) with hSdef
  set L : ℝ := (4 * K₁.k + K₁.R + 3) + (4 * K₂.k + K₂.R + 3) with hL
  have L0 : 2 ≤ L := by linarith
  set m : ℝ := 3 * L / S with hm
  have m0 : 0 ≤ m := by positivity
  refine le_of_large (E := 4 * (4 * m + K₁.p) + 4 * (4 * m + K₂.p)) (M₁ := (2 * L + 1) / (lam * S) + (2 * L + 1) / (lam' * S)) fun M hM hMl => ?_
  set Q : ZD := ⟨K₁.φ, K₂.φ, lam, lam', M, 5 + (lam + lam') * (L + 1)⟩ with hQ
  have ok : Q.Ok := ⟨hs, hc, hS, hl, hl', hM⟩
  have b1 : 0 < (2 * L + 1) / (lam * S) := by positivity
  have b2 : 0 < (2 * L + 1) / (lam' * S) := by positivity
  have hα : 2 * L < Q.α := by
    have : (2 * L + 1) / (lam * S) ≤ M := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    change 2 * L < M * lam * S
    linarith
  have hβ : 2 * L < Q.β := by
    have : (2 * L + 1) / (lam' * S) ≤ M := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    change 2 * L < M * lam' * S
    linarith
  have hSd := ZD.sides ok (K := K) rfl rfl (L := L) (m := m) L0 (by rintro (_ | _) <;> simp only [hKdef, cond_true, cond_false] <;> linarith)
    (mul_div_cancel₀ _ hS.ne') hα hβ le_rfl
  have main := hSd.eRim_le h0 hP h1 hK
  rw [Fintype.sum_bool] at main
  refine main.trans (le_of_eq ?_)
  change (M * lam * ((K₁.A + 48 * K₁.k) / K₁.ℓ) + 4 * (4 * m + K₁.p) + (M * lam' * ((K₂.A + 48 * K₂.k) / K₂.ℓ) + 4 * (4 * m + K₂.p))) / M = _
  field_simp
  ring

end Ge

open Ge

/-- **The geometry of the sawtooth.** -/
theorem sawGeom' : SawGeom' := by
  refine ⟨48, by norm_num, ?_⟩
  intro τ P₀ P₁ φ φ' ℓ ℓ' k k' R A A' lam lam' V V' G G' h0 hP h1 hℓ hℓ' hR hk hk' hA hA' p p' lo lo' hl hl' hsum
  set K₁ : Kind := ⟨φ, ℓ, k, R, A, V, G⟩ with e1
  set K₂ : Kind := ⟨φ', ℓ', k', R, A', V', G'⟩ with e2
  have o1 : K₁.Ok τ P₀ P₁ := ⟨p, lo, hℓ, hR, hk, hA⟩
  have o2 : K₂.Ok τ P₀ P₁ := ⟨p', lo', hℓ', hR, hk', hA'⟩
  have hs : lam * Real.sin φ + lam' * Real.sin φ' = 0 := by
    have := congrArg (fun v : ℝ² => v 0) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add_pi_div_two, Real.cos_pi_div_two] at this
    linarith
  have hc : lam * Real.cos φ + lam' * Real.cos φ' = 1 := by
    have := congrArg (fun v : ℝ² => v 1) hsum
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two, Real.sin_pi_div_two] using this
  have x1 : 0 ≤ (A + 48 * k) / ℓ := div_nonneg (by linarith) (by linarith)
  have x2 : 0 ≤ (A' + 48 * k') / ℓ' := div_nonneg (by linarith) (by linarith)
  have y1 := mul_nonneg hl x1
  have y2 := mul_nonneg hl' x2
  -- a horizontal direction
  have dir : ∀ {ψ : ℝ}, Real.sin ψ = 0 → Real.cos ψ = 1 → e (ψ + π / 2) = e (π / 2) := fun a b =>
    ext2 (by simp [Real.cos_add_pi_div_two, a]) (by simp [Real.sin_add_pi_div_two, b])
  -- all directions with positive weight horizontal
  have degenerate : (lam = 0 ∨ Real.sin φ = 0) → (lam' = 0 ∨ Real.sin φ' = 0) → eRim τ ≤ lam * ((A + 48 * k) / ℓ) + lam' * ((A' + 48 * k') / ℓ') := by
    intro d1 d2
    by_cases hneg : eRim τ ≤ 0
    · linarith
    rw [not_le] at hneg
    have t1 : lam * Real.cos φ * eRim τ ≤ lam * ((A + 48 * k) / ℓ) := by
      rcases d1 with d | d
      · rw [d]; simp
      · rcases Real.sin_eq_zero_iff_cos_eq.1 d with hc1 | hc1
        · rw [hc1, mul_one]
          exact mul_le_mul_of_nonneg_left (flat h0 hP h1 o1 (dir d hc1)) hl
        · rw [hc1]
          have := mul_nonneg hl hneg.le
          linarith
    have t2 : lam' * Real.cos φ' * eRim τ ≤ lam' * ((A' + 48 * k') / ℓ') := by
      rcases d2 with d | d
      · rw [d]; simp
      · rcases Real.sin_eq_zero_iff_cos_eq.1 d with hc1 | hc1
        · rw [hc1, mul_one]
          exact mul_le_mul_of_nonneg_left (flat h0 hP h1 o2 (dir d hc1)) hl'
        · rw [hc1]
          have := mul_nonneg hl' hneg.le
          linarith
    have t3 : eRim τ = lam * Real.cos φ * eRim τ + lam' * Real.cos φ' * eRim τ := by rw [← add_mul, hc, one_mul]
    linarith
  have s1 : Real.sin φ = -(lam' * Real.sin (φ' - φ)) := by
    rw [Real.sin_sub]
    linear_combination -Real.sin φ * hc + Real.cos φ * hs
  have s2 : Real.sin φ' = lam * Real.sin (φ' - φ) := by
    rw [Real.sin_sub]
    linear_combination -Real.sin φ' * hc + Real.cos φ' * hs
  rcases hl.eq_or_lt with l0 | l0
  · exact degenerate (Or.inl l0.symm) (Or.inr (by rw [s2, ← l0, zero_mul]))
  rcases hl'.eq_or_lt with l0' | l0'
  · exact degenerate (Or.inr (by rw [s1, ← l0', zero_mul, neg_zero])) (Or.inl l0'.symm)
  rcases lt_trichotomy (Real.sin (φ' - φ)) 0 with hS | hS | hS
  · have := zig h0 hP h1 o2 o1 l0' l0 (by linarith) (by linarith) (by
      change 0 < Real.sin (φ - φ')
      rw [← neg_sub φ' φ, Real.sin_neg]
      linarith)
    change eRim τ ≤ lam' * ((A' + 48 * k') / ℓ') + lam * ((A + 48 * k) / ℓ) at this
    linarith
  · exact degenerate (Or.inr (by rw [s1, hS, mul_zero, neg_zero])) (Or.inr (by rw [s2, hS, mul_zero]))
  · exact zig h0 hP h1 o1 o2 l0 l0' hs hc hS

end

end Zigzag

end E99Hoop
