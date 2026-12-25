module

public import E99Hoop.Corner.Statements
public import Erdos99Lean.PolyPerimeter

@[expose] public section

/-!
# E99Hoop, Section 1.8.3: the walk round the large cell (Lean push HCORNER)

* `walkExists : WalkExists`: the corners of the cell with the angles `φ i` of the outer normals of its sides, from `NearRound.exists_angleWalk`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

namespace WalkAux

/-- A unit vector within `τ` of `e θ` is `e (θ + D)` with `|D| ≤ 2 τ`. -/
theorem exists_lift {n : ℝ²} (hn : ‖n‖ = 1) (θ : ℝ) {τ : ℝ} (hτ : ‖n - e θ‖ ≤ τ) :
    ∃ D ∈ Set.Ioc (-Real.pi) Real.pi, n = e (θ + D) ∧ |D| ≤ 2 * τ := by
  obtain ⟨β, -, rfl⟩ := exists_e_eq hn
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos (β - θ) (-Real.pi)
  have hk' : β - θ + k * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := hk
    rw [zsmul_eq_mul] at h1
    exact ⟨h1.1, by linarith [h1.2]⟩
  refine ⟨β - θ + k * (2 * Real.pi), hk', ?_, ?_⟩
  · rw [show θ + (β - θ + k * (2 * Real.pi)) = β + k * (2 * Real.pi) by ring, e_add_int_two_pi]
  · set D := β - θ + k * (2 * Real.pi) with hD
    have e1 : e β = e (θ + D) := by
      rw [hD, show θ + (β - θ + k * (2 * Real.pi)) = β + k * (2 * Real.pi) by ring, e_add_int_two_pi]
    have h1 : ‖e β - e θ‖ ^ 2 = 2 - 2 * Real.cos D := by
      rw [e1, norm_sub_sq_real, norm_e, norm_e, inner_e_e, show θ + D - θ = D by ring]
      ring
    have h2 : |D| ≤ Real.pi := abs_le.2 ⟨by linarith [hk'.1], hk'.2⟩
    have h4 : 2 / Real.pi ^ 2 * D ^ 2 ≤ 1 - Real.cos D := by
      have h3 := Real.mul_le_sin (x := |D| / 2) (by positivity) (by linarith)
      have h5 : Real.cos D = 1 - 2 * Real.sin (|D| / 2) ^ 2 := by
        rw [← Real.cos_abs D]
        conv_lhs => rw [show |D| = 2 * (|D| / 2) by ring]
        rw [Real.cos_two_mul, Real.cos_sq']
        ring
      have h6 : (2 / Real.pi * (|D| / 2)) ^ 2 ≤ Real.sin (|D| / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      have h7 : (2 / Real.pi * (|D| / 2)) ^ 2 = 1 / Real.pi ^ 2 * D ^ 2 := by
        rw [← sq_abs D]
        field_simp
      rw [h7] at h6
      have h8 : 2 / Real.pi ^ 2 * D ^ 2 = 2 * (1 / Real.pi ^ 2 * D ^ 2) := by ring
      rw [h5, h8]
      linarith
    have hpi := Real.pi_pos
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four]
    have h5 : D ^ 2 ≤ (2 * τ) ^ 2 := by
      have h6 : ‖e β - e θ‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτ 2
      have h7 : D ^ 2 = Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * D ^ 2) := by field_simp
      have h8 : 0 ≤ 1 - Real.cos D := by linarith [Real.cos_le_one D]
      have h9 : D ^ 2 ≤ Real.pi ^ 2 / 2 * (1 - Real.cos D) := by
        rw [h7]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      nlinarith
    exact abs_le_of_sq_le_sq h5 (by linarith [(norm_nonneg _).trans hτ])

theorem lift_unique {θ D D' : ℝ} (h : D ∈ Set.Ioc (-Real.pi) Real.pi) (h' : D' ∈ Set.Ioc (-Real.pi) Real.pi) (he : e (θ + D) = e (θ + D')) :
    D = D' := by
  obtain ⟨k, hk⟩ := e_eq_iff.1 he
  have h1 : D - D' = k * (2 * Real.pi) := by linarith
  have hpi := Real.pi_pos
  have h2 : (k : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [h.2, h'.1]
  have h3 : (-1 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith [h.1, h'.2]
  have h4 : k = 0 := by
    have h5 : k < 1 := by exact_mod_cast h2
    have h6 : -1 < k := by exact_mod_cast h3
    omega
  rw [h4] at h1
  push_cast at h1
  linarith

/-- The walk with explicit errors, `τ = √(δ/R)`. -/
theorem exists_walk {X : Finset ℝ²} {o : ℝ²} {R δ τ ε : ℝ} (h : NearRound X o R δ) (hunit : ∀ a b, IsSide X a b → dist a b = 1)
    (hτ0 : 0 ≤ τ) (hτ : √(δ / R) ≤ τ) (hτ1 : τ ≤ 1 / 1000) (hR : 100 ≤ R) (hε : 20 * τ ≤ ε) : ∃ v φ, Walk X o R ε v φ := by
  have hR0 := h.pos
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hpi3 := Real.pi_gt_three
  have hδR0 : 0 ≤ δ / R := div_nonneg h.nonneg hR0.le
  have hδR : δ / R ≤ τ / 1000 := by
    have h1 : δ / R = √(δ / R) ^ 2 := (Real.sq_sqrt hδR0).symm
    rw [h1]
    nlinarith [Real.sqrt_nonneg (δ / R)]
  have hδ : δ = δ / R * R := by field_simp
  have h3 := h.three
  obtain ⟨a₀, ha₀⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨θ, w⟩ := h.exists_angleWalk ha₀
  set v : ℕ → ℝ² := fun i => (polySucc X)^[i] a₀ with hv
  have hside : ∀ i, IsSide X (v i) (v (i + 1)) := fun i => AngleWalk.isSide h ha₀ i
  have hd1 : ∀ i, ‖v (i + 1) - v i‖ = 1 := by
    intro i
    rw [← dist_eq_norm, dist_comm]
    exact hunit _ _ (hside i)
  have hsd : ∀ i, sideDir (v i) (v (i + 1)) = v (i + 1) - v i := fun i => sideDir_of_unit (hunit _ _ (hside i))
  have hlift : ∀ i, ∃ D ∈ Set.Ioc (-Real.pi) Real.pi, -J (v (i + 1) - v i) = e (θ i + D) ∧ |D| ≤ 2 * (2 * τ) := by
    intro i
    apply exists_lift
    · rw [norm_neg, norm_J, hd1]
    · have h1 := h.norm_dir_sub_le (hside i) (left_mem_segment ℝ _ _)
      have h2 : v i - o = dist (v i) o • e (θ i) := w.polar i
      have h4 : (0 : ℝ) < dist (v i) o := h.dist_corner_pos (hside i).1
      have h5 : ‖v i - o‖⁻¹ • (v i - o) = e (θ i) := by
        rw [← dist_eq_norm, h2, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]
      rw [h5, hsd] at h1
      have h6 : -J (v (i + 1) - v i) - e (θ i) = -J (v (i + 1) - v i - J (e (θ i))) := by
        rw [J_sub (v (i + 1) - v i), J_J]
        abel
      rw [h6, norm_neg, norm_J]
      linarith
  choose D hDm hDe hDa using hlift
  -- the shift by a multiple of 2π
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (θ 0 + D 0) 0
  rw [zsmul_eq_mul] at hk
  set φ : ℕ → ℝ := fun i => θ i + D i + k * (2 * Real.pi) with hφ
  have heφ : ∀ i, e (φ i) = -J (v (i + 1) - v i) := by
    intro i
    rw [hDe i, hφ]
    exact e_add_int_two_pi _ _
  have hdir : ∀ i, v (i + 1) - v i = J (e (φ i)) := by
    intro i
    rw [heφ i, J_neg, J_J, neg_neg]
  have hperv : ∀ i, v (i + X.card) = v i := by
    intro i
    simp only [hv]
    rw [Function.iterate_add_apply, Erdos99Lean.iterate_card h.conv h.three ha₀]
  have hstepθ : ∀ i, 0 < θ (i + 1) - θ i ∧ θ (i + 1) - θ i ≤ 1 / 50 := by
    intro i
    refine ⟨sub_pos.2 (w.mono (Nat.lt_succ_self i)), ?_⟩
    have h1 := (w.step h ha₀ i).2
    rw [hunit _ _ (hside i), one_mul] at h1
    by_contra hc
    push Not at hc
    nlinarith
  have hmono : Monotone φ := by
    apply monotone_nat_of_le_succ
    intro i
    have h1 : 0 ≤ cross (v (i + 1) - v i) (v (i + 1 + 1) - v i) := (hside i).2.2.2 _ (hside (i + 1)).2.1
    have h2 : cross (v (i + 1) - v i) (v (i + 1 + 1) - v i) = Real.sin (φ (i + 1) - φ i) := by
      rw [show v (i + 1 + 1) - v i = (v (i + 1 + 1) - v (i + 1)) + (v (i + 1) - v i) by abel, cross_add_right, cross_self, add_zero, hdir i, hdir (i + 1),
        J_e, J_e, cross_e_e]
      congr 1
      ring
    rw [h2] at h1
    have h3 := abs_le.1 (hDa i)
    have h4 := abs_le.1 (hDa (i + 1))
    have h5 := hstepθ i
    by_contra hc
    push Not at hc
    have h6 : φ (i + 1) - φ i = θ (i + 1) - θ i + (D (i + 1) - D i) := by simp only [hφ]; ring
    have h7 := Real.sin_neg_of_neg_of_neg_pi_lt (show φ (i + 1) - φ i < 0 by linarith) (by rw [h6]; linarith [h3.1, h3.2, h4.1, h4.2, h5.1])
    linarith
  refine ⟨v, φ, hside, hdir, hperv, ?_, ?_, ?_, hmono, ?_, ?_, ?_⟩
  · intro i
    have h1 : D (i + X.card) = D i := by
      apply lift_unique (hDm _) (hDm _) (θ := θ i)
      rw [← hDe i]
      have h2 := hDe (i + X.card)
      rw [w.turn i, show i + X.card + 1 = i + 1 + X.card by ring, hperv, hperv, show θ i + 2 * Real.pi + D (i + X.card) = θ i + D (i + X.card) + 2 * Real.pi by ring,
        e_add_two_pi] at h2
      exact h2.symm
    simp only [hφ]
    rw [w.turn i, h1]
    ring
  · intro x hx
    exact AngleWalk.exists_index h ha₀ hx
  · intro i hi j hj hij
    have hmin := Erdos99Lean.polySucc_minimalPeriod h.conv h.three ha₀
    exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (by rw [hmin]; exact hi)) (Set.mem_Iio.2 (by rw [hmin]; exact hj)) hij
  · intro i j hij hj
    have h1 := w.abs_run_sub_le h ha₀ hunit hij
    have h2 : θ j - θ i ≤ 4 * Real.pi := by
      have h4 := w.mono.monotone hj
      have h5 := w.turn i
      have h6 := w.turn (i + X.card)
      rw [show i + X.card + X.card = i + 2 * X.card by ring] at h6
      linarith
    have h2' : 0 ≤ θ j - θ i := sub_nonneg.2 (w.mono.monotone hij)
    have h4 : |θ j - θ i - ((j : ℝ) - i) / R| ≤ 4 * (δ / R) * (θ j - θ i) := by
      have e1 : θ j - θ i - ((j : ℝ) - i) / R = -((((j : ℝ) - i) - R * (θ j - θ i)) / R) := by field_simp; ring
      rw [e1, abs_neg, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
      calc _ ≤ _ := h1
        _ = _ := by field_simp
    have h5 : 4 * (δ / R) * (θ j - θ i) ≤ 4 * (δ / R) * 16 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 := abs_le.1 (hDa i)
    have h7 := abs_le.1 (hDa j)
    have h8 := abs_le.1 (h4.trans h5)
    have h9 : φ j - φ i - ((j : ℝ) - i) / R = θ j - θ i - ((j : ℝ) - i) / R + (D j - D i) := by simp only [hφ]; ring
    rw [h9, abs_le]
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
  · intro i
    have h1 := h.norm_sub_normal_le (hside i) (left_mem_segment ℝ _ _)
    rw [hsd, ← heφ] at h1
    refine h1.trans ?_
    have h2 : √(δ * R) = √(δ / R) * R := by
      rw [show δ * R = δ / R * R ^ 2 by field_simp, Real.sqrt_mul hδR0, Real.sqrt_sq hR0.le]
    rw [h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hR0.le
  · have h1 := hk.1
    have h2 := hk.2
    simp only [hφ]
    exact ⟨h1, by linarith⟩

end WalkAux

/-- **The walk round the large cell.** -/
theorem walkExists : WalkExists := by
  intro ε hε
  set τ := min (1 / 1000) (ε / 20) with hτ
  have hτ0 : 0 < τ := by positivity
  refine ⟨τ ^ 2, by positivity, 100, fun n A X o R δ h hR hδ => ?_⟩
  refine WalkAux.exists_walk h.nearX (fun a b hs => h.unit hs) hτ0.le ?_ (min_le_left _ _) hR ?_
  · rw [Real.sqrt_le_left hτ0.le, div_le_iff₀ h.R_pos]
    exact hδ
  · have := min_le_right (1 / 1000) (ε / 20)
    linarith

end E99Hoop.Corner
