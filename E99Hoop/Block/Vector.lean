module

public import E99Hoop.Block.Defs
public import E99Hoop.Zigzag.SupplyTurn
public import E99Hoop.Interfaces.WEven
public import Mathlib.Analysis.Convex.Cone.Extension

@[expose] public section

/-!
# The vector of 6.6, and coincidence tilts under the mirror (Lean push HBLK)

* `vectorExists : VectorExists`. `Ve.cone F x` is the least cost `Σ lam_i F(ν_i)` of the ways to write `x = Σ lam_i ν_i`; it is sublinear, and `t ↦ t m` on the line of `e_y` is below it. Hahn–Banach
  (`exists_extension_of_le_sublinear`) gives `v` with `⟨v, ν⟩ ≤ F ν` and `⟨v, e_y⟩ = m`. Among all such vectors take the one with the greatest `y`-coordinate `h₁`; its turns by `±60°` aren't
  higher, so it is at most `2 h₁/√3` long; then scale it down to the height `m`.
* `noCoincidence_neg`: `NoCoincidence τ → NoCoincidence (-τ)`, by the mirror `mir` of `Interfaces/WEven.lean`.

Rows proposed (the registry holds the reviewed verdict): none of its own; a step of Proposition 6.3.
-/

open scoped EuclideanGeometry Topology
open Real Filter

namespace E99Hoop.Block

noncomputable section

namespace Ve

variable {F : ℝ² → ℝ} {a C m : ℝ}

/-- `c` is the cost of a way to write `x` as a sum of unit vectors with weights `≥ 0`. -/
def IsCost (F : ℝ² → ℝ) (x : ℝ²) (c : ℝ) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (ν : Fin k → ℝ²), (∀ i, 0 ≤ lam i) ∧ (∀ i, ‖ν i‖ = 1) ∧ ∑ i, lam i • ν i = x ∧ ∑ i, lam i * F (ν i) = c

/-- The least cost. -/
def cone (F : ℝ² → ℝ) (x : ℝ²) : ℝ := sInf {c | IsCost F x c}

theorem isCost_single {x : ℝ²} : ∃ c, IsCost F x c := by
  by_cases hx : x = 0
  · exact ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp [hx], by simp⟩
  · have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    refine ⟨‖x‖ * F (‖x‖⁻¹ • x), 1, fun _ => ‖x‖, fun _ => ‖x‖⁻¹ • x, fun _ => norm_nonneg _, fun _ => ?_, ?_, by simp⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
    · simp [smul_inv_smul₀ h]

theorem costs_nonempty (F : ℝ² → ℝ) (x : ℝ²) : {c | IsCost F x c}.Nonempty := by
  obtain ⟨c, h⟩ := isCost_single (F := F) (x := x)
  exact ⟨c, h⟩

theorem IsCost.nonneg {x : ℝ²} {c : ℝ} (hF : ∀ ν : ℝ², ‖ν‖ = 1 → 0 ≤ F ν) (h : IsCost F x c) : 0 ≤ c := by
  obtain ⟨k, lam, ν, h1, h2, -, rfl⟩ := h
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h1 i) (hF _ (h2 i))

theorem bdd (hF : ∀ ν : ℝ², ‖ν‖ = 1 → 0 ≤ F ν) (x : ℝ²) : BddBelow {c | IsCost F x c} := ⟨0, fun _ hc => hc.nonneg hF⟩

theorem IsCost.smul {x : ℝ²} {c t : ℝ} (ht : 0 ≤ t) (h : IsCost F x c) : IsCost F (t • x) (t * c) := by
  obtain ⟨k, lam, ν, h1, h2, rfl, rfl⟩ := h
  refine ⟨k, fun i => t * lam i, ν, fun i => mul_nonneg ht (h1 i), h2, ?_, ?_⟩
  · simp only [mul_smul, Finset.smul_sum]
  · simp only [mul_assoc, Finset.mul_sum]

theorem IsCost.add {x y : ℝ²} {c d : ℝ} (h : IsCost F x c) (h' : IsCost F y d) : IsCost F (x + y) (c + d) := by
  obtain ⟨k, lam, ν, h1, h2, rfl, rfl⟩ := h
  obtain ⟨k', lam', ν', h1', h2', rfl, rfl⟩ := h'
  refine ⟨k + k', Fin.append lam lam', Fin.append ν ν', fun i => ?_, fun i => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact h1' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h2 i
    · rw [Fin.append_right]; exact h2' i
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem cone_smul_le (hF : ∀ ν : ℝ², ‖ν‖ = 1 → 0 ≤ F ν) {t : ℝ} (ht : 0 < t) (x : ℝ²) : cone F (t • x) ≤ t * cone F x := by
  rw [← div_le_iff₀' ht]
  refine le_csInf (costs_nonempty F _) fun c hc => ?_
  rw [div_le_iff₀' ht]
  exact csInf_le (bdd hF _) (IsCost.smul ht.le hc)

theorem cone_smul (hF : ∀ ν : ℝ², ‖ν‖ = 1 → 0 ≤ F ν) {t : ℝ} (ht : 0 < t) (x : ℝ²) : cone F (t • x) = t * cone F x := by
  refine le_antisymm (cone_smul_le hF ht x) ?_
  have h := cone_smul_le hF (inv_pos.2 ht) (t • x)
  rw [inv_smul_smul₀ ht.ne', ← div_eq_inv_mul, le_div_iff₀' ht] at h
  exact h

theorem cone_add (hF : ∀ ν : ℝ², ‖ν‖ = 1 → 0 ≤ F ν) (x y : ℝ²) : cone F (x + y) ≤ cone F x + cone F y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc, h1⟩ := exists_lt_of_csInf_lt (costs_nonempty F x) (show cone F x < cone F x + ε / 2 by linarith)
  obtain ⟨d, hd, h2⟩ := exists_lt_of_csInf_lt (costs_nonempty F y) (show cone F y < cone F y + ε / 2 by linarith)
  have h3 := csInf_le (bdd hF _) (IsCost.add hc hd)
  change cone F (x + y) ≤ c + d at h3
  linarith

/-- **A vector under the price**, of the height `m`. -/
theorem exists_under (hF : ∀ ν : ℝ², ‖ν‖ = 1 → 0 ≤ F ν) (hm : 0 ≤ m) (h : ∀ c, IsCost F (e (π / 2)) c → m ≤ c) :
    ∃ v : ℝ², (inner ℝ v (e (π / 2)) : ℝ) = m ∧ ∀ ν : ℝ², ‖ν‖ = 1 → (inner ℝ v ν : ℝ) ≤ F ν := by
  have hy : e (π / 2) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_e]; norm_num)
  let f : ℝ² →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (e (π / 2)) m hy
  obtain ⟨g, hg1, hg2⟩ := exists_extension_of_le_sublinear f (cone F) (fun c hc x => cone_smul hF hc x) (cone_add hF) (by
    rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h1 : f ⟨t • e (π / 2), hx⟩ = t * m := by
      exact (LinearPMap.mkSpanSingleton'_apply (e (π / 2)) m _ t hx).trans (smul_eq_mul _ _)
    rw [h1]
    rcases le_or_gt t 0 with ht | ht
    · exact (mul_nonpos_of_nonpos_of_nonneg ht hm).trans (le_csInf (costs_nonempty F _) fun c hc => IsCost.nonneg hF hc)
    · change t * m ≤ cone F (t • e (π / 2))
      rw [cone_smul hF ht]
      exact mul_le_mul_of_nonneg_left (le_csInf (costs_nonempty F _) fun c hc => h c hc) ht.le)
  let v : ℝ² := (InnerProductSpace.toDual ℝ ℝ²).symm (LinearMap.toContinuousLinearMap g)
  have hv : ∀ x, (inner ℝ v x : ℝ) = g x := fun x => by
    simp only [v, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  refine ⟨v, ?_, fun ν hν => ?_⟩
  · rw [hv]
    have h1 := hg1 ⟨e (π / 2), Submodule.mem_span_singleton_self _⟩
    rw [h1]
    exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hy m
  · rw [hv]
    refine (hg2 ν).trans (csInf_le (bdd hF _) ⟨1, fun _ => 1, fun _ => ν, fun _ => zero_le_one, fun _ => hν, by simp, by simp⟩)

theorem inner_rot_left (β : ℝ) (v w : ℝ²) : (inner ℝ (rot β v) w : ℝ) = inner ℝ v (rot (-β) w) := by
  simp only [inner_eq, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg]
  ring

theorem inner_y (v : ℝ²) : (inner ℝ v (e (π / 2)) : ℝ) = v 1 := by
  simp [inner_eq]

end Ve

open Ve

/-- **The vector of 6.6.** -/
theorem vectorExists : VectorExists := by
  intro F a C m ha hF hrot hm hsum
  have hF0 : ∀ ν : ℝ², ‖ν‖ = 1 → 0 ≤ F ν := fun ν hν => ha.le.trans (hF ν hν).1
  obtain ⟨v₀, h1, h2⟩ := exists_under hF0 hm fun c ⟨k, lam, ν, g1, g2, g3, g4⟩ => g4 ▸ hsum k lam ν g1 g2 g3
  -- the set of all vectors under the price
  let 𝒦 : Set ℝ² := {v | ∀ ν : ℝ², ‖ν‖ = 1 → (inner ℝ v ν : ℝ) ≤ F ν}
  have hKc : IsCompact 𝒦 := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : 𝒦 = ⋂ ν : ℝ², ⋂ _ : ‖ν‖ = 1, {v : ℝ² | (inner ℝ v ν : ℝ) ≤ F ν} := by
        ext v
        simp [𝒦]
      rw [this]
      exact isClosed_iInter fun ν => isClosed_iInter fun _ => isClosed_le (continuous_id.inner continuous_const) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := max C 0)).subset fun v hv => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases h0 : v = 0
      · rw [h0, norm_zero]
        exact le_max_right _ _
      · have h3 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
        have h4 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3]
        have h5 := (hv _ h4).trans (hF _ h4).2
        rw [inner_smul_right, real_inner_self_eq_norm_sq] at h5
        refine le_trans (le_of_eq ?_) (h5.trans (le_max_left _ _))
        field_simp
  obtain ⟨v₁, hv₁, hmax⟩ := hKc.exists_isMaxOn ⟨v₀, h2⟩ (f := fun v : ℝ² => v 1) (by fun_prop)
  have hmax : ∀ v ∈ 𝒦, v 1 ≤ v₁ 1 := fun v hv => hmax hv
  have h3 : m ≤ v₁ 1 := by
    rw [← h1, inner_y]
    exact hmax v₀ h2
  have hrot' : ∀ ν, F (rot (-(π / 3)) ν) = F ν := fun ν => by
    rw [← hrot (rot (-(π / 3)) ν)]
    congr 1
    apply ext2 <;> simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg] <;>
      linear_combination (ν _) * Real.sin_sq_add_cos_sq (π / 3)
  have hnr : ∀ β (ν : ℝ²), ‖ν‖ = 1 → ‖rot β ν‖ = 1 := fun β ν hν => by rw [norm_rot, hν]
  have k1 := hmax (rot (π / 3) v₁) fun ν hν => by
    rw [inner_rot_left, ← hrot' ν]
    exact hv₁ _ (hnr _ _ hν)
  have k2 := hmax (rot (-(π / 3)) v₁) fun ν hν => by
    rw [inner_rot_left, neg_neg, ← hrot ν]
    exact hv₁ _ (hnr _ _ hν)
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at k1 k2
  have s3 : (0 : ℝ) < √3 := by positivity
  have s3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : 0 ≤ v₁ 1 := hm.trans h3
  -- its length
  have h5 : ‖v₁‖ ≤ 2 / √3 * v₁ 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_eq, mul_pow, div_pow, s3']
    have h6 : (√3 * v₁ 0) ^ 2 ≤ (v₁ 1) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [mul_pow, s3'] at h6
    linarith
  rcases h4.eq_or_lt with h6 | h6
  · refine ⟨v₁, ?_, ?_, hv₁⟩
    · rw [inner_y]
      linarith
    · rw [← h6, mul_zero] at h5
      exact h5.trans (by positivity)
  · refine ⟨(m / v₁ 1) • v₁, ?_, ?_, fun ν hν => ?_⟩
    · rw [inner_y, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h6.ne']
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc m / v₁ 1 * ‖v₁‖ ≤ m / v₁ 1 * (2 / √3 * v₁ 1) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 2 / √3 * m := by field_simp
    · rw [real_inner_smul_left]
      have h7 : m / v₁ 1 ≤ 1 := (div_le_one h6).2 h3
      calc m / v₁ 1 * (inner ℝ v₁ ν : ℝ) ≤ m / v₁ 1 * F ν := mul_le_mul_of_nonneg_left (hv₁ ν hν) (by positivity)
        _ ≤ 1 * F ν := mul_le_mul_of_nonneg_right h7 (hF0 ν hν)
        _ = F ν := one_mul _

/- ### The mirror -/

theorem mir_latVec {τ : ℝ} {v : ℝ²} (h : v ∈ latVec τ) : mir v ∈ latVec (-τ) := by
  rw [mem_latVec] at h ⊢
  obtain ⟨x, y, rfl⟩ := h
  have h1 : (x : ℝ) • e τ + (y : ℝ) • e (τ + π / 3) ∈ unitLattice τ 0 := ⟨x, y, by rw [zero_add]⟩
  obtain ⟨x', y', h2⟩ := mir_mem h1
  have h3 : mir 0 = 0 := by apply ext2 <;> simp
  rw [h3, zero_add] at h2
  exact ⟨x', y', h2⟩

theorem mir_dual {τ : ℝ} {q : ℝ²} (h : q ∈ dualLat τ) : mir q ∈ dualLat (-τ) := by
  rw [mem_dualLat] at h ⊢
  intro v hv
  have h1 := mir_latVec hv
  rw [neg_neg] at h1
  obtain ⟨n, hn⟩ := h _ h1
  refine ⟨n, ?_⟩
  rw [← hn, inner_eq, inner_eq]
  simp only [mir_zero_coord, mir_one_coord]
  ring

/-- **The negative of a tilt that is no coincidence tilt is none.** -/
theorem noCoincidence_neg {τ : ℝ} (h : NoCoincidence τ) : NoCoincidence (-τ) := by
  intro q h1 h2
  have h3 := h (mir q) (by simpa using mir_dual h1) (by simpa using mir_dual h2)
  rw [← mir_mir q, h3]
  apply ext2 <;> simp

end

end E99Hoop.Block
