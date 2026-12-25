module

public import Erdos99Lean.LBon3Supp

@[expose] public section

/-!
# Lean push LBON3: Bonnesen's circumradius inequality from the polygon area formula (milestone 5)

Rows proposed (the registry holds the reviewed verdict): none. It moves no registry row; it reduces
`BonnesenRSolid` (`LBon2Core.lean`) to the named classical area bound `SupportAreaBound`.

Plain-word statements:

* `SupportAreaBound` (def, what is left): for every finite `A` whose hull has an interior point, the area of the
  hull is at most `½ ∫₀^{2π} (h² − h'²)`, where `h = hullSupp A` is the support function of the hull and `h'` its
  derivative (for a polygon this is the classical equality `area = ½ Σ ℓₑ pₑ`).
* **`hullSupp_periodic`**, **`deriv_hullSupp_periodic`**: `h` and `h'` have period `2π`.
* **`bonnesenRCentred_of_supportArea`**: `SupportAreaBound → BonnesenRCentred`. Proof: with `R` the enclosing
  radius and the centre at `0`, `g = R − h` vanishes at the contact angles, every window of length `π` holds one,
  so Wirtinger along the chain gives `∫ g² ≤ ∫ g'²` over a period; and
  `L R − π R² = ½ ∫ (g'² − g²) + ½ ∫ (h² − h'²)`.
* **`bonnesenRSolid_of_supportArea`**: `SupportAreaBound → BonnesenRSolid`.
* **`caseH_of_not_G3oLex_LBon3`**: `SupportAreaBound`, `B42Pockets` and the failure of `G3oLex` give the case-H
  sequence of `caseH_of_not_G3oLex_LBon2`.

Credits: the support-function proof of Bonnesen's inequality (Bonnesen 1929; Fenchel; see Hardy, Littlewood and
Pólya §7.7 for the Wirtinger step).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Real Filter Topology MeasureTheory

def SupportAreaBound : Prop :=
  ∀ A : Finset ℝ², (interior (convexHull ℝ (A : Set ℝ²))).Nonempty →
    planeArea (convexHull ℝ (A : Set ℝ²)) ≤
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2)

theorem hullSupp_periodic (A : Finset ℝ²) : Function.Periodic (hullSupp A) (2 * π) := by
  intro θ
  simp only [hullSupp, Erdos99.unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem deriv_hullSupp_periodic (A : Finset ℝ²) : Function.Periodic (deriv (hullSupp A)) (2 * π) := by
  intro θ
  rw [← deriv_comp_add_const]
  congr 1
  funext x
  exact hullSupp_periodic A x

theorem bonnesenRCentred_of_supportArea (hS : SupportAreaBound) : BonnesenRCentred := by
  intro A hint hball
  set K := convexHull ℝ (A : Set ℝ²) with hK
  set R := encRadius K with hRdef
  have hpi := Real.pi_pos
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨x, hx⟩ := hint
    simp [hK] at hx
  have hR : ∀ a ∈ A, ‖a‖ ≤ R := fun a ha =>
    mem_closedBall_zero_iff.1 (hball (subset_convexHull ℝ _ (Finset.mem_coe.2 ha)))
  have hmin : ∀ (c : ℝ²) (r : ℝ), (∀ a ∈ A, dist a c ≤ r) → R ≤ r :=
    fun c r h => encRadius_le_of_finset hAne h
  have hRpos : 0 < R := by
    by_contra hle
    push_neg at hle
    have hsub : K ⊆ {(0 : ℝ²)} := by
      intro x hx
      have := Metric.closedBall_subset_closedBall hle (hball hx)
      rwa [Metric.closedBall_zero] at this
    obtain ⟨x, hx⟩ := hint
    have := interior_mono hsub hx
    rw [interior_singleton] at this
    exact this
  obtain ⟨p0, hp0A, hp0R, -⟩ := exists_contact hAne hR hmin 0
  set φ0 := angleOf p0 with hφ0
  have hφ : |φ0| ≤ π := by
    have h1 := Complex.neg_pi_lt_arg (⟨p0 0, p0 1⟩ : ℂ)
    have h2 := Complex.arg_le_pi (⟨p0 0, p0 1⟩ : ℂ)
    rw [hφ0, angleOf]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmem0 : φ0 ∈ contactAngles A R :=
    Finset.mem_image.2 ⟨(p0, 0), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp0A, hp0R⟩,
      Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩, by simp [hφ0]⟩
  have hmem1 : φ0 + 2 * π ∈ contactAngles A R :=
    Finset.mem_image.2 ⟨(p0, 1), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp0A, hp0R⟩,
      Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩, by simp [hφ0]⟩
  have hbdd : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hball
  have hKne : K.Nonempty := ⟨p0, subset_convexHull ℝ _ (Finset.mem_coe.2 hp0A)⟩
  have hcont : Continuous (hullSupp A) :=
    (continuous_supportFn hKne hbdd).comp continuous_unitVec
  have hZ : ∀ z ∈ contactAngles A R, R - hullSupp A z = 0 := by
    intro z hz
    rw [hullSupp, supportFn_contactAngle hRpos hball hz, sub_self]
  have hd : ∀ x ∉ tieSet A, HasDerivAt (fun θ => R - hullSupp A θ) (-deriv (hullSupp A) x) x := by
    intro x hx
    obtain ⟨a, -, h⟩ := hasDerivAt_hullSupp hAne hx
    exact h.differentiableAt.hasDerivAt.const_sub R
  obtain ⟨hi1, hi2⟩ := intervalIntegrable_deriv_hullSupp hAne φ0 (φ0 + 2 * π)
  have hsq : (fun x => (-deriv (hullSupp A) x) ^ 2) = fun x => deriv (hullSupp A) x ^ 2 :=
    funext fun x => neg_sq _
  have hgc : Continuous fun θ => R - hullSupp A θ := continuous_const.sub hcont
  have hchain := wirtinger_chain (g := fun θ => R - hullSupp A θ) (tieSet_countable A) hgc hd
    (contactAngles A R) hZ _ φ0 (φ0 + 2 * π) rfl (by linarith) hi1.neg (by rw [hsq]; exact hi2)
    (hZ φ0 hmem0) (hZ _ hmem1) (contactAngles_gap hAne hRpos hR hmin hφ)
  have hper1 : Function.Periodic (fun θ => (R - hullSupp A θ) ^ 2) (2 * π) := by
    intro θ
    simp only [hullSupp_periodic A θ]
  have hper2 : Function.Periodic (fun θ => (-deriv (hullSupp A) θ) ^ 2) (2 * π) := by
    intro θ
    simp only [deriv_hullSupp_periodic A θ]
  rw [hper1.intervalIntegral_add_eq φ0 0, hper2.intervalIntegral_add_eq φ0 0, zero_add, hsq] at hchain
  have hh1 : IntervalIntegrable (hullSupp A) volume 0 (2 * π) := hcont.intervalIntegrable _ _
  have hh2 : IntervalIntegrable (fun θ => hullSupp A θ ^ 2) volume 0 (2 * π) :=
    (hcont.pow 2).intervalIntegrable _ _
  have hd2 := (intervalIntegrable_deriv_hullSupp hAne 0 (2 * π)).2
  have hexp : ∫ θ in (0 : ℝ)..(2 * π), (R - hullSupp A θ) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * π), hullSupp A θ ^ 2) - 2 * R * (∫ θ in (0 : ℝ)..(2 * π), hullSupp A θ) +
        2 * π * R ^ 2 := by
    have hfun : (fun θ => (R - hullSupp A θ) ^ 2) =
        fun θ => (hullSupp A θ ^ 2 - (2 * R) * hullSupp A θ) + R ^ 2 := by
      funext θ
      ring
    rw [hfun, intervalIntegral.integral_add (hh2.sub (hh1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hh2 (hh1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have harea := hS A hint
  rw [intervalIntegral.integral_sub hh2 hd2] at harea
  have hL : convexPerimeter K = ∫ θ in (0 : ℝ)..(2 * π), hullSupp A θ := rfl
  show planeArea K ≤ convexPerimeter K * R - π * R ^ 2
  rw [hL]
  rw [hexp] at hchain
  nlinarith

theorem bonnesenRSolid_of_supportArea (hS : SupportAreaBound) : BonnesenRSolid :=
  bonnesenRSolid_of_centred (bonnesenRCentred_of_supportArea hS)

theorem caseH_of_not_G3oLex_LBon3 (hS : SupportAreaBound) (hB42 : B42Pockets) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LBon2 (bonnesenRSolid_of_supportArea hS) hB42 hG

end Erdos99Lean
