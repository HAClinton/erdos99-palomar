module

public import Erdos99Lean.LBon3Contact

@[expose] public section

/-!
# Lean push LBON3: contact angles and the gap hypothesis (milestone 4c)

Rows proposed (the registry holds the reviewed verdict): none. A step toward `BonnesenRCentred`
(`LBon3Core.lean`); it moves no registry row.

Plain-word statements:

* `angleOf` (def): the polar angle of a plane vector, in `(−π, π]`. `contactAngles A R` (def): the finite set of
  angles `angleOf p + 2πk` for the points `p ∈ A` with `‖p‖ = R` and the integers `−3 ≤ k ≤ 3`.
* **`inner_angleOf`**: for `p ≠ 0`, `⟨p, (cos θ, sin θ)⟩ = ‖p‖ · cos (θ − angleOf p)`.
* **`exists_shift_mem_Icc`**: if `cos (x + π/2 − φ) ≥ 0` and `|x − φ| ≤ 4π`, then some integer `k` with
  `−3 ≤ k ≤ 3` puts `φ + 2πk` in `[x, x + π]`.
* **`supportFn_contactAngle`**: if the hull of `A` lies in the closed disc of radius `R > 0` about `0`, the support
  function of the hull at every contact angle equals `R`.
* **`contactAngles_gap`**: if moreover every point of `A` has norm at most `R` and `R` is minimal, and `|φ₀| ≤ π`,
  then every interval `[x, x + π]` with `φ₀ ≤ x ≤ φ₀ + π` contains a contact angle.

Credits: classical.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Real

noncomputable def angleOf (p : ℝ²) : ℝ := Complex.arg ⟨p 0, p 1⟩

noncomputable def contactAngles (A : Finset ℝ²) (R : ℝ) : Finset ℝ :=
  ((A.filter (fun p => ‖p‖ = R)) ×ˢ Finset.Icc (-3 : ℤ) 3).image
    (fun q => angleOf q.1 + 2 * π * (q.2 : ℝ))

theorem inner_angleOf {p : ℝ²} (hp : p ≠ 0) (θ : ℝ) :
    inner ℝ p (Erdos99.unitVec θ) = ‖p‖ * Real.cos (θ - angleOf p) := by
  set z : ℂ := ⟨p 0, p 1⟩ with hzdef
  have h1 : ‖z‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [Complex.sq_norm, hzdef, Complex.normSq_mk, Erdos99.norm_sq_coord]
    ring
  have hnorm : ‖z‖ = ‖p‖ := by
    nlinarith [norm_nonneg z, norm_nonneg p, sq_nonneg (‖z‖ - ‖p‖)]
  have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hz : z ≠ 0 := by
    intro h
    apply hpn
    rw [← hnorm, h, norm_zero]
  have hc : Real.cos (angleOf p) = p 0 / ‖p‖ := by
    rw [angleOf, ← hzdef, Complex.cos_arg hz, hnorm]
  have hs : Real.sin (angleOf p) = p 1 / ‖p‖ := by
    rw [angleOf, ← hzdef, Complex.sin_arg, hnorm]
  rw [Erdos99.inner_unitVec, Real.cos_sub, hc, hs]
  field_simp

theorem exists_shift_mem_Icc {x φ : ℝ} (hc : 0 ≤ Real.cos (x + π / 2 - φ)) (hx : |x - φ| ≤ 4 * π) :
    ∃ k : ℤ, k ∈ Finset.Icc (-3 : ℤ) 3 ∧ x ≤ φ + 2 * π * k ∧ φ + 2 * π * k ≤ x + π := by
  have hpi := Real.pi_pos
  set t := x + π / 2 - φ with ht
  set y := (t + π) / (2 * π) with hy
  set k := ⌊y⌋ with hk
  have hy2 : y * (2 * π) = t + π := div_mul_cancel₀ _ (by positivity)
  have hk1 : (k : ℝ) ≤ y := Int.floor_le y
  have hk2 : y < (k : ℝ) + 1 := Int.lt_floor_add_one y
  have hA : 2 * π * k ≤ t + π := by nlinarith
  have hB : t + π < 2 * π * k + 2 * π := by nlinarith
  set s := t - (k : ℝ) * (2 * π) with hs
  have hcs : Real.cos s = Real.cos t := Real.cos_sub_int_mul_two_pi t k
  have hs1 : -(π / 2) ≤ s := by
    by_contra hlt
    push_neg at hlt
    have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -s) (by linarith) (by linarith)
    rw [Real.cos_neg, hcs] at this
    linarith
  have hs2 : s ≤ π / 2 := by
    by_contra hlt
    push_neg at hlt
    have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := s) (by linarith) (by linarith)
    rw [hcs] at this
    linarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  refine ⟨k, ?_, by linarith, by linarith⟩
  have hk3 : (k : ℝ) < 3 := by nlinarith
  have hk4 : (-3 : ℝ) < k := by nlinarith
  have h3 : k < 3 := by exact_mod_cast hk3
  have h4 : -3 < k := by exact_mod_cast hk4
  exact Finset.mem_Icc.2 ⟨h4.le, h3.le⟩

theorem supportFn_contactAngle {A : Finset ℝ²} {R : ℝ} (hRpos : 0 < R)
    (hK : convexHull ℝ (A : Set ℝ²) ⊆ Metric.closedBall 0 R) {z : ℝ} (hz : z ∈ contactAngles A R) :
    supportFn (convexHull ℝ (A : Set ℝ²)) (Erdos99.unitVec z) = R := by
  obtain ⟨⟨p, k⟩, hq, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨hpk1, -⟩ := Finset.mem_product.1 hq
  obtain ⟨hpA, hpR⟩ := Finset.mem_filter.1 hpk1
  have hpK : p ∈ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 hpA)
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpR
    linarith
  apply le_antisymm
  · apply supportFn_le ⟨p, hpK⟩
    intro w hw
    have hw' := mem_closedBall_zero_iff.1 (hK hw)
    have := real_inner_le_norm w (Erdos99.unitVec (angleOf p + 2 * π * (k : ℝ)))
    rw [Erdos99.norm_unitVec, mul_one] at this
    linarith
  · have hb : Bornology.IsBounded (convexHull ℝ (A : Set ℝ²)) :=
      Metric.isBounded_closedBall.subset hK
    have h1 := inner_le_supportFn hb hpK (Erdos99.unitVec (angleOf p + 2 * π * (k : ℝ)))
    rw [inner_angleOf hp0, hpR,
      show angleOf p + 2 * π * (k : ℝ) - angleOf p = (k : ℝ) * (2 * π) by ring,
      Real.cos_int_mul_two_pi, mul_one] at h1
    exact h1

theorem contactAngles_gap {A : Finset ℝ²} (hA : A.Nonempty) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ a ∈ A, ‖a‖ ≤ R) (hmin : ∀ (c : ℝ²) (r : ℝ), (∀ a ∈ A, dist a c ≤ r) → R ≤ r)
    {φ₀ : ℝ} (hφ : |φ₀| ≤ π) :
    ∀ x, φ₀ ≤ x → x + π ≤ φ₀ + 2 * π → ∃ z ∈ contactAngles A R, x ≤ z ∧ z ≤ x + π := by
  intro x hx1 hx2
  obtain ⟨p, hpA, hpR, hin⟩ := exists_contact hA hR hmin (Erdos99.unitVec (x + π / 2))
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpR
    linarith
  rw [inner_angleOf hp0, hpR] at hin
  have hcos : 0 ≤ Real.cos (x + π / 2 - angleOf p) := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have ha1 := Complex.neg_pi_lt_arg (⟨p 0, p 1⟩ : ℂ)
  have ha2 := Complex.arg_le_pi (⟨p 0, p 1⟩ : ℂ)
  obtain ⟨hφ1, hφ2⟩ := abs_le.1 hφ
  have hxφ : |x - angleOf p| ≤ 4 * π := by
    rw [angleOf]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨k, hk, hk1, hk2⟩ := exists_shift_mem_Icc hcos hxφ
  refine ⟨angleOf p + 2 * π * k, ?_, hk1, hk2⟩
  exact Finset.mem_image.2 ⟨(p, k), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hpA, hpR⟩, hk⟩, rfl⟩

end Erdos99Lean
