module

public import E99Hoop.Lattice.Statements
public import E99Hoop.Delaunay.Main

@[expose] public section

/-!
# One lattice on a clean disk: the cover (Lean push HD2, helper ha)

- `adm_of_triOf`: the sides and the circle of an admissible triangle, for any names of its corners.
- `coverOfClean : CoverOfClean`: where the triangulation is clean, every point is within 1 of `Y`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### Admissible triangles named counterclockwise -/

/-- The sides and the circle of an admissible triangle, for any names of its corners. -/
theorem adm_of_triOf {T : Finset ℝ²} {a b c : ℝ²} (hA : AdmissibleF T) (h : TriOf T a b c) :
    1 ≤ dist a b ∧ 1 ≤ dist b c ∧ 1 ≤ dist c a ∧ ∃ (O : ℝ²) (r : ℝ), 0 ≤ r ∧ r ≤ 1 ∧ dist a O = r ∧ dist b O = r ∧ dist c O = r := by
  obtain ⟨p, q, s, hT, h1, h2, h3, O, r, hr, hp, hq, hs⟩ := hA
  have hm : ∀ t ∈ T, t = p ∨ t = q ∨ t = s := by
    intro t ht
    have h4 : t ∈ (T : Set ℝ²) := ht
    rw [hT] at h4
    simpa using h4
  have hO : ∀ t ∈ T, dist t O = r := by
    intro t ht
    rcases hm t ht with rfl | rfl | rfl <;> assumption
  have hd : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → 1 ≤ dist t u := by
    intro t ht u hu hne
    rcases hm t ht with rfl | rfl | rfl <;> rcases hm u hu with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | assumption | (rw [dist_comm]; assumption)
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  exact ⟨hd a h.ha b h.hb hab, hd b h.hb c h.hc hbc, hd c h.hc a h.ha hca, O, r, by rw [← hp]; exact dist_nonneg, hr,
    hO a h.ha, hO b h.hb, hO c h.hc⟩

/-- A mean that is at most 1 has a term that is at most 1. -/
theorem no_mean {s t u A B C : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h : s + t + u = 1) (hm : s * A + t * B + u * C ≤ 1)
    (hA : 1 < A) (hB : 1 < B) (hC : 1 < C) : False := by
  have i1 := mul_nonneg hs (sub_nonneg.2 hA.le)
  have i2 := mul_nonneg ht (sub_nonneg.2 hB.le)
  have i3 := mul_nonneg hu (sub_nonneg.2 hC.le)
  have e : s * (A - 1) + t * (B - 1) + u * (C - 1) = s * A + t * B + u * C - (s + t + u) := by ring
  have k1 : s = 0 := (mul_eq_zero.1 (by linarith : s * (A - 1) = 0)).resolve_right (by linarith)
  have k2 : t = 0 := (mul_eq_zero.1 (by linarith : t * (B - 1) = 0)).resolve_right (by linarith)
  have k3 : u = 0 := (mul_eq_zero.1 (by linarith : u * (C - 1) = 0)).resolve_right (by linarith)
  linarith

/-- **The cover.** -/
theorem coverOfClean : CoverOfClean := by
  intro Y 𝒯 U z h hc hz
  obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 (hc.2 hz)
  have hA := hc.1 T hT ⟨z, hzT, hz⟩
  obtain ⟨a, b, c, h1⟩ := h.exists_triOf hT
  obtain ⟨-, -, -, O, r, hr0, hr, ha, hb, hc'⟩ := adm_of_triOf hA h1
  have hY := (h.triple T hT).1
  have hzT' : z ∈ convexHull ℝ (T : Set ℝ²) := hzT
  rw [h1.mem_hull] at hzT'
  obtain ⟨p1, p2, p3⟩ := hzT'
  obtain ⟨hz1, hsum⟩ := eq_bary h1.2.ne' z
  have s0 : 0 ≤ ori b c z / ori a b c := div_nonneg p2 h1.2.le
  have t0 : 0 ≤ ori c a z / ori a b c := div_nonneg p3 h1.2.le
  have u0 : 0 ≤ ori a b z / ori a b c := div_nonneg p1 h1.2.le
  set s := ori b c z / ori a b c
  set t := ori c a z / ori a b c
  set u := ori a b z / ori a b c
  have e1 := dist_sq_comb3 O a b c hsum
  have e2 := dist_sq_comb3 z a b c hsum
  rw [← hz1, dist_self] at e2
  rw [← hz1, ha, hb, hc'] at e1
  have h5 : s * dist a z ^ 2 + t * dist b z ^ 2 + u * dist c z ^ 2 ≤ 1 := by
    have h6 : s * r ^ 2 + t * r ^ 2 + u * r ^ 2 = r ^ 2 := by rw [← add_mul, ← add_mul, hsum, one_mul]
    have h7 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr
    have h8 := sq_nonneg (dist z O)
    linarith
  by_contra hcon
  push Not at hcon
  have hsq : ∀ y ∈ Y, 1 < dist y z ^ 2 := fun y hy => one_lt_pow₀ (hcon y hy) two_ne_zero
  exact no_mean s0 t0 u0 hsum h5 (hsq a (hY h1.ha)) (hsq b (hY h1.hb)) (hsq c (hY h1.hc))

end

end E99Hoop.Lat
