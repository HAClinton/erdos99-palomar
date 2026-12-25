module

public import E99Hoop.Interfaces.Wave
public import E99Hoop.Delaunay.Area

@[expose] public section

/-!
# The boundary sum (CHAIN2 Proposition 3.3 (a))

* `sum_boundary_le_of_pairing`: for any finite family of triangles whose edges are paired off or left over (the pairing is a hypothesis);
* `IsDelaunay.sum_bdry_le`: for a region `𝒮` of a Delaunay triangulation, all of whose triangles are admissible, an odd `Φ` with (C) has
  `Σ_{bdry 𝒮} Φ ≤ Ex 𝒮`. The pairing comes from HDEL's `IsDelaunay.sum_dE_eq_sum_bdry`;
* `Wave.sum_bdry_le`: the same for a `Wave`.
* `sum_steps_odd`: for an odd `Φ` a chain run backwards has the opposite sum. `Wave.chain_down`: (c′) for decreasing directions.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/-- An admissible vertex set, named counterclockwise. -/
theorem AdmissibleF.of_triOf {T : Finset ℝ²} (h : AdmissibleF T) {a b c : ℝ²} (hT : TriOf T a b c) : Admissible a b c := by
  obtain ⟨p, q, r, hs, ha⟩ := h
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos hT.2
  have hm : ∀ x : ℝ², x ∈ T → x = p ∨ x = q ∨ x = r := by
    intro x hx
    have : x ∈ (T : Set ℝ²) := hx
    rw [hs] at this
    simpa using this
  rcases hm a hT.ha with rfl | rfl | rfl <;> rcases hm b hT.hb with rfl | rfl | rfl <;> rcases hm c hT.hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hca
    | exact ha
    | exact ha.rotate
    | exact ha.rotate.rotate
    | exact ha.flip
    | exact ha.flip.rotate
    | exact ha.flip.rotate.rotate

/-- **Proposition 3.3 (a), abstract.** A finite family of counterclockwise admissible triangles `(a i, b i, c i)`, and a finite set `∂` of
oriented edges such that for every odd function the sum over all edges of the family is the sum over `∂` (the inner edges cancel). -/
theorem sum_boundary_le_of_pairing {ι : Type*} (s : Finset ι) (a b c : ι → ℝ²) (B : Finset (ℝ² × ℝ²)) {Φ : ℝ² → ℝ² → ℝ}
    (hadm : ∀ i ∈ s, Admissible (a i) (b i) (c i)) (hccw : ∀ i ∈ s, Ccw (a i) (b i) (c i)) (hC : CondC Φ)
    (hB : ∑ i ∈ s, (Φ (a i) (b i) + Φ (b i) (c i) + Φ (c i) (a i)) = ∑ e ∈ B, Φ e.1 e.2) :
    ∑ e ∈ B, Φ e.1 e.2 ≤ ∑ i ∈ s, ex (a i) (b i) (c i) := by
  rw [← hB]
  exact Finset.sum_le_sum fun i hi => hC _ _ _ (hadm i hi) (hccw i hi)

/-- **Proposition 3.3 (a)** for a region of a Delaunay triangulation: the region lies on the left of the edges of `bdry 𝒮`. -/
theorem IsDelaunay.sum_bdry_le {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯)
    (hadm : ∀ T ∈ 𝒮, AdmissibleF T) {Φ : ℝ² → ℝ² → ℝ} (hodd : ∀ p q, Φ q p = -Φ p q) (hC : CondC Φ) :
    ∑ e ∈ bdry 𝒮, Φ e.1 e.2 ≤ Ex 𝒮 := by
  rw [← h.sum_dE_eq_sum_bdry h𝒮 Φ hodd, Ex]
  refine Finset.sum_le_sum fun T hT => ?_
  obtain ⟨a, b, c, habc⟩ := h.exists_triOf (h𝒮 hT)
  rw [habc.sum_dE, exF_eq habc.1]
  exact hC a b c ((hadm T hT).of_triOf habc) habc.2

theorem Wave.sum_bdry_le {θ : ℝ} {o : ℝ²} {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} {C : ℝ} (hw : Wave θ o Φ P C) {Y : Finset ℝ²}
    {𝒯 𝒮 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hadm : ∀ T ∈ 𝒮, AdmissibleF T) :
    ∑ e ∈ bdry 𝒮, Φ e.1 e.2 ≤ Ex 𝒮 := h.sum_bdry_le h𝒮 hadm hw.odd hw.cond

/-- A chain run backwards. -/
theorem sum_steps_odd {Φ : ℝ² → ℝ² → ℝ} (hodd : ∀ p q, Φ q p = -Φ p q) (z : ℕ → ℝ²) (ψ : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, ψ j * Φ (z j) (z (j + 1)) =
      -∑ j ∈ Finset.range m, ψ (m - 1 - j) * Φ (z (m - j)) (z (m - (j + 1))) := by
  rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [show m - (j + 1) = m - 1 - j by omega, show m - j = m - 1 - j + 1 by omega, hodd (z (m - 1 - j)) (z (m - 1 - j + 1))]
  ring

/-- (c′) for **decreasing** directions, unweighted ("or in the reverse order" in the text). -/
theorem Wave.chain_down {θ : ℝ} {o : ℝ²} {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} {C : ℝ} (hw : Wave θ o Φ P C) (z : ℕ → ℝ²) (t : ℕ → ℝ) (m : ℕ)
    (ζ : ℝ) (hζ : 0 < ζ) (hz : ∀ j < m, z (j + 1) = z j + e (t j)) (hmono : ∀ i j, i ≤ j → j < m → t j ≤ t i)
    (hturn : ∀ j < m, t 0 ≤ t j + 2 * π) (hd : ∀ j < m, ζ ≤ tiltDist (t j) θ) :
    |∑ j ∈ Finset.range m, Φ (z j) (z (j + 1))| ≤ C / ζ := by
  have h1 := sum_steps_odd hw.odd z (fun _ => 1) m
  simp only [one_mul] at h1
  have h2 := hw.chain (fun j => z (m - j)) (fun j => t (m - 1 - j) + π) m ζ hζ (fun j hj => ?_) (fun i j hij hj => ?_) (fun j hj => ?_)
    (fun j hj => ?_) (fun _ => 1)
  · simp only [one_mul, sub_self, abs_zero, Finset.sum_const_zero, add_zero, abs_one, mul_one] at h2
    rw [h1, abs_neg]
    exact h2
  · have h3 := hz (m - 1 - j) (by omega)
    rw [show m - 1 - j + 1 = m - j by omega] at h3
    rw [show m - (j + 1) = m - 1 - j by omega, h3, e_add_pi]
    abel
  · have := hmono (m - 1 - j) (m - 1 - i) (by omega) (by omega)
    linarith
  · have h4 := hturn (m - 1) (by omega)
    have h5 := hmono 0 (m - 1 - j) (Nat.zero_le _) (by omega)
    rw [Nat.sub_zero]
    linarith
  · have h6 := hd (m - 1 - j) (by omega)
    have h7 : t (m - 1 - j) + π = t (m - 1 - j) + 3 * (π / 3) := by ring
    rw [h7]
    have h8 : tiltDist (t (m - 1 - j) + 3 * (π / 3)) θ = tiltDist (t (m - 1 - j)) θ := by
      rw [tiltDist, tiltDist, show t (m - 1 - j) + 3 * (π / 3) - θ = (t (m - 1 - j) - θ) + (3 : ℤ) • (π / 3) by
        rw [zsmul_eq_mul]; push_cast; ring, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    rwa [h8]

end

end E99Hoop
