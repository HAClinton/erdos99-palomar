module

public import E99Hoop.Wave.Pre
public import E99Hoop.Interfaces.Wave

@[expose] public section

/-!
# Any frame (CHAIN2 (3.5) and Proposition 3.3)

`turnPhi θ o Φ (p, q) = Φ(g⁻¹p, g⁻¹q)`, `g` the turn by `θ` followed by the shift by `o`; its vector is `rot θ P`.
* `PreWave.toWave`: with (C) for `Φ` this is a `Wave` for the frame `unitLattice θ o`, with the same constant;
* `Wave.turn_sixty`: a frame may be named by any of its row directions.
Only turns are used. The mirrors of (3.5) give no further vectors for the two tables, as `P_A` lies on a row and `P_R` across one.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/-- The inverse of "turn by `θ`, then shift by `o`". -/
def unturn (θ : ℝ) (o p : ℝ²) : ℝ² := rot (-θ) (p - o)

/-- `Φ` carried over to the frame `unitLattice θ o`. -/
def turnPhi (θ : ℝ) (o : ℝ²) (Φ : ℝ² → ℝ² → ℝ) (p q : ℝ²) : ℝ := Φ (unturn θ o p) (unturn θ o q)

theorem dist_unturn (θ : ℝ) (o p q : ℝ²) : dist (unturn θ o p) (unturn θ o q) = dist p q := by
  rw [unturn, unturn, dist_rot, dist_sub_right]

theorem unturn_add (θ : ℝ) (o p v : ℝ²) : unturn θ o (p + v) = unturn θ o p + rot (-θ) v := by
  rw [unturn, unturn, ← rot_add]
  congr 1
  abel

theorem unturn_add_e (θ : ℝ) (o p : ℝ²) (t : ℝ) : unturn θ o (p + e t) = unturn θ o p + e (t - θ) := by
  rw [unturn_add, rot_e, sub_eq_add_neg]

theorem unturn_sub (θ : ℝ) (o p q : ℝ²) : unturn θ o q - unturn θ o p = rot (-θ) (q - p) := by
  rw [unturn, unturn, ← rot_sub, sub_sub_sub_cancel_right]

theorem unturn_mem (θ : ℝ) (o : ℝ²) {p : ℝ²} (hp : p ∈ unitLattice θ o) : unturn θ o p ∈ unitLattice 0 0 := by
  have h1 : p - o ∈ unitLattice θ 0 := by
    rw [mem_unitLattice_iff_sub, sub_zero]
    exact mem_unitLattice_iff_sub.1 hp
  have h2 := rot_mem_unitLattice (-θ) h1
  have h3 : rot (-θ) (0 : ℝ²) = 0 := by simp [rot]
  rwa [h3, add_neg_cancel] at h2

theorem cross_rot (θ : ℝ) (v w : ℝ²) : cross (rot θ v) (rot θ w) = cross v w := by
  simp only [cross, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord]
  linear_combination (v 0 * w 1 - v 1 * w 0) * Real.sin_sq_add_cos_sq θ

theorem inner_J_rot_neg (θ : ℝ) (P v : ℝ²) : inner ℝ P (J (rot (-θ) v)) = inner ℝ (rot θ P) (J v) := by
  simp only [inner_eq, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg]
  ring

/-- (C) holds in every frame. -/
theorem CondC.turn {Φ : ℝ² → ℝ² → ℝ} (h : CondC Φ) (θ : ℝ) (o : ℝ²) : CondC (turnPhi θ o Φ) := by
  intro p q r ha hc
  have h1 := h (unturn θ o p) (unturn θ o q) (unturn θ o r) (ha.map _ (dist_unturn θ o)) (by
    unfold Ccw at hc ⊢
    rwa [unturn_sub, unturn_sub, cross_rot])
  rwa [ex_isometry _ (dist_unturn θ o)] at h1

/-- Two points of a turned lattice at distance 1 differ by one of its six unit vectors. -/
theorem exists_unit_step {θ : ℝ} {o p q : ℝ²} (hp : p ∈ unitLattice θ o) (hq : q ∈ unitLattice θ o) (h1 : dist p q = 1) :
    ∃ m : ℤ, q = p + e (θ + m * (π / 3)) := by
  have hn : ‖q - p‖ = 1 := by rwa [← dist_eq_norm, dist_comm]
  obtain ⟨m, -, hm⟩ := exists_e_of_mem_latVec (sub_mem_latVec hq hp) hn
  exact ⟨m, by rw [← sub_eq_iff_eq_add', hm]; simp⟩

/-- **Proposition 3.3:** a wave function with (C), carried over to the frame `unitLattice θ o`. -/
theorem PreWave.toWave {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} {C : ℝ} (h : PreWave Φ P C) (hC : CondC Φ) (θ : ℝ) (o : ℝ²) :
    Wave θ o (turnPhi θ o Φ) (rot θ P) C where
  odd p q := h.odd _ _
  bdd p q hpq := h.bdd _ _ (by rwa [dist_unturn])
  lip p q p' q' h1 h2 := by
    have := h.lip (unturn θ o p) (unturn θ o q) (unturn θ o p') (unturn θ o q') (by rwa [dist_unturn]) (by rwa [dist_unturn])
    rwa [dist_unturn, dist_unturn] at this
  cond := hC.turn θ o
  frame p hp q hq h1 := by
    rw [turnPhi, h.frame _ (unturn_mem θ o hp) _ (unturn_mem θ o hq) (by rwa [dist_unturn]), unturn_sub, inner_J_rot_neg]
  turned θ' o' hθ := by
    rw [← tiltDist_sub_zero] at hθ
    obtain ⟨f, hf, h1⟩ := h.turned (θ' - θ) hθ
    refine ⟨fun z => f (unturn θ o z), fun z => ?_, fun p hp q hq hd => ?_⟩
    · rw [← tiltDist_sub_zero]
      exact hf _
    · obtain ⟨m, rfl⟩ := exists_unit_step hp hq hd
      have h2 := h1 (unturn θ o p) m
      rwa [show θ' - θ + m * (π / 3) = θ' + m * (π / 3) - θ by ring, ← unturn_add_e] at h2
  chain z t m ζ hζ h1 h2 h3 h4 ψ := by
    refine h.chain (fun j => unturn θ o (z j)) (fun j => t j - θ) m ζ hζ (fun j hj => ?_) (fun i j hij hj => ?_) (fun j hj => ?_)
      (fun j hj => ?_) ψ
    · rw [h1 j hj, unturn_add_e]
    · exact sub_le_sub_right (h2 i j hij hj) θ
    · linarith [h3 j hj]
    · rw [tiltDist_sub_zero]
      exact h4 j hj

theorem tiltDist_add_int_right (α β : ℝ) (k : ℤ) : tiltDist α (β + k * (π / 3)) = tiltDist α β := by
  rw [tiltDist_comm, tiltDist_add_int_left, tiltDist_comm]

/-- A frame may be named by any of its six row directions. -/
theorem Wave.turn_sixty {θ : ℝ} {o : ℝ²} {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} {C : ℝ} (j : ℤ) (h : Wave (θ + j * (π / 3)) o Φ P C) :
    Wave θ o Φ P C where
  odd := h.odd
  bdd := h.bdd
  lip := h.lip
  cond := h.cond
  frame := by simpa only [unitLattice_add_int_mul] using h.frame
  turned := by simpa only [tiltDist_add_int_right] using h.turned
  chain := by simpa only [tiltDist_add_int_right] using h.chain

theorem Wave.mono {θ : ℝ} {o : ℝ²} {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} {C D : ℝ} (h : Wave θ o Φ P C) (hD : C ≤ D) : Wave θ o Φ P D where
  odd := h.odd
  bdd p q hpq := (h.bdd p q hpq).trans hD
  lip p q p' q' h1 h2 := (h.lip p q p' q' h1 h2).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  cond := h.cond
  frame := h.frame
  turned θ' o' hθ := by
    obtain ⟨f, hf, h1⟩ := h.turned θ' o' hθ
    exact ⟨f, fun z => (hf z).trans (div_le_div_of_nonneg_right hD hθ.le), h1⟩
  chain z t m ζ hζ h1 h2 h3 h4 ψ := (h.chain z t m ζ hζ h1 h2 h3 h4 ψ).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hζ.le) (by positivity))

end

end E99Hoop
