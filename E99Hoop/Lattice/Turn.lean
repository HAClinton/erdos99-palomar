module

public import E99Hoop.Lattice.Symbol

@[expose] public section

/-!
# One lattice on a clean disk: turning a lattice (Lean push HD2, helper hc)

- `inner_av_dv`, `phase_node`: the phase of the `i`-th wave of a turned lattice at the node `n` is that at the centre plus
  `n.1 ph ω (i - 0) + n.2 ph ω (i - 1)`.
- `exists_shift`: a lattice of given direction can be shifted so that its three waves have prescribed values at the centre
  (unit numbers with product 1).
- `turnLattice : TurnLattice`: a plane wave with small slope `l` is, up to `K l² hN n`, the wave of the lattice turned by
  `arcsin (l / 2π)` and shifted.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### The waves at the nodes -/

theorem inner_av_dv (θ θ' : ℝ) (i j : Fin 3) :
    inner ℝ (av θ' i) (dv θ j) = 2 / √3 * Real.cos (θ' - θ + 2 * π * (i.val : ℝ) / 3 - 2 * π * (j.val : ℝ) / 3) := by
  rw [av, dv, dv, real_inner_smul_left, inner_e_e]
  congr 2
  ring

/-- The phase along one step depends on `i - j` only. -/
theorem phase_step (θ ω : ℝ) (i j : Fin 3) :
    2 * π * (inner ℝ (av (θ + ω) i) (dv θ j) - inner ℝ (av θ i) (dv θ j)) = ph ω (i - j) := by
  have key : ∀ x : ℝ, Real.cos (x + 2 * π * (i.val : ℝ) / 3 - 2 * π * (j.val : ℝ) / 3) = Real.cos (x + 2 * π * ((i - j).val : ℝ) / 3) := by
    intro x
    have h : ∀ a b : Fin 3, (a.val : ℤ) - b.val = (a - b).val ∨ (a.val : ℤ) - b.val + 3 = (a - b).val := by decide
    rcases h i j with h1 | h1
    · have h2 : (i.val : ℝ) - j.val = (i - j).val := by exact_mod_cast h1
      rw [← h2]
      congr 1
      ring
    · have h2 : (i.val : ℝ) - j.val + 3 = (i - j).val := by exact_mod_cast h1
      rw [← h2, ← Real.cos_add_two_pi]
      congr 1
      ring
  have k0 := key 0
  rw [zero_add, zero_add] at k0
  rw [inner_av_dv, inner_av_dv, sub_self, zero_add, add_sub_cancel_left, key ω, k0, ph]
  ring

theorem rel_node (θ ω : ℝ) (o o' x : ℝ²) (i : Fin 3) (n : G) :
    rel θ o (θ + ω) o' i (nd θ x n) =
      rel θ o (θ + ω) o' i x * Complex.exp (Complex.I * ((n.1 * ph ω (i - 0) + n.2 * ph ω (i - 1) : ℝ) : ℂ)) := by
  rw [rel, rel, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 3
  rw [← phase_step θ ω i 0, ← phase_step θ ω i 1, nd]
  rw [show x + ((n.1 : ℝ) • dv θ 0 + (n.2 : ℝ) • dv θ 1) - o' = (x - o') + ((n.1 : ℝ) • dv θ 0 + (n.2 : ℝ) • dv θ 1) by abel,
    show x + ((n.1 : ℝ) • dv θ 0 + (n.2 : ℝ) • dv θ 1) - o = (x - o) + ((n.1 : ℝ) • dv θ 0 + (n.2 : ℝ) • dv θ 1) by abel]
  simp only [inner_add_right, real_inner_smul_right]
  ring

/- ### Prescribed values at the centre -/

theorem dv_sum (θ : ℝ) : dv θ 0 + dv θ 1 + dv θ 2 = 0 := by
  have h1 : ∀ x : ℝ, Real.cos x + Real.cos (x + 2 * π * (1 : ℝ) / 3) + Real.cos (x + 2 * π * (2 : ℝ) / 3) = 0 := by
    intro x
    rw [Real.cos_add, Real.cos_add, cos_third, sin_third, cos_two_third, sin_two_third]
    ring
  have h2 : ∀ x : ℝ, Real.sin x + Real.sin (x + 2 * π * (1 : ℝ) / 3) + Real.sin (x + 2 * π * (2 : ℝ) / 3) = 0 := by
    intro x
    rw [Real.sin_add, Real.sin_add, cos_third, sin_third, cos_two_third, sin_two_third]
    ring
  apply ext2
  · have := h1 (θ + π / 2)
    simpa [dv] using this
  · have := h2 (θ + π / 2)
    simpa [dv] using this

theorem av_sum (θ : ℝ) : av θ 0 + av θ 1 + av θ 2 = 0 := by
  rw [av, av, av, ← smul_add, ← smul_add, dv_sum, smul_zero]

theorem rel_prod (θ : ℝ) (o : ℝ²) (θ' : ℝ) (o' z : ℝ²) : rel θ o θ' o' 0 z * rel θ o θ' o' 1 z * rel θ o θ' o' 2 z = 1 := by
  have h : ∀ (α : ℝ) (v : ℝ²), inner ℝ (av α 0) v + inner ℝ (av α 1) v + inner ℝ (av α 2) v = 0 := by
    intro α v
    rw [← inner_add_left, ← inner_add_left, av_sum, inner_zero_left]
  rw [rel, rel, rel, ← Complex.exp_add, ← Complex.exp_add, ← mul_add, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_add]
  rw [show 2 * π * (inner ℝ (av θ' 0) (z - o') - inner ℝ (av θ 0) (z - o)) + 2 * π * (inner ℝ (av θ' 1) (z - o') - inner ℝ (av θ 1) (z - o)) +
      2 * π * (inner ℝ (av θ' 2) (z - o') - inner ℝ (av θ 2) (z - o)) = 0 by
    linear_combination 2 * π * h θ' (z - o') - 2 * π * h θ (z - o)]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- Two scalar products with the first two dual vectors can be prescribed. -/
theorem exists_inner_av (θ s t : ℝ) : ∃ w : ℝ², inner ℝ (av θ 0) w = s ∧ inner ℝ (av θ 1) w = t := by
  have h00 : inner ℝ (av θ 0) (dv θ 0) = 2 / √3 := by
    rw [inner_av_dv]
    simp
  have h11 : inner ℝ (av θ 1) (dv θ 1) = 2 / √3 := by
    rw [inner_av_dv]
    simp
  have h01 : inner ℝ (av θ 0) (dv θ 1) = 2 / √3 * -(1 / 2) := by
    rw [inner_av_dv, ← cos_third, ← Real.cos_neg]
    congr 2
    simp
  have h10 : inner ℝ (av θ 1) (dv θ 0) = 2 / √3 * -(1 / 2) := by
    rw [inner_av_dv, ← cos_third]
    congr 2
    simp
  have h3 := sqrt3_pos
  refine ⟨(√3 / 2 * (4 / 3) * (s + t / 2)) • dv θ 0 + (√3 / 2 * (4 / 3) * (t + s / 2)) • dv θ 1, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h00, h01]
    field_simp
    ring
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h10, h11]
    field_simp
    ring

theorem exists_arg {c : ℂ} (hc : ‖c‖ = 1) : ∃ t : ℝ, c = Complex.exp (Complex.I * (t : ℂ)) := by
  refine ⟨Complex.arg c, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul] at h
  rw [mul_comm, h]

/-- The origin of the turned lattice can be chosen so that its waves at `x` are `c 0`, `c 1`, `c 2`. -/
theorem exists_shift (θ θ' : ℝ) (o x : ℝ²) (c : Fin 3 → ℂ) (hc : ∀ i, ‖c i‖ = 1) (hp : c 0 * c 1 * c 2 = 1) :
    ∃ o' : ℝ², ∀ i, rel θ o θ' o' i x = c i := by
  obtain ⟨t0, h0⟩ := exists_arg (hc 0)
  obtain ⟨t1, h1⟩ := exists_arg (hc 1)
  obtain ⟨w, w0, w1⟩ := exists_inner_av θ' (t0 / (2 * π) + inner ℝ (av θ 0) (x - o)) (t1 / (2 * π) + inner ℝ (av θ 1) (x - o))
  have hpi := Real.pi_pos.ne'
  have r0 : rel θ o θ' (x - w) 0 x = c 0 := by
    rw [rel, sub_sub_cancel, w0, h0, add_sub_cancel_right]
    congr 3
    field_simp
  have r1 : rel θ o θ' (x - w) 1 x = c 1 := by
    rw [rel, sub_sub_cancel, w1, h1, add_sub_cancel_right]
    congr 3
    field_simp
  have r2 : rel θ o θ' (x - w) 2 x = c 2 := by
    have h := rel_prod θ o θ' (x - w) x
    rw [r0, r1, ← hp] at h
    refine mul_left_cancel₀ (mul_ne_zero ?_ ?_) h
    · rw [h0]; exact Complex.exp_ne_zero _
    · rw [h1]; exact Complex.exp_ne_zero _
  refine ⟨x - w, fun i => ?_⟩
  fin_cases i
  · exact r0
  · exact r1
  · exact r2

/- ### The turn -/

/-- The phases of the turned lattice at a node are those of the plane wave up to `4 q hN n`, `q = (2π/√3)(1 - cos ω)`. -/
theorem phase_sub_le {ω l : ℝ} (hω : 2 * π * Real.sin ω = l) (n : G) (i : Fin 3) :
    |(n.1 * ph ω (i - 0) + n.2 * ph ω (i - 1)) - l * ell i n| ≤ 4 * (2 * π * √3 / 3 * (1 - Real.cos ω)) * hN n := by
  have hq0 : 0 ≤ 2 * π * √3 / 3 * (1 - Real.cos ω) :=
    mul_nonneg (by positivity) (by linarith [Real.cos_le_one ω])
  have p0 := ph_zero ω
  have p1 := ph_one ω
  have p2 := ph_two ω
  rw [hω] at p1 p2
  set q := 2 * π * √3 / 3 * (1 - Real.cos ω) with hq
  have hn : n ∈ HX (hN n) := mem_HX.2 le_rfl
  obtain ⟨a1, a2⟩ := HX_coord hn
  have hN0 : (0 : ℝ) ≤ hN n := by exact_mod_cast hN_nonneg n
  have b1 := mul_le_mul_of_nonneg_left (abs_le.1 a1).1 hq0
  have b2 := mul_le_mul_of_nonneg_left (abs_le.1 a1).2 hq0
  have b3 := mul_le_mul_of_nonneg_left (abs_le.1 a2).1 hq0
  have b4 := mul_le_mul_of_nonneg_left (abs_le.1 a2).2 hq0
  have b5 := mul_nonneg hq0 hN0
  fin_cases i
  · change |(n.1 * ph ω 0 + n.2 * ph ω 2) - l * (n.2 : ℤ)| ≤ _
    rw [p0, p2, abs_le]
    constructor <;> linarith
  · change |(n.1 * ph ω 1 + n.2 * ph ω 0) - l * ((-n.1 : ℤ) : ℝ)| ≤ _
    rw [p0, p1, abs_le]
    push_cast
    constructor <;> linarith
  · change |(n.1 * ph ω 2 + n.2 * ph ω 1) - l * ((n.1 - n.2 : ℤ) : ℝ)| ≤ _
    rw [p1, p2, abs_le]
    push_cast
    constructor <;> linarith

theorem turnLattice : TurnLattice := by
  refine ⟨4 * (2 * π * √3 / 3), by positivity, fun θ o x l c hl hc hp => ?_⟩
  have hpi := Real.pi_gt_three
  have hl' := abs_le.1 hl
  set ω := Real.arcsin (l / (2 * π)) with hωdef
  have hsin : Real.sin ω = l / (2 * π) := by
    refine Real.sin_arcsin ?_ ?_
    · rw [le_div_iff₀ Real.two_pi_pos]; linarith [hl'.1]
    · rw [div_le_iff₀ Real.two_pi_pos]; linarith [hl'.2]
  have hs : 2 * π * Real.sin ω = l := by
    rw [hsin]
    field_simp
  have hω : |ω| ≤ |l| := by
    have h1 : |ω| ≤ π / 2 := abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have h2 := Real.mul_abs_le_abs_sin h1
    have h3 : |l| = 2 * π * |Real.sin ω| := by rw [← hs, abs_mul, abs_of_pos Real.two_pi_pos]
    have h4 : 4 * |ω| = 2 * π * (2 / π * |ω|) := by field_simp; ring
    have h5 := mul_le_mul_of_nonneg_left h2 Real.two_pi_pos.le
    linarith [abs_nonneg ω]
  obtain ⟨o', ho'⟩ := exists_shift θ (θ + ω) o x c hc hp
  refine ⟨ω, o', hω, fun n i => ?_⟩
  have hN0 : (0 : ℝ) ≤ hN n := by exact_mod_cast hN_nonneg n
  have hcos : 1 - Real.cos ω ≤ l ^ 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ω)
    have h2 : ω ^ 2 ≤ l ^ 2 := sq_le_sq.2 hω
    linarith [sq_nonneg ω]
  rw [rel_node, ho', plane, ← mul_sub, norm_mul, hc, one_mul]
  refine (norm_cexp_sub_le _ _).trans ((phase_sub_le hs n i).trans ?_)
  have h3 : 0 ≤ 4 * (2 * π * √3 / 3) := by positivity
  calc 4 * (2 * π * √3 / 3 * (1 - Real.cos ω)) * hN n = 4 * (2 * π * √3 / 3) * (1 - Real.cos ω) * hN n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos h3) hN0

end

end E99Hoop.Lat
