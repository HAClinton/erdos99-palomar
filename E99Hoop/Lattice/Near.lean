module

public import E99Hoop.Lattice.Statements
public import E99Hoop.Delaunay.Main

@[expose] public section

/-!
# One lattice on a clean disk: comparing lattices near a point (Lean push HD2, helper hb)

Two unit lattices that fit the same points near two neighbouring places agree there:
- `pair`: their directions agree modulo 60° up to `4(r + r')`, and a site of the one has a site of the other within `r + r'`.
- `site_near`: if the directions agree up to `s` and one pair of sites too, every site has a partner within `s(1 + distance)`.
- `fit_ext`, `fit_near`: a lattice near one that fits, fits (`Rig Y z ρ` gives the lattices round `z` needed at the edge of the disk).
- `bw_near`, `exists_site`: nearby lattices have nearby waves, and a point where the waves are nearly 1 is near a site.
- `rel_step`: along a step of the grid the relative wave is multiplied by `zt δ (i - j)`.
- `pick`: every lattice has a direction within 30° of a given one.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat.WB

noncomputable section

/- ### Waves on the line -/

/-- `exp(ix)`. -/
def cw (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem cw_add (x y : ℝ) : cw (x + y) = cw x * cw y := by
  rw [cw, cw, cw, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_cw (x : ℝ) : ‖cw x‖ = 1 := by
  rw [cw, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem cw_zero : cw 0 = 1 := by simp [cw]

theorem cw_int (m : ℤ) : cw (2 * π * m) = 1 := by
  rw [cw, Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩

theorem norm_cw_sub_sq (x y : ℝ) : ‖cw x - cw y‖ ^ 2 = 2 - 2 * Real.cos (x - y) := by
  have h : ∀ t : ℝ, cw t = ⟨Real.cos t, Real.sin t⟩ := by
    intro t
    apply Complex.ext
    · rw [cw, mul_comm, Complex.exp_ofReal_mul_I_re]
    · rw [cw, mul_comm, Complex.exp_ofReal_mul_I_im]
  rw [Complex.sq_norm, h, h, Complex.normSq_apply, Real.cos_sub]
  simp only [Complex.sub_re, Complex.sub_im]
  linear_combination Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq y

theorem two_sub_cos_le (x : ℝ) : 2 - 2 * Real.cos x ≤ x ^ 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem norm_cw_sub_le (x y : ℝ) : ‖cw x - cw y‖ ≤ |x - y| := by
  apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
  rw [norm_cw_sub_sq, sq_abs]
  exact two_sub_cos_le _

theorem cos_near {x s : ℝ} (hs : 0 ≤ s) (h : 2 - 2 * Real.cos x ≤ s ^ 2) : ∃ m : ℤ, |x - 2 * π * m| ≤ 2 * s := by
  have hp := Real.pi_pos
  refine ⟨round (x / (2 * π)), ?_⟩
  set m := round (x / (2 * π)) with hm
  have h1 : |x - 2 * π * m| ≤ π := by
    have h2 := abs_sub_round (x / (2 * π))
    have h3 : x - 2 * π * m = (x / (2 * π) - m) * (2 * π) := by field_simp
    rw [h3, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    nlinarith
  have h2 := Real.cos_le_one_sub_mul_cos_sq h1
  have h3 : Real.cos (x - 2 * π * m) = Real.cos x := by
    rw [show x - 2 * π * m = x - m * (2 * π) by ring, Real.cos_sub_int_mul_two_pi]
  rw [h3] at h2
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h4 : 2 / π ^ 2 * (x - 2 * π * m) ^ 2 * 2 ≤ s ^ 2 := by linarith
  have h5 : (x - 2 * π * m) ^ 2 * 4 ≤ s ^ 2 * π ^ 2 := by
    have : 2 / π ^ 2 * (x - 2 * π * m) ^ 2 * 2 * π ^ 2 = (x - 2 * π * m) ^ 2 * 4 := by field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  nlinarith [Real.pi_le_four, sq_nonneg s, mul_nonneg (sq_nonneg s) (show 0 ≤ 16 - π ^ 2 by nlinarith [Real.pi_le_four])]

theorem cw_near {x y s : ℝ} (h : ‖cw x - cw y‖ ≤ s) : ∃ m : ℤ, |x - y - 2 * π * m| ≤ 2 * s := by
  have h0 := (norm_nonneg _).trans h
  refine cos_near h0 ?_
  rw [← norm_cw_sub_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/- ### Directions -/

theorem norm_e_sub_sq (α β : ℝ) : ‖e α - e β‖ ^ 2 = 2 - 2 * Real.cos (α - β) := by
  rw [norm_sq_eq, Real.cos_sub]
  simp only [PiLp.sub_apply, e_zero_coord, e_one_coord]
  linear_combination Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq β

theorem norm_e_sub_le (α β : ℝ) : ‖e α - e β‖ ≤ |α - β| := by
  apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
  rw [norm_e_sub_sq, sq_abs]
  exact two_sub_cos_le _

theorem e_near {α β s : ℝ} (h : ‖e α - e β‖ ≤ s) : ∃ m : ℤ, |α - β - 2 * π * m| ≤ 2 * s := by
  have h0 := (norm_nonneg _).trans h
  refine cos_near h0 ?_
  rw [← norm_e_sub_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem norm_rot_sub_le (ω : ℝ) (v : ℝ²) : ‖rot ω v - v‖ ≤ |ω| * ‖v‖ := by
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  rw [mul_pow, sq_abs]
  have h : ‖rot ω v - v‖ ^ 2 = (2 - 2 * Real.cos ω) * ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp only [rot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq ω
  rw [h]
  exact mul_le_mul_of_nonneg_right (two_sub_cos_le ω) (sq_nonneg _)

/-- Every lattice has a direction within 30° of `θ`. -/
theorem pick (θ θ₁ : ℝ) (o : ℝ²) : ∃ δ : ℝ, |δ| ≤ π / 6 ∧ unitLattice (θ + δ) o = unitLattice θ₁ o := by
  have hp := Real.pi_pos
  set m := round ((θ₁ - θ) / (π / 3)) with hm
  refine ⟨θ₁ - θ - m * (π / 3), ?_, ?_⟩
  · have h2 := abs_sub_round ((θ₁ - θ) / (π / 3))
    rw [← hm] at h2
    have h3 : θ₁ - θ - m * (π / 3) = ((θ₁ - θ) / (π / 3) - m) * (π / 3) := by field_simp
    rw [h3, abs_mul, abs_of_pos (show (0 : ℝ) < π / 3 by positivity)]
    nlinarith
  · rw [← unitLattice_add_int_mul θ₁ o (-m)]
    congr 1
    push_cast
    ring

/- ### Lattices that fit the same points -/

/-- Partners of sites when the directions agree up to `s`. -/
theorem site_near {θ θ' s : ℝ} {o o' p p' q : ℝ²} (h : |θ' - θ| ≤ s) (hp : p ∈ unitLattice θ o) (hp' : p' ∈ unitLattice θ' o')
    (hpp : dist p p' ≤ s) (hq : q ∈ unitLattice θ o) : ∃ q' ∈ unitLattice θ' o', dist q q' ≤ s * (1 + dist q p) := by
  obtain ⟨a, b, hab⟩ := sub_mem_latVec hq hp
  have h1 : rot (θ' - θ) (q - p) ∈ latVec θ' := by
    refine ⟨a, b, ?_⟩
    rw [hab, rot_add, rot_smul, rot_smul, rot_e, rot_e]
    congr 3 <;> ring_nf
  refine ⟨p' + rot (θ' - θ) (q - p), add_mem_unitLattice hp' h1, ?_⟩
  have h2 : q - (p' + rot (θ' - θ) (q - p)) = (p - p') - (rot (θ' - θ) (q - p) - (q - p)) := by abel
  rw [dist_eq_norm, h2]
  refine (norm_sub_le _ _).trans ?_
  have h3 := norm_rot_sub_le (θ' - θ) (q - p)
  rw [← dist_eq_norm q p] at h3
  rw [← dist_eq_norm p p']
  have h4 := mul_le_mul_of_nonneg_right h (dist_nonneg (x := q) (y := p))
  linarith

/-- **Two lattices that fit `Y` near `z` and near `z'`**, `|z - z'| ≤ 1`. -/
theorem pair {Y : Set ℝ²} {z z' y o o' : ℝ²} {θ θ' r r' : ℝ} (h : LocFit Y z θ o r) (h' : LocFit Y z' θ' o' r') (hz : dist z z' ≤ 1)
    (hy : y ∈ Y) (hyz : dist y z ≤ 1) (hr : 0 ≤ r) (hr' : 0 ≤ r') (hs : r + r' ≤ 1 / 10) :
    (∃ k : ℤ, |θ' - θ - k * (π / 3)| ≤ 4 * (r + r')) ∧ ∃ p ∈ unitLattice θ o, ∃ p' ∈ unitLattice θ' o', dist p z ≤ 2 ∧ dist p p' ≤ r + r' := by
  obtain ⟨p, hp, hyp⟩ := h.1 y hy (by linarith)
  obtain ⟨p', hp', hyp'⟩ := h'.1 y hy (by linarith [dist_triangle y z z'])
  have hpz : dist p z ≤ 2 := by linarith [dist_triangle p y z, dist_comm p y]
  have hpp : dist p p' ≤ r + r' := by linarith [dist_triangle p y p', dist_comm p y]
  have hq : p + e θ ∈ unitLattice θ o := add_mem_unitLattice hp ⟨1, 0, by simp⟩
  have hqp : dist (p + e θ) p = 1 := by rw [dist_eq_norm, add_sub_cancel_left, norm_e]
  have hqz : dist (p + e θ) z ≤ 3 := by linarith [dist_triangle (p + e θ) p z]
  obtain ⟨y₂, hy₂, hqy⟩ := h.2 _ hq (by linarith)
  obtain ⟨q', hq', hyq⟩ := h'.1 y₂ hy₂ (by linarith [dist_triangle y₂ (p + e θ) z, dist_triangle y₂ z z', dist_comm y₂ (p + e θ)])
  have hv := sub_mem_latVec hq' hp'
  have hve : ‖(q' - p') - e θ‖ ≤ 2 * (r + r') := by
    have e1 : (q' - p') - e θ = (q' - (p + e θ)) + (p - p') := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith [dist_triangle q' y₂ (p + e θ), dist_comm q' y₂, dist_comm y₂ (p + e θ)]
  have hn : ‖q' - p'‖ = 1 := by
    have h1 := abs_norm_sub_norm_le (q' - p') (e θ)
    rw [norm_e] at h1
    have h2 := abs_le.1 (h1.trans hve)
    obtain ⟨a, b, hab⟩ := hv
    have h3 := norm_sq_lat θ' a b
    rw [← hab] at h3
    have h4 : ‖q' - p'‖ ^ 2 < 2 := by nlinarith [norm_nonneg (q' - p')]
    have h5 : 0 < ‖q' - p'‖ ^ 2 := by
      have : 0 < ‖q' - p'‖ := by linarith
      positivity
    rw [h3] at h4 h5
    have h6 : a ^ 2 + a * b + b ^ 2 < 2 := by exact_mod_cast h4
    have h7 : 0 < a ^ 2 + a * b + b ^ 2 := by exact_mod_cast h5
    have h8 : a ^ 2 + a * b + b ^ 2 = 1 := by omega
    have h9 : ‖q' - p'‖ ^ 2 = 1 := by rw [h3]; exact_mod_cast h8
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h9
  obtain ⟨k, -, hk⟩ := exists_e_of_mem_latVec hv hn
  rw [hk] at hve
  obtain ⟨m, hm⟩ := e_near hve
  refine ⟨⟨6 * m - k, ?_⟩, p, hp, p', hp', hpz, hpp⟩
  rw [show θ' - θ - ((6 * m - k : ℤ) : ℝ) * (π / 3) = θ' + k * (π / 3) - θ - 2 * π * m by push_cast; ring]
  linarith

/-- Near `z` every point is within 1 of `Y`, and round every place within 1 of `z` some lattice fits up to `ρ`. -/
def Rig (Y : Set ℝ²) (z : ℝ²) (ρ : ℝ) : Prop :=
  (∀ w, dist w z ≤ 5 → ∃ y ∈ Y, dist y w ≤ 1) ∧ ∀ w, dist w z ≤ 1 → ∃ θ o, LocFit Y w θ o ρ

/-- A lattice that fits within 5 of `z` fits a little further out. -/
theorem fit_ext {Y : Set ℝ²} {z o p : ℝ²} {θ ρ : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 1000) (h : LocFit Y z θ o ρ)
    (hp : p ∈ unitLattice θ o) (hd : dist p z ≤ 11 / 2) : ∃ y ∈ Y, dist p y ≤ 70 * ρ := by
  set w : ℝ² := z + (1 / 6 : ℝ) • (p - z) with hw
  have hwz : dist w z ≤ 1 := by
    rw [hw, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hpw : dist p w ≤ 23 / 5 := by
    rw [dist_eq_norm, show p - w = (5 / 6 : ℝ) • (p - z) by rw [hw]; module, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by norm_num)]
    linarith
  obtain ⟨θ₂, o₂, h₂⟩ := hR.2 w hwz
  obtain ⟨y, hy, hyz⟩ := hR.1 z (by rw [dist_self]; norm_num)
  obtain ⟨⟨k, hk⟩, q, hq, q', hq', hqz, hqq⟩ := pair h h₂ (by rw [dist_comm]; exact hwz) hy hyz h0 h0 (by linarith)
  rw [← unitLattice_add_int_mul θ₂ o₂ (-k)] at hq'
  obtain ⟨p₂, hp₂, hpp⟩ := site_near (s := 8 * ρ) (by
    rw [show θ₂ + ((-k : ℤ) : ℝ) * (π / 3) - θ = θ₂ - θ - k * (π / 3) by push_cast; ring]
    linarith) hq hq' (by linarith) hp
  rw [unitLattice_add_int_mul] at hp₂
  have hpq : dist p q ≤ 15 / 2 := by linarith [dist_triangle p z q, dist_comm q z]
  have h3 : dist p p₂ ≤ 68 * ρ := by nlinarith
  obtain ⟨y₂, hy₂, h4⟩ := h₂.2 p₂ hp₂ (by linarith [dist_triangle p₂ p w, dist_comm p p₂])
  exact ⟨y₂, hy₂, by linarith [dist_triangle p p₂ y₂]⟩

/-- **A lattice near one that fits, fits.** -/
theorem fit_near {Y : Set ℝ²} {z o o' p p' : ℝ²} {θ θ' ρ s : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 1000) (h : LocFit Y z θ o ρ)
    (hs : s ≤ 1 / 100) (hθ : |θ' - θ| ≤ s) (hp : p ∈ unitLattice θ o) (hp' : p' ∈ unitLattice θ' o') (hpz : dist p z ≤ 2)
    (hpp : dist p p' ≤ s) : LocFit Y z θ' o' (70 * ρ + 10 * s) := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hθ
  constructor
  · intro y hy hyz
    obtain ⟨q, hq, hyq⟩ := h.1 y hy hyz
    obtain ⟨q', hq', hqq⟩ := site_near hθ hp hp' hpp hq
    refine ⟨q', hq', ?_⟩
    have h2 : dist q p ≤ 8 := by linarith [dist_triangle q y p, dist_triangle y z p, dist_comm q y, dist_comm p z]
    have h3 := dist_triangle y q q'
    nlinarith
  · intro q' hq' hqz
    obtain ⟨q, hq, hqq⟩ := site_near (s := s) (by rw [abs_sub_comm]; exact hθ) hp' hp (by rw [dist_comm]; exact hpp) hq'
    have h2 : dist q' p' ≤ 8 := by linarith [dist_triangle q' z p', dist_triangle z p p', dist_comm p z]
    have h4 : dist q' q ≤ 9 * s := by nlinarith
    obtain ⟨y, hy, hqy⟩ := fit_ext hR h0 h1 h hq (by linarith [dist_triangle q q' z, dist_comm q q'])
    exact ⟨y, hy, by linarith [dist_triangle q' q y]⟩

/- ### Dual vectors and waves -/

theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem two_div_sqrt3 : (2 / √3 : ℝ) = 2 * √3 / 3 := by
  have h : √3 ≠ 0 := by positivity
  field_simp
  rw [sq, sqrt3_sq]

theorem two_div_sqrt3_le : (2 / √3 : ℝ) ≤ 6 / 5 := by
  rw [two_div_sqrt3]
  have : √3 ≤ 9 / 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith

theorem dv0 (θ : ℝ) : dv θ 0 = J (e θ) := by
  rw [dv, J_e]
  congr 1
  simp

theorem dv1 (θ : ℝ) : dv θ 1 = -((1 / 2 : ℝ) • J (e θ)) - (√3 / 2) • e θ := by
  rw [dv, show θ + π / 2 + 2 * π * (((1 : Fin 3).val : ℕ) : ℝ) / 3 = (θ + π / 6) + π by simp; ring, e_add_pi]
  apply ext2
  · simp [Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  · simp [Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring

theorem dv2 (θ : ℝ) : dv θ 2 = -((1 / 2 : ℝ) • J (e θ)) + (√3 / 2) • e θ := by
  rw [dv, show θ + π / 2 + 2 * π * (((2 : Fin 3).val : ℕ) : ℝ) / 3 = (θ - π / 6) + 2 * π by simp; ring, e_add_two_pi]
  apply ext2
  · simp [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  · simp [Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring

theorem dv_sum (θ : ℝ) : dv θ 0 + dv θ 1 + dv θ 2 = 0 := by
  rw [dv0, dv1, dv2]
  module

theorem norm_dv (θ : ℝ) (i : Fin 3) : ‖dv θ i‖ = 1 := norm_e _

theorem norm_av_le (θ : ℝ) (i : Fin 3) : ‖av θ i‖ ≤ 6 / 5 := by
  rw [av, norm_smul, norm_dv, mul_one, Real.norm_of_nonneg (by positivity)]
  exact two_div_sqrt3_le

theorem norm_av_sub_le (θ θ' : ℝ) (i : Fin 3) : ‖av θ' i - av θ i‖ ≤ 6 / 5 * |θ' - θ| := by
  rw [av, av, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h : ‖dv θ' i - dv θ i‖ ≤ |θ' - θ| := by
    refine (norm_e_sub_le _ _).trans (le_of_eq ?_)
    congr 1
    ring
  exact mul_le_mul two_div_sqrt3_le h (norm_nonneg _) (by norm_num)

theorem e60 (θ : ℝ) : e (θ + π / 3) = (1 / 2 : ℝ) • e θ + (√3 / 2) • J (e θ) := by
  apply ext2
  · simp [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  · simp [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring

theorem inner_e_self (θ : ℝ) : inner ℝ (e θ) (e θ) = 1 := by rw [inner_e_e, sub_self, Real.cos_zero]
theorem inner_J_e_self (θ : ℝ) : inner ℝ (J (e θ)) (J (e θ)) = 1 := by rw [inner_J_J, inner_e_self]
theorem inner_J_e (θ : ℝ) : inner ℝ (J (e θ)) (e θ) = 0 := by rw [real_inner_comm, inner_J_self]

/-- The pairing of the dual vectors with a vector in lattice coordinates. -/
theorem inner_av (θ a b : ℝ) : inner ℝ (av θ 0) (a • e θ + b • e (θ + π / 3)) = b ∧
    inner ℝ (av θ 1) (a • e θ + b • e (θ + π / 3)) = -a - b ∧ inner ℝ (av θ 2) (a • e θ + b • e (θ + π / 3)) = a := by
  have h1 := inner_e_self θ
  have h2 := inner_J_e_self θ
  have h3 := inner_J_e θ
  have h4 := inner_J_self (e θ)
  have h5 := sqrt3_sq
  rw [av, av, av, dv0, dv1, dv2, e60, two_div_sqrt3]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_neg_left, h1, h2, h3, h4,
    RCLike.conj_to_real]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination b / 3 * h5
  · linear_combination (-a / 3 - b / 3) * h5
  · linear_combination (a / 3) * h5

theorem inner_av_int {θ : ℝ} {v : ℝ²} (hv : v ∈ latVec θ) (i : Fin 3) : ∃ m : ℤ, inner ℝ (av θ i) v = m := by
  obtain ⟨a, b, rfl⟩ := hv
  obtain ⟨h0, h1, h2⟩ := inner_av θ a b
  fin_cases i
  · exact ⟨b, h0⟩
  · exact ⟨-a - b, by push_cast; exact h1⟩
  · exact ⟨a, h2⟩

/-- Every vector has lattice coordinates. -/
theorem exists_coord (θ : ℝ) (v : ℝ²) : ∃ a b : ℝ, v = a • e θ + b • e (θ + π / 3) := by
  refine ⟨inner ℝ (e θ) v - inner ℝ (J (e θ)) v * (√3 / 3), inner ℝ (J (e θ)) v * (2 * √3 / 3), ?_⟩
  rw [e60]
  have h5 := sqrt3_sq
  have h6 := Real.sin_sq_add_cos_sq θ
  apply ext2
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    linear_combination (-(v 0)) * h6 - (-(Real.sin θ) * v 0 + Real.cos θ * v 1) * (-(Real.sin θ)) / 3 * h5
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    linear_combination (-(v 1)) * h6 - (-(Real.sin θ) * v 0 + Real.cos θ * v 1) * (Real.cos θ) / 3 * h5

/-- The wave `exp(2πi⟨a_i(θ), z - o⟩)` of a lattice. -/
def bw (θ : ℝ) (o : ℝ²) (i : Fin 3) (z : ℝ²) : ℂ := cw (2 * π * inner ℝ (av θ i) (z - o))

theorem norm_bw (θ : ℝ) (o : ℝ²) (i : Fin 3) (z : ℝ²) : ‖bw θ o i z‖ = 1 := norm_cw _

/-- Any site may serve as the origin of the wave. -/
theorem bw_site {θ : ℝ} {o p : ℝ²} (hp : p ∈ unitLattice θ o) (i : Fin 3) (z : ℝ²) : bw θ o i z = bw θ p i z := by
  obtain ⟨m, hm⟩ := inner_av_int (mem_unitLattice_iff_sub.1 hp) i
  rw [bw, bw, show z - o = (z - p) + (p - o) by abel, inner_add_right, hm, mul_add, cw_add, cw_int, mul_one]

theorem bw_shift (θ : ℝ) (o p : ℝ²) (i : Fin 3) (z : ℝ²) : bw θ o i z = bw θ p i z * bw θ o i p := by
  rw [bw, bw, bw, ← cw_add, ← mul_add, ← inner_add_right]
  congr 3
  abel

/-- Nearby lattices have nearby waves. -/
theorem bw_near {θ θ' s : ℝ} {o o' p p' : ℝ²} (h : |θ' - θ| ≤ s) (hp : p ∈ unitLattice θ o) (hp' : p' ∈ unitLattice θ' o')
    (hpp : dist p p' ≤ s) (i : Fin 3) (z : ℝ²) : ‖bw θ' o' i z - bw θ o i z‖ ≤ 8 * s * (1 + dist z p) := by
  rw [bw_site hp, bw_site hp', bw, bw]
  refine (norm_cw_sub_le _ _).trans ?_
  have h1 : 2 * π * inner ℝ (av θ' i) (z - p') - 2 * π * inner ℝ (av θ i) (z - p) =
      2 * π * (inner ℝ (av θ' i - av θ i) (z - p) + inner ℝ (av θ' i) (p - p')) := by
    rw [show z - p' = (z - p) + (p - p') by abel, inner_add_right, inner_sub_left]
    ring
  have h2 : |inner ℝ (av θ' i - av θ i) (z - p)| ≤ 6 / 5 * s * dist z p := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right ((norm_av_sub_le _ _ _).trans (by linarith)) (norm_nonneg _)
  have h3 : |inner ℝ (av θ' i) (p - p')| ≤ 6 / 5 * s := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul (norm_av_le _ _) hpp dist_nonneg (by norm_num)
  have h4 := abs_add_le (inner ℝ (av θ' i - av θ i) (z - p)) (inner ℝ (av θ' i) (p - p'))
  have hs0 : 0 ≤ s := (abs_nonneg _).trans h
  rw [h1, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
  have h5 : |inner ℝ (av θ' i - av θ i) (z - p) + inner ℝ (av θ' i) (p - p')| ≤ 6 / 5 * (s * (1 + dist z p)) := by linarith
  have h6 : 0 ≤ s * (1 + dist z p) := by positivity
  have h7 : 2 * π ≤ 32 / 5 := by linarith [Real.pi_lt_d2]
  calc 2 * π * _ ≤ 32 / 5 * (6 / 5 * (s * (1 + dist z p))) := mul_le_mul h7 h5 (abs_nonneg _) (by norm_num)
    _ ≤ 8 * s * (1 + dist z p) := by linarith

/-- A point at which two of the waves are nearly 1 is near a site. -/
theorem exists_site {θ s : ℝ} {o p : ℝ²} (h : ∀ i, ‖bw θ o i p - 1‖ ≤ s) : ∃ p' ∈ unitLattice θ o, dist p p' ≤ s := by
  have key : ∀ i, ∃ m : ℤ, |inner ℝ (av θ i) (p - o) - m| ≤ s / 3 := by
    intro i
    have h1 := h i
    rw [bw, ← cw_zero] at h1
    obtain ⟨m, hm⟩ := cw_near h1
    refine ⟨m, ?_⟩
    rw [sub_zero, ← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at hm
    have h2 := Real.pi_gt_three
    have h3 := abs_nonneg (inner ℝ (av θ i) (p - o) - m)
    nlinarith
  obtain ⟨a, b, hab⟩ := exists_coord θ (p - o)
  obtain ⟨h0, h1, -⟩ := inner_av θ a b
  obtain ⟨m0, hm0⟩ := key 0
  obtain ⟨m1, hm1⟩ := key 1
  rw [hab, h0] at hm0
  rw [hab, h1] at hm1
  refine ⟨o + (((-m0 - m1 : ℤ) : ℝ) • e θ + ((m0 : ℤ) : ℝ) • e (θ + π / 3)), ⟨_, _, rfl⟩, ?_⟩
  have e1 : p - (o + (((-m0 - m1 : ℤ) : ℝ) • e θ + ((m0 : ℤ) : ℝ) • e (θ + π / 3))) =
      (a + m0 + m1) • e θ + (b - m0) • e (θ + π / 3) := by
    rw [← sub_sub, hab]
    push_cast
    module
  rw [dist_eq_norm, e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_e, norm_e, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |a + m0 + m1| ≤ 2 * (s / 3) := by
    rw [show a + m0 + m1 = -((-a - b - m1) + (b - m0)) by ring, abs_neg]
    exact (abs_add_le _ _).trans (by linarith)
  linarith

/- ### Relative waves on the grid -/

theorem rel_eq (θ : ℝ) (o : ℝ²) (θ' : ℝ) (o' : ℝ²) (i : Fin 3) (z : ℝ²) :
    rel θ o θ' o' i z = bw θ' o' i z * cw (-(2 * π * inner ℝ (av θ i) (z - o))) := by
  rw [bw, ← cw_add, rel, cw]
  congr 4
  ring

theorem norm_rel (θ : ℝ) (o : ℝ²) (θ' : ℝ) (o' : ℝ²) (i : Fin 3) (z : ℝ²) : ‖rel θ o θ' o' i z‖ = 1 := by
  rw [rel_eq, norm_mul, norm_bw, norm_cw, mul_one]

theorem norm_rel_sub (θ : ℝ) (o : ℝ²) (θ₁ : ℝ) (o₁ : ℝ²) (θ₂ : ℝ) (o₂ : ℝ²) (i : Fin 3) (z : ℝ²) :
    ‖rel θ o θ₁ o₁ i z - rel θ o θ₂ o₂ i z‖ = ‖bw θ₁ o₁ i z - bw θ₂ o₂ i z‖ := by
  rw [rel_eq, rel_eq, ← sub_mul, norm_mul, norm_cw, mul_one]

theorem rel_self (θ : ℝ) (o : ℝ²) (i : Fin 3) (z : ℝ²) : rel θ o θ o i z = 1 := by
  rw [rel, sub_self, mul_zero]
  simp

theorem av_sum (θ : ℝ) (v : ℝ²) : inner ℝ (av θ 0) v + inner ℝ (av θ 1) v + inner ℝ (av θ 2) v = 0 := by
  rw [← inner_add_left, ← inner_add_left, av, av, av, ← smul_add, ← smul_add, dv_sum, smul_zero, inner_zero_left]

theorem rel_prod (θ : ℝ) (o : ℝ²) (θ' : ℝ) (o' z : ℝ²) : rel θ o θ' o' 0 z * rel θ o θ' o' 1 z * rel θ o θ' o' 2 z = 1 := by
  have h : ∀ i, rel θ o θ' o' i z = cw (2 * π * (inner ℝ (av θ' i) (z - o') - inner ℝ (av θ i) (z - o))) := fun _ => rfl
  rw [h, h, h, ← cw_add, ← cw_add, ← cw_zero]
  congr 1
  linear_combination 2 * π * av_sum θ' (z - o') - 2 * π * av_sum θ (z - o)

theorem nd_add (θ : ℝ) (x : ℝ²) (n : G) (j : Fin 3) : nd θ x (n + E j) = nd θ x n + dv θ j := by
  have h : dv θ 2 = -dv θ 0 - dv θ 1 := by
    rw [← sub_eq_zero, ← dv_sum θ]
    abel
  fin_cases j
  · simp only [nd, Fin.zero_eta, E_zero, Prod.fst_add, Prod.snd_add]
    push_cast
    module
  · simp only [nd, Fin.mk_one, E_one, Prod.fst_add, Prod.snd_add]
    push_cast
    module
  · simp only [nd, Fin.reduceFinMk, E_two, Prod.fst_add, Prod.snd_add, h]
    push_cast
    module

theorem ph_eq (θ δ : ℝ) (i j : Fin 3) : ph δ (i - j) = 2 * π * (inner ℝ (av (θ + δ) i) (dv θ j) - inner ℝ (av θ i) (dv θ j)) := by
  have h : ∀ β : ℝ, inner ℝ (av (θ + β) i) (dv θ j) = 2 / √3 * Real.cos (β + 2 * π * (((i - j : Fin 3).val : ℕ) : ℝ) / 3) := by
    intro β
    rw [av, real_inner_smul_left, dv, dv, inner_e_e]
    congr 1
    have hc : ∀ i j : Fin 3, (i.val : ℤ) - j.val = ((i - j : Fin 3).val : ℤ) ∨ (i.val : ℤ) - j.val = ((i - j : Fin 3).val : ℤ) - 3 := by decide
    rcases hc i j with hij | hij
    · have h1 : (i.val : ℝ) - j.val = ((i - j : Fin 3).val : ℝ) := by exact_mod_cast hij
      rw [← h1]
      congr 1
      ring
    · have h1 : (i.val : ℝ) - j.val = ((i - j : Fin 3).val : ℝ) - 3 := by exact_mod_cast hij
      rw [← Real.cos_add_two_pi]
      congr 1
      linear_combination 2 * π / 3 * h1
  have h0 := h 0
  rw [add_zero, zero_add] at h0
  rw [h, h0, ph]
  ring

/-- Along a step of the grid the relative wave is multiplied by `zt`. -/
theorem rel_step (θ : ℝ) (o x : ℝ²) (δ : ℝ) (o' : ℝ²) (i j : Fin 3) (n : G) :
    rel θ o (θ + δ) o' i (nd θ x (n + E j)) = zt δ (i - j) * rel θ o (θ + δ) o' i (nd θ x n) := by
  have h : ∀ z, rel θ o (θ + δ) o' i z = cw (2 * π * (inner ℝ (av (θ + δ) i) (z - o') - inner ℝ (av θ i) (z - o))) := fun _ => rfl
  have h' : zt δ (i - j) = cw (ph δ (i - j)) := rfl
  rw [h, h, h', ← cw_add, nd_add, ph_eq θ, show nd θ x n + dv θ j - o' = (nd θ x n - o') + dv θ j by abel,
    show nd θ x n + dv θ j - o = (nd θ x n - o) + dv θ j by abel, inner_add_right, inner_add_right]
  congr 1
  ring

theorem dist_nd_step (θ : ℝ) (x : ℝ²) (n : G) (j : Fin 3) : dist (nd θ x (n + E j)) (nd θ x n) = 1 := by
  rw [nd_add, dist_eq_norm, add_sub_cancel_left, norm_dv]

/-- The nodes of `HX D` lie within `3D/5` of the centre. -/
theorem dist_nd_le {θ D : ℝ} (x : ℝ²) {n : G} (hn : n ∈ HX D) (hD : 0 ≤ D) : dist (nd θ x n) x ≤ 3 / 5 * D := by
  obtain ⟨h1, h2, h3⟩ := mem_HX_iff.1 hn
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  have h4 : dist (nd θ x n) x ^ 2 = (n.1 : ℝ) ^ 2 - n.1 * n.2 + (n.2 : ℝ) ^ 2 := by
    rw [nd, dist_eq_norm, add_sub_cancel_left, dv0, dv1, norm_sq_eq]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    linear_combination ((n.1 : ℝ) ^ 2 - n.1 * n.2 + (n.2 : ℝ) ^ 2 / 4 + (n.2 : ℝ) ^ 2 / 4 * (√3 * √3)) * Real.sin_sq_add_cos_sq θ +
      (n.2 : ℝ) ^ 2 / 4 * sqrt3_sq
  rw [h4]
  have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have a2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  have a3 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
  have a4 : 3 * ((n.1 : ℝ) ^ 2 - n.1 * n.2 + (n.2 : ℝ) ^ 2) ≤ D ^ 2 := by
    rcases le_total 0 ((2 * (n.1 : ℝ) - n.2) * (2 * n.2 - n.1)) with h | h
    · nlinarith
    · rcases le_total ((2 * (n.1 : ℝ) - n.2) ^ 2) ((2 * (n.2 : ℝ) - n.1) ^ 2) with h' | h'
      · nlinarith [sq_nonneg ((n.1 : ℝ) + n.2), abs_nonneg D]
      · nlinarith [sq_nonneg ((n.1 : ℝ) + n.2)]
  nlinarith [sq_nonneg D]

end

end E99Hoop.Lat.WB
