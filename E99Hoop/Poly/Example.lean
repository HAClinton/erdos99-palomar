module

public import E99Hoop.Poly.Polar

@[expose] public section

/-!
# The polygon of a bare hoop: a real instance (Lean push HPOLY)

Non-vacuity. The corners of the regular polygon with an odd number `k ≥ 3` of unit sides form a bare hoop (`hoop_reg`). Its smallest disk is
small (`smallDisk_reg`), and for `k = 2001` the diameter is over 400, so every hypothesis of N1 to N5 holds at once (`exists_instance`).
No optimality is claimed: these sets are not optima.
-/

open scoped EuclideanGeometry
open scoped Classical
open Real Set

namespace E99Hoop

theorem norm_e_sub_e (x y : ℝ) : ‖e x - e y‖ = 2 * |Real.sin ((x - y) / 2)| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, norm_e, norm_e, inner_e_e, mul_pow, sq_abs, Real.sin_sq_eq_half_sub]
  rw [show 2 * ((x - y) / 2) = x - y by ring]
  ring

theorem cross_chords (x u w : ℝ) :
    cross (e (x + 2 * w) - e x) (e (x + 2 * u) - e x) = 4 * Real.sin w * Real.sin u * Real.sin (u - w) := by
  have h1 : cross (e (x + 2 * w) - e x) (e (x + 2 * u) - e x) =
      cross (e (x + 2 * w)) (e (x + 2 * u)) - cross (e (x + 2 * w)) (e x) - cross (e x) (e (x + 2 * u)) + cross (e x) (e x) := by
    simp only [cross, PiLp.sub_apply]
    ring
  rw [h1, cross_e_e, cross_e_e, cross_e_e, cross_self, show x + 2 * u - (x + 2 * w) = 2 * (u - w) by ring,
    show x - (x + 2 * w) = -(2 * w) by ring, show x + 2 * u - x = 2 * u by ring, Real.sin_neg, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_two_mul, Real.sin_sub, Real.cos_sub]
  linear_combination (2 * Real.sin u * Real.cos u) * Real.sin_sq_add_cos_sq w
    - (2 * Real.sin w * Real.cos w) * Real.sin_sq_add_cos_sq u

/-- Half the angle of one side, seen from the centre. -/
noncomputable def th (k : ℕ) : ℝ := π / k

/-- The corners of the regular `k`-gon with sides 1. -/
noncomputable def regV (k : ℕ) (i : ZMod k) : ℝ² := (2 * Real.sin (th k))⁻¹ • e (2 * th k * ((i.cast : ℤ) : ℝ))

section Reg

variable {k : ℕ} (hk : 3 ≤ k)
include hk

theorem th_pos : 0 < th k := div_pos pi_pos (by exact_mod_cast (by omega : 0 < k))

theorem th_mul : th k * k = π := div_mul_cancel₀ _ (by exact_mod_cast (by omega : k ≠ 0))

theorem th_le : th k ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast hk)

theorem sin_th_pos : 0 < Real.sin (th k) :=
  Real.sin_pos_of_pos_of_lt_pi (th_pos hk) (by linarith [th_le hk, pi_pos])

theorem regV_int (j : ℤ) : regV k (j : ZMod k) = (2 * Real.sin (th k))⁻¹ • e (2 * th k * j) := by
  unfold regV
  congr 1
  rw [ZMod.coe_intCast]
  have h1 : (((j % k : ℤ)) : ℝ) = j - k * ((j / k : ℤ) : ℝ) := by
    have := Int.emod_add_mul_ediv j k
    have h2 : ((j % k + k * (j / k) : ℤ) : ℝ) = j := by rw [this]
    push_cast at h2 ⊢
    linarith
  rw [h1, ← e_add_int_two_pi _ (j / k)]
  congr 1
  linear_combination (-2 * ((j / k : ℤ) : ℝ)) * th_mul hk

theorem dist_reg (a d : ℤ) :
    dist (regV k ((a + d : ℤ) : ZMod k)) (regV k (a : ZMod k)) = |Real.sin (th k * d)| / Real.sin (th k) := by
  have hs := sin_th_pos hk
  rw [dist_eq_norm, regV_int hk, regV_int hk, ← smul_sub, norm_smul, norm_e_sub_e, Real.norm_eq_abs, abs_of_pos (by positivity),
    show (2 * th k * ((a + d : ℤ) : ℝ) - 2 * th k * a) / 2 = th k * d by push_cast; ring]
  field_simp

/-- Two indices differ by `d`, `0 ≤ d < k`. -/
theorem exists_index_step (i j : ZMod k) : ∃ (a d : ℤ), 0 ≤ d ∧ d < k ∧ i = (a : ZMod k) ∧ j = ((a + d : ℤ) : ZMod k) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective j
  refine ⟨a, (b - a) % k, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), rfl, ?_⟩
  push_cast
  ring

theorem angle_bounds {d : ℤ} (h1 : 1 ≤ d) (h2 : d < k) : th k ≤ th k * d ∧ th k * d ≤ π - th k := by
  have h0 := th_pos hk
  have h3 : (1 : ℝ) ≤ d := by exact_mod_cast h1
  have h4 : (d : ℝ) ≤ k - 1 := by
    have : d ≤ (k : ℤ) - 1 := by omega
    exact_mod_cast this
  constructor
  · nlinarith
  · rw [← th_mul hk]
    nlinarith

theorem sin_step_pos {d : ℤ} (h1 : 1 ≤ d) (h2 : d < k) : 0 < Real.sin (th k * d) := by
  have h0 := th_pos hk
  obtain ⟨h3, h4⟩ := angle_bounds hk h1 h2
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem sin_step_ge {d : ℤ} (h1 : 1 ≤ d) (h2 : d < k) : Real.sin (th k) ≤ Real.sin (th k * d) := by
  have h0 := th_pos hk
  obtain ⟨h3, h4⟩ := angle_bounds hk h1 h2
  have h5 := Real.sin_sub_sin (th k * d) (th k)
  have h6 := Real.sin_nonneg_of_nonneg_of_le_pi (x := (th k * d - th k) / 2) (by linarith) (by linarith)
  have h7 := Real.cos_nonneg_of_mem_Icc (x := (th k * d + th k) / 2) ⟨by linarith, by linarith⟩
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h6) h7
  linarith

theorem sin_step_gt {d : ℤ} (h1 : 2 ≤ d) (h2 : d < k - 1) : Real.sin (th k) < Real.sin (th k * d) := by
  have h0 := th_pos hk
  have h3 : (2 : ℝ) ≤ d := by exact_mod_cast h1
  have h4 : (d : ℝ) ≤ k - 2 := by
    have : d ≤ (k : ℤ) - 2 := by omega
    exact_mod_cast this
  have h5 : th k * 2 ≤ th k * d := mul_le_mul_of_nonneg_left h3 h0.le
  have h6 : th k * d ≤ π - 2 * th k := by
    have := mul_le_mul_of_nonneg_left h4 h0.le
    rw [mul_sub, th_mul hk] at this
    linarith
  have h7 := Real.sin_sub_sin (th k * d) (th k)
  have h8 := Real.sin_pos_of_pos_of_lt_pi (x := (th k * d - th k) / 2) (by linarith) (by linarith)
  have h9 := Real.cos_pos_of_mem_Ioo (x := (th k * d + th k) / 2) ⟨by linarith, by linarith⟩
  have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) h8) h9
  linarith

/-- For odd `k` no angle comes nearer to a right angle than half a step. -/
theorem sin_step_le (hodd : Odd k) {d : ℤ} (h1 : 0 ≤ d) (h2 : d < k) : Real.sin (th k * d) ≤ Real.cos (th k / 2) := by
  have h0 := th_pos hk
  obtain ⟨m, hm⟩ := hodd
  have hkm : (k : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hpi : π = th k * (2 * m + 1) := by rw [← hkm, th_mul hk]
  rw [← Real.cos_pi_div_two_sub]
  rcases le_or_gt d m with h3 | h3
  · have h4 : (d : ℝ) ≤ m := by exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_left h4 h0.le
    have h6 : 0 ≤ th k * d := mul_nonneg h0.le (by exact_mod_cast h1)
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  · have h4 : (m : ℝ) + 1 ≤ d := by exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_left h4 h0.le
    have h6 : th k * d ≤ π := by
      rw [← th_mul hk]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2.le) h0.le
    rw [← Real.cos_neg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)

theorem inj_reg : Function.Injective (regV k) := by
  intro i j hij
  obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3, add_zero]
  · exfalso
    have h4 := dist_reg hk a d
    rw [← hij, dist_self] at h4
    have h5 := sin_step_pos hk (by omega : 1 ≤ d) h2
    have := div_pos (abs_pos.2 h5.ne') (sin_th_pos hk)
    linarith

variable [NeZero k]

/-- The diameter of the regular `k`-gon, `k` odd. -/
theorem diam_reg (hodd : Odd k) : Metric.diam (corners (regV k) : Set ℝ²) = Real.cos (th k / 2) / Real.sin (th k) := by
  have h0 := th_pos hk
  have h0' := th_le hk
  have hs := sin_th_pos hk
  have hc : 0 ≤ Real.cos (th k / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    obtain ⟨i, rfl⟩ := mem_corners.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, rfl⟩ := mem_corners.1 (Finset.mem_coe.1 hy)
    obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
    rw [dist_comm, dist_reg hk]
    apply div_le_div_of_nonneg_right _ hs.le
    have h3 : 0 ≤ Real.sin (th k * d) := by
      rcases h1.eq_or_lt with h3 | h3
      · rw [← h3]
        simp
      · exact (sin_step_pos hk h3 h2).le
    rw [abs_of_nonneg h3]
    exact sin_step_le hk hodd h1 h2
  · obtain ⟨m, hm⟩ := hodd
    have hkm : (k : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    have hpi : π = th k * (2 * m + 1) := by rw [← hkm, th_mul hk]
    have h1 := dist_reg hk 0 m
    have h2 : Real.sin (th k * ((m : ℤ) : ℝ)) = Real.cos (th k / 2) := by
      rw [← Real.cos_pi_div_two_sub]
      congr 1
      push_cast
      linarith
    rw [h2, abs_of_nonneg hc] at h1
    rw [← h1]
    exact Metric.dist_le_diam_of_mem (corners (regV k)).finite_toSet.isBounded (Finset.mem_coe.2 (mem_corners.2 ⟨_, rfl⟩))
      (Finset.mem_coe.2 (mem_corners.2 ⟨_, rfl⟩))

/-- The regular polygon with an odd number of unit sides is a bare hoop. -/
theorem hoop_reg (hodd : Odd k) : Hoop (corners (regV k)) k (regV k) := by
  have h0 := th_pos hk
  have hs := sin_th_pos hk
  have hside : ∀ a : ℤ, dist (regV k ((a + 1 : ℤ) : ZMod k)) (regV k (a : ZMod k)) = 1 := by
    intro a
    rw [dist_reg hk, Int.cast_one, mul_one, abs_of_pos hs, div_self hs.ne']
  refine ⟨?_, hk, inj_reg hk, fun i => mem_corners.2 ⟨i, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := mem_corners.1 hp
    obtain ⟨j, rfl⟩ := mem_corners.1 hq
    obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
    have h3 : 1 ≤ d := by
      rcases h1.eq_or_lt with h3 | h3
      · exact absurd (by rw [← h3, add_zero]) hpq
      · exact h3
    rw [dist_comm, dist_reg hk, abs_of_pos (sin_step_pos hk h3 h2), le_div_iff₀ hs, one_mul]
    exact sin_step_ge hk h3 h2
  · intro i
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
    have := hside a
    rwa [dist_comm, Int.cast_add, Int.cast_one] at this
  · intro i p hp hp1 hp2
    obtain ⟨j, rfl⟩ := mem_corners.1 hp
    obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
    have h3 : 2 ≤ d := by
      by_contra hlt
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · exact hp1 (by rw [add_zero])
      · exact hp2 (by rw [Int.cast_add, Int.cast_one])
    have e1 : ((a : ZMod k) + 1) = ((a + 1 : ℤ) : ZMod k) := by rw [Int.cast_add, Int.cast_one]
    rw [e1, regV_int hk, regV_int hk, regV_int hk, ← smul_sub, ← smul_sub, cross_smul_left, cross_smul_right,
      show 2 * th k * ((a + 1 : ℤ) : ℝ) = 2 * th k * a + 2 * th k by push_cast; ring,
      show 2 * th k * ((a + d : ℤ) : ℝ) = 2 * th k * a + 2 * (th k * d) by push_cast; ring, cross_chords]
    have h4 := sin_step_pos hk (by omega : 1 ≤ d) h2
    have h5 := sin_step_pos hk (by omega : 1 ≤ d - 1) (by omega)
    rw [show th k * ((d - 1 : ℤ) : ℝ) = th k * d - th k by push_cast; ring] at h5
    positivity
  · intro i
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨m, hm⟩ := id hodd
    refine ⟨regV k ((a + m : ℤ) : ZMod k), mem_corners.2 ⟨_, rfl⟩, ?_⟩
    have hkm : (k : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    have hpi : π = th k * (2 * m + 1) := by rw [← hkm, th_mul hk]
    rw [dist_comm, dist_reg hk, diam_reg hk hodd]
    congr 1
    rw [abs_of_pos (sin_step_pos hk (by omega) (by omega)), ← Real.cos_pi_div_two_sub]
    congr 1
    push_cast
    linarith
  · intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := mem_corners.1 hp
    obtain ⟨j, rfl⟩ := mem_corners.1 hq
    obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
    rw [dist_comm, dist_reg hk, div_eq_one_iff_eq hs.ne'] at hpq
    have h3 : 1 ≤ d := by
      rcases h1.eq_or_lt with h3 | h3
      · rw [← h3] at hpq
        simp at hpq
        linarith
      · exact h3
    rw [abs_of_pos (sin_step_pos hk h3 h2)] at hpq
    have h4 : d = 1 ∨ d = k - 1 := by
      by_contra hno
      have := sin_step_gt hk (by omega : 2 ≤ d) (by omega)
      linarith
    rcases h4 with rfl | rfl
    · exact ⟨a, Or.inl ⟨rfl, by rw [Int.cast_add, Int.cast_one]⟩⟩
    · refine ⟨((a + (k - 1) : ℤ) : ZMod k), Or.inr ⟨rfl, ?_⟩⟩
      congr 1
      push_cast
      simp

theorem smallDisk_reg (hodd : Odd k) : SmallDisk (corners (regV k)) := by
  have h0 := th_pos hk
  have h0' := th_le hk
  have hs := sin_th_pos hk
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hH := hoop_reg hk hodd
  have hne : (corners (regV k)).Nonempty := ⟨regV k 0, hH.mem 0⟩
  have h1 : Erdos99Lean.hullRadius (corners (regV k)) ≤ (2 * Real.sin (th k))⁻¹ := by
    refine Erdos99Lean.encRadius_le (c := 0) ⟨_, subset_convexHull ℝ _ (Finset.mem_coe.2 hne.choose_spec)⟩ ?_
    refine convexHull_min (fun x hx => ?_) (convex_closedBall 0 _)
    obtain ⟨i, rfl⟩ := mem_corners.1 (Finset.mem_coe.1 hx)
    rw [Metric.mem_closedBall, dist_zero_right, regV, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 := hH.one_le_diam
  have h3 : 1 ≤ √(2 * Metric.diam (corners (regV k) : Set ℝ²) / √3) := by
    apply Real.le_sqrt_of_sq_le
    have h4 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h5 : (2 * Real.sin (th k))⁻¹ - Real.cos (th k / 2) / Real.sin (th k) / 2 ≤ 1 := by
    have e1 : (2 * Real.sin (th k))⁻¹ - Real.cos (th k / 2) / Real.sin (th k) / 2 =
        (1 - Real.cos (th k / 2)) / (2 * Real.sin (th k)) := by
      field_simp
    rw [e1, div_le_one (by positivity)]
    have h6 := Real.one_sub_sq_div_two_le_cos (x := th k / 2)
    have h7 := Real.mul_le_sin h0.le (by linarith)
    have h8 : 1 / 2 * th k ≤ 2 / π * th k := by
      apply mul_le_mul_of_nonneg_right _ h0.le
      rw [div_le_div_iff₀ (by norm_num) pi_pos]
      linarith
    nlinarith
  unfold SmallDisk
  rw [← diam_reg hk hodd] at h5
  linarith

end Reg

/-- All hypotheses of N1 to N5 at once: the regular polygon with 2001 unit sides. -/
theorem exists_instance : ∃ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (o : ℝ²) (α φ : ℤ → ℝ), Hoop A k v ∧
    400 ≤ Metric.diam (A : Set ℝ²) ∧ SmallDisk A ∧ RoundAt A o ∧ IsAngles k v α ∧ IsPolar A v α o φ := by
  have hk : 3 ≤ 2001 := by norm_num
  have : NeZero 2001 := ⟨by norm_num⟩
  have hodd : Odd 2001 := ⟨1000, by norm_num⟩
  have h := hoop_reg hk hodd
  have hS := smallDisk_reg hk hodd
  have hD : 400 ≤ Metric.diam (corners (regV 2001) : Set ℝ²) := by
    have h0 := th_pos hk
    have hs := sin_th_pos hk
    have h1 : th 2001 ≤ 1 / 600 := by
      unfold th
      push_cast
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith [Real.pi_lt_d4]
    have h2 := Real.sin_le h0.le
    have h3 := Real.one_sub_sq_div_two_le_cos (x := th 2001 / 2)
    rw [diam_reg hk hodd, le_div_iff₀ hs]
    nlinarith
  obtain ⟨o, ho⟩ := h.exists_roundAt hS hD
  obtain ⟨α, hα⟩ := h.exists_angles
  obtain ⟨φ, hφ⟩ := ho.exists_polar h hα hD
  exact ⟨_, _, _, o, α, φ, h, hD, hS, ho, hα, hφ⟩

end E99Hoop
