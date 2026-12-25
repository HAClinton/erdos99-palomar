module

public import E99Hoop.LargeCell.PhaseOn

@[expose] public section

/-!
# E99Hoop, Section 1: phases and directions (Lean push HLARGE, piece PHASE)

The phase of a unit vector `u` is `dir6 u = u⁶`. `ph_dirs`: if `u, w` make nearly 60° or 120° and `u', w'` too, and the phases of `u`, `u'`
differ by κ, one of the four pairs `(a, b)`, `a ∈ {u, w}`, `b ∈ {u', w'}`, has `|⟨a, b⟩| ≤ 1/2 - m`, m = m(κ) > 0 (compactness).
`ph_dir6_far`: a direction farther than θ from the six `e (ω + mπ/3)` has a phase farther than θ⁶ from that of `e ω`.
-/

open scoped EuclideanGeometry
open scoped Classical
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

theorem ph_toC (u : ℝ²) : Erdos99.toC u = (u 0 : ℂ) + (u 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply u

theorem ph_dir6 {u : ℝ²} (hu : ‖u‖ = 1) : Erdos99.dir6 u = Erdos99.toC u ^ 6 := by
  unfold Erdos99.dir6
  rw [hu]
  simp

theorem ph_toC_e (α : ℝ) : Erdos99.toC (e α) = Complex.exp (α * Complex.I) := by
  rw [ph_toC, Complex.exp_mul_I]
  simp

theorem ph_exists_angle {p : ℂ} (hp : ‖p‖ = 1) : ∃ ω : ℝ, Erdos99.dir6 (e ω) = p := by
  refine ⟨Complex.arg p / 6, ?_⟩
  rw [ph_dir6 (norm_e _), ph_toC_e, ← Complex.exp_nat_mul]
  have h := Complex.norm_mul_exp_arg_mul_I p
  rw [hp, Complex.ofReal_one, one_mul] at h
  nth_rewrite 2 [← h]
  congr 1
  push_cast
  ring

/-- The numbers behind `ph_dirs_exact`. -/
theorem ph_sixth {x y s : ℝ} (h1 : x ^ 2 + y ^ 2 = 1) (hx : 1 / 4 ≤ x ^ 2) (hs : s ^ 2 = 3 / 16)
    (hp : 1 / 4 ≤ 1 / 4 * x ^ 2 + 3 / 4 * y ^ 2 + 2 * s * (x * y))
    (hm : 1 / 4 ≤ 1 / 4 * x ^ 2 + 3 / 4 * y ^ 2 - 2 * s * (x * y)) : ((x : ℂ) + y * Complex.I) ^ 6 = 1 := by
  have a1 : (2 * s * (x * y)) ^ 2 ≤ (1 / 2 * y ^ 2) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith
  have a2 : 3 / 4 * (x ^ 2 * y ^ 2) ≤ 1 / 4 * (y ^ 2 * y ^ 2) := by
    have : (2 * s * (x * y)) ^ 2 = 4 * s ^ 2 * (x ^ 2 * y ^ 2) := by ring
    rw [this, hs] at a1
    nlinarith
  have a3 : y ^ 2 * (y ^ 2 - 3 * x ^ 2) = 0 := by
    have b1 : 0 ≤ y ^ 2 * (y ^ 2 - 3 * x ^ 2) := by nlinarith
    have b2 : y ^ 2 * (y ^ 2 - 3 * x ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (by linarith)
    linarith
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rcases mul_eq_zero.1 a3 with h | h
  · have hy : y = 0 := by simpa using h
    subst hy
    have hx1 : x ^ 2 = 1 := by linarith
    have hx1' : (x : ℂ) ^ 2 = 1 := by exact_mod_cast hx1
    calc ((x : ℂ) + (0 : ℝ) * Complex.I) ^ 6 = ((x : ℂ) ^ 2) ^ 3 := by push_cast; ring
      _ = 1 := by rw [hx1']; norm_num
  · have hx1 : x ^ 2 = 1 / 4 := by linarith
    have hy1 : y ^ 2 = 3 / 4 := by linarith
    have hx1' : (x : ℂ) ^ 2 = 1 / 4 := by
      have : ((x ^ 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by rw [hx1]
      push_cast at this
      exact this
    have hy1' : (y : ℂ) ^ 2 = 3 / 4 := by
      have : ((y ^ 2 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) := by rw [hy1]
      push_cast at this
      exact this
    have e2 : ((x : ℂ) + y * Complex.I) ^ 2 = -1 / 2 + 2 * x * y * Complex.I := by
      linear_combination hx1' + (y : ℂ) ^ 2 * hI - hy1'
    have e3 : (2 * (x : ℂ) * y) ^ 2 = 3 / 4 := by
      rw [mul_pow, mul_pow, hx1', hy1']; norm_num
    have e4 : (-1 / 2 + 2 * (x : ℂ) * y * Complex.I) ^ 2 = -1 / 2 - 2 * x * y * Complex.I := by
      linear_combination (2 * (x : ℂ) * y) ^ 2 * hI - e3
    calc ((x : ℂ) + y * Complex.I) ^ 6 = (((x : ℂ) + y * Complex.I) ^ 2) ^ 2 * ((x : ℂ) + y * Complex.I) ^ 2 := by ring
      _ = 1 := by
        rw [e2, e4]
        linear_combination -(2 * (x : ℂ) * y) ^ 2 * hI + e3

theorem ph_quarter {t : ℝ} (h : 1 / 2 ≤ |t|) : 1 / 4 ≤ t ^ 2 := by
  rw [← sq_abs]
  nlinarith

theorem ph_split {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : (inner ℝ u v : ℝ) ^ 2 + cross u v ^ 2 = 1 := by
  have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
  have h2 : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
  rw [norm_sq_eq] at h1 h2
  rw [inner_eq]
  unfold cross
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * h1 + h2

/-- Two pairs of lines at 60° whose four mutual angles are all at most 60° or at least 120° have the same phase. -/
theorem ph_dirs_exact {u w u' w' : ℝ²} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hu' : ‖u'‖ = 1) (hw' : ‖w'‖ = 1)
    (h : |inner ℝ u w| = 1 / 2) (h' : |inner ℝ u' w'| = 1 / 2) (h1 : 1 / 2 ≤ |inner ℝ u u'|) (h2 : 1 / 2 ≤ |inner ℝ u w'|)
    (h3 : 1 / 2 ≤ |inner ℝ w u'|) (h4 : 1 / 2 ≤ |inner ℝ w w'|) : Erdos99.toC u ^ 6 = Erdos99.toC u' ^ 6 := by
  have e1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu]; norm_num
  have e1' : u' 0 ^ 2 + u' 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu']; norm_num
  set x : ℝ := inner ℝ u u' with hx
  set y : ℝ := cross u u' with hy
  set a : ℝ := inner ℝ u w with ha
  set b : ℝ := cross u w with hb
  set a' : ℝ := inner ℝ u' w' with ha'
  set b' : ℝ := cross u' w' with hb'
  have hxy : x ^ 2 + y ^ 2 = 1 := ph_split hu hu'
  have hab : a ^ 2 + b ^ 2 = 1 := ph_split hu hw
  have hab' : a' ^ 2 + b' ^ 2 = 1 := ph_split hu' hw'
  have ha2 : a ^ 2 = 1 / 4 := by rw [← sq_abs, h]; norm_num
  have ha2' : a' ^ 2 = 1 / 4 := by rw [← sq_abs, h']; norm_num
  have hb2 : b ^ 2 = 3 / 4 := by linarith
  have hb2' : b' ^ 2 = 3 / 4 := by linarith
  have f3 : inner ℝ w u' = a * x + b * y := by
    rw [hx, hy, ha, hb, inner_eq, inner_eq, inner_eq]
    unfold cross
    linear_combination -(w 0 * u' 0 + w 1 * u' 1) * e1
  have f2 : inner ℝ u w' = a' * x - b' * y := by
    rw [hx, hy, ha', hb', inner_eq, inner_eq, inner_eq]
    unfold cross
    linear_combination -(u 0 * w' 0 + u 1 * w' 1) * e1'
  have f5 : cross u w' = a' * y + b' * x := by
    rw [hx, hy, ha', hb', inner_eq, inner_eq]
    unfold cross
    linear_combination -(u 0 * w' 1 - u 1 * w' 0) * e1'
  have f4 : inner ℝ w w' = (a * a' + b * b') * x + (b * a' - a * b') * y := by
    have : inner ℝ w w' = a * inner ℝ u w' + b * cross u w' := by
      rw [ha, hb, inner_eq, inner_eq, inner_eq]
      unfold cross
      linear_combination -(w 0 * w' 0 + w 1 * w' 1) * e1
    rw [this, f2, f5]
    ring
  have g1 := ph_quarter h1
  have g2 := ph_quarter h2
  have g3 := ph_quarter h3
  have g4 := ph_quarter h4
  rw [f2] at g2
  rw [f3] at g3
  rw [f4] at g4
  have q3 : 1 / 4 ≤ 1 / 4 * x ^ 2 + 3 / 4 * y ^ 2 + 2 * (a * b) * (x * y) := by
    have : (a * x + b * y) ^ 2 = a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 + 2 * (a * b) * (x * y) := by ring
    rw [this, ha2, hb2] at g3
    exact g3
  have q2 : 1 / 4 ≤ 1 / 4 * x ^ 2 + 3 / 4 * y ^ 2 - 2 * (a' * b') * (x * y) := by
    have : (a' * x - b' * y) ^ 2 = a' ^ 2 * x ^ 2 + b' ^ 2 * y ^ 2 - 2 * (a' * b') * (x * y) := by ring
    rw [this, ha2', hb2'] at g2
    exact g2
  have hs : (a * b) ^ 2 = 3 / 16 := by rw [mul_pow, ha2, hb2]; norm_num
  have hs' : (a' * b') ^ 2 = 3 / 16 := by rw [mul_pow, ha2', hb2']; norm_num
  have hsix : ((x : ℂ) + y * Complex.I) ^ 6 = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans hs'.symm) with hc | hc
    · rw [← hc] at q2
      exact ph_sixth hxy g1 hs q3 q2
    · refine ph_sixth hxy g1 hs q3 ?_
      have hc' : a' * b' = -(a * b) := by rw [hc, neg_neg]
      have p1 : (a * a' + b * b') ^ 2 = 1 / 4 := by
        linear_combination a' ^ 2 * ha2 + 1 / 4 * ha2' + b' ^ 2 * hb2 + 3 / 4 * hb2' + 2 * (a * b) * hc' - 2 * hs
      have p2 : (b * a' - a * b') ^ 2 = 3 / 4 := by
        linear_combination a' ^ 2 * hb2 + 3 / 4 * ha2' + b' ^ 2 * ha2 + 1 / 4 * hb2' - 2 * (a * b) * hc' + 2 * hs
      have p3 : 2 * ((a * a' + b * b') * (b * a' - a * b')) = -(2 * (a * b)) := by
        linear_combination 2 * (a * b) * ha2' - 2 * (a * b) * hb2' + 2 * (a' * b') * hb2 - 2 * (a' * b') * ha2 + hc'
      have : ((a * a' + b * b') * x + (b * a' - a * b') * y) ^ 2 =
          (a * a' + b * b') ^ 2 * x ^ 2 + (b * a' - a * b') ^ 2 * y ^ 2 +
            2 * ((a * a' + b * b') * (b * a' - a * b')) * (x * y) := by ring
      rw [this, p1, p2, p3] at g4
      linarith
  have hz : Erdos99.toC u' = ((x : ℂ) + y * Complex.I) * Erdos99.toC u := by
    have r0 : u' 0 = x * u 0 - y * u 1 := by
      rw [hx, hy, inner_eq]
      unfold cross
      linear_combination -(u' 0) * e1
    have r1 : u' 1 = x * u 1 + y * u 0 := by
      rw [hx, hy, inner_eq]
      unfold cross
      linear_combination -(u' 1) * e1
    rw [ph_toC, ph_toC, r0, r1]
    push_cast
    linear_combination -((y : ℂ) * (u 1 : ℂ)) * Complex.I_sq
  rw [hz, mul_pow, hsix, one_mul]

/-- **Two different phases:** some pair of sides makes an angle strictly between 60° and 120°, with a margin. -/
theorem ph_dirs {κ : ℝ} (hκ : 0 < κ) : ∃ m > 0, ∀ u w u' w' : ℝ², ‖u‖ = 1 → ‖w‖ = 1 → ‖u'‖ = 1 → ‖w'‖ = 1 →
    |inner ℝ u w| < 1 / 2 → 1 / 2 - m ≤ |inner ℝ u w| → |inner ℝ u' w'| < 1 / 2 → 1 / 2 - m ≤ |inner ℝ u' w'| →
    κ ≤ ‖Erdos99.dir6 u - Erdos99.dir6 u'‖ → ∃ a, (a = u ∨ a = w) ∧ ∃ b, (b = u' ∨ b = w') ∧ |inner ℝ a b| ≤ 1 / 2 - m := by
  let G : ℝ² × ℝ² × ℝ² × ℝ² → ℝ := fun t => max (max (|(|inner ℝ t.1 t.2.1| - 1 / 2)|) (|(|inner ℝ t.2.2.1 t.2.2.2| - 1 / 2)|))
    (1 / 2 - min (min |inner ℝ t.1 t.2.2.1| |inner ℝ t.1 t.2.2.2|) (min |inner ℝ t.2.1 t.2.2.1| |inner ℝ t.2.1 t.2.2.2|))
  let S1 : Set ℝ² := Metric.sphere 0 1
  let K : Set (ℝ² × ℝ² × ℝ² × ℝ²) := (S1 ×ˢ S1 ×ˢ S1 ×ˢ S1) ∩ {t | κ ≤ ‖Erdos99.toC t.1 ^ 6 - Erdos99.toC t.2.2.1 ^ 6‖}
  have hc : Continuous Erdos99.toC := Erdos99.toC.continuous
  have hK : IsCompact K := by
    refine IsCompact.inter_right ?_ ?_
    · exact (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _)))
    · refine isClosed_le continuous_const ?_
      fun_prop
  have hG : Continuous G := by
    fun_prop
  have hpos : ∀ t ∈ K, 0 < G t := by
    rintro ⟨u, w, u', w'⟩ ⟨⟨h1, h2, h3, h4⟩, h5⟩
    by_contra hno
    push Not at hno
    have h1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 h1
    have h2 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    have h3 : ‖u'‖ = 1 := mem_sphere_zero_iff_norm.1 h3
    have h4 : ‖w'‖ = 1 := mem_sphere_zero_iff_norm.1 h4
    obtain ⟨g1, g2⟩ := max_le_iff.1 hno
    obtain ⟨g3, g4⟩ := max_le_iff.1 g1
    have g3' := sub_eq_zero.1 (abs_nonpos_iff.1 g3)
    have g4' := sub_eq_zero.1 (abs_nonpos_iff.1 g4)
    have g5 := sub_nonpos.1 g2
    simp only [le_min_iff] at g5
    have := ph_dirs_exact h1 h2 h3 h4 g3' g4' g5.1.1 g5.1.2 g5.2.1 g5.2.2
    have h5' : κ ≤ ‖Erdos99.toC u ^ 6 - Erdos99.toC u' ^ 6‖ := h5
    rw [this, sub_self, norm_zero] at h5'
    linarith
  obtain ⟨m, hm, hmG⟩ : ∃ m > 0, ∀ t ∈ K, m ≤ G t := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun t ht => by rw [h] at ht; exact absurd ht (Set.notMem_empty _)⟩
    · obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn h hG.continuousOn
      exact ⟨G t, hpos t ht, fun s hs => hmin hs⟩
  refine ⟨m / 2, by positivity, fun u w u' w' h1 h2 h3 h4 a1 a2 b1 b2 hd => ?_⟩
  have hmem : ((u, w, u', w') : ℝ² × ℝ² × ℝ² × ℝ²) ∈ K := by
    refine ⟨⟨mem_sphere_zero_iff_norm.2 h1, mem_sphere_zero_iff_norm.2 h2, mem_sphere_zero_iff_norm.2 h3,
      mem_sphere_zero_iff_norm.2 h4⟩, ?_⟩
    rw [ph_dir6 h1, ph_dir6 h3] at hd
    exact hd
  have hg := hmG _ hmem
  have k1 : |(|inner ℝ u w| - 1 / 2)| < m := by rw [abs_lt]; constructor <;> linarith
  have k2 : |(|inner ℝ u' w'| - 1 / 2)| < m := by rw [abs_lt]; constructor <;> linarith
  have k3 : m ≤ 1 / 2 - min (min |inner ℝ u u'| |inner ℝ u w'|) (min |inner ℝ w u'| |inner ℝ w w'|) := by
    rcases le_max_iff.1 hg with h | h
    · rcases le_max_iff.1 h with h | h
      · exact absurd h (not_le.2 k1)
      · exact absurd h (not_le.2 k2)
    · exact h
  have k4 : min (min |inner ℝ u u'| |inner ℝ u w'|) (min |inner ℝ w u'| |inner ℝ w w'|) ≤ 1 / 2 - m / 2 := by linarith
  rcases min_le_iff.1 k4 with h | h
  · rcases min_le_iff.1 h with h | h
    · exact ⟨u, Or.inl rfl, u', Or.inl rfl, h⟩
    · exact ⟨u, Or.inl rfl, w', Or.inr rfl, h⟩
  · rcases min_le_iff.1 h with h | h
    · exact ⟨w, Or.inr rfl, u', Or.inl rfl, h⟩
    · exact ⟨w, Or.inr rfl, w', Or.inr rfl, h⟩

/-- A direction far from the six directions of ω has a phase far from that of ω. -/
theorem ph_dir6_far {u : ℝ²} (hu : ‖u‖ = 1) {ω θ : ℝ} (hθ : 0 < θ) (h : ∀ m : ℤ, θ < ‖u - e (ω + m * (Real.pi / 3))‖) :
    θ ^ 6 ≤ ‖Erdos99.dir6 u - Erdos99.dir6 (e ω)‖ := by
  rw [ph_dir6 hu, ph_dir6 (norm_e ω)]
  set z := Erdos99.toC u
  set a := Erdos99.toC (e ω) with ha
  set b := Erdos99.toC (e (ω + Real.pi / 3)) with hb
  have hn : ∀ v : ℝ², ‖u - v‖ = ‖z - Erdos99.toC v‖ := fun v => by rw [← map_sub, LinearIsometryEquiv.norm_map]
  have h0 : θ < ‖z - a‖ := by
    have := h 0
    rwa [Int.cast_zero, zero_mul, add_zero, hn] at this
  have h1 : θ < ‖z - b‖ := by
    have := h 1
    rwa [Int.cast_one, one_mul, hn] at this
  have h2 : θ < ‖z - (b - a)‖ := by
    have := h 2
    rwa [show ω + ((2 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi / 3 + Real.pi / 3 by push_cast; ring, e_add_two_pi_div_three, hn,
      map_sub] at this
  have h3 : θ < ‖z - -a‖ := by
    have := h 3
    rwa [show ω + ((3 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi by push_cast; ring, e_add_pi, hn, map_neg] at this
  have h4 : θ < ‖z - -b‖ := by
    have := h 4
    rwa [show ω + ((4 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi / 3 + Real.pi by push_cast; ring, e_add_pi, hn, map_neg] at this
  have h5 : θ < ‖z - -(b - a)‖ := by
    have := h 5
    rwa [show ω + ((5 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi / 3 + Real.pi / 3 + Real.pi by push_cast; ring, e_add_pi,
      e_add_two_pi_div_three, hn, map_neg, map_sub] at this
  have hq : a ^ 2 - a * b + b ^ 2 = 0 := by
    have hz : b = (1 / 2 + √3 / 2 * Complex.I) * a := by
      rw [ha, hb, ph_toC, ph_toC, e_zero_coord, e_one_coord, e_zero_coord, e_one_coord, Real.cos_add, Real.sin_add,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast
      linear_combination -((√3 : ℂ) / 2 * Complex.sin (ω : ℂ)) * Complex.I_sq
    have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
      have : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      exact_mod_cast this
    rw [hz]
    linear_combination a ^ 2 * ((√3 : ℂ) ^ 2 / 4) * Complex.I_sq - a ^ 2 / 4 * h3
  have hf : z ^ 6 - a ^ 6 = (z - a) * (z - b) * (z - (b - a)) * ((z - -a) * (z - -b) * (z - -(b - a))) := by
    linear_combination (2 * z ^ 4 - (a ^ 2 - a * b + b ^ 2) * z ^ 2 + a ^ 2 * b ^ 2 - a ^ 3 * (a + b)) * hq
  rw [hf, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  calc θ ^ 6 = θ * θ * θ * (θ * θ * θ) := by ring
    _ ≤ _ := by gcongr

end

end E99Hoop.LargeC
