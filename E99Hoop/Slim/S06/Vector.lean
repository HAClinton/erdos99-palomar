module

public import E99Hoop.Block.Vector

@[expose] public section

/-!
# The vector of 6.6, pulled into the disc of radius `2b`

The text caps the rim price at `√3 b`, since the vector `v` of 6.6 may be `2/√3` times as long as it is high and the third classes ask for `‖v‖ ≤ 2b`. The set of the vectors under
the price is convex and invariant under the turn by 60°, so it holds the point `(1 - s) v + s v'` too, `v'` the turn of `v` towards the vertical: shorter, and only a little lower.

* `Pull ρ W W'`: from the height `W`, whatever the angle, one gets into the disc of radius `ρ` at a height of at least `W'`; `vectorPulled`: the vector;
* `pl h₀ F σ`: a price function (`h` up to `h₀ ≤ √3 b`, slope `1 - σ` from `h₀` to `F`, constant from there), `isPrice_pl`: what Theorem 6.1 asks of it.
-/

open scoped EuclideanGeometry Topology
open Real Filter

namespace E99Hoop.Slim.S06

open Block Block.Ve

noncomputable section

/-- `t` is `√3 |v₀|/v₁`, `s` the part of the way from `v` to its turn. -/
def Pull (ρ W W' : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ W' ≤ W * (1 - s * (1 - t) / 2) ∧ W ^ 2 * ((1 + t ^ 2 / 3) * (1 - s + s ^ 2)) ≤ ρ ^ 2

theorem Pull.le {ρ W W' : ℝ} (h : Pull ρ W W') : W' ≤ W := by
  obtain ⟨s, -, -, h1, -⟩ := h 1 zero_le_one le_rfl
  linarith

theorem quad_nonneg (s : ℝ) : 0 ≤ 1 - s + s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]

theorem Pull.shift {ρ W W' δ : ℝ} (h : Pull ρ W W') (hδ : 0 ≤ δ) (hW : δ ≤ W) : Pull ρ (W - δ) (W' - δ) := by
  intro t h0 h1
  obtain ⟨s, s0, s1, a, b⟩ := h t h0 h1
  refine ⟨s, s0, s1, ?_, ?_⟩
  · have h3 : 0 ≤ δ * (s * (1 - t)) := mul_nonneg hδ (mul_nonneg s0 (by linarith))
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) ?_) b
    exact mul_nonneg (by positivity) (quad_nonneg s)

/-- **The vector of 6.6 in the disc of radius `ρ`.** -/
theorem vectorPulled {F : ℝ² → ℝ} {a C m m' ρ : ℝ} (ha : 0 < a) (hF : ∀ ν : ℝ², ‖ν‖ = 1 → a ≤ F ν ∧ F ν ≤ C) (hrot : ∀ ν, F (rot (π / 3) ν) = F ν) (hm' : 0 < m')
    (hsum : ∀ (k : ℕ) (lam : Fin k → ℝ) (ν : Fin k → ℝ²), (∀ i, 0 ≤ lam i) → (∀ i, ‖ν i‖ = 1) → ∑ i, lam i • ν i = e (π / 2) → m ≤ ∑ i, lam i * F (ν i))
    (hρ : 0 ≤ ρ) (hP : Pull ρ m m') :
    ∃ v : ℝ², (inner ℝ v (e (π / 2)) : ℝ) = m' ∧ ‖v‖ ≤ ρ ∧ ∀ ν : ℝ², ‖ν‖ = 1 → (inner ℝ v ν : ℝ) ≤ F ν := by
  have hm : 0 < m := hm'.trans_le hP.le
  obtain ⟨v, v1, v2, v3⟩ := vectorExists F a C m ha hF hrot hm.le hsum
  have hF0 : ∀ ν : ℝ², ‖ν‖ = 1 → 0 ≤ F ν := fun ν hν => ha.le.trans (hF ν hν).1
  rw [inner_y] at v1
  have s3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := norm_sq_eq v
  -- the angle
  obtain ⟨t, ht⟩ : ∃ t, t = √3 * |v 0| / m := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hx : √3 * |v 0| = t * m := by rw [ht]; field_simp
  have hx2 : (v 0) ^ 2 = m ^ 2 * (t ^ 2 / 3) := by
    have h1 : (√3 * |v 0|) ^ 2 = (t * m) ^ 2 := by rw [hx]
    rw [mul_pow, s3', sq_abs] at h1
    linarith
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hm]
    have h1 : ‖v‖ ^ 2 ≤ (2 / √3 * m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) v2 2
    rw [hsq, v1, mul_pow, div_pow, s3'] at h1
    refine le_of_sq_le_sq ?_ hm.le
    rw [mul_pow, s3', sq_abs]
    linarith
  obtain ⟨s, s0, s1, p1, p2⟩ := hP t ht0 ht1
  -- the turned vector
  have hrot' : ∀ ν, F (rot (-(π / 3)) ν) = F ν := fun ν => by
    rw [← hrot (rot (-(π / 3)) ν)]
    congr 1
    apply ext2 <;> simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg] <;>
      linear_combination (ν _) * Real.sin_sq_add_cos_sq (π / 3)
  obtain ⟨v', w1, w2, w3, w4⟩ : ∃ v' : ℝ², v' 1 = m * (1 + t) / 2 ∧ ‖v'‖ = ‖v‖ ∧ (inner ℝ v v' : ℝ) = ‖v‖ ^ 2 / 2 ∧
      ∀ ν : ℝ², ‖ν‖ = 1 → (inner ℝ v' ν : ℝ) ≤ F ν := by
    rcases le_total 0 (v 0) with h | h
    · refine ⟨rot (π / 3) v, ?_, norm_rot _ _, ?_, fun ν hν => ?_⟩
      · rw [abs_of_nonneg h] at hx
        simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, Real.cos_pi_div_three, Real.sin_pi_div_three]
        linarith
      · rw [hsq, inner_eq]
        simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_pi_div_three]
        ring
      · rw [inner_rot_left, ← hrot' ν]
        exact v3 _ (by rw [norm_rot, hν])
    · refine ⟨rot (-(π / 3)) v, ?_, norm_rot _ _, ?_, fun ν hν => ?_⟩
      · rw [abs_of_nonpos h] at hx
        simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
        linarith
      · rw [hsq, inner_eq]
        simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.cos_pi_div_three]
        ring
      · rw [inner_rot_left, neg_neg, ← hrot ν]
        exact v3 _ (by rw [norm_rot, hν])
  -- the point between the two
  obtain ⟨u, hu⟩ : ∃ u : ℝ², u = (1 - s) • v + s • v' := ⟨_, rfl⟩
  have hs1 : 0 ≤ 1 - s := by linarith
  have u1 : u 1 = m * (1 - s * (1 - t) / 2) := by
    rw [hu, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, v1, w1]
    ring
  have u2 : ‖u‖ ^ 2 = ‖v‖ ^ 2 * (1 - s + s ^ 2) := by
    rw [hu, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, w2, w3, Real.norm_of_nonneg s0, Real.norm_of_nonneg hs1]
    ring
  have u3 : ‖u‖ ≤ ρ := by
    refine le_of_sq_le_sq ?_ hρ
    rw [u2, hsq, v1, hx2]
    exact le_trans (le_of_eq (by ring)) p2
  have u4 : ∀ ν : ℝ², ‖ν‖ = 1 → (inner ℝ u ν : ℝ) ≤ F ν := fun ν hν => by
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (v3 ν hν) hs1
    have h2 := mul_le_mul_of_nonneg_left (w4 ν hν) s0
    linarith
  have u5 : m' ≤ u 1 := by rw [u1]; exact p1
  have u6 : 0 < u 1 := hm'.trans_le u5
  have c1 : m' / u 1 ≤ 1 := (div_le_one u6).2 u5
  have c0 : 0 ≤ m' / u 1 := by positivity
  refine ⟨(m' / u 1) • u, ?_, ?_, fun ν hν => ?_⟩
  · rw [inner_y, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ u6.ne']
  · rw [norm_smul, Real.norm_of_nonneg c0]
    exact (mul_le_of_le_one_left (norm_nonneg _) c1).trans u3
  · rw [real_inner_smul_left]
    calc m' / u 1 * (inner ℝ u ν : ℝ) ≤ m' / u 1 * F ν := mul_le_mul_of_nonneg_left (u4 ν hν) c0
      _ ≤ 1 * F ν := mul_le_mul_of_nonneg_right c1 (hF0 ν hν)
      _ = F ν := one_mul _

/- ### Price functions -/

/-- **What the proof of Theorem 6.1 asks of a price function** `G`: `a ≥ G(w)` at the rim. -/
structure IsPrice (b c : ℝ) (G : ℝ → ℝ) : Prop where
  mono : ∀ x y, x ≤ y → G x ≤ G y
  lip : ∀ x y, x ≤ y → G y - G x ≤ y - x
  top : ∀ x, G x ≤ c * b
  pull : ∀ x, 0 ≤ x → ∃ W, 0 ≤ W ∧ W ≤ x ∧ Pull (2 * b) W (G x)

theorem IsPrice.le_self {b c : ℝ} {G : ℝ → ℝ} (h : IsPrice b c G) {x : ℝ} (hx : 0 ≤ x) : G x ≤ x := by
  obtain ⟨W, -, h1, h2⟩ := h.pull x hx
  exact h2.le.trans h1

/-- Between `h₀` and `F` the heights are at least on the chord. -/
theorem Pull.chord {ρ h₀ F σ x : ℝ} (h0 : 0 < h₀) (h0ρ : 4 / 3 * h₀ ^ 2 ≤ ρ ^ 2) (hF : h₀ < F) (hP : Pull ρ F (F - σ * (F - h₀))) (hx0 : h₀ ≤ x) (hx : x ≤ F) :
    Pull ρ x (x - σ * (x - h₀)) := by
  intro t t0 t1
  obtain ⟨s, s0, s1, p1, p2⟩ := hP t t0 t1
  have hd : 0 < F - h₀ := sub_pos.2 hF
  have hxp : 0 < x := h0.trans_le hx0
  have hFp : 0 < F := h0.trans hF
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (x - h₀) / (F - h₀) := ⟨_, rfl⟩
  have m0 : 0 ≤ μ := by rw [hμ]; exact div_nonneg (by linarith) hd.le
  have m1 : μ ≤ 1 := by rw [hμ, div_le_one hd]; linarith
  have hμ1 : μ * (F - h₀) = x - h₀ := by rw [hμ, div_mul_cancel₀ _ hd.ne']
  have hμx : x = (1 - μ) * h₀ + μ * F := by linarith
  obtain ⟨s', hs'⟩ : ∃ s', s' = μ * F * s / x := ⟨_, rfl⟩
  have e1 : x * s' = μ * F * s := by rw [hs']; field_simp
  have hA : 0 < 1 + t ^ 2 / 3 := by positivity
  have hA1 : 1 + t ^ 2 / 3 ≤ 4 / 3 := by nlinarith
  refine ⟨s', by rw [hs']; positivity, ?_, ?_, ?_⟩
  · rw [hs', div_le_one hxp]
    have h1 : μ * F * s ≤ μ * F * 1 := mul_le_mul_of_nonneg_left s1 (by positivity)
    have h2 : 0 ≤ (1 - μ) * h₀ := mul_nonneg (by linarith) h0.le
    linarith
  · have h1 : F * (s * (1 - t)) ≤ 2 * (σ * (F - h₀)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 m0
    have h3 : x * (1 - s' * (1 - t) / 2) = x - x * s' * (1 - t) / 2 := by ring
    have h4 : μ * (2 * (σ * (F - h₀))) = 2 * σ * (μ * (F - h₀)) := by ring
    rw [h3, e1]
    rw [h4, hμ1] at h2
    linarith
  · have h1 : x ^ 2 * ((1 + t ^ 2 / 3) * (1 - s' + s' ^ 2)) = (1 + t ^ 2 / 3) * (x ^ 2 - x * (x * s') + (x * s') ^ 2) := by ring
    have k1 : (1 + t ^ 2 / 3) * h₀ ^ 2 ≤ ρ ^ 2 := (mul_le_mul_of_nonneg_right hA1 (sq_nonneg _)).trans h0ρ
    have k2 : (1 + t ^ 2 / 3) * h₀ * F * (2 - s) ≤ 2 * ρ ^ 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have k4 : (1 + t ^ 2 / 3) * F ^ 2 * (2 - s) ^ 2 ≤ 4 * ρ ^ 2 := by
        have k5 : (2 - s) ^ 2 ≤ 4 * (1 - s + s ^ 2) := by nlinarith [sq_nonneg s]
        have k6 := mul_le_mul_of_nonneg_left k5 (show 0 ≤ (1 + t ^ 2 / 3) * F ^ 2 by positivity)
        linarith
      calc ((1 + t ^ 2 / 3) * h₀ * F * (2 - s)) ^ 2 = (1 + t ^ 2 / 3) * h₀ ^ 2 * ((1 + t ^ 2 / 3) * F ^ 2 * (2 - s) ^ 2) := by ring
        _ ≤ ρ ^ 2 * (4 * ρ ^ 2) := mul_le_mul k1 k4 (by positivity) (sq_nonneg _)
        _ = (2 * ρ ^ 2) ^ 2 := by ring
    have m2 : 0 ≤ 1 - μ := by linarith
    have q1 := mul_le_mul_of_nonneg_left k1 (sq_nonneg (1 - μ))
    have q2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg m2 m0)
    have q3 := mul_le_mul_of_nonneg_left p2 (sq_nonneg μ)
    rw [h1, e1, hμx]
    calc _ = (1 - μ) ^ 2 * ((1 + t ^ 2 / 3) * h₀ ^ 2) + (1 - μ) * μ * ((1 + t ^ 2 / 3) * h₀ * F * (2 - s)) +
          μ ^ 2 * (F ^ 2 * ((1 + t ^ 2 / 3) * (1 - s + s ^ 2))) := by ring
      _ ≤ (1 - μ) ^ 2 * ρ ^ 2 + (1 - μ) * μ * (2 * ρ ^ 2) + μ ^ 2 * ρ ^ 2 := by linarith
      _ = ρ ^ 2 := by ring

/-- `h` up to `h₀`, slope `1 - σ` from `h₀` to `F`, constant from there on. -/
def pl (h₀ F σ h : ℝ) : ℝ := min h F - σ * max (min h F - h₀) 0

theorem pl_diff {h₀ F σ x y : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (h : x ≤ y) : pl h₀ F σ x ≤ pl h₀ F σ y ∧ pl h₀ F σ y - pl h₀ F σ x ≤ y - x := by
  have a1 : min x F ≤ min y F := min_le_min_right F h
  have a2 : min y F - min x F ≤ y - x := by
    rcases le_total x F with h2 | h2
    · rw [min_eq_left h2]
      linarith [min_le_left y F]
    · rw [min_eq_right h2]
      linarith [min_le_right y F]
  have a3 : max (min x F - h₀) 0 ≤ max (min y F - h₀) 0 := max_le_max_right 0 (by linarith)
  have a4 : max (min y F - h₀) 0 - max (min x F - h₀) 0 ≤ min y F - min x F := by
    rcases le_total (min y F - h₀) 0 with h2 | h2
    · rw [max_eq_right h2]
      linarith [le_max_right (min x F - h₀) 0]
    · rw [max_eq_left h2]
      linarith [le_max_left (min x F - h₀) 0]
  have a5 := mul_le_mul_of_nonneg_left a3 h0
  have a6 := mul_le_mul_of_nonneg_left a4 h0
  have a7 : σ * (min y F - min x F) ≤ 1 * (min y F - min x F) := mul_le_mul_of_nonneg_right h1 (by linarith)
  unfold pl
  constructor <;> linarith

theorem pl_top {h₀ F σ : ℝ} (hF : h₀ ≤ F) {x : ℝ} (h : F ≤ x) : pl h₀ F σ x = F - σ * (F - h₀) := by
  rw [pl, min_eq_right h, max_eq_left (by linarith)]

/-- **The price function of the pulled vector.** -/
theorem isPrice_pl {b c h₀ F σ : ℝ} (h0 : 0 < h₀) (hb : 4 / 3 * h₀ ^ 2 ≤ (2 * b) ^ 2) (hF : h₀ < F) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hP : Pull (2 * b) F (F - σ * (F - h₀))) (hc : F - σ * (F - h₀) ≤ c * b) : IsPrice b c (pl h₀ F σ) where
  mono := fun _ _ h => (pl_diff hσ0 hσ1 h).1
  lip := fun _ _ h => (pl_diff hσ0 hσ1 h).2
  top := fun x => by
    rcases le_total F x with h | h
    · rw [pl_top hF.le h]
      exact hc
    · refine (pl_diff hσ0 hσ1 h).1.trans ?_
      rw [pl_top hF.le le_rfl]
      exact hc
  pull := fun x hx => by
    rcases le_total F x with h | h
    · exact ⟨F, (h0.trans hF).le, h, by rw [pl_top hF.le h]; exact hP⟩
    rcases le_total h₀ x with h' | h'
    · refine ⟨x, hx, le_rfl, ?_⟩
      rw [pl, min_eq_left h, max_eq_left (by linarith)]
      exact hP.chord h0 hb hF h' h
    · refine ⟨x, hx, le_rfl, fun t t0 t1 => ⟨0, le_rfl, zero_le_one, ?_, ?_⟩⟩
      · rw [pl, min_eq_left h, max_eq_right (by linarith)]
        linarith
      · have h1 : x ^ 2 ≤ h₀ ^ 2 := pow_le_pow_left₀ hx h' 2
        have h2 : (1 + t ^ 2 / 3) ≤ 4 / 3 := by nlinarith
        have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg h₀)
        linarith

end

end E99Hoop.Slim.S06
