module

public import E99Hoop.Basic

@[expose] public section

/-!
# Functions on the plane made from functions of the angle

`cone G z = |z|·G(arg z)`. If `G` has period `2π`, `|G| ≤ ω` and `G` is `L`-Lipschitz, then `cone G` is `√(ω² + L²)`-Lipschitz (`lipschitz_cone`).
Used in Section 8.1 of the text (Lemmas 8.2, 8.3), there with a gradient in polar coordinates. Here the difference along a segment is
bounded by a slope argument on the line through the two points, so `G` needs no derivative.
-/

open scoped EuclideanGeometry Topology
open Real Filter

namespace E99Hoop

noncomputable section

/-- `|z|·G(arg z)`. -/
def cone (G : ℝ → ℝ) (z : ℝ²) : ℝ := ‖z‖ * G (Complex.arg ⟨z 0, z 1⟩)

theorem cone_smul_e {G : ℝ → ℝ} (hG : Function.Periodic G (2 * π)) {r : ℝ} (hr : 0 ≤ r) (α : ℝ) : cone G (r • e α) = r * G α := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [cone]
  have h1 : ‖r • e α‖ = r := by rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg hr.le]
  have h2 : (⟨(r • e α) 0, (r • e α) 1⟩ : ℂ) = (r : ℂ) * (Real.cos α + Real.sin α * Complex.I) := by
    apply Complex.ext <;> simp
    · exact Or.inl (Complex.cos_ofReal_re α).symm
    · exact Or.inl (Complex.sin_ofReal_re α).symm
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Complex.arg (⟨(r • e α) 0, (r • e α) 1⟩ : ℂ) = α - k * (2 * π) := by
    rw [h2, Complex.ofReal_cos, Complex.ofReal_sin, Complex.arg_mul_cos_add_sin_mul_I_eq_toIocMod hr]
    refine ⟨toIocDiv Real.two_pi_pos (-π) α, ?_⟩
    rw [toIocMod, zsmul_eq_mul]
  rw [cone, h1, hk, hG.sub_int_mul_eq]

theorem cone_e {G : ℝ → ℝ} (hG : Function.Periodic G (2 * π)) (α : ℝ) : cone G (e α) = G α := by
  have := cone_smul_e hG zero_le_one α
  rwa [one_smul, one_mul] at this

theorem cone_sub (G H : ℝ → ℝ) (z : ℝ²) : cone (fun α => G α - H α) z = cone G z - cone H z := by
  simp only [cone]
  ring

/-- On a line at distance `d > 0` from the origin. -/
theorem line_polar (β u : ℝ) {d : ℝ} (hd : 0 < d) :
    d • e β + u • e (β + π / 2) = √(d ^ 2 + u ^ 2) • e (β + Real.arctan (u / d)) := by
  have hs : 0 < d ^ 2 + u ^ 2 := by positivity
  have h1 : √(1 + (u / d) ^ 2) = √(d ^ 2 + u ^ 2) / d := by
    rw [show 1 + (u / d) ^ 2 = (d ^ 2 + u ^ 2) / d ^ 2 by field_simp, Real.sqrt_div hs.le, Real.sqrt_sq hd.le]
  have h0 : √(d ^ 2 + u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hc : √(d ^ 2 + u ^ 2) * Real.cos (Real.arctan (u / d)) = d := by
    rw [Real.cos_arctan, h1]
    field_simp
  have hs' : √(d ^ 2 + u ^ 2) * Real.sin (Real.arctan (u / d)) = u := by
    rw [Real.sin_arctan, h1]
    field_simp
  rw [← J_e]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, J_zero_coord, smul_eq_mul, Real.cos_add]
    linear_combination (-(Real.cos β)) * hc + Real.sin β * hs'
  · simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, J_one_coord, smul_eq_mul, Real.sin_add]
    linear_combination (-(Real.sin β)) * hc - Real.cos β * hs'

theorem slope_bound {ω L d x : ℝ} (hd : 0 < d) :
    |x / √(d ^ 2 + x ^ 2)| * ω + √(d ^ 2 + x ^ 2) * L * |1 / d / (1 + (x / d) ^ 2)| ≤ √(ω ^ 2 + L ^ 2) := by
  have hs : 0 < d ^ 2 + x ^ 2 := by positivity
  set r := √(d ^ 2 + x ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hs
  have hr2 : r ^ 2 = d ^ 2 + x ^ 2 := Real.sq_sqrt hs.le
  have h1 : |1 / d / (1 + (x / d) ^ 2)| = d / r ^ 2 := by
    rw [hr2, abs_of_pos (by positivity)]
    field_simp
  rw [h1, abs_div, abs_of_pos hr0]
  apply Real.le_sqrt_of_sq_le
  have h2 : |x| / r * ω + r * L * (d / r ^ 2) = (|x| * ω + d * L) / r := by
    field_simp
  rw [h2, div_pow, div_le_iff₀ (by positivity), hr2]
  nlinarith [sq_nonneg (|x| * L - d * ω), sq_abs x]

/-- The bound along a line at distance `d > 0`, in one direction. -/
theorem line_le {G : ℝ → ℝ} {ω L : ℝ} (hω : ∀ x, |G x| ≤ ω) (hL : ∀ x y, |G x - G y| ≤ L * |x - y|) (hL0 : 0 ≤ L) (β : ℝ) {d : ℝ} (hd : 0 < d)
    {a b : ℝ} (hab : a ≤ b) :
    √(d ^ 2 + b ^ 2) * G (β + Real.arctan (b / d)) ≤ √(d ^ 2 + a ^ 2) * G (β + Real.arctan (a / d)) + √(ω ^ 2 + L ^ 2) * (b - a) := by
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans (hω 0)
  have hGc : Continuous G := by
    have : LipschitzWith L.toNNReal G := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]
      exact hL x y
    exact this.continuous
  set r : ℝ → ℝ := fun u => √(d ^ 2 + u ^ 2) with hrdef
  set A : ℝ → ℝ := fun u => β + Real.arctan (u / d) with hAdef
  have hpos : ∀ u, 0 < d ^ 2 + u ^ 2 := fun u => by positivity
  have hrc : Continuous r := by fun_prop
  have hAc : Continuous A := by fun_prop
  have hdr : ∀ x, HasDerivAt r (x / √(d ^ 2 + x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => d ^ 2 + u ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (d ^ 2)
    convert h1.sqrt (hpos x).ne' using 1
    field_simp
  have hdA : ∀ x, HasDerivAt A (1 / d / (1 + (x / d) ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => u / d) (1 / d) x := (hasDerivAt_id x).div_const d
    refine (h1.arctan.const_add β).congr_deriv ?_
    rw [mul_comm, ← div_eq_mul_one_div]
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := fun u => r u * G (A u)) (a := a) (b := b)
    (hrc.mul (hGc.comp hAc)).continuousOn (B := fun u => r a * G (A a) + √(ω ^ 2 + L ^ 2) * (u - a)) (B' := fun _ => √(ω ^ 2 + L ^ 2))
    (by simp) (by fun_prop) ?_ ?_ (Set.right_mem_Icc.2 hab)
  · exact key
  · intro x _
    have h1 : HasDerivAt (fun u => r a * G (A a) + √(ω ^ 2 + L ^ 2) * (u - a)) (√(ω ^ 2 + L ^ 2)) x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul (√(ω ^ 2 + L ^ 2))).const_add (r a * G (A a))
    exact h1.hasDerivWithinAt
  · intro x _ c hc
    apply Eventually.frequently
    have hlim : Tendsto (fun z => |slope r x z| * ω + r x * L * |slope A x z|) (𝓝[>] x)
        (𝓝 (|x / √(d ^ 2 + x ^ 2)| * ω + r x * L * |1 / d / (1 + (x / d) ^ 2)|)) := by
      have t1 := ((hasDerivAt_iff_tendsto_slope.1 (hdr x)).mono_left (nhdsWithin_mono x (show Set.Ioi x ⊆ {x}ᶜ from fun z hz h => (Set.mem_Ioi.1 hz).ne' (Set.mem_singleton_iff.1 h)))).abs
      have t2 := ((hasDerivAt_iff_tendsto_slope.1 (hdA x)).mono_left (nhdsWithin_mono x (show Set.Ioi x ⊆ {x}ᶜ from fun z hz h => (Set.mem_Ioi.1 hz).ne' (Set.mem_singleton_iff.1 h)))).abs
      exact (t1.mul_const ω).add (t2.const_mul (r x * L))
    have hlt := lt_of_le_of_lt (slope_bound (ω := ω) (L := L) (x := x) hd) hc
    filter_upwards [hlim.eventually_lt_const hlt, self_mem_nhdsWithin] with z hz hxz
    have hxz : 0 < z - x := sub_pos.2 hxz
    refine lt_of_le_of_lt ?_ hz
    rw [slope_def_field, slope_def_field, slope_def_field, abs_div, abs_div, abs_of_pos hxz, div_le_iff₀ hxz]
    have e1 : (|r z - r x| / (z - x) * ω + r x * L * (|A z - A x| / (z - x))) * (z - x) = |r z - r x| * ω + r x * (L * |A z - A x|) := by
      field_simp
    rw [e1]
    have hrx : 0 ≤ r x := Real.sqrt_nonneg _
    have b1 : (r z - r x) * G (A z) ≤ |r z - r x| * ω :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hω _) (abs_nonneg _))
    have b2 : r x * (G (A z) - G (A x)) ≤ r x * (L * |A z - A x|) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hL _ _)) hrx
    calc r z * G (A z) - r x * G (A x) = (r z - r x) * G (A z) + r x * (G (A z) - G (A x)) := by ring
      _ ≤ _ := add_le_add b1 b2

theorem line_abs_le {G : ℝ → ℝ} {ω L : ℝ} (hω : ∀ x, |G x| ≤ ω) (hL : ∀ x y, |G x - G y| ≤ L * |x - y|) (hL0 : 0 ≤ L) (β : ℝ) {d : ℝ} (hd : 0 < d)
    (a b : ℝ) :
    |√(d ^ 2 + b ^ 2) * G (β + Real.arctan (b / d)) - √(d ^ 2 + a ^ 2) * G (β + Real.arctan (a / d))| ≤ √(ω ^ 2 + L ^ 2) * |b - a| := by
  have hω' : ∀ x, |(fun t => -G t) x| ≤ ω := fun x => by rw [abs_neg]; exact hω x
  have hL' : ∀ x y, |(fun t => -G t) x - (fun t => -G t) y| ≤ L * |x - y| := fun x y => by
    rw [show (fun t => -G t) x - (fun t => -G t) y = -(G x - G y) by ring, abs_neg]
    exact hL x y
  rcases le_total a b with h | h
  · have h1 := line_le hω hL hL0 β hd h
    have h2 := line_le hω' hL' hL0 β hd h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith
  · have h1 := line_le hω hL hL0 β hd h
    have h2 := line_le hω' hL' hL0 β hd h
    rw [abs_sub_comm b a, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith

/-- `v = ⟨v, e β⟩ e β + ⟨v, e(β + 90°)⟩ e(β + 90°)`. -/
theorem decompose (β : ℝ) (v : ℝ²) : v = (inner ℝ v (e β) : ℝ) • e β + (inner ℝ v (e (β + π / 2)) : ℝ) • e (β + π / 2) := by
  have h := Real.sin_sq_add_cos_sq β
  apply ext2
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (-(v 0)) * h
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (-(v 1)) * h

/-- **The gradient bound of 8.1 without a gradient.** -/
theorem abs_cone_sub_le {G : ℝ → ℝ} {ω L : ℝ} (hG : Function.Periodic G (2 * π)) (hω : ∀ x, |G x| ≤ ω) (hL : ∀ x y, |G x - G y| ≤ L * |x - y|)
    (hL0 : 0 ≤ L) (p q : ℝ²) : |cone G p - cone G q| ≤ √(ω ^ 2 + L ^ 2) * dist p q := by
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans (hω 0)
  by_cases hpq : p = q
  · simp [hpq]
  have hn : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hpq)
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖p - q‖⁻¹ • (p - q)) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  have hd1 : p - q = ‖p - q‖ • e γ := by rw [← hγ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  -- the frame in which the line `pq` has the direction `e(β + 90°)`
  have main : ∀ β : ℝ, ∀ s : ℝ, p - q = s • e (β + π / 2) → 0 ≤ (inner ℝ p (e β) : ℝ) → |cone G p - cone G q| ≤ √(ω ^ 2 + L ^ 2) * dist p q := by
    intro β s hs h0
    have hsd : dist p q = |s| := by rw [dist_eq_norm, hs, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
    have hdq : (inner ℝ q (e β) : ℝ) = inner ℝ p (e β) := by
      have h1 : (inner ℝ (p - q) (e β) : ℝ) = 0 := by
        rw [hs, inner_smul_left, inner_e_e, show β + π / 2 - β = π / 2 by ring, Real.cos_pi_div_two, mul_zero]
      rw [inner_sub_left] at h1
      linarith
    have hdu : (inner ℝ p (e (β + π / 2)) : ℝ) - inner ℝ q (e (β + π / 2)) = s := by
      rw [← inner_sub_left, hs, inner_smul_left, inner_e_e, sub_self, Real.cos_zero]
      simp
    have hp := decompose β p
    have hq := decompose β q
    rw [hdq] at hq
    set d : ℝ := inner ℝ p (e β)
    set a : ℝ := inner ℝ p (e (β + π / 2))
    set b : ℝ := inner ℝ q (e (β + π / 2))
    rcases h0.eq_or_lt with h0 | h0
    · -- the line goes through the origin
      rw [← h0, zero_smul, zero_add] at hp hq
      have hle : ω ≤ √(ω ^ 2 + L ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg L])
      have hval : ∀ t : ℝ, ∃ x, |x| ≤ ω ∧ ∃ y, |y| ≤ ω ∧ cone G (t • e (β + π / 2)) = if 0 ≤ t then t * x else -t * y := by
        intro t
        refine ⟨G (β + π / 2), hω _, G (β + π / 2 + π), hω _, ?_⟩
        split_ifs with ht
        · exact cone_smul_e hG ht _
        · rw [show t • e (β + π / 2) = (-t) • e (β + π / 2 + π) by rw [e_add_pi, smul_neg, neg_smul, neg_neg]]
          exact cone_smul_e hG (by linarith) _
      have hcp : cone G (a • e (β + π / 2)) = if 0 ≤ a then a * G (β + π / 2) else -a * G (β + π / 2 + π) := by
        split_ifs with ht
        · exact cone_smul_e hG ht _
        · rw [show a • e (β + π / 2) = (-a) • e (β + π / 2 + π) by rw [e_add_pi, smul_neg, neg_smul, neg_neg]]
          exact cone_smul_e hG (by linarith) _
      have hcq : cone G (b • e (β + π / 2)) = if 0 ≤ b then b * G (β + π / 2) else -b * G (β + π / 2 + π) := by
        split_ifs with ht
        · exact cone_smul_e hG ht _
        · rw [show b • e (β + π / 2) = (-b) • e (β + π / 2 + π) by rw [e_add_pi, smul_neg, neg_smul, neg_neg]]
          exact cone_smul_e hG (by linarith) _
      clear hval
      rw [hsd, hp, hq, hcp, hcq, ← hdu]
      have g1 := abs_le.1 (hω (β + π / 2))
      have g2 := abs_le.1 (hω (β + π / 2 + π))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
      split_ifs with h1 h2 h2
      · rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hω _) (abs_nonneg _)
      · rw [abs_of_nonneg (by linarith : 0 ≤ a - b), abs_le]
        constructor <;> nlinarith
      · rw [abs_of_nonpos (by linarith : a - b ≤ 0), abs_le]
        constructor <;> nlinarith
      · rw [show -a * G (β + π / 2 + π) - -b * G (β + π / 2 + π) = -((a - b) * G (β + π / 2 + π)) by ring, abs_neg, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hω _) (abs_nonneg _)
    · rw [hsd, ← hdu, hp, hq, line_polar β a h0, line_polar β b h0, cone_smul_e hG (Real.sqrt_nonneg _), cone_smul_e hG (Real.sqrt_nonneg _)]
      exact line_abs_le hω hL hL0 β h0 b a
  rcases le_total 0 (inner ℝ p (e (γ - π / 2)) : ℝ) with h | h
  · exact main (γ - π / 2) ‖p - q‖ (by rw [sub_add_cancel]; exact hd1) h
  · refine main (γ - π / 2 + π) (-‖p - q‖) ?_ ?_
    · rw [show γ - π / 2 + π + π / 2 = γ + π by ring, e_add_pi, smul_neg, neg_smul, neg_neg]
      exact hd1
    · rw [e_add_pi, inner_neg_right]
      linarith

theorem lipschitz_cone {G : ℝ → ℝ} {ω L : ℝ} (hG : Function.Periodic G (2 * π)) (hω : ∀ x, |G x| ≤ ω) (hL : ∀ x y, |G x - G y| ≤ L * |x - y|)
    (hL0 : 0 ≤ L) : LipschitzWith (√(ω ^ 2 + L ^ 2)).toNNReal (cone G) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact abs_cone_sub_le hG hω hL hL0 p q

end

end E99Hoop
