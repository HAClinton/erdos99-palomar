module

public import E99Hoop.Wall.Statements

@[expose] public section

/-!
# Slides along the wall (Lemma 4.3 (a) of the text)

At a good tilt the heights of the lattice vectors are dense in `ℝ`: they are a subgroup of `ℝ` that isn't cyclic (`AddSubgroup.dense_or_cyclic`).

* `exists_latVec_height_small`: a lattice vector with height in `(0, δ)`.
* `slides`: for `ε > 0` there is `S` such that for every vector `v` a slide `t ∈ [0, S]` along the wall brings the lattice within `ε` of `v`.
* `slides_from`: the same with `t ∈ [t₀, t₀ + S]`.
* `slides_near`: the same `S` serves all tilts near `τ`, with `2ε` for `ε` (Lemma 4.3 (b), for every near tilt, good or not).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

namespace Slides

/-- The heights of the lattice vectors. -/
def heights (τ : ℝ) : AddSubgroup ℝ where
  carrier := {y | ∃ v ∈ latVec τ, v 1 = y}
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨u, hu, rfl⟩
    exact ⟨v + u, add_mem hv hu, rfl⟩
  neg_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-v, neg_mem hv, rfl⟩

theorem mem_heights {τ y : ℝ} : y ∈ heights τ ↔ ∃ v ∈ latVec τ, v 1 = y := Iff.rfl

theorem e_mem (τ : ℝ) : e τ ∈ latVec τ := ⟨1, 0, by simp⟩

theorem e_mem' (τ : ℝ) : e (τ + π / 3) ∈ latVec τ := ⟨0, 1, by simp⟩

theorem zsmul_coord (n : ℤ) (v : ℝ²) (i : Fin 2) : (n • v) i = n * v i := by
  rw [← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, smul_eq_mul]

theorem e_ne_zero (τ : ℝ) : e τ ≠ 0 := by
  intro h
  have h1 := norm_e τ
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem dense_heights {τ : ℝ} (hτ : GoodTilt τ) : Dense (heights τ : Set ℝ) := by
  rcases AddSubgroup.dense_or_cyclic (heights τ) with h | ⟨g, hg⟩
  · exact h
  exfalso
  have h1 : e τ 1 ∈ heights τ := ⟨_, e_mem τ, rfl⟩
  have h2 : e (τ + π / 3) 1 ∈ heights τ := ⟨_, e_mem' τ, rfl⟩
  obtain ⟨m, hm'⟩ := hg ⟨_, h1⟩
  obtain ⟨n, hn'⟩ := hg ⟨_, h2⟩
  have hm : m • (g : ℝ) = e τ 1 := congrArg Subtype.val hm'
  have hn : n • (g : ℝ) = e (τ + π / 3) 1 := congrArg Subtype.val hn'
  rw [zsmul_eq_mul] at hm hn
  have h3 : ((n : ℝ) • e τ + ((-m : ℤ) : ℝ) • e (τ + π / 3) : ℝ²) = 0 := by
    refine hτ _ ⟨n, -m, rfl⟩ ?_
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ← hm, ← hn, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h4 : ((n : ℝ) • e τ + ((-m : ℤ) : ℝ) • e (τ + π / 3) : ℝ²) = (0 : ℝ) • e τ + (0 : ℝ) • e (τ + π / 3) := by
    rw [h3]
    simp
  obtain ⟨-, h5⟩ := lat_coord_unique h4
  have h6 : (m : ℝ) = 0 := by
    push_cast at h5
    linarith
  rw [h6, zero_mul] at hm
  exact e_ne_zero τ (hτ _ (e_mem τ) hm.symm)

/-- **At a good tilt there are lattice vectors of arbitrarily small positive height.** -/
theorem exists_latVec_height_small {τ : ℝ} (hτ : GoodTilt τ) {δ : ℝ} (hδ : 0 < δ) : ∃ l ∈ latVec τ, 0 < l 1 ∧ l 1 < δ := by
  obtain ⟨y, hy, h1, h2⟩ := (dense_heights hτ).exists_between hδ
  obtain ⟨l, hl, rfl⟩ := hy
  exact ⟨l, hl, h1, h2⟩

theorem abs_coord_le (v : ℝ²) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h

/-- Every vector is within 2 of a lattice vector. -/
theorem exists_near (τ : ℝ) (v : ℝ²) : ∃ l ∈ latVec τ, ‖v + l‖ ≤ 2 := by
  obtain ⟨p, hp, hz⟩ := exists_cell τ 0 v
  refine ⟨-p, neg_mem ?_, ?_⟩
  · have h := mem_unitLattice_iff_sub.1 hp
    rwa [sub_zero] at h
  · rw [← sub_eq_add_neg, ← dist_eq_norm]
    exact dist_of_mem_cell hz

/-- The core, in coordinates. -/
theorem slides_coord {τ : ℝ} (hτ : GoodTilt τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ v : ℝ², ∃ l ∈ latVec τ, 0 ≤ (v + l) 0 ∧ (v + l) 0 ≤ S ∧ |(v + l) 1| ≤ ε := by
  obtain ⟨d, hd, hd0, hd1⟩ := exists_latVec_height_small hτ (half_pos hε)
  set R : ℝ := 2 + (2 / d 1 + 1) * |d 0| with hR
  have hR0 : 2 ≤ R := by
    have : 0 ≤ (2 / d 1 + 1) * |d 0| := by positivity
    linarith
  set m : ℤ := ⌈2 * R⌉ with hm
  have hm1 : 2 * R ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < 2 * R + 1 := Int.ceil_lt_add_one _
  have hm0 : (0 : ℝ) < m := by linarith
  -- a lattice vector with nearly no height and at least `R` along the wall
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c ∈ latVec τ, 1 / 2 ≤ c 0 ∧ |c 1| ≤ ε / (2 * m) := by
    obtain ⟨c, hc, h1, h2⟩ := exists_latVec_height_small hτ (show 0 < min (1 / 2) (ε / (2 * m)) by positivity)
    have h3 := lt_min_iff.1 h2
    have h4 : c ≠ 0 := fun h => by
      rw [h] at h1
      exact lt_irrefl _ h1
    have h5 := one_le_norm_of_mem_latVec hc h4
    have h6 : 1 ≤ c 0 ^ 2 + c 1 ^ 2 := by
      rw [← norm_sq_eq]
      nlinarith
    have h7 : (1 / 2) ^ 2 ≤ c 0 ^ 2 := by nlinarith
    rcases le_total 0 (c 0) with h | h
    · exact ⟨c, hc, by nlinarith, by rw [abs_of_pos h1]; exact h3.2.le⟩
    · refine ⟨-c, neg_mem hc, ?_, ?_⟩
      · rw [PiLp.neg_apply]
        nlinarith
      · rw [PiLp.neg_apply, abs_neg, abs_of_pos h1]
        exact h3.2.le
  refine ⟨R + m * c 0, by positivity, fun v => ?_⟩
  obtain ⟨l, hl, hvl⟩ := exists_near τ v
  have a0 := abs_le.1 ((abs_coord_le (v + l) 0).trans hvl)
  have a1 := abs_le.1 ((abs_coord_le (v + l) 1).trans hvl)
  set k : ℤ := -⌊(v + l) 1 / d 1⌋ with hk
  have k1 : ((-k : ℤ) : ℝ) ≤ (v + l) 1 / d 1 := by
    rw [hk, neg_neg]
    exact Int.floor_le _
  have k2 : (v + l) 1 / d 1 < ((-k : ℤ) : ℝ) + 1 := by
    rw [hk, neg_neg]
    exact Int.lt_floor_add_one _
  push_cast at k1 k2
  have k3 : -k * d 1 ≤ (v + l) 1 := (le_div_iff₀ hd0).1 k1
  have k4 : (v + l) 1 < (-k + 1) * d 1 := (div_lt_iff₀ hd0).1 k2
  have k5 : |(k : ℝ)| ≤ 2 / d 1 + 1 := by
    have b1 : (v + l) 1 / d 1 ≤ 2 / d 1 := div_le_div_of_nonneg_right a1.2 hd0.le
    have b2 : -(2 / d 1) ≤ (v + l) 1 / d 1 := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right a1.1 hd0.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have k6 : |(k : ℝ) * d 0| ≤ (2 / d 1 + 1) * |d 0| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right k5 (abs_nonneg _)
  have k7 := abs_le.1 k6
  have c2 : |(m : ℝ) * c 1| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos hm0]
    calc (m : ℝ) * |c 1| ≤ m * (ε / (2 * m)) := mul_le_mul_of_nonneg_left hc1 hm0.le
      _ = ε / 2 := by field_simp
  have c3 := abs_le.1 c2
  have c4 : R ≤ m * c 0 := by nlinarith
  refine ⟨l + (k • d + m • c), add_mem hl (add_mem (zsmul_mem hd k) (zsmul_mem hc m)), ?_⟩
  have e0 : ∀ i, (v + (l + (k • d + m • c))) i = (v + l) i + (k * d i + m * c i) := by
    intro i
    simp only [PiLp.add_apply, zsmul_coord]
    ring
  rw [e0, e0]
  refine ⟨by linarith [a0.1, k7.1], by linarith [a0.2, k7.2], abs_le.2 ⟨by linarith [c3.1], by linarith [c3.2]⟩⟩

end Slides

open Slides

/-- **Lemma 4.3 (a)**: at a good tilt slides along the wall of length at most `S` bring the lattice within `ε` of any position. -/
theorem slides {τ : ℝ} (hτ : GoodTilt τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ v : ℝ², ∃ t : ℝ, 0 ≤ t ∧ t ≤ S ∧ ∃ l ∈ latVec τ, ‖(!₂[t, 0] : ℝ²) - v - l‖ ≤ ε := by
  obtain ⟨S, hS, h⟩ := slides_coord hτ hε
  refine ⟨S, hS, fun v => ?_⟩
  obtain ⟨l, hl, h0, h1, h2⟩ := h v
  refine ⟨(v + l) 0, h0, h1, l, hl, ?_⟩
  have h3 : ‖(!₂[(v + l) 0, 0] : ℝ²) - v - l‖ ^ 2 = |(v + l) 1| ^ 2 := by
    rw [norm_sq_eq, sq_abs]
    simp
    ring
  rw [(sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 h3]
  exact h2

/-- The same with slides in `[t₀, t₀ + S]`, for any `t₀`. -/
theorem slides_from {τ : ℝ} (hτ : GoodTilt τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (t₀ : ℝ) (v : ℝ²), ∃ t : ℝ, t₀ ≤ t ∧ t ≤ t₀ + S ∧ ∃ l ∈ latVec τ, ‖(!₂[t, 0] : ℝ²) - v - l‖ ≤ ε := by
  obtain ⟨S, hS, h⟩ := slides hτ hε
  refine ⟨S, hS, fun t₀ v => ?_⟩
  obtain ⟨t, h0, h1, l, hl, h2⟩ := h (v - !₂[t₀, 0])
  refine ⟨t₀ + t, by linarith, by linarith, l, hl, ?_⟩
  have h3 : (!₂[t₀ + t, 0] : ℝ²) - v - l = !₂[t, 0] - (v - !₂[t₀, 0]) - l := by
    apply ext2
    · simp
      ring
    · simp
  rw [h3]
  exact h2

/-- A turn by a small angle moves a vector little. -/
theorem norm_rot_sub_le (θ : ℝ) (v : ℝ²) : ‖rot θ v - v‖ ≤ |θ| * ‖v‖ := by
  have h1 : ‖rot θ v - v‖ ^ 2 = (2 - 2 * Real.cos θ) * ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp only [rot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  have h2 : 2 - 2 * Real.cos θ ≤ θ ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have h3 : ‖rot θ v - v‖ ^ 2 ≤ (|θ| * ‖v‖) ^ 2 := by
    rw [h1, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3

/-- **Lemma 4.3 (b)**, for all near tilts: one length `S` of slides serves every tilt `τ'` near the good tilt `τ`. -/
theorem slides_near {τ : ℝ} (hτ : GoodTilt τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∃ η > 0, ∀ τ' : ℝ, |τ' - τ| ≤ η → ∀ (t₀ : ℝ) (v : ℝ²), ∃ t : ℝ, t₀ ≤ t ∧ t ≤ t₀ + S ∧
      ∃ l ∈ latVec τ', ‖(!₂[t, 0] : ℝ²) - v - l‖ ≤ ε := by
  obtain ⟨S, hS, h⟩ := slides hτ (half_pos hε)
  have hP : 0 < S + 2 + ε := by linarith
  refine ⟨S, hS, ε / 2 / (S + 2 + ε), by positivity, fun τ' hτ' t₀ v => ?_⟩
  obtain ⟨l₀, hl₀, hv⟩ := exists_near τ' (v - !₂[t₀, 0])
  set v₁ := v - !₂[t₀, 0] + l₀ with hv₁
  obtain ⟨t, h0, h1, l, hl, h2⟩ := h v₁
  have ht : ‖(!₂[t, 0] : ℝ²)‖ = t := by
    refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
    rw [norm_sq_eq]
    simp
  have hl1 : ‖l‖ ≤ S + 2 + ε := by
    have h3 : l = !₂[t, 0] - v₁ - (!₂[t, 0] - v₁ - l) := by abel
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (!₂[t, 0] : ℝ²) v₁
    linarith
  have hl' : rot (τ' - τ) l ∈ latVec τ' := by
    obtain ⟨a, b, rfl⟩ := hl
    refine ⟨a, b, ?_⟩
    rw [rot_add, rot_smul, rot_smul, rot_e, rot_e]
    congr 3 <;> ring
  refine ⟨t₀ + t, by linarith, by linarith, rot (τ' - τ) l + l₀, add_mem hl' hl₀, ?_⟩
  have h4 : (!₂[t₀ + t, 0] : ℝ²) - v - (rot (τ' - τ) l + l₀) = (!₂[t, 0] - v₁ - l) - (rot (τ' - τ) l - l) := by
    have h5 : (!₂[t₀ + t, 0] : ℝ²) = !₂[t₀, 0] + !₂[t, 0] := by apply ext2 <;> simp
    rw [h5, hv₁]
    abel
  rw [h4]
  have h6 : ‖rot (τ' - τ) l - l‖ ≤ ε / 2 := by
    refine (norm_rot_sub_le _ _).trans ?_
    calc |τ' - τ| * ‖l‖ ≤ ε / 2 / (S + 2 + ε) * (S + 2 + ε) := mul_le_mul hτ' hl1 (norm_nonneg _) (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ hP.ne'
  linarith [norm_sub_le (!₂[t, 0] - v₁ - l) (rot (τ' - τ) l - l)]

end

end E99Hoop
