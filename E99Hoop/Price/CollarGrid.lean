module

public import E99Hoop.Price.CollarStatement
public import E99Hoop.Price.Coords
public import E99Hoop.Dens.Coord

@[expose] public section

/-!
# Slabs: area, scaling, and a grid of disks (helper COLLAR of Lean push HPRICE)

* `volume_slab`: the slab of half length `l` between the levels `a` and `c` has area `2 l (c - a)`.
* `inv_smul_mem_slab`: a point of the slab scaled up by `R` about `o` comes from a point of the slab.
* `exists_grid`: for a shape `(l, a, c)` and `κ` there is a number `K`, the same for every position and size `ρ`, and `K²` centres in the slab, such that
  the disks of radius `κρ` round them lie in the slab wider by `κρ`, each centre after the first is within `κρ/2` of an earlier one, and every point of
  the slab is within `κρ/2` of a centre.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Price.Col

noncomputable section

theorem isClosed_slab (x : ℝ²) (φ l a c : ℝ) : IsClosed (slab x φ l a c) := by
  have h1 : Continuous fun z : ℝ² => (inner ℝ (z - x) (e φ) : ℝ) := (continuous_id.sub continuous_const).inner continuous_const
  have h2 : Continuous fun z : ℝ² => (inner ℝ (z - x) (e (φ + π / 2)) : ℝ) := (continuous_id.sub continuous_const).inner continuous_const
  exact (isClosed_le h1.abs continuous_const).inter ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))

/-- The area of a slab. -/
theorem volume_slab (x : ℝ²) (φ : ℝ) {l a c : ℝ} (hl : 0 ≤ l) (hac : a ≤ c) : volume.real (slab x φ l a c) = 2 * l * (c - a) := by
  obtain ⟨τ, hτ⟩ := Dens.exists_frame (norm_e (φ + π / 2))
  have h0 : (inner ℝ (e (φ + π / 2)) (e φ) : ℝ) = 0 := by
    rw [inner_e_e, add_sub_cancel_left, Real.cos_pi_div_two]
  have h1 := hτ.expand (e φ)
  rw [h0, zero_smul, add_zero] at h1
  have h2 : |(inner ℝ τ (e φ) : ℝ)| = 1 := by
    have := congrArg norm h1
    rw [norm_smul, hτ.norm_left, norm_e, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  have h3 : ∀ v : ℝ², |(inner ℝ v (e φ) : ℝ)| = |(inner ℝ v τ : ℝ)| := by
    intro v
    rw [h1, real_inner_smul_right, abs_mul, h2, one_mul]
  have h4 : (fun p : ℝ × ℝ => x + (p.1 • τ + p.2 • e (φ + π / 2))) ⁻¹' slab x φ l a c = Set.Icc (-l) l ×ˢ Set.Icc a c := by
    ext p
    rw [Set.mem_preimage, slab, Set.mem_ofPred_eq, add_sub_cancel_left, h3, hτ.inner_left, hτ.inner_right, abs_le]
    rfl
  have h5 := (hτ.mp_add x).measure_preimage (isClosed_slab x φ l a c).measurableSet.nullMeasurableSet
  rw [h4, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc] at h5
  rw [measureReal_def, ← h5, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Points of the scaled slab come from points of the slab. -/
theorem inv_smul_mem_slab {o x z : ℝ²} {φ l a c R : ℝ} (hR : 0 < R) (h : z ∈ slab (o + R • x) φ (R * l) (R * a) (R * c)) :
    R⁻¹ • (z - o) ∈ slab x φ l a c := by
  have h1 : z - (o + R • x) = R • (R⁻¹ • (z - o) - x) := by
    rw [smul_sub, smul_inv_smul₀ hR.ne']
    abel
  rw [slab, Set.mem_ofPred_eq, h1, real_inner_smul_left, real_inner_smul_left, abs_mul, abs_of_pos hR] at h
  exact ⟨le_of_mul_le_mul_left h.1 hR, le_of_mul_le_mul_left h.2.1 hR, le_of_mul_le_mul_left h.2.2 hR⟩

/-- Rounding down to a multiple of `b / K` below `b`. -/
theorem exists_round {b t : ℝ} {K : ℕ} (hb : 0 < b) (hK : 0 < K) (h0 : 0 ≤ t) (h1 : t ≤ b) : ∃ m < K, |t - b / K * (m : ℝ)| ≤ b / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hd : 0 < b / K := by positivity
  rcases h1.lt_or_eq with h1 | h1
  · refine ⟨⌊t / (b / K)⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hd]
      rwa [mul_div_cancel₀ _ hK'.ne']
    · have h2 := Nat.floor_le (show 0 ≤ t / (b / K) by positivity)
      have h3 := Nat.lt_floor_add_one (t / (b / K))
      rw [le_div_iff₀ hd] at h2
      rw [div_lt_iff₀ hd] at h3
      rw [abs_le]
      constructor <;> nlinarith
  · refine ⟨K - 1, by omega, ?_⟩
    have h2 : ((K - 1 : ℕ) : ℝ) = K - 1 := by
      rw [Nat.cast_sub hK, Nat.cast_one]
    have h3 : t - b / K * ((K - 1 : ℕ) : ℝ) = b / K := by
      rw [h2, h1]
      field_simp
      ring
    rw [h3, abs_of_pos hd]

/-- **The grid.** -/
theorem exists_grid {l a c κ : ℝ} (hl : 0 < l) (hac : a < c) (hκ : 0 < κ) : ∃ N : ℕ, ∀ (x : ℝ²) (φ ρ : ℝ), 0 < ρ → ∃ y : ℕ → ℝ²,
    (∀ j < N, Metric.closedBall (y j) (κ * ρ) ⊆ slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ)) ∧
    (∀ j < N, 0 < j → ∃ i < j, dist (y i) (y j) ≤ κ * ρ / 2) ∧
    ∀ z ∈ slab x φ (l * ρ) (a * ρ) (c * ρ), ∃ j < N, dist z (y j) ≤ κ * ρ / 2 := by
  have hb : 0 < c - a := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * l + (c - a)) * 2 / κ)
  have hK' : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hK'
  have hs : 2 * l / K + (c - a) / K ≤ κ / 2 := by
    rw [div_lt_iff₀ hκ] at hK
    rw [← add_div, div_le_iff₀ hK']
    linarith
  have hd1 : 0 < 2 * l / K := by positivity
  have hd2 : 0 < (c - a) / K := by positivity
  have hm1 : ∀ m : ℕ, m < K → 2 * l / K * (m : ℝ) ≤ 2 * l := by
    intro m hm
    have : (m : ℝ) ≤ K := by exact_mod_cast hm.le
    calc 2 * l / K * (m : ℝ) ≤ 2 * l / K * K := mul_le_mul_of_nonneg_left this hd1.le
      _ = 2 * l := div_mul_cancel₀ _ hK'.ne'
  have hm2 : ∀ m : ℕ, m < K → (c - a) / K * (m : ℝ) ≤ c - a := by
    intro m hm
    have : (m : ℝ) ≤ K := by exact_mod_cast hm.le
    calc (c - a) / K * (m : ℝ) ≤ (c - a) / K * K := mul_le_mul_of_nonneg_left this hd2.le
      _ = c - a := div_mul_cancel₀ _ hK'.ne'
  refine ⟨K * K, fun x φ ρ hρ => ?_⟩
  let u : ℕ → ℝ := fun m => (-l + 2 * l / K * (m : ℝ)) * ρ
  let v : ℕ → ℝ := fun m => (a + (c - a) / K * (m : ℝ)) * ρ
  refine ⟨fun j => pt x φ (u (j / K)) (v (j % K)), fun j hj z hz => ?_, fun j hj hj0 => ?_, fun z hz => ?_⟩
  · have h1 : j / K < K := Nat.div_lt_of_lt_mul hj
    have h2 : j % K < K := Nat.mod_lt _ hK0
    rw [Metric.mem_closedBall] at hz
    have h3 := (abs_pos_sub_le x φ _ _).trans hz
    have h4 := (abs_lvl_sub_le x φ _ _).trans hz
    rw [pos_pt] at h3
    rw [lvl_pt] at h4
    rw [abs_le] at h3 h4
    have h9 : 0 ≤ 2 * l / K * ((j / K : ℕ) : ℝ) := by positivity
    have h10 : 0 ≤ (c - a) / K * ((j % K : ℕ) : ℝ) := by positivity
    have h5 : -l * ρ ≤ u (j / K) := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    have h6 : u (j / K) ≤ l * ρ := mul_le_mul_of_nonneg_right (by linarith [hm1 _ h1]) hρ.le
    have h7 : a * ρ ≤ v (j % K) := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    have h8 : v (j % K) ≤ c * ρ := mul_le_mul_of_nonneg_right (by linarith [hm2 _ h2]) hρ.le
    rw [mem_slab, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · by_cases h1 : j % K = 0
    · have h2 : K ≤ j := Nat.le_of_dvd hj0 (Nat.dvd_of_mod_eq_zero h1)
      refine ⟨j - K, by omega, (dist_le_pos_lvl x φ _ _).trans ?_⟩
      have h3 : j / K = (j - K) / K + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel h2, Nat.add_div_right _ hK0]
      have h4 : j % K = (j - K) % K := by
        conv_lhs => rw [← Nat.sub_add_cancel h2, Nat.add_mod_right]
      simp only [pos_pt, lvl_pt]
      rw [h3, h4, sub_self, abs_zero, add_zero]
      have h5 : u ((j - K) / K) - u ((j - K) / K + 1) = -(2 * l / K * ρ) := by
        simp only [u]
        push_cast
        ring
      rw [h5, abs_neg, abs_of_pos (by positivity)]
      nlinarith
    · refine ⟨j - 1, by omega, (dist_le_pos_lvl x φ _ _).trans ?_⟩
      have h2 : j = K * (j / K) + j % K := (Nat.div_add_mod j K).symm
      have h2' := Nat.mod_lt j hK0
      have h6 : j - 1 = j % K - 1 + K * (j / K) := by omega
      have h3 : (j - 1) / K = j / K := by
        rw [h6, Nat.add_mul_div_left _ _ hK0, Nat.div_eq_of_lt (by omega), zero_add]
      have h4 : (j - 1) % K = j % K - 1 := by
        conv_lhs => rw [h6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp only [pos_pt, lvl_pt]
      rw [h3, h4, sub_self, abs_zero, zero_add]
      have h5 : v (j % K - 1) - v (j % K) = -((c - a) / K * ρ) := by
        simp only [v]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [h5, abs_neg, abs_of_pos (by positivity)]
      nlinarith
  · rw [mem_slab, abs_le] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    obtain ⟨m, hm, hm'⟩ := exists_round (b := 2 * l) (t := pos x φ z / ρ + l) (by positivity) hK0
      (by have := (le_div_iff₀ hρ).2 (show -l * ρ ≤ pos x φ z by linarith)
          linarith)
      (by have := (div_le_iff₀ hρ).2 h2
          linarith)
    obtain ⟨m', hn, hn'⟩ := exists_round (b := c - a) (t := lvl x φ z / ρ - a) hb hK0
      (by have := (le_div_iff₀ hρ).2 h3
          linarith)
      (by have := (div_le_iff₀ hρ).2 h4
          linarith)
    have h5 : (K * m + m') / K = m := by
      rw [add_comm, Nat.add_mul_div_left _ _ hK0, Nat.div_eq_of_lt hn, zero_add]
    have h6 : (K * m + m') % K = m' := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
    refine ⟨K * m + m', by nlinarith, (dist_le_pos_lvl x φ _ _).trans ?_⟩
    simp only [pos_pt, lvl_pt]
    rw [h5, h6]
    have h7 : pos x φ z - u m = (pos x φ z / ρ + l - 2 * l / K * (m : ℝ)) * ρ := by
      simp only [u]
      field_simp
      ring
    have h8 : lvl x φ z - v m' = (lvl x φ z / ρ - a - (c - a) / K * (m' : ℝ)) * ρ := by
      simp only [v]
      field_simp
      ring
    rw [h7, h8, abs_mul, abs_mul, abs_of_pos hρ, ← add_mul]
    calc _ ≤ κ / 2 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      _ = κ * ρ / 2 := by ring

end

end E99Hoop.Price.Col
