module

public import E99Hoop.SecOne.SatDefs

@[expose] public section

/-!
# E99Hoop, Section 1: the facts about the tents and the cuts (Lean push HSECA, helper TENTS)

Main theorem `tentFacts`: for `0 < δ ≤ 1/1000` the tents, the core tent and the turned tangents of `SatDefs.lean` have
all the properties listed in the structure `TentFacts δ`.

In plain words:
* `tf_cover`: every unit vector is within `δ/5` of one of the M places on the circle.
* `tf_bumpSum_ge`: the sum of the bumps is at least `δ/4` on the disk of radius `1 + δ/4`; so the tents are a partition of
  unity there (`tf_sum_eq`) and Lipschitz with constant `tentLip δ` (`tf_lip`).
* `tf_count`: at most `(m+1)(sM/(2m) + 1)` of the places have `m` times their angle within the chord `s` of a given direction.
  With m = 1 it gives `tf_near`, with m = 6 `tf_crit`.
* `tf_sign_*`: the signs of the cross products with the tangent turned by about `4δ` to the left and to the right.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace E99Hoop.SecOne

noncomputable section

/- ### Chords and angles -/

theorem tf_norm_e_sub_sq (a b : ℝ) : ‖e a - e b‖ ^ 2 = 2 - 2 * Real.cos (a - b) := by
  rw [norm_sub_sq_real, norm_e, norm_e, inner_e_e]
  ring

/-- The chord is at most the arc. -/
theorem tf_norm_e_sub_le (a b : ℝ) : ‖e a - e b‖ ≤ |a - b| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [tf_norm_e_sub_sq, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := a - b)]

/-- The arc is at most `π/2` times the chord. -/
theorem tf_abs_le_of_norm {a b : ℝ} (h : |a - b| ≤ Real.pi) : |a - b| ≤ Real.pi / 2 * ‖e a - e b‖ := by
  have hp := Real.pi_pos
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := Real.cos_le_one_sub_mul_cos_sq h
  rw [sq_abs, mul_pow, tf_norm_e_sub_sq]
  have h2 : Real.pi ^ 2 * (2 / Real.pi ^ 2 * (a - b) ^ 2) = 2 * (a - b) ^ 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)]

/- ### The number of places -/

theorem tf_M_ge {δ : ℝ} : 32 / δ ≤ (rimM δ : ℝ) := Nat.le_ceil _

theorem tf_M_pos {δ : ℝ} (h0 : 0 < δ) : 0 < (rimM δ : ℝ) := lt_of_lt_of_le (by positivity) tf_M_ge

theorem tf_M_mul_ge {δ : ℝ} (h0 : 0 < δ) : 32 ≤ (rimM δ : ℝ) * δ := (div_le_iff₀ h0).1 tf_M_ge

theorem tf_M_mul_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) : (rimM δ : ℝ) * δ ≤ 33 := by
  have h2 : (rimM δ : ℝ) < 32 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : 32 / δ * δ = 32 := by field_simp
  nlinarith

theorem tf_norm_rimPt (δ : ℝ) (j : ℕ) : ‖rimPt δ j‖ = 1 := norm_e _

theorem tf_rimPt_mod {δ : ℝ} (h0 : 0 < δ) (j : ℕ) : rimPt δ j = rimPt δ (j % rimM δ) := by
  have hM := (tf_M_pos h0).ne'
  unfold rimPt
  have h : (j : ℝ) = (rimM δ : ℝ) * ((j / rimM δ : ℕ) : ℝ) + ((j % rimM δ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j (rimM δ)).symm
  rw [← e_add_int_two_pi (2 * Real.pi * ((j % rimM δ : ℕ) : ℝ) / rimM δ) ((j / rimM δ : ℕ) : ℤ)]
  congr 1
  rw [Int.cast_natCast]
  conv_lhs => rw [h]
  field_simp
  ring

/-- Every unit vector is within `δ/5` of a place. -/
theorem tf_cover {δ : ℝ} (h0 : 0 < δ) {v : ℝ²} (hv : ‖v‖ = 1) : ∃ j ∈ Finset.range (rimM δ), ‖v - rimPt δ j‖ ≤ δ / 5 := by
  have hp := Real.pi_pos
  have hM := tf_M_pos h0
  obtain ⟨α, ha0, ha1, hva⟩ : ∃ α : ℝ, 0 ≤ α ∧ α < 2 * Real.pi ∧ v = e α := by
    obtain ⟨α, ⟨h2, h3⟩, h4⟩ := exists_e_eq hv
    rcases lt_or_ge α 0 with h | h
    · exact ⟨α + 2 * Real.pi, by linarith, by linarith, by rw [e_add_two_pi, h4]⟩
    · exact ⟨α, h, by linarith, h4⟩
  have hx0 : 0 ≤ α * rimM δ / (2 * Real.pi) := by positivity
  refine ⟨⌊α * rimM δ / (2 * Real.pi)⌋₊, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.floor_lt hx0, div_lt_iff₀ (by positivity)]
    nlinarith
  · have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one (α * rimM δ / (2 * Real.pi))
    set j : ℕ := ⌊α * rimM δ / (2 * Real.pi)⌋₊
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [hva]
    refine (tf_norm_e_sub_le _ _).trans ?_
    have h3 : α - 2 * Real.pi * j / rimM δ = (α * rimM δ - j * (2 * Real.pi)) / rimM δ := by
      field_simp
    rw [h3, abs_of_nonneg (div_nonneg (by linarith) hM.le), div_le_iff₀ hM]
    have h4 := tf_M_mul_ge h0
    have h5 := Real.pi_lt_d2
    nlinarith

/- ### The bumps -/

theorem tf_rimBump_nonneg (δ : ℝ) (j : ℕ) (y : ℝ²) : 0 ≤ rimBump δ j y := le_max_left _ _

theorem tf_coreBump_nonneg (δ : ℝ) (y : ℝ²) : 0 ≤ coreBump δ y := le_max_left _ _

theorem tf_bumpSum_nonneg (δ : ℝ) (y : ℝ²) : 0 ≤ bumpSum δ y :=
  add_nonneg (tf_coreBump_nonneg δ y) (Finset.sum_nonneg fun j _ => tf_rimBump_nonneg δ j y)

theorem tf_rimBump_le {δ : ℝ} (h0 : 0 < δ) (j : ℕ) (y : ℝ²) : rimBump δ j y ≤ bumpSum δ y := by
  have hM : 0 < rimM δ := by exact_mod_cast tf_M_pos h0
  have h1 : rimBump δ j y = rimBump δ (j % rimM δ) y := by
    unfold rimBump
    rw [tf_rimPt_mod h0 j]
  rw [h1]
  have h2 := Finset.single_le_sum (f := fun i => rimBump δ i y) (fun i _ => tf_rimBump_nonneg δ i y)
    (Finset.mem_range.2 (Nat.mod_lt j hM))
  have h3 := tf_coreBump_nonneg δ y
  unfold bumpSum
  linarith

theorem tf_coreBump_le (δ : ℝ) (y : ℝ²) : coreBump δ y ≤ bumpSum δ y :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => tf_rimBump_nonneg δ j y)

/-- The sum of the bumps is at least `δ/4` on the disk of radius `1 + δ/4`. -/
theorem tf_bumpSum_ge {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) {y : ℝ²} (hy : ‖y‖ ≤ 1 + δ / 4) : δ / 4 ≤ bumpSum δ y := by
  rcases le_or_gt ‖y‖ (1 - δ / 2) with h | h
  · refine le_trans ?_ (tf_coreBump_le δ y)
    refine le_trans ?_ (le_max_right _ _)
    linarith
  · have hpos : 0 < ‖y‖ := by linarith
    have hv : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    obtain ⟨j, -, hj⟩ := tf_cover h0 hv
    refine le_trans ?_ (tf_rimBump_le h0 j y)
    refine le_trans ?_ (le_max_right _ _)
    have h2 : ‖y - ‖y‖⁻¹ • y‖ ≤ δ / 2 := by
      have h3 : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
      rw [h3, norm_smul, Real.norm_eq_abs, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, one_mul,
        inv_mul_cancel₀ hpos.ne', abs_le]
      constructor <;> linarith
    have h4 := norm_sub_le_norm_sub_add_norm_sub y (‖y‖⁻¹ • y) (rimPt δ j)
    linarith

theorem tf_abs_max_sub (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have := abs_max_sub_max_le_abs a b 0
  rwa [max_comm a, max_comm b] at this

theorem tf_rimBump_lip (δ : ℝ) (j : ℕ) (y y' : ℝ²) : |rimBump δ j y - rimBump δ j y'| ≤ ‖y - y'‖ := by
  refine (tf_abs_max_sub _ _).trans ?_
  have h := abs_norm_sub_norm_le (y' - rimPt δ j) (y - rimPt δ j)
  rw [sub_sub_sub_cancel_right, norm_sub_rev y' y] at h
  rwa [sub_sub_sub_cancel_left]

theorem tf_coreBump_lip (δ : ℝ) (y y' : ℝ²) : |coreBump δ y - coreBump δ y'| ≤ ‖y - y'‖ := by
  refine (tf_abs_max_sub _ _).trans ?_
  have h := abs_norm_sub_norm_le y' y
  rw [norm_sub_rev y' y] at h
  rwa [sub_sub_sub_cancel_left]

theorem tf_bumpSum_lip (δ : ℝ) (y y' : ℝ²) : |bumpSum δ y - bumpSum δ y'| ≤ (rimM δ + 1) * ‖y - y'‖ := by
  have h1 : bumpSum δ y - bumpSum δ y' = (coreBump δ y - coreBump δ y') +
      ∑ j ∈ Finset.range (rimM δ), (rimBump δ j y - rimBump δ j y') := by
    unfold bumpSum
    rw [Finset.sum_sub_distrib]
    ring
  have h2 : |∑ j ∈ Finset.range (rimM δ), (rimBump δ j y - rimBump δ j y')| ≤ rimM δ * ‖y - y'‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ‖y - y'‖ fun j _ => tf_rimBump_lip δ j y y').trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
  rw [h1]
  have h3 := abs_add_le (coreBump δ y - coreBump δ y') (∑ j ∈ Finset.range (rimM δ), (rimBump δ j y - rimBump δ j y'))
  have h4 := tf_coreBump_lip δ y y'
  linarith

/- ### The tents -/

theorem tf_tent_nonneg (δ : ℝ) (j : ℕ) (y : ℝ²) : 0 ≤ tent δ j y :=
  div_nonneg (tf_rimBump_nonneg δ j y) (tf_bumpSum_nonneg δ y)

theorem tf_coreTent_nonneg (δ : ℝ) (y : ℝ²) : 0 ≤ coreTent δ y :=
  div_nonneg (tf_coreBump_nonneg δ y) (tf_bumpSum_nonneg δ y)

theorem tf_sum_eq {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (y : ℝ²) (hy : ‖y‖ ≤ 1 + δ / 4) :
    coreTent δ y + ∑ j ∈ Finset.range (rimM δ), tent δ j y = 1 := by
  have h2 : 0 < bumpSum δ y := lt_of_lt_of_le (by positivity) (tf_bumpSum_ge h0 h1 hy)
  unfold coreTent tent
  rw [← Finset.sum_div, ← add_div]
  exact div_self h2.ne'

theorem tf_core_zero (δ : ℝ) (y : ℝ²) (hy : 1 - δ / 4 ≤ ‖y‖) : coreTent δ y = 0 := by
  have h : coreBump δ y = 0 := max_eq_left (by linarith)
  unfold coreTent
  rw [h, zero_div]

theorem tf_core_one {δ : ℝ} (h0 : 0 < δ) (y : ℝ²) (hy : ‖y‖ ≤ 1 - δ) : coreTent δ y = 1 := by
  have h1 : ∑ j ∈ Finset.range (rimM δ), rimBump δ j y = 0 := by
    refine Finset.sum_eq_zero fun j _ => max_eq_left ?_
    have h2 := norm_sub_norm_le (rimPt δ j) y
    rw [norm_sub_rev, tf_norm_rimPt] at h2
    linarith
  have h3 : 0 < coreBump δ y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  unfold coreTent bumpSum
  rw [h1, add_zero]
  exact div_self h3.ne'

theorem tf_lip {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (j : ℕ) (y y' : ℝ²) (hy : ‖y‖ ≤ 1 + δ / 4)
    (hy' : ‖y'‖ ≤ 1 + δ / 4) : |tent δ j y - tent δ j y'| ≤ tentLip δ * ‖y - y'‖ := by
  have hS := tf_bumpSum_ge h0 h1 hy
  have hS' := tf_bumpSum_ge h0 h1 hy'
  have hd : 0 < δ / 4 := by positivity
  have hSp : 0 < bumpSum δ y := lt_of_lt_of_le hd hS
  have hSp' : 0 < bumpSum δ y' := lt_of_lt_of_le hd hS'
  have h2 := tf_rimBump_lip δ j y y'
  have h3 := tf_bumpSum_lip δ y y'
  have ht0 : 0 ≤ tent δ j y' := tf_tent_nonneg δ j y'
  have ht1 : tent δ j y' ≤ 1 := (div_le_one hSp').2 (tf_rimBump_le h0 j y')
  have h4 : tent δ j y - tent δ j y' =
      ((rimBump δ j y - rimBump δ j y') - tent δ j y' * (bumpSum δ y - bumpSum δ y')) / bumpSum δ y := by
    unfold tent
    field_simp
    ring
  have h5 : |(rimBump δ j y - rimBump δ j y') - tent δ j y' * (bumpSum δ y - bumpSum δ y')| ≤ (rimM δ + 2) * ‖y - y'‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_of_le_one_left (abs_nonneg (bumpSum δ y - bumpSum δ y')) ht1
    linarith
  have h6 : tentLip δ * ‖y - y'‖ = (rimM δ + 2) * ‖y - y'‖ / (δ / 4) := by
    unfold tentLip
    field_simp
  rw [h4, abs_div, abs_of_pos hSp, h6]
  exact div_le_div₀ (by positivity) h5 hd hS

theorem tf_supp (δ : ℝ) (j : ℕ) (y : ℝ²) (h : tent δ j y ≠ 0) : ‖y - rimPt δ j‖ < δ := by
  by_contra h1
  apply h
  have h2 : rimBump δ j y = 0 := max_eq_left (by linarith)
  unfold tent
  rw [h2, zero_div]

/- ### Counting places -/

/-- Natural numbers in an interval of length `2r`. -/
theorem tf_card_interval (S : Finset ℕ) {a r : ℝ} (hr : 0 ≤ r) (h : ∀ j ∈ S, |(j : ℝ) - a| ≤ r) : (S.card : ℝ) ≤ 2 * r + 1 := by
  have h1 : S.card ≤ (Finset.Icc ⌈a - r⌉ ⌊a + r⌋).card := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => (j : ℤ)) (fun j hj => ?_) (fun i _ j _ hij => Int.ofNat.inj hij)
    have h2 := abs_le.1 (h j hj)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · exact Int.ceil_le.2 (by push_cast; linarith)
    · exact Int.le_floor.2 (by push_cast; linarith)
  rw [Int.card_Icc] at h1
  have h3 : (S.card : ℝ) ≤ (((⌊a + r⌋ + 1 - ⌈a - r⌉).toNat : ℕ) : ℝ) := by exact_mod_cast h1
  refine h3.trans ?_
  rcases le_total 0 (⌊a + r⌋ + 1 - ⌈a - r⌉) with hz | hz
  · have h4 : (((⌊a + r⌋ + 1 - ⌈a - r⌉).toNat : ℕ) : ℝ) = ((⌊a + r⌋ + 1 - ⌈a - r⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz
    rw [h4]
    push_cast
    linarith [Int.floor_le (a + r), Int.le_ceil (a - r)]
  · rw [Int.toNat_of_nonpos hz, Nat.cast_zero]
    linarith

/-- At most `(m+1)(sM/(2m) + 1)` places have `m` times their angle within the chord `s` of the direction `v`. -/
theorem tf_count {δ : ℝ} (h0 : 0 < δ) {m : ℕ} (hm : 0 < m) {v : ℝ²} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    (((Finset.range (rimM δ)).filter (fun j : ℕ => ‖e (m * (2 * Real.pi * j / rimM δ)) - v‖ ≤ s)).card : ℝ) ≤
      (m + 1) * (s * rimM δ / (2 * m) + 1) := by
  have hp := Real.pi_pos
  have hM := tf_M_pos h0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨α, ⟨ha0, ha1⟩, hva⟩ := exists_e_eq hv
  set S := (Finset.range (rimM δ)).filter (fun j : ℕ => ‖e (m * (2 * Real.pi * j / rimM δ)) - v‖ ≤ s) with hS
  let T : ℕ → Finset ℕ := fun k => S.filter (fun j =>
    |(j : ℝ) - (α + k * (2 * Real.pi)) * rimM δ / (2 * Real.pi * m)| ≤ s * rimM δ / (4 * m))
  have hsub : S ⊆ (Finset.range (m + 1)).biUnion T := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have hjM : (j : ℝ) + 1 ≤ rimM δ := by exact_mod_cast Finset.mem_range.1 hj1
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    set a : ℝ := m * (2 * Real.pi * j / rimM δ) with ha
    have ha2 : 0 ≤ a := by positivity
    have ha3 : a < 2 * Real.pi * m := by
      have : a = 2 * Real.pi * m * (j / rimM δ) := by rw [ha]; ring
      rw [this]
      exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hM).2 (by linarith))
    set x : ℝ := (a - α) / (2 * Real.pi) + 1 / 2 with hx
    have hx1 : x * (2 * Real.pi) = a - α + Real.pi := by rw [hx]; field_simp
    have hx0 : 0 ≤ x := by
      by_contra hcon
      nlinarith
    have hxm : x < m + 1 := by
      by_contra hcon
      nlinarith
    have hk0 := Nat.floor_le hx0
    have hk1 := Nat.lt_floor_add_one x
    have hk2 : ⌊x⌋₊ < m + 1 := (Nat.floor_lt hx0).2 (by push_cast; exact hxm)
    set k : ℕ := ⌊x⌋₊
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk2, Finset.mem_filter.2 ⟨hj, ?_⟩⟩
    have h1 : |a - (α + k * (2 * Real.pi))| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> nlinarith
    have h2 : e (α + k * (2 * Real.pi)) = v := by
      rw [hva]
      exact_mod_cast e_add_int_two_pi α (k : ℤ)
    have h3 := tf_abs_le_of_norm h1
    rw [h2] at h3
    have h4 : |a - (α + k * (2 * Real.pi))| ≤ Real.pi / 2 * s := h3.trans (by gcongr)
    have h5 : (j : ℝ) - (α + k * (2 * Real.pi)) * rimM δ / (2 * Real.pi * m) =
        (a - (α + k * (2 * Real.pi))) * (rimM δ / (2 * Real.pi * m)) := by
      rw [ha]
      field_simp
    have h6 : 0 < (rimM δ : ℝ) / (2 * Real.pi * m) := by positivity
    rw [h5, abs_mul, abs_of_pos h6]
    refine (mul_le_mul_of_nonneg_right h4 h6.le).trans (le_of_eq ?_)
    field_simp
    ring
  have hT : ∀ k ∈ Finset.range (m + 1), ((T k).card : ℝ) ≤ s * rimM δ / (2 * m) + 1 := by
    intro k _
    refine (tf_card_interval (T k) (r := s * rimM δ / (4 * m)) (by positivity) fun j hj => (Finset.mem_filter.1 hj).2).trans
      (le_of_eq ?_)
    field_simp
    ring
  have h7 : (S.card : ℝ) ≤ ∑ k ∈ Finset.range (m + 1), ((T k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine h7.trans ((Finset.sum_le_card_nsmul _ _ _ hT).trans (le_of_eq ?_))
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Few places are near a given direction. -/
theorem tf_near {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (v : ℝ²) (hv : ‖v‖ = 1) (s : ℝ) (hs : 0 ≤ s) :
    (((Finset.range (rimM δ)).filter (fun j => ‖rimPt δ j - v‖ ≤ s)).card : ℝ) ≤ 40 * s / δ + 4 := by
  have h2 := tf_count h0 one_pos hv hs
  simp only [Nat.cast_one, one_mul] at h2
  refine h2.trans ?_
  have h3 : (rimM δ : ℝ) ≤ 33 / δ := (le_div_iff₀ h0).2 (tf_M_mul_le h0 h1)
  have h4 : s * rimM δ ≤ s * (33 / δ) := mul_le_mul_of_nonneg_left h3 hs
  have h5 : 40 * s / δ = s * (33 / δ) + 7 * (s / δ) := by ring
  have h6 : 0 ≤ s / δ := by positivity
  rw [h5]
  linarith

/- ### The sixth power -/

theorem tf_toC_e (a : ℝ) : Erdos99.toC (e a) = Complex.exp (a * Complex.I) := by
  have h : Erdos99.toC (e a) = ((e a) 0 : ℂ) + ((e a) 1 : ℂ) * Complex.I :=
    Complex.orthonormalBasisOneI_repr_symm_apply (e a)
  rw [h, Complex.exp_mul_I, e_zero_coord, e_one_coord, Complex.ofReal_cos, Complex.ofReal_sin]

theorem tf_dir6_e (a : ℝ) : Erdos99.dir6 (e a) = Erdos99.toC (e (6 * a)) := by
  rw [Erdos99.dir6_of_norm_eq_one (norm_e a), tf_toC_e, tf_toC_e, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Two directions with a small cross product have close sixth powers. -/
theorem tf_six_close (a b : ℝ) : ‖e (6 * a) - e (6 * b)‖ ≤ 6 * |Real.sin (a - b)| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [tf_norm_e_sub_sq, mul_pow, sq_abs]
  have h1 : 6 * a - 6 * b = 2 * (3 * (a - b)) := by ring
  rw [h1, Real.cos_two_mul, Real.cos_sq', Real.sin_three_mul]
  set t := Real.sin (a - b)
  have ht : t ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have ht0 := sq_nonneg t
  have h2 : (3 * t - 4 * t ^ 3) ^ 2 = t ^ 2 * (3 - 4 * t ^ 2) ^ 2 := by ring
  have h3 : (3 - 4 * t ^ 2) ^ 2 ≤ 9 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 ht0]

/-- Few places have a tangent near a direction with a given phase. -/
theorem tf_crit {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (c : ℂ) (hc : ‖c‖ = 1) : (((Finset.range (rimM δ)).filter
    (fun j => ∃ u : ℝ², ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ)).card : ℝ) ≤ 10000 := by
  set v : ℝ² := Erdos99.toC.symm c with hv
  have hcv : Erdos99.toC v = c := Erdos99.toC.apply_symm_apply c
  have hv1 : ‖-v‖ = 1 := by rw [norm_neg, hv, LinearIsometryEquiv.norm_map, hc]
  have h2 := tf_count h0 (m := 6) (by norm_num) hv1 (s := 50 * δ) (by positivity)
  have h3 : ((Finset.range (rimM δ)).filter
      (fun j => ∃ u : ℝ², ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ)).card ≤
      ((Finset.range (rimM δ)).filter (fun j : ℕ => ‖e ((6 : ℕ) * (2 * Real.pi * j / rimM δ)) - -v‖ ≤ 50 * δ)).card := by
    refine Finset.card_le_card fun j hj => ?_
    obtain ⟨hjr, u, hu, hu1, hu2⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjr, ?_⟩
    obtain ⟨β, -, rfl⟩ := exists_e_eq hu
    rw [tf_dir6_e, ← hcv, ← map_sub, LinearIsometryEquiv.norm_map] at hu1
    unfold rimTan rimPt at hu2
    set a : ℝ := 2 * Real.pi * j / rimM δ
    rw [J_e, cross_e_e] at hu2
    have h4 := tf_six_close β (a + Real.pi / 2)
    have h5 : e (6 * (a + Real.pi / 2)) = -e (6 * a) := by
      rw [show 6 * (a + Real.pi / 2) = 6 * a + Real.pi + 2 * Real.pi by ring, e_add_two_pi, e_add_pi]
    rw [h5] at h4
    show ‖e ((6 : ℕ) * a) - -v‖ ≤ 50 * δ
    have h6 : e ((6 : ℕ) * a) - -v = (e (6 * β) - -e (6 * a)) - (e (6 * β) - v) := by
      push_cast
      abel
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h7 := tf_M_mul_le h0 h1
  have h8 : (((Finset.range (rimM δ)).filter
      (fun j => ∃ u : ℝ², ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ)).card : ℝ) ≤ _ :=
    (Nat.cast_le.2 h3).trans h2
  refine h8.trans ?_
  push_cast
  linarith

/- ### The turned tangents -/

theorem tf_norm_rimTan (δ : ℝ) (j : ℕ) : ‖rimTan δ j‖ = 1 := by
  unfold rimTan
  rw [norm_J, tf_norm_rimPt]

theorem tf_cross_J_left (t u : ℝ²) : cross (J t) u = -inner ℝ t u := by
  rw [← inner_J_left, J_J, inner_neg_left]

theorem tf_cross_cutPos (δ : ℝ) (j : ℕ) (u : ℝ²) :
    cross (cutPos δ j) u = cross (rimTan δ j) u - 4 * δ * inner ℝ (rimTan δ j) u := by
  unfold cutPos
  rw [cross_add_left, cross_smul_left, tf_cross_J_left]
  ring

theorem tf_cross_cutNeg (δ : ℝ) (j : ℕ) (u : ℝ²) :
    cross (cutNeg δ j) u = cross (rimTan δ j) u + 4 * δ * inner ℝ (rimTan δ j) u := by
  unfold cutNeg
  rw [sub_eq_add_neg, ← neg_smul, cross_add_left, cross_smul_left, tf_cross_J_left]
  ring

theorem tf_abs_cross_le (t u : ℝ²) : |cross t u| ≤ ‖t‖ * ‖u‖ := by
  rw [← inner_J_left, ← norm_J t]
  exact abs_real_inner_le_norm _ _

theorem tf_cutPos_ne {δ : ℝ} (h0 : 0 < δ) (j : ℕ) : cutPos δ j ≠ 0 := by
  intro h
  have h1 := tf_cross_cutPos δ j (rimTan δ j)
  rw [h, cross_self, real_inner_self_eq_norm_sq, tf_norm_rimTan] at h1
  have h2 : cross (0 : ℝ²) (rimTan δ j) = 0 := by simp [cross]
  rw [h2] at h1
  linarith

theorem tf_cutNeg_ne {δ : ℝ} (h0 : 0 < δ) (j : ℕ) : cutNeg δ j ≠ 0 := by
  intro h
  have h1 := tf_cross_cutNeg δ j (rimTan δ j)
  rw [h, cross_self, real_inner_self_eq_norm_sq, tf_norm_rimTan] at h1
  have h2 : cross (0 : ℝ²) (rimTan δ j) = 0 := by simp [cross]
  rw [h2] at h1
  linarith

/-- Near the tangent: the cross product is at most `2δ`, the inner product more than `1/2`. -/
theorem tf_near_tan {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) {t u : ℝ²} (ht : ‖t‖ = 1) (hu : ‖u‖ = 1) (h : ‖u - t‖ ≤ 2 * δ) :
    |cross t u| ≤ 2 * δ ∧ 1 / 2 < inner ℝ t u := by
  constructor
  · have h2 : cross t u = cross t (u - t) := by
      rw [sub_eq_add_neg, cross_add_right, ← neg_one_smul ℝ t, cross_smul_right, cross_self]
      ring
    rw [h2]
    refine (tf_abs_cross_le _ _).trans ?_
    rw [ht, one_mul]
    exact h
  · have h3 := norm_sub_sq_real u t
    rw [hu, ht, real_inner_comm] at h3
    have h4 : ‖u - t‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith

theorem tf_sign_pos_near {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (j : ℕ) (u : ℝ²) (hu : ‖u‖ = 1)
    (h : ‖u - rimTan δ j‖ ≤ 2 * δ) : Real.sign (cross (cutPos δ j) u) = -1 := by
  obtain ⟨h2, h3⟩ := tf_near_tan h0 h1 (tf_norm_rimTan δ j) hu h
  apply Real.sign_of_neg
  rw [tf_cross_cutPos]
  nlinarith [(abs_le.1 h2).2]

theorem tf_sign_neg_near {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (j : ℕ) (u : ℝ²) (hu : ‖u‖ = 1)
    (h : ‖u - rimTan δ j‖ ≤ 2 * δ) : Real.sign (cross (cutNeg δ j) u) = 1 := by
  obtain ⟨h2, h3⟩ := tf_near_tan h0 h1 (tf_norm_rimTan δ j) hu h
  apply Real.sign_of_pos
  rw [tf_cross_cutNeg]
  nlinarith [(abs_le.1 h2).1]

/-- A small change doesn't alter the sign. -/
theorem tf_sign_add {x y : ℝ} (h : |y| < |x|) : Real.sign (x + y) = Real.sign x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [abs_of_neg hx] at h1 h2
    rw [Real.sign_of_neg hx, Real.sign_of_neg (by linarith)]
  · rw [hx, abs_zero] at h
    exact absurd h (not_lt.2 (abs_nonneg y))
  · rw [abs_of_pos hx] at h1 h2
    rw [Real.sign_of_pos hx, Real.sign_of_pos (by linarith)]

theorem tf_abs_four_inner {δ : ℝ} (h0 : 0 < δ) {t u : ℝ²} (ht : ‖t‖ = 1) (hu : ‖u‖ = 1) : |4 * δ * inner ℝ t u| ≤ 4 * δ := by
  have h1 := abs_real_inner_le_norm t u
  rw [ht, hu, one_mul] at h1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * δ)]
  exact mul_le_of_le_one_right (by positivity) h1

theorem tf_sign_pos_far {δ : ℝ} (h0 : 0 < δ) (j : ℕ) (u : ℝ²) (hu : ‖u‖ = 1) (h : 8 * δ < |cross (rimTan δ j) u|) :
    Real.sign (cross (cutPos δ j) u) = Real.sign (cross (rimTan δ j) u) := by
  rw [tf_cross_cutPos, sub_eq_add_neg]
  refine tf_sign_add ?_
  rw [abs_neg]
  linarith [tf_abs_four_inner h0 (tf_norm_rimTan δ j) hu]

theorem tf_sign_neg_far {δ : ℝ} (h0 : 0 < δ) (j : ℕ) (u : ℝ²) (hu : ‖u‖ = 1) (h : 8 * δ < |cross (rimTan δ j) u|) :
    Real.sign (cross (cutNeg δ j) u) = Real.sign (cross (rimTan δ j) u) := by
  rw [tf_cross_cutNeg]
  refine tf_sign_add ?_
  linarith [tf_abs_four_inner h0 (tf_norm_rimTan δ j) hu]

/- ### The package -/

/-- **The facts F1 uses of the tents and the cuts**, for every `0 < δ ≤ 1/1000`. -/
theorem tentFacts {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) : TentFacts δ where
  tent_nonneg := tf_tent_nonneg δ
  coreTent_nonneg := tf_coreTent_nonneg δ
  sum_eq := tf_sum_eq h0 h1
  core_zero := tf_core_zero δ
  core_one := tf_core_one h0
  lip := tf_lip h0 h1
  supp := tf_supp δ
  near := tf_near h0 h1
  crit := tf_crit h0 h1
  cutPos_ne := tf_cutPos_ne h0
  cutNeg_ne := tf_cutNeg_ne h0
  sign_pos_near := tf_sign_pos_near h0 h1
  sign_neg_near := tf_sign_neg_near h0 h1
  sign_pos_far := tf_sign_pos_far h0
  sign_neg_far := tf_sign_neg_far h0

end

end E99Hoop.SecOne
