module

public import E99Hoop.Basic
public import E99Hoop.SecOne.Room

@[expose] public section

/-!
# E99Hoop, Section 1.9: the shift and the choice of the constants (Lean push HSECA)

The start of the proof of Proposition 1.31. `h = √3 / 2`, `r θ = card (S θ)`, `s θ = H θ - h * r θ`; the hypotheses on the arcs are
those of `exists_opposite_room` (Lemma 1.30), nothing is added.

* `S_eq_of_gap`: the set of the arcs over θ does not change along an interval without a point of Z.
* `Shift H Z S θ₀ w z τ b`: what the shift gives, with `J = [θ₀ - w, θ₀ + w]` and `I₀ = [θ₀ - w/2, θ₀ + w/2]`: J and J + π miss Z, S is
  constant on each, (1.40), and the continuous function b, 2π-periodic, odd under θ ↦ θ + π, equal to z on I₀, between 0 and z on J,
  0 away from J and J + π (mod 2π).
* `exists_shift`: such a shift exists. `shift_instance`: an example (six arcs).
* `Shift.room_add_pos`: `s + b > 0` off Z. `Shift.H_add_ge`: (1.41), `H + b ≥ h` everywhere.
* `exists_choices`: for every δ > 0 an open periodic set 𝒪 ⊇ Z, a thickening of Z, which misses I₀ (mod 2π), has measure at most δ in a
  period and `∫ r ≤ δ` over that part, and a number `0 < τ' ≤ τ` with `s + b ≥ 4 τ'` off 𝒪.
* `row_dist`, `two_h`, `last_row_dist`, `two_vs`, `height_theta`, `height_last`: the numbers of the rows.
* `diam_step`: the estimate of the diameter, for one pair of points; only the upper bounds of the lengths a, a' are used.
  `diam_step_abs`: the same with |a|, |a'| ≤ K.
-/

namespace E99Hoop.SecOne

open MeasureTheory Set Filter Topology

noncomputable section

/- ### Z and S -/

/-- A periodic set that is finite in a period is closed. -/
theorem isClosed_of_periodic {Z : Set ℝ} (hZ : (Z ∩ Icc 0 (2 * Real.pi)).Finite)
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) : IsClosed Z := by
  have h2 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hfin : ((fun x : ℝ => (x : AddCircle (2 * Real.pi))) '' (Z ∩ Icc 0 (2 * Real.pi))).Finite := hZ.image _
  have hcont : Continuous (fun x : ℝ => (x : AddCircle (2 * Real.pi))) := AddCircle.continuous_mk' _
  have he : Z = (fun x : ℝ => (x : AddCircle (2 * Real.pi))) ⁻¹'
      ((fun x : ℝ => (x : AddCircle (2 * Real.pi))) '' (Z ∩ Icc 0 (2 * Real.pi))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico h2 x 0
      rw [zsmul_eq_mul, zero_add] at hk
      refine ⟨x + k * (2 * Real.pi), ⟨(mem_add_int_mul hZper k x).1 hx, hk.1, hk.2.le⟩, ?_⟩
      show ((x + k * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = x
      rw [AddCircle.coe_add, ← zsmul_eq_mul, (AddCircle.coe_eq_zero_iff _).2 ⟨k, rfl⟩, add_zero]
    · rintro ⟨y, ⟨hy, -⟩, hxy⟩
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).1
        (show ((x - y : ℝ) : AddCircle (2 * Real.pi)) = 0 by
          rw [AddCircle.coe_sub]
          exact sub_eq_zero.2 hxy.symm)
      rw [zsmul_eq_mul] at hk
      have : x = y + k * (2 * Real.pi) := by linarith
      rw [this]
      exact (mem_add_int_mul hZper k y).1 hy
  rw [he]
  exact hfin.isClosed.preimage hcont

theorem S_subset_of_gap {N : ℕ} {a b : Fin N → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    {θ θ' : ℝ} (hgap : ∀ x ∈ uIcc θ θ', x ∉ Z) : S θ ⊆ S θ' := by
  intro j hj
  obtain ⟨k, h1, h2⟩ := (hS θ (hgap _ left_mem_uIcc) j).1 hj
  refine (hS θ' (hgap _ right_mem_uIcc) j).2 ⟨k, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    refine hgap (a j - k * (2 * Real.pi)) (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)) ?_
    rw [mem_add_int_mul hZper k, sub_add_cancel]
    exact (hends j).1
  · by_contra hc
    push Not at hc
    refine hgap (b j - k * (2 * Real.pi)) (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)) ?_
    rw [mem_add_int_mul hZper k, sub_add_cancel]
    exact (hends j).2

/-- The set of the arcs over θ is the same at both ends of an interval that misses Z. -/
theorem S_eq_of_gap {N : ℕ} {a b : Fin N → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    {θ θ' : ℝ} (hgap : ∀ x ∈ uIcc θ θ', x ∉ Z) : S θ = S θ' :=
  Finset.Subset.antisymm (S_subset_of_gap hZper hends hS hgap)
    (S_subset_of_gap hZper hends hS (by rwa [uIcc_comm]))

/-- Off Z the set of the arcs over θ is periodic. -/
theorem S_add_int_mul {N : ℕ} {a b : Fin N → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    {θ : ℝ} (hθ : θ ∉ Z) (n : ℤ) : S (θ + n * (2 * Real.pi)) = S θ := by
  have hθ' : θ + n * (2 * Real.pi) ∉ Z := fun hc => hθ ((mem_add_int_mul hZper n θ).2 hc)
  ext j
  rw [hS _ hθ', hS _ hθ]
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨n + k, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨k - n, ?_, ?_⟩ <;> push_cast <;> linarith

/-- The number of rows is continuous (locally constant) off Z. -/
theorem continuousOn_card {N : ℕ} {a b : Fin N → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZ : (Z ∩ Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j) :
    ContinuousOn (fun θ => ((S θ).card : ℝ)) Zᶜ := by
  have hop : IsOpen Zᶜ := (isClosed_of_periodic hZ hZper).isOpen_compl
  intro θ hθ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop θ hθ
  have hev : (fun x => ((S x).card : ℝ)) =ᶠ[𝓝 θ] fun _ => ((S θ).card : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds θ hε] with x hx
    have : S x = S θ := by
      refine S_eq_of_gap hZper hends hS fun y hy => hball ?_
      exact (convex_ball θ ε).ordConnected.uIcc_subset hx (Metric.mem_ball_self hε) hy
    simp only [this]
  exact (continuousAt_const.congr hev.symm).continuousWithinAt

/- ### The function b -/

/-- The shift: a trapezium of height z about θ₀, and its negative about θ₀ + π, written with the cosine. -/
def shiftB (θ₀ w z θ : ℝ) : ℝ :=
  z * (max 0 (min 1 ((Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))) -
    max 0 (min 1 ((-Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))))

theorem continuous_shiftB (θ₀ w z : ℝ) : Continuous (shiftB θ₀ w z) := by
  unfold shiftB
  fun_prop

theorem shiftB_add_pi (θ₀ w z θ : ℝ) : shiftB θ₀ w z (θ + Real.pi) = -shiftB θ₀ w z θ := by
  unfold shiftB
  rw [show θ + Real.pi - θ₀ = θ - θ₀ + Real.pi by ring, Real.cos_add_pi, neg_neg]
  ring

theorem abs_shiftB_le {z : ℝ} (hz : 0 ≤ z) (θ₀ w θ : ℝ) : |shiftB θ₀ w z θ| ≤ z := by
  unfold shiftB
  have key : ∀ x : ℝ, 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  rw [abs_mul, abs_of_nonneg hz]
  refine mul_le_of_le_one_right hz (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [(key ((Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))).1,
      (key ((Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))).2,
      (key ((-Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))).1,
      (key ((-Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))).2]

theorem shiftB_gap {w : ℝ} (hw : 0 < w) (hw1 : w < Real.pi / 4) : 0 < Real.cos (w / 2) - Real.cos w :=
  sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith))

theorem shiftB_cos_pos {w : ℝ} (hw : 0 < w) (hw1 : w < Real.pi / 4) : 0 < Real.cos w :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem max_min_of_nonpos {x : ℝ} (hx : x ≤ 0) : max 0 (min 1 x) = 0 :=
  max_eq_left ((min_le_right _ _).trans hx)

theorem cos_le_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) (hy : y ≤ Real.pi) : Real.cos y ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy hxy

theorem shiftB_eq {θ₀ w z θ : ℝ} (hw : 0 < w) (hw1 : w < Real.pi / 4) (hθ : |θ - θ₀| ≤ w / 2) : shiftB θ₀ w z θ = z := by
  have hg := shiftB_gap hw hw1
  have hc := shiftB_cos_pos hw hw1
  have h1 : Real.cos (w / 2) ≤ Real.cos (θ - θ₀) := cos_le_of_abs_le hθ (by linarith [Real.pi_pos])
  unfold shiftB
  rw [max_min_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : -Real.cos (θ - θ₀) - Real.cos w ≤ 0) hg.le),
    min_eq_left ((one_le_div hg).2 (by linarith)), max_eq_right zero_le_one]
  ring

theorem shiftB_nonneg {θ₀ w z θ : ℝ} (hz : 0 ≤ z) (hw : 0 < w) (hw1 : w < Real.pi / 4) (hθ : |θ - θ₀| ≤ w) :
    0 ≤ shiftB θ₀ w z θ := by
  have hg := shiftB_gap hw hw1
  have hc := shiftB_cos_pos hw hw1
  have h1 : Real.cos w ≤ Real.cos (θ - θ₀) := cos_le_of_abs_le hθ (by linarith [Real.pi_pos])
  unfold shiftB
  rw [max_min_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : -Real.cos (θ - θ₀) - Real.cos w ≤ 0) hg.le), sub_zero]
  exact mul_nonneg hz (le_max_left _ _)

/-- An angle with cosine above `cos w` is within w of a multiple of 2π. -/
theorem exists_int_of_cos_lt {x w : ℝ} (hw : 0 < w) (hx : Real.cos w < Real.cos x) :
    ∃ k : ℤ, |x + k * (2 * Real.pi)| ≤ w := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x (-Real.pi)
  rw [zsmul_eq_mul] at hk
  refine ⟨k, ?_⟩
  by_contra hc
  push Not at hc
  have h1 : |x + k * (2 * Real.pi)| ≤ Real.pi := abs_le.2 ⟨hk.1, by linarith [hk.2]⟩
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi hw.le h1 hc
  rw [Real.cos_abs, Real.cos_add_int_mul_two_pi] at h2
  linarith

theorem shiftB_eq_zero {θ₀ w z θ : ℝ} (hw : 0 < w) (hw1 : w < Real.pi / 4)
    (h1 : ∀ k : ℤ, w < |θ + k * (2 * Real.pi) - θ₀|) (h2 : ∀ k : ℤ, w < |θ + Real.pi + k * (2 * Real.pi) - θ₀|) :
    shiftB θ₀ w z θ = 0 := by
  have hg := shiftB_gap hw hw1
  have e1 : Real.cos (θ - θ₀) ≤ Real.cos w := by
    by_contra hc
    push Not at hc
    obtain ⟨k, hk⟩ := exists_int_of_cos_lt hw hc
    have := h1 k
    rw [show θ + k * (2 * Real.pi) - θ₀ = θ - θ₀ + k * (2 * Real.pi) by ring] at this
    linarith
  have e2 : -Real.cos (θ - θ₀) ≤ Real.cos w := by
    by_contra hc
    push Not at hc
    rw [← Real.cos_add_pi] at hc
    obtain ⟨k, hk⟩ := exists_int_of_cos_lt hw hc
    have := h2 k
    rw [show θ + Real.pi + k * (2 * Real.pi) - θ₀ = θ - θ₀ + Real.pi + k * (2 * Real.pi) by ring] at this
    linarith
  unfold shiftB
  rw [max_min_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le),
    max_min_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)]
  ring

/- ### The shift -/

/-- The shift of Section 1.9: `J = [θ₀ - w, θ₀ + w]`, `I₀ = [θ₀ - w/2, θ₀ + w/2]`. -/
structure Shift {N : ℕ} (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)) (θ₀ w z τ : ℝ) (b : ℝ → ℝ) : Prop where
  w_pos : 0 < w
  /-- J is shorter than a right angle. -/
  w_lt : w < Real.pi / 4
  z_pos : 0 < z
  /-- Not in the text: θ₀ is taken as the one of the two opposite angles with more room. -/
  z_lt : z < 1 / 10
  τ_pos : 0 < τ
  τ_lt : τ < 1 / 10
  /-- J and J + π miss Z. -/
  J_disj : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), θ ∉ Z ∧ θ + Real.pi ∉ Z
  /-- The set of the rows is constant on J and on J + π. -/
  J_const : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), S θ = S θ₀ ∧ S (θ + Real.pi) = S (θ₀ + Real.pi)
  /-- (1.40), first half. -/
  room : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), 1 - Real.sqrt 3 / 2 + 3 * τ ≤ H θ - Real.sqrt 3 / 2 * (S θ).card + z
  /-- (1.40), second half. -/
  room_opp : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w),
    3 * τ ≤ H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card - z
  b_cont : Continuous b
  b_per : Function.Periodic b (2 * Real.pi)
  b_odd : ∀ θ, b (θ + Real.pi) = -b θ
  b_eq : ∀ θ ∈ Icc (θ₀ - w / 2) (θ₀ + w / 2), b θ = z
  b_nonneg : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), 0 ≤ b θ
  b_abs : ∀ θ, |b θ| ≤ z
  /-- b = 0 away from J and J + π (mod 2π). -/
  b_zero : ∀ θ, (∀ k : ℤ, θ + k * (2 * Real.pi) ∉ Icc (θ₀ - w) (θ₀ + w)) →
    (∀ k : ℤ, θ + k * (2 * Real.pi) ∉ Icc (θ₀ + Real.pi - w) (θ₀ + Real.pi + w)) → b θ = 0

/-- **The shift exists,** with exactly the hypotheses of `exists_opposite_room`. -/
theorem exists_shift (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N))
    (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hab : ∀ j, a j < b j) (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6)
    (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z) (hHc : Continuous H) (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j))
    (hN : (N : ℤ) ≤ 2 * m + 7) (hm : (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ) :
    ∃ (θ₀ w z τ : ℝ) (f : ℝ → ℝ), Shift H Z S θ₀ w z τ f := by
  obtain ⟨θ₀, h0, h1, hgap, hmore⟩ : ∃ θ, θ ∉ Z ∧ θ + Real.pi ∉ Z ∧
      1 - Real.sqrt 3 / 2 < (H θ - Real.sqrt 3 / 2 * (S θ).card) +
        (H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card) ∧
      H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card ≤ H θ - Real.sqrt 3 / 2 * (S θ).card := by
    obtain ⟨θ, h0, h1, hgap⟩ := exists_opposite_room N m α a b H Z S hZ hZper hab hlo hhi hends hHc hHper hS hne hH hN hm
    rcases le_total (H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card) (H θ - Real.sqrt 3 / 2 * (S θ).card) with h | h
    · exact ⟨θ, h0, h1, hgap, h⟩
    · have e : θ + Real.pi + Real.pi = θ + 2 * Real.pi := by ring
      have e1 : S (θ + 2 * Real.pi) = S θ := by simpa using S_add_int_mul hZper hS h0 1
      refine ⟨θ + Real.pi, h1, ?_, ?_, ?_⟩ <;> rw [e]
      · exact fun hc => h0 ((hZper θ).2 hc)
      · rw [e1, hHper θ]
        linarith
      · rw [e1, hHper θ]
        exact h
  have hs0 := room_pos hZper hlo hhi hends hS hne hH h0
  have hs1 := room_pos hZper hlo hhi hends hS hne hH h1
  have hh := h_gt
  have hp := Real.pi_pos
  obtain ⟨z, hz1, hz2⟩ : ∃ z, max 0 (1 - Real.sqrt 3 / 2 - (H θ₀ - Real.sqrt 3 / 2 * (S θ₀).card)) < z ∧
      z < min (1 / 10) (H (θ₀ + Real.pi) - Real.sqrt 3 / 2 * (S (θ₀ + Real.pi)).card) :=
    exists_between (max_lt (lt_min (by norm_num) hs1) (lt_min (by linarith) (by linarith)))
  obtain ⟨hz0, hz3⟩ := max_lt_iff.1 hz1
  obtain ⟨hz4, hz5⟩ := lt_min_iff.1 hz2
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ, 0 < τ ∧ τ < min (1 / 10)
      (min ((H θ₀ - Real.sqrt 3 / 2 * (S θ₀).card + z - (1 - Real.sqrt 3 / 2)) / 6)
        ((H (θ₀ + Real.pi) - Real.sqrt 3 / 2 * (S (θ₀ + Real.pi)).card - z) / 6)) :=
    exists_between (lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
  obtain ⟨hτ1, hτ'⟩ := lt_min_iff.1 hτ
  obtain ⟨hτ2, hτ3⟩ := lt_min_iff.1 hτ'
  have hop : IsOpen Zᶜ := (isClosed_of_periodic hZ hZper).isOpen_compl
  have hadd : Continuous fun θ : ℝ => θ + Real.pi := by fun_prop
  have e1 : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Zᶜ := hop.mem_nhds h0
  have e2 : ∀ᶠ θ in 𝓝 θ₀, θ + Real.pi ∈ Zᶜ := hadd.continuousAt.eventually (hop.mem_nhds h1)
  have e3 : ∀ᶠ θ in 𝓝 θ₀, H θ₀ - 3 * τ < H θ := hHc.continuousAt.eventually (lt_mem_nhds (by linarith))
  have e4 : ∀ᶠ θ in 𝓝 θ₀, H (θ₀ + Real.pi) - 3 * τ < H (θ + Real.pi) :=
    (hHc.comp hadd).continuousAt.eventually (lt_mem_nhds (by simp only [Function.comp]; linarith))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  have hw0 : 0 < min (ε / 2) (Real.pi / 8) := lt_min (by linarith) (by linarith)
  have hw1 : min (ε / 2) (Real.pi / 8) < Real.pi / 4 := (min_le_right _ _).trans_lt (by linarith)
  have hwε : min (ε / 2) (Real.pi / 8) < ε := (min_le_left _ _).trans_lt (by linarith)
  set w := min (ε / 2) (Real.pi / 8) with hw
  have hJ : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), θ ∈ Zᶜ ∧ θ + Real.pi ∈ Zᶜ ∧ H θ₀ - 3 * τ < H θ ∧
      H (θ₀ + Real.pi) - 3 * τ < H (θ + Real.pi) := fun θ hθ => by
    refine hb ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]
  have hmem : θ₀ ∈ Icc (θ₀ - w) (θ₀ + w) := ⟨by linarith, by linarith⟩
  have habs : ∀ {θ v : ℝ}, θ ∈ Icc (θ₀ - v) (θ₀ + v) → |θ - θ₀| ≤ v := fun hθ =>
    abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hc : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), S θ = S θ₀ ∧ S (θ + Real.pi) = S (θ₀ + Real.pi) := by
    intro θ hθ
    constructor
    · exact S_eq_of_gap hZper hends hS fun x hx => (hJ x (ordConnected_Icc.uIcc_subset hθ hmem hx)).1
    · refine S_eq_of_gap hZper hends hS fun x hx => ?_
      have hx' : x - Real.pi ∈ uIcc θ θ₀ := by
        rcases mem_uIcc.1 hx with h | h
        · exact mem_uIcc.2 (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
      have := (hJ _ (ordConnected_Icc.uIcc_subset hθ hmem hx')).2.1
      rwa [sub_add_cancel] at this
  refine ⟨θ₀, w, z, τ, shiftB θ₀ w z, hw0, hw1, hz0, hz4, hτ0, hτ1, fun θ hθ => ⟨(hJ θ hθ).1, (hJ θ hθ).2.1⟩, hc, ?_, ?_,
    continuous_shiftB _ _ _, ?_, shiftB_add_pi _ _ _, fun θ hθ => shiftB_eq hw0 hw1 (habs hθ),
    fun θ hθ => shiftB_nonneg hz0.le hw0 hw1 (habs hθ), abs_shiftB_le hz0.le _ _, ?_⟩
  · intro θ hθ
    rw [(hc θ hθ).1]
    linarith [(hJ θ hθ).2.2.1]
  · intro θ hθ
    rw [(hc θ hθ).2]
    linarith [(hJ θ hθ).2.2.2]
  · intro θ
    rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, shiftB_add_pi, shiftB_add_pi, neg_neg]
  · intro θ h1 h2
    refine shiftB_eq_zero hw0 hw1 (fun k => ?_) fun k => ?_
    · by_contra hcon
      push Not at hcon
      obtain ⟨h3, h4⟩ := abs_le.1 hcon
      exact h1 k ⟨by linarith, by linarith⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨h3, h4⟩ := abs_le.1 hcon
      refine h2 (k + 1) ⟨?_, ?_⟩ <;> push_cast <;> linarith

/-- A shift exists for the six arcs of `opposite_room_instance`: the hypotheses can hold together. -/
theorem shift_instance : ∃ (N : ℕ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)) (θ₀ w z τ : ℝ) (f : ℝ → ℝ),
    0 < N ∧ Shift H Z S θ₀ w z τ f := by
  obtain ⟨N, m, α, a, b, H, Z, S, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := opposite_room_instance
  obtain ⟨θ₀, w, z, τ, f, sh⟩ := exists_shift N m α a b H Z S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨N, H, Z, S, θ₀, w, z, τ, f, h0, sh⟩

/-- **`s + b > 0` off Z.** -/
theorem Shift.room_add_pos {N : ℕ} {α a b : Fin N → ℝ} {H : ℝ → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    {θ₀ w z τ : ℝ} {f : ℝ → ℝ} (sh : Shift H Z S θ₀ w z τ f)
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) {θ : ℝ} (hθ : θ ∉ Z) :
    0 < H θ - Real.sqrt 3 / 2 * (S θ).card + f θ := by
  have hs := room_pos hZper hlo hhi hends hS hne hH hθ
  have hHk : ∀ k : ℤ, H (θ + k * (2 * Real.pi)) = H θ := fun k => by
    have := (hHper.int_mul k) θ
    simpa using this
  have hfk : ∀ k : ℤ, f (θ + k * (2 * Real.pi)) = f θ := fun k => by
    have := (sh.b_per.int_mul k) θ
    simpa using this
  by_cases h1 : ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Icc (θ₀ - w) (θ₀ + w)
  · obtain ⟨k, hk⟩ := h1
    have := sh.b_nonneg _ hk
    rw [hfk k] at this
    linarith
  by_cases h2 : ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Icc (θ₀ + Real.pi - w) (θ₀ + Real.pi + w)
  · obtain ⟨k, hk⟩ := h2
    have h3 := sh.room_opp (θ + k * (2 * Real.pi) - Real.pi) ⟨by linarith [hk.1], by linarith [hk.2]⟩
    rw [sub_add_cancel, hHk k, S_add_int_mul hZper hS hθ k] at h3
    linarith [(abs_le.1 (sh.b_abs θ)).1, sh.τ_pos]
  push Not at h1 h2
  rw [sh.b_zero θ h1 h2]
  linarith

/-- **(1.41):** `H + b ≥ h` everywhere. -/
theorem Shift.H_add_ge {N : ℕ} {α a b : Fin N → ℝ} {H : ℝ → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    {θ₀ w z τ : ℝ} {f : ℝ → ℝ} (sh : Shift H Z S θ₀ w z τ f)
    (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hHc : Continuous H) (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) (θ : ℝ) :
    Real.sqrt 3 / 2 ≤ H θ + f θ := by
  have hD : Dense Zᶜ := (countable_of_periodic hZ hZper).dense_compl ℝ
  have hcl : IsClosed {θ | Real.sqrt 3 / 2 ≤ H θ + f θ} := isClosed_le continuous_const (hHc.add sh.b_cont)
  have hsub : Zᶜ ⊆ {θ | Real.sqrt 3 / 2 ≤ H θ + f θ} := by
    intro x hx
    have h1 := sh.room_add_pos hZper hlo hhi hends hHper hS hne hH hx
    have h2 : (1 : ℝ) ≤ (S x).card := by exact_mod_cast (hne x hx).card_pos
    have h3 := h_gt
    show Real.sqrt 3 / 2 ≤ H x + f x
    nlinarith
  have := hcl.closure_subset_iff.2 hsub (hD θ)
  exact this

/- ### The choices (ii), (iii) -/

/-- **The choices.** For every δ > 0 there are an open 2π-periodic set 𝒪 ⊇ Z (a thickening of Z) that misses I₀ (mod 2π) and has measure
at most δ in a period, with `∫ r ≤ δ` over that part, and `0 < τ' ≤ τ` with `s + b ≥ 4 τ'` off 𝒪. (The text takes `δ |I₀| / 4` for this δ.) -/
theorem exists_choices {N : ℕ} {α a b : Fin N → ℝ} {H : ℝ → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    {θ₀ w z τ : ℝ} {f : ℝ → ℝ} (sh : Shift H Z S θ₀ w z τ f)
    (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hHc : Continuous H) (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (O : Set ℝ) (η τ' : ℝ), 0 < η ∧ O = Metric.thickening η Z ∧ IsOpen O ∧ Z ⊆ O ∧
      (∀ (k : ℤ) (θ : ℝ), θ ∈ O ↔ θ + k * (2 * Real.pi) ∈ O) ∧
      (∀ θ ∈ Icc (θ₀ - w / 2) (θ₀ + w / 2), ∀ k : ℤ, θ + k * (2 * Real.pi) ∉ O) ∧
      volume.real (O ∩ Icc 0 (2 * Real.pi)) ≤ δ ∧
      ∫ θ in O ∩ Icc 0 (2 * Real.pi), ((S θ).card : ℝ) ≤ δ ∧
      0 < τ' ∧ τ' ≤ τ ∧ ∀ θ ∉ O, 4 * τ' ≤ H θ - Real.sqrt 3 / 2 * (S θ).card + f θ := by
  have hcl := isClosed_of_periodic hZ hZper
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  -- a thickening of small measure
  have hlim : Tendsto (fun η => (volume.restrict (Icc 0 (2 * Real.pi))) (Metric.thickening η Z)) (𝓝[>] 0)
      (𝓝 ((volume.restrict (Icc 0 (2 * Real.pi))) Z)) :=
    tendsto_measure_thickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hcl
  have hnull : (volume.restrict (Icc 0 (2 * Real.pi))) Z = 0 :=
    (countable_of_periodic hZ hZper).measure_zero _
  rw [hnull] at hlim
  have hev1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (volume.restrict (Icc 0 (2 * Real.pi))) (Metric.thickening η Z) <
      ENNReal.ofReal (δ / (N + 1)) := hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨η₁, hη₁, hη₁'⟩ := (isCompact_Icc (a := θ₀ - w / 2) (b := θ₀ + w / 2)).exists_thickening_subset_open hcl.isOpen_compl
    (fun θ hθ => (sh.J_disj θ ⟨by linarith [hθ.1, sh.w_pos], by linarith [hθ.2, sh.w_pos]⟩).1)
  have hev2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < η₁ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη₁)
  obtain ⟨η, ⟨hη1, hη2⟩, hη0⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
  replace hη0 : 0 < η := hη0
  have hZO : Z ⊆ Metric.thickening η Z := Metric.self_subset_thickening hη0 Z
  have hper : ∀ (k : ℤ) (θ : ℝ), θ ∈ Metric.thickening η Z ↔ θ + k * (2 * Real.pi) ∈ Metric.thickening η Z := by
    intro k θ
    simp only [Metric.mem_thickening_iff]
    constructor
    · rintro ⟨y, hy, hd⟩
      exact ⟨y + k * (2 * Real.pi), (mem_add_int_mul hZper k y).1 hy, by rwa [dist_add_right]⟩
    · rintro ⟨y, hy, hd⟩
      refine ⟨y - k * (2 * Real.pi), (mem_add_int_mul hZper k _).2 (by rwa [sub_add_cancel]), ?_⟩
      rw [← dist_add_right _ _ (k * (2 * Real.pi)), sub_add_cancel]
      exact hd
  have hI : ∀ θ ∈ Icc (θ₀ - w / 2) (θ₀ + w / 2), θ ∉ Metric.thickening η Z := by
    intro θ hθ hc
    obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.1 hc
    exact hη₁' (Metric.mem_thickening_iff.2 ⟨θ, hθ, by rw [dist_comm]; linarith⟩) hy
  have hmeas : volume.real (Metric.thickening η Z ∩ Icc 0 (2 * Real.pi)) ≤ δ / (N + 1) := by
    rw [Measure.restrict_apply Metric.isOpen_thickening.measurableSet] at hη1
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hη1.le
  have hfin : volume (Metric.thickening η Z ∩ Icc 0 (2 * Real.pi)) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
  have hint : ∫ θ in Metric.thickening η Z ∩ Icc 0 (2 * Real.pi), ((S θ).card : ℝ) ≤ δ := by
    have h1 := norm_setIntegral_le_of_norm_le_const (f := fun θ => ((S θ).card : ℝ)) (C := N) hfin fun θ _ => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Finset.card_le_univ (S θ)).trans_eq (Fintype.card_fin N)
    refine (le_abs_self _).trans (h1.trans ?_)
    calc (N : ℝ) * volume.real (Metric.thickening η Z ∩ Icc 0 (2 * Real.pi)) ≤ (N + 1) * (δ / (N + 1)) :=
          mul_le_mul (by linarith) hmeas measureReal_nonneg hN1.le
      _ = δ := mul_div_cancel₀ _ hN1.ne'
  -- compactness
  have hK : IsCompact (Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ) :=
    isCompact_Icc.inter_right Metric.isOpen_thickening.isClosed_compl
  have hco : ContinuousOn (fun θ => H θ - Real.sqrt 3 / 2 * (S θ).card + f θ)
      (Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ) :=
    ((hHc.continuousOn.sub (continuousOn_const.mul ((continuousOn_card hZ hZper hends hS).mono
      (show Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ ⊆ Zᶜ from fun θ hθ hc => hθ.2 (hZO hc))))).add sh.b_cont.continuousOn)
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ ∀ θ ∈ Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ,
      c ≤ H θ - Real.sqrt 3 / 2 * (S θ).card + f θ := by
    rcases (Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ).eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, fun θ hθ => by rw [he] at hθ; exact hθ.elim⟩
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne' hco
      exact ⟨_, sh.room_add_pos hZper hlo hhi hends hHper hS hne hH fun hc => hx.2 (hZO hc), fun θ hθ => hmin hθ⟩
  refine ⟨Metric.thickening η Z, η, min τ (c / 4), hη0, rfl, Metric.isOpen_thickening, hZO, hper,
    fun θ hθ k hk => hI θ hθ ((hper k θ).2 hk), hmeas.trans ?_, hint, lt_min sh.τ_pos (by linarith), min_le_left _ _, ?_⟩
  · exact div_le_self hδ.le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  · intro θ hθ
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ 0
    rw [zsmul_eq_mul, zero_add] at hk
    have h1 := hc (θ + k * (2 * Real.pi)) ⟨⟨hk.1, hk.2.le⟩, fun hcon => hθ ((hper k θ).2 hcon)⟩
    have h2 : H (θ + k * (2 * Real.pi)) = H θ := by simpa using (hHper.int_mul k) θ
    have h3 : f (θ + k * (2 * Real.pi)) = f θ := by simpa using (sh.b_per.int_mul k) θ
    rw [h2, h3, S_add_int_mul hZper hS (fun hcon => hθ (hZO hcon)) k] at h1
    linarith [min_le_right τ (c / 4)]

/- ### The numbers of the rows -/

/-- Neighbouring points of neighbouring rows are at distance more than 1. -/
theorem row_dist {ε : ℝ} (hε : 0 < ε) : 1 < Real.sqrt (1 / 4 + (Real.sqrt 3 / 2 + ε) ^ 2) := by
  rw [Real.lt_sqrt zero_le_one]
  nlinarith [h_sq, h_gt]

theorem two_h : 1 < 2 * (Real.sqrt 3 / 2) := by linarith [h_gt]

/-- Neighbours in the last row over I₀ are at distance 1. -/
theorem last_row_dist {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Real.sqrt (Real.sqrt (1 - σ ^ 2) ^ 2 + σ ^ 2) = 1 := by
  rw [Real.sq_sqrt (by nlinarith), sub_add_cancel, Real.sqrt_one]

/-- Points of the last row that aren't neighbours are at distance more than 1. -/
theorem two_vs {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 10) : 1 < 2 * Real.sqrt (1 - σ ^ 2) := by
  have : 1 / 2 < Real.sqrt (1 - σ ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  linarith

/-- The heights over Θ: every row is at least `3 τ'` below `H + b`. -/
theorem height_theta {i r ε τ' s b : ℝ} (hε : 0 < ε) (hir : i ≤ r) (hr : ε * r ≤ τ') (hs : 4 * τ' ≤ s + b) :
    i * (Real.sqrt 3 / 2 + ε) ≤ Real.sqrt 3 / 2 * r + s + b - 3 * τ' := by
  have h1 : i * (Real.sqrt 3 / 2 + ε) ≤ r * (Real.sqrt 3 / 2 + ε) :=
    mul_le_mul_of_nonneg_right hir (by linarith [h_gt])
  nlinarith

/-- The heights over I₀: the last row, the zigzag of width τ included, is at least τ' below `H + b`. -/
theorem height_last {r ε τ τ' s z : ℝ} (hτ : τ' ≤ τ) (hr : ε * r ≤ τ') (hs : 1 - Real.sqrt 3 / 2 + 3 * τ ≤ s + z) :
    (r - 1) * (Real.sqrt 3 / 2 + ε) + 1 + ε + τ ≤ Real.sqrt 3 / 2 * r + s + z - τ' := by
  nlinarith

/- ### The diameter -/

open scoped EuclideanGeometry RealInnerProductSpace

theorem inner_le_one_of_unit {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ ≤ 1 := by
  have := real_inner_le_norm u v
  rwa [hu, hv, one_mul] at this

theorem neg_one_le_inner_of_unit {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ ⟪u, v⟫ := by
  have := neg_le_of_abs_le (abs_real_inner_le_norm u v)
  rwa [hu, hv, one_mul] at this

theorem mul_le_add_of_near_one {c t K η : ℝ} (hc : |c| ≤ K) (h1 : 1 - η ≤ t) (h2 : t ≤ 1) : c * t ≤ c + K * η := by
  have h3 : -c * (1 - t) ≤ K * η :=
    mul_le_mul (by linarith [neg_abs_le c]) (by linarith) (by linarith) ((abs_nonneg c).trans hc)
  linarith

/-- **The estimate of the diameter,** with bounds only for the shifts: a and a' may be very negative (points deep inside). -/
theorem diam_step {Z Z' X X' u v v' : ℝ²} {D K η ε₀ a a' b₁ b₂ : ℝ} (hZ : ‖Z - Z'‖ ≤ D) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hv' : ‖v'‖ = 1) (h1 : 1 - η ≤ ⟪u, v⟫) (h2 : ⟪u, v'⟫ ≤ -1 + η) (hη : η ≤ 1) (hX : X = Z + a • v) (hX' : X' = Z' + a' • v')
    (ha : a ≤ b₁ - ε₀) (ha' : a' ≤ b₂ - ε₀) (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ K) (hb₁ : |b₁| ≤ K) (hb₂ : |b₂| ≤ K)
    (hb : b₁ + b₂ ≤ η) : ⟪u, X - X'⟫ ≤ D - 2 * ε₀ + (4 * K + 1) * η := by
  have e1 : ⟪u, X - X'⟫ = ⟪u, Z - Z'⟫ + a * ⟪u, v⟫ + a' * -⟪u, v'⟫ := by
    rw [hX, hX', show Z + a • v - (Z' + a' • v') = (Z - Z') + a • v - a' • v' by abel, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    ring
  have e2 : ⟪u, Z - Z'⟫ ≤ D := by
    have := real_inner_le_norm u (Z - Z')
    rw [hu, one_mul] at this
    exact this.trans hZ
  have e3 : a * ⟪u, v⟫ ≤ (b₁ - ε₀) * ⟪u, v⟫ := mul_le_mul_of_nonneg_right ha (by linarith)
  have e4 : a' * -⟪u, v'⟫ ≤ (b₂ - ε₀) * -⟪u, v'⟫ := mul_le_mul_of_nonneg_right ha' (by linarith)
  have hc : ∀ {x : ℝ}, |x| ≤ K → |x - ε₀| ≤ 2 * K := fun hx => by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have e5 := mul_le_add_of_near_one (hc hb₁) h1 (inner_le_one_of_unit hu hv)
  have e6 := mul_le_add_of_near_one (hc hb₂) (show 1 - η ≤ -⟪u, v'⟫ by linarith)
    (by linarith [neg_one_le_inner_of_unit hu hv'])
  linarith

/-- The estimate with bounds for the lengths a, a' themselves; no bound for b₁, b₂, ε₀ or η is needed. -/
theorem diam_step_abs {Z Z' X X' u v v' : ℝ²} {D K η ε₀ a a' b₁ b₂ : ℝ} (hZ : ‖Z - Z'‖ ≤ D) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hv' : ‖v'‖ = 1) (h1 : 1 - η ≤ ⟪u, v⟫) (h2 : ⟪u, v'⟫ ≤ -1 + η) (hX : X = Z + a • v) (hX' : X' = Z' + a' • v')
    (ha : a ≤ b₁ - ε₀) (ha' : a' ≤ b₂ - ε₀) (haK : |a| ≤ K) (haK' : |a'| ≤ K) (hb : b₁ + b₂ ≤ η) :
    ⟪u, X - X'⟫ ≤ D - 2 * ε₀ + (2 * K + 1) * η := by
  have e1 : ⟪u, X - X'⟫ = ⟪u, Z - Z'⟫ + a * ⟪u, v⟫ + a' * -⟪u, v'⟫ := by
    rw [hX, hX', show Z + a • v - (Z' + a' • v') = (Z - Z') + a • v - a' • v' by abel, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    ring
  have e2 : ⟪u, Z - Z'⟫ ≤ D := by
    have := real_inner_le_norm u (Z - Z')
    rw [hu, one_mul] at this
    exact this.trans hZ
  have e5 := mul_le_add_of_near_one haK h1 (inner_le_one_of_unit hu hv)
  have e6 := mul_le_add_of_near_one haK' (show 1 - η ≤ -⟪u, v'⟫ by linarith)
    (by linarith [neg_one_le_inner_of_unit hu hv'])
  linarith

end

end E99Hoop.SecOne
