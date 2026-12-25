module

public import Mathlib

@[expose] public section

/-!
# Two opposite directions with room (Lemma 1.30 of the text, one real variable)

`h = √3 / 2`. A strip `j` covers the arc `[a j, b j]` (mod `2π`), which lies within `π/6` of its direction `α j`.
Off a small exceptional set `Z` (periodic, finite in a period) `S θ` is the set of the arcs that contain `θ`, it is not
empty, and `H θ` is the sum of `cos (θ - α j)` over it; `H` is continuous. With `N ≤ 2 m + 7` arcs and `m ≤ ∫ H`:

* `exists_opposite_room`: some `θ` with `θ`, `θ + π` outside `Z` has `s θ + s (θ + π) > 1 - h`, where
  `s θ = H θ - h * card (S θ)`. (The periodicity of `H` is a hypothesis of the draft that the proof doesn't use.)
* `opposite_room_instance`: the hypotheses can hold together (six arcs centred at the multiples of `π/3`, `m = 0`).

Steps: `card_const_of_gap` (the number of rows is constant if the claim fails), `integral_arc` (the integral over a period
of a function cut off to an arc), `arc_ge` (the integral of `cos - h` over an arc on one side of its direction, by the
tangent near `π/9` in place of Jensen's inequality), `eventually_not_small` (no direction inside its own arc).
-/

namespace E99Hoop.SecOne

open MeasureTheory Set Filter Topology

noncomputable section

/- ### Numbers -/

theorem h_sq : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith

theorem h_gt : (0.86602 : ℝ) < Real.sqrt 3 / 2 := by
  have : (1.73204 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

theorem h_lt : Real.sqrt 3 / 2 < (0.86603 : ℝ) := by
  have : Real.sqrt 3 < (1.73206 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- The tangent bound for `G l = (1 - cos l) / 2 - h (l - sin l)` on `[0, π/6]`. -/
theorem G_ge {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ Real.pi / 6) :
    0.1183 * l - 0.0174 ≤ (1 - Real.cos l) / 2 - Real.sqrt 3 / 2 * (l - Real.sin l) := by
  have hl : l ≤ 0.5236 := by linarith [Real.pi_lt_d4]
  have hc := (abs_le.1 (Real.cos_bound (x := l) (by rw [abs_of_nonneg h0]; linarith))).2
  rw [abs_of_nonneg h0] at hc
  have hs := Real.sin_ge_sub_cube h0
  have hs1 := Real.sin_le h0
  have h3 : Real.sqrt 3 / 2 * (l - Real.sin l) ≤ 0.86603 * (l ^ 3 / 6) :=
    mul_le_mul h_lt.le (by linarith) (by linarith) (by norm_num)
  have hB : 0 ≤ 1 / 4 - 0.86603 / 6 * (l + 0.7) - 5 / 192 * (l ^ 2 + 0.7 * l + 0.3675) := by nlinarith
  have := mul_nonneg (sq_nonneg (l - 0.35)) hB
  nlinarith

/- ### An arc on one side of its direction -/

theorem sin_sub_ge {u l : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l) (hul : u + l ≤ Real.pi / 6) :
    (1 - Real.cos l) / 2 + Real.sqrt 3 / 2 * Real.sin l ≤ Real.sin (u + l) - Real.sin u := by
  have e1 : Real.sin (u + l) - Real.sin u = 2 * Real.sin (l / 2) * Real.cos (u + l / 2) := by
    rw [Real.sin_sub_sin]; congr 2 <;> ring_nf
  have e2 : (1 - Real.cos l) / 2 + Real.sqrt 3 / 2 * Real.sin l =
      2 * Real.sin (l / 2) * Real.cos (Real.pi / 6 - l / 2) := by
    have h := Real.sin_sub_sin (Real.pi / 6) (Real.pi / 6 - l)
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at h
    have a1 : (Real.pi / 6 - (Real.pi / 6 - l)) / 2 = l / 2 := by ring
    have a2 : (Real.pi / 6 + (Real.pi / 6 - l)) / 2 = Real.pi / 6 - l / 2 := by ring
    rw [a1, a2] at h
    linarith
  rw [e1, e2]
  have hp := Real.pi_pos
  apply mul_le_mul_of_nonneg_left
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := l / 2) (by linarith) (by linarith)
    linarith

theorem arc_ge {α a b : ℝ} (hab : a < b) (hlo : α - Real.pi / 6 ≤ a) (hhi : b ≤ α + Real.pi / 6)
    (hside : α ≤ a ∨ b ≤ α) :
    0.1183 * (b - a) - 0.0174 ≤ ∫ θ in a..b, (Real.cos (θ - α) - Real.sqrt 3 / 2) := by
  have hI : ∫ θ in a..b, (Real.cos (θ - α) - Real.sqrt 3 / 2) =
      Real.sin (b - α) - Real.sin (a - α) - Real.sqrt 3 / 2 * (b - a) := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ => Real.cos (θ - α)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right (fun x => Real.cos x), integral_cos,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hI]
  rcases hside with hs | hs
  · have h1 := sin_sub_ge (u := a - α) (l := b - a) (by linarith) (by linarith) (by linarith)
    have h2 := G_ge (l := b - a) (by linarith) (by linarith)
    rw [show a - α + (b - a) = b - α by ring] at h1
    linarith
  · have h1 := sin_sub_ge (u := α - b) (l := b - a) (by linarith) (by linarith) (by linarith)
    have h2 := G_ge (l := b - a) (by linarith) (by linarith)
    rw [show α - b + (b - a) = -(a - α) by ring, show α - b = -(b - α) by ring, Real.sin_neg,
      Real.sin_neg] at h1
    linarith

/- ### Arcs on the circle -/

/-- The angles that lie in `[a, b]` modulo `2π`. -/
def arc (a b : ℝ) : Set ℝ := {θ | ∃ k : ℤ, a ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b}

theorem measurableSet_arc (a b : ℝ) : MeasurableSet (arc a b) := by
  have : arc a b = ⋃ k : ℤ, {θ : ℝ | a ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b} := by
    ext θ; simp [arc]
  rw [this]
  refine MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  have hc : Continuous fun θ : ℝ => θ + k * (2 * Real.pi) := by fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem arc_add_two_pi (a b θ : ℝ) : θ + 2 * Real.pi ∈ arc a b ↔ θ ∈ arc a b := by
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨k + 1, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨k - 1, ?_, ?_⟩ <;> push_cast <;> linarith

theorem intervalIntegrable_arc {g : ℝ → ℝ} (hg : Continuous g) (a b c d : ℝ) :
    IntervalIntegrable ((arc a b).indicator g) volume c d :=
  ⟨(hg.intervalIntegrable c d).1.indicator (measurableSet_arc a b),
    (hg.intervalIntegrable c d).2.indicator (measurableSet_arc a b)⟩

/-- The integral over a period of a periodic function cut off to an arc. -/
theorem integral_arc {g : ℝ → ℝ} (hg : Continuous g) (hper : Function.Periodic g (2 * Real.pi)) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ a + 2 * Real.pi) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (arc a b).indicator g θ = ∫ θ in a..b, g θ := by
  have hp := Real.pi_pos
  have hP : Function.Periodic ((arc a b).indicator g) (2 * Real.pi) := by
    intro θ
    by_cases h : θ ∈ arc a b
    · rw [indicator_of_mem h, indicator_of_mem ((arc_add_two_pi a b θ).2 h), hper]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((arc_add_two_pi a b θ).1 h'))]
  have h1 := hP.intervalIntegral_add_eq 0 a
  rw [zero_add] at h1
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_arc hg a b a b)
    (intervalIntegrable_arc hg a b b (a + 2 * Real.pi))]
  have h2 : ∫ θ in b..(a + 2 * Real.pi), (arc a b).indicator g θ = 0 := by
    apply intervalIntegral.integral_zero_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ a + 2 * Real.pi := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hx hxI
    rw [uIoc_of_le hb] at hxI
    have hlt : x < a + 2 * Real.pi := lt_of_le_of_ne hxI.2 hx
    apply indicator_of_notMem
    rintro ⟨k, k1, k2⟩
    rcases le_or_gt 0 k with hk | hk
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [hxI.1]
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith
  rw [h2, add_zero]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hm : x ∈ arc a b := ⟨0, by simpa using hx.1, by simpa using hx.2⟩
  exact indicator_of_mem hm g

/- ### Dense sets and the constant number of rows -/

theorem le_of_dense {D : Set ℝ} (hD : Dense D) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ D, f x ≤ g x) (x : ℝ) : f x ≤ g x :=
  (isClosed_le hf hg).closure_subset_iff.2 (fun y hy => h y hy) (hD x)

/-- A continuous `H` with `h c ≤ H ≤ h c + 1 - h` on a dense set, `c` a natural number there, has constant `c`. -/
theorem card_const_of_gap {D : Set ℝ} (hD : Dense D) {H : ℝ → ℝ} (hH : Continuous H) (c : ℝ → ℕ)
    (h1 : ∀ θ ∈ D, Real.sqrt 3 / 2 * c θ ≤ H θ)
    (h2 : ∀ θ ∈ D, H θ ≤ Real.sqrt 3 / 2 * c θ + (1 - Real.sqrt 3 / 2)) :
    ∀ θ ∈ D, ∀ θ' ∈ D, c θ ≤ c θ' := by
  intro θ hθ θ' hθ'
  by_contra hlt
  have hc : (c θ' : ℝ) + 1 ≤ c θ := by exact_mod_cast (by omega : c θ' + 1 ≤ c θ)
  have hh := h_gt
  set h := Real.sqrt 3 / 2
  have a1 := h1 θ hθ
  have a2 := h2 θ' hθ'
  have a3 : h * (c θ' + 1) ≤ h * c θ := mul_le_mul_of_nonneg_left hc (by linarith)
  obtain ⟨t, ht⟩ : h * c θ' + 1 / 2 ∈ range H :=
    mem_range_of_exists_le_of_exists_ge hH ⟨θ', by linarith⟩ ⟨θ, by linarith⟩
  have hO : IsOpen (H ⁻¹' Ioo (h * c θ' + (1 - h)) (h * (c θ' + 1))) := isOpen_Ioo.preimage hH
  obtain ⟨u, hu, huD⟩ := hD.inter_open_nonempty _ hO
    ⟨t, by simp only [mem_preimage, mem_Ioo, ht]; constructor <;> linarith⟩
  have b1 := h1 u huD
  have b2 := h2 u huD
  obtain ⟨u1, u2⟩ := hu
  rcases le_or_gt (c u) (c θ') with hk | hk
  · have : (c u : ℝ) ≤ c θ' := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ h)
    linarith
  · have : (c θ' : ℝ) + 1 ≤ c u := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ h)
    linarith

/- ### No direction inside its own arc -/

theorem eventually_not_small (c : ℝ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ¬ (Real.sqrt 3 / 2 < Real.cos (c + x) ∧
      Real.cos (c + x) - Real.sqrt 3 / 2 ≤ 1 - Real.cos x) := by
  have hh := h_gt
  have hh' := h_lt
  have hq := h_sq
  set h := Real.sqrt 3 / 2
  rcases lt_trichotomy (Real.cos c) h with hc | hc | hc
  · have hcont : Continuous fun x => Real.cos (c + x) := by fun_prop
    have : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos (c + x) < h :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hc)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with x hx h2
    linarith [h2.1]
  · have hs : (Real.sin c - 1 / 2) * (Real.sin c + 1 / 2) = 0 := by
      have := Real.sin_sq_add_cos_sq c
      rw [hc] at this
      nlinarith
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 0.1 by norm_num)] with x hx
    rintro ⟨h2, h3⟩
    obtain ⟨x0, x1⟩ := hx
    rw [Real.cos_add, hc] at h2 h3
    have k1 := Real.cos_le_one x
    have k2 := Real.one_sub_sq_div_two_le_cos (x := x)
    have k3 := Real.sin_ge_sub_cube x0.le
    have k4 : 0 < x - x ^ 3 / 6 := by nlinarith [mul_pos x0 x0]
    rcases mul_eq_zero.1 hs with h4 | h4
    · have h5 : Real.sin c = 1 / 2 := by linarith
      rw [h5] at h2
      nlinarith
    · have h5 : Real.sin c = -(1 / 2) := by linarith
      rw [h5] at h3
      have k5 : (1 + h) * (1 - Real.cos x) ≤ 2 * (x ^ 2 / 2) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      nlinarith [mul_pos x0 x0]
  · have hcont : Continuous fun x => Real.cos (c + x) - h - (1 - Real.cos x) := by fun_prop
    have : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < Real.cos (c + x) - h - (1 - Real.cos x) :=
      continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hc)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with x hx h2
    linarith [h2.2]

/- ### The exceptional set -/

theorem periodic_int {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (k : ℤ) (θ : ℝ) :
    θ ∈ Z ↔ θ + k * (2 * Real.pi) ∈ Z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [ih, hZper]; push_cast; ring_nf
  | pred n ih =>
    rw [ih, hZper (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))]; push_cast; ring_nf

theorem countable_of_periodic {Z : Set ℝ} (hZ : (Z ∩ Icc 0 (2 * Real.pi)).Finite)
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) : Z.Countable := by
  have hsub : Z ⊆ ⋃ k : ℤ, (fun x : ℝ => x - k * (2 * Real.pi)) '' (Z ∩ Icc 0 (2 * Real.pi)) := by
    intro θ hθ
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ 0
    rw [zsmul_eq_mul, zero_add] at hk
    exact mem_iUnion.2 ⟨k, θ + k * (2 * Real.pi), ⟨(periodic_int hZper k θ).1 hθ, hk.1, hk.2.le⟩, by simp⟩
  exact (countable_iUnion fun k => (hZ.countable.image _)).mono hsub

/-- Off `Z` every term of `H` is larger than `h`. -/
theorem cos_gt_of_mem_arc {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) {α a b θ : ℝ}
    (hlo : α - Real.pi / 6 ≤ a) (hhi : b ≤ α + Real.pi / 6) (ha : a ∈ Z) (hb : b ∈ Z) (hθ : θ ∉ Z)
    (h : θ ∈ arc a b) : Real.sqrt 3 / 2 < Real.cos (θ - α) := by
  obtain ⟨k, k1, k2⟩ := h
  have hk := mt (periodic_int hZper k θ).2 hθ
  have l1 : a < θ + k * (2 * Real.pi) := lt_of_le_of_ne k1 fun h => hk (h ▸ ha)
  have l2 : θ + k * (2 * Real.pi) < b := lt_of_le_of_ne k2 fun h => hk (h ▸ hb)
  have e1 : Real.cos (θ - α) = Real.cos (θ + k * (2 * Real.pi) - α) := by
    rw [← Real.cos_add_int_mul_two_pi (θ - α) k]; congr 1; ring
  rw [e1, ← Real.cos_abs, ← Real.cos_pi_div_six]
  have hp := Real.pi_pos
  exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) (by linarith)
    (abs_lt.2 ⟨by linarith, by linarith⟩)

/- ### The lemma -/

/-- **Lemma 1.30.** Two opposite directions, both outside `Z`, with more than `1 - √3/2` of room together. -/
theorem exists_opposite_room (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N))
    (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hab : ∀ j, a j < b j) (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6)
    (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z) (hHc : Continuous H) (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j))
    (hN : (N : ℤ) ≤ 2 * m + 7) (hm : (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ) :
    ∃ θ, θ ∉ Z ∧ θ + Real.pi ∉ Z ∧
      1 - Real.sqrt 3 / 2 < (H θ - Real.sqrt 3 / 2 * (S θ).card) +
        (H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card) := by
  by_contra hcon
  push Not at hcon
  have hp := Real.pi_pos
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hh := h_gt
  have hh' := h_lt
  -- every term is larger than `h` off `Z`
  have hterm : ∀ θ ∉ Z, ∀ j ∈ S θ, Real.sqrt 3 / 2 < Real.cos (θ - α j) := fun θ hθ j hj =>
    cos_gt_of_mem_arc hZper (hlo j) (hhi j) (hends j).1 (hends j).2 hθ ((hS θ hθ j).1 hj)
  have hs_sum : ∀ θ ∉ Z, H θ - Real.sqrt 3 / 2 * (S θ).card =
      ∑ j ∈ S θ, (Real.cos (θ - α j) - Real.sqrt 3 / 2) := by
    intro θ hθ
    rw [hH θ hθ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hs_ge : ∀ θ ∉ Z, ∀ j ∈ S θ, Real.cos (θ - α j) - Real.sqrt 3 / 2 ≤
      H θ - Real.sqrt 3 / 2 * (S θ).card := by
    intro θ hθ j hj
    rw [hs_sum θ hθ]
    exact Finset.single_le_sum (f := fun j => Real.cos (θ - α j) - Real.sqrt 3 / 2)
      (fun i hi => (sub_pos.2 (hterm θ hθ i hi)).le) hj
  have hs_pos : ∀ θ ∉ Z, 0 < H θ - Real.sqrt 3 / 2 * (S θ).card := by
    intro θ hθ
    obtain ⟨j, hj⟩ := hne θ hθ
    exact lt_of_lt_of_le (sub_pos.2 (hterm θ hθ j hj)) (hs_ge θ hθ j hj)
  -- the good angles
  have hZc := countable_of_periodic hZ hZper
  set W : Set ℝ := Z ∪ (fun x => x + Real.pi) ⁻¹' Z with hW
  have hWc : W.Countable := hZc.union (hZc.preimage (add_left_injective Real.pi))
  have hD : Dense Wᶜ := hWc.dense_compl ℝ
  have hD1 : ∀ θ ∈ Wᶜ, θ ∉ Z := fun θ hθ h => hθ (Or.inl h)
  have hD2 : ∀ θ ∈ Wᶜ, θ + Real.pi ∉ Z := fun θ hθ h => hθ (Or.inr h)
  have hD3 : ∀ θ ∈ Wᶜ, θ + Real.pi ∈ Wᶜ := by
    rintro θ hθ (h | h)
    · exact hD2 θ hθ h
    · refine hD1 θ hθ ((hZper θ).2 ?_)
      have h' : θ + Real.pi + Real.pi ∈ Z := h
      rwa [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring]
  -- constant number of rows
  have hconst := card_const_of_gap hD hHc (fun θ => (S θ).card)
    (fun θ hθ => by linarith [hs_pos θ (hD1 θ hθ)])
    (fun θ hθ => by linarith [hs_pos _ (hD2 θ hθ), hcon θ (hD1 θ hθ) (hD2 θ hθ)])
  obtain ⟨θ₀, hθ₀⟩ := hD.nonempty
  obtain ⟨r, hr⟩ : ∃ r, r = (S θ₀).card := ⟨_, rfl⟩
  have hcard : ∀ θ ∈ Wᶜ, (S θ).card = r := fun θ hθ =>
    hr ▸ le_antisymm (hconst θ hθ θ₀ hθ₀) (hconst θ₀ hθ₀ θ hθ)
  have hr1 : 1 ≤ r := hr ▸ Finset.card_pos.2 (hne θ₀ (hD1 θ₀ hθ₀))
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  -- the upper bound of the integral
  have hup : ∀ θ, H θ + H (θ + Real.pi) ≤ 2 * (Real.sqrt 3 / 2) * r + (1 - Real.sqrt 3 / 2) := by
    refine le_of_dense hD (by fun_prop) (by fun_prop) fun θ hθ => ?_
    have := hcon θ (hD1 θ hθ) (hD2 θ hθ)
    rw [hcard θ hθ, hcard _ (hD3 θ hθ)] at this
    linarith
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ ≤
      Real.pi * (2 * (Real.sqrt 3 / 2) * r + (1 - Real.sqrt 3 / 2)) := by
    have e1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ = ∫ θ in (0 : ℝ)..Real.pi, (H θ + H (θ + Real.pi)) := by
      rw [intervalIntegral.integral_add (hHc.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ => H (θ + Real.pi)).intervalIntegrable _ _),
        intervalIntegral.integral_comp_add_right H, zero_add, ← two_mul,
        intervalIntegral.integral_add_adjacent_intervals (hHc.intervalIntegrable _ _)
          (hHc.intervalIntegrable _ _)]
    rw [e1]
    have c1 : Continuous fun θ => H θ + H (θ + Real.pi) := by fun_prop
    have c2 : Continuous fun _ : ℝ => 2 * (Real.sqrt 3 / 2) * (r : ℝ) + (1 - Real.sqrt 3 / 2) := continuous_const
    have := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := Real.pi) hp.le
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _) (fun θ _ => hup θ)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  -- few strips
  have hN18 : (N : ℝ) ≤ 18 * r := by
    have hNr : (N : ℝ) ≤ 2 * m + 7 := by exact_mod_cast hN
    have hmr := hm.trans hint
    rcases Nat.lt_or_ge r 2 with h2 | h2
    · have hr' : r = 1 := by omega
      subst hr'
      have : (m : ℝ) < 6 := by push_cast at hmr; nlinarith
      have hm5 : m < 6 := by exact_mod_cast this
      have : (N : ℤ) ≤ 18 := by omega
      have : (N : ℝ) ≤ 18 := by exact_mod_cast this
      simpa using this
    · have h2' : (2 : ℝ) ≤ r := by exact_mod_cast h2
      have k1 : Real.pi * (Real.sqrt 3 / 2) ≤ 2.7208 := by nlinarith
      have k2 : Real.pi * (1 - Real.sqrt 3 / 2) ≤ 0.43 := by nlinarith
      have k3 := mul_le_mul_of_nonneg_right k1 (by linarith : (0 : ℝ) ≤ r)
      nlinarith
  -- no direction inside its own arc
  have hside : ∀ j, α j ≤ a j ∨ b j ≤ α j := by
    intro j
    by_contra hj
    push Not at hj
    obtain ⟨j1, j2⟩ := hj
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < b j - α j ∧ ∀ i, ¬ (Real.sqrt 3 / 2 < Real.cos (α j + Real.pi - α i + x) ∧
        Real.cos (α j + Real.pi - α i + x) - Real.sqrt 3 / 2 ≤ 1 - Real.cos x) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 j2), eventually_all.2 fun i : Fin N =>
        eventually_not_small (α j + Real.pi - α i)] with x h1 h2
      exact ⟨h1.2, h2⟩
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    obtain ⟨θ, hθI, hθ⟩ := hD.inter_open_nonempty (Ioo (α j) (α j + u)) isOpen_Ioo
      (nonempty_Ioo.2 (by linarith [mem_Ioi.1 hu]))
    obtain ⟨g1, g2⟩ := hsub (show θ - α j ∈ Ioo 0 u from ⟨by linarith [hθI.1], by linarith [hθI.2]⟩)
    have hjS : j ∈ S θ := (hS θ (hD1 θ hθ) j).2 ⟨0, by push_cast; linarith [hθI.1], by push_cast; linarith⟩
    obtain ⟨i, hi⟩ := hne _ (hD2 θ hθ)
    have t1 := hs_ge θ (hD1 θ hθ) j hjS
    have t2 := hs_ge _ (hD2 θ hθ) i hi
    have t3 := hterm _ (hD2 θ hθ) i hi
    have t4 := hcon θ (hD1 θ hθ) (hD2 θ hθ)
    have e1 : α j + Real.pi - α i + (θ - α j) = θ + Real.pi - α i := by ring
    refine g2 i ?_
    rw [e1]
    exact ⟨t3, by linarith⟩
  -- the integrals over the arcs
  have hae : ∀ᵐ θ : ℝ ∂volume, θ ∈ Wᶜ := by
    rw [ae_iff]
    simpa using hWc.measure_zero volume
  have hind : ∀ θ ∈ Wᶜ, ∀ g : Fin N → ℝ → ℝ, ∑ j, (arc (a j) (b j)).indicator (g j) θ = ∑ j ∈ S θ, g j θ := by
    intro θ hθ g
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S θ)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ j ∈ S θ), add_zero]
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : θ ∈ arc (a j) (b j) := (hS θ (hD1 θ hθ) j).1 hj
      exact indicator_of_mem hj' _
    · intro j hj
      have hj' : θ ∉ arc (a j) (b j) := fun h' => (Finset.mem_filter.1 hj).2 ((hS θ (hD1 θ hθ) j).2 h')
      exact indicator_of_notMem hj' _
  have hlen : ∑ j, (b j - a j) = 2 * Real.pi * r := by
    have e1 : ∀ j, b j - a j = ∫ θ in (0 : ℝ)..(2 * Real.pi), (arc (a j) (b j)).indicator (fun _ => (1 : ℝ)) θ := by
      intro j
      rw [integral_arc continuous_const (fun _ => rfl) (hab j).le (by linarith [hlo j, hhi j])]
      simp
    rw [Finset.sum_congr rfl fun j _ => e1 j,
      ← intervalIntegral.integral_finsetSum fun j _ => intervalIntegrable_arc continuous_const _ _ _ _]
    have e2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j, (arc (a j) (b j)).indicator (fun _ => (1 : ℝ)) θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (r : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with θ hθ _
      rw [hind θ hθ fun _ _ => 1, Finset.sum_const, hcard θ hθ]
      simp
    rw [e2, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hHint : ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ = 2 * Real.pi * (Real.sqrt 3 / 2 * r) +
      ∑ j, ∫ θ in (a j)..(b j), (Real.cos (θ - α j) - Real.sqrt 3 / 2) := by
    have hc : ∀ j, Continuous fun θ => Real.cos (θ - α j) - Real.sqrt 3 / 2 := fun j => by fun_prop
    have e1 : ∀ j, ∫ θ in (a j)..(b j), (Real.cos (θ - α j) - Real.sqrt 3 / 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (arc (a j) (b j)).indicator (fun θ => Real.cos (θ - α j) - Real.sqrt 3 / 2) θ := by
      intro j
      refine (integral_arc (hc j) (fun θ => ?_) (hab j).le (by linarith [hlo j, hhi j])).symm
      rw [show θ + 2 * Real.pi - α j = θ - α j + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hii : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
        ((arc (a j) (b j)).indicator (fun θ => Real.cos (θ - α j) - Real.sqrt 3 / 2)) volume 0 (2 * Real.pi) :=
      fun j _ => intervalIntegrable_arc (hc j) _ _ _ _
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← intervalIntegral.integral_finsetSum hii]
    have e2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j,
        (arc (a j) (b j)).indicator (fun θ => Real.cos (θ - α j) - Real.sqrt 3 / 2) θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (H θ - Real.sqrt 3 / 2 * r) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with θ hθ _
      rw [hind θ hθ fun j θ => Real.cos (θ - α j) - Real.sqrt 3 / 2, ← hs_sum θ (hD1 θ hθ), hcard θ hθ]
    rw [e2, intervalIntegral.integral_sub (hHc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hlow : 0.1183 * (2 * Real.pi * r) - 0.0174 * N ≤
      ∑ j, ∫ θ in (a j)..(b j), (Real.cos (θ - α j) - Real.sqrt 3 / 2) := by
    calc 0.1183 * (2 * Real.pi * r) - 0.0174 * N = ∑ j, (0.1183 * (b j - a j) - 0.0174) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hlen]
          simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => arc_ge (hab j) (hlo j) (hhi j) (hside j)
  -- the numbers
  have f1 : Real.pi * (1 - Real.sqrt 3 / 2) ≤ 0.4211 := by nlinarith
  have f2 : (0.43 : ℝ) * r ≤ 0.1183 * (2 * Real.pi * r) - 0.0174 * (18 * r) := by nlinarith
  nlinarith

/- ### The hypotheses can hold together: six arcs of length `π/3`, `S θ` a single arc -/

/-- The hypotheses of `exists_opposite_room` hold for six arcs centred at the multiples of `π/3`, with `m = 0`. -/
theorem opposite_room_instance : ∃ (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ)
    (S : ℝ → Finset (Fin N)), 0 < N ∧ (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite ∧ (∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) ∧
    (∀ j, a j < b j) ∧ (∀ j, α j - Real.pi / 6 ≤ a j) ∧ (∀ j, b j ≤ α j + Real.pi / 6) ∧
    (∀ j, a j ∈ Z ∧ b j ∈ Z) ∧ Continuous H ∧ Function.Periodic H (2 * Real.pi) ∧
    (∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j) ∧
    (∀ θ ∉ Z, (S θ).Nonempty) ∧ (∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) ∧
    (N : ℤ) ≤ 2 * m + 7 ∧ (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ := by
  classical
  have hp := Real.pi_pos
  let Z : Set ℝ := {θ | ∃ n : ℤ, θ = Real.pi / 6 + n * (Real.pi / 3)}
  let α : Fin 6 → ℝ := fun j => ((j : ℕ) : ℝ) * (Real.pi / 3)
  let S : ℝ → Finset (Fin 6) := fun θ => Finset.univ.filter fun j =>
    ∃ k : ℤ, α j - Real.pi / 6 ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ α j + Real.pi / 6
  let H : ℝ → ℝ := fun θ => Real.cos (Real.arccos (Real.cos (6 * θ)) / 6)
  have hnear : ∀ θ : ℝ, ∃ n : ℤ, n * (Real.pi / 3) - Real.pi / 6 ≤ θ ∧ θ ≤ n * (Real.pi / 3) + Real.pi / 6 := by
    intro θ
    have h := abs_le.1 (abs_sub_round (θ / (Real.pi / 3)))
    have e : θ = θ / (Real.pi / 3) * (Real.pi / 3) := by field_simp
    refine ⟨round (θ / (Real.pi / 3)), ?_, ?_⟩ <;> nlinarith [h.1, h.2]
  have hstrict : ∀ θ ∉ Z, ∀ n : ℤ, n * (Real.pi / 3) - Real.pi / 6 ≤ θ → θ ≤ n * (Real.pi / 3) + Real.pi / 6 →
      n * (Real.pi / 3) - Real.pi / 6 < θ ∧ θ < n * (Real.pi / 3) + Real.pi / 6 := by
    intro θ hθ n h1 h2
    refine ⟨lt_of_le_of_ne h1 fun h => hθ ⟨n - 1, ?_⟩, lt_of_le_of_ne h2 fun h => hθ ⟨n, ?_⟩⟩
    · push_cast; linarith
    · linarith
  have hkey : ∀ θ ∉ Z, ∃ j : Fin 6, S θ = {j} ∧ H θ = Real.cos (θ - α j) := by
    intro θ hθ
    obtain ⟨n, n1, n2⟩ := hnear θ
    obtain ⟨s1, s2⟩ := hstrict θ hθ n n1 n2
    have hlt : (n % 6).toNat < 6 := by omega
    have hdec : n = 6 * (n / 6) + (((n % 6).toNat : ℕ) : ℤ) := by omega
    have hdecR : (n : ℝ) = 6 * ((n / 6 : ℤ) : ℝ) + (((n % 6).toNat : ℕ) : ℝ) := by exact_mod_cast hdec
    refine ⟨⟨(n % 6).toNat, hlt⟩, ?_, ?_⟩
    · ext i
      simp only [S, α, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨k, k1, k2⟩
        obtain ⟨t1, t2⟩ := hstrict θ hθ ((i : ℕ) - 6 * k) (by push_cast; linarith) (by push_cast; linarith)
        push_cast at t1 t2
        have u1 : (n : ℝ) < ((i : ℕ) : ℝ) - 6 * k + 1 := by
          by_contra hc
          push Not at hc
          nlinarith
        have u2 : ((i : ℕ) : ℝ) - 6 * k < (n : ℝ) + 1 := by
          by_contra hc
          push Not at hc
          nlinarith
        have v1 : n < ((i : ℕ) : ℤ) - 6 * k + 1 := by exact_mod_cast u1
        have v2 : ((i : ℕ) : ℤ) - 6 * k < n + 1 := by exact_mod_cast u2
        have := i.2
        apply Fin.ext
        simp only
        omega
      · rintro rfl
        refine ⟨-(n / 6), ?_, ?_⟩ <;> simp only <;> push_cast at hdecR ⊢ <;> rw [hdecR] at n1 n2 <;> linarith
    · have e1 : Real.cos (6 * θ) = Real.cos |6 * θ - n * (2 * Real.pi)| := by
        rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi]
      have e2 : θ - ((n % 6).toNat : ℝ) * (Real.pi / 3) =
          (6 * θ - n * (2 * Real.pi)) / 6 + ((n / 6 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hdecR]; ring
      simp only [H, α]
      rw [e1, Real.arccos_cos (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩), e2,
        Real.cos_add_int_mul_two_pi, ← Real.cos_abs ((6 * θ - n * (2 * Real.pi)) / 6), abs_div,
        abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
  refine ⟨6, 0, α, fun j => α j - Real.pi / 6, fun j => α j + Real.pi / 6, H, Z, S, by norm_num, ?_, ?_,
    fun j => by linarith, fun j => le_rfl, fun j => le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · refine ((Set.finite_Icc (-1 : ℤ) 6).image fun n : ℤ => Real.pi / 6 + n * (Real.pi / 3)).subset ?_
    rintro θ ⟨⟨n, rfl⟩, h0, h1⟩
    refine ⟨n, ⟨?_, ?_⟩, rfl⟩
    · have : (-1 : ℝ) < n := by
        by_contra hc
        push Not at hc
        nlinarith
      exact_mod_cast this.le
    · have : (n : ℝ) < 6 := by
        by_contra hc
        push Not at hc
        nlinarith
      exact_mod_cast this.le
  · intro θ
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n + 6, by push_cast; ring⟩
    · rintro ⟨n, hn⟩
      exact ⟨n - 6, by push_cast; linarith⟩
  · intro j
    exact ⟨⟨(j : ℕ) - 1, by simp only [α]; push_cast; ring⟩, ⟨(j : ℕ), by simp only [α]; push_cast; ring⟩⟩
  · exact Real.continuous_cos.comp ((Real.continuous_arccos.comp (by fun_prop)).div_const 6)
  · intro θ
    simp only [H]
    have : Real.cos (6 * (θ + 2 * Real.pi)) = Real.cos (6 * θ) := by
      rw [← Real.cos_add_int_mul_two_pi (6 * θ) 6]; congr 1; push_cast; ring
    rw [this]
  · intro θ _ j
    simp [S]
  · intro θ hθ
    obtain ⟨j, hj, -⟩ := hkey θ hθ
    rw [hj]
    exact Finset.singleton_nonempty j
  · intro θ hθ
    obtain ⟨j, hj, hj'⟩ := hkey θ hθ
    rw [hj, Finset.sum_singleton, hj']
  · rw [Int.cast_zero]
    refine intervalIntegral.integral_nonneg (by linarith) fun θ _ => ?_
    have h1 := Real.arccos_nonneg (Real.cos (6 * θ))
    have h2 := Real.arccos_le_pi (Real.cos (6 * θ))
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)

end

end E99Hoop.SecOne
