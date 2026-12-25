module

public import E99Hoop.Rim.Hull

@[expose] public section

/-!
# A flat run in the frame of its chord (Lean push HFLAT, helper C)

`Flat H a N β d η`: the run of the sides `a, …, a + N - 1` has the chord `d • e β`, its corners are within `η` of the chord, its sides within `4η` of the direction `β`
(`exists_dir` gets this from the corners), and the diameter is large. The frame has its origin `mid` in the middle of the chord; `lvl` points outward, `pos` runs against the rim.
* `Flat.lvl_le`: over the chord the hull stays below level `η`;
* `Flat.mem_hull`: what is at most `G` under the chord, and `G` away from its ends, is in the hull;
* `Flat.sector`, `Flat.ends`: with 30 more to the ends, it is in the column of the run and at distance at least 10 from the two end radii;
* `Flat.depth_le`, `Flat.le_depth`: the depth is the level with its sign changed, up to `η`;
* `Flat.count`: at least `ℓ - 1` corners at positions at most `ℓ/2`, all of them different.

Used: `Rim/Hull.lean`, `Price/Coords.lean` (push HPRICE), `Exchange/RimInside.lean` (push HEXCH), `Poly/Polar.lean`, `Poly/Angles.lean` (push HPOLY).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

namespace Fr

noncomputable section

/- ### Sequences with small steps -/

theorem exists_step {f : ℕ → ℝ} {N : ℕ} {x : ℝ} (hN1 : 1 ≤ N) (h0 : x ≤ f 0) (hN : f N ≤ x) : ∃ j < N, f (j + 1) ≤ x ∧ x ≤ f j := by
  by_contra hc
  push Not at hc
  have key : ∀ j ≤ N, x ≤ f j := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih =>
      intro hj
      by_contra h
      exact absurd (hc j (by omega) (not_le.1 h).le) (not_lt.2 (ih (by omega)))
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  exact absurd (hc M (by omega) hN) (not_lt.2 (key M (by omega)))

theorem steps_le {f : ℕ → ℝ} {N : ℕ} (hs : ∀ j < N, f j - 1 ≤ f (j + 1)) (hm : ∀ j < N, f (j + 1) ≤ f j) (j m : ℕ) (h : j + m ≤ N) :
    f (j + m) ≤ f j ∧ f j - m ≤ f (j + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := hs (j + m) (by omega)
    have h4 := hm (j + m) (by omega)
    rw [show j + (m + 1) = j + m + 1 by ring]
    push_cast
    constructor <;> linarith

/-- A sequence that goes down from above `l` to below `-l` by steps of at most 1 has at least `2l - 1` members between. -/
theorem exists_window {f : ℕ → ℝ} {N : ℕ} {l : ℝ} (hl : 0 ≤ l) (hs : ∀ j < N, f j - 1 ≤ f (j + 1)) (hm : ∀ j < N, f (j + 1) ≤ f j)
    (h0 : l < f 0) (hN : f N < -l) :
    ∃ j₀ j₁ : ℕ, j₀ ≤ j₁ ∧ j₁ ≤ N ∧ (∀ j, j₀ ≤ j → j < j₁ → |f j| ≤ l) ∧ 2 * l - 1 ≤ (j₁ : ℝ) - j₀ := by
  classical
  have e0 : ∃ j, f j ≤ l := ⟨N, by linarith⟩
  have e1 : ∃ j, f j < -l := ⟨N, hN⟩
  have a1 : Nat.find e1 ≤ N := Nat.find_min' e1 hN
  have a2 : f (Nat.find e1) < -l := Nat.find_spec e1
  have a3 : f (Nat.find e0) ≤ l := Nat.find_spec e0
  have a4 : Nat.find e0 ≤ Nat.find e1 := Nat.find_min' e0 (by linarith)
  have a5 : ∀ j < Nat.find e0, l < f j := fun j hj => not_le.1 (Nat.find_min e0 hj)
  have a6 : ∀ j < Nat.find e1, -l ≤ f j := fun j hj => not_lt.1 (Nat.find_min e1 hj)
  generalize Nat.find e0 = j₀ at *
  generalize Nat.find e1 = j₁ at *
  refine ⟨j₀, j₁, a4, a1, fun j h1 h2 => abs_le.2 ⟨a6 j h2, ?_⟩, ?_⟩
  · have := (steps_le hs hm j₀ (j - j₀) (by omega)).1
    rw [show j₀ + (j - j₀) = j by omega] at this
    linarith
  · have h1 : l - 1 ≤ f j₀ := by
      rcases Nat.eq_zero_or_pos j₀ with h | h
      · rw [h]
        linarith
      · obtain ⟨m, rfl⟩ : ∃ m, j₀ = m + 1 := ⟨j₀ - 1, by omega⟩
        linarith [a5 m (by omega), hs m (by omega)]
    have h2 := (steps_le hs hm j₀ (j₁ - j₀) (by omega)).2
    rw [show j₀ + (j₁ - j₀) = j₁ by omega, Nat.cast_sub a4] at h2
    linarith

/- ### The frame of a chord -/

theorem pos_sub_pos (z₀ : ℝ²) (β : ℝ) (z z' : ℝ²) : pos z₀ (β - π) z - pos z₀ (β - π) z' = -inner ℝ (z - z') (e β) := by
  simp only [Price.pos_eq, inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord, Real.cos_sub_pi, Real.sin_sub_pi]
  ring

theorem lvl_sub_lvl (z₀ : ℝ²) (β : ℝ) (z z' : ℝ²) : lvl z₀ (β - π) z - lvl z₀ (β - π) z' = -inner ℝ (z - z') (e (β + π / 2)) := by
  simp only [Price.lvl_eq, inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord, Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem inner_normal (β : ℝ) (u : ℝ²) : inner ℝ u (e (β + π / 2)) = cross (e β) u := by
  simp only [cross, inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

/-- A vector in the frame, against a direction near the outward normal. -/
theorem inner_out (z₀ : ℝ²) (β α : ℝ) {z x : ℝ²} (h : pos z₀ (β - π) z = pos z₀ (β - π) x) :
    inner ℝ (z - x) (e (α - π / 2)) = (lvl z₀ (β - π) z - lvl z₀ (β - π) x) * Real.cos (α - β) := by
  have h1 : inner ℝ (z - x) (e β) = 0 := by linarith [pos_sub_pos z₀ β z x]
  rw [lvl_sub_lvl, Real.cos_sub]
  have hs := Real.sin_sq_add_cos_sq β
  simp only [inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two] at h1 ⊢
  linear_combination (-(z 0 - x 0) * Real.sin α + (z 1 - x 1) * Real.cos α) * hs + (Real.cos β * Real.sin α - Real.sin β * Real.cos α) * h1

variable {A : Finset ℝ²}

/-- The middle of the chord. -/
def mid (H : RimData A) (a : ℤ) (β d : ℝ) : ℝ² := H.c a + (d / 2) • e β

/-- A flat run. -/
structure Flat (H : RimData A) (a : ℤ) (N : ℕ) (β d η : ℝ) : Prop where
  η0 : 0 < η
  η1 : η ≤ 1 / 1000
  d0 : 0 < d
  N1 : 1 ≤ N
  ND : (N : ℝ) ≤ H.D / 4
  chord : H.c (a + N) - H.c a = d • e β
  lev : ∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ η
  ang : ∀ i, a ≤ i → i < a + N → |H.α i - β| ≤ 4 * η
  near : 33 / 10 / √√H.D ≤ 1 / 100

theorem small_of_sin {x : ℝ} {η : ℝ} (h1 : |x| ≤ π / 2) (h2 : |Real.sin x| ≤ 2 * η) : |x| ≤ 4 * η := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have h3 := Real.mul_abs_le_abs_sin h1
  have h4 : 1 / 2 * |x| ≤ 2 / π * |x| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith
  linarith

/-- **The direction of the chord**, chosen modulo `2π` so that all sides of the run are near it. -/
theorem exists_dir (H : RimData A) {a : ℤ} {N : ℕ} {β d η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 1000) (hd : 0 < d) (hN1 : 1 ≤ N) (hND : (N : ℝ) ≤ H.D / 4)
    (hc : H.c (a + N) - H.c a = d • e β) (hl : ∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ η) (hn : 33 / 10 / √√H.D ≤ 1 / 100) :
    ∃ m : ℤ, Flat H a N (β + m * (2 * π)) d η := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  obtain ⟨m, ⟨m1, m2⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc (Real.two_pi_pos) β (H.α a - π)
  rw [zsmul_eq_mul] at m1 m2
  refine ⟨m, ?_⟩
  have he : e (β + m * (2 * π)) = e β := e_add_int_two_pi β m
  set γ := β + m * (2 * π) with hγ
  rw [← he] at hc hl
  have hD := H.D_ge
  obtain ⟨q1, q2⟩ := sqrt_facts hD
  have hturn : ∀ i, a ≤ i → i < a + N → 0 ≤ H.α i - H.α a ∧ H.α i - H.α a ≤ 1 := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = a + n := ⟨(i - a).toNat, by omega⟩
    refine ⟨by linarith [H.α_mono.monotone h1], (H.turn_le a n).trans ?_⟩
    have h3 : (n : ℝ) ≤ H.D / 4 := le_trans (by exact_mod_cast (by omega : n ≤ N)) hND
    have h4 : 2 * n / H.D ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h5 : 9 / √H.D ≤ 9 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) q1
    have h6 : 2 * n / H.D * (1 + 9 / √H.D) ≤ 1 / 2 * (1 + 9 / 20) := mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    linarith
  have hsin : ∀ i, a ≤ i → i < a + N → |Real.sin (H.α i - γ)| ≤ 2 * η := by
    intro i h1 h2
    have h3 : Real.sin (H.α i - γ) = cross (e γ) (H.c (i + 1) - H.c a) - cross (e γ) (H.c i - H.c a) := by
      rw [← cross_e_e, ← H.c_step i]
      simp only [cross, PiLp.sub_apply]
      ring
    have h4 := abs_le.1 (hl i h1 h2.le)
    have h5 := abs_le.1 (hl (i + 1) (by omega) (by omega))
    rw [h3, abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  have ha0 := hsin a le_rfl (by omega)
  have ha1 : |H.α a - γ| ≤ π := by
    rw [abs_le]
    constructor <;> linarith
  have hcos : 0 < Real.cos (H.α a - γ) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := Real.sin_sq_add_cos_sq (H.α a - γ)
    have h2 := abs_le.1 ha0
    have h3 : Real.cos (H.α a - γ) ≤ -(99 / 100) := by nlinarith [h2.1, h2.2]
    have h4 := H.angles.le_inner_chord (-e γ) 0 a N fun i i1 i2 => by
      obtain ⟨t0, t1⟩ := hturn i i1 i2
      rw [inner_neg_right, inner_e_e, show H.α i - γ = (H.α a - γ) + (H.α i - H.α a) by ring, Real.cos_add]
      have h5 : 1 / 2 ≤ Real.cos (H.α i - H.α a) := by
        have := Real.one_sub_sq_div_two_le_cos (x := H.α i - H.α a)
        nlinarith
      have h6 := abs_le.1 (Real.abs_sin_le_one (H.α i - H.α a))
      nlinarith [h2.1, h2.2, h6.1, h6.2]
    change _ ≤ inner ℝ (H.c (a + N) - H.c a) (-e γ) at h4
    rw [hc, inner_neg_right, inner_smul_left, real_inner_self_eq_norm_sq, norm_e] at h4
    simp at h4
    linarith
  have ha2 : |H.α a - γ| ≤ π / 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hcon.le (by linarith)
    rw [Real.cos_abs] at this
    linarith
  have ha3 := abs_le.1 (small_of_sin ha2 ha0)
  exact ⟨hη0, hη1, hd, hN1, hND, hc, hl, fun i i1 i2 => small_of_sin (by
    obtain ⟨t0, t1⟩ := hturn i i1 i2
    rw [abs_le]
    constructor <;> linarith [ha3.1, ha3.2]) (hsin i i1 i2), hn⟩

namespace Flat

variable {H : RimData A} {a : ℤ} {N : ℕ} {β d η : ℝ} (F : Flat H a N β d η)

theorem pos_c (i : ℤ) : pos (mid H a β d) (β - π) (H.c i) = d / 2 - inner ℝ (H.c i - H.c a) (e β) := by
  have h := pos_sub_pos (mid H a β d) β (H.c i) (mid H a β d)
  have h0 : pos (mid H a β d) (β - π) (mid H a β d) = 0 := by simp [pos]
  rw [h0, sub_zero, show H.c i - mid H a β d = (H.c i - H.c a) - (d / 2) • e β by rw [mid]; abel, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, norm_e] at h
  rw [h]
  simp

theorem lvl_c (i : ℤ) : lvl (mid H a β d) (β - π) (H.c i) = -cross (e β) (H.c i - H.c a) := by
  have h := lvl_sub_lvl (mid H a β d) β (H.c i) (mid H a β d)
  have h0 : lvl (mid H a β d) (β - π) (mid H a β d) = 0 := by simp [lvl]
  rw [h0, sub_zero, inner_normal, show H.c i - mid H a β d = (H.c i - H.c a) + (-(d / 2)) • e β by rw [mid]; module, cross_add_right, cross_smul_right,
    cross_self, mul_zero, add_zero] at h
  exact h

theorem pos_a : pos (mid H a β d) (β - π) (H.c a) = d / 2 := by
  rw [pos_c, sub_self, inner_zero_left, sub_zero]

theorem lvl_a : lvl (mid H a β d) (β - π) (H.c a) = 0 := by
  rw [lvl_c, sub_self]
  simp [cross]

include F

theorem pos_b : pos (mid H a β d) (β - π) (H.c (a + N)) = -(d / 2) := by
  rw [pos_c, F.chord, inner_smul_left, real_inner_self_eq_norm_sq, norm_e]
  simp
  ring

theorem lvl_b : lvl (mid H a β d) (β - π) (H.c (a + N)) = 0 := by
  rw [lvl_c, F.chord, cross_smul_right, cross_self, mul_zero, neg_zero]

theorem abs_lvl_c {i : ℤ} (h1 : a ≤ i) (h2 : i ≤ a + N) : |lvl (mid H a β d) (β - π) (H.c i)| ≤ η := by
  rw [lvl_c, abs_neg]
  exact F.lev i h1 h2

theorem cos_ge {i : ℤ} (h1 : a ≤ i) (h2 : i < a + N) : 1 - 8 * η ^ 2 ≤ Real.cos (H.α i - β) := by
  have h3 := Real.one_sub_sq_div_two_le_cos (x := H.α i - β)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) (F.ang i h1 h2) 2
  rw [sq_abs] at h4
  linarith

theorem sq_small : 8 * η ^ 2 ≤ 1 / 100 := by nlinarith [F.η0, F.η1]

omit F in
theorem pos_step {i : ℤ} : pos (mid H a β d) (β - π) (H.c (i + 1)) = pos (mid H a β d) (β - π) (H.c i) - Real.cos (H.α i - β) := by
  have h := pos_sub_pos (mid H a β d) β (H.c (i + 1)) (H.c i)
  rw [H.c_step, inner_e_e] at h
  linarith

/-- The chord is nearly as long as the run. -/
theorem d_bounds : N * (1 - 8 * η ^ 2) ≤ d ∧ d ≤ N := by
  have h1 := H.angles.le_inner_chord (e β) (1 - 8 * η ^ 2) a N fun i i1 i2 => by
    rw [inner_e_e]
    exact F.cos_ge i1 i2
  have h2 := H.angles.le_inner_chord (-e β) (-1) a N fun i i1 i2 => by
    rw [inner_neg_right, inner_e_e]
    linarith [Real.cos_le_one (H.α i - β)]
  change _ ≤ inner ℝ (H.c (a + N) - H.c a) _ at h1 h2
  rw [F.chord, inner_smul_left, real_inner_self_eq_norm_sq, norm_e] at h1
  rw [F.chord, inner_neg_right, inner_smul_left, real_inner_self_eq_norm_sq, norm_e] at h2
  simp only [one_pow, mul_one, conj_trivial] at h1 h2
  constructor <;> linarith

/-- **(i)** Over the chord the hull stays below level `η`. -/
theorem lvl_le {z : ℝ²} (hz : z ∈ hull A) (hp : |pos (mid H a β d) (β - π) z| ≤ d / 2) : lvl (mid H a β d) (β - π) z ≤ η := by
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨j, hj, j1, j2⟩ := exists_step (f := fun j : ℕ => pos (mid H a β d) (β - π) (H.c (a + j))) (x := pos (mid H a β d) (β - π) z) F.N1
    (by simpa [pos_a] using p2) (by simpa [F.pos_b] using p1)
  have hj1 : a ≤ a + (j : ℤ) := by omega
  have hj2 : a + (j : ℤ) < a + N := by omega
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at j1 j2
  obtain ⟨t, t0, t1, ht, htp⟩ := exists_at_pos (convex_segment (H.c (a + j + 1)) (H.c (a + j))) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) j1 j2
  set x := (1 - t) • H.c (a + j + 1) + t • H.c (a + j) with hx
  have h1 := H.side_normal (a + j) (x := x) (by rw [segment_symm]; exact ht) hz
  rw [inner_out (mid H a β d) β _ htp.symm] at h1
  have h2 := F.cos_ge hj1 hj2
  have h3 : lvl (mid H a β d) (β - π) x ≤ η := by
    rw [hx, lvl_comb]
    have h4 := (abs_le.1 (F.abs_lvl_c hj1 hj2.le)).2
    have h5 := (abs_le.1 (F.abs_lvl_c (i := a + j + 1) (by omega) (by omega))).2
    nlinarith
  have h6 := F.sq_small
  by_contra hc
  have h7 : 0 < lvl (mid H a β d) (β - π) z - lvl (mid H a β d) (β - π) x := by linarith
  have := mul_pos h7 (by linarith : 0 < Real.cos (H.α (a + j) - β))
  linarith

/- ### The centre -/

/-- The end radii are nearly normal to the chord. -/
theorem angle_a : |H.φ a - (β - π / 2)| ≤ 1 / 50 := by
  have h1 := abs_le.1 ((H.polar.near a).trans F.near)
  have h2 := abs_le.1 (F.ang a le_rfl (by have := F.N1; omega))
  have := F.η1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem angle_b : |H.φ (a + N) - (β - π / 2)| ≤ 1 / 50 := by
  have hN := F.N1
  have h1 := abs_le.1 ((H.polar.near_next (a + N - 1)).trans F.near)
  have h2 := abs_le.1 (F.ang (a + N - 1) (by omega) (by omega))
  rw [sub_add_cancel] at h1
  have := F.η1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit F in
theorem centre_coord (i : ℤ) : pos (mid H a β d) (β - π) H.o = pos (mid H a β d) (β - π) (H.c i) + ‖H.c i - H.o‖ * Real.sin (H.φ i - (β - π / 2)) ∧
    lvl (mid H a β d) (β - π) H.o = lvl (mid H a β d) (β - π) (H.c i) - ‖H.c i - H.o‖ * Real.cos (H.φ i - (β - π / 2)) := by
  have h1 := pos_sub_pos (mid H a β d) β (H.c i) H.o
  have h2 := lvl_sub_lvl (mid H a β d) β (H.c i) H.o
  rw [H.c_polar i, inner_smul_left, inner_e_e] at h1 h2
  rw [show H.φ i - (β + π / 2) = (H.φ i - (β - π / 2)) - π by ring, Real.cos_sub_pi] at h2
  rw [show H.φ i - β = (H.φ i - (β - π / 2)) - π / 2 by ring, Real.cos_sub_pi_div_two] at h1
  simp only [conj_trivial] at h1 h2
  constructor <;> linarith

omit F in
theorem radius (H : RimData A) (i : ℤ) : 2 / 5 * H.D ≤ ‖H.c i - H.o‖ ∧ ‖H.c i - H.o‖ ≤ 3 / 5 * H.D := by
  obtain ⟨h1, h2⟩ := H.radius_bounds i
  obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
  have : 20 * √H.D ≤ H.D := by nlinarith
  constructor <;> linarith

theorem centre : |pos (mid H a β d) (β - π) H.o| ≤ H.D / 50 ∧ lvl (mid H a β d) (β - π) H.o ≤ -(H.D / 3) ∧ d ≤ H.D / 10 := by
  have hD := H.D_ge
  have hd := F.d0
  obtain ⟨a1, a2⟩ := centre_coord (H := H) (a := a) (β := β) (d := d) a
  obtain ⟨b1, -⟩ := centre_coord (H := H) (a := a) (β := β) (d := d) (a + N)
  rw [pos_a] at a1
  rw [lvl_a] at a2
  rw [F.pos_b] at b1
  obtain ⟨r1, r2⟩ := radius H a
  obtain ⟨r3, r4⟩ := radius H (a + N)
  have s1 := abs_le.1 ((Real.abs_sin_le_abs).trans F.angle_a)
  have s2 := abs_le.1 ((Real.abs_sin_le_abs).trans F.angle_b)
  have c1 := Real.one_sub_sq_div_two_le_cos (x := H.φ a - (β - π / 2))
  have c2 := pow_le_pow_left₀ (abs_nonneg _) F.angle_a 2
  rw [sq_abs] at c2
  have m1 : -(3 / 5 * H.D * (1 / 50)) ≤ ‖H.c a - H.o‖ * Real.sin (H.φ a - (β - π / 2)) := by nlinarith [s1.1]
  have m2 : ‖H.c (a + N) - H.o‖ * Real.sin (H.φ (a + N) - (β - π / 2)) ≤ 3 / 5 * H.D * (1 / 50) := by nlinarith [s2.2]
  have m3 : 2 / 5 * H.D * (99 / 100) ≤ ‖H.c a - H.o‖ * Real.cos (H.φ a - (β - π / 2)) := mul_le_mul r1 (by linarith) (by norm_num) (by positivity)
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **(ii)** What is under the chord, but not deep and not near its ends, is in the hull. -/
theorem mem_hull {G : ℝ} (hG0 : 0 ≤ G) {z : ℝ²} (h1 : -G ≤ lvl (mid H a β d) (β - π) z) (h2 : lvl (mid H a β d) (β - π) z ≤ 0)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G) : z ∈ hull A := by
  have hD := H.D_ge
  obtain ⟨o1, o2, o3⟩ := F.centre
  obtain ⟨o4, o5⟩ := abs_le.1 o1
  obtain ⟨p1, p2⟩ := abs_le.1 h3
  obtain ⟨s, s0, s1, hw, hwp⟩ := exists_at_pos (z₀ := mid H a β d) (φ := β - π) (x := pos (mid H a β d) (β - π) z) (convex_convexHull ℝ (A : Set ℝ²))
    (H.c_mem_hull (a + N)) (H.c_mem_hull a) (by rw [F.pos_b]; linarith) (by rw [pos_a]; linarith)
  have ht : 3 * G / H.D * H.D = 3 * G := div_mul_cancel₀ _ (by linarith)
  have ht0 : 0 ≤ 3 * G / H.D := div_nonneg (by linarith) (by linarith)
  have ht1 : 3 * G / H.D ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set t := 3 * G / H.D
  refine mem_of_under (convex_convexHull ℝ (A : Set ℝ²)) H.o_mem_hull (H.c_mem_hull (a + N)) (H.c_mem_hull a) hw ht0 ht1 hwp ?_ ?_ ?_ ?_ ?_
  · rw [lvl_comb, F.lvl_b, lvl_a]
    linarith
  · rw [F.pos_b]
    have : t * (d / 2 + pos (mid H a β d) (β - π) H.o) ≤ t * (H.D / 3) := mul_le_mul_of_nonneg_left (by linarith) ht0
    linarith
  · rw [F.lvl_b]
    have : t * lvl (mid H a β d) (β - π) H.o ≤ t * -(H.D / 3) := mul_le_mul_of_nonneg_left o2 ht0
    linarith
  · rw [pos_a]
    have : t * (d / 2 - pos (mid H a β d) (β - π) H.o) ≤ t * (H.D / 3) := mul_le_mul_of_nonneg_left (by linarith) ht0
    linarith
  · rw [lvl_a]
    have : t * lvl (mid H a β d) (β - π) H.o ≤ t * -(H.D / 3) := mul_le_mul_of_nonneg_left o2 ht0
    linarith

/- ### The column -/

omit F in
theorem turned {ξ x y G : ℝ} (hξ : |ξ| ≤ 1 / 50) (hG : 0 ≤ G) (hx : G + 30 ≤ x) (hy : |y| ≤ G + 1) : 10 ≤ Real.cos ξ * x + Real.sin ξ * y := by
  have c1 := Real.one_sub_sq_div_two_le_cos (x := ξ)
  have c2 := pow_le_pow_left₀ (abs_nonneg _) hξ 2
  rw [sq_abs] at c2
  have c3 : 99 / 100 * (G + 30) ≤ Real.cos ξ * x := mul_le_mul (by linarith) hx (by linarith) (by linarith)
  have c4 : |Real.sin ξ * y| ≤ 1 / 50 * (G + 1) := by
    rw [abs_mul]
    exact mul_le_mul ((Real.abs_sin_le_abs).trans hξ) hy (abs_nonneg _) (by norm_num)
  linarith [(abs_le.1 c4).1]

theorem cross_ends {G : ℝ} (hG0 : 0 ≤ G) {z : ℝ²} (h1 : -G ≤ lvl (mid H a β d) (β - π) z) (h2 : lvl (mid H a β d) (β - π) z ≤ η)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G - 30) : 10 ≤ cross (e (H.φ a)) (z - H.o) ∧ 10 ≤ -cross (e (H.φ (a + N))) (z - H.o) := by
  obtain ⟨p1, p2⟩ := abs_le.1 h3
  have hη := F.η1
  have e1 := pos_sub_pos (mid H a β d) β z (H.c a)
  have e2 := lvl_sub_lvl (mid H a β d) β z (H.c a)
  have e3 := pos_sub_pos (mid H a β d) β z (H.c (a + N))
  have e4 := lvl_sub_lvl (mid H a β d) β z (H.c (a + N))
  rw [pos_a] at e1
  rw [lvl_a] at e2
  rw [F.pos_b] at e3
  rw [F.lvl_b] at e4
  have k1 := Exchange.RimBlock.cross_corner H.polar a β z
  have k2 := Exchange.RimBlock.cross_corner H.polar (a + N) β z
  change _ = _ * inner ℝ (z - H.c a) _ + _ * inner ℝ (z - H.c a) _ at k1
  change _ = _ * inner ℝ (z - H.c (a + N)) _ + _ * inner ℝ (z - H.c (a + N)) _ at k2
  constructor
  · rw [k1]
    exact turned F.angle_a hG0 (by linarith) (by rw [abs_le]; constructor <;> linarith)
  · rw [k2]
    have := turned (x := -inner ℝ (z - H.c (a + N)) (e β)) (y := -inner ℝ (z - H.c (a + N)) (e (β + π / 2))) F.angle_b hG0 (by linarith)
      (by rw [abs_le]; constructor <;> linarith)
    linarith

/-- **(iii)** The column of the run. -/
theorem sector {G : ℝ} (hG0 : 0 ≤ G) {z : ℝ²} (h1 : -G ≤ lvl (mid H a β d) (β - π) z) (h2 : lvl (mid H a β d) (β - π) z ≤ η)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G - 30) : z ∈ Rim.sector H.o (H.φ a) (H.φ (a + N)) := by
  obtain ⟨k1, k2⟩ := F.cross_ends hG0 h1 h2 h3
  have a1 := abs_le.1 F.angle_a
  have a2 := abs_le.1 F.angle_b
  have hpi := Real.pi_gt_three
  have hN := F.N1
  refine mem_sector (H.φ_mono (by omega)) (by linarith [a1.1, a2.2]) (by linarith) ?_
  rw [cross_swap]
  linarith

/-- **(iii)** Away from the end radii. -/
theorem ends {G : ℝ} (hG0 : 0 ≤ G) {z : ℝ²} (h1 : -G ≤ lvl (mid H a β d) (β - π) z) (h2 : lvl (mid H a β d) (β - π) z ≤ η)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G - 30) : z ∈ H.ends a N := by
  obtain ⟨k1, k2⟩ := F.cross_ends hG0 h1 h2 h3
  exact ⟨le_infDist_ray (H.c_polar a) (k1.trans (le_abs_self _)), le_infDist_ray (H.c_polar (a + N)) (k2.trans (neg_le_abs _))⟩

/- ### The depth -/

/-- **(iv)** from above. -/
theorem depth_le {z : ℝ²} (hz : z ∈ hull A) (hp : |pos (mid H a β d) (β - π) z| ≤ d / 2) : depth A z ≤ η - lvl (mid H a β d) (β - π) z := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h0 := F.lvl_le hz hp
  set w := Price.pt (mid H a β d) (β - π) (pos (mid H a β d) (β - π) z) (η + δ) with hw
  have w1 : pos (mid H a β d) (β - π) w = pos (mid H a β d) (β - π) z := Price.pos_pt _ _ _ _
  have w2 : lvl (mid H a β d) (β - π) w = η + δ := Price.lvl_pt _ _ _ _
  have h1 : w ∉ hull A := fun h => by
    have := F.lvl_le h (by rw [w1]; exact hp)
    linarith
  refine (Rim.depth_le hz h1).trans ((Price.dist_le_pos_lvl (mid H a β d) (β - π) z w).trans ?_)
  rw [w1, w2, sub_self, abs_zero, zero_add, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- **(iv)** from below. -/
theorem le_depth {G : ℝ} (hG0 : 0 ≤ G) {z : ℝ²} (h1 : -G ≤ lvl (mid H a β d) (β - π) z)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - 3 * G) : -lvl (mid H a β d) (β - π) z ≤ depth A z := by
  refine Rim.le_depth H.frontier_nonempty fun y hy => ?_
  rw [Metric.mem_ball] at hy
  have k1 := abs_le.1 ((Price.abs_pos_sub_le (mid H a β d) (β - π) y z).trans hy.le)
  have k2 := abs_le.1 ((Price.abs_lvl_sub_le (mid H a β d) (β - π) y z).trans hy.le)
  have k3 := abs_le.1 h3
  exact F.mem_hull (G := 2 * G) (by linarith) (by linarith [k2.1]) (by linarith [k2.2])
    (by rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k3.1, k3.2])

/- ### The corners -/

omit F in
theorem c_inj (H : RimData A) {N : ℕ} (hN : (N : ℝ) ≤ H.D / 4) (a : ℤ) {j j' : ℕ} (hj : j ≤ N) (hj' : j' ≤ N) (h : H.c (a + j) = H.c (a + j')) : j = j' := by
  have hk : N < H.k := by
    have h1 := H.polar.le_card H.hoop H.big
    change π * H.D - 9 * π * √H.D ≤ H.k at h1
    obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
    have h2 : 20 * √H.D ≤ H.D := by nlinarith
    have hpi := Real.pi_gt_three
    have h3 : 3 * (11 / 20 * H.D) ≤ π * (11 / 20 * H.D) := mul_le_mul_of_nonneg_right hpi.le (by linarith [H.D_ge])
    have h4 : π * (20 * √H.D) ≤ π * H.D := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    have h5 : (N : ℝ) < H.k := by linarith [H.D_ge]
    exact_mod_cast h5
  have h1 := H.hoop.inj h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  obtain ⟨m, hm⟩ := h1
  have h2 : m = 0 := by
    by_contra hm0
    have h3 : (H.k : ℤ) ≤ |(H.k : ℤ) * m| := by
      rw [abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hm0)
    rw [← hm] at h3
    have h4 : |a + (j' : ℤ) - (a + j)| ≤ N := by
      rw [abs_le]
      omega
    omega
  rw [h2, mul_zero] at hm
  omega

open Classical in
/-- **(v)** The corners in a window. -/
theorem count {ℓ : ℝ} (hℓ : ℓ < d) {n : ℕ} (hn : (n : ℝ) ≤ ℓ - 1) :
    n ≤ (A.filter fun p => |pos (mid H a β d) (β - π) p| ≤ ℓ / 2 ∧ p ∈ frontier (hull A) ∧ -η ≤ lvl (mid H a β d) (β - π) p).card := by
  have hs : ∀ j < N, 0 ≤ Real.cos (H.α (a + (j : ℕ)) - β) := fun j hj => by
    linarith [F.cos_ge (i := a + j) (by omega) (by omega), F.sq_small]
  have hstep : ∀ j : ℕ, pos (mid H a β d) (β - π) (H.c (a + (j + 1 : ℕ))) = pos (mid H a β d) (β - π) (H.c (a + j)) - Real.cos (H.α (a + j) - β) := fun j => by
    rw [← pos_step]
    push_cast
    rw [add_assoc]
  obtain ⟨j₀, j₁, h1, h2, h3, h4⟩ := exists_window (f := fun j : ℕ => pos (mid H a β d) (β - π) (H.c (a + j))) (N := N) (l := ℓ / 2) (by linarith)
    (fun j hj => by simp only [hstep]; linarith [Real.cos_le_one (H.α (a + j) - β)])
    (fun j hj => by simp only [hstep]; linarith [hs j hj])
    (by simp only [Nat.cast_zero, add_zero, pos_a]; linarith) (by simp only [F.pos_b]; linarith)
  have h5 : n ≤ j₁ - j₀ := by
    have : (n : ℝ) ≤ ((j₁ - j₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub h1]
      linarith
    exact_mod_cast this
  refine h5.trans ?_
  rw [← Nat.card_Ico, ← Finset.card_image_of_injOn (s := Finset.Ico j₀ j₁) (f := fun j : ℕ => H.c (a + j))]
  · refine Finset.card_le_card fun p hp => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_filter.2 ⟨H.c_mem _, h3 j hj.1 hj.2, H.c_frontier _, (abs_le.1 (F.abs_lvl_c (by omega) (by omega))).1⟩
  · intro j hj j' hj' h
    rw [Finset.mem_coe, Finset.mem_Ico] at hj hj'
    exact c_inj H F.ND a (by omega) (by omega) h

end Flat

end

end Fr

end Rim

end E99Hoop
