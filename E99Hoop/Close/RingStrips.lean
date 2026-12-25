module

public import E99Hoop.Close.Ring
public import E99Hoop.SecOne.Cross

@[expose] public section

/-!
# E99Hoop, Lemma 1.23: the strips that start on F or on the large cell (Lean push HCLOSE)

In the setting `Ring n A X o R δ`. An oriented strip `p` (first dart, `IsStrip (core A) p`) starts on `F` when `IsEdgeT A p.1 p.2`, and on the large cell when
`IsSide X p.2 p.1` (the cell is on its right). `Bdry A X p`: one of its two ends is on `F` or on the large cell.

* `Ring.rim_strip`: a strip that starts on `F` has at most `5δ + 1` rhombi, goes inwards (`⟪z_k - o, -J d⟫` falls by more than `√3/2` per step and stays
  above `R - 7δ - 2`), and its direction `d` stays nearly tangential: `|⟪z_k - o, d⟫| ≤ tanB R δ = 2 √(δR) + (5δ + 1)/2`.
* `Ring.cell_strip`: the same outwards for a strip that starts on the large cell.
* `Ring.rim_end`, `Ring.cell_end` (Lemma 1.23 (b)): no strip has both ends on `F`, none has both on the large cell.
* `Ring.tan_le` (Lemma 1.23 (a)): the tangential bound for every strip with `Bdry A X p`.
* `not_both_tangential`: two unit directions that are both nearly tangential at two points at distance at most 2 have `|⟪d₁, d₂⟫| ≥ 1/2`, so no rhombus has
  both directions: Lemma 1.23 (c).
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT)

namespace E99Hoop.Close

open E99Hoop.SecOne

/-- The bound for the tangential part along a boundary strip. -/
noncomputable def tanB (R δ : ℝ) : ℝ := 2 * √(δ * R) + (5 * δ + 1) / 2

/-- The oriented strip `p` starts on `F` or on the large cell. -/
def BStart (A X : Finset ℝ²) (p : ℝ² × ℝ²) : Prop := IsEdgeT A p.1 p.2 ∨ IsSide X p.2 p.1

/-- One of the two ends of the strip `p` is on `F` or on the large cell. -/
def Bdry (A X : Finset ℝ²) (p : ℝ² × ℝ²) : Prop := BStart A X p ∨ BStart A X (revDart (hopEnd (core A) p))

theorem midpt_mem_segment (p : ℝ² × ℝ²) : midpt p ∈ segment ℝ p.1 p.2 :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by unfold midpt; rw [smul_add]⟩

theorem sideDir_of_unit {a b : ℝ²} (hab : dist a b = 1) : sideDir a b = b - a := by
  unfold sideDir
  rw [← dist_eq_norm, dist_comm, hab, inv_one, one_smul]

/-- The midpoint of a unit pair is hardly nearer to `o` than the two points. -/
theorem midpt_norm_sq (p : ℝ² × ℝ²) (o : ℝ²) (hp : dist p.1 p.2 = 1) :
    ‖midpt p - o‖ ^ 2 = (dist p.1 o ^ 2 + dist p.2 o ^ 2) / 2 - 1 / 4 := by
  have h1 := dist_sq_eq p.1 p.2
  rw [hp] at h1
  rw [norm_sq_eq, dist_sq_eq, dist_sq_eq]
  simp only [midpt, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  linear_combination (1 / 4 : ℝ) * h1

theorem abs_dist_midpt_le (p : ℝ² × ℝ²) (hp : dist p.1 p.2 = 1) : dist (midpt p) p.1 = 1 / 2 ∧ dist (midpt p) p.2 = 1 / 2 := by
  constructor
  · have h1 : midpt p - p.1 = (1 / 2 : ℝ) • (p.2 - p.1) := by unfold midpt; module
    rw [dist_eq_norm, h1, norm_smul, ← dist_eq_norm, dist_comm, hp]
    norm_num
  · have h1 : midpt p - p.2 = (1 / 2 : ℝ) • (p.1 - p.2) := by unfold midpt; module
    rw [dist_eq_norm, h1, norm_smul, ← dist_eq_norm, hp]
    norm_num

/-- The number behind Lemma 1.23 (a): a point that went `j` steps inwards and at most `j/2` sideways has left the ring unless `j ≤ 5δ + 1`. -/
theorem steps_le {R δ σ H T : ℝ} {j : ℝ} (hδ : 0 ≤ δ) (hsm : 10000 * δ ≤ R) (hR : 40 ≤ R) (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 = δ * R) (hj0 : 0 ≤ j)
    (hj : j ≤ 5 * δ + 2) (hH0 : 0 ≤ H) (hH : H ≤ R + δ - 17 / 20 * j) (hT : |T| ≤ 2 * σ + j / 2)
    (hn : (R - δ) ^ 2 - 1 / 4 ≤ H ^ 2 + T ^ 2) : j ≤ 5 * δ + 1 := by
  have hσR : σ ≤ R / 100 := by
    apply (pow_le_pow_iff_left₀ hσ0 (by linarith) two_ne_zero).1
    rw [hσ]
    nlinarith
  have h1 : H ^ 2 ≤ (R + δ - 17 / 20 * j) ^ 2 := pow_le_pow_left₀ hH0 hH 2
  have h2 : T ^ 2 ≤ (2 * σ + j / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hT 2
  have hjR : j ≤ 51 / 1000 * R := by linarith
  have h3 : j * (17 / 10 * (R + δ) - 39 / 40 * j - 2 * σ) ≤ 8 * (δ * R) + 1 / 4 := by nlinarith
  have h4 : 163 / 100 * R ≤ 17 / 10 * (R + δ) - 39 / 40 * j - 2 * σ := by linarith
  have h5 : j * (163 / 100 * R) ≤ 8 * (δ * R) + 1 / 4 := (mul_le_mul_of_nonneg_left h4 hj0).trans h3
  by_contra hcon
  push Not at hcon
  have h6 : (5 * δ + 1) * (163 / 100 * R) < j * (163 / 100 * R) := mul_lt_mul_of_pos_right hcon (by linarith)
  nlinarith [mul_nonneg hδ (show 0 ≤ R by linarith)]

theorem sqrt_three_gt : (17 : ℝ) / 20 < √3 / 2 := by
  have : (17 : ℝ) / 10 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

namespace Ring

variable {n : ℕ} {A X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : Ring n A X o R δ)
include h

theorem sqrt_facts : 0 ≤ √(δ * R) ∧ √(δ * R) ^ 2 = δ * R ∧ √(δ * R) ≤ R / 100 := by
  have h0 : 0 ≤ δ * R := mul_nonneg h.round.nonneg h.R_pos.le
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt h0, ?_⟩
  rw [Real.sqrt_le_left (by linarith [h.R_pos])]
  have := mul_le_mul_of_nonneg_right h.round.small h.R_pos.le
  nlinarith

theorem tanB_le : tanB R δ ≤ 4 / 125 * R + 1 / 2 := by
  unfold tanB
  obtain ⟨-, -, h1⟩ := h.sqrt_facts
  have h2 := h.round.small
  have h3 := h.R_pos
  linarith

/-- A dart of a strip has its midpoint in the ring. -/
theorem mids_ring {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) (k : ℕ) :
    (R - δ) ^ 2 - 1 / 4 ≤ ‖mids (core A) p k - o‖ ^ 2 ∧ ‖mids (core A) p k - o‖ ≤ R + δ ∧ R - δ - 1 / 2 ≤ ‖mids (core A) p k - o‖ := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 (dart_mem hp.mem k)
  have hd : dist (dart (core A) p k).1 (dart (core A) p k).2 = 1 := by
    rw [dist_comm, dist_eq_norm, dart_sub]
    exact hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex)
  have hR0 : 0 ≤ R - δ := by linarith [h.round.small, h.round.nonneg, h.R_pos]
  refine ⟨?_, ?_, ?_⟩
  · unfold mids
    rw [midpt_norm_sq _ o hd]
    have h3 := pow_le_pow_left₀ hR0 (h.le_dist h1) 2
    have h4 := pow_le_pow_left₀ hR0 (h.le_dist h2) 2
    linarith
  · rw [← dist_eq_norm]
    exact (convex_closedBall o (R + δ)).segment_subset (Metric.mem_closedBall.2 (h.dist_le h1)) (Metric.mem_closedBall.2 (h.dist_le h2))
      (midpt_mem_segment _)
  · have h3 := dist_triangle_left (dart (core A) p k).1 o (mids (core A) p k)
    have h4 : dist (mids (core A) p k) (dart (core A) p k).1 = 1 / 2 := (abs_dist_midpt_le _ hd).1
    have h5 := h.le_dist h1
    rw [h4, dist_eq_norm (mids (core A) p k) o] at h3
    linarith

/-- The two coordinates of one step: sideways less than 1/2, to the left more than 17/20 and at most 1. -/
theorem step_facts (p : ℝ² × ℝ²) (hp : IsStrip (core A) p) {k : ℕ} (hk : k < hopLen (core A) p) :
    |inner ℝ (mids (core A) p (k + 1) - o) (p.2 - p.1) - inner ℝ (mids (core A) p k - o) (p.2 - p.1)| < 1 / 2 ∧
    17 / 20 < cross (p.2 - p.1) (mids (core A) p (k + 1) - o) - cross (p.2 - p.1) (mids (core A) p k - o) ∧
    cross (p.2 - p.1) (mids (core A) p (k + 1) - o) - cross (p.2 - p.1) (mids (core A) p k - o) ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := mids_step (lex_sepCore h.lex) (lex_triCore h.lex) hk
  have e1 : mids (core A) p (k + 1) - o = (mids (core A) p (k + 1) - mids (core A) p k) + (mids (core A) p k - o) := by abel
  have h4 := abs_cross_le (p.2 - p.1) (mids (core A) p (k + 1) - mids (core A) p k)
  rw [h1, hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex), one_mul] at h4
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, inner_add_left, add_sub_cancel_right, real_inner_comm]
    exact h2
  · rw [e1, cross_add_right, add_sub_cancel_right]
    exact sqrt_three_gt.trans h3
  · rw [e1, cross_add_right, add_sub_cancel_right]
    exact (abs_le.1 h4).2

/-- **Lemma 1.23 (a) for a strip that starts on F**: it is short, it goes inwards, its direction stays nearly tangential. -/
theorem rim_strip {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) (hs : IsEdgeT A p.1 p.2) {k : ℕ} (hk : k ≤ hopLen (core A) p) :
    (k : ℝ) ≤ 5 * δ + 1 ∧ cross (p.2 - p.1) (mids (core A) p k - o) ≤ -(R - δ - k) ∧
      |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + k / 2 := by
  obtain ⟨hσ0, hσ, hσR⟩ := h.sqrt_facts
  have hδ := h.round.nonneg
  have hsm := h.round.small
  have hR := h.round.big
  have hunit : dist p.1 p.2 = 1 := by
    obtain ⟨q, hq⟩ := hp.2
    exact hq.2.1
  have hsd := sideDir_of_unit hunit
  have h0 : R - δ ≤ -cross (p.2 - p.1) (mids (core A) p 0 - o) := by
    have h1 := h.nearF.le_inner_normal hs (midpt_mem_segment p)
    rw [hsd, inner_neg_J, cross_swap] at h1
    exact h1
  have hT0 : |inner ℝ (mids (core A) p 0 - o) (p.2 - p.1)| ≤ 2 * √(δ * R) := by
    have h1 := h.nearF.abs_inner_dir_le hs (midpt_mem_segment p)
    rwa [hsd] at h1
  have key : ∀ k : ℕ, k ≤ hopLen (core A) p → (k : ℝ) ≤ 5 * δ + 1 ∧
      cross (p.2 - p.1) (mids (core A) p k - o) ≤ -(R - δ - k) ∧
      |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + k / 2 ∧
      -(R + δ - 17 / 20 * k) ≤ cross (p.2 - p.1) (mids (core A) p k - o) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 := (h.mids_ring hp 0).2.1
      have h2 := abs_cross_le (p.2 - p.1) (mids (core A) p 0 - o)
      rw [hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex), one_mul] at h2
      refine ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, ?_⟩
      push_cast
      linarith [(abs_le.1 h2).1]
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      obtain ⟨s1, s2, s3⟩ := h.step_facts p hp (show k < hopLen (core A) p by omega)
      have s1' := abs_lt.1 s1
      have i3' := abs_le.1 i3
      have hT : |inner ℝ (mids (core A) p (k + 1) - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + ((k : ℝ) + 1) / 2 := by
        rw [abs_le]
        constructor <;> linarith [s1'.1, s1'.2, i3'.1, i3'.2]
      have hC1 : cross (p.2 - p.1) (mids (core A) p (k + 1) - o) ≤ -(R - δ - (k + 1)) := by linarith
      have hC2 : -(R + δ - 17 / 20 * (k + 1)) ≤ cross (p.2 - p.1) (mids (core A) p (k + 1) - o) := by linarith
      have hsplit : ‖mids (core A) p (k + 1) - o‖ ^ 2 = (-cross (p.2 - p.1) (mids (core A) p (k + 1) - o)) ^ 2 +
          (inner ℝ (mids (core A) p (k + 1) - o) (p.2 - p.1)) ^ 2 := by
        have h1 := norm_sq_split (mids (core A) p (k + 1) - o) (hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex))
        rwa [inner_neg_J, cross_swap] at h1
      have hring := (h.mids_ring hp (k + 1)).1
      rw [hsplit] at hring
      have h2 := steps_le (j := (k : ℝ) + 1) hδ hsm hR hσ0 hσ (by positivity) (by linarith) (by linarith) (by linarith) hT hring
      push_cast
      exact ⟨h2, hC1, hT, hC2⟩
  obtain ⟨k1, k2, k3, -⟩ := key k hk
  exact ⟨k1, k2, k3⟩

/-- **Lemma 1.23 (a) for a strip that starts on the large cell**: it is short, it goes outwards, its direction stays nearly tangential. -/
theorem cell_strip {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) (hs : IsSide X p.2 p.1) {k : ℕ} (hk : k ≤ hopLen (core A) p) :
    (k : ℝ) ≤ 3 * δ ∧ R - δ + 17 / 20 * k ≤ cross (p.2 - p.1) (mids (core A) p k - o) ∧
      |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + k / 2 := by
  have hsd := sideDir_of_unit (h.unit hs)
  have hmem : mids (core A) p 0 ∈ segment ℝ p.2 p.1 := by
    rw [segment_symm]
    exact midpt_mem_segment p
  have h0 : R - δ ≤ cross (p.2 - p.1) (mids (core A) p 0 - o) := by
    have h1 := h.nearX.le_inner_normal hs hmem
    have h2 : inner ℝ (mids (core A) p 0 - o) (-J (p.1 - p.2)) = cross (p.2 - p.1) (mids (core A) p 0 - o) := by
      rw [inner_neg_J]
      simp only [cross, PiLp.sub_apply]
      ring
    rwa [hsd, h2] at h1
  have hT0 : |inner ℝ (mids (core A) p 0 - o) (p.2 - p.1)| ≤ 2 * √(δ * R) := by
    have h1 := h.nearX.abs_inner_dir_le hs hmem
    rwa [hsd, ← neg_sub p.2 p.1, inner_neg_right, abs_neg] at h1
  have key : ∀ k : ℕ, k ≤ hopLen (core A) p → R - δ + 17 / 20 * k ≤ cross (p.2 - p.1) (mids (core A) p k - o) ∧
      |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ 2 * √(δ * R) + k / 2 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨by push_cast; linarith, by push_cast; linarith⟩
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨s1, s2, -⟩ := h.step_facts p hp (show k < hopLen (core A) p by omega)
      have s1' := abs_lt.1 s1
      have i2' := abs_le.1 i2
      refine ⟨by push_cast; linarith, ?_⟩
      push_cast
      rw [abs_le]
      constructor <;> linarith [s1'.1, s1'.2, i2'.1, i2'.2]
  obtain ⟨k1, k2⟩ := key k hk
  refine ⟨?_, k1, k2⟩
  have h2 := abs_cross_le (p.2 - p.1) (mids (core A) p k - o)
  rw [hp.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex), one_mul] at h2
  linarith [(abs_le.1 h2).2, (h.mids_ring hp k).2.1, h.round.nonneg]

/-- **Lemma 1.23 (b), F:** no strip has both ends on F. -/
theorem rim_end {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) (hs : IsEdgeT A p.1 p.2) :
    ¬ IsEdgeT A (hopEnd (core A) p).2 (hopEnd (core A) p).1 := by
  intro he
  obtain ⟨h1, h2, -⟩ := h.rim_strip hp hs le_rfl
  obtain ⟨-, h3, -⟩ := h.rim_strip hp.rev he (k := 0) (Nat.zero_le _)
  have e1 : mids (core A) (revDart (hopEnd (core A) p)) 0 = mids (core A) p (hopLen (core A) p) := by
    rw [hp.mids_rev (lex_sepCore h.lex) (lex_triCore h.lex) (Nat.zero_le _), Nat.sub_zero]
  have e2 : (revDart (hopEnd (core A) p)).2 - (revDart (hopEnd (core A) p)).1 = -(p.2 - p.1) := by
    rw [revDart_fst, revDart_snd, ← hopEnd_sub (X := core A) p, neg_sub]
  have e3 : ∀ v w : ℝ², cross (-v) w = -cross v w := by
    intro v w
    simp only [cross, PiLp.neg_apply]
    ring
  rw [e1, e2, e3] at h3
  push_cast at h3
  linarith [h.round.small, h.round.big, h.round.nonneg]

/-- **Lemma 1.23 (b), the large cell:** no strip has both ends on it. -/
theorem cell_end {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) (hs : IsSide X p.2 p.1) :
    ¬ IsSide X (hopEnd (core A) p).1 (hopEnd (core A) p).2 := by
  intro he
  obtain ⟨-, h2, -⟩ := h.cell_strip hp hs le_rfl
  obtain ⟨-, h3, -⟩ := h.cell_strip hp.rev he (k := 0) (Nat.zero_le _)
  have e1 : mids (core A) (revDart (hopEnd (core A) p)) 0 = mids (core A) p (hopLen (core A) p) := by
    rw [hp.mids_rev (lex_sepCore h.lex) (lex_triCore h.lex) (Nat.zero_le _), Nat.sub_zero]
  have e2 : (revDart (hopEnd (core A) p)).2 - (revDart (hopEnd (core A) p)).1 = -(p.2 - p.1) := by
    rw [revDart_fst, revDart_snd, ← hopEnd_sub (X := core A) p, neg_sub]
  have e3 : ∀ v w : ℝ², cross (-v) w = -cross v w := by
    intro v w
    simp only [cross, PiLp.neg_apply]
    ring
  rw [e1, e2, e3] at h3
  push_cast at h3
  have h4 : (0 : ℝ) ≤ hopLen (core A) p := Nat.cast_nonneg _
  linarith [h.round.small, h.round.big, h.round.nonneg]

theorem bstart_tan {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) (hs : BStart A X p) {k : ℕ} (hk : k ≤ hopLen (core A) p) :
    |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ tanB R δ ∧ (k : ℝ) ≤ 5 * δ + 1 := by
  unfold tanB
  rcases hs with hs | hs
  · obtain ⟨h1, -, h3⟩ := h.rim_strip hp hs hk
    exact ⟨by linarith, h1⟩
  · obtain ⟨h1, -, h3⟩ := h.cell_strip hp hs hk
    have := h.round.nonneg
    exact ⟨by linarith, by linarith⟩

/-- **Lemma 1.23 (a), the direction:** all along a boundary strip its direction is nearly tangential. -/
theorem tan_le {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) (hs : Bdry A X p) {k : ℕ} (hk : k ≤ hopLen (core A) p) :
    |inner ℝ (mids (core A) p k - o) (p.2 - p.1)| ≤ tanB R δ := by
  rcases hs with hs | hs
  · exact (h.bstart_tan hp hs hk).1
  · have hS := lex_sepCore h.lex
    have ht := lex_triCore h.lex
    have h1 := (h.bstart_tan hp.rev hs (k := hopLen (core A) p - k) (by rw [hp.hopLen_rev hS ht]; omega)).1
    rw [hp.mids_rev hS ht (by omega), show hopLen (core A) p - (hopLen (core A) p - k) = k by omega, revDart_fst, revDart_snd,
      ← neg_sub (hopEnd (core A) p).2 (hopEnd (core A) p).1, hopEnd_sub, inner_neg_right, abs_neg] at h1
    exact h1

/-- **Lemma 1.23 (a), the length:** a boundary strip has at most `5δ + 1` rhombi. -/
theorem hopLen_le {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) (hs : Bdry A X p) : (hopLen (core A) p : ℝ) ≤ 5 * δ + 1 := by
  rcases hs with hs | hs
  · exact (h.bstart_tan hp hs le_rfl).2
  · have h1 := (h.bstart_tan hp.rev hs le_rfl).2
    rwa [hp.hopLen_rev (lex_sepCore h.lex) (lex_triCore h.lex)] at h1

end Ring

/-- Two directions that are nearly tangential at two points near each other are nearly parallel. -/
theorem not_both_tangential {x y d₁ d₂ : ℝ²} {τ r : ℝ} (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hτ : 0 ≤ τ) (hr : 0 < r) (hx : r ≤ ‖x‖)
    (hxy : ‖x - y‖ ≤ 2) (h1 : |inner ℝ x d₁| ≤ τ) (h2 : |inner ℝ y d₂| ≤ τ) (hb : 3 * (τ + 2) ≤ r) : 1 / 2 ≤ |inner ℝ d₁ d₂| := by
  have h2' : |inner ℝ x d₂| ≤ τ + 2 := by
    have e : inner ℝ x d₂ = inner ℝ (x - y) d₂ + inner ℝ y d₂ := by rw [← inner_add_left, sub_add_cancel]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 := abs_real_inner_le_norm (x - y) d₂
    rw [hd₂, mul_one] at h3
    linarith
  have h1' : |inner ℝ x d₁| ≤ τ + 2 := by linarith
  have a1 : (inner ℝ x d₁) ^ 2 ≤ (τ + 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
  have a2 : (inner ℝ x d₂) ^ 2 ≤ (τ + 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2' 2
  have b1 := norm_sq_split x hd₁
  have b2 := norm_sq_split x hd₂
  have key : ‖x‖ ^ 2 * inner ℝ d₁ d₂ = inner ℝ x d₁ * inner ℝ x d₂ + inner ℝ x (-J d₁) * inner ℝ x (-J d₂) := by
    rw [norm_sq_eq, inner_neg_J, inner_neg_J, inner_eq d₁ d₂, inner_eq x d₁, inner_eq x d₂, cross, cross]
    ring
  set s₁ := inner ℝ x d₁
  set s₂ := inner ℝ x d₂
  set c₁ := inner ℝ x (-J d₁)
  set c₂ := inner ℝ x (-J d₂)
  set N := ‖x‖ ^ 2
  have hN : 9 * (τ + 2) ^ 2 ≤ N := by
    have h3 := pow_le_pow_left₀ (by linarith) (hb.trans hx) 2
    calc 9 * (τ + 2) ^ 2 = (3 * (τ + 2)) ^ 2 := by ring
      _ ≤ N := h3
  have hN0 : 0 < N := pow_pos (hr.trans_le hx) 2
  have hm := sq_nonneg (τ + 2)
  have c1 : 8 / 9 * N ≤ c₁ ^ 2 := by linarith
  have c2 : 8 / 9 * N ≤ c₂ ^ 2 := by linarith
  have c3 : (8 / 9 * N) ^ 2 ≤ (|c₁| * |c₂|) ^ 2 := by
    rw [mul_pow |c₁|, sq_abs, sq_abs, sq]
    exact mul_le_mul c1 c2 (by positivity) (sq_nonneg _)
  have c4 : 8 / 9 * N ≤ |c₁ * c₂| := by
    rw [abs_mul]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 c3
  have c5 : |s₁ * s₂| ≤ 1 / 9 * N := by
    rw [abs_mul]
    have := mul_le_mul h1' h2' (abs_nonneg _) (by linarith)
    nlinarith
  have c6 : 7 / 9 * N ≤ |N * inner ℝ d₁ d₂| := by
    rw [key]
    have h3 := abs_sub_abs_le_abs_sub (c₁ * c₂) (-(s₁ * s₂))
    rw [abs_neg, sub_neg_eq_add, add_comm (c₁ * c₂)] at h3
    linarith
  rw [abs_mul, abs_of_pos hN0] at c6
  by_contra hcon
  push Not at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon hN0]

end E99Hoop.Close
