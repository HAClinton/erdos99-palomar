module

public import E99Hoop.LargeCell.Family

@[expose] public section

/-!
# E99Hoop, Section 1: three spanning families are impossible (Lean push HLARGE, piece SPAN)

A strip of the family of c from the bottom to the top and one of the family of c', where c' is c turned by -120°: the second starts on
the left of the first and ends on the right of it, over its heights, so they share a rhombus (`sp_cross`). Three such strips cross
pairwise, which the Factory's `crossingGraph_cliqueFree_of_separated` forbids (`no_three`).
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

variable {S : LexSeq}

/-- The coordinates over c from those over c'. -/
theorem sp_turn {c c' : ℝ²} (hc' : ‖c'‖ = 1) (v : ℝ²) :
    inner ℝ c v = inner ℝ c c' * inner ℝ c' v - cross c c' * cross c' v ∧
    cross c v = inner ℝ c c' * cross c' v + cross c c' * inner ℝ c' v := by
  have h : c' 0 ^ 2 + c' 1 ^ 2 = 1 := by rw [← norm_sq_eq, hc', one_pow]
  simp only [inner_eq, cross]
  constructor
  · linear_combination -(c 0 * v 0 + c 1 * v 1) * h
  · linear_combination -(c 0 * v 1 - c 1 * v 0) * h

/-- A place near the bottom or the top is near the axis. -/
theorem sp_near_axis {c y : ℝ²} (hc : ‖c‖ = 1) (hy : ‖y‖ ≤ 1 + 1 / 1000) (h : 1 - 1 / 1000 ≤ |cross c y|) :
    |inner ℝ c y| ≤ 7 / 100 ∧ |cross c y| ≤ 1 + 1 / 1000 := by
  have h1 := dist_sq_frame hc y 0
  have h2 : ‖y‖ ^ 2 = inner ℝ c y ^ 2 + cross c y ^ 2 := by simpa [cross] using h1
  have h3 : ‖y‖ ^ 2 ≤ (1 + 1 / 1000) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h4 : (1 - 1 / 1000) ^ 2 ≤ |cross c y| ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at h4
  constructor
  · refine abs_le_of_sq_le_sq ?_ (by norm_num)
    norm_num at h3 h4 ⊢
    linarith
  · refine abs_le_of_sq_le_sq ?_ (by norm_num)
    linarith [sq_nonneg (inner ℝ c y : ℝ)]

/-- Where the second strip runs, over the axis of the first: from the left to the right at heights in [-4/5, 4/5]. -/
theorem sp_cross_q {k : ℕ} {q : ℝ² × ℝ²} (hq : q ∈ S.st k) {c c' : ℝ²} (hc' : ‖c'‖ = 1)
    (hi : inner ℝ c c' = -(1 / 2 : ℝ)) (hx : cross c c' = -(√3 / 2)) (hcq : ‖edir q - c'‖ ≤ 1 / 20)
    (hB : ∀ p ∈ S.st k, ‖S.pl k p‖ ≤ 1 + 1 / 1000 ∧ ‖S.pl k (S.fin k p)‖ ≤ 1 + 1 / 1000)
    (hq0 : cross c' (S.pl k q) ≤ -1 + 1 / 1000) (hq1 : 1 - 1 / 1000 ≤ cross c' (S.pl k (S.fin k q))) :
    (inner ℝ c (spT S k q 0) ≤ -0.8 ∧ 0.8 ≤ inner ℝ c (spT S k q (S.len k q))) ∧
    (∀ s ∈ Set.Icc 0 (S.len k q : ℝ), |cross c (spT S k q s)| ≤ 0.8) ∧
    0.43 ≤ cross c (spT S k q 0) ∧ cross c (spT S k q (S.len k q)) ≤ -0.43 := by
  obtain ⟨a3, a4⟩ := sp_near_axis hc' (hB q hq).1 (by rw [abs_of_neg (by linarith)]; linarith)
  obtain ⟨b3, b4⟩ := sp_near_axis hc' (hB q hq).2 (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← spT_zero] at a3 a4 hq0
  rw [← spT_len S hq] at b3 b4 hq1
  rw [abs_le] at a3 a4 b3 b4
  have s1 : 1.732 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set r := √3 / 2 with hr
  have r1 : 0.866 < r := by rw [hr]; linarith
  have r2 : r < 0.86605 := by rw [hr]; linarith
  -- products with r
  have mr : ∀ {x m : ℝ}, |x| ≤ m → |r * x| ≤ 0.86605 * m := by
    intro x m h
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul r2.le h (abs_nonneg _) (by norm_num)
  have t : ∀ v : ℝ², inner ℝ c v = -(1 / 2) * inner ℝ c' v + r * cross c' v ∧ cross c v = -(1 / 2) * cross c' v - r * inner ℝ c' v := by
    intro v
    obtain ⟨h1, h2⟩ := sp_turn (c := c) hc' v
    rw [hi, hx] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have m0 := abs_le.1 (mr (abs_le.2 a3))
  have m1 := abs_le.1 (mr (abs_le.2 b3))
  have q0 : inner ℝ c (spT S k q 0) ≤ -0.8 := by rw [(t _).1]; nlinarith
  have q1 : 0.8 ≤ inner ℝ c (spT S k q (S.len k q)) := by rw [(t _).1]; nlinarith
  refine ⟨⟨q0, q1⟩, ?_, by rw [(t _).2]; linarith [m0.2], by rw [(t _).2]; linarith [m1.1]⟩
  have hh : ∀ s ∈ Set.Icc 0 (S.len k q : ℝ), |cross c (spT S k q s)| ≤ 0.8 := by
    intro s hs
    have l1 := sp_lip (S := S) hcq le_rfl hs.1 hs.2
    have l2 := sp_lip (S := S) hcq hs.1 hs.2 le_rfl
    have n1 := abs_le.1 (mr l1)
    have n2 := abs_le.1 (mr l2)
    have w1 := (abs_nonneg _).trans l1
    have w2 := (abs_nonneg _).trans l2
    rw [mul_sub] at n1 n2
    rw [abs_le, (t _).2]
    constructor <;> linarith [n1.1, n1.2, n2.1, n2.2, m0.1, m0.2, m1.1, m1.2, a4.1, a4.2, b4.1, b4.2]
  exact hh

/-- **Crossing.** c' is c turned by -120°. -/
theorem sp_cross {k : ℕ} {p q : ℝ² × ℝ²} (hp : p ∈ S.st k) (hq : q ∈ S.st k) {c c' : ℝ²} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (hi : inner ℝ c c' = -(1 / 2 : ℝ)) (hx : cross c c' = -(√3 / 2)) (hcp : ‖edir p - c‖ ≤ 1 / 20) (hcq : ‖edir q - c'‖ ≤ 1 / 20)
    (hB : ∀ p ∈ S.st k, ‖S.pl k p‖ ≤ 1 + 1 / 1000 ∧ ‖S.pl k (S.fin k p)‖ ≤ 1 + 1 / 1000)
    (hp0 : cross c (S.pl k p) ≤ -1 + 1 / 1000) (hp1 : 1 - 1 / 1000 ≤ cross c (S.pl k (S.fin k p)))
    (hq0 : cross c' (S.pl k q) ≤ -1 + 1 / 1000) (hq1 : 1 - 1 / 1000 ≤ cross c' (S.pl k (S.fin k q))) :
    ShareRhombus (dart (core (S.A k)) q) (S.len k q) (dart (core (S.A k)) p) (S.len k p) := by
  have hR := S.R_pos k
  have hlp : (0 : ℝ) ≤ S.len k p := Nat.cast_nonneg _
  have hlq : (0 : ℝ) ≤ S.len k q := Nat.cast_nonneg _
  obtain ⟨a1, a2⟩ := sp_near_axis hc (hB p hp).1 (by rw [abs_of_neg (by linarith)]; linarith)
  obtain ⟨b1, b2⟩ := sp_near_axis hc (hB p hp).2 (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← spT_zero] at a1 a2 hp0
  rw [← spT_len S hp] at b1 b2 hp1
  rw [abs_le] at a1 a2 b1 b2
  obtain ⟨⟨q0, q1⟩, hh, hh0, hh1⟩ := sp_cross_q hq hc' hi hx hcq hB hq0 hq1
  have ho : ∀ (p : ℝ² × ℝ²) (s : ℝ), inner ℝ (J c) (midline (dart (core (S.A k)) p) s) = cross c (S.o k) + S.R k * cross c (spT S k p s) := by
    intro p s
    rw [sp_midline S, inner_J_left, cross_add_right, cross_smul_right]
  have hu : ∀ (p : ℝ² × ℝ²) (s : ℝ), cross (J c) (midline (dart (core (S.A k)) p) s) = -inner ℝ c (S.o k) - S.R k * inner ℝ c (spT S k p s) := by
    intro p s
    rw [sp_midline S, ← inner_J_left, J_J, inner_neg_left, inner_add_right, real_inner_smul_right]
    ring
  refine IsStrip.share_of_over (S.sep k) (S.tri k) (S.mem_st.1 hp) (σ₀ := 0) (σ₁ := S.len k q) (τ₀ := 0) (τ₁ := S.len k p)
    le_rfl hlq le_rfl le_rfl hlp le_rfl (c := J c) (by rw [norm_J, hc]) ?_ ?_ ?_ ?_
  · intro s hs s' hs' hlt
    have h1 : cross c (spT S k p s) < cross c (spT S k p s') := sp_height (S := S) hcp hs hs' hlt
    have h2 := mul_lt_mul_of_pos_left h1 hR
    show inner ℝ (J c) (midline (dart (core (S.A k)) p) s) < inner ℝ (J c) (midline (dart (core (S.A k)) p) s')
    rw [ho, ho]
    linarith
  · intro s hs
    have h1 := abs_le.1 (hh s hs)
    rw [ho, ho, ho]
    constructor
    · have := mul_le_mul_of_nonneg_left (show cross c (spT S k p 0) ≤ cross c (spT S k q s) by linarith [h1.1]) hR.le
      linarith
    · have := mul_le_mul_of_nonneg_left (show cross c (spT S k q s) ≤ cross c (spT S k p (S.len k p)) by linarith [h1.2]) hR.le
      linarith
  · intro s hs he
    rw [ho, ho] at he
    have he' : cross c (spT S k p s) = cross c (spT S k q 0) := mul_left_cancel₀ hR.ne' (by linarith)
    have l := abs_le.1 (sp_lip (S := S) hcp hs.1 hs.2 le_rfl)
    rw [he'] at l
    rw [hu, hu]
    have : inner ℝ c (spT S k q 0) < inner ℝ c (spT S k p s) := by linarith [l.1, l.2, b1.1, b2.2]
    have := mul_lt_mul_of_pos_left this hR
    linarith
  · intro s hs he
    rw [ho, ho] at he
    have he' : cross c (spT S k p s) = cross c (spT S k q (S.len k q)) := mul_left_cancel₀ hR.ne' (by linarith)
    have l := abs_le.1 (sp_lip (S := S) hcp le_rfl hs.1 hs.2)
    rw [he'] at l
    rw [hu, hu]
    have : inner ℝ c (spT S k p s) < inner ℝ c (spT S k q (S.len k q)) := by linarith [l.1, l.2, a1.2, a2.1]
    have := mul_lt_mul_of_pos_left this hR
    linarith

/-- Strips of two families at 120° that share a rhombus are neighbours in the crossing graph. -/
theorem sp_adj {k : ℕ} {p q : ℝ² × ℝ²} (hp : p ∈ S.st k) (hq : q ∈ S.st k) {c c' : ℝ²} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (hi : inner ℝ c c' = -(1 / 2 : ℝ)) (hcp : ‖edir p - c‖ ≤ 1 / 20) (hcq : ‖edir q - c'‖ ≤ 1 / 20)
    (h : ShareRhombus (dart (core (S.A k)) q) (S.len k q) (dart (core (S.A k)) p) (S.len k p)) :
    (Erdos99.crossingGraph (core (S.A k))).Adj (stripEdges (core (S.A k)) q) (stripEdges (core (S.A k)) p) := by
  have hp' := S.mem_st.1 hp
  have hq' := S.mem_st.1 hq
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := h.crosses
  refine ⟨fun hT => ?_, IsStrip.stripEdges_mem (S.sep k) (S.tri k) hq', IsStrip.stripEdges_mem (S.sep k) (S.tri k) hp', Q, hQ, hQ1, hQ2⟩
  have h0 : s(q.1, q.2) ∈ stripEdges (core (S.A k)) p := by
    rw [← hT]
    exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
  rcases IsStrip.eq_or_eq_rev hp' hq' h0 with h1 | h1
  · have h2 : ‖c - c'‖ ≤ 1 / 10 := by
      calc ‖c - c'‖ = ‖(edir q - c') - (edir p - c)‖ := by rw [h1]; congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    have h3 := norm_sub_sq_real c c'
    rw [hc, hc', hi] at h3
    nlinarith [norm_nonneg (c - c')]
  · have h4 : edir q = -edir p := by rw [h1]; exact S.edir_rv k p
    have h2 : ‖c + c'‖ ≤ 1 / 10 := by
      calc ‖c + c'‖ = ‖-(edir q - c') - (edir p - c)‖ := by rw [h4]; congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)
    have h3 := norm_add_sq_real c c'
    rw [hc, hc', hi] at h3
    nlinarith [norm_nonneg (c + c')]

variable (S)

/-- **Three spanning families at 120° are impossible** (Lemma 1.14). -/
theorem no_three {ω : ℝ} (h0 : Spans S ω) (h1 : Spans S (ω + 2 * Real.pi / 3)) (h2 : Spans S (ω - 2 * Real.pi / 3)) : False := by
  have hη : (0 : ℝ) < 1 / 1000 := by norm_num
  obtain ⟨k, ⟨p, hp, p0, p1⟩, ⟨q, hq, q0, q1⟩, ⟨r, hr, r0, r1⟩, hB⟩ :=
    ((h0 _ hη).and ((h1 _ hη).and ((h2 _ hη).and (S.pl_st_le hη)))).exists
  obtain ⟨hp, hcp⟩ := Finset.mem_filter.1 hp
  obtain ⟨hq, hcq⟩ := Finset.mem_filter.1 hq
  obtain ⟨hr, hcr⟩ := Finset.mem_filter.1 hr
  have c3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have s3 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have c4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have s4 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have i02 : inner ℝ (e ω) (e (ω - 2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [inner_e_e, show ω - (ω - 2 * Real.pi / 3) = 2 * Real.pi / 3 by ring, c3]
  have x02 : cross (e ω) (e (ω - 2 * Real.pi / 3)) = -(√3 / 2) := by
    rw [cross_e_e, show ω - 2 * Real.pi / 3 - ω = -(2 * Real.pi / 3) by ring, Real.sin_neg, s3]
  have i10 : inner ℝ (e (ω + 2 * Real.pi / 3)) (e ω) = -(1 / 2 : ℝ) := by
    rw [inner_e_e, show ω + 2 * Real.pi / 3 - ω = 2 * Real.pi / 3 by ring, c3]
  have x10 : cross (e (ω + 2 * Real.pi / 3)) (e ω) = -(√3 / 2) := by
    rw [cross_e_e, show ω - (ω + 2 * Real.pi / 3) = -(2 * Real.pi / 3) by ring, Real.sin_neg, s3]
  have i21 : inner ℝ (e (ω - 2 * Real.pi / 3)) (e (ω + 2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [inner_e_e, show ω - 2 * Real.pi / 3 - (ω + 2 * Real.pi / 3) = -(4 * Real.pi / 3) by ring, Real.cos_neg, c4]
  have x21 : cross (e (ω - 2 * Real.pi / 3)) (e (ω + 2 * Real.pi / 3)) = -(√3 / 2) := by
    rw [cross_e_e, show ω + 2 * Real.pi / 3 - (ω - 2 * Real.pi / 3) = 4 * Real.pi / 3 by ring, s4]
  have a1 := sp_adj hp hr (norm_e _) (norm_e _) i02 hcp hcr (sp_cross hp hr (norm_e _) (norm_e _) i02 x02 hcp hcr hB p0 p1 r0 r1)
  have a2 := sp_adj hq hp (norm_e _) (norm_e _) i10 hcq hcp (sp_cross hq hp (norm_e _) (norm_e _) i10 x10 hcq hcp hB q0 q1 p0 p1)
  have a3 := sp_adj hr hq (norm_e _) (norm_e _) i21 hcr hcq (sp_cross hr hq (norm_e _) (norm_e _) i21 x21 hcr hcq hB r0 r1 q0 q1)
  exact Erdos99.crossingGraph_cliqueFree_of_separated (S.sep k) (S.tri k) _ (SimpleGraph.is3Clique_triple_iff.2 ⟨a2, a1.symm, a3⟩)

end E99Hoop.LargeC
