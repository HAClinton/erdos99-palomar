module

public import E99Hoop.Corner.StripsThick

@[expose] public section

/-!
# E99Hoop, Proposition 1.31: a long strip runs on one side of the centre (Lean push HCORNER, helper STRIPS)

The height of the place `j` of a strip `q` is `⟪mids q j - o, q.2 - q.1⟫`: it changes by less than 1/2 per step.

* `StripsRev.abs_height`: where a boundary strip crosses `q`, the height is at least `3/4 R` up to the sign; `StripsRev.pos_high`: where a connecting strip
  crosses `q` positively, it is at least `3/4 R`.
* `StripsRev.card_low_le`: at most `card innerStrips` rhombi of `q` have a height below `3/4 R` up to the sign.
* `StripsRev.stay_high`: so between two places the height stays above `3/4 R - 1 - K` once it was above `3/4 R`.
* `stripRev`: no strip is crossed positively in both of its orientations.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

namespace StripsRev

open StripsThick

/-- A sequence with steps at most 1 that starts above `H` and is below `H` in absolute value at most `K` times stays above `H - 1 - K`. -/
theorem stay_high {f : ℕ → ℝ} {a b K : ℕ} {H : ℝ} (hstep : ∀ j, a ≤ j → j < b → |f (j + 1) - f j| ≤ 1) (ha : H ≤ f a)
    (hc : ((Finset.Ico a b).filter (fun j => |f j| < H)).card ≤ K) (hK : (K : ℝ) + 1 < 2 * H) :
    ∀ j, a ≤ j → j ≤ b → H - 1 - K ≤ f j := by
  have key : ∀ j, a ≤ j → j ≤ b → H - 1 - (((Finset.Ico a j).filter (fun i => |f i| < H)).card : ℝ) ≤ f j := by
    intro j haj
    induction j, haj using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      linarith
    | succ j haj ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (abs_le.1 (hstep j haj (by omega))).1
      have hle : ((Finset.Ico a j).filter (fun i => |f i| < H)).card ≤ K :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))).trans hc
      have hle' : (((Finset.Ico a j).filter (fun i => |f i| < H)).card : ℝ) ≤ K := by exact_mod_cast hle
      have hI : Finset.Ico a (j + 1) = insert j (Finset.Ico a j) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hI, Finset.filter_insert]
      split_ifs with hlow
      · rw [Finset.card_insert_of_notMem (by simp)]
        push_cast
        linarith
      · have h3 : H ≤ f j := by
          rcases le_abs.1 (not_lt.1 hlow) with h4 | h4
          · exact h4
          · linarith
        have h4 : (0 : ℝ) ≤ ((Finset.Ico a j).filter (fun i => |f i| < H)).card := Nat.cast_nonneg _
        linarith
  intro j h1 h2
  have h3 := key j h1 h2
  have hle : ((Finset.Ico a j).filter (fun i => |f i| < H)).card ≤ K :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right h2))).trans hc
  have hle' : (((Finset.Ico a j).filter (fun i => |f i| < H)).card : ℝ) ≤ K := by exact_mod_cast hle
  linarith

theorem inner_split {u : ℝ²} (hu : ‖u‖ = 1) (x d : ℝ²) : inner ℝ x d = inner ℝ x u * inner ℝ u d + cross u x * cross u d := by
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  rw [inner_eq, inner_eq, inner_eq, cross, cross]
  linear_combination (-(x 0 * d 0) - x 1 * d 1) * h

section InRing

variable {n : ℕ} {A X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : Ring n A X o R δ)
include h

theorem tanB_nonneg : 0 ≤ tanB R δ := by
  unfold tanB
  have := h.round.nonneg
  positivity

/-- Where a boundary strip `p` crosses `q`, the height along `q` is large. -/
theorem abs_height {p q : ℝ² × ℝ²} (hp : IsStrip (core A) p) (hq : IsStrip (core A) q) {k l : ℕ} (hk : k < hopLen (core A) p)
    (hl : l < hopLen (core A) q) (he : rhombAt (core A) p k = rhombAt (core A) q l)
    (hd : mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1) (hb : Bdry A X p) :
    3 / 4 * R ≤ |inner ℝ (mids (core A) q l - o) (q.2 - q.1)| := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨-, hmm, hin, -⟩ := crossing_facts hS ht hp hq hk hl he hd
  have hu := hp.norm_dir hS ht
  have hdn := hq.norm_dir hS ht
  have hc := (mids_step hS ht hk).2.2
  rw [hd] at hc
  have hc' := sqrt_three_gt.trans hc
  have h1 := h.tan_le hp hb hk.le
  have h2 := (h.mids_ring hp k).2.2
  have hτ := h.tanB_le
  have hτ0 := tanB_nonneg h
  set x := mids (core A) p k - o with hx
  set u := p.2 - p.1
  set d := q.2 - q.1
  have hsp := norm_sq_split x hu
  rw [inner_neg_J, cross_swap] at hsp
  have h3 : ‖x‖ ≤ |cross u x| + |inner ℝ x u| := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    rw [hsp, add_sq, sq_abs, sq_abs, neg_sq]
    have := mul_nonneg (abs_nonneg (cross u x)) (abs_nonneg (inner ℝ x u))
    linarith
  have h4 : 17 / 20 * |cross u x| ≤ |cross u x * cross u d| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hc'.le.trans (le_abs_self _)) (abs_nonneg _)
  have h5 : |inner ℝ x u * inner ℝ u d| ≤ tanB R δ * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul h1 hin.le (abs_nonneg _) hτ0
  have h6 : |cross u x * cross u d| ≤ |inner ℝ x d| + |inner ℝ x u * inner ℝ u d| := by
    have e : cross u x * cross u d = inner ℝ x d - inner ℝ x u * inner ℝ u d := by rw [inner_split hu x d]; ring
    rw [e]
    exact abs_sub _ _
  have h7 : |inner ℝ x d| ≤ |inner ℝ (mids (core A) q l - o) d| + 1 := by
    have e : inner ℝ x d = inner ℝ (mids (core A) q l - o) d + inner ℝ (mids (core A) p k - mids (core A) q l) d := by
      rw [← inner_add_left, hx]
      congr 1
      abel
    have h8 := abs_real_inner_le_norm (mids (core A) p k - mids (core A) q l) d
    rw [hdn, mul_one] at h8
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  linarith [h.round.small, h.round.big, h.round.nonneg]

/-- Where a connecting strip crosses `q` positively, the height along `q` is large and positive. -/
theorem pos_high {p q : ℝ² × ℝ²} (hp : IsConn A X p) (hq : IsStrip (core A) q) {k l : ℕ} (hk : k < hopLen (core A) p)
    (hl : l < hopLen (core A) q) (he : rhombAt (core A) p k = rhombAt (core A) q l)
    (hd : mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1) : 3 / 4 * R ≤ inner ℝ (mids (core A) q l - o) (q.2 - q.1) := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨-, hmm, hin, -⟩ := crossing_facts hS ht hp.1 hq hk hl he hd
  have hu := hp.1.norm_dir hS ht
  have hdn := hq.norm_dir hS ht
  have hc := (mids_step hS ht hk).2.2
  rw [hd] at hc
  have hc' := sqrt_three_gt.trans hc
  have h1 := h.tan_le hp.1 (Or.inl (Or.inr hp.2.1)) hk.le
  have h2 := (h.cell_strip hp.1 hp.2.1 hk.le).2.1
  have hτ := h.tanB_le
  have hτ0 := tanB_nonneg h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set x := mids (core A) p k - o with hx
  set u := p.2 - p.1
  set d := q.2 - q.1
  have h4 : (R - δ) * (17 / 20) ≤ cross u x * cross u d :=
    mul_le_mul (by linarith) hc'.le (by norm_num) (by linarith [h.round.small, h.round.big, h.round.nonneg])
  have h5 : |inner ℝ x u * inner ℝ u d| ≤ tanB R δ * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul h1 hin.le (abs_nonneg _) hτ0
  have h6 := inner_split hu x d
  have h7 : inner ℝ x d ≤ inner ℝ (mids (core A) q l - o) d + 1 := by
    have e : inner ℝ x d = inner ℝ (mids (core A) q l - o) d + inner ℝ (mids (core A) p k - mids (core A) q l) d := by
      rw [← inner_add_left, hx]
      congr 1
      abel
    have h8 := real_inner_le_norm (mids (core A) p k - mids (core A) q l) d
    rw [hdn, mul_one] at h8
    linarith
  linarith [h.round.small, h.round.big, h.round.nonneg, (abs_le.1 h5).1]

/-- The height changes by less than 1/2 per step. -/
theorem height_step {q : ℝ² × ℝ²} (hq : IsStrip (core A) q) {j : ℕ} (hj : j < hopLen (core A) q) :
    |inner ℝ (mids (core A) q (j + 1) - o) (q.2 - q.1) - inner ℝ (mids (core A) q j - o) (q.2 - q.1)| ≤ 1 :=
  ((h.step_facts q hq hj).1.trans (by norm_num)).le

/-- At most `card innerStrips` rhombi of a strip have a small height. -/
theorem card_low_le {q : ℝ² × ℝ²} (hq : IsStrip (core A) q) : ((Finset.range (hopLen (core A) q)).filter
    (fun j => |inner ℝ (mids (core A) q j - o) (q.2 - q.1)| < 3 / 4 * R)).card ≤ (innerStrips A X).card := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have ex : ∀ j, j < hopLen (core A) q → ∃ s, IsStrip (core A) s ∧ ∃ i < hopLen (core A) s,
      rhombAt (core A) s i = rhombAt (core A) q j ∧ mids (core A) s (i + 1) - mids (core A) s i = q.2 - q.1 := by
    intro j hj
    -- the strip across, run in the sense in which its step is the direction of `q`
    obtain ⟨s, i, hs, hi, h1, h2⟩ := exists_crossing hS ht hj
    obtain ⟨h3, -, -, -⟩ := crossing_facts hS ht hq hs hj hi h1 h2
    refine ⟨_, hs.rev, hopLen (core A) s - (i + 1), ?_, ?_, ?_⟩
    · rw [hs.hopLen_rev hS ht]
      omega
    · unfold rhombAt
      rw [hs.dart_rev hS ht (by omega), hs.dart_rev hS ht (by omega), show hopLen (core A) s - (hopLen (core A) s - (i + 1)) = i + 1 by omega,
        show hopLen (core A) s - (hopLen (core A) s - (i + 1) + 1) = i by omega]
      unfold rhombAt at h1
      rw [h1]
      ext z
      simp only [revDart_fst, revDart_snd, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · rw [hs.mids_rev hS ht (by omega), hs.mids_rev hS ht (by omega), show hopLen (core A) s - (hopLen (core A) s - (i + 1)) = i + 1 by omega,
        show hopLen (core A) s - (hopLen (core A) s - (i + 1) + 1) = i by omega, ← neg_sub, h3, neg_neg]
  choose! f hf using ex
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro j hj
    obtain ⟨hj, hlow⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    have hj := Finset.mem_range.1 hj
    obtain ⟨h1, i, hi, h2, h3⟩ := hf j hj
    refine Finset.mem_coe.2 (mem_innerStrips.2 ⟨h1, fun hb => ?_⟩)
    exact absurd hlow (not_lt.2 (abs_height h h1 hq hi hj h2 h3 hb))
  · intro j hj j' hj' hjj
    have hj := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).1
    obtain ⟨h1, i, hi, h2, h3⟩ := hf j hj
    obtain ⟨-, i', hi', h2', -⟩ := hf j' hj'
    rw [← hjj] at hi' h2'
    exact (rhombAt_unique hS ht h1 hq (crossing_facts hS ht h1 hq hi hj h2 h3).2.2.2 hi hi' hj hj' h2 h2').2

/-- **A strip stays on one side:** once the height is above `3/4 R`, it stays above `3/4 R - 1 - K`. -/
theorem height_stays {q : ℝ² × ℝ²} (hq : IsStrip (core A) q) {K a b : ℕ} (hK : (innerStrips A X).card ≤ K) (hKR : (K : ℝ) + 1 ≤ R)
    (hb : b ≤ hopLen (core A) q) (ha : 3 / 4 * R ≤ inner ℝ (mids (core A) q a - o) (q.2 - q.1)) :
    ∀ j, a ≤ j → j ≤ b → 3 / 4 * R - 1 - K ≤ inner ℝ (mids (core A) q j - o) (q.2 - q.1) := by
  refine stay_high (f := fun j => inner ℝ (mids (core A) q j - o) (q.2 - q.1)) (fun j _ hj => height_step h hq (by omega)) ha ?_
    (by linarith [h.round.big])
  refine le_trans (Finset.card_le_card ?_) ((card_low_le h hq).trans hK)
  refine Finset.filter_subset_filter _ fun j hj => ?_
  exact Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hj).2; omega)

/-- The same on the other side. -/
theorem height_stays_neg {q : ℝ² × ℝ²} (hq : IsStrip (core A) q) {K a b : ℕ} (hK : (innerStrips A X).card ≤ K) (hKR : (K : ℝ) + 1 ≤ R)
    (hb : b ≤ hopLen (core A) q) (ha : inner ℝ (mids (core A) q a - o) (q.2 - q.1) ≤ -(3 / 4 * R)) :
    ∀ j, a ≤ j → j ≤ b → 3 / 4 * R - 1 - K ≤ -inner ℝ (mids (core A) q j - o) (q.2 - q.1) := by
  refine stay_high (f := fun j => -inner ℝ (mids (core A) q j - o) (q.2 - q.1)) (fun j _ hj => ?_) (by linarith) ?_ (by linarith [h.round.big])
  · have h1 := height_step h hq (show j < hopLen (core A) q by omega)
    rw [← abs_neg] at h1
    convert h1 using 2
    ring
  · refine le_trans (Finset.card_le_card ?_) ((card_low_le h hq).trans hK)
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := (Finset.mem_Ico.1 h1).2; omega), ?_⟩
    rwa [abs_neg] at h2

omit h in
theorem rev_dir (Y : Finset ℝ²) (q : ℝ² × ℝ²) : (revDart (hopEnd Y q)).2 - (revDart (hopEnd Y q)).1 = -(q.2 - q.1) := by
  rw [revDart_fst, revDart_snd, ← hopEnd_sub (X := Y) q, neg_sub]

theorem rev_mem_inner {q : ℝ² × ℝ²} (hq : q ∈ innerStrips A X) : revDart (hopEnd (core A) q) ∈ innerStrips A X := by
  obtain ⟨h1, h2⟩ := mem_innerStrips.1 hq
  refine mem_innerStrips.2 ⟨h1.rev, fun hb => h2 ?_⟩
  rcases hb with hb | hb
  · exact Or.inr hb
  · rw [h1.hopEnd_rev (lex_sepCore h.lex) (lex_triCore h.lex), revDart_revDart] at hb
    exact Or.inl hb

/-- No strip is crossed positively in both of its orientations. -/
theorem not_pos_rev {K : ℕ} (hK : (innerStrips A X).card ≤ K) (hKR : (K : ℝ) + 1 ≤ R) {q p p' : ℝ² × ℝ²} (hp : PosCross A X p q) :
    ¬ PosCross A X p' (revDart (hopEnd (core A) q)) := by
  intro hp'
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨c, hqi, k, hk, l, hl, he, hd⟩ := hp
  obtain ⟨c', -, k', hk', l', hl', he', hd'⟩ := hp'
  have hq := (mem_innerStrips.1 hqi).1
  have h1 := pos_high h c hq hk hl he hd
  have h2 := pos_high h c' hq.rev hk' hl' he' hd'
  rw [hq.hopLen_rev hS ht] at hl'
  rw [rev_dir, inner_neg_right, hq.mids_rev hS ht hl'.le] at h2
  have hR := h.round.big
  rcases le_total l (hopLen (core A) q - l') with hle | hle
  · have h3 := height_stays h hq hK hKR (Nat.sub_le _ _) h1 _ hle le_rfl
    linarith
  · have h3 := height_stays_neg h hq hK hKR hl.le (by linarith) _ hle le_rfl
    linarith

end InRing

end StripsRev

open StripsRev in
/-- **A long strip runs on one side of the centre.** -/
theorem stripRev : StripRev := by
  intro K
  refine ⟨K + 1, fun n A X o R δ h hR hK => ?_⟩
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hsub : posStrips A X ⊆ innerStrips A X := Finset.filter_subset _ _
  have hinj : (posStrips A X).card ≤ (innerStrips A X \ posStrips A X).card := by
    refine Finset.card_le_card_of_injOn (fun q => revDart (hopEnd (core A) q)) ?_ ?_
    · intro q hq
      obtain ⟨h1, p, hp⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨rev_mem_inner h h1, fun h2 => ?_⟩)
      obtain ⟨-, p', hp'⟩ := Finset.mem_filter.1 h2
      exact not_pos_rev h hK hR hp hp'
    · intro q hq q' hq' hqq
      have h1 := (mem_innerStrips.1 (hsub (Finset.mem_coe.1 hq))).1
      have h2 := (mem_innerStrips.1 (hsub (Finset.mem_coe.1 hq'))).1
      have h3 := congrArg (fun r => revDart (hopEnd (core A) r)) hqq
      simp only at h3
      rw [h1.hopEnd_rev hS ht, h2.hopEnd_rev hS ht, revDart_revDart, revDart_revDart] at h3
      exact h3
  have h4 := Finset.card_sdiff_add_card_eq_card hsub
  omega

end E99Hoop.Corner
