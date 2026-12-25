module

public import E99Hoop.Close.RingStrips
public import E99Hoop.SecOne.SatUses

@[expose] public section

/-!
# E99Hoop, (1.29) and Lemma 1.24: the rhombi in the ring (Lean push HCLOSE)

In the setting `Ring n A X o R δ`. `innerStrips A X`: the oriented strips with both ends on small cells (`¬ Bdry`).

* `Ring.card_innerStrips_le`: there are at most `5 w_sm` of them.
* `Ring.rhombus_cases`: every rhombus lies on an inner strip `p`; and its other strip is an inner strip too, or its step along `p` is nearly tangential
  (Lemma 1.23 (c): two boundary strips don't cross).
* `height_window`: if the step is nearly tangential and the rhombus is not flat, the height of the place along `p` lies in one of two short intervals. This
  replaces the text's count of the sides of `F` near four directions: it needs neither the sides of `F` nor that two strips cross once.
* `Ring.card_rhombi_le` (Lemma 1.24, finite form): `card 𝓡 ≤ 40/η · D + N · (2 + 40/17 · Λ) + N²`, `N` the number of inner strips,
  `Λ = ηR + δ + 5/2 (tanB + 2) + 1/4`, for each `η` in `(0, 1/2]`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT)

namespace E99Hoop.Close

open E99Hoop.SecOne

/-- The oriented strips with both ends on small cells. -/
noncomputable def innerStrips (A X : Finset ℝ²) : Finset (ℝ² × ℝ²) := (strips A).filter (fun p => ¬ Bdry A X p)

/-- The rhombus number `k` of the strip `p`. -/
noncomputable def rhombAt (Y : Finset ℝ²) (p : ℝ² × ℝ²) (k : ℕ) : Finset ℝ² :=
  {(dart Y p k).1, (dart Y p k).2, (dart Y p (k + 1)).2, (dart Y p (k + 1)).1}

section Strips

variable {Y : Finset ℝ²} (hS : Erdos99.IsSeparated Y) (ht : ¬ Erdos99.HasUnitTriangle Y)
include hS ht

/-- A dart with a rhombus on its left lies on an oriented strip. -/
theorem exists_strip_of_leftStep {r s : ℝ² × ℝ²} (hr : LeftStep Y r s) :
    ∃ p k, IsStrip Y p ∧ k < hopLen Y p ∧ dart Y p k = r := by
  have hT := Erdos99.trackOf_mem_tracks hr.rhombusEdge
  obtain ⟨p, hp, -, hiff⟩ := exists_strip_of_mem_tracks hS ht hT
  have he : s(r.1, r.2) ∈ stripEdges Y p := by
    rw [((hiff p).2 (Or.inl rfl)).2]
    exact Erdos99.mem_trackOf_self hr.rhombusEdge
  obtain ⟨k, hk, hek⟩ := mem_stripEdges.1 he
  rcases Sym2.eq_iff.1 hek with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : dart Y p k = r := (Prod.ext h1 h2).symm
    exact ⟨p, k, hp, hp.lt_of_leftStep hk (h3 ▸ hr), h3⟩
  · have h3 : dart Y (revDart (hopEnd Y p)) (hopLen Y p - k) = r := by
      rw [hp.dart_rev hS ht (Nat.sub_le _ _), show hopLen Y p - (hopLen Y p - k) = k by omega]
      exact (Prod.ext h1 h2).symm
    refine ⟨_, _, hp.rev, hp.rev.lt_of_leftStep ?_ (h3 ▸ hr), h3⟩
    rw [hp.hopLen_rev hS ht]
    exact Nat.sub_le _ _

omit hS ht in
/-- The step from a dart, for the midpoints. -/
theorem step_eq (p : ℝ² × ℝ²) {k : ℕ} (hk : k < hopLen Y p) :
    mids Y p (k + 1) - mids Y p k = (dart Y p (k + 1)).1 - (dart Y p k).1 := midpt_sub (leftStep_dart hk)

omit hS ht in
/-- The rhombus number `k`, written with the direction and the step. -/
theorem rhombAt_eq (p : ℝ² × ℝ²) {k : ℕ} (hk : k < hopLen Y p) :
    rhombAt Y p k = {(dart Y p k).1, (dart Y p k).1 + (p.2 - p.1), (dart Y p k).1 + (mids Y p (k + 1) - mids Y p k),
      (dart Y p k).1 + (p.2 - p.1) + (mids Y p (k + 1) - mids Y p k)} := by
  have h1 := dart_sub (X := Y) (p := p) k
  have h2 := dart_sub (X := Y) (p := p) (k + 1)
  have e1 : (dart Y p k).1 + (p.2 - p.1) = (dart Y p k).2 := by rw [← h1]; abel
  have e2 : (dart Y p k).1 + (mids Y p (k + 1) - mids Y p k) = (dart Y p (k + 1)).1 := by rw [step_eq p hk]; abel
  have e3 : (dart Y p k).1 + (p.2 - p.1) + (mids Y p (k + 1) - mids Y p k) = (dart Y p (k + 1)).2 := by
    rw [step_eq p hk, ← h2]
    abel
  rw [e3, e1, e2]
  unfold rhombAt
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

omit hS ht in
theorem crosses_rhombAt (p : ℝ² × ℝ²) {k : ℕ} (hk : k < hopLen Y p) : Erdos99.Crosses (stripEdges Y p) (rhombAt Y p k) := by
  refine ⟨_, mem_stripEdges.2 ⟨k, hk.le, rfl⟩, fun x hx => ?_⟩
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp [rhombAt]

omit hS ht in
/-- The rhombus read from its next side. -/
theorem leftStep_turn {r s : ℝ² × ℝ²} (hr : LeftStep Y r s) : LeftStep Y (r.2, s.2) (r.1, s.1) := by
  obtain ⟨hR, h1, h2, h3, h4, hpar, hdet⟩ := hr
  have hset : ({r.2, s.2, s.1, r.1} : Finset ℝ²) = {r.1, r.2, s.2, s.1} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpar' : s.1 - r.1 = s.2 - r.2 := by
    have e : s.1 - r.1 = s.2 - r.2 - ((s.2 - s.1) - (r.2 - r.1)) := by abel
    rw [e, hpar, sub_self, sub_zero]
  refine ⟨?_, h2, h3, h4, h1, hpar', ?_⟩
  · change ({r.2, s.2, s.1, r.1} : Finset ℝ²) ∈ _
    rw [hset]
    exact hR
  · change 0 < Erdos99.det2 (s.2 - r.2) (r.1 - r.2)
    rw [← hpar']
    unfold Erdos99.det2 at hdet ⊢
    simp only [PiLp.sub_apply] at hdet ⊢
    linarith

/-- Two strips with the same edges have the same direction up to the sign. -/
theorem abs_inner_eq_one {p p' : ℝ² × ℝ²} (hp : IsStrip Y p) (hp' : IsStrip Y p') (he : stripEdges Y p = stripEdges Y p') :
    |inner ℝ (p.2 - p.1) (p'.2 - p'.1)| = 1 := by
  have hn := hp.norm_dir hS ht
  have h1 : s(p'.1, p'.2) ∈ stripEdges Y p := by
    rw [he]
    exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
  rcases hp.eq_or_eq_rev hp' h1 with rfl | rfl
  · rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  · rw [revDart_fst, revDart_snd, ← neg_sub (hopEnd Y p).2 (hopEnd Y p).1, hopEnd_sub, inner_neg_right, abs_neg,
      real_inner_self_eq_norm_sq, hn]
    norm_num

end Strips

theorem mem_innerStrips {A X : Finset ℝ²} {p : ℝ² × ℝ²} : p ∈ innerStrips A X ↔ IsStrip (core A) p ∧ ¬ Bdry A X p := by
  unfold innerStrips
  rw [Finset.mem_filter, mem_strips]

/-- A finite set of numbers of places whose heights grow at least by `c` per step and lie in an interval of length `L`. -/
theorem card_le_of_growth {S : Finset ℕ} {f : ℕ → ℝ} {c lo hi : ℝ} (hc : 0 < c) (hlh : lo ≤ hi) (hf : ∀ i ∈ S, ∀ j ∈ S, i < j → ((j : ℝ) - i) * c ≤ f j - f i)
    (hS : ∀ i ∈ S, lo ≤ f i ∧ f i ≤ hi) : (S.card : ℝ) ≤ (hi - lo) / c + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero]
    have := div_nonneg (sub_nonneg.2 hlh) hc.le
    linarith
  · set a := S.min' hne
    set b := S.max' hne
    have ha := S.min'_mem hne
    have hb := S.max'_mem hne
    have hab : a ≤ b := S.min'_le _ hb
    have h1 : S ⊆ Finset.Icc a b := fun x hx => Finset.mem_Icc.2 ⟨S.min'_le _ hx, S.le_max' _ hx⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 : (S.card : ℝ) ≤ (b : ℝ) + 1 - a := by
      have h4 : S.card + a ≤ b + 1 := by omega
      have h5 : (S.card : ℝ) + a ≤ b + 1 := by exact_mod_cast h4
      linarith
    have h4 : ((b : ℝ) - a) * c ≤ hi - lo := by
      rcases hab.lt_or_eq with h5 | h5
      · linarith [hf a ha b hb h5, (hS a ha).1, (hS b hb).2]
      · rw [h5, sub_self, zero_mul]
        linarith
    have h5 : (b : ℝ) - a ≤ (hi - lo) / c := (le_div_iff₀ hc).2 h4
    linarith

/-- **The two windows.** At a place `x` (seen from `o`) in the ring let `w` be nearly tangential and let the unit direction `u` make a scalar product with
`w` between `1/2 - η` and `1/2` up to the sign. Then the height `cross u x` is nearly `± R/2`. -/
theorem height_window {x u w : ℝ²} {R δ η τ : ℝ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hη : η ≤ 1 / 2)
    (hx1 : R - δ - 1 / 2 ≤ ‖x‖) (hx2 : ‖x‖ ≤ R + δ) (h1 : |inner ℝ x w| ≤ τ) (h2 : 1 / 2 - η ≤ |inner ℝ u w|) (h3 : |inner ℝ u w| < 1 / 2) :
    (1 / 2 - η) * (R - δ - 1 / 2 - τ) - τ ≤ |cross u x| ∧ |cross u x| ≤ (R + δ) / 2 + τ := by
  have hsp := norm_sq_split x hw
  rw [inner_neg_J] at hsp
  have hwn : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← norm_sq_eq, hw, one_pow]
  have key : cross u x = inner ℝ x w * cross u w - cross x w * inner ℝ u w := by
    rw [inner_eq, inner_eq, cross, cross, cross]
    linear_combination (-(u 0 * x 1) + u 1 * x 0) * hwn
  have hcu : |cross u w| ≤ 1 := by
    have := abs_cross_le u w
    rwa [hu, hw, one_mul] at this
  have hcx : |cross x w| ≤ R + δ := by
    have := abs_cross_le x w
    rw [hw, mul_one] at this
    linarith
  have hcx' : R - δ - 1 / 2 - τ ≤ |cross x w| := by
    have h4 : ‖x‖ ≤ |cross x w| + |inner ℝ x w| := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      rw [hsp, add_sq, sq_abs, sq_abs]
      have := mul_nonneg (abs_nonneg (cross x w)) (abs_nonneg (inner ℝ x w))
      linarith
    linarith
  have ht1 : |inner ℝ x w * cross u w| ≤ τ := by
    rw [abs_mul]
    calc |inner ℝ x w| * |cross u w| ≤ |inner ℝ x w| * 1 := mul_le_mul_of_nonneg_left hcu (abs_nonneg _)
      _ ≤ τ := by rw [mul_one]; exact h1
  constructor
  · have h5 : (1 / 2 - η) * (R - δ - 1 / 2 - τ) ≤ |cross x w * inner ℝ u w| := by
      rw [abs_mul, mul_comm |cross x w|]
      calc (1 / 2 - η) * (R - δ - 1 / 2 - τ) ≤ (1 / 2 - η) * |cross x w| := mul_le_mul_of_nonneg_left hcx' (by linarith)
        _ ≤ |inner ℝ u w| * |cross x w| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have h6 := abs_sub_abs_le_abs_sub (cross x w * inner ℝ u w) (inner ℝ x w * cross u w)
    rw [abs_sub_comm, ← key] at h6
    linarith
  · have h5 : |cross x w * inner ℝ u w| ≤ (R + δ) / 2 := by
      rw [abs_mul]
      calc |cross x w| * |inner ℝ u w| ≤ (R + δ) * (1 / 2) := mul_le_mul hcx h3.le (abs_nonneg _) ((abs_nonneg _).trans hcx)
        _ = (R + δ) / 2 := by ring
    rw [key]
    exact (abs_sub _ _).trans (by linarith)

namespace Ring

variable {n : ℕ} {A X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : Ring n A X o R δ)
include h


/-- **There are at most `5 w_sm` oriented strips with both ends on small cells.** -/
theorem card_innerStrips_le : ((innerStrips A X).card : ℤ) ≤ 5 * smallW A X := by
  have hrev : Function.Injective revDart := fun p q hpq => by simpa using congrArg revDart hpq
  have hsub : (innerStrips A X).image revDart ⊆ (smallCells A X).biUnion ccwSides := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2⟩ := mem_innerStrips.1 hq
    rcases strip_start_cases h.lex h.three_le h1 with h3 | ⟨Q, hQ, hs⟩
    · exact absurd (Or.inl (Or.inl h3)) h2
    · refine Finset.mem_biUnion.2 ⟨Q, Finset.mem_erase.2 ⟨?_, hQ⟩, mem_ccwSides.2 hs⟩
      rintro rfl
      exact h2 (Or.inl (Or.inr hs))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hrev] at h1
  have h2 : ((smallCells A X).biUnion ccwSides).card ≤ ∑ Q ∈ smallCells A X, Q.card := by
    refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun Q hQ => ?_))
    have hc := mem_cells.1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hQ)).1
    exact card_ccwSides hc.2.1 hc.three_le
  refine le_trans ?_ h.sum_card_small_le
  exact_mod_cast h1.trans h2

/-- Every rhombus has a dart on its boundary, with the rhombus on its left. -/
theorem exists_dart {Q : Finset ℝ²} (hQ : Q ∈ Erdos99.rhombi (core A)) :
    ∃ r s, LeftStep (core A) r s ∧ Q = {r.1, r.2, s.2, s.1} := by
  have hc := isCell_of_mem_rhombi h.lex hQ
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by have := hc.three_le; omega : 0 < Q.card)
  have hs := isSide_polySucc hc.2.1 hc.three_le ha
  obtain ⟨s, hs'⟩ := exists_leftStep_of_side h.lex hQ hs
  exact ⟨_, s, hs', IsCell.eq_of_side h.lex hc (isCell_of_mem_rhombi h.lex hs'.1) hs (isSide_of_leftStep hs')⟩

/-- **(1.29) with Lemma 1.23 (c):** every rhombus lies on an inner strip `p`, at a place `k`; its other strip is an inner strip as well, or its step along `p`
is nearly tangential. -/
theorem rhombus_cases (hτ : 3 * (tanB R δ + 2) ≤ R - δ - 1 / 2) {Q : Finset ℝ²} (hQ : Q ∈ Erdos99.rhombi (core A)) :
    ∃ p ∈ innerStrips A X, ∃ k < hopLen (core A) p, Q = rhombAt (core A) p k ∧
      ((∃ p' ∈ innerStrips A X, stripEdges (core A) p ≠ stripEdges (core A) p' ∧ Erdos99.Crosses (stripEdges (core A) p') Q) ∨
        |inner ℝ (mids (core A) p k - o) (mids (core A) p (k + 1) - mids (core A) p k)| ≤ tanB R δ + 2) := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨r, s, hrs, hQe⟩ := h.exists_dart hQ
  have hrs' := leftStep_turn hrs
  obtain ⟨p, k, hp, hk, hr⟩ := exists_strip_of_leftStep hS ht hrs
  obtain ⟨p', k', hp', hk', hr'⟩ := exists_strip_of_leftStep hS ht hrs'
  have hs : dart (core A) p (k + 1) = s := LeftStep.unique hS ht (hr ▸ leftStep_dart hk) hrs
  have hs' : dart (core A) p' (k' + 1) = (r.1, s.1) := LeftStep.unique hS ht (hr' ▸ leftStep_dart hk') hrs'
  have hd : p.2 - p.1 = r.2 - r.1 := by rw [← dart_sub (X := core A) (p := p) k, hr]
  have hd' : p'.2 - p'.1 = s.2 - r.2 := by rw [← dart_sub (X := core A) (p := p') k', hr']
  have hQ1 : Q = rhombAt (core A) p k := by rw [hQe]; unfold rhombAt; rw [hr, hs]
  have hQ2 : Q = rhombAt (core A) p' k' := by
    rw [hQe]
    unfold rhombAt
    rw [hr', hs']
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨g1, g2, g3, -⟩ := leftStep_geom hS ht hrs
  have hpar : s.1 - r.1 = s.2 - r.2 := hrs'.2.2.2.2.2.1
  have hin : |inner ℝ (p.2 - p.1) (p'.2 - p'.1)| < 1 / 2 := by rw [hd, hd', ← hpar]; exact g3
  have hne : stripEdges (core A) p ≠ stripEdges (core A) p' := by
    intro he
    rw [abs_inner_eq_one hS ht hp hp' he] at hin
    norm_num at hin
  have hmm : ‖(mids (core A) p k - o) - (mids (core A) p' k' - o)‖ ≤ 1 := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    have h1 := (abs_dist_midpt_le r hrs.2.1).2
    have h2 := (abs_dist_midpt_le (r.2, s.2) hrs'.2.1).1
    have e1 : mids (core A) p k = midpt r := by unfold mids; rw [hr]
    have e2 : mids (core A) p' k' = midpt (r.2, s.2) := by unfold mids; rw [hr']
    rw [e1, e2]
    refine (dist_triangle_right _ _ r.2).trans ?_
    rw [h1, h2]
    norm_num
  have hτ0 : 0 ≤ tanB R δ := by
    unfold tanB
    have := h.round.nonneg
    positivity
  have hstep : mids (core A) p (k + 1) - mids (core A) p k = p'.2 - p'.1 := by
    rw [step_eq p hk, hr, hs, hd', hpar]
  have hstep' : mids (core A) p' (k' + 1) - mids (core A) p' k' = -(p.2 - p.1) := by
    rw [step_eq p' hk', hr', hs', hd]
    abel
  -- the tangential bound at the other midpoint
  have move : ∀ {x y d : ℝ²}, ‖x - y‖ ≤ 1 → ‖d‖ = 1 → |inner ℝ y d| ≤ tanB R δ → |inner ℝ x d| ≤ tanB R δ + 2 := by
    intro x y d hxy hdn hy
    have e : inner ℝ x d = inner ℝ (x - y) d + inner ℝ y d := by rw [← inner_add_left, sub_add_cancel]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 := abs_real_inner_le_norm (x - y) d
    rw [hdn, mul_one] at h3
    linarith
  by_cases hb : Bdry A X p
  · by_cases hb' : Bdry A X p'
    · exfalso
      have h1 := h.tan_le hp hb hk.le
      have h2 := h.tan_le hp' hb' hk'.le
      have h3 := (h.mids_ring hp k).2.2
      have h4 := not_both_tangential (hp.norm_dir hS ht) (hp'.norm_dir hS ht) hτ0 (by linarith) h3 (hmm.trans one_le_two) h1 h2 hτ
      exact absurd hin (not_lt.2 h4)
    · refine ⟨p', mem_innerStrips.2 ⟨hp', hb'⟩, k', hk', hQ2, Or.inr ?_⟩
      rw [hstep', inner_neg_right, abs_neg]
      refine move ?_ (hp.norm_dir hS ht) (h.tan_le hp hb hk.le)
      rw [norm_sub_rev]
      exact hmm
  · refine ⟨p, mem_innerStrips.2 ⟨hp, hb⟩, k, hk, hQ1, ?_⟩
    by_cases hb' : Bdry A X p'
    · right
      rw [hstep]
      exact move hmm (hp'.norm_dir hS ht) (h.tan_le hp' hb' hk'.le)
    · left
      exact ⟨p', mem_innerStrips.2 ⟨hp', hb'⟩, hne, hQ2 ▸ crosses_rhombAt p' hk'⟩

/-- The places of a strip `p` with a nearly tangential step, at a rhombus that isn't flat by `η`. -/
theorem card_window_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hτ : 3 * (tanB R δ + 2) ≤ R - δ - 1 / 2) {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) :
    (((Finset.range (hopLen (core A) p)).filter (fun k => ¬ IsFlat η (rhombAt (core A) p k) ∧
      |inner ℝ (mids (core A) p k - o) (mids (core A) p (k + 1) - mids (core A) p k)| ≤ tanB R δ + 2)).card : ℝ) ≤
      40 / 17 * (η * R + δ + 5 / 2 * (tanB R δ + 2) + 1 / 4) + 2 := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hδ := h.round.nonneg
  have hR := h.R_pos
  set τ := tanB R δ + 2 with hτdef
  have hτ0 : 2 ≤ τ := by
    rw [hτdef]
    unfold tanB
    have := Real.sqrt_nonneg (δ * R)
    linarith
  set f : ℕ → ℝ := fun k => cross (p.2 - p.1) (mids (core A) p k - o) with hf
  set lo := (1 / 2 - η) * (R - δ - 1 / 2 - τ) - τ with hlo
  set hi := (R + δ) / 2 + τ with hhi
  set K := (Finset.range (hopLen (core A) p)).filter (fun k => ¬ IsFlat η (rhombAt (core A) p k) ∧
      |inner ℝ (mids (core A) p k - o) (mids (core A) p (k + 1) - mids (core A) p k)| ≤ τ) with hK
  have hwin : ∀ k ∈ K, lo ≤ |f k| ∧ |f k| ≤ hi := by
    intro k hk
    obtain ⟨hk1, hk2, hk3⟩ := Finset.mem_filter.1 hk
    have hk1 := Finset.mem_range.1 hk1
    obtain ⟨s1, s2, -⟩ := mids_step hS ht hk1
    obtain ⟨-, r2, r3⟩ := h.mids_ring hp k
    refine height_window (hp.norm_dir hS ht) s1 hη r3 r2 hk3 ?_ s2
    by_contra hcon
    push Not at hcon
    exact hk2 ⟨_, _, _, rhombAt_eq p hk1, hp.norm_dir hS ht, s1, hcon⟩
  have hgrow : ∀ i j : ℕ, i < j → j ≤ hopLen (core A) p → ((j : ℝ) - i) * (17 / 20) ≤ f j - f i := by
    intro i j hij hj
    have h1 := cross_mids_lt hS ht hij hj
    have e : f j - f i = cross (p.2 - p.1) (mids (core A) p j - mids (core A) p i) := by
      simp only [hf, cross, PiLp.sub_apply]
      ring
    rw [e]
    have h2 : (0 : ℝ) ≤ (j : ℝ) - i := by
      have : (i : ℝ) < j := by exact_mod_cast hij
      linarith
    exact (mul_le_mul_of_nonneg_left sqrt_three_gt.le h2).trans h1.le
  have hKle : ∀ k ∈ K, k ≤ hopLen (core A) p := fun k hk => (Finset.mem_range.1 (Finset.mem_filter.1 hk).1).le
  have hlen : hi - lo ≤ η * R + δ + 5 / 2 * τ + 1 / 4 := by
    rw [hhi, hlo]
    nlinarith [mul_nonneg hη0.le hδ, mul_nonneg hη0.le (show 0 ≤ τ by linarith)]
  have hlh : lo ≤ hi := by
    rw [hhi, hlo]
    have h1 : (1 / 2 - η) * (R - δ - 1 / 2 - τ) ≤ 1 / 2 * (R - δ - 1 / 2 - τ) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hsplit : K ⊆ K.filter (fun k => lo ≤ f k ∧ f k ≤ hi) ∪ K.filter (fun k => -hi ≤ f k ∧ f k ≤ -lo) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hwin k hk
    rcases le_total 0 (f k) with h3 | h3
    · rw [abs_of_nonneg h3] at h1 h2
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, h1, h2⟩)
    · rw [abs_of_nonpos h3] at h1 h2
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, by linarith, by linarith⟩)
  have c1 := card_le_of_growth (S := K.filter (fun k => lo ≤ f k ∧ f k ≤ hi)) (f := f) (c := 17 / 20) (by norm_num) hlh
    (fun i _ j hj hij => hgrow i j hij (hKle j (Finset.mem_filter.1 hj).1)) (fun i hi => (Finset.mem_filter.1 hi).2)
  have c2 := card_le_of_growth (S := K.filter (fun k => -hi ≤ f k ∧ f k ≤ -lo)) (f := f) (c := 17 / 20) (by norm_num) (neg_le_neg hlh)
    (fun i _ j hj hij => hgrow i j hij (hKle j (Finset.mem_filter.1 hj).1)) (fun i hi => (Finset.mem_filter.1 hi).2)
  have c3 : (K.card : ℝ) ≤ (K.filter (fun k => lo ≤ f k ∧ f k ≤ hi)).card + (K.filter (fun k => -hi ≤ f k ∧ f k ≤ -lo)).card := by
    exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have c4 : (hi - lo) / (17 / 20) ≤ 20 / 17 * (η * R + δ + 5 / 2 * τ + 1 / 4) := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have c5 : (-lo - -hi) / (17 / 20) = (hi - lo) / (17 / 20) := by ring
  rw [c5] at c2
  linarith

/-- **Lemma 1.24, finite form.** -/
theorem card_rhombi_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hτ : 3 * (tanB R δ + 2) ≤ R - δ - 1 / 2) :
    ((Erdos99.rhombi (core A)).card : ℝ) ≤ 40 / η * Metric.diam (A : Set ℝ²) +
      (innerStrips A X).card * (40 / 17 * (η * R + δ + 5 / 2 * (tanB R δ + 2) + 1 / 4) + 2) + ((innerStrips A X).card : ℝ) ^ 2 := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  set I := innerStrips A X with hI
  set 𝓡 := Erdos99.rhombi (core A) with h𝓡
  set K : ℝ² × ℝ² → Finset ℕ := fun p => (Finset.range (hopLen (core A) p)).filter (fun k => ¬ IsFlat η (rhombAt (core A) p k) ∧
      |inner ℝ (mids (core A) p k - o) (mids (core A) p (k + 1) - mids (core A) p k)| ≤ tanB R δ + 2) with hK
  set S1 := 𝓡.filter (IsFlat η) with hS1
  set S2 := I.biUnion (fun p => (K p).image (rhombAt (core A) p)) with hS2
  set S3 := ((I ×ˢ I).filter (fun x => stripEdges (core A) x.1 ≠ stripEdges (core A) x.2)).biUnion (fun x =>
    𝓡.filter (fun Q => Erdos99.Crosses (stripEdges (core A) x.1) Q ∧ Erdos99.Crosses (stripEdges (core A) x.2) Q)) with hS3
  have hsub : 𝓡 ⊆ S1 ∪ S2 ∪ S3 := by
    intro Q hQ
    by_cases hfl : IsFlat η Q
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hQ, hfl⟩))
    · obtain ⟨p, hp, k, hk, rfl, hc⟩ := h.rhombus_cases hτ hQ
      rcases hc with ⟨p', hp', hne, hcr⟩ | hc
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(p, p'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hp'⟩, hne⟩, ?_⟩)
        exact Finset.mem_filter.2 ⟨hQ, crosses_rhombAt p hk, hcr⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨k, ?_, rfl⟩⟩))
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hfl, hc⟩
  have c0 : (𝓡.card : ℝ) ≤ S1.card + S2.card + S3.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S1 ∪ S2) S3
    have h3 := Finset.card_union_le S1 S2
    exact_mod_cast (by omega : 𝓡.card ≤ S1.card + S2.card + S3.card)
  have c1 : (S1.card : ℝ) ≤ 40 / η * Metric.diam (A : Set ℝ²) := card_flat_rhombi_le h.lex h.three_le hη0
  have c2 : (S2.card : ℝ) ≤ I.card * (40 / 17 * (η * R + δ + 5 / 2 * (tanB R δ + 2) + 1 / 4) + 2) := by
    have h1 : (S2.card : ℝ) ≤ ∑ p ∈ I, ((K p).card : ℝ) := by
      have h2 : S2.card ≤ ∑ p ∈ I, (K p).card := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => Finset.card_image_le)
      exact_mod_cast h2
    refine h1.trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => h.card_window_le hη0 hη hτ (mem_innerStrips.1 hp).1
  have c3 : (S3.card : ℝ) ≤ (I.card : ℝ) ^ 2 := by
    have h1 : S3.card ≤ ((I ×ˢ I).filter (fun x => stripEdges (core A) x.1 ≠ stripEdges (core A) x.2)).card * 1 := by
      refine Finset.card_biUnion_le_card_mul _ _ _ fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx3, hx4⟩ := Finset.mem_product.1 hx1
      exact Erdos99.tracks_cross_at_most_once_of_separated hS ht ((mem_innerStrips.1 hx3).1.stripEdges_mem hS ht)
        ((mem_innerStrips.1 hx4).1.stripEdges_mem hS ht) hx2
    have h2 : S3.card ≤ I.card * I.card := by
      rw [← Finset.card_product]
      exact (h1.trans (le_of_eq (mul_one _))).trans (Finset.card_filter_le _ _)
    rw [sq]
    exact_mod_cast h2
  linarith

end Ring

end E99Hoop.Close
