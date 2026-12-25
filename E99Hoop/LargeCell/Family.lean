module

public import E99Hoop.LargeCell.Base
public import E99Hoop.SecOne.Cross
public import Erdos99Lean.DiscPacking

@[expose] public section

/-!
# E99Hoop, Section 1: the strips of one family (Lean push HLARGE, piece SPAN)

`spT S k p t` (0 ≤ t ≤ `S.len k p`) is the scaled midline of the strip p. For a strip whose edge direction is within 1/20 of the unit
vector c the height `cross c` grows along the midline and the position `inner c` along the axis changes at most 7/10 as fast.

* `sp_meet`: two strips of one family never meet;
* `sp_exists_u`: the midline is the graph of a continuous function over the heights;
* `sp_norm_le`: the midline stays in every ball about 0 that contains the scaled midpoints;
* `sp_few`: few strips of the family cross a height in a short interval.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

variable (S : LexSeq)

/-- The scaled midline. -/
def spT (k : ℕ) (p : ℝ² × ℝ²) (t : ℝ) : ℝ² := (S.R k)⁻¹ • (midline (dart (core (S.A k)) p) t - S.o k)

theorem sp_midline (k : ℕ) (p : ℝ² × ℝ²) (t : ℝ) : midline (dart (core (S.A k)) p) t = S.o k + S.R k • spT S k p t := by
  unfold spT
  rw [smul_smul, mul_inv_cancel₀ (S.R_pos k).ne', one_smul]
  abel

theorem spT_nat (k : ℕ) (p : ℝ² × ℝ²) (i : ℕ) : spT S k p i = S.pl k (dart (core (S.A k)) p i) := by
  unfold spT midline LexSeq.pl place
  rw [curve_natCast]

theorem spT_zero (k : ℕ) (p : ℝ² × ℝ²) : spT S k p 0 = S.pl k p := by
  have := spT_nat S k p 0
  rwa [Nat.cast_zero] at this

theorem spT_len {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) : spT S k p (S.len k p) = S.pl k (S.fin k p) := by
  unfold LexSeq.len LexSeq.fin
  rw [spT_nat, IsStrip.dart_hopLen (S.mem_st.1 hp)]

theorem sp_cont (k : ℕ) (p : ℝ² × ℝ²) : ContinuousOn (spT S k p) (Set.Icc 0 (S.len k p : ℝ)) :=
  ((continuousOn_midline (dart (core (S.A k)) p) (S.len k p)).sub (continuousOn_const (c := S.o k))).const_smul (S.R k)⁻¹

variable {S}

theorem sp_step {k : ℕ} {p : ℝ² × ℝ²} {c : ℝ²} (hc : ‖edir p - c‖ ≤ 1 / 20) {i : ℕ} (hi : i < S.len k p) :
    ‖mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i‖ = 1 ∧
    |inner ℝ c (mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i)| < 11 / 20 ∧
    4 / 5 < cross c (mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i) := by
  obtain ⟨h1, h2, h3⟩ := mids_step (S.sep k) (S.tri k) hi
  set w := mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i
  have e0 : c = edir p - (edir p - c) := by abel
  have e1 : inner ℝ c w = inner ℝ (edir p) w - inner ℝ (edir p - c) w := by rw [← inner_sub_left, ← e0]
  have e2 : cross c w = cross (edir p) w - cross (edir p - c) w := by simp [cross]; ring
  have h4 : |inner ℝ (edir p - c) w| ≤ 1 / 20 := by
    have := abs_real_inner_le_norm (edir p - c) w
    rw [h1, mul_one] at this
    linarith
  have h5 : |cross (edir p - c) w| ≤ 1 / 20 := by
    have := abs_cross_le (edir p - c) w
    rw [h1, mul_one] at this
    linarith
  have h2' : |inner ℝ (edir p) w| < 1 / 2 := h2
  have h3' : √3 / 2 < cross (edir p) w := h3
  have h6 : 1.72 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [abs_le] at h4 h5
  rw [abs_lt] at h2'
  refine ⟨h1, ?_, ?_⟩
  · rw [abs_lt, e1]
    constructor <;> linarith [h2'.1, h2'.2, h4.1, h4.2]
  · rw [e2]
    linarith [h5.2]

/-- A direction in which all steps of the family advance. -/
theorem sp_mono {k : ℕ} {p : ℝ² × ℝ²} {c : ℝ²} (hc : ‖edir p - c‖ ≤ 1 / 20) {d : ℝ²}
    (h : ∀ w : ℝ², ‖w‖ = 1 → |inner ℝ c w| < 11 / 20 → 4 / 5 < cross c w → 0 < inner ℝ d w) :
    StrictMonoOn (fun t => (inner ℝ d (spT S k p t) : ℝ)) (Set.Icc 0 (S.len k p : ℝ)) := by
  have h1 := strictMonoOn_midline d (dart (core (S.A k)) p) (S.len k p) (fun i hi => by
    obtain ⟨h1, h2, h3⟩ := sp_step hc hi
    exact h _ h1 h2 h3)
  intro s hs t ht hst
  have h2 := h1 hs ht hst
  simp only [sp_midline S, inner_add_right, real_inner_smul_right] at h2
  exact lt_of_mul_lt_mul_left (by linarith) (S.R_pos k).le

theorem sp_height {k : ℕ} {p : ℝ² × ℝ²} {c : ℝ²} (hc : ‖edir p - c‖ ≤ 1 / 20) :
    StrictMonoOn (fun t => cross c (spT S k p t)) (Set.Icc 0 (S.len k p : ℝ)) := by
  have := sp_mono (S := S) (k := k) hc (d := J c) (fun w _ _ h => by rw [inner_J_left]; linarith)
  simpa only [inner_J_left] using this

/-- The slope of a strip over the heights is at most 7/10. -/
theorem sp_lip {k : ℕ} {p : ℝ² × ℝ²} {c : ℝ²} (hc : ‖edir p - c‖ ≤ 1 / 20) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ S.len k p) :
    |inner ℝ c (spT S k p t) - inner ℝ c (spT S k p s)| ≤ 7 / 10 * (cross c (spT S k p t) - cross c (spT S k p s)) := by
  have h1 := (sp_mono (S := S) (k := k) hc (d := (7 / 10 : ℝ) • J c + c) (fun w _ h1 h2 => by
    rw [inner_add_left, real_inner_smul_left, inner_J_left]
    linarith [(abs_lt.1 h1).1])).monotoneOn ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  have h2 := (sp_mono (S := S) (k := k) hc (d := (7 / 10 : ℝ) • J c - c) (fun w _ h1 h2 => by
    rw [inner_sub_left, real_inner_smul_left, inner_J_left]
    linarith [(abs_lt.1 h1).2])).monotoneOn ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_J_left] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Two strips of the family never meet. -/
theorem sp_meet {k : ℕ} {p q : ℝ² × ℝ²} (hp : p ∈ S.st k) (hq : q ∈ S.st k) {c : ℝ²} (hcp : ‖edir p - c‖ ≤ 1 / 20)
    (hcq : ‖edir q - c‖ ≤ 1 / 20) {s t : ℝ} (hs : s ∈ Set.Icc 0 (S.len k p : ℝ)) (ht : t ∈ Set.Icc 0 (S.len k q : ℝ))
    (h : spT S k p s = spT S k q t) : p = q := by
  have hp' := S.mem_st.1 hp
  have hq' := S.mem_st.1 hq
  have hd : ‖edir p - edir q‖ ≤ 1 / 10 := by
    calc ‖edir p - edir q‖ = ‖(edir p - c) - (edir q - c)‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have hin : 1 / 2 < inner ℝ (edir p) (edir q) := by
    have h1 := norm_sub_sq_real (edir p) (edir q)
    rw [S.norm_edir hp, S.norm_edir hq] at h1
    nlinarith [norm_nonneg (edir p - edir q)]
  have hm : midline (dart (core (S.A k)) p) s = midline (dart (core (S.A k)) q) t := by rw [sp_midline S, sp_midline S, h]
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := (IsStrip.share_of_meet (S.sep k) (S.tri k) hp' hq' hs ht hm).crosses
  by_cases hT : stripEdges (core (S.A k)) p = stripEdges (core (S.A k)) q
  · have h0 : s(q.1, q.2) ∈ stripEdges (core (S.A k)) p := by
      rw [hT]
      exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
    rcases IsStrip.eq_or_eq_rev hp' hq' h0 with h1 | h1
    · exact h1.symm
    · exfalso
      have : edir q = -edir p := by rw [h1]; exact S.edir_rv k p
      rw [this, inner_neg_right, real_inner_self_eq_norm_sq, S.norm_edir hp] at hin
      norm_num at hin
  · exfalso
    have hadj : (Erdos99.crossingGraph (core (S.A k))).Adj (stripEdges (core (S.A k)) p) (stripEdges (core (S.A k)) q) :=
      ⟨hT, IsStrip.stripEdges_mem (S.sep k) (S.tri k) hp', IsStrip.stripEdges_mem (S.sep k) (S.tri k) hq', Q, hQ, hQ1, hQ2⟩
    have h2 := Erdos99.abs_inner_lt_of_adj (S.sep k) (S.tri k) hadj (e := s(p.2, p.1)) (f := s(q.2, q.1))
      (by rw [Sym2.eq_swap]; exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩)
      (by rw [Sym2.eq_swap]; exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩)
    rw [Erdos99.abs_inner_dv_mk] at h2
    exact absurd ((le_abs_self _).trans_lt h2) (not_lt.2 hin.le)

/-- The midline is a graph over the heights. -/
theorem sp_exists_u {k : ℕ} {p : ℝ² × ℝ²} {c : ℝ²} (hp : p ∈ S.st k) (hc : ‖edir p - c‖ ≤ 1 / 20) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x, cross c (S.pl k p) ≤ x → x ≤ cross c (S.pl k (S.fin k p)) →
      ∃ t ∈ Set.Icc 0 (S.len k p : ℝ), cross c (spT S k p t) = x ∧ inner ℝ c (spT S k p t) = g x := by
  have hl : (0 : ℝ) ≤ S.len k p := Nat.cast_nonneg _
  have hf : ContinuousOn (fun t => cross c (spT S k p t)) (Set.Icc 0 (S.len k p : ℝ)) :=
    (continuous_cross_right c).comp_continuousOn (sp_cont S k p)
  have hh : ContinuousOn (fun t => (inner ℝ c (spT S k p t) : ℝ)) (Set.Icc 0 (S.len k p : ℝ)) :=
    (continuous_inner_right c).comp_continuousOn (sp_cont S k p)
  obtain ⟨g, hg, hg1, -, -⟩ := exists_graph_fun hl hf (sp_height hc) hh 0
  refine ⟨g, hg, fun x h1 h2 => ?_⟩
  have h3 := intermediate_value_Icc hl hf
  obtain ⟨t, ht, hx⟩ := h3 (show x ∈ _ by
    simp only [spT_zero, spT_len S hp]
    exact ⟨h1, h2⟩)
  have hx' : cross c (spT S k p t) = x := hx
  exact ⟨t, ht, hx', by rw [← hx']; exact (hg1 t ht).symm⟩

/-- A parameter lies in a step. -/
theorem sp_in_step {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) {t : ℝ} (ht : t ∈ Set.Icc 0 (S.len k p : ℝ)) :
    ∃ i < S.len k p, (i : ℝ) ≤ t ∧ t ≤ i + 1 := by
  have h1 : 1 ≤ S.len k p := (S.mem_st.1 hp).one_le_hopLen
  rcases param_cases ht.1 ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, h2, h3⟩
  · rcases Nat.eq_or_lt_of_le hi with h2 | h2
    · refine ⟨i - 1, by omega, ?_, ?_⟩
      · exact_mod_cast Nat.sub_le i 1
      · have : i ≤ i - 1 + 1 := by omega
        exact_mod_cast this
    · exact ⟨i, h2, le_rfl, by linarith⟩
  · exact ⟨i, hi, h2.le, h3.le⟩

theorem sp_norm_le {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) {B : ℝ}
    (hB : ∀ p : ℝ² × ℝ², p.1 ∈ core (S.A k) → p.2 ∈ core (S.A k) → ‖S.pl k p‖ ≤ B) {t : ℝ} (ht : t ∈ Set.Icc 0 (S.len k p : ℝ)) :
    ‖spT S k p t‖ ≤ B := by
  obtain ⟨i, hi, h1, h2⟩ := sp_in_step hp ht
  have hm := (S.mem_st.1 hp).mem
  have hb : ∀ j, ‖S.pl k (dart (core (S.A k)) p j)‖ ≤ B := fun j =>
    hB _ (Finset.mem_product.1 (dart_mem hm j)).1 (Finset.mem_product.1 (dart_mem hm j)).2
  have e : spT S k p t = (1 - (t - i)) • S.pl k (dart (core (S.A k)) p i) + (t - i) • S.pl k (dart (core (S.A k)) p (i + 1)) := by
    rw [← spT_nat, ← spT_nat]
    unfold spT midline
    rw [curve_natCast, curve_natCast, curve_of_mem _ h1 h2]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  nlinarith [hb i, hb (i + 1), norm_nonneg (S.pl k (dart (core (S.A k)) p i))]

/-- A point of the midline is within 3/2 of the first corner of a dart of the strip. -/
theorem sp_corner {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) {t : ℝ} (ht : t ∈ Set.Icc 0 (S.len k p : ℝ)) :
    ∃ i ≤ S.len k p, dist (dart (core (S.A k)) p i).1 (midline (dart (core (S.A k)) p) t) ≤ 3 / 2 := by
  obtain ⟨i, hi, h1, h2⟩ := sp_in_step hp ht
  refine ⟨i, hi.le, ?_⟩
  have h3 := (mids_step (S.sep k) (S.tri k) hi).1
  have h4 : midline (dart (core (S.A k)) p) t - mids (core (S.A k)) p i =
      (t - i) • (mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i) := by
    unfold midline
    rw [curve_of_mem _ h1 h2]
    unfold mids
    abel
  have h5 : mids (core (S.A k)) p i - (dart (core (S.A k)) p i).1 = (1 / 2 : ℝ) • (p.2 - p.1) := by
    rw [← dart_sub (X := core (S.A k)) i]
    unfold mids midpt
    module
  have h6 : ‖p.2 - p.1‖ = 1 := S.norm_edir hp
  rw [dist_comm, dist_eq_norm]
  calc ‖midline (dart (core (S.A k)) p) t - (dart (core (S.A k)) p i).1‖
      = ‖(t - i) • (mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i) + (1 / 2 : ℝ) • (p.2 - p.1)‖ := by
        rw [← h4, ← h5]; congr 1; abel
    _ ≤ 3 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, h3, h6, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by norm_num)]
        linarith

/-- Points of a separated set in a box of height 3 and width w + 3. -/
theorem sp_pack {X : Finset ℝ²} (hX : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) {c o : ℝ²} (hc : ‖c‖ = 1) {x v w : ℝ} (hw : 0 ≤ w)
    (hin : ∀ y ∈ X, |cross c (y - o) - x| ≤ 3 / 2 ∧ v - 3 / 2 ≤ inner ℝ c (y - o) ∧ inner ℝ c (y - o) ≤ v + w + 3 / 2) :
    (X.card : ℝ) ≤ 196 * (w + 1) := by
  let f : ℝ² → ℕ := fun y => ⌊inner ℝ c (y - o) - (v - 3 / 2)⌋₊
  have hmaps : ∀ y ∈ X, f y ∈ Finset.range (⌊w + 3⌋₊ + 1) := by
    intro y hy
    obtain ⟨-, h2, h3⟩ := hin y hy
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith)))
  have hfib : ∀ j ∈ Finset.range (⌊w + 3⌋₊ + 1), (X.filter (fun y => f y = j)).card ≤ 49 := by
    intro j _
    let z : ℝ² := o + ((j : ℝ) + (v - 3 / 2)) • c + x • J c
    have h := Erdos99Lean.card_le_of_separated_ball (X := X.filter (fun y => f y = j))
      (fun p hp q hq => hX p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1) z 3 (by norm_num) (fun y hy => by
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
        obtain ⟨h1, h2, h3⟩ := hin y hy1
        have h4 : (j : ℝ) ≤ inner ℝ c (y - o) - (v - 3 / 2) := by
          rw [← hy2]; exact Nat.floor_le (by linarith)
        have h5 : inner ℝ c (y - o) - (v - 3 / 2) < j + 1 := by
          rw [← hy2]; exact Nat.lt_floor_add_one _
        have h6 := dist_sq_frame hc y z
        have hcc : inner ℝ c c = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
        have h7 : inner ℝ c y - inner ℝ c z = inner ℝ c (y - o) - (v - 3 / 2) - j := by
          simp only [z, inner_add_right, real_inner_smul_right, inner_J_self, hcc, inner_sub_right]
          ring
        have h8 : cross c y - cross c z = cross c (y - o) - x := by
          have : cross c (J c) = 1 := by
            rw [← hcc, inner_eq]; simp [cross]
          simp only [z, cross_add_right, cross_smul_right, cross_self, this, sub_eq_add_neg y o]
          have : cross c (-o) = -cross c o := by simp [cross]; ring
          rw [this]
          ring
        rw [h7, h8] at h6
        rw [abs_le] at h1
        have h9 : dist y z ^ 2 < 3 ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h9)
    have h' : ((X.filter (fun y => f y = j)).card : ℝ) ≤ ((49 : ℕ) : ℝ) := h.trans (by norm_num)
    exact_mod_cast h'
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps 49 hfib
  rw [Finset.card_range] at h
  have h' : (X.card : ℝ) ≤ ((49 * (⌊w + 3⌋₊ + 1) : ℕ) : ℝ) := Nat.cast_le.2 h
  push_cast at h'
  have := Nat.floor_le (show 0 ≤ w + 3 by linarith)
  linarith

/-- **Few cross a height in a short interval.** -/
theorem sp_few {k : ℕ} {c : ℝ²} (hc1 : ‖c‖ = 1) {F : Finset (ℝ² × ℝ²)} (hF : ∀ p ∈ F, p ∈ S.st k ∧ ‖edir p - c‖ ≤ 1 / 20) {x v l : ℝ}
    (hl : 0 ≤ l) (h : ∀ p ∈ F, ∃ t ∈ Set.Icc 0 (S.len k p : ℝ), cross c (spT S k p t) = x ∧
      v ≤ inner ℝ c (spT S k p t) ∧ inner ℝ c (spT S k p t) ≤ v + l) :
    (F.card : ℝ) ≤ 196 * (l * S.R k + 1) := by
  have hR := S.R_pos k
  have h1 : ∀ p ∈ F, ∃ y : ℝ², (∃ i ≤ S.len k p, y = (dart (core (S.A k)) p i).1) ∧ |cross c (y - S.o k) - S.R k * x| ≤ 3 / 2 ∧
      S.R k * v - 3 / 2 ≤ inner ℝ c (y - S.o k) ∧ inner ℝ c (y - S.o k) ≤ S.R k * v + l * S.R k + 3 / 2 := by
    intro p hp
    obtain ⟨t, ht, h1, h2, h3⟩ := h p hp
    obtain ⟨i, hi, hd⟩ := sp_corner (hF p hp).1 ht
    refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
    set y := (dart (core (S.A k)) p i).1
    rw [sp_midline S, dist_eq_norm] at hd
    set d := y - (S.o k + S.R k • spT S k p t) with hd'
    have e : y - S.o k = d + S.R k • spT S k p t := by rw [hd']; abel
    have h4 := abs_real_inner_le_norm c d
    have h5 := abs_cross_le c d
    rw [hc1, one_mul] at h4 h5
    have h4' := abs_le.1 (h4.trans hd)
    have h6 := mul_le_mul_of_nonneg_left h2 hR.le
    have h7 := mul_le_mul_of_nonneg_left h3 hR.le
    rw [e, cross_add_right, cross_smul_right, h1, inner_add_right, real_inner_smul_right]
    refine ⟨?_, ?_, ?_⟩
    · rw [add_sub_cancel_right]
      exact h5.trans hd
    · linarith [h4'.1]
    · linarith [h4'.2]
  choose! g hg1 hg2 using h1
  have hinj : Set.InjOn g F := by
    intro p hp q hq he
    obtain ⟨i, hi, hpi⟩ := hg1 p hp
    obtain ⟨j, hj, hqj⟩ := hg1 q hq
    have hp' := hF p hp
    have hq' := hF q hq
    have hmp := Finset.mem_product.1 (dart_mem (S.mem_st.1 hp'.1).mem i)
    have hmq := Finset.mem_product.1 (dart_mem (S.mem_st.1 hq'.1).mem j)
    have e1 : (dart (core (S.A k)) p i).1 = (dart (core (S.A k)) q j).1 := by rw [← hpi, ← hqj, he]
    have e2 : (dart (core (S.A k)) p i).2 = (dart (core (S.A k)) q j).2 := by
      by_contra hne
      have h1 := S.sep k _ hmp.2 _ hmq.2 hne
      have h2 := dart_sub (X := core (S.A k)) (p := p) i
      have h3 := dart_sub (X := core (S.A k)) (p := q) j
      have h4 : (dart (core (S.A k)) p i).2 - (dart (core (S.A k)) q j).2 = (edir p - c) - (edir q - c) := by
        unfold edir
        rw [← h2, ← h3, e1]
        abel
      rw [dist_eq_norm, h4] at h1
      linarith [norm_sub_le (edir p - c) (edir q - c), hp'.2, hq'.2]
    have e3 : dart (core (S.A k)) p i = dart (core (S.A k)) q j := Prod.ext e1 e2
    refine sp_meet hp'.1 hq'.1 hp'.2 hq'.2 (s := i) (t := j) ⟨Nat.cast_nonneg _, Nat.cast_le.2 hi⟩ ⟨Nat.cast_nonneg _, Nat.cast_le.2 hj⟩ ?_
    rw [spT_nat, spT_nat, e3]
  rw [← Finset.card_image_of_injOn hinj]
  refine sp_pack (o := S.o k) (x := S.R k * x) (v := S.R k * v) ?_ hc1 (by positivity) ?_
  · intro y hy z hz hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨i, hi, hpi⟩ := hg1 p hp
    obtain ⟨j, hj, hqj⟩ := hg1 q hq
    refine S.sep k _ ?_ _ ?_ hne
    · rw [hpi]; exact (Finset.mem_product.1 (dart_mem (S.mem_st.1 (hF p hp).1).mem i)).1
    · rw [hqj]; exact (Finset.mem_product.1 (dart_mem (S.mem_st.1 (hF q hq).1).mem j)).1
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    exact hg2 p hp

end

end E99Hoop.LargeC
