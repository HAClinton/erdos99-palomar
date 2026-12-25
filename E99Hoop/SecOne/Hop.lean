module

public import Reduction.Core01
public import Reduction.Core02

@[expose] public section

/-!
# E99Hoop, Section 1: hopping through rhombi (Lean push HSECA)

Copied, with the names re-pointed, from the section TrackHop of `Reduction/Core04.lean` of the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit 6ac62e9, Apache-2.0), itself adapted from Erdos-99-Partial by
Naveen Stewart (Apache-2.0, see the header of the vendored `Reduction/Core01.lean`). Changes: the namespace, and the
imports (only `Core01`, `Core02`); no statement or proof was altered.

* `LeftStep X p q`: the darts (ordered unit edges) `p`, `q` are opposite sides of a rhombus of `X`, equally directed,
  with `q` on the left of `p`. `LeftStep.unique`, `LeftStep.unique_pred`: at most one successor, one predecessor.
* `stepL X p`: the successor, or `p` if there is none; `hopEnd X p`: the last dart; `Initial X p`: no predecessor.
* `exists_hopLen`: the number of steps; `hopEnd_injOn`: different initial darts have different ends.
* `iterate_mem_trackOf`: the edges met on the way lie in the track of the first edge.
-/

open scoped BigOperators Real
open Classical
open Erdos99 (Plane IsSeparated HasUnitTriangle rhombi OppositeSides rhombusEdges trackOf tracks trackLength srcLen
  Crosses det2 det2_neg_neg det2_sub_right inner_rot_eq_det2 rhombus_diagonals_gt_one norm_sub_lt_one_of_same_side
  mem_trackOf mem_trackOf_self oppositeSides_symm unitHullSides)

noncomputable section

namespace E99Hoop.SecOne

def LeftStep (X : Finset Plane) (p q : Plane × Plane) : Prop :=
  ({p.1, p.2, q.2, q.1} : Finset Plane) ∈ rhombi X ∧ dist p.1 p.2 = 1 ∧ dist p.2 q.2 = 1 ∧
    dist q.2 q.1 = 1 ∧ dist q.1 p.1 = 1 ∧ q.2 - q.1 = p.2 - p.1 ∧
    0 < det2 (p.2 - p.1) (q.1 - p.1)

def Initial (X : Finset Plane) (p : Plane × Plane) : Prop := ¬ ∃ q, LeftStep X q p

lemma det2_neg_right (u v : Plane) : det2 u (-v) = -det2 u v := by
  unfold det2; simp; ring

lemma det2_neg_left (u v : Plane) : det2 (-u) v = -det2 u v := by
  unfold det2; simp; ring

lemma det2_self' (u : Plane) : det2 u u = 0 := by unfold det2; ring

lemma det2_add_right_hop (d a b : Plane) : det2 d (a + b) = det2 d a + det2 d b := by
  unfold det2; simp; ring

section
variable {X : Finset Plane}

lemma LeftStep.mem {p q : Plane × Plane} (h : LeftStep X p q) :
    p.1 ∈ X ∧ p.2 ∈ X ∧ q.1 ∈ X ∧ q.2 ∈ X := by
  have hsub := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h.1).1).1
  exact ⟨hsub (by simp), hsub (by simp), hsub (by simp), hsub (by simp)⟩

lemma LeftStep.rev {p q : Plane × Plane} (h : LeftStep X p q) :
    LeftStep X (q.2, q.1) (p.2, p.1) := by
  obtain ⟨hR, h1, h2, h3, h4, hpar, hdet⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ({q.2, q.1, p.1, p.2} : Finset Plane) = {p.1, p.2, q.2, q.1} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    simpa [this] using hR
  · simpa [dist_comm] using h3
  · simpa [dist_comm] using h4
  · simpa [dist_comm] using h1
  · simpa [dist_comm] using h2
  · show p.1 - p.2 = q.1 - q.2
    rw [← neg_sub p.2, ← neg_sub q.2, hpar]
  · show 0 < det2 (q.1 - q.2) (p.2 - q.2)
    have e1 : q.1 - q.2 = -(p.2 - p.1) := by rw [← hpar]; abel
    have e2 : p.2 - q.2 = -(q.1 - p.1) := by
      have : q.2 = q.1 + (p.2 - p.1) := by rw [← hpar]; abel
      rw [this]; abel
    rw [e1, e2, det2_neg_neg]; exact hdet

variable (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
include hX htri

lemma LeftStep.unique {p q q' : Plane × Plane} (h : LeftStep X p q) (h' : LeftStep X p q') :
    q = q' := by
  obtain ⟨hR, h1, h2, h3, h4, hpar, hdet⟩ := h
  obtain ⟨hR', -, h2', h3', h4', hpar', hdet'⟩ := h'
  obtain ⟨-, -, hq1, hq2⟩ := LeftStep.mem ⟨hR, h1, h2, h3, h4, hpar, hdet⟩
  obtain ⟨-, -, hq1', -⟩ := LeftStep.mem ⟨hR', h1, h2', h3', h4', hpar', hdet'⟩
  set u := p.2 - p.1 with hu_def
  have hu : ‖u‖ = 1 := by rw [hu_def, ← dist_eq_norm, dist_comm]; exact h1

  have key : ∀ {c d : Plane}, ({p.1, p.2, d, c} : Finset Plane) ∈ rhombi X → dist p.2 d = 1 →
      dist d c = 1 → dist c p.1 = 1 → d - c = u →
      ‖c - p.1‖ = 1 ∧ |inner ℝ (c - p.1) u| < 1 / 2 := by
    intro c d hR h2 h3 h4 hpar
    obtain ⟨d1, d2⟩ := rhombus_diagonals_gt_one hX htri hR h1 h2 h3 h4
    have hw : ‖c - p.1‖ = 1 := by rw [← dist_eq_norm]; exact h4
    have hd : d = p.1 + (c - p.1) + u := by rw [← hpar]; abel
    have hbc : p.2 = p.1 + u := by rw [hu_def]; abel
    rw [dist_eq_norm, hd, show p.1 - (p.1 + (c - p.1) + u) = -((c - p.1) + u) by abel,
      norm_neg] at d1
    rw [dist_eq_norm, hbc, show p.1 + u - c = u - (c - p.1) by abel] at d2
    have e1 : ‖(c - p.1) + u‖ ^ 2 = 2 + 2 * inner ℝ (c - p.1) u := by
      rw [norm_add_sq_real, hw, hu]; ring
    have e2 : ‖u - (c - p.1)‖ ^ 2 = 2 - 2 * inner ℝ (c - p.1) u := by
      rw [norm_sub_sq_real, hw, hu, real_inner_comm]; ring
    have s1 : 1 < ‖(c - p.1) + u‖ ^ 2 := by nlinarith
    have s2 : 1 < ‖u - (c - p.1)‖ ^ 2 := by nlinarith
    refine ⟨hw, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨n1, i1⟩ := key hR h2 h3 h4 hpar
  obtain ⟨n2, i2⟩ := key hR' h2' h3' h4' hpar'
  have hs : 0 < inner ℝ (q.1 - p.1) (Erdos99.rot u) * inner ℝ (q'.1 - p.1) (Erdos99.rot u) := by
    rw [inner_rot_eq_det2, inner_rot_eq_det2]; exact mul_pos hdet hdet'
  have hclose := norm_sub_lt_one_of_same_side u _ _ hu n1 n2 i1 i2 hs
  have hc : q.1 = q'.1 := by
    by_contra hne
    have := hX _ hq1 _ hq1' hne
    rw [dist_eq_norm, show q.1 - q'.1 = (q.1 - p.1) - (q'.1 - p.1) by abel] at this
    linarith
  have hd : q.2 = q'.2 := by
    rw [show q.2 = q.1 + (q.2 - q.1) by abel, show q'.2 = q'.1 + (q'.2 - q'.1) by abel, hpar,
      hpar', hc]
  exact Prod.ext hc hd

lemma LeftStep.unique_pred {p p' q : Plane × Plane} (h : LeftStep X p q) (h' : LeftStep X p' q) :
    p = p' := by
  have := LeftStep.unique hX htri h.rev h'.rev
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.2 this.1

end

def stepL (X : Finset Plane) (p : Plane × Plane) : Plane × Plane :=
  if h : ∃ q, LeftStep X p q then h.choose else p

def hopEnd (X : Finset Plane) (p : Plane × Plane) : Plane × Plane :=
  (stepL X)^[(X ×ˢ X).card] p

section
variable {X : Finset Plane}

lemma stepL_spec {p : Plane × Plane} (h : ∃ q, LeftStep X p q) : LeftStep X p (stepL X p) := by
  simp only [stepL, dif_pos h]; exact h.choose_spec

lemma stepL_of_not {p : Plane × Plane} (h : ¬ ∃ q, LeftStep X p q) : stepL X p = p := by
  simp only [stepL, dif_neg h]

lemma stepL_sub (p : Plane × Plane) : (stepL X p).2 - (stepL X p).1 = p.2 - p.1 := by
  by_cases h : ∃ q, LeftStep X p q
  · exact (stepL_spec h).2.2.2.2.2.1
  · rw [stepL_of_not h]

lemma iterate_stepL_sub (p : Plane × Plane) (k : ℕ) :
    ((stepL X)^[k] p).2 - ((stepL X)^[k] p).1 = p.2 - p.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', stepL_sub, ih]

lemma hopEnd_sub (p : Plane × Plane) : (hopEnd X p).2 - (hopEnd X p).1 = p.2 - p.1 :=
  iterate_stepL_sub p _

lemma stepL_mem {p : Plane × Plane} (hp : p ∈ X ×ˢ X) : stepL X p ∈ X ×ˢ X := by
  by_cases h : ∃ q, LeftStep X p q
  · obtain ⟨-, -, h1, h2⟩ := (stepL_spec h).mem
    exact Finset.mem_product.2 ⟨h1, h2⟩
  · rwa [stepL_of_not h]

lemma iterate_stepL_mem {p : Plane × Plane} (hp : p ∈ X ×ˢ X) (k : ℕ) :
    (stepL X)^[k] p ∈ X ×ˢ X := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [Function.iterate_succ_apply']; exact stepL_mem ih

lemma hopEnd_mem {p : Plane × Plane} (hp : p ∈ X ×ˢ X) : hopEnd X p ∈ X ×ˢ X :=
  iterate_stepL_mem hp _

lemma iterate_stepL_stuck {p : Plane × Plane} {k : ℕ} (h : ¬ ∃ q, LeftStep X ((stepL X)^[k] p) q)
    (j : ℕ) (hj : k ≤ j) : (stepL X)^[j] p = (stepL X)^[k] p := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [Function.iterate_succ_apply', ih, stepL_of_not h]

lemma det2_iterate_stepL_lt (p : Plane × Plane) {i j : ℕ} (hij : i < j)
    (hmove : ∀ k < j, ∃ q, LeftStep X ((stepL X)^[k] p) q) :
    det2 (p.2 - p.1) ((stepL X)^[i] p).1 < det2 (p.2 - p.1) ((stepL X)^[j] p).1 := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [Function.iterate_succ_apply']
    have hs := stepL_spec (hmove i (by omega))
    have := hs.2.2.2.2.2.2
    rw [iterate_stepL_sub, det2_sub_right] at this
    linarith
  | succ j hij ih =>
    have ih := ih (fun k hk => hmove k (by omega))
    rw [Function.iterate_succ_apply']
    have hs := stepL_spec (hmove j (by omega))
    have := hs.2.2.2.2.2.2
    rw [iterate_stepL_sub, det2_sub_right] at this
    linarith

lemma hopEnd_terminal {p : Plane × Plane} (hp : p ∈ X ×ˢ X) : ¬ ∃ q, LeftStep X (hopEnd X p) q := by
  set N := (X ×ˢ X).card
  by_cases hall : ∀ k < N + 1, ∃ q, LeftStep X ((stepL X)^[k] p) q
  · exfalso
    have hinj : Set.InjOn (fun k => (stepL X)^[k] p) (Finset.range (N + 1) : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := det2_iterate_stepL_lt p h (fun k hk => hall k (by omega))
        simp only at hij; rw [hij] at this; exact lt_irrefl _ this
      · have := det2_iterate_stepL_lt p h (fun k hk => hall k (by omega))
        simp only at hij; rw [hij] at this; exact lt_irrefl _ this
    have := Finset.card_le_card_of_injOn _ (fun k _ => iterate_stepL_mem hp k) hinj
    simp only [Finset.card_range] at this
    omega
  · push_neg at hall
    obtain ⟨k, hk, hstuck⟩ := hall
    have hstuck' : ¬ ∃ q, LeftStep X ((stepL X)^[k] p) q := fun ⟨q, hq⟩ => hstuck q hq
    unfold hopEnd
    rw [iterate_stepL_stuck hstuck' N (by omega)]
    exact hstuck'

lemma exists_hopLen {p : Plane × Plane} (hp : p ∈ X ×ˢ X) :
    ∃ m, (stepL X)^[m] p = hopEnd X p ∧ (∀ k < m, ∃ q, LeftStep X ((stepL X)^[k] p) q) ∧
      ¬ ∃ q, LeftStep X ((stepL X)^[m] p) q := by
  have hex : ∃ m, ¬ ∃ q, LeftStep X ((stepL X)^[m] p) q := ⟨_, hopEnd_terminal hp⟩
  refine ⟨Nat.find hex, ?_, fun k hk => not_not.1 (Nat.find_min hex hk), Nat.find_spec hex⟩
  have hle : Nat.find hex ≤ (X ×ˢ X).card := Nat.find_min' hex (hopEnd_terminal hp)
  unfold hopEnd
  rw [iterate_stepL_stuck (Nat.find_spec hex) _ hle]

end

section
variable {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
include hX htri

theorem hopEnd_injOn {p p' : Plane × Plane} (hp : p ∈ X ×ˢ X) (hp' : p' ∈ X ×ˢ X)
    (hi : Initial X p) (hi' : Initial X p') (h : hopEnd X p = hopEnd X p') : p = p' := by
  obtain ⟨m, hm, hmv, -⟩ := exists_hopLen hp
  obtain ⟨m', hm', hmv', -⟩ := exists_hopLen hp'

  have back : ∀ i, i ≤ m → i ≤ m' → (stepL X)^[m - i] p = (stepL X)^[m' - i] p' := by
    intro i
    induction i with
    | zero => intro _ _; simp only [Nat.sub_zero]; rw [hm, hm', h]
    | succ i ih =>
      intro hi1 hi2
      have e := ih (by omega) (by omega)
      have s1 := stepL_spec (hmv (m - (i + 1)) (by omega))
      have s2 := stepL_spec (hmv' (m' - (i + 1)) (by omega))
      rw [← Function.iterate_succ_apply' (stepL X), show (m - (i + 1)).succ = m - i by omega,
        e] at s1
      rw [← Function.iterate_succ_apply' (stepL X), show (m' - (i + 1)).succ = m' - i by omega]
        at s2
      exact LeftStep.unique_pred hX htri s1 s2
  rcases le_total m m' with hle | hle
  · have e := back m le_rfl hle
    simp only [Nat.sub_self, Function.iterate_zero, id] at e
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [e, heq, Nat.sub_self]; rfl
    · exfalso
      apply hi
      refine ⟨(stepL X)^[m' - m - 1] p', ?_⟩
      have s := stepL_spec (hmv' (m' - m - 1) (by omega))
      rwa [← Function.iterate_succ_apply' (stepL X), show (m' - m - 1).succ = m' - m by omega,
        ← e] at s
  · have e := back m' hle le_rfl
    simp only [Nat.sub_self, Function.iterate_zero, id] at e
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [← e, heq, Nat.sub_self]; rfl
    · exfalso
      apply hi'
      refine ⟨(stepL X)^[m - m' - 1] p, ?_⟩
      have s := stepL_spec (hmv (m - m' - 1) (by omega))
      rwa [← Function.iterate_succ_apply' (stepL X), show (m - m' - 1).succ = m - m' by omega,
        e] at s

end

section
variable {X : Finset Plane}

lemma LeftStep.opp {p q : Plane × Plane} (h : LeftStep X p q) :
    OppositeSides X s(p.1, p.2) s(q.1, q.2) := by
  obtain ⟨hR, h1, h2, h3, h4, -, -⟩ := h
  exact ⟨p.1, p.2, q.2, q.1, hR, h1, h2, h3, h4, rfl, Sym2.eq_swap⟩

lemma LeftStep.rhombusEdge {p q : Plane × Plane} (h : LeftStep X p q) :
    s(p.1, p.2) ∈ rhombusEdges X := by
  obtain ⟨h1, h2, -, -⟩ := h.mem
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨p, ?_, rfl⟩, _, h.opp⟩
  simp [h1, h2, h.2.1]

lemma LeftStep.dist {p q : Plane × Plane} (h : LeftStep X p q) : dist q.1 p.1 = 1 := h.2.2.2.2.1

lemma iterate_mem_trackOf {p : Plane × Plane} {m : ℕ}
    (hmv : ∀ k < m, ∃ q, LeftStep X ((stepL X)^[k] p) q) (k : ℕ) (hk : k ≤ m) (hm : 0 < m) :
    s(((stepL X)^[k] p).1, ((stepL X)^[k] p).2) ∈ trackOf X s(p.1, p.2) := by
  have h0 : s(p.1, p.2) ∈ rhombusEdges X := (stepL_spec (hmv 0 hm)).rhombusEdge
  induction k with
  | zero => exact mem_trackOf_self h0
  | succ k ih =>
    have ih := ih (by omega)
    have s := stepL_spec (hmv k (by omega))
    rw [Function.iterate_succ_apply']
    obtain ⟨hr, heq⟩ := mem_trackOf.1 ih
    refine mem_trackOf.2 ⟨?_, Relation.EqvGen.trans _ _ _ heq (Relation.EqvGen.rel _ _ s.opp)⟩
    obtain ⟨-, -, h1, h2⟩ := s.mem
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, ?_, rfl⟩, _,
      oppositeSides_symm s.opp⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h1, h2⟩, by rw [dist_comm]; exact s.2.2.2.1⟩

lemma hopLen_le_srcLen {p : Plane × Plane} {m : ℕ}
    (hmv : ∀ k < m, ∃ q, LeftStep X ((stepL X)^[k] p) q) : m ≤ srcLen X s(p.1, p.2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  set R : ℕ → Finset Plane := fun k =>
    {((stepL X)^[k] p).1, ((stepL X)^[k] p).2, ((stepL X)^[k + 1] p).2, ((stepL X)^[k + 1] p).1}
  have hR : ∀ k < m, LeftStep X ((stepL X)^[k] p) ((stepL X)^[k + 1] p) := fun k hk => by
    rw [Function.iterate_succ_apply']; exact stepL_spec (hmv k hk)
  unfold srcLen trackLength
  have hinj : Set.InjOn R (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne

    have hgt : ∀ k < m, ∀ z ∈ R k, det2 (p.2 - p.1) z = det2 (p.2 - p.1) ((stepL X)^[k] p).1 ∨
        det2 (p.2 - p.1) z = det2 (p.2 - p.1) ((stepL X)^[k + 1] p).1 := by
      intro k hk z hz
      have e1 : ((stepL X)^[k] p).2 = ((stepL X)^[k] p).1 + (p.2 - p.1) := by
        rw [← iterate_stepL_sub (X := X) p k]; abel
      have e2 : ((stepL X)^[k + 1] p).2 = ((stepL X)^[k + 1] p).1 + (p.2 - p.1) := by
        rw [← iterate_stepL_sub (X := X) p (k + 1)]; abel
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · left; rfl
      · left; rw [e1, det2_add_right_hop, det2_self', add_zero]
      · right; rw [e2, det2_add_right_hop, det2_self', add_zero]
      · right; rfl
    have hmv' : ∀ k < m, ∃ q, LeftStep X ((stepL X)^[k] p) q := hmv
    rcases lt_or_gt_of_ne hne with h | h
    · have hz : ((stepL X)^[i] p).1 ∈ R j := by rw [← hij]; simp [R]
      have a1 := det2_iterate_stepL_lt p h (fun k hk => hmv' k (by omega))
      have a2 := det2_iterate_stepL_lt p (Nat.lt_succ_self j) (fun k hk => hmv' k (by omega))
      rcases hgt j hj _ hz with e | e <;> linarith
    · have hz : ((stepL X)^[j] p).1 ∈ R i := by rw [hij]; simp [R]
      have a1 := det2_iterate_stepL_lt p h (fun k hk => hmv' k (by omega))
      have a2 := det2_iterate_stepL_lt p (Nat.lt_succ_self i) (fun k hk => hmv' k (by omega))
      rcases hgt i hi _ hz with e | e <;> linarith
  have hc := Finset.card_le_card_of_injOn (s := Finset.range m)
    (t := (rhombi X).filter (Crosses (trackOf X s(p.1, p.2)))) R (fun k hk => by
    have hk' : k < m := Finset.mem_range.1 hk
    refine Finset.mem_filter.2 ⟨(hR k hk').1, ?_⟩
    refine ⟨_, iterate_mem_trackOf hmv k hk'.le hm, fun x hx => ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp [R]) hinj
  rw [Finset.card_range] at hc
  exact hc

theorem dist_hopEnd_le {p : Plane × Plane} (hp : p ∈ X ×ˢ X) :
    dist (hopEnd X p).1 p.1 ≤ srcLen X s(p.1, p.2) := by
  obtain ⟨m, hm, hmv, -⟩ := exists_hopLen hp
  have hle := hopLen_le_srcLen hmv
  have hd : ∀ k ≤ m, dist ((stepL X)^[k] p).1 p.1 ≤ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ih := ih (by omega)
      rw [Function.iterate_succ_apply']
      have := (stepL_spec (hmv k (by omega))).dist
      calc dist (stepL X ((stepL X)^[k] p)).1 p.1
          ≤ dist (stepL X ((stepL X)^[k] p)).1 ((stepL X)^[k] p).1 +
            dist ((stepL X)^[k] p).1 p.1 := dist_triangle _ _ _
        _ ≤ 1 + k := by rw [this]; linarith
        _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [← hm]
  exact (hd m le_rfl).trans (by exact_mod_cast hle)

end

lemma initial_of_mem_unitHullSides {X : Finset Plane} {p : Plane × Plane}
    (hp : p ∈ unitHullSides X) : Initial X p := by
  rintro ⟨q, hq⟩
  obtain ⟨h1, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨-, -, -, -, hl⟩ := Finset.mem_filter.1 h1
  obtain ⟨hq1, -, -, -⟩ := hq.mem
  have hdet := hq.2.2.2.2.2.2
  have hpar := hq.2.2.2.2.2.1

  have := hl q.1 hq1
  have e : q.1 - p.1 = -(p.1 - q.1) := by abel
  rw [hpar, e, det2_neg_right] at this
  linarith

end E99Hoop.SecOne

end
