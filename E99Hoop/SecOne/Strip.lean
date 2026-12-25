module

public import E99Hoop.Basic
public import E99Hoop.SecOne.Hop

@[expose] public section

/-!
# E99Hoop, Section 1.4: strips (Lean push HSECA)

`X` is a finite set with `Erdos99.IsSeparated X` and `¬ Erdos99.HasUnitTriangle X`. A dart is an ordered pair
`p : ℝ² × ℝ²`; `LeftStep X p q` (file `Hop`) says that `p`, `q` are opposite, equally directed sides of a rhombus of
`X`, with `q` on the left of `p`.

* `IsStrip X p`: `p` is the first dart of a strip (it has a successor and no predecessor). `dart X p k` is the `k`-th
  dart, `hopLen X p` the number `m` of rhombi, `mids X p k` the midpoint of the `k`-th edge, `k ≤ m`.
* `IsStrip.one_le_hopLen`, `leftStep_dart`, `IsStrip.not_leftStep_last`, `IsStrip.dart_hopLen`: the shape of a strip.
* `mids_step`: (1.20). Each step of the midpoints is a unit vector `w` with `√3/2 < cross u w` and `|⟪u, w⟫| < 1/2`,
  where `u = p.2 - p.1`. `cross_mids_lt`: so the height rises by more than `√3/2` at each step.
* `IsStrip.hopLen_lt`: a strip has fewer than `2/√3 · diam X` rhombi.
* `IsStrip.rev`, `IsStrip.hopLen_rev`, `IsStrip.hopEnd_rev`, `IsStrip.dart_rev`: the reversed strip.
* `IsStrip.stripEdges_eq`: the edges of a strip are the track (`Erdos99.trackOf`) of its first edge;
  `IsStrip.card_trackOf`, `IsStrip.trackLength_trackOf`: that track has `m + 1` edges and `m` rhombi.
* `exists_strip_of_mem_tracks`, `card_strips_of_mem_tracks`: each track is the edge set of exactly two strips, a strip and its reverse.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace E99Hoop.SecOne

noncomputable section

/-- The `k`-th dart after `p`. -/
def dart (X : Finset ℝ²) (p : ℝ² × ℝ²) (k : ℕ) : ℝ² × ℝ² := (stepL X)^[k] p

/-- The midpoint of a dart. -/
def midpt (p : ℝ² × ℝ²) : ℝ² := (1 / 2 : ℝ) • (p.1 + p.2)

/-- The midpoint of the `k`-th dart after `p`. -/
def mids (X : Finset ℝ²) (p : ℝ² × ℝ²) (k : ℕ) : ℝ² := midpt (dart X p k)

/-- The dart run backwards. -/
def revDart (p : ℝ² × ℝ²) : ℝ² × ℝ² := (p.2, p.1)

/-- The number of steps to the left that are possible from `p`. -/
def hopLen (X : Finset ℝ²) (p : ℝ² × ℝ²) : ℕ :=
  if h : ∃ m, ¬ ∃ q, LeftStep X (dart X p m) q then Nat.find h else 0

/-- `p` is the first dart of a strip. -/
def IsStrip (X : Finset ℝ²) (p : ℝ² × ℝ²) : Prop := Initial X p ∧ ∃ q, LeftStep X p q

/-- The edges of the strip that starts at `p`. -/
def stripEdges (X : Finset ℝ²) (p : ℝ² × ℝ²) : Finset (Sym2 ℝ²) :=
  (Finset.range (hopLen X p + 1)).image (fun k => s((dart X p k).1, (dart X p k).2))

@[simp] theorem revDart_fst (p : ℝ² × ℝ²) : (revDart p).1 = p.2 := rfl
@[simp] theorem revDart_snd (p : ℝ² × ℝ²) : (revDart p).2 = p.1 := rfl
@[simp] theorem revDart_revDart (p : ℝ² × ℝ²) : revDart (revDart p) = p := rfl

theorem midpt_revDart (p : ℝ² × ℝ²) : midpt (revDart p) = midpt p := by
  simp only [midpt, revDart_fst, revDart_snd, add_comm]

variable {X : Finset ℝ²} {p q : ℝ² × ℝ²}

@[simp] theorem dart_zero : dart X p 0 = p := rfl

theorem dart_succ (k : ℕ) : dart X p (k + 1) = stepL X (dart X p k) := Function.iterate_succ_apply' _ _ _

@[simp] theorem mids_zero : mids X p 0 = midpt p := rfl

theorem dart_sub (k : ℕ) : (dart X p k).2 - (dart X p k).1 = p.2 - p.1 := iterate_stepL_sub p k

theorem leftStep_mem_product (h : LeftStep X p q) : p ∈ X ×ˢ X := by
  obtain ⟨h1, h2, -, -⟩ := h.mem
  exact Finset.mem_product.2 ⟨h1, h2⟩

theorem IsStrip.mem (h : IsStrip X p) : p ∈ X ×ˢ X := by
  obtain ⟨-, q, hq⟩ := h
  exact leftStep_mem_product hq

theorem dart_mem (hp : p ∈ X ×ˢ X) (k : ℕ) : dart X p k ∈ X ×ˢ X := iterate_stepL_mem hp k

theorem leftStep_dart {k : ℕ} (hk : k < hopLen X p) : LeftStep X (dart X p k) (dart X p (k + 1)) := by
  rw [dart_succ]
  apply stepL_spec
  unfold hopLen at hk
  split_ifs at hk with h
  · exact not_not.1 (Nat.find_min h hk)
  · exact absurd hk (Nat.not_lt_zero _)

theorem not_leftStep_last (hp : p ∈ X ×ˢ X) : ¬ ∃ q, LeftStep X (dart X p (hopLen X p)) q := by
  have h : ∃ m, ¬ ∃ q, LeftStep X (dart X p m) q := ⟨_, hopEnd_terminal hp⟩
  unfold hopLen
  rw [dif_pos h]
  exact Nat.find_spec h

theorem dart_hopLen (hp : p ∈ X ×ˢ X) : dart X p (hopLen X p) = hopEnd X p := by
  have h : ∃ m, ¬ ∃ q, LeftStep X (dart X p m) q := ⟨_, hopEnd_terminal hp⟩
  have hle : hopLen X p ≤ (X ×ˢ X).card := by
    unfold hopLen
    rw [dif_pos h]
    exact Nat.find_min' h (hopEnd_terminal hp)
  exact (iterate_stepL_stuck (not_leftStep_last hp) _ hle).symm

theorem hopLen_eq {m : ℕ} (h1 : ∀ k < m, ∃ q, LeftStep X (dart X p k) q)
    (h2 : ¬ ∃ q, LeftStep X (dart X p m) q) : hopLen X p = m := by
  have h : ∃ m, ¬ ∃ q, LeftStep X (dart X p m) q := ⟨m, h2⟩
  unfold hopLen
  rw [dif_pos h, Nat.find_eq_iff]
  exact ⟨h2, fun k hk => not_not.2 (h1 k hk)⟩

theorem one_le_hopLen (h : ∃ q, LeftStep X p q) : 1 ≤ hopLen X p := by
  obtain ⟨q, hq⟩ := h
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply not_leftStep_last (leftStep_mem_product hq)
  rw [h0]
  exact ⟨q, hq⟩

theorem IsStrip.one_le_hopLen (h : IsStrip X p) : 1 ≤ hopLen X p := SecOne.one_le_hopLen h.2

theorem IsStrip.dart_hopLen (h : IsStrip X p) : dart X p (hopLen X p) = hopEnd X p := SecOne.dart_hopLen h.mem

theorem IsStrip.not_leftStep_last (h : IsStrip X p) : ¬ ∃ q, LeftStep X (dart X p (hopLen X p)) q :=
  SecOne.not_leftStep_last h.mem

/- ### Steps -/

theorem midpt_sub (h : LeftStep X p q) : midpt q - midpt p = q.1 - p.1 := by
  have hpar := h.2.2.2.2.2.1
  have e1 : q.2 = q.1 + (p.2 - p.1) := by rw [← hpar]; abel
  unfold midpt
  rw [e1]
  module

theorem abs_cross_le (v w : ℝ²) : |cross v w| ≤ ‖v‖ * ‖w‖ := by
  have h := Erdos99.cr_sq_add_inner_sq v w
  have h' : cross v w ^ 2 + inner ℝ v w ^ 2 = (‖v‖ * ‖w‖) ^ 2 := by rw [mul_pow]; exact h
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (inner ℝ v w)]) (by positivity)

section
variable (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri

/-- The shape of the rhombus of a step. -/
theorem leftStep_geom (h : LeftStep X p q) : ‖p.2 - p.1‖ = 1 ∧ ‖q.1 - p.1‖ = 1 ∧
    |inner ℝ (p.2 - p.1) (q.1 - p.1)| < 1 / 2 ∧ √3 / 2 < cross (p.2 - p.1) (q.1 - p.1) := by
  obtain ⟨hR, h1, h2, h3, h4, hpar, hdet⟩ := h
  have hd := Erdos99.rhombusData_of_mem hX htri hR h1 h2 h3 h4
  have hu : ‖p.2 - p.1‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact h1
  have hw : ‖q.1 - p.1‖ = 1 := by rw [← dist_eq_norm]; exact h4
  have hi : |inner ℝ (p.2 - p.1) (q.1 - p.1)| < 1 / 2 := by
    have h := hd.abs_inner_lt
    have e1 : p.1 - p.2 = -(p.2 - p.1) := by abel
    have e2 : p.2 - q.2 = -(q.1 - p.1) := by
      have : q.2 = q.1 + (p.2 - p.1) := by rw [← hpar]; abel
      rw [this]; abel
    rw [e1, e2, inner_neg_neg] at h
    exact h
  refine ⟨hu, hw, hi, ?_⟩
  have hsq : cross (p.2 - p.1) (q.1 - p.1) ^ 2 + inner ℝ (p.2 - p.1) (q.1 - p.1) ^ 2 =
      ‖p.2 - p.1‖ ^ 2 * ‖q.1 - p.1‖ ^ 2 := Erdos99.cr_sq_add_inner_sq _ _
  rw [hu, hw] at hsq
  have hi2 : inner ℝ (p.2 - p.1) (q.1 - p.1) ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ (p.2 - p.1) (q.1 - p.1))]
  exact Erdos99.aStar_lt_of_sq hdet (by linarith)

/-- (1.20): each step of the midpoints of a strip is a unit vector within 30° of the normal of the edges. -/
theorem mids_step {k : ℕ} (hk : k < hopLen X p) : ‖mids X p (k + 1) - mids X p k‖ = 1 ∧
    |inner ℝ (p.2 - p.1) (mids X p (k + 1) - mids X p k)| < 1 / 2 ∧
    √3 / 2 < cross (p.2 - p.1) (mids X p (k + 1) - mids X p k) := by
  have h := leftStep_dart hk
  obtain ⟨-, h2, h3, h4⟩ := leftStep_geom hX htri h
  rw [dart_sub] at h3 h4
  unfold mids
  rw [midpt_sub h]
  exact ⟨h2, h3, h4⟩

theorem cross_mids_lt {i j : ℕ} (hij : i < j) (hj : j ≤ hopLen X p) :
    ((j : ℝ) - i) * (√3 / 2) < cross (p.2 - p.1) (mids X p j - mids X p i) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have := (mids_step hX htri (show i < hopLen X p by omega)).2.2
    push_cast
    linarith
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := (mids_step hX htri (show j < hopLen X p by omega)).2.2
    have e : mids X p (j + 1) - mids X p i = (mids X p (j + 1) - mids X p j) + (mids X p j - mids X p i) := by abel
    rw [e, cross_add_right]
    push_cast
    linarith

theorem mids_ne {i j : ℕ} (hij : i < j) (hj : j ≤ hopLen X p) : mids X p i ≠ mids X p j := by
  intro h
  have h1 := cross_mids_lt hX htri hij hj
  have h2 : (0 : ℝ) < (j : ℝ) - i := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  rw [h, sub_self] at h1
  have h3 : cross (p.2 - p.1) (0 : ℝ²) = 0 := by simp [cross]
  rw [h3] at h1
  have : 0 < ((j : ℝ) - i) * (√3 / 2) := by positivity
  linarith

theorem IsStrip.norm_dir (h : IsStrip X p) : ‖p.2 - p.1‖ = 1 := by
  obtain ⟨-, q, hq⟩ := h
  exact (leftStep_geom hX htri hq).1

theorem IsStrip.hopLen_mul_lt (h : IsStrip X p) : (hopLen X p : ℝ) * (√3 / 2) < Erdos99.diam X := by
  have hm := h.one_le_hopLen
  have h1 := cross_mids_lt hX htri (show 0 < hopLen X p by omega) le_rfl
  have h2 := le_trans (le_abs_self _) (abs_cross_le (p.2 - p.1) (mids X p (hopLen X p) - mids X p 0))
  rw [h.norm_dir hX htri, one_mul] at h2
  have e : mids X p (hopLen X p) - mids X p 0 = (dart X p (hopLen X p)).1 - p.1 := by
    have hs : (dart X p (hopLen X p)).2 = (dart X p (hopLen X p)).1 + (p.2 - p.1) := by
      rw [← dart_sub (X := X) (p := p) (hopLen X p)]; abel
    unfold mids midpt
    rw [hs, dart_zero]
    module
  rw [e, ← dist_eq_norm] at h2
  have h3 : dist (dart X p (hopLen X p)).1 p.1 ≤ Erdos99.diam X :=
    Erdos99.dist_le_diam (Finset.mem_product.1 (dart_mem h.mem _)).1 (Finset.mem_product.1 h.mem).1
  rw [e] at h1
  push_cast at h1
  linarith

/-- A strip has fewer than `2/√3 · diam X` rhombi. -/
theorem IsStrip.hopLen_lt (h : IsStrip X p) : (hopLen X p : ℝ) < 2 / √3 * Erdos99.diam X := by
  have h1 := h.hopLen_mul_lt hX htri
  have h3 : 0 < √3 := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ h3]
  linarith

/- ### The reversed strip -/

theorem stepL_eq (h : LeftStep X p q) : stepL X p = q :=
  LeftStep.unique hX htri (stepL_spec ⟨q, h⟩) h

/-- The darts from the reversed last dart are the reversed darts, in the opposite order. -/
theorem dart_rev (hp : p ∈ X ×ˢ X) : ∀ k ≤ hopLen X p,
    dart X (revDart (hopEnd X p)) k = revDart (dart X p (hopLen X p - k)) := by
  intro k
  induction k with
  | zero => intro _; rw [dart_zero, Nat.sub_zero, dart_hopLen hp]
  | succ k ih =>
    intro hk
    rw [dart_succ, ih (by omega)]
    have h := (leftStep_dart (X := X) (p := p) (k := hopLen X p - (k + 1)) (by omega)).rev
    rw [show hopLen X p - (k + 1) + 1 = hopLen X p - k by omega] at h
    exact stepL_eq hX htri h

omit hX htri in
theorem initial_rev_hopEnd (hp : p ∈ X ×ˢ X) : Initial X (revDart (hopEnd X p)) := by
  rintro ⟨q, hq⟩
  exact hopEnd_terminal hp ⟨_, hq.rev⟩

omit hX htri in
theorem revDart_mem (hp : p ∈ X ×ˢ X) : revDart p ∈ X ×ˢ X := by
  rw [Finset.mem_product] at hp ⊢
  exact ⟨hp.2, hp.1⟩

omit hX htri in
theorem IsStrip.rev (h : IsStrip X p) : IsStrip X (revDart (hopEnd X p)) := by
  refine ⟨initial_rev_hopEnd h.mem, ?_⟩
  have hm := h.one_le_hopLen
  have hs := (leftStep_dart (X := X) (p := p) (k := hopLen X p - 1) (by omega)).rev
  rw [show hopLen X p - 1 + 1 = hopLen X p by omega, h.dart_hopLen] at hs
  exact ⟨_, hs⟩

theorem IsStrip.dart_rev (h : IsStrip X p) {k : ℕ} (hk : k ≤ hopLen X p) :
    dart X (revDart (hopEnd X p)) k = revDart (dart X p (hopLen X p - k)) := SecOne.dart_rev hX htri h.mem k hk

theorem IsStrip.hopLen_rev (h : IsStrip X p) : hopLen X (revDart (hopEnd X p)) = hopLen X p := by
  apply hopLen_eq
  · intro k hk
    rw [h.dart_rev hX htri hk.le]
    have hs := (leftStep_dart (X := X) (p := p) (k := hopLen X p - (k + 1)) (by omega)).rev
    rw [show hopLen X p - (k + 1) + 1 = hopLen X p - k by omega] at hs
    exact ⟨_, hs⟩
  · rw [h.dart_rev hX htri le_rfl, Nat.sub_self, dart_zero]
    rintro ⟨q, hq⟩
    exact h.1 ⟨_, hq.rev⟩

theorem IsStrip.hopEnd_rev (h : IsStrip X p) : hopEnd X (revDart (hopEnd X p)) = revDart p := by
  rw [← h.rev.dart_hopLen, h.hopLen_rev hX htri, h.dart_rev hX htri le_rfl, Nat.sub_self, dart_zero]

theorem IsStrip.mids_rev (h : IsStrip X p) {k : ℕ} (hk : k ≤ hopLen X p) :
    mids X (revDart (hopEnd X p)) k = mids X p (hopLen X p - k) := by
  unfold mids
  rw [h.dart_rev hX htri hk, midpt_revDart]

theorem IsStrip.ne_rev (h : IsStrip X p) : p ≠ revDart (hopEnd X p) := by
  intro he
  have h1 := hopEnd_sub (X := X) p
  have h2 : p.2 - p.1 = -((hopEnd X p).2 - (hopEnd X p).1) := by
    conv_lhs => rw [he]
    rw [revDart_fst, revDart_snd, neg_sub]
  rw [h1] at h2
  have h3 := h.norm_dir hX htri
  have h5 : (2 : ℝ) • (p.2 - p.1) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h2
  have h4 : p.2 - p.1 = 0 := (smul_eq_zero.1 h5).resolve_left two_ne_zero
  rw [h4, norm_zero] at h3
  exact zero_ne_one h3

/- ### Strips and tracks -/

theorem oppositeSides_dart {f : Sym2 ℝ²} (h : Erdos99.OppositeSides X s(p.1, p.2) f) :
    ∃ q : ℝ² × ℝ², f = s(q.1, q.2) ∧ (LeftStep X p q ∨ LeftStep X q p) := by
  obtain ⟨a, b, c, d, hd, he, rfl⟩ := Erdos99.oppositeSides_data hX htri h
  have hu : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hd.hab
  have hw : ‖d - a‖ = 1 := by rw [← dist_eq_norm]; exact hd.hda
  have hc := hd.c_eq
  have hi : |inner ℝ (b - a) (d - a)| < 1 / 2 := by
    have h := hd.abs_inner_lt
    have e1 : a - b = -(b - a) := by abel
    have e2 : b - c = -(d - a) := by rw [hc]; abel
    rw [e1, e2, inner_neg_neg] at h
    exact h
  have hne : Erdos99.det2 (b - a) (d - a) ≠ 0 := Erdos99.cr_ne_zero_of_rep hu hw hi
  have key : LeftStep X (a, b) (d, c) ∨ LeftStep X (d, c) (a, b) := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have e : ({d, c, b, a} : Finset ℝ²) = {a, b, c, d} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        show ({d, c, b, a} : Finset ℝ²) ∈ _
        rw [e]; exact hd.mem
      · show dist d c = 1
        rw [dist_comm]; exact hd.hcd
      · show dist c b = 1
        rw [dist_comm]; exact hd.hbc
      · show dist b a = 1
        rw [dist_comm]; exact hd.hab
      · show dist a d = 1
        rw [dist_comm]; exact hd.hda
      · show b - a = c - d
        rw [hc]; abel
      · show 0 < Erdos99.det2 (c - d) (a - d)
        have e1 : c - d = b - a := by rw [hc]; abel
        have e2 : a - d = -(d - a) := by abel
        rw [e1, e2, det2_neg_right]; linarith
    · left
      refine ⟨hd.mem, hd.hab, hd.hbc, hd.hcd, hd.hda, ?_, hpos⟩
      show c - d = b - a
      rw [hc]; abel
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(d, c), Sym2.eq_swap, ?_⟩
    have : p = (a, b) := Prod.ext h1 h2
    rw [this]; exact key
  · refine ⟨(c, d), rfl, ?_⟩
    have : p = (b, a) := Prod.ext h1 h2
    rw [this]
    rcases key with k | k
    · exact Or.inr k.rev
    · exact Or.inl k.rev

omit hX htri in
theorem mem_stripEdges {e : Sym2 ℝ²} :
    e ∈ stripEdges X p ↔ ∃ k ≤ hopLen X p, e = s((dart X p k).1, (dart X p k).2) := by
  unfold stripEdges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_range.2 (Nat.lt_succ_iff.2 hk), rfl⟩

omit hX htri in
theorem IsStrip.pred {k : ℕ} (h : IsStrip X p) (hk : k ≤ hopLen X p) (hq : LeftStep X q (dart X p k)) :
    1 ≤ k ∧ LeftStep X (dart X p (k - 1)) (dart X p k) := by
  have h0 : 1 ≤ k := by
    rw [Nat.one_le_iff_ne_zero]
    rintro rfl
    exact h.1 ⟨q, hq⟩
  have := leftStep_dart (X := X) (p := p) (k := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at this
  exact ⟨h0, this⟩

omit hX htri in
theorem IsStrip.lt_of_leftStep {k : ℕ} (h : IsStrip X p) (hk : k ≤ hopLen X p) (hq : LeftStep X (dart X p k) q) :
    k < hopLen X p := by
  rcases Nat.lt_or_eq_of_le hk with h1 | h1
  · exact h1
  · rw [h1] at hq
    exact absurd ⟨q, hq⟩ h.not_leftStep_last

theorem IsStrip.stripEdges_closed (h : IsStrip X p) {e f : Sym2 ℝ²} (he : e ∈ stripEdges X p)
    (ho : Erdos99.OppositeSides X e f) : f ∈ stripEdges X p := by
  obtain ⟨k, hk, rfl⟩ := mem_stripEdges.1 he
  obtain ⟨q, rfl, hq | hq⟩ := oppositeSides_dart hX htri ho
  · have hlt := h.lt_of_leftStep hk hq
    rw [LeftStep.unique hX htri hq (leftStep_dart hlt)]
    exact mem_stripEdges.2 ⟨k + 1, hlt, rfl⟩
  · obtain ⟨h1, h2⟩ := h.pred hk hq
    rw [LeftStep.unique_pred hX htri hq h2]
    exact mem_stripEdges.2 ⟨k - 1, by omega, rfl⟩

/-- The edges of a strip are the track of its first edge. -/
theorem IsStrip.stripEdges_eq (h : IsStrip X p) : stripEdges X p = Erdos99.trackOf X s(p.1, p.2) := by
  have hm := h.one_le_hopLen
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨k, hk, rfl⟩ := mem_stripEdges.1 he
    exact iterate_mem_trackOf (fun k hk => ⟨_, leftStep_dart hk⟩) k hk (by omega)
  · intro f hf
    have key : ∀ a b, Relation.EqvGen (Erdos99.OppositeSides X) a b →
        (a ∈ stripEdges X p ↔ b ∈ stripEdges X p) := by
      intro a b hab
      induction hab with
      | rel a b o =>
        exact ⟨fun ha => h.stripEdges_closed hX htri ha o,
          fun hb => h.stripEdges_closed hX htri hb (Erdos99.oppositeSides_symm o)⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key _ _ (Erdos99.mem_trackOf.1 hf).2).1 (mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩)

theorem dartEdge_injOn : Set.InjOn (fun k => s((dart X p k).1, (dart X p k).2))
    (Finset.range (hopLen X p + 1) : Set ℕ) := by
  have key : ∀ i j, i < j → j ≤ hopLen X p →
      s((dart X p i).1, (dart X p i).2) ≠ s((dart X p j).1, (dart X p j).2) := by
    intro i j hij hj he
    apply mids_ne hX htri hij hj
    have := congrArg Erdos99.mid he
    rw [Erdos99.mid_mk, Erdos99.mid_mk] at this
    exact this
  intro i hi j hj he
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h (by omega) he
  · exact key j i h (by omega) he.symm

theorem card_stripEdges : (stripEdges X p).card = hopLen X p + 1 := by
  unfold stripEdges
  rw [Finset.card_image_of_injOn (dartEdge_injOn hX htri), Finset.card_range]

theorem IsStrip.card_trackOf (h : IsStrip X p) : (Erdos99.trackOf X s(p.1, p.2)).card = hopLen X p + 1 := by
  rw [← h.stripEdges_eq hX htri, card_stripEdges hX htri]

omit hX htri in
theorem IsStrip.trackOf_mem (h : IsStrip X p) : Erdos99.trackOf X s(p.1, p.2) ∈ Erdos99.tracks X := by
  obtain ⟨-, q, hq⟩ := h
  exact Erdos99.trackOf_mem_tracks hq.rhombusEdge

theorem IsStrip.stripEdges_mem (h : IsStrip X p) : stripEdges X p ∈ Erdos99.tracks X := by
  rw [h.stripEdges_eq hX htri]; exact h.trackOf_mem

theorem IsStrip.trackLength_trackOf (h : IsStrip X p) :
    Erdos99.trackLength X (Erdos99.trackOf X s(p.1, p.2)) = hopLen X p := by
  have h1 : hopLen X p ≤ Erdos99.trackLength X (Erdos99.trackOf X s(p.1, p.2)) :=
    hopLen_le_srcLen (fun k hk => ⟨_, leftStep_dart hk⟩)
  have h2 := Erdos99.trackLength_add_one_le_card hX htri h.trackOf_mem
  rw [h.card_trackOf hX htri] at h2
  omega

omit hX htri in
/-- A strip whose first edge is an edge of the strip of `p` is that strip or its reverse. -/
theorem IsStrip.eq_or_eq_rev (h : IsStrip X p) (h' : IsStrip X q) (hq : s(q.1, q.2) ∈ stripEdges X p) :
    q = p ∨ q = revDart (hopEnd X p) := by
  obtain ⟨k, hk, he⟩ := mem_stripEdges.1 hq
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hqk : q = dart X p k := Prod.ext h1 h2
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact hqk
    · exfalso
      have := leftStep_dart (X := X) (p := p) (k := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, ← hqk] at this
      exact h'.1 ⟨_, this⟩
  · right
    have hqk : q = revDart (dart X p k) := Prod.ext h1 h2
    rcases Nat.lt_or_eq_of_le hk with hlt | heq
    · exfalso
      have := (leftStep_dart hlt).rev
      apply h'.1
      rw [hqk]
      exact ⟨_, this⟩
    · rw [hqk, heq, h.dart_hopLen]

theorem IsStrip.stripEdges_rev (h : IsStrip X p) : stripEdges X (revDart (hopEnd X p)) = stripEdges X p := by
  rw [h.rev.stripEdges_eq hX htri, h.stripEdges_eq hX htri]
  refine (Erdos99.eq_trackOf_of_mem h.trackOf_mem ?_).symm
  rw [← h.stripEdges_eq hX htri]
  refine mem_stripEdges.2 ⟨hopLen X p, le_rfl, ?_⟩
  rw [h.dart_hopLen]
  exact Sym2.eq_swap

/-- Each track is the edge set of a strip, and of no other strips than this one and its reverse. -/
theorem exists_strip_of_mem_tracks {T : Finset (Sym2 ℝ²)} (hT : T ∈ Erdos99.tracks X) :
    ∃ p, IsStrip X p ∧ p ≠ revDart (hopEnd X p) ∧
      ∀ q, (IsStrip X q ∧ stripEdges X q = T) ↔ (q = p ∨ q = revDart (hopEnd X p)) := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hT
  obtain ⟨-, f, hf⟩ := Finset.mem_filter.1 he
  induction e using Sym2.ind with
  | _ x y =>
  -- the dart `(x, y)`, a step from it or to it
  obtain ⟨q0, -, hq0⟩ := oppositeSides_dart (p := (x, y)) hX htri hf
  have hp0 : ((x, y) : ℝ² × ℝ²) ∈ X ×ˢ X := by
    rcases hq0 with h | h
    · exact leftStep_mem_product h
    · obtain ⟨-, -, h1, h2⟩ := h.mem
      exact Finset.mem_product.2 ⟨h1, h2⟩
  set r : ℝ² × ℝ² := revDart (x, y) with hr
  have hrm : r ∈ X ×ˢ X := revDart_mem hp0
  set p : ℝ² × ℝ² := revDart (hopEnd X r) with hp
  have hend : dart X p (hopLen X r) = (x, y) := by
    rw [hp, dart_rev hX htri hrm _ le_rfl, Nat.sub_self, dart_zero, hr, revDart_revDart]
  have hmoves : ∀ k < hopLen X r, LeftStep X (dart X p k) (dart X p (k + 1)) := by
    intro k hk
    rw [hp, dart_rev hX htri hrm k hk.le, dart_rev hX htri hrm (k + 1) hk]
    have := (leftStep_dart (X := X) (p := r) (k := hopLen X r - (k + 1)) (by omega)).rev
    rw [show hopLen X r - (k + 1) + 1 = hopLen X r - k by omega] at this
    exact this
  have hstep : ∃ q, LeftStep X p q := by
    rcases Nat.eq_zero_or_pos (hopLen X r) with h0 | hpos
    · rw [h0, dart_zero] at hend
      rcases hq0 with h | h
      · exact ⟨q0, by rw [hend]; exact h⟩
      · have := one_le_hopLen (X := X) (p := r) ⟨_, h.rev⟩
        omega
    · exact ⟨_, hmoves 0 hpos⟩
  have hs : IsStrip X p := ⟨initial_rev_hopEnd hrm, hstep⟩
  have hle : hopLen X r ≤ hopLen X p := by
    by_contra hlt
    push Not at hlt
    exact hs.not_leftStep_last ⟨_, hmoves _ hlt⟩
  have hmem : s(x, y) ∈ stripEdges X p := mem_stripEdges.2 ⟨_, hle, by rw [hend]⟩
  have hTp : stripEdges X p = Erdos99.trackOf X s(x, y) :=
    Erdos99.eq_trackOf_of_mem (hs.stripEdges_mem hX htri) hmem
  refine ⟨p, hs, hs.ne_rev hX htri, fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨hq, hqT⟩
    apply hs.eq_or_eq_rev hq
    rw [hTp, ← hqT]
    exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
  · rintro (rfl | rfl)
    · exact ⟨hs, hTp⟩
    · exact ⟨hs.rev, (hs.stripEdges_rev hX htri).trans hTp⟩

/-- Each track is the edge set of exactly two strips. -/
theorem card_strips_of_mem_tracks {T : Finset (Sym2 ℝ²)} (hT : T ∈ Erdos99.tracks X) :
    ((X ×ˢ X).filter (fun p => IsStrip X p ∧ stripEdges X p = T)).card = 2 := by
  obtain ⟨p, hp, hne, h⟩ := exists_strip_of_mem_tracks hX htri hT
  have : (X ×ˢ X).filter (fun p => IsStrip X p ∧ stripEdges X p = T) = {p, revDart (hopEnd X p)} := by
    ext q
    rw [Finset.mem_filter, h q, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hq => hq.2, fun hq => ⟨((h q).2 hq).1.mem, hq⟩⟩
  rw [this, Finset.card_pair hne]

end

end

end E99Hoop.SecOne
