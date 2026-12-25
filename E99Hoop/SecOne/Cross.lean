module

public import E99Hoop.SecOne.Strip

@[expose] public section

/-!
# E99Hoop, Section 1.4: the crossing lemma X1, without the Jordan curve theorem (Lean push HSECA)

A path of points `z : ℕ → ℝ²` gives the polygonal line `curve z t`, `t ≥ 0` real (linear between `z k` and `z (k + 1)`).
`DartChain X d m`: the darts `d 0, …, d m` with `LeftStep X (d k) (d (k + 1))` for `k < m`; `midline d` is the curve through
their midpoints. `ShareRhombus d m d' n`: a rhombus of the first chain is a rhombus of the second (equal corner sets).

* (a) `DartChain.share_of_meet`: if the midline of a chain `s` (n steps) at a parameter `0 < σ < n` meets the midline of a
  chain `t` (m ≥ 1 steps) at a parameter `0 ≤ τ ≤ m`, they share a rhombus. The restriction on `σ` is needed for chains: cut
  a strip of two rhombi at its middle edge; the two pieces meet at the midpoint of that edge (`σ = 0`, `τ = 1`) and share nothing.
  `IsStrip.share_of_meet`: for two whole strips (they are maximal) all `0 ≤ σ ≤ n`, `0 ≤ τ ≤ m` are allowed.
* (b) `exists_eq_graph` (a curve from above to below the graph of a continuous `g` meets it), `DartChain.share_of_graph`,
  and `exists_meet_over`, `DartChain.share_of_over`, `IsStrip.share_of_over` with `g` the height of `t` itself.
* (c) `exists_meet_disk`: in a closed disk, a curve `T` that is a graph over an axis with both ends `A`, `B` on the circle, and
  a curve `S` with both ends on the circle, strictly on different sides of the line `AB`, meet.
  `IsStrip.share_of_disk`: two strips in this position share a rhombus (no condition on the ends of `S`).
  `DartChain.share_of_disk`: for chains, an end of `S` that is an end of the whole chain must not lie on `T`.
* `strictMonoOn_midline`, `continuousOn_curve`: how the hypotheses are met. `ShareRhombus.crosses`: the link with `Erdos99.Crosses`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Set

namespace E99Hoop.SecOne

noncomputable section

/- ### Polygonal lines -/

/-- The polygonal line through `z 0, z 1, …`. -/
def curve (z : ℕ → ℝ²) (t : ℝ) : ℝ² := z ⌊t⌋₊ + (t - ⌊t⌋₊) • (z (⌊t⌋₊ + 1) - z ⌊t⌋₊)

theorem curve_of_mem (z : ℕ → ℝ²) {k : ℕ} {t : ℝ} (h1 : (k : ℝ) ≤ t) (h2 : t ≤ k + 1) :
    curve z t = z k + (t - k) • (z (k + 1) - z k) := by
  rcases h2.lt_or_eq with h | h
  · have hf : ⌊t⌋₊ = k := (Nat.floor_eq_iff (k.cast_nonneg.trans h1)).2 ⟨h1, h⟩
    unfold curve
    rw [hf]
  · have hf : ⌊t⌋₊ = k + 1 := by
      rw [h, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    unfold curve
    rw [hf, h]
    push_cast
    module

theorem curve_natCast (z : ℕ → ℝ²) (k : ℕ) : curve z k = z k := by
  rw [curve_of_mem z le_rfl (by linarith), sub_self, zero_smul, add_zero]

theorem continuousOn_curve (z : ℕ → ℝ²) (m : ℕ) : ContinuousOn (curve z) (Icc 0 (m : ℝ)) := by
  induction m with
  | zero => rw [Nat.cast_zero, Icc_self]; exact continuousOn_singleton _ _
  | succ m ih =>
    have e : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) = Icc 0 (m : ℝ) ∪ Icc (m : ℝ) (m + 1) := by
      rw [Icc_union_Icc_eq_Icc m.cast_nonneg (by linarith)]
      push_cast
      rfl
    rw [e]
    refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    have h : ContinuousOn (fun t : ℝ => z m + (t - m) • (z (m + 1) - z m)) (Icc (m : ℝ) (m + 1)) := by
      fun_prop
    exact h.congr (fun t ht => curve_of_mem z ht.1 ht.2)

theorem strictMonoOn_curve (c : ℝ²) (z : ℕ → ℝ²) (m : ℕ)
    (h : ∀ k < m, 0 < inner ℝ c (z (k + 1) - z k)) :
    StrictMonoOn (fun t => inner ℝ c (curve z t)) (Icc 0 (m : ℝ)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, Icc_self]
    exact strictMonoOn_singleton _
  | succ m ih =>
    have e : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) = Icc 0 (m : ℝ) ∪ Icc (m : ℝ) (m + 1) := by
      rw [Icc_union_Icc_eq_Icc m.cast_nonneg (by linarith)]
      push_cast
      rfl
    rw [e]
    refine (ih fun k hk => h k (by omega)).union ?_ (isGreatest_Icc m.cast_nonneg) (isLeast_Icc (by linarith))
    intro a ha b hb hab
    show inner ℝ c (curve z a) < inner ℝ c (curve z b)
    rw [curve_of_mem z ha.1 ha.2, curve_of_mem z hb.1 hb.2, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    have := h m (by omega)
    nlinarith

/-- A parameter is a whole number or lies strictly inside a step. -/
theorem param_cases {m : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ m) :
    (∃ k ≤ m, t = k) ∨ ∃ k < m, (k : ℝ) < t ∧ t < k + 1 := by
  have h2 := Nat.floor_le h0
  have h3 := Nat.lt_floor_add_one t
  rcases h2.lt_or_eq with h | h
  · right
    refine ⟨⌊t⌋₊, ?_, h, h3⟩
    exact_mod_cast h.trans_le h1
  · left
    refine ⟨⌊t⌋₊, ?_, h.symm⟩
    exact_mod_cast h2.trans h1

/- ### Chains of darts and their rhombi -/

/-- `d 0, …, d m` are the consecutive darts of a piece of a strip. -/
def DartChain (X : Finset ℝ²) (d : ℕ → ℝ² × ℝ²) (m : ℕ) : Prop := ∀ k < m, LeftStep X (d k) (d (k + 1))

/-- The curve through the midpoints of the darts. -/
def midline (d : ℕ → ℝ² × ℝ²) : ℝ → ℝ² := curve (fun k => midpt (d k))

/-- The corner set of the rhombus between two darts. -/
def rhomb (p q : ℝ² × ℝ²) : Finset ℝ² := {p.1, p.2, q.2, q.1}

/-- The two chains have a rhombus in common. -/
def ShareRhombus (d : ℕ → ℝ² × ℝ²) (m : ℕ) (d' : ℕ → ℝ² × ℝ²) (n : ℕ) : Prop :=
  ∃ k < m, ∃ l < n, rhomb (d k) (d (k + 1)) = rhomb (d' l) (d' (l + 1))

theorem ShareRhombus.symm {d d' : ℕ → ℝ² × ℝ²} {m n : ℕ} (h : ShareRhombus d m d' n) : ShareRhombus d' n d m := by
  obtain ⟨k, hk, l, hl, e⟩ := h
  exact ⟨l, hl, k, hk, e.symm⟩

theorem rhomb_rev (p q : ℝ² × ℝ²) : rhomb (revDart q) (revDart p) = rhomb p q := by
  ext z
  simp only [rhomb, revDart_fst, revDart_snd, Finset.mem_insert, Finset.mem_singleton]
  tauto

variable {X : Finset ℝ²}

theorem dartChain_strip (X : Finset ℝ²) (p : ℝ² × ℝ²) : DartChain X (dart X p) (hopLen X p) :=
  fun _ hk => leftStep_dart hk

theorem rhomb_eq {p q : ℝ² × ℝ²} (h : LeftStep X p q) :
    rhomb p q = {p.1, p.1 + (p.2 - p.1), p.1 + (q.1 - p.1), p.1 + (p.2 - p.1) + (q.1 - p.1)} := by
  have hpar := h.2.2.2.2.2.1
  have e1 : p.1 + (p.2 - p.1) = p.2 := by abel
  have e2 : p.1 + (q.1 - p.1) = q.1 := by abel
  have e3 : p.2 + (q.1 - p.1) = q.2 := by
    have : q.2 = q.1 + (p.2 - p.1) := by rw [← hpar]; abel
    rw [this]; abel
  rw [e1, e2, e3]
  ext z
  simp only [rhomb, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem inside_mem {p q : ℝ² × ℝ²} (h : LeftStep X p q) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    midpt p + s • (midpt q - midpt p) ∈ Erdos99.paraOpen p.1 (p.2 - p.1) (q.1 - p.1) := by
  refine ⟨1 / 2, s, by norm_num, by norm_num, h0, h1, ?_⟩
  rw [midpt_sub h]
  unfold midpt
  module

section
variable (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri

theorem rhomb_eq_of_meet {p q p' q' : ℝ² × ℝ²} (h : LeftStep X p q) (h' : LeftStep X p' q') {z : ℝ²}
    (hz : z ∈ Erdos99.paraOpen p.1 (p.2 - p.1) (q.1 - p.1))
    (hz' : z ∈ Erdos99.paraOpen p'.1 (p'.2 - p'.1) (q'.1 - p'.1)) : rhomb p q = rhomb p' q' := by
  by_contra hne
  obtain ⟨u1, u2, u3, -⟩ := leftStep_geom hX htri h
  obtain ⟨v1, v2, v3, -⟩ := leftStep_geom hX htri h'
  have s1 : rhomb p q ⊆ X := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h.1).1).1
  have s2 : rhomb p' q' ⊆ X := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h'.1).1).1
  have c2 : (rhomb p' q').card = 4 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h'.1).1).2
  rw [rhomb_eq h] at s1 hne
  rw [rhomb_eq h'] at s2 c2 hne
  exact Set.disjoint_left.1 (Erdos99.paraOpen_disjoint hX s1 u1 u2 u3 s2 v1 v2 v3 c2 hne) hz hz'

theorem midpt_not_inside {p q r : ℝ² × ℝ²} (h : LeftStep X p q) (h1 : r.1 ∈ X) (h2 : r.2 ∈ X)
    (h3 : dist r.1 r.2 = 1) : midpt r ∉ Erdos99.paraOpen p.1 (p.2 - p.1) (q.1 - p.1) := by
  obtain ⟨u1, u2, u3, -⟩ := leftStep_geom hX htri h
  have s1 : rhomb p q ⊆ X := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h.1).1).1
  rw [rhomb_eq h] at s1
  refine Set.disjoint_left.1 (Erdos99.unit_seg_disjoint_paraOpen hX s1 u1 u2 u3 h1 h2 h3) ?_
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold midpt
  module

omit htri in
/-- Two unit edges of a separated set with the same midpoint are the same edge. -/
theorem eq_or_rev_of_midpt {p q : ℝ² × ℝ²} (hp1 : p.1 ∈ X) (hp : dist p.1 p.2 = 1)
    (hq1 : q.1 ∈ X) (hq2 : q.2 ∈ X) (hq : dist q.1 q.2 = 1) (h : midpt q = midpt p) :
    q = p ∨ q = revDart p := by
  have hs : q.1 + q.2 = p.1 + p.2 := by
    have h2 := congrArg (fun v : ℝ² => (2 : ℝ) • v) h
    simp only [midpt, smul_smul] at h2
    norm_num at h2
    exact h2
  by_cases h1 : p.1 = q.1
  · left
    rw [h1] at hs
    exact Prod.ext h1.symm (add_left_cancel hs)
  by_cases h2 : p.1 = q.2
  · right
    rw [h2, add_comm q.1] at hs
    exact Prod.ext (add_left_cancel hs) h2.symm
  exfalso
  have d1 := hX _ hp1 _ hq1 h1
  have d2 := hX _ hp1 _ hq2 h2
  rw [dist_eq_norm] at d1 d2 hp hq
  have e1 : (p.1 - q.1) + (p.1 - q.2) = p.1 - p.2 := by
    have : p.2 = q.1 + q.2 - p.1 := by rw [hs]; abel
    rw [this]; abel
  have e2 : (p.1 - q.1) - (p.1 - q.2) = -(q.1 - q.2) := by abel
  have hl := parallelogram_law_with_norm ℝ (p.1 - q.1) (p.1 - q.2)
  rw [e1, e2, norm_neg, hp, hq] at hl
  nlinarith

/-- The part of the local lemma that doesn't look at the ends of the chains. -/
theorem share_of_meet_aux {s t : ℕ → ℝ² × ℝ²} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hn : 1 ≤ n) (hm : 1 ≤ m) {σ τ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ n) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ m)
    (he : midline s σ = midline t τ)
    (hend : ∀ l ≤ n, ∀ j ≤ m, σ = l → τ = j → (s l = t j ∨ s l = revDart (t j)) → ShareRhombus s n t m) :
    ShareRhombus s n t m := by
  -- all darts of a chain are unit edges of `X`
  have unit : ∀ {d : ℕ → ℝ² × ℝ²} {r : ℕ}, DartChain X d r → 1 ≤ r → ∀ k ≤ r,
      (d k).1 ∈ X ∧ (d k).2 ∈ X ∧ dist (d k).1 (d k).2 = 1 := by
    intro d r hd hr k hk
    rcases Nat.lt_or_eq_of_le hk with h | h
    · have := hd k h
      exact ⟨this.mem.1, this.mem.2.1, this.2.1⟩
    · have := hd (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      exact ⟨this.mem.2.2.1, this.mem.2.2.2, by rw [dist_comm]; exact this.2.2.2.1⟩
  have inside : ∀ {d : ℕ → ℝ² × ℝ²} {r : ℕ}, DartChain X d r → ∀ k < r, ∀ x : ℝ, (k : ℝ) < x → x < k + 1 →
      midline d x ∈ Erdos99.paraOpen (d k).1 ((d k).2 - (d k).1) ((d (k + 1)).1 - (d k).1) := by
    intro d r hd k hk x h1 h2
    unfold midline
    rw [curve_of_mem _ h1.le h2.le]
    exact inside_mem (hd k hk) (by linarith) (by linarith)
  have whole : ∀ (d : ℕ → ℝ² × ℝ²) (k : ℕ), midline d k = midpt (d k) := fun d k => curve_natCast _ k
  rcases param_cases hσ0 hσ1 with ⟨l, hl, hσ⟩ | ⟨l, hl, hl1, hl2⟩ <;>
    rcases param_cases hτ0 hτ1 with ⟨j, hj, hτ⟩ | ⟨j, hj, hj1, hj2⟩
  · obtain ⟨a1, a2, a3⟩ := unit hs hn l hl
    obtain ⟨b1, -, b3⟩ := unit ht hm j hj
    rw [hσ, hτ, whole, whole] at he
    exact hend l hl j hj hσ hτ (eq_or_rev_of_midpt hX b1 b3 a1 a2 a3 he)
  · obtain ⟨a1, a2, a3⟩ := unit hs hn l hl
    have h2 := inside ht j hj τ hj1 hj2
    rw [← he, hσ, whole] at h2
    exact absurd h2 (midpt_not_inside hX htri (ht j hj) a1 a2 a3)
  · obtain ⟨b1, b2, b3⟩ := unit ht hm j hj
    have h2 := inside hs l hl σ hl1 hl2
    rw [he, hτ, whole] at h2
    exact absurd h2 (midpt_not_inside hX htri (hs l hl) b1 b2 b3)
  · have h1 := inside hs l hl σ hl1 hl2
    have h2 := inside ht j hj τ hj1 hj2
    rw [he] at h1
    exact ⟨l, hl, j, hj, rhomb_eq_of_meet hX htri (hs l hl) (ht j hj) h1 h2⟩

/-- Two chains through the same edge, with rhombi on the same side of it. -/
theorem share_of_eq {s t : ℕ → ℝ² × ℝ²} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m) {l j : ℕ}
    (hl : l ≤ n) (hj : j ≤ m) (he : s l = t j) (h : (l < n ∧ j < m) ∨ (1 ≤ l ∧ 1 ≤ j)) :
    ShareRhombus s n t m := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a := hs l h1
    have b := ht j h2
    rw [he] at a
    exact ⟨l, h1, j, h2, by rw [LeftStep.unique hX htri a b, he]⟩
  · have a := hs (l - 1) (by omega)
    have b := ht (j - 1) (by omega)
    rw [show l - 1 + 1 = l by omega, he] at a
    rw [show j - 1 + 1 = j by omega] at b
    refine ⟨l - 1, by omega, j - 1, by omega, ?_⟩
    rw [show l - 1 + 1 = l by omega, show j - 1 + 1 = j by omega, LeftStep.unique_pred hX htri a b, he]

/-- The same for chains that run through the edge in opposite senses. -/
theorem share_of_eq_rev {s t : ℕ → ℝ² × ℝ²} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m) {l j : ℕ}
    (hl : l ≤ n) (hj : j ≤ m) (he : s l = revDart (t j)) (h : (l < n ∧ 1 ≤ j) ∨ (1 ≤ l ∧ j < m)) :
    ShareRhombus s n t m := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a := hs l h1
    have b := (ht (j - 1) (by omega)).rev
    rw [show j - 1 + 1 = j by omega] at b
    rw [he] at a
    refine ⟨l, h1, j - 1, by omega, ?_⟩
    rw [show j - 1 + 1 = j by omega, he, LeftStep.unique hX htri a b]
    exact rhomb_rev (t (j - 1)) (t j)
  · have a := hs (l - 1) (by omega)
    have b := (ht j h2).rev
    rw [show l - 1 + 1 = l by omega, he] at a
    refine ⟨l - 1, by omega, j, h2, ?_⟩
    rw [show l - 1 + 1 = l by omega, he, LeftStep.unique_pred hX htri a b]
    exact rhomb_rev (t j) (t (j + 1))

/-- (a) The local crossing lemma for pieces of strips. -/
theorem DartChain.share_of_meet {s t : ℕ → ℝ² × ℝ²} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hm : 1 ≤ m) {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < n) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ m)
    (he : midline s σ = midline t τ) : ShareRhombus s n t m := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < n := hσ0.trans hσ1
    exact_mod_cast this
  refine share_of_meet_aux hX htri hs ht hn hm hσ0.le hσ1.le hτ0 hτ1 he ?_
  intro l hl j hj h1 h2 h
  have l0 : 0 < l := by rw [h1] at hσ0; exact_mod_cast hσ0
  have l1 : l < n := by rw [h1] at hσ1; exact_mod_cast hσ1
  rcases h with h | h
  · exact share_of_eq hX htri hs ht hl hj h (by omega)
  · exact share_of_eq_rev hX htri hs ht hl hj h (by omega)

/-- (a) The local crossing lemma for whole strips: the ends are allowed. -/
theorem IsStrip.share_of_meet {p q : ℝ² × ℝ²} (hp : IsStrip X p) (hq : IsStrip X q) {σ τ : ℝ}
    (hσ : σ ∈ Icc 0 (hopLen X p : ℝ)) (hτ : τ ∈ Icc 0 (hopLen X q : ℝ))
    (he : midline (dart X p) σ = midline (dart X q) τ) :
    ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q) := by
  have hs := dartChain_strip X p
  have ht := dartChain_strip X q
  have hn := hp.one_le_hopLen
  have hm := hq.one_le_hopLen
  refine share_of_meet_aux hX htri hs ht hn hm hσ.1 hσ.2 hτ.1 hτ.2 he ?_
  intro l hl j hj _ _ h
  rcases h with h | h
  · apply share_of_eq hX htri hs ht hl hj h
    rcases Nat.lt_or_eq_of_le hl with h1 | h1
    · have a := hs l h1
      rw [h] at a
      exact Or.inl ⟨h1, hq.lt_of_leftStep hj a⟩
    · have a := hs (l - 1) (by omega)
      rw [show l - 1 + 1 = l by omega, h] at a
      exact Or.inr ⟨by omega, (hq.pred hj a).1⟩
  · apply share_of_eq_rev hX htri hs ht hl hj h
    rcases Nat.lt_or_eq_of_le hl with h1 | h1
    · have a := (hs l h1).rev
      rw [h] at a
      exact Or.inl ⟨h1, (hq.pred hj a).1⟩
    · have a := (hs (l - 1) (by omega)).rev
      rw [show l - 1 + 1 = l by omega, h] at a
      exact Or.inr ⟨by omega, hq.lt_of_leftStep hj a⟩

omit hX htri in
/-- Strips that share a rhombus: their edge sets cross a common rhombus of `X`. -/
theorem ShareRhombus.crosses {p q : ℝ² × ℝ²}
    (h : ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q)) :
    ∃ R ∈ Erdos99.rhombi X, Erdos99.Crosses (stripEdges X p) R ∧ Erdos99.Crosses (stripEdges X q) R := by
  obtain ⟨k, hk, l, hl, e⟩ := h
  refine ⟨rhomb (dart X p k) (dart X p (k + 1)), (leftStep_dart hk).1,
    ⟨_, mem_stripEdges.2 ⟨k, hk.le, rfl⟩, ?_⟩, ⟨_, mem_stripEdges.2 ⟨l, hl.le, rfl⟩, ?_⟩⟩
  · intro x hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp [rhomb]
  · intro x hx
    rw [e]
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp [rhomb]

end

/-- A chain is a graph over the axis `c` when all its steps have a positive component along `c`. -/
theorem strictMonoOn_midline (c : ℝ²) (d : ℕ → ℝ² × ℝ²) (m : ℕ)
    (h : ∀ k < m, 0 < inner ℝ c (midpt (d (k + 1)) - midpt (d k))) :
    StrictMonoOn (fun t => inner ℝ c (midline d t)) (Icc 0 (m : ℝ)) := strictMonoOn_curve c _ m h

theorem continuousOn_midline (d : ℕ → ℝ² × ℝ²) (m : ℕ) : ContinuousOn (midline d) (Icc 0 (m : ℝ)) :=
  continuousOn_curve _ m

/- ### The intermediate value argument -/

theorem eq_of_frame {c v w : ℝ²} (hc : ‖c‖ = 1) (h1 : inner ℝ c v = inner ℝ c w) (h2 : cross c v = cross c w) :
    v = w := by
  have h := norm_sq_eq c
  rw [hc] at h
  rw [inner_eq, inner_eq] at h1
  simp only [cross] at h2
  apply ext2
  · linear_combination (v 0 - w 0) * h + c 0 * h1 - c 1 * h2
  · linear_combination (v 1 - w 1) * h + c 1 * h1 + c 0 * h2

theorem continuous_cross_right (c : ℝ²) : Continuous (fun v : ℝ² => cross c v) := by
  have : (fun v : ℝ² => cross c v) = fun v => inner ℝ (J c) v := by
    funext v
    rw [inner_J_left]
  rw [this]
  fun_prop

theorem continuous_inner_right (c : ℝ²) : Continuous (fun v : ℝ² => (inner ℝ c v : ℝ)) := by fun_prop

/-- (b) A curve that starts above the graph of a continuous function and ends below it meets the graph in between. -/
theorem exists_eq_graph {S : ℝ → ℝ²} {σ₀ σ₁ : ℝ} (hσ : σ₀ ≤ σ₁) (hS : ContinuousOn S (Icc σ₀ σ₁)) (c : ℝ²)
    {g : ℝ → ℝ} (hg : Continuous g) (h0 : g (inner ℝ c (S σ₀)) < cross c (S σ₀))
    (h1 : cross c (S σ₁) < g (inner ℝ c (S σ₁))) :
    ∃ σ ∈ Ioo σ₀ σ₁, cross c (S σ) = g (inner ℝ c (S σ)) := by
  have hf : ContinuousOn (fun σ => cross c (S σ) - g (inner ℝ c (S σ))) (Icc σ₀ σ₁) :=
    ((continuous_cross_right c).comp_continuousOn hS).sub
      ((hg.comp (continuous_inner_right c)).comp_continuousOn hS)
  obtain ⟨σ, hσ, h⟩ := intermediate_value_Ioo' hσ hf (show (0 : ℝ) ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨σ, hσ, by simp only at h; linarith⟩

/-- A curve that is a graph over an interval is the graph of a continuous function on the whole line, which goes on with
slope `s` outside. -/
theorem exists_graph_fun {f h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) (hh : ContinuousOn h (Icc a b)) (s : ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t ∈ Icc a b, g (f t) = h t) ∧ (∀ x ≤ f a, g x = h a + s * (x - f a)) ∧
      ∀ x, f b ≤ x → g x = h b + s * (x - f b) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hfab : f a ≤ f b := hm.monotoneOn ha hb hab
  set P : ℝ → ℝ := fun t => max a (min b t) with hP
  have hPc : Continuous P := by fun_prop
  have hPm : ∀ t, P t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hPin : ∀ t ∈ Icc a b, P t = t := fun t ht => by
    simp only [hP]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hPlo : ∀ t ≤ a, P t = a := fun t ht => by
    simp only [hP]; rw [min_eq_right (ht.trans hab), max_eq_left ht]
  have hPhi : ∀ t, b ≤ t → P t = b := fun t ht => by
    simp only [hP]; rw [min_eq_left ht, max_eq_right hab]
  set F : ℝ → ℝ := fun t => f (P t) + (t - P t) with hF
  have hFc : Continuous F := (hf.comp_continuous hPc hPm).add (continuous_id.sub hPc)
  have hFm : StrictMono F := by
    intro t t' htt
    have h1 : P t ≤ P t' := max_le_max le_rfl (min_le_min le_rfl htt.le)
    have h2 : P t' - P t ≤ t' - t := by
      simp only [hP]
      rcases le_total b t with h1 | h1 <;> rcases le_total b t' with h2 | h2 <;>
        rcases le_total a t with h3 | h3 <;> rcases le_total a t' with h4 | h4 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3, h4, hab] <;> linarith
    show f (P t) + (t - P t) < f (P t') + (t' - P t')
    rcases h1.lt_or_eq with h | h
    · have := hm (hPm t) (hPm t') h
      linarith
    · rw [h]; linarith
  have hFin : ∀ t ∈ Icc a b, F t = f t := fun t ht => by
    simp only [hF]; rw [hPin t ht]; ring
  have hFlo : ∀ t ≤ a, F t = f a + (t - a) := fun t ht => by simp only [hF]; rw [hPlo t ht]
  have hFhi : ∀ t, b ≤ t → F t = f b + (t - b) := fun t ht => by simp only [hF]; rw [hPhi t ht]
  have hFs : Function.Surjective F := by
    intro y
    have h1 : F (min a (y - f a + a)) ≤ y := by
      rw [hFlo _ (min_le_left _ _)]
      linarith [min_le_right a (y - f a + a)]
    have h2 : y ≤ F (max b (y - f b + b)) := by
      rw [hFhi _ (le_max_left _ _)]
      linarith [le_max_right b (y - f b + b)]
    exact mem_range_of_exists_le_of_exists_ge hFc ⟨_, h1⟩ ⟨_, h2⟩
  set G := (StrictMono.orderIsoOfSurjective F hFm hFs).symm with hG
  have hGc : Continuous G := G.continuous
  have hGF : ∀ t, G (F t) = t := fun t => StrictMono.orderIsoOfSurjective_symm_apply_self F hFm hFs t
  refine ⟨fun x => h (P (G x)) + s * (min (x - f a) 0 + max (x - f b) 0), ?_, ?_, ?_, ?_⟩
  · have h1 : Continuous fun x => h (P (G x)) := hh.comp_continuous (hPc.comp hGc) (fun x => hPm _)
    exact h1.add (by fun_prop)
  · intro t ht
    have h1 : f a ≤ f t := hm.monotoneOn ha ht ht.1
    have h2 : f t ≤ f b := hm.monotoneOn ht hb ht.2
    have h3 : G (f t) = t := by rw [← hFin t ht]; exact hGF t
    simp only
    rw [h3, hPin t ht, min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro x hx
    have h3 : G x = x - f a + a := by
      rw [← hGF (x - f a + a), hFlo _ (by linarith)]
      congr 1; ring
    simp only
    rw [h3, hPlo _ (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · intro x hx
    have h3 : G x = x - f b + b := by
      rw [← hGF (x - f b + b), hFhi _ (by linarith)]
      congr 1; ring
    simp only
    rw [h3, hPhi _ (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- (b), with `g` the height of `T` itself: `T` is a graph over the axis `c`, `S` stays over it, starts above and ends below. -/
theorem exists_meet_over {S T : ℝ → ℝ²} {σ₀ σ₁ τ₀ τ₁ : ℝ} {c : ℝ²} (hc : ‖c‖ = 1) (hσ : σ₀ ≤ σ₁) (hτ : τ₀ ≤ τ₁)
    (hS : ContinuousOn S (Icc σ₀ σ₁)) (hT : ContinuousOn T (Icc τ₀ τ₁))
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁))
    (hover : ∀ σ ∈ Icc σ₀ σ₁, (inner ℝ c (S σ) : ℝ) ∈ Icc (inner ℝ c (T τ₀) : ℝ) (inner ℝ c (T τ₁)))
    (h0 : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (T τ) : ℝ) = inner ℝ c (S σ₀) → cross c (T τ) < cross c (S σ₀))
    (h1 : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (T τ) : ℝ) = inner ℝ c (S σ₁) → cross c (S σ₁) < cross c (T τ)) :
    ∃ σ ∈ Ioo σ₀ σ₁, ∃ τ ∈ Icc τ₀ τ₁, S σ = T τ := by
  have hx : ContinuousOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁) :=
    (continuous_inner_right c).comp_continuousOn hT
  have hy : ContinuousOn (fun τ => cross c (T τ)) (Icc τ₀ τ₁) := (continuous_cross_right c).comp_continuousOn hT
  obtain ⟨g, hg, hgT, -, -⟩ := exists_graph_fun hτ hx hmono hy 0
  have foot : ∀ σ ∈ Icc σ₀ σ₁, ∃ τ ∈ Icc τ₀ τ₁, (inner ℝ c (T τ) : ℝ) = inner ℝ c (S σ) := fun σ h =>
    intermediate_value_Icc hτ hx (hover σ h)
  obtain ⟨σ, hσ', he⟩ := exists_eq_graph hσ hS c hg
    (by
      obtain ⟨τ, h, e⟩ := foot σ₀ (left_mem_Icc.2 hσ)
      rw [← e, hgT τ h]; exact h0 τ h e)
    (by
      obtain ⟨τ, h, e⟩ := foot σ₁ (right_mem_Icc.2 hσ)
      rw [← e, hgT τ h]; exact h1 τ h e)
  obtain ⟨τ, h, e⟩ := foot σ (Ioo_subset_Icc_self hσ')
  refine ⟨σ, hσ', τ, h, eq_of_frame hc e.symm ?_⟩
  rw [he, ← e, hgT τ h]

/- ### The disk form -/

theorem dist_sq_frame {c : ℝ²} (hc : ‖c‖ = 1) (v o : ℝ²) :
    dist v o ^ 2 = (inner ℝ c v - inner ℝ c o) ^ 2 + (cross c v - cross c o) ^ 2 := by
  have h := norm_sq_eq c
  rw [hc] at h
  rw [dist_sq_eq, inner_eq, inner_eq]
  simp only [cross]
  linear_combination ((v 0 - o 0) ^ 2 + (v 1 - o 1) ^ 2) * h

theorem cross_frame {c : ℝ²} (hc : ‖c‖ = 1) (A B P : ℝ²) :
    cross (B - A) (P - A) = (inner ℝ c B - inner ℝ c A) * (cross c P - cross c A) -
      (cross c B - cross c A) * (inner ℝ c P - inner ℝ c A) := by
  have h := norm_sq_eq c
  rw [hc] at h
  rw [inner_eq, inner_eq, inner_eq]
  simp only [cross, PiLp.sub_apply]
  linear_combination ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) * h

/-- The power of a point of the line `AB` with respect to a circle through `A` and `B`. -/
theorem chord_id {xA yA xB yB u v R l : ℝ} (hA : (xA - u) ^ 2 + (yA - v) ^ 2 = R)
    (hB : (xB - u) ^ 2 + (yB - v) ^ 2 = R) :
    (xA + l * (xB - xA) - u) ^ 2 + (yA + l * (yB - yA) - v) ^ 2 =
      R - l * (1 - l) * ((xB - xA) ^ 2 + (yB - yA) ^ 2) := by
  linear_combination (1 - l) * hA + l * hB

theorem mid_aux {p q l : ℝ} (h1 : q ^ 2 ≤ p ^ 2) (h2 : l ^ 2 ≤ p ^ 2) (h3 : l < p) : q ≤ p := by
  by_contra h
  push Not at h
  have a : q + p ≤ 0 := by
    by_contra h4
    push Not at h4
    nlinarith [mul_pos (sub_pos.2 h) h4]
  have b : 0 ≤ p + l := by
    by_contra h4
    push Not at h4
    nlinarith [mul_pos (sub_pos.2 h3) (neg_pos.2 h4)]
  linarith

/-- (c), first with the sides named: `S` starts on the left of `AB` and ends on the right. -/
theorem exists_meet_disk_aux {S T : ℝ → ℝ²} {σ₀ σ₁ τ₀ τ₁ ρ : ℝ} {o c : ℝ²} (hc : ‖c‖ = 1) (hσ : σ₀ ≤ σ₁)
    (hτ : τ₀ < τ₁) (hS : ContinuousOn S (Icc σ₀ σ₁)) (hT : ContinuousOn T (Icc τ₀ τ₁))
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁))
    (hSd : ∀ σ ∈ Icc σ₀ σ₁, dist (S σ) o ≤ ρ) (hTd : ∀ τ ∈ Icc τ₀ τ₁, dist (T τ) o ≤ ρ)
    (hA : dist (T τ₀) o = ρ) (hB : dist (T τ₁) o = ρ) (hP : dist (S σ₀) o = ρ) (hQ : dist (S σ₁) o = ρ)
    (h0 : 0 < cross (T τ₁ - T τ₀) (S σ₀ - T τ₀)) (h1 : cross (T τ₁ - T τ₀) (S σ₁ - T τ₀) < 0) :
    ∃ σ ∈ Icc σ₀ σ₁, ∃ τ ∈ Icc τ₀ τ₁, S σ = T τ := by
  by_contra hno
  have ha : τ₀ ∈ Icc τ₀ τ₁ := left_mem_Icc.2 hτ.le
  have hb : τ₁ ∈ Icc τ₀ τ₁ := right_mem_Icc.2 hτ.le
  have hx : ContinuousOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁) :=
    (continuous_inner_right c).comp_continuousOn hT
  have hy : ContinuousOn (fun τ => cross c (T τ)) (Icc τ₀ τ₁) := (continuous_cross_right c).comp_continuousOn hT
  have hAB : (inner ℝ c (T τ₀) : ℝ) < inner ℝ c (T τ₁) := hmono ha hb hτ
  rw [cross_frame hc] at h0 h1
  have eA := dist_sq_frame hc (T τ₀) o
  have eB := dist_sq_frame hc (T τ₁) o
  rw [hA] at eA
  rw [hB] at eB
  have hρ : 0 ≤ ρ := hA ▸ dist_nonneg
  set xA : ℝ := inner ℝ c (T τ₀) with hxA
  set xB : ℝ := inner ℝ c (T τ₁) with hxB
  set yA : ℝ := cross c (T τ₀) with hyA
  set yB : ℝ := cross c (T τ₁) with hyB
  have hd : 0 < xB - xA := by linarith
  set s : ℝ := (yB - yA) / (xB - xA) with hs
  have hsd : s * (xB - xA) = yB - yA := div_mul_cancel₀ _ hd.ne'
  obtain ⟨g, hg, hgT, hglo, hghi⟩ := exists_graph_fun hτ.le hx hmono hy s
  -- outside of the chord, the graph of `g` is the line `AB`
  have hghi' : ∀ x, xB ≤ x → g x = yA + s * (x - xA) := fun x h => by
    rw [hghi x h]
    show yB + s * (x - xB) = _
    linear_combination -hsd
  -- a point of the line
  have line : ∀ x : ℝ, (x - (inner ℝ c o : ℝ)) ^ 2 + (yA + s * (x - xA) - cross c o) ^ 2 =
      ρ ^ 2 - (x - xA) * (xB - x) * (1 + s ^ 2) := by
    intro x
    have h := chord_id (l := (x - xA) / (xB - xA)) eA.symm eB.symm
    have e1 : (x - xA) / (xB - xA) * (xB - xA) = x - xA := div_mul_cancel₀ _ hd.ne'
    have e2 : (x - xA) / (xB - xA) * (yB - yA) = s * (x - xA) := by rw [hs]; ring
    have e3 : (x - xA) / (xB - xA) * (1 - (x - xA) / (xB - xA)) * ((xB - xA) ^ 2 + (yB - yA) ^ 2) =
        (x - xA) * (xB - x) * (1 + s ^ 2) := by
      rw [← hsd]
      field_simp
      ring
    rw [e1, e2, e3] at h
    rw [← h]; ring
  have foot : ∀ x ∈ Icc xA xB, ∃ τ ∈ Icc τ₀ τ₁, (inner ℝ c (T τ) : ℝ) = x := fun x h =>
    intermediate_value_Icc hτ.le hx h
  -- the end of `S` on the left lies above the graph
  have start : g (inner ℝ c (S σ₀)) < cross c (S σ₀) := by
    have hl : yA + s * ((inner ℝ c (S σ₀) : ℝ) - xA) < cross c (S σ₀) := by
      by_contra hcon
      push Not at hcon
      have h2 : (xB - xA) * (cross c (S σ₀) - yA) ≤ (xB - xA) * (s * ((inner ℝ c (S σ₀) : ℝ) - xA)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd.le
      have h3 : (xB - xA) * (s * ((inner ℝ c (S σ₀) : ℝ) - xA)) = (yB - yA) * ((inner ℝ c (S σ₀) : ℝ) - xA) := by
        rw [← hsd]; ring
      linarith
    rcases le_total (inner ℝ c (S σ₀) : ℝ) xA with h | h
    · rw [hglo _ h]; exact hl
    rcases le_total xB (inner ℝ c (S σ₀) : ℝ) with h' | h'
    · rw [hghi' _ h']; exact hl
    obtain ⟨τ, hτm, e⟩ := foot _ ⟨h, h'⟩
    have eP := dist_sq_frame hc (S σ₀) o
    have eT := dist_sq_frame hc (T τ) o
    have dT : dist (T τ) o ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg (hTd τ hτm) 2
    have hL := line (inner ℝ c (S σ₀))
    rw [hP] at eP
    rw [e] at eT
    have hpos : 0 ≤ ((inner ℝ c (S σ₀) : ℝ) - xA) * (xB - inner ℝ c (S σ₀)) * (1 + s ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hle := mid_aux (p := cross c (S σ₀) - cross c o) (q := cross c (T τ) - cross c o)
      (l := yA + s * ((inner ℝ c (S σ₀) : ℝ) - xA) - cross c o) (by linarith) (by linarith) (by linarith)
    rw [← e, hgT τ hτm]
    refine lt_of_le_of_ne (by linarith) fun h2 => hno ⟨σ₀, left_mem_Icc.2 hσ, τ, hτm, eq_of_frame hc e.symm h2.symm⟩
  have stop : cross c (S σ₁) < g (inner ℝ c (S σ₁)) := by
    have hl : cross c (S σ₁) < yA + s * ((inner ℝ c (S σ₁) : ℝ) - xA) := by
      by_contra hcon
      push Not at hcon
      have h2 : (xB - xA) * (s * ((inner ℝ c (S σ₁) : ℝ) - xA)) ≤ (xB - xA) * (cross c (S σ₁) - yA) :=
        mul_le_mul_of_nonneg_left (by linarith) hd.le
      have h3 : (xB - xA) * (s * ((inner ℝ c (S σ₁) : ℝ) - xA)) = (yB - yA) * ((inner ℝ c (S σ₁) : ℝ) - xA) := by
        rw [← hsd]; ring
      linarith
    rcases le_total (inner ℝ c (S σ₁) : ℝ) xA with h | h
    · rw [hglo _ h]; exact hl
    rcases le_total xB (inner ℝ c (S σ₁) : ℝ) with h' | h'
    · rw [hghi' _ h']; exact hl
    obtain ⟨τ, hτm, e⟩ := foot _ ⟨h, h'⟩
    have eP := dist_sq_frame hc (S σ₁) o
    have eT := dist_sq_frame hc (T τ) o
    have dT : dist (T τ) o ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg (hTd τ hτm) 2
    have hL := line (inner ℝ c (S σ₁))
    rw [hQ] at eP
    rw [e] at eT
    have hpos : 0 ≤ ((inner ℝ c (S σ₁) : ℝ) - xA) * (xB - inner ℝ c (S σ₁)) * (1 + s ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hle := mid_aux (p := -(cross c (S σ₁) - cross c o)) (q := -(cross c (T τ) - cross c o))
      (l := -(yA + s * ((inner ℝ c (S σ₁) : ℝ) - xA) - cross c o))
      (by rw [neg_sq, neg_sq]; linarith) (by rw [neg_sq, neg_sq]; linarith) (by linarith)
    rw [← e, hgT τ hτm]
    refine lt_of_le_of_ne (by linarith) fun h2 => hno ⟨σ₁, right_mem_Icc.2 hσ, τ, hτm, eq_of_frame hc e.symm h2⟩
  obtain ⟨σ, hσ', he⟩ := exists_eq_graph hσ hS c hg start stop
  have hσm := Ioo_subset_Icc_self hσ'
  -- outside of the chord the line leaves the disk
  have out : ∀ x : ℝ, x = inner ℝ c (S σ) → (x < xA ∨ xB < x) → cross c (S σ) = yA + s * (x - xA) → False := by
    intro x hx' h h2
    have eP := dist_sq_frame hc (S σ) o
    have dS : dist (S σ) o ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg (hSd σ hσm) 2
    rw [← hx', h2, line x] at eP
    have h3 : (x - xA) * (xB - x) < 0 := by
      rcases h with h | h
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have h4 : (x - xA) * (xB - x) * (1 + s ^ 2) < 0 := mul_neg_of_neg_of_pos h3 (by positivity)
    linarith
  rcases lt_or_ge (inner ℝ c (S σ) : ℝ) xA with h | h
  · exact out _ rfl (Or.inl h) (by rw [he, hglo _ h.le])
  rcases lt_or_ge xB (inner ℝ c (S σ) : ℝ) with h' | h'
  · exact out _ rfl (Or.inr h') (by rw [he, hghi' _ h'.le])
  obtain ⟨τ, hτm, e⟩ := foot _ ⟨h, h'⟩
  exact hno ⟨σ, hσm, τ, hτm, eq_of_frame hc e.symm (by rw [he, ← e, hgT τ hτm])⟩

/-- (c) In the closed disk about `o` of radius `ρ`: `T` is a graph over the axis `c` with both ends `A`, `B` on the circle,
`S` has both ends on the circle, strictly on different sides of the line `AB`. Then the curves meet. -/
theorem exists_meet_disk {S T : ℝ → ℝ²} {σ₀ σ₁ τ₀ τ₁ ρ : ℝ} {o c : ℝ²} (hc : ‖c‖ = 1) (hσ : σ₀ ≤ σ₁)
    (hτ : τ₀ < τ₁) (hS : ContinuousOn S (Icc σ₀ σ₁)) (hT : ContinuousOn T (Icc τ₀ τ₁))
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁))
    (hSd : ∀ σ ∈ Icc σ₀ σ₁, dist (S σ) o ≤ ρ) (hTd : ∀ τ ∈ Icc τ₀ τ₁, dist (T τ) o ≤ ρ)
    (hA : dist (T τ₀) o = ρ) (hB : dist (T τ₁) o = ρ) (hP : dist (S σ₀) o = ρ) (hQ : dist (S σ₁) o = ρ)
    (hside : cross (T τ₁ - T τ₀) (S σ₀ - T τ₀) * cross (T τ₁ - T τ₀) (S σ₁ - T τ₀) < 0) :
    ∃ σ ∈ Icc σ₀ σ₁, ∃ τ ∈ Icc τ₀ τ₁, S σ = T τ := by
  rcases mul_neg_iff.1 hside with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact exists_meet_disk_aux hc hσ hτ hS hT hmono hSd hTd hA hB hP hQ h0 h1
  · -- run `S` backwards
    have hmem : ∀ σ ∈ Icc σ₀ σ₁, σ₀ + σ₁ - σ ∈ Icc σ₀ σ₁ := fun σ h => ⟨by linarith [h.2], by linarith [h.1]⟩
    have e0 : σ₀ + σ₁ - σ₀ = σ₁ := by ring
    have e1 : σ₀ + σ₁ - σ₁ = σ₀ := by ring
    obtain ⟨σ, h, τ, h', e⟩ := exists_meet_disk_aux (S := fun σ => S (σ₀ + σ₁ - σ)) hc hσ hτ
      (hS.comp (by fun_prop) hmem) hT hmono (fun σ h => hSd _ (hmem σ h)) hTd hA hB
      (by simp only [e0]; exact hQ) (by simp only [e1]; exact hP)
      (by simp only [e0]; exact h1) (by simp only [e1]; exact h0)
    exact ⟨_, hmem σ h, τ, h', e⟩

/- ### X1 for strips and pieces of strips -/

section
variable (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri

/-- X1 (b): `s` runs from above the graph of `g` to below it, and the points of `s` on the graph are points of `t`. -/
theorem DartChain.share_of_graph {s t : ℕ → ℝ² × ℝ²} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hm : 1 ≤ m) {σ₀ σ₁ : ℝ} (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ n) (c : ℝ²) {g : ℝ → ℝ} (hg : Continuous g)
    (hon : ∀ σ ∈ Icc σ₀ σ₁, cross c (midline s σ) = g (inner ℝ c (midline s σ)) →
      ∃ τ ∈ Icc 0 (m : ℝ), midline s σ = midline t τ)
    (hstart : g (inner ℝ c (midline s σ₀)) < cross c (midline s σ₀))
    (hstop : cross c (midline s σ₁) < g (inner ℝ c (midline s σ₁))) : ShareRhombus s n t m := by
  obtain ⟨σ, h, e⟩ := exists_eq_graph hσ ((continuousOn_midline s n).mono (Icc_subset_Icc h0 h1)) c hg hstart hstop
  obtain ⟨τ, hτ, e'⟩ := hon σ (Ioo_subset_Icc_self h) e
  exact hs.share_of_meet hX htri ht hm (h0.trans_lt h.1) (h.2.trans_le h1) hτ.1 hτ.2 e'

/-- X1 (b), with the height of `t` itself: `t` on `[τ₀, τ₁]` is a graph over the axis `c`, `s` on `[σ₀, σ₁]` stays over it,
starts above and ends below. -/
theorem DartChain.share_of_over {s t : ℕ → ℝ² × ℝ²} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hm : 1 ≤ m) {σ₀ σ₁ τ₀ τ₁ : ℝ} (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ n) (h0' : 0 ≤ τ₀) (hτ : τ₀ ≤ τ₁)
    (h1' : τ₁ ≤ m) {c : ℝ²} (hc : ‖c‖ = 1)
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (midline t τ) : ℝ)) (Icc τ₀ τ₁))
    (hover : ∀ σ ∈ Icc σ₀ σ₁,
      (inner ℝ c (midline s σ) : ℝ) ∈ Icc (inner ℝ c (midline t τ₀) : ℝ) (inner ℝ c (midline t τ₁)))
    (hstart : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (midline t τ) : ℝ) = inner ℝ c (midline s σ₀) →
      cross c (midline t τ) < cross c (midline s σ₀))
    (hstop : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (midline t τ) : ℝ) = inner ℝ c (midline s σ₁) →
      cross c (midline s σ₁) < cross c (midline t τ)) : ShareRhombus s n t m := by
  obtain ⟨σ, h, τ, h', e⟩ := exists_meet_over hc hσ hτ ((continuousOn_midline s n).mono (Icc_subset_Icc h0 h1))
    ((continuousOn_midline t m).mono (Icc_subset_Icc h0' h1')) hmono hover hstart hstop
  exact hs.share_of_meet hX htri ht hm (h0.trans_lt h.1) (h.2.trans_le h1) (h0'.trans h'.1) (h'.2.trans h1') e

/-- X1 (c) for pieces of strips. An end of the piece `[σ₀, σ₁]` that is an end of the whole chain `s` must not lie on `t`. -/
theorem DartChain.share_of_disk {s t : ℕ → ℝ² × ℝ²} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hm : 1 ≤ m) {σ₀ σ₁ τ₀ τ₁ ρ : ℝ} (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ n) (h0' : 0 ≤ τ₀) (hτ : τ₀ < τ₁)
    (h1' : τ₁ ≤ m) {o c : ℝ²} (hc : ‖c‖ = 1)
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (midline t τ) : ℝ)) (Icc τ₀ τ₁))
    (hSd : ∀ σ ∈ Icc σ₀ σ₁, dist (midline s σ) o ≤ ρ) (hTd : ∀ τ ∈ Icc τ₀ τ₁, dist (midline t τ) o ≤ ρ)
    (hA : dist (midline t τ₀) o = ρ) (hB : dist (midline t τ₁) o = ρ)
    (hP : dist (midline s σ₀) o = ρ) (hQ : dist (midline s σ₁) o = ρ)
    (hside : cross (midline t τ₁ - midline t τ₀) (midline s σ₀ - midline t τ₀) *
      cross (midline t τ₁ - midline t τ₀) (midline s σ₁ - midline t τ₀) < 0)
    (hend0 : σ₀ = 0 → ∀ τ ∈ Icc τ₀ τ₁, midline s σ₀ ≠ midline t τ)
    (hend1 : σ₁ = n → ∀ τ ∈ Icc τ₀ τ₁, midline s σ₁ ≠ midline t τ) : ShareRhombus s n t m := by
  obtain ⟨σ, h, τ, h', e⟩ := exists_meet_disk hc hσ hτ ((continuousOn_midline s n).mono (Icc_subset_Icc h0 h1))
    ((continuousOn_midline t m).mono (Icc_subset_Icc h0' h1')) hmono hSd hTd hA hB hP hQ hside
  have p0 : 0 < σ := by
    refine lt_of_le_of_ne (h0.trans h.1) fun h2 => ?_
    have e0 : σ₀ = 0 := le_antisymm (h2 ▸ h.1) h0
    exact hend0 e0 τ h' (by rw [e0, h2]; exact e)
  have p1 : σ < n := by
    refine lt_of_le_of_ne (h.2.trans h1) fun h2 => ?_
    have e1 : σ₁ = n := le_antisymm h1 (h2 ▸ h.2)
    exact hend1 e1 τ h' (by rw [e1, ← h2]; exact e)
  exact hs.share_of_meet hX htri ht hm p0 p1 (h0'.trans h'.1) (h'.2.trans h1') e

/-- X1 (b) for whole strips. -/
theorem IsStrip.share_of_over {p q : ℝ² × ℝ²} (hq : IsStrip X q) {σ₀ σ₁ τ₀ τ₁ : ℝ}
    (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ hopLen X p) (h0' : 0 ≤ τ₀) (hτ : τ₀ ≤ τ₁)
    (h1' : τ₁ ≤ hopLen X q) {c : ℝ²} (hc : ‖c‖ = 1)
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (midline (dart X q) τ) : ℝ)) (Icc τ₀ τ₁))
    (hover : ∀ σ ∈ Icc σ₀ σ₁, (inner ℝ c (midline (dart X p) σ) : ℝ) ∈
      Icc (inner ℝ c (midline (dart X q) τ₀) : ℝ) (inner ℝ c (midline (dart X q) τ₁)))
    (hstart : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (midline (dart X q) τ) : ℝ) = inner ℝ c (midline (dart X p) σ₀) →
      cross c (midline (dart X q) τ) < cross c (midline (dart X p) σ₀))
    (hstop : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (midline (dart X q) τ) : ℝ) = inner ℝ c (midline (dart X p) σ₁) →
      cross c (midline (dart X p) σ₁) < cross c (midline (dart X q) τ)) :
    ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q) :=
  (dartChain_strip X p).share_of_over hX htri (dartChain_strip X q) hq.one_le_hopLen h0 hσ h1 h0' hτ h1' hc hmono
    hover hstart hstop

/-- X1 (c) for whole strips: no condition on the ends. -/
theorem IsStrip.share_of_disk {p q : ℝ² × ℝ²} (hp : IsStrip X p) (hq : IsStrip X q) {σ₀ σ₁ τ₀ τ₁ ρ : ℝ}
    (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ hopLen X p) (h0' : 0 ≤ τ₀) (hτ : τ₀ < τ₁)
    (h1' : τ₁ ≤ hopLen X q) {o c : ℝ²} (hc : ‖c‖ = 1)
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (midline (dart X q) τ) : ℝ)) (Icc τ₀ τ₁))
    (hSd : ∀ σ ∈ Icc σ₀ σ₁, dist (midline (dart X p) σ) o ≤ ρ)
    (hTd : ∀ τ ∈ Icc τ₀ τ₁, dist (midline (dart X q) τ) o ≤ ρ)
    (hA : dist (midline (dart X q) τ₀) o = ρ) (hB : dist (midline (dart X q) τ₁) o = ρ)
    (hP : dist (midline (dart X p) σ₀) o = ρ) (hQ : dist (midline (dart X p) σ₁) o = ρ)
    (hside : cross (midline (dart X q) τ₁ - midline (dart X q) τ₀) (midline (dart X p) σ₀ - midline (dart X q) τ₀) *
      cross (midline (dart X q) τ₁ - midline (dart X q) τ₀) (midline (dart X p) σ₁ - midline (dart X q) τ₀) < 0) :
    ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q) := by
  obtain ⟨σ, h, τ, h', e⟩ := exists_meet_disk hc hσ hτ
    ((continuousOn_midline (dart X p) (hopLen X p)).mono (Icc_subset_Icc h0 h1))
    ((continuousOn_midline (dart X q) (hopLen X q)).mono (Icc_subset_Icc h0' h1')) hmono hSd hTd hA hB hP hQ hside
  exact hp.share_of_meet hX htri hq ⟨h0.trans h.1, h.2.trans h1⟩ ⟨h0'.trans h'.1, h'.2.trans h1'⟩ e

end

end

end E99Hoop.SecOne
