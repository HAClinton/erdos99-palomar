module

public import E99Hoop.Cut.Good

@[expose] public section

/-!
# The cut 3: the lower edges of `𝒯⁺` are the steps of the path (Lemma 3.9 (a); Lean push HCUT)

- `tri_of_edge`: a triangle on the left of `(y, y')`, `y` and `y'` the partners of a good site `a` and of a site `b`, is the lattice triangle on `(a, b)`:
  `a`, `b` are at distance 1 and the third corner is the partner of the third corner `a + rot (π / 3) (b - a)`.
- `mem_lowEdges_of_step`: if `(a, b)` is a step between good sites of level at most `c`, far from the ends of the column, with the site on its left above the
  line and the site on its right below, then the partners of `a` and `b` form a lower edge of `𝒯⁺`.
- `step_of_mem_lowEdges`: conversely a lower edge between partners of good sites comes from such a step.
- `card_bad_steps_le`, `card_bad_edges_le`: the steps and the edges near `B` or near the ends of the column are at most `C (|B| + 1)`.
- `GoodLevel.edges`: **part (a)**: at a good level the steps of the path and the lower edges of `𝒯⁺` are matched one to one, but for `C (|B| + 1)` of each.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/- ### Steps of the lattice -/

/-- The next neighbour is a turn by 60°. -/
theorem nbr_succ (θ : ℝ) (a : ℝ²) (k : ℕ) : nbr θ a (k + 1) = a + rot (π / 3) (nbr θ a k - a) := by
  rw [nbr, nbr, add_sub_cancel_left, rot_e]
  congr 2
  push_cast
  ring

/-- The third corner on the right of `(a, b)` is the third corner on the left of `(b, a)`. -/
theorem apex_rev (a b : ℝ²) : a + rot (-(π / 3)) (b - a) = b + rot (π / 3) (a - b) := by
  apply ext2 <;>
    simp only [rot, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, J_zero_coord, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three] <;> ring

namespace Cut

variable {Q : Cut} {Y B : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

theorem abs_ps_near (a b : ℝ²) : |Q.ps a| ≤ |Q.ps b| + dist a b := by
  have h1 : |Q.ps a - Q.ps b| ≤ dist a b := abs_pos_sub_le _ _ _ _
  have h2 := abs_sub_abs_le_abs_sub (Q.ps a) (Q.ps b)
  linarith

/-- A step is a neighbour. -/
theorem exists_nbr {a b : ℝ²} (ha : a ∈ Q.lat) (hb : b ∈ Q.lat) (h : dist a b = 1) :
    ∃ k : ℕ, k < 6 ∧ b = nbr Q.θ a k ∧ a + rot (π / 3) (b - a) = nbr Q.θ a (k + 1) := by
  obtain ⟨k, hk, h1⟩ := exists_e_of_mem_latVec (sub_mem_latVec hb ha) (by rw [← dist_eq_norm, dist_comm]; exact h)
  have h2 : b = nbr Q.θ a k := by rw [nbr, ← h1, add_sub_cancel]
  exact ⟨k, hk, h2, by rw [nbr_succ, ← h2]⟩

/-- Points of `Y` with the same partner are equal. -/
theorem point_unique (hs : Sep (Y : Set ℝ²)) (hσ : Q.σ ≤ 1 / 100) {p q a : ℝ²} (hp : p ∈ Y) (hq : q ∈ Y) (h1 : dist p a ≤ Q.σ)
    (h2 : dist q a ≤ Q.σ) : p = q := by
  refine hs.eq_of_dist_lt (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) ?_
  have := dist_triangle_right p q a
  linarith

/-- The triangle on the left of an edge at a good site. -/
theorem tri_of_edge (hd : IsDelaunay Y 𝒯) {a b y y' d : ℝ²} {T : Finset ℝ²} (ha : Q.Good Y 𝒯 a) (hb : b ∈ Q.lat) (hT : T ∈ 𝒯)
    (h : TriOf T y y' d) (hy : dist y a ≤ Q.σ) (hy' : dist y' b ≤ Q.σ) :
    dist a b = 1 ∧ a + rot (π / 3) (b - a) ∈ Q.lat ∧ dist d (a + rot (π / 3) (b - a)) ≤ Q.σ := by
  obtain ⟨-, k, -, p, q, h1, h2, h3⟩ := ha.tri hd hy hT h.ha
  obtain ⟨rfl, rfl⟩ := h.unique_first h1
  have h4 : b = nbr Q.θ a k := partner_unique ha.mat.small hb (ha.nbr_mem k) hy' h2
  rw [nbr_succ, ← h4] at h3
  refine ⟨by rw [h4, dist_comm, dist_nbr], ?_, h3⟩
  have h5 := ha.nbr_mem (k + 1)
  rwa [nbr_succ, ← h4] at h5

/-- **A step of the path gives a lower edge.** -/
theorem mem_lowEdges_of_step (h : Q.GoodLevel Y 𝒯 B) {a b y y' : ℝ²} (ha : Q.Good Y 𝒯 a) (hb : Q.Good Y 𝒯 b) (hab : dist a b = 1)
    (hla : Q.lv a ≤ Q.c) (hlb : Q.lv b ≤ Q.c) (hup : Q.c < Q.lv (a + rot (π / 3) (b - a))) (hdn : Q.lv (a + rot (-(π / 3)) (b - a)) < Q.c)
    (hpa : |Q.ps a| ≤ Q.ℓ / 2 - 4) (hyY : y ∈ Y) (hyY' : y' ∈ Y) (hy : dist y a ≤ Q.σ) (hy' : dist y' b ≤ Q.σ) :
    (y, y') ∈ Q.lowEdges 𝒯 := by
  have hσ := h.σ1
  have ny : ¬ Q.Above y := fun hA => absurd ((above_iff hσ ha.site hy).1 hA) (not_lt.2 hla)
  have ny' : ¬ Q.Above y' := fun hA => absurd ((above_iff hσ hb.site hy').1 hA) (not_lt.2 hlb)
  refine mem_lowEdges.2 ⟨(h.del.mem_bdry up_subset).2 ⟨?_, ?_⟩, ny, ny'⟩
  · obtain ⟨k, -, hk, hk1⟩ := exists_nbr ha.site hb.site hab
    obtain ⟨T, hT, hA, p, q, h1, h2, h3⟩ := ha.six h.del hyY hy k
    rw [← hk] at h2
    rw [← hk1] at h3
    have hp : p = y' := point_unique h.sep hσ ((h.del.triple T hT).1 h1.hb) hyY' h2 hy'
    subst hp
    have hq : Q.Above q := (above_iff hσ (by rw [hk1]; exact ha.nbr_mem _) h3).2 hup
    refine ⟨T, mem_up.2 ⟨hT, hA, ?_, q, h1.hc, hq⟩, q, h1⟩
    have h4 := hA.dist_le_two_of_mem (centroid_mem (h.del.triple T hT).2.1) (subset_convexHull ℝ _ (Finset.mem_coe.2 h1.ha))
    have h5 := abs_ps_near (Q := Q) (centroid T) y
    have h6 := abs_ps_near (Q := Q) y a
    change |Q.ps (centroid T)| ≤ Q.ℓ / 2
    linarith
  · intro T hT d hTd hTu
    have h1 := tri_of_edge h.del hb ha.site hT hTd hy' hy
    rw [← apex_rev] at h1
    obtain ⟨-, -, -, p, hp, hpA⟩ := mem_up.1 hTu
    rcases hTd.mem_iff.1 hp with rfl | rfl | rfl
    · exact ny' hpA
    · exact ny hpA
    · exact absurd ((above_iff hσ h1.2.1 h1.2.2).1 hpA) (not_lt.2 hdn.le)

/-- **A lower edge between partners of good sites comes from a step.** -/
theorem step_of_mem_lowEdges (h : Q.GoodLevel Y 𝒯 B) {a b : ℝ²} {x : ℝ² × ℝ²} (hx : x ∈ Q.lowEdges 𝒯) (ha : Q.Good Y 𝒯 a) (hb : b ∈ Q.lat)
    (h1 : dist x.1 a ≤ Q.σ) (h2 : dist x.2 b ≤ Q.σ) : dist a b = 1 ∧ Q.c < Q.lv (a + rot (π / 3) (b - a)) := by
  obtain ⟨hx, n1, n2⟩ := mem_lowEdges.1 hx
  obtain ⟨⟨T, hT, d, hTd⟩, -⟩ := (h.del.mem_bdry up_subset).1 hx
  obtain ⟨k1, k2, k3⟩ := tri_of_edge h.del ha hb (up_subset hT) hTd h1 h2
  obtain ⟨-, -, -, p, hp, hpA⟩ := mem_up.1 hT
  refine ⟨k1, ?_⟩
  rcases hTd.mem_iff.1 hp with rfl | rfl | rfl
  · exact absurd hpA n1
  · exact absurd hpA n2
  · exact (above_iff h.σ1 k2 k3).1 hpA

/- ### The path -/

/-- Positions grow along the path. -/
theorem TopPath.ps_lt {z : ℕ → ℝ²} {m : ℕ} (hz : Q.TopPath z m) {i j : ℕ} (hij : i < j) (hj : j ≤ m) : Q.ps (z i) < Q.ps (z j) := by
  induction j, hij using Nat.le_induction with
  | base => linarith [hz.forth i (by omega)]
  | succ n hn ih => linarith [ih (by omega), hz.forth n (by omega)]

theorem TopPath.inj {z : ℕ → ℝ²} {m : ℕ} (hz : Q.TopPath z m) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (h : z i = z j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd (hz.ps_lt h1 hj) (by rw [h]; exact lt_irrefl _)
  · exact h1
  · exact absurd (hz.ps_lt h1 hi) (by rw [h]; exact lt_irrefl _)

theorem TopPath.abs_ps {z : ℕ → ℝ²} {m : ℕ} (hz : Q.TopPath z m) {j : ℕ} (hj : j ≤ m) : |Q.ps (z j)| ≤ Q.ℓ / 2 := by
  have h1 : Q.ps (z 0) ≤ Q.ps (z j) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact le_rfl
    · exact (hz.ps_lt h hj).le
  have h2 : Q.ps (z j) ≤ Q.ps (z m) := by
    rcases hj.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hz.ps_lt h le_rfl).le
  exact abs_le.2 ⟨by linarith [hz.first.1], by linarith [hz.last.2]⟩

/-- Few points near the two ends of the column and near the line. -/
theorem card_ends_le {S : Finset ℝ²} (hS : Sep (S : Set ℝ²)) (h : ∀ z ∈ S, |Q.lv z - Q.c| ≤ 6 ∧ |Q.ps z| ≤ Q.ℓ / 2 + 4 ∧ Q.ℓ / 2 - 7 ≤ |Q.ps z|) :
    (S.card : ℝ) ≤ 1350 := by
  classical
  have h1 : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ((S.filter fun z => |Q.ps z - s * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2).card : ℝ) ≤ (4 * (11 / 2) + 3) * (4 * 6 + 3) := by
    intro s _
    refine card_sep_rect_le (hS.mono (by exact_mod_cast Finset.filter_subset _ _)) Q.z₀ Q.φ (p₀ := s * (Q.ℓ / 2 - 3 / 2)) (l₀ := Q.c)
      (by norm_num) (by norm_num) fun z hz => ?_
    obtain ⟨hz, h2⟩ := Finset.mem_filter.1 hz
    exact ⟨h2, (h z hz).1⟩
  have h2 : S ⊆ (S.filter fun z => |Q.ps z - 1 * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2) ∪ S.filter fun z => |Q.ps z - (-1) * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2 := by
    intro z hz
    obtain ⟨-, h3, h4⟩ := h z hz
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_total 0 (Q.ps z) with h5 | h5
    · rw [abs_of_nonneg h5] at h3 h4
      exact Or.inl ⟨hz, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_nonpos h5] at h3 h4
      exact Or.inr ⟨hz, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h3 : (S.card : ℝ) ≤ ((S.filter fun z => |Q.ps z - 1 * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2).card : ℝ) +
      ((S.filter fun z => |Q.ps z - (-1) * (Q.ℓ / 2 - 3 / 2)| ≤ 11 / 2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  linarith [h1 1 (Or.inl rfl), h1 (-1) (Or.inr rfl)]

/-- The sites of the path that are in `B` or near an end. -/
theorem card_bad_sites_le {z : ℕ → ℝ²} {m : ℕ} (hz : Q.TopPath z m) {S : Finset ℕ}
    (h : ∀ j ∈ S, j ≤ m ∧ (z j ∈ B ∨ Q.ℓ / 2 - 4 < |Q.ps (z j)|)) : (S.card : ℝ) ≤ B.card + 1350 := by
  classical
  have h1 : (S.image z).card = S.card :=
    Finset.card_image_of_injOn fun i hi j hj hij => hz.inj (h i hi).1 (h j hj).1 hij
  have h2 : ((((S.image z).filter fun x => x ∉ B).card : ℕ) : ℝ) ≤ 1350 := by
    refine card_ends_le (Q := Q) ((sep_unitLattice Q.θ Q.o).mono ?_) ?_
    · intro x hx
      obtain ⟨hx, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact hz.site j (h j hj).1
    · intro x hx
      obtain ⟨hx, hxB⟩ := Finset.mem_filter.1 hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hjm, h3⟩ := h j hj
      have h4 := hz.level j hjm
      have h5 := hz.abs_ps hjm
      have h6 := h3.resolve_left hxB
      exact ⟨abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩, by linarith, by linarith⟩
  have h3 : ((S.image z).filter fun x => x ∈ B).card ≤ B.card := Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
  have h4 := Finset.card_filter_add_card_filter_not (s := S.image z) (fun x => x ∈ B)
  rw [← h1, ← h4]
  push_cast
  have h5 : (((S.image z).filter fun x => x ∈ B).card : ℝ) ≤ B.card := by exact_mod_cast h3
  linarith

/-- The lower edges with an end near `B` or near an end of the column. -/
theorem card_bad_edges_le (h : Q.GoodLevel Y 𝒯 B) {S : Finset (ℝ² × ℝ²)} (hS : S ⊆ Q.lowEdges 𝒯)
    (hb : ∀ x ∈ S, ∃ v, (v = x.1 ∨ v = x.2) ∧ ((∃ b ∈ B, dist v b ≤ 2) ∨ Q.ℓ / 2 - 5 < |Q.ps v|)) :
    (S.card : ℝ) ≤ 121 * (361 * B.card + 1350) := by
  classical
  have key : ∀ x ∈ S, x.1 ∈ Y ∧ x.2 ∈ Y ∧ dist x.1 x.2 ≤ 2 ∧ |Q.lv x.1 - Q.c| ≤ 6 ∧ |Q.ps x.1| ≤ Q.ℓ / 2 + 4 := by
    intro x hx
    obtain ⟨hx, n1, n2⟩ := mem_lowEdges.1 (hS hx)
    obtain ⟨⟨T, hT, d, hTd⟩, -⟩ := (h.del.mem_bdry up_subset).1 hx
    have hsub := (h.del.triple T (up_subset hT)).1
    exact ⟨hsub hTd.ha, hsub hTd.hb, (mem_up.1 hT).2.1.dist_le_two hTd.ha hTd.hb,
      h.lv_near hT hTd.ha n1 (subset_convexHull ℝ _ (Finset.mem_coe.2 hTd.ha))⟩
  have hfib : ∀ p ∈ S.image Prod.fst, (S.filter fun x => x.1 = p).card ≤ 121 := by
    intro p _
    have e1 : ((S.filter fun x => x.1 = p).image Prod.snd).card = (S.filter fun x => x.1 = p).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      exact Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hxy
    rw [← e1]
    have e2 : (((S.filter fun x => x.1 = p).image Prod.snd).card : ℝ) ≤ (4 * 2 + 3) * (4 * 2 + 3) := by
      refine card_ball_le (b := p) (h.sep.mono ?_) (by norm_num) ?_
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
        exact Finset.mem_coe.2 (key x (Finset.mem_filter.1 hx).1).2.1
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨hxS, hxp⟩ := Finset.mem_filter.1 hx
        rw [dist_comm, ← hxp]
        exact (key x hxS).2.2.1
    have e3 : (((S.filter fun x => x.1 = p).image Prod.snd).card : ℝ) ≤ (121 : ℕ) := e2.trans (by norm_num)
    exact_mod_cast e3
  have h1 := Finset.card_le_mul_card_image S 121 hfib
  have hsepP : Sep ((S.image Prod.fst : Finset ℝ²) : Set ℝ²) := by
    refine h.sep.mono fun q hq => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    exact Finset.mem_coe.2 (key x hx).1
  have h2 : (((S.image Prod.fst).filter fun p => ∃ b ∈ B, dist p b ≤ 4).card : ℝ) ≤ (4 * 4 + 3) * (4 * 4 + 3) * B.card :=
    card_near_le (hsepP.mono (by exact_mod_cast Finset.filter_subset _ _)) (by norm_num) fun p hp => (Finset.mem_filter.1 hp).2
  have h3 : (((S.image Prod.fst).filter fun p => ¬ ∃ b ∈ B, dist p b ≤ 4).card : ℝ) ≤ 1350 := by
    refine card_ends_le (Q := Q) (hsepP.mono (by exact_mod_cast Finset.filter_subset _ _)) fun p hp => ?_
    obtain ⟨hp, hpB⟩ := Finset.mem_filter.1 hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨-, -, k1, k2, k3⟩ := key x hx
    refine ⟨k2, k3, ?_⟩
    obtain ⟨v, hv, h4⟩ := hb x hx
    have h5 : dist x.1 v ≤ 2 := by
      rcases hv with rfl | rfl
      · rw [dist_self]; norm_num
      · exact k1
    rcases h4 with ⟨b, hbB, h6⟩ | h6
    · exact absurd ⟨b, hbB, by linarith [dist_triangle x.1 v b]⟩ hpB
    · have h7 := abs_ps_near (Q := Q) v x.1
      rw [dist_comm] at h7
      linarith
  have h4 := Finset.card_filter_add_card_filter_not (s := S.image Prod.fst) (fun p => ∃ b ∈ B, dist p b ≤ 4)
  have h5 : (S.card : ℝ) ≤ 121 * ((S.image Prod.fst).card : ℝ) := by exact_mod_cast h1
  have h6 : ((S.image Prod.fst).card : ℝ) = (((S.image Prod.fst).filter fun p => ∃ b ∈ B, dist p b ≤ 4).card : ℝ) +
      (((S.image Prod.fst).filter fun p => ¬ ∃ b ∈ B, dist p b ≤ 4).card : ℝ) := by exact_mod_cast h4.symm
  linarith

/- ### Part (a) -/

/-- **Lemma 3.9 (a) at a good level.** The path is any `TopPath` that contains every low step of the column with its left site above the line
(first hypothesis) and has the sites on its right below the line (second hypothesis). -/
theorem GoodLevel.edges : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Cut) (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (B : Finset ℝ²), Q.GoodLevel Y 𝒯 B →
    ∀ (z : ℕ → ℝ²) (m : ℕ), Q.TopPath z m →
      (∀ a ∈ Q.lat, ∀ b ∈ Q.lat, dist a b = 1 → Q.lv a ≤ Q.c → Q.lv b ≤ Q.c → Q.c < Q.lv (a + rot (π / 3) (b - a)) →
        |Q.ps a| ≤ Q.ℓ / 2 → |Q.ps b| ≤ Q.ℓ / 2 → ∃ j < m, z j = a ∧ z (j + 1) = b) →
      (∀ j < m, Q.lv (z j + rot (-(π / 3)) (z (j + 1) - z j)) < Q.c) →
      ∃ (I : Finset ℕ) (g : ℕ → ℝ² × ℝ²), I ⊆ Finset.range m ∧ Set.InjOn g I ∧
        (∀ j ∈ I, g j ∈ Q.lowEdges 𝒯 ∧ dist (g j).1 (z j) ≤ Q.σ ∧ dist (g j).2 (z (j + 1)) ≤ Q.σ) ∧
        (m : ℝ) - I.card ≤ C * (B.card + 1) ∧ ((Q.lowEdges 𝒯).card : ℝ) - I.card ≤ C * (B.card + 1) := by
  classical
  refine ⟨170000, by norm_num, fun Q Y 𝒯 B h z m hz hcomp hdn => ?_⟩
  have hσ := h.σ1
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hgood : ∀ j ≤ m, z j ∉ B → Q.Good Y 𝒯 (z j) := by
    intro j hj hjB
    have h1 := hz.level j hj
    exact h.good _ (hz.site j hj) (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (by linarith [hz.abs_ps hj]) hjB
  set ok : ℕ → Prop := fun j => z j ∉ B ∧ |Q.ps (z j)| ≤ Q.ℓ / 2 - 4 with hok
  set I := (Finset.range m).filter fun j => ok j ∧ ok (j + 1) with hI
  have hmI : ∀ {j}, j ∈ I ↔ j < m ∧ ok j ∧ ok (j + 1) := by
    intro j
    rw [hI, Finset.mem_filter, Finset.mem_range]
  have hex : ∀ j : ℕ, ∃ w : ℝ² × ℝ², j ∈ I → w.1 ∈ Y ∧ w.2 ∈ Y ∧ dist w.1 (z j) ≤ Q.σ ∧ dist w.2 (z (j + 1)) ≤ Q.σ := by
    intro j
    by_cases hj : j ∈ I
    · obtain ⟨hjm, h1, h2⟩ := hmI.1 hj
      obtain ⟨y, hy, hd⟩ := (hgood j hjm.le h1.1).partner
      obtain ⟨y', hy', hd'⟩ := (hgood (j + 1) hjm h2.1).partner
      exact ⟨(y, y'), fun _ => ⟨hy, hy', hd, hd'⟩⟩
    · exact ⟨(0, 0), fun h1 => absurd h1 hj⟩
  choose g hg using hex
  refine ⟨I, g, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hi' := (hmI.1 (Finset.mem_coe.1 hi)).1.le
    have hj' := (hmI.1 (Finset.mem_coe.1 hj)).1.le
    have h1 := (hg i hi).2.2.1
    rw [hij] at h1
    exact hz.inj hi' hj' (partner_unique hσ (hz.site i hi') (hz.site j hj') h1 (hg j hj).2.2.1)
  · intro j hj
    obtain ⟨hjm, h1, h2⟩ := hmI.1 hj
    obtain ⟨k1, k2, k3, k4⟩ := hg j hj
    exact ⟨mem_lowEdges_of_step h (hgood j hjm.le h1.1) (hgood (j + 1) hjm h2.1) (hz.step j hjm) (hz.level j hjm.le).2 (hz.level (j + 1) hjm).2
      (hz.apex j hjm) (hdn j hjm) h1.2 k1 k2 k3 k4, k3, k4⟩
  · set S₁ := (Finset.range m).filter fun j => ¬ ok j with hS₁
    set S₂ := (Finset.range m).filter fun j => ¬ ok (j + 1) with hS₂
    have hbad : ∀ {j}, ¬ ok j → z j ∈ B ∨ Q.ℓ / 2 - 4 < |Q.ps (z j)| := by
      intro j hj
      by_contra hcon
      rw [not_or, not_lt] at hcon
      exact hj hcon
    have c1 : (S₁.card : ℝ) ≤ B.card + 1350 := card_bad_sites_le hz fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      exact ⟨(Finset.mem_range.1 h1).le, hbad h2⟩
    have c2 : (S₂.card : ℝ) ≤ B.card + 1350 := by
      rw [← Finset.card_image_of_injective S₂ (add_left_injective 1)]
      refine card_bad_sites_le hz fun j hj => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      exact ⟨Finset.mem_range.1 h1, hbad h2⟩
    have h3 : Finset.range m ⊆ I ∪ (S₁ ∪ S₂) := by
      intro j hj
      rw [Finset.mem_union, Finset.mem_union, hmI, hS₁, hS₂, Finset.mem_filter, Finset.mem_filter]
      by_cases k1 : ok j
      · by_cases k2 : ok (j + 1)
        · exact Or.inl ⟨Finset.mem_range.1 hj, k1, k2⟩
        · exact Or.inr (Or.inr ⟨hj, k2⟩)
      · exact Or.inr (Or.inl ⟨hj, k1⟩)
    have h4 := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [Finset.card_range] at h4
    have h5 : (m : ℝ) ≤ I.card + (S₁.card + S₂.card) := by exact_mod_cast h4
    linarith
  · set S := (Q.lowEdges 𝒯).filter fun x => x ∉ I.image g with hS
    have h1 : (S.card : ℝ) ≤ 121 * (361 * B.card + 1350) := by
      refine card_bad_edges_le h (Finset.filter_subset _ _) fun x hx => ?_
      obtain ⟨hx, hxI⟩ := Finset.mem_filter.1 hx
      by_contra hcon
      push Not at hcon
      apply hxI
      obtain ⟨hxb, n1, n2⟩ := mem_lowEdges.1 hx
      obtain ⟨⟨T, hT, d, hTd⟩, -⟩ := (h.del.mem_bdry up_subset).1 hxb
      have hsub := (h.del.triple T (up_subset hT)).1
      obtain ⟨hn1, hp1⟩ := hcon x.1 (Or.inl rfl)
      obtain ⟨hn2, hp2⟩ := hcon x.2 (Or.inr rfl)
      obtain ⟨a, ha, haB, hda, hla⟩ := (h.corner hT hTd.ha n1).resolve_right fun ⟨b, hb, h2⟩ => absurd h2 (not_le.2 (hn1 b hb))
      obtain ⟨b, hb, hbB, hdb, hlb⟩ := (h.corner hT hTd.hb n2).resolve_right fun ⟨b, hb, h2⟩ => absurd h2 (not_le.2 (hn2 b hb))
      obtain ⟨hab, hap⟩ := step_of_mem_lowEdges h hx ha hb.site hda hdb
      have hpa := abs_ps_near (Q := Q) a x.1
      have hpb := abs_ps_near (Q := Q) b x.2
      rw [dist_comm] at hpa hpb
      obtain ⟨j, hj, rfl, rfl⟩ := hcomp a ha.site b hb.site hab hla hlb hap (by linarith) (by linarith)
      have hjI : j ∈ I := hmI.2 ⟨hj, ⟨haB, by linarith⟩, ⟨hbB, by linarith⟩⟩
      obtain ⟨k1, k2, k3, k4⟩ := hg j hjI
      exact Finset.mem_image.2 ⟨j, hjI, Prod.ext (point_unique h.sep hσ k1 (hsub hTd.ha) k3 hda) (point_unique h.sep hσ k2 (hsub hTd.hb) k4 hdb)⟩
    have h2 : Q.lowEdges 𝒯 ⊆ I.image g ∪ S := by
      intro x hx
      by_cases hxI : x ∈ I.image g
      · exact Finset.mem_union_left _ hxI
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hxI⟩)
    have h3 := (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
    have h4 : ((Q.lowEdges 𝒯).card : ℝ) ≤ I.card + S.card := by exact_mod_cast h3
    linarith

end Cut

end

end E99Hoop
