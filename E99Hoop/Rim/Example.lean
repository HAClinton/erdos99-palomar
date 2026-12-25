module

public import E99Hoop.Rim.StripGeom
public import E99Hoop.Poly.Example
public import E99Hoop.Poly.Triangulated
public import E99Hoop.Delaunay.Main

@[expose] public section

/-!
# A real instance of the hypotheses of Section 6: the filled regular polygon (Lean push HFLAT, helper E)

Non-vacuity only: no optimality is claimed. The regular `k`-gon with unit sides, `k` odd, is filled with the points of a lattice of direction `θ` and side `1 + δ`
(`δ` tiny, chosen after `k`) that lie at depth at least 2, and then with as many further points as fit at mutual distances over 1.
* `Ex.exists_fill`: every bare hoop without inner points can be filled round a given part at depth 2, so that every point of the hull is within 1 of the set;
* `Ex.exists_filled_reg`: the regular `k`-gon, `k ≥ 2800` odd, has for every `θ` and `ε > 0` a filling with all of `RimData`, such that the unit lattice of direction `θ`
  through the centre fits it up to `ε` with misfit 0 at depths ≥ 5, and the triangles with centroid at depth ≥ 8 have together excess at most `ε`;
* `Ex.exists_filled`: the same in the form asked for, for every `θ`, `L₀`, `ε`.

Used: `hoop_reg`, `diam_reg`, `smallDisk_reg` (`Poly/Example.lean`), `IsPolar`, `RoundAt` (push HPOLY); `IsDelaunay.admissible_of_short_sides`, `DTri.triangle_at_site`,
`card_meeting_le` (push HDEL); `Rep.card_le` (push HWALL); `Rim/Hull.lean`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

namespace Ex

noncomputable section

/- ### Filling a polygon -/

/-- The sets among which the filling is chosen. -/
structure Cand (B : Finset ℝ²) {k : ℕ} (v : ZMod k → ℝ²) (M : Set ℝ²) (A : Finset ℝ²) : Prop where
  corners : B ⊆ A
  part : M ⊆ A
  sub : (A : Set ℝ²) ⊆ hull B
  far : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 < dist p q ∨ ∃ i, (p = v i ∧ q = v (i + 1)) ∨ (q = v i ∧ p = v (i + 1))

variable {A B : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {M : Set ℝ²}

theorem Cand.sep (h : Cand B v M A) (hB : Hoop B k v) : Sep (A : Set ℝ²) := by
  intro p hp q hq hpq
  rcases h.far p hp q hq hpq with h1 | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h1.le
  · exact (hB.side i).ge
  · rw [dist_comm]
    exact (hB.side i).ge

theorem Cand.hull_eq (h : Cand B v M A) : hull A = hull B :=
  Set.Subset.antisymm (convexHull_min h.sub (convex_convexHull ℝ _)) (convexHull_mono (Finset.coe_subset.2 h.corners))

/-- A point of the filling is a corner or an inner point. -/
theorem Cand.corner_or (h : Cand B v M A) (hB : Hoop B k v) {p : ℝ²} (hp : p ∈ A) : (∃ i, v i = p) ∨ p ∈ interior (hull B) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨i, hi⟩ := hB.frontier_hull (z := p) ⟨subset_closure (h.sub hp), h2⟩
  have key : ∀ j, 1 < dist p (v j) := by
    intro j
    rcases h.far p hp (v j) (h.corners (hB.mem j)) (fun h0 => h1 j h0.symm) with h3 | ⟨l, ⟨h3, -⟩ | ⟨-, h3⟩⟩
    · exact h3
    · exact absurd h3.symm (h1 _)
    · exact absurd h3.symm (h1 _)
  have h3 := dist_add_dist_of_mem_segment hi
  have h4 := key i
  have h5 := key (i + 1)
  rw [hB.side i, dist_comm (v i) p] at h3
  linarith

theorem Cand.hoop (h : Cand B v M A) (hB : Hoop B k v) : Hoop A k v := by
  have hdiam : Metric.diam (A : Set ℝ²) = Metric.diam (B : Set ℝ²) := by
    rw [← convexHull_diam (A : Set ℝ²), ← convexHull_diam (B : Set ℝ²)]
    exact congrArg Metric.diam h.hull_eq
  refine ⟨h.sep hB, hB.three, hB.inj, fun i => h.corners (hB.mem i), hB.side, fun i p hp h1 h2 => ?_, fun i => ?_, fun p hp q hq hpq => ?_⟩
  · rcases h.corner_or hB hp with ⟨j, rfl⟩ | h3
    · exact hB.left i _ (hB.mem j) h1 h2
    · exact hB.mem_interior_iff.1 h3 i
  · obtain ⟨p, hp, hd⟩ := hB.partner i
    exact ⟨p, h.corners hp, by rw [hd, hdiam]⟩
  · have hne : p ≠ q := by
      rintro rfl
      rw [dist_self] at hpq
      exact zero_ne_one hpq
    rcases h.far p hp q hq hne with h1 | h1
    · exact absurd hpq h1.ne'
    · exact h1

/-- **Filling.** A bare hoop without inner points and a set `M` at depth 2 whose points are at distances over 1 lie in a bare hoop with the same corners, whose points cover
the hull. -/
theorem exists_fill (hB : Hoop B k v) (hBv : ∀ p ∈ B, ∃ i, v i = p) (hM : ∀ x ∈ M, Metric.closedBall x 2 ⊆ hull B)
    (hMs : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → 1 < dist x y) :
    ∃ A : Finset ℝ², Hoop A k v ∧ hull A = hull B ∧ M ⊆ A ∧ ∀ x ∈ hull A, ∃ y ∈ A, dist x y ≤ 1 := by
  classical
  have hbd : Bornology.IsBounded (hull B) := (B.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hMB : M ⊆ hull B := fun x hx => hM x hx (Metric.mem_closedBall_self (by norm_num))
  have hMfin : M.Finite := by
    have h1 : Sep M := fun p hp q hq hpq => (hMs p hp q hq hpq).le
    have h2 := h1.finite_inter hbd
    rwa [Set.inter_eq_left.2 hMB] at h2
  have hcM : ∀ x ∈ M, ∀ i, 1 < dist x (v i) := by
    intro x hx i
    by_contra hc
    have h1 := hB.segment_subset_frontier i (left_mem_segment ℝ _ _)
    refine h1.2 (interior_mono (Metric.ball_subset_closedBall.trans (hM x hx)) ?_)
    rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_comm]
    linarith
  -- the first candidate
  have h0 : Cand B v M (B ∪ hMfin.toFinset) := by
    refine ⟨Finset.subset_union_left, fun x hx => ?_, fun x hx => ?_, fun p hp q hq hpq => ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (hMfin.mem_toFinset.2 hx))
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h1 | h1
      · exact subset_convexHull ℝ _ (Finset.mem_coe.2 h1)
      · exact hMB (hMfin.mem_toFinset.1 h1)
    · rcases Finset.mem_union.1 hp with h1 | h1 <;> rcases Finset.mem_union.1 hq with h2 | h2
      · by_cases h3 : dist p q = 1
        · exact Or.inr (hB.only p h1 q h2 h3)
        · exact Or.inl (lt_of_le_of_ne (hB.sep p h1 q h2 hpq) (Ne.symm h3))
      · obtain ⟨i, rfl⟩ := hBv p h1
        rw [dist_comm]
        exact Or.inl (hcM q (hMfin.mem_toFinset.1 h2) i)
      · obtain ⟨i, rfl⟩ := hBv q h2
        exact Or.inl (hcM p (hMfin.mem_toFinset.1 h1) i)
      · exact Or.inl (hMs p (hMfin.mem_toFinset.1 h1) q (hMfin.mem_toFinset.1 h2) hpq)
  -- the number of points is bounded
  obtain ⟨R, hR0, hR⟩ := hbd.subset_closedBall_lt 0 0
  have hcard : ∀ A : Finset ℝ², Cand B v M A → A.card ≤ ⌊4 * (2 * R + 1) * (2 * R + 1)⌋₊ := by
    intro A hA
    apply Nat.le_floor
    refine Rep.card_le (hA.sep hB) (a := -R) (b := -R) (A := 2 * R) (B := 2 * R) (by linarith) (by linarith) fun p hp => ?_
    have h1 := hR (hA.sub hp)
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : p 0 ^ 2 + p 1 ^ 2 ≤ R ^ 2 := by
      rw [← norm_sq_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := abs_le.1 (abs_le_of_sq_le_sq (show p 0 ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg (p 1)]) hR0.le)
    have h4 := abs_le.1 (abs_le_of_sq_le_sq (show p 1 ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg (p 0)]) hR0.le)
    refine ⟨h3.1, by linarith [h3.2], h4.1, by linarith [h4.2]⟩
  -- a candidate with the most points
  have hne : {n : ℕ | ∃ A, Cand B v M A ∧ A.card = n}.Nonempty := ⟨_, _, h0, rfl⟩
  have hbb : BddAbove {n : ℕ | ∃ A, Cand B v M A ∧ A.card = n} := by
    refine ⟨⌊4 * (2 * R + 1) * (2 * R + 1)⌋₊, ?_⟩
    rintro n ⟨A, hA, rfl⟩
    exact hcard A hA
  obtain ⟨A, hA, hAn⟩ := Nat.sSup_mem hne hbb
  have hmax : ∀ A', Cand B v M A' → A'.card ≤ A.card := fun A' hA' => by
    rw [hAn]
    exact le_csSup hbb ⟨A', hA', rfl⟩
  refine ⟨A, hA.hoop hB, hA.hull_eq, hA.part, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxA : x ∉ A := fun h1 => by
    have := hcon x h1
    rw [dist_self] at this
    linarith
  have h1 : Cand B v M (insert x A) := by
    refine ⟨hA.corners.trans (Finset.subset_insert _ _), hA.part.trans (Finset.coe_subset.2 (Finset.subset_insert _ _)), fun y hy => ?_, fun p hp q hq hpq => ?_⟩
    · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | h2
      · rw [← hA.hull_eq]
        exact hx
      · exact hA.sub h2
    · rcases Finset.mem_insert.1 hp with rfl | h2 <;> rcases Finset.mem_insert.1 hq with rfl | h3
      · exact absurd rfl hpq
      · exact Or.inl (hcon q h3)
      · rw [dist_comm]
        exact Or.inl (hcon p h2)
      · exact hA.far p h2 q h3 hpq
  have h2 := hmax _ h1
  rw [Finset.card_insert_of_notMem hxA] at h2
  omega

/- ### The lattice of side `1 + δ` in the filling -/

/-- Every point is within .87 of a lattice vector. -/
theorem cover_lat (θ : ℝ) (x : ℝ²) : ∃ u ∈ latVec θ, dist x u ≤ 87 / 100 := by
  obtain ⟨hz, -⟩ := eq_bary (ori_lat_pos θ).ne' x
  set α := ori (e (θ + π / 3)) 0 x / ori 0 (e θ) (e (θ + π / 3))
  set β := ori 0 (e θ) x / ori 0 (e θ) (e (θ + π / 3))
  refine ⟨(round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3), ⟨round α, round β, rfl⟩, ?_⟩
  have e1 : x - ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)) = (α - round α) • e θ + (β - round β) • e (θ + π / 3) := by
    rw [hz]
    module
  have h1 := abs_le.1 (abs_sub_round α)
  have h2 := abs_le.1 (abs_sub_round β)
  have h3 : dist x ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)) ^ 2 ≤ 3 / 4 := by
    rw [dist_eq_norm, e1, norm_sq_lat]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2), sq_nonneg (α - round α - (β - round β))]
  exact abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2

/-- `A` is filled by the lattice of direction `θ` and side `1 + δ`: at depth 2 it holds all its points. -/
structure Filled (A : Finset ℝ²) (θ δ : ℝ) : Prop where
  sep : Sep (A : Set ℝ²)
  pos : 0 < δ
  small : δ ≤ 1 / 1000
  part : ∀ u ∈ latVec θ, Metric.closedBall ((1 + δ) • u) 2 ⊆ hull A → (1 + δ) • u ∈ A

variable {θ δ : ℝ}

/-- At depth 2.9 there are no other points. -/
theorem Filled.deep (h : Filled A θ δ) {y : ℝ²} (hy : y ∈ A) (hd : Metric.closedBall y (29 / 10) ⊆ hull A) : ∃ u ∈ latVec θ, y = (1 + δ) • u := by
  have h0 := h.pos
  have h1 := h.small
  obtain ⟨u, hu, hd1⟩ := cover_lat θ ((1 + δ)⁻¹ • y)
  have h2 : dist y ((1 + δ) • u) ≤ 9 / 10 := by
    have e1 : y - (1 + δ) • u = (1 + δ) • ((1 + δ)⁻¹ • y - u) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    rw [dist_eq_norm, e1, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by linarith)]
    nlinarith [dist_nonneg (x := (1 + δ)⁻¹ • y) (y := u)]
  refine ⟨u, hu, h.sep.eq_of_dist_lt hy (Finset.mem_coe.2 (h.part u hu ?_)) (by linarith)⟩
  exact (Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)).trans hd

/-- Round a deep point the set matches the unit lattice through this point. -/
theorem Filled.match_at (h : Filled A θ δ) {y₀ : ℝ²} (hy₀ : y₀ ∈ A) (hd : Metric.closedBall y₀ (59 / 10) ⊆ hull A) : Match A θ y₀ (4 * δ) := by
  have h0 := h.pos
  have h1 := h.small
  obtain ⟨u₀, hu₀, e0⟩ := h.deep hy₀ ((Metric.closedBall_subset_closedBall (by norm_num)).trans hd)
  refine ⟨by linarith, fun y hy hyd => ?_, fun x hx hxd => ?_⟩
  · obtain ⟨u, hu, e1⟩ := h.deep hy ((Metric.closedBall_subset_closedBall' (by linarith)).trans hd)
    refine ⟨y₀ + (u - u₀), add_mem_unitLattice (self_mem_unitLattice _ _) (sub_mem hu hu₀), ?_⟩
    have e2 : y - y₀ = (1 + δ) • (u - u₀) := by rw [e0, e1, smul_sub]
    have e3 : y - (y₀ + (u - u₀)) = δ • (u - u₀) := by
      rw [← sub_sub, e2]
      module
    rw [dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg (by linarith)] at hyd
    rw [dist_eq_norm, e3, norm_smul, Real.norm_of_nonneg h0.le]
    nlinarith [norm_nonneg (u - u₀)]
  · rw [mem_unitLattice_iff_sub] at hx
    rw [dist_eq_norm] at hxd
    have e1 : (1 + δ) • (u₀ + (x - y₀)) = y₀ + (1 + δ) • (x - y₀) := by
      rw [smul_add, ← e0]
    refine ⟨(1 + δ) • (u₀ + (x - y₀)), h.part _ (add_mem hu₀ hx) ?_, ?_⟩
    · refine (Metric.closedBall_subset_closedBall' ?_).trans hd
      rw [e1, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (x - y₀)]
    · have e2 : y₀ + (1 + δ) • (x - y₀) - x = δ • (x - y₀) := by module
      rw [e1, dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg h0.le]
      nlinarith [norm_nonneg (x - y₀)]

/-- The excess of a triangle near a unit lattice triangle. -/
theorem exF_le {T : Finset ℝ²} {a p q : ℝ²} {σ : ℝ} (hT : TriOf T a p q) {n : ℕ} (hσ : σ ≤ 1) (hp : dist p (nbr θ a n) ≤ σ) (hq : dist q (nbr θ a (n + 1)) ≤ σ) :
    exF T ≤ 2 * σ := by
  have hσ0 : 0 ≤ σ := dist_nonneg.trans hp
  rw [exF, triVol_eq hT.1, triArea_eq_ori, abs_of_pos hT.2]
  rw [dist_eq_norm] at hp hq
  have e1 : p - a = e (θ + n * (π / 3)) + (p - nbr θ a n) := by
    rw [nbr]
    abel
  have e2 : q - a = e (θ + ((n + 1 : ℕ) : ℝ) * (π / 3)) + (q - nbr θ a (n + 1)) := by
    rw [nbr]
    abel
  have e3 : cross (e (θ + n * (π / 3))) (e (θ + ((n + 1 : ℕ) : ℝ) * (π / 3))) = √3 / 2 := by
    rw [cross_e_e, ← Real.sin_pi_div_three]
    congr 1
    push_cast
    ring
  have c1 := (le_abs_self _).trans (abs_cross_le (e (θ + n * (π / 3))) (q - nbr θ a (n + 1)))
  have c2 := (le_abs_self _).trans (abs_cross_le (p - nbr θ a n) (e (θ + ((n + 1 : ℕ) : ℝ) * (π / 3))))
  have c3 := (le_abs_self _).trans (abs_cross_le (p - nbr θ a n) (q - nbr θ a (n + 1)))
  rw [norm_e, one_mul] at c1
  rw [norm_e, mul_one] at c2
  have c4 : ‖p - nbr θ a n‖ * ‖q - nbr θ a (n + 1)‖ ≤ σ * 1 := mul_le_mul hp (hq.trans hσ) (norm_nonneg _) hσ0
  have e4 : ori a p q = √3 / 2 + cross (e (θ + n * (π / 3))) (q - nbr θ a (n + 1)) + cross (p - nbr θ a n) (e (θ + ((n + 1 : ℕ) : ℝ) * (π / 3))) +
      cross (p - nbr θ a n) (q - nbr θ a (n + 1)) := by
    rw [ori, e1, e2, cross_add_left, cross_add_right, cross_add_right, e3]
    ring
  rw [e4]
  linarith

/-- A point of the hull at depth over `r` has the disk of radius `r` in the hull. -/
theorem ball_of_depth {z : ℝ²} {r : ℝ} (hz : z ∈ hull A) (hr : r < depth A z) : Metric.closedBall z r ⊆ hull A := by
  intro w hw
  by_contra hc
  have h1 := Rim.depth_le hz hc
  rw [Metric.mem_closedBall, dist_comm] at hw
  linarith

/-- The triangles with centroid at depth 8 have excess at most `8δ`. -/
theorem Filled.exF_le (h : Filled A θ δ) {𝒯 : Finset (Finset ℝ²)} (hd : IsDelaunay A 𝒯) (ha : ∀ T ∈ 𝒯, AdmissibleF T) {T : Finset ℝ²} (hT : T ∈ 𝒯)
    (h8 : 8 ≤ depth A (centroid T)) : exF T ≤ 8 * δ := by
  have h0 := h.pos
  have h1 := h.small
  have h2 := hd.triple T hT
  obtain ⟨y₀, hy₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [h2.2.1]; norm_num)
  have hc := Price.centroid_mem_hull h2.2.1
  have h3 := (ha T hT).dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hy₀)) hc
  have h4 : Metric.closedBall y₀ (59 / 10) ⊆ hull A :=
    (Metric.closedBall_subset_closedBall' (by linarith)).trans
      (ball_of_depth (r := 79 / 10) (convexHull_mono (Finset.coe_subset.2 h2.1) hc) (by linarith))
  have hm := h.match_at (h2.1 hy₀) h4
  obtain ⟨n, -, p, q, h5, h6, h7⟩ := (hd.dtri hT).triangle_at_site hm (by rw [dist_self]; linarith) hy₀ (ha T hT)
  have := Ex.exF_le h5 (by linarith) h6 h7
  linarith

/-- The lattice of side 1 fits up to `δ` times the radius. -/
theorem Filled.fits (h : Filled A θ δ) {R ε : ℝ} (hR : ∀ z ∈ hull A, ‖z‖ ≤ R) (hδ : δ * R ≤ ε) (hδ1 : δ * R ≤ 1) :
    Fits (unitLattice θ 0) (A : Set ℝ²) {z | z ∈ hull A ∧ 5 ≤ depth A z} ε 0 := by
  have h0 := h.pos
  refine ⟨∅, ∅, by simp, by simp, ?_, ?_⟩
  · rintro y ⟨hy, hy1, hy2⟩ -
    obtain ⟨u, hu, e1⟩ := h.deep hy (ball_of_depth hy1 (by linarith))
    refine ⟨u, by rw [mem_unitLattice_iff_sub, sub_zero]; exact hu, ?_⟩
    have h1 : ‖u‖ ≤ R := by
      refine le_trans ?_ (hR y hy1)
      rw [e1, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg u]
    have e2 : y - u = δ • u := by
      rw [e1]
      module
    rw [dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg h0.le]
    exact (mul_le_mul_of_nonneg_left h1 h0.le).trans hδ
  · rintro x ⟨hx, hx1, hx2⟩ -
    rw [mem_unitLattice_iff_sub, sub_zero] at hx
    have e2 : dist x ((1 + δ) • x) ≤ δ * R := by
      have e3 : x - (1 + δ) • x = -(δ • x) := by module
      rw [dist_eq_norm, e3, norm_neg, norm_smul, Real.norm_of_nonneg h0.le]
      exact mul_le_mul_of_nonneg_left (hR x hx1) h0.le
    refine ⟨(1 + δ) • x, Finset.mem_coe.2 (h.part x hx ?_), e2.trans hδ⟩
    exact (Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)).trans (ball_of_depth (r := 4) hx1 (by linarith))

/-- The whole excess at depth 8. -/
theorem Filled.exIn_le (h : Filled A θ δ) {𝒯 : Finset (Finset ℝ²)} (hd : IsDelaunay A 𝒯) (ha : ∀ T ∈ 𝒯, AdmissibleF T) {R ε : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z ∈ hull A, ‖z‖ ≤ R) (hδ : 8 * (R + 2) ^ 2 * (8 * δ) ≤ ε) : exIn 𝒯 {z | 8 ≤ depth A z} ≤ ε := by
  classical
  have h0 := h.pos
  have h1 : (𝒯.card : ℝ) ≤ 8 * (R + 2) ^ 2 := by
    refine hd.card_meeting_le (Finset.Subset.refl _) (z := 0) hR0 ha fun T hT => ?_
    have h2 := hd.triple T hT
    have h3 := Price.centroid_mem_hull h2.2.1
    refine ⟨_, h3, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR _ (convexHull_mono (Finset.coe_subset.2 h2.1) h3)
  unfold exIn
  refine le_trans (Finset.sum_le_card_nsmul _ _ (8 * δ) fun T hT => ?_) ?_
  · rw [Finset.mem_filter] at hT
    exact h.exF_le hd ha hT.1 hT.2
  · rw [nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hδ
    exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) h1

/- ### The regular polygon -/

/-- The directions of the sides of the regular polygon. -/
def regα (k : ℕ) (i : ℤ) : ℝ := th k * (2 * i + 1) + π / 2

theorem e_sub_e (x y : ℝ) : e y - e x = (2 * Real.sin ((y - x) / 2)) • e ((x + y) / 2 + π / 2) := by
  apply ext2
  · simp only [PiLp.sub_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul, Real.cos_add_pi_div_two]
    rw [Real.cos_sub_cos, add_comm y x]
    ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, e_one_coord, smul_eq_mul, Real.sin_add_pi_div_two]
    rw [Real.sin_sub_sin, add_comm y x]

theorem isAngles_reg {k : ℕ} (hk : 3 ≤ k) : IsAngles k (regV k) (regα k) := by
  have h0 := th_pos hk
  have h1 := th_le hk
  have hs := sin_th_pos hk
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [regV_int hk, regV_int hk, ← smul_sub, e_sub_e, smul_smul]
    have e1 : (2 * th k * ((i + 1 : ℤ) : ℝ) - 2 * th k * i) / 2 = th k := by
      push_cast
      ring
    have e2 : (2 * th k * (i : ℝ) + 2 * th k * ((i + 1 : ℤ) : ℝ)) / 2 + π / 2 = regα k i := by
      rw [regα]
      push_cast
      ring
    rw [e1, e2, inv_mul_cancel₀ (by positivity), one_smul]
  · simp only [regα]
    push_cast
    linarith
  · simp only [regα]
    push_cast
    linarith [pi_pos]
  · simp only [regα]
    push_cast
    linear_combination 2 * th_mul hk

/-- The regular polygon is as large as one likes. -/
theorem le_diam_reg {k : ℕ} (hk : 3 ≤ k) : (k : ℝ) / 7 ≤ Real.cos (th k / 2) / Real.sin (th k) := by
  have h0 := th_pos hk
  have h1 := th_le hk
  have hs := sin_th_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 := Real.sin_le h0.le
  have h3 := Real.one_sub_sq_div_two_le_cos (x := th k / 2)
  have h4 : (1 : ℝ) / 2 ≤ Real.cos (th k / 2) := by nlinarith [Real.pi_lt_d4]
  rw [div_le_div_iff₀ (by norm_num) hs]
  have h5 : (k : ℝ) * Real.sin (th k) ≤ π := by
    rw [← th_mul hk, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hk0.le
  linarith [Real.pi_lt_d4]

/-- **The filled regular polygon.** For odd `k ≥ 2800`, every direction `θ` and every `ε > 0` there is a hoop with all of `RimData` whose corners are those of the regular
`k`-gon with unit sides; the unit lattice of direction `θ` through the centre fits it up to `ε` with misfit 0 at all depths ≥ 5, and the triangles with centroid at depth ≥ 8 have
together excess at most `ε`. -/
theorem exists_filled_reg {k : ℕ} (hodd : Odd k) (hk : 2800 ≤ k) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Finset ℝ²) (H : RimData A), H.k = k ∧ (∀ i, H.c i = regV k (i : ZMod k)) ∧ (∀ i, H.α i = th k * (2 * i + 1) + π / 2) ∧
      H.D = Real.cos (th k / 2) / Real.sin (th k) ∧ Fits (unitLattice θ 0) (A : Set ℝ²) {z | z ∈ hull A ∧ 5 ≤ depth A z} ε 0 ∧
      exIn H.tri {z | 8 ≤ depth A z} ≤ ε ∧ ∀ T ∈ H.tri, 8 ≤ depth A (centroid T) → exF T ≤ ε := by
  have hk3 : 3 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have hs := sin_th_pos hk3
  set R := (2 * Real.sin (th k))⁻¹ with hR
  have hR0 : 0 < R := by positivity
  set B := corners (regV k) with hBdef
  have hB : Hoop B k (regV k) := hoop_reg hk3 hodd
  have hRB : ∀ z ∈ hull B, ‖z‖ ≤ R := by
    intro z hz
    have h1 : hull B ⊆ Metric.closedBall 0 R := by
      refine convexHull_min (fun x hx => ?_) (convex_closedBall 0 _)
      obtain ⟨i, rfl⟩ := mem_corners.1 (Finset.mem_coe.1 hx)
      rw [Metric.mem_closedBall, dist_zero_right, regV, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hR0]
    have h2 := h1 hz
    rwa [Metric.mem_closedBall, dist_zero_right] at h2
  -- the side of the lattice
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000 ∧ δ * R ≤ ε ∧ δ * R ≤ 1 ∧ 8 * (R + 2) ^ 2 * (8 * δ) ≤ ε := by
    refine ⟨min (1 / 1000) (min (ε / R) (min (1 / R) (ε / (64 * (R + 2) ^ 2)))), by positivity, min_le_left _ _, ?_, ?_, ?_⟩
    · rw [← le_div_iff₀ hR0]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ hR0]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · have h1 : min (1 / 1000) (min (ε / R) (min (1 / R) (ε / (64 * (R + 2) ^ 2)))) ≤ ε / (64 * (R + 2) ^ 2) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
  -- the filling
  obtain ⟨A, hA, hAB, hMA, hcov⟩ := exists_fill (M := {x | ∃ u ∈ latVec θ, x = (1 + δ) • u ∧ Metric.closedBall x 2 ⊆ hull B}) hB (fun p hp => mem_corners.1 hp)
    (by rintro x ⟨u, -, -, h1⟩; exact h1) (by
      rintro x ⟨u, hu, rfl, -⟩ y ⟨w, hw, rfl, -⟩ hne
      have h1 : u - w ≠ 0 := fun h0 => hne (by rw [sub_eq_zero.1 h0])
      have h2 := one_le_norm_of_mem_latVec (sub_mem hu hw) h1
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith)
  have hF : Filled A θ δ := by
    refine ⟨fun p hp q hq hpq => hA.sep p hp q hq hpq, hδ0, hδ1, fun u hu h1 => hMA ⟨u, hu, rfl, ?_⟩⟩
    rwa [← hAB]
  have hdiam : Metric.diam (A : Set ℝ²) = Metric.diam (B : Set ℝ²) := by
    rw [← convexHull_diam (A : Set ℝ²), ← convexHull_diam (B : Set ℝ²)]
    exact congrArg Metric.diam hAB
  have hdiam2 : Metric.diam (A : Set ℝ²) = Real.cos (th k / 2) / Real.sin (th k) := by rw [hdiam, hBdef, diam_reg hk3 hodd]
  have hbig : 400 ≤ Metric.diam (A : Set ℝ²) := by
    rw [hdiam2]
    refine le_trans ?_ (le_diam_reg hk3)
    have : (2800 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsmall : SmallDisk A := by
    have h1 := smallDisk_reg hk3 hodd
    unfold SmallDisk Erdos99Lean.hullRadius at h1 ⊢
    rw [hdiam, show convexHull ℝ (A : Set ℝ²) = convexHull ℝ (B : Set ℝ²) from hAB]
    exact h1
  have hα := isAngles_reg hk3
  obtain ⟨o, ho⟩ := hA.exists_roundAt hsmall hbig
  obtain ⟨φ, hφ⟩ := ho.exists_polar hA hα hbig
  obtain ⟨𝒯, h𝒯⟩ := exists_isDelaunay hA.interior_nonempty
  have hadm : ∀ T ∈ 𝒯, AdmissibleF T := by
    refine (h𝒯.admissible_of_short_sides hF.sep (fun x hx => ?_) hcov).1
    obtain ⟨i, hi⟩ := hA.frontier_hull hx
    exact ⟨_, hA.mem i, _, hA.mem (i + 1), hi, (hA.side i).le⟩
  have hRA : ∀ z ∈ hull A, ‖z‖ ≤ R := fun z hz => hRB z (by rwa [← hAB])
  refine ⟨A, ⟨k, regV k, regα k, o, φ, 𝒯, hA, hα, ho, hφ, hbig, h𝒯, hadm⟩, rfl, fun i => rfl, fun i => rfl, hdiam2, hF.fits hRA hδ2 hδ3,
    hF.exIn_le h𝒯 hadm hR0.le hRA hδ4, fun T hT h8 => (hF.exF_le h𝒯 hadm hT h8).trans ?_⟩
  refine le_trans ?_ hδ4
  have h1 : 1 ≤ 8 * (R + 2) ^ 2 := by nlinarith
  nlinarith

/-- **Task 1.** For every direction `θ`, every `L₀` and every `ε > 0` there is a hoop of diameter at least `L₀` with all of `RimData` that a unit lattice of direction `θ` fits up to
`ε`, with misfit 0, at all depths ≥ 5, and whose triangles with centroid at depth ≥ 8 have excess at most `ε`, even all together. -/
theorem exists_filled (θ L₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Finset ℝ²) (H : RimData A) (p : ℝ²), L₀ ≤ H.D ∧ (∀ i, H.α i = H.α 0 + 2 * π * i / H.k) ∧
      Fits (unitLattice θ p) (A : Set ℝ²) {z | z ∈ hull A ∧ 5 ≤ depth A z} ε 0 ∧ exIn H.tri {z | 8 ≤ depth A z} ≤ ε ∧
      ∀ T ∈ H.tri, 8 ≤ depth A (centroid T) → exF T ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge (7 * L₀)
  have hk : 2800 ≤ 2 * (m + 1400) + 1 := by omega
  obtain ⟨A, H, h1, -, h3, h4, h5, h6, h7⟩ := exists_filled_reg (k := 2 * (m + 1400) + 1) ⟨m + 1400, rfl⟩ hk θ hε
  refine ⟨A, H, 0, ?_, fun i => ?_, h5, h6, h7⟩
  · have h8 := le_diam_reg (k := 2 * (m + 1400) + 1) (by omega)
    rw [h4]
    refine le_trans ?_ h8
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [h3, h3, h1, th]
    push_cast
    ring

end

end Ex

end Rim

end E99Hoop
