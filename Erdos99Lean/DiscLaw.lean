module

public import Erdos99Lean.FaceWalk

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the disc law `WALLS2:Z2`, `WALLS2:Z2′` (ii) and `KCOUNT:K′` (b)

Workspace file `data/erdos-99/lean/Erdos99Lean/DiscLaw.lean` (stage 3, third push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

No Factory theorem is used here directly; the files imported use the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0; their `NOTICE` credits
N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`, as their headers say.

## Setting and words

`A` is a pinned finite set (`IsPinned`, implied by normal form) with minimum distance at least 1
and no unit triangle; `C = core A`, `T = diamPoints A`, `U = unitEdges A` (the unit pairs),
`u = |U|`. `F` is a bounded face of the unit graph `G` on `C` and `P` its corner set
(`IsFacePolygon A F P`, `Faces.lean`; every bounded face has one when `A` is in normal form). The
boundary walk of `F` is the cycle of its `|P|` corners (`FaceWalk.lean`), so `len(W) = |P|`, which is
also its number of boundary edges (`IsFacePolygon.card_bdryEdges`). The points of the walk are the
points of the sides (`OnSide P y`: `y` lies on the segment between two consecutive corners); every
corner is one (`IsFacePolygon.onSide_of_corner`).

* `discEdges A y ρ`: `E_ρ(y)`, the unit pairs of `A` with an end in the open disc `B(y, ρ)`.
* `coreDisc A y r`: `C ∩ B(y, r)`, the core points at distance `< r` from `y`.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z2` (disc law), for a point `y` of the boundary walk of a bounded face: if `ρ > 1/2`,
  (a) no diametral point lies in `B(y, ρ)` and (b) `len(W) ≥ 2ρ`, then `E_ρ(y) ≥ ρ²/2 - 1/8` and
  `|C ∩ B(y, ρ + 1)| ≥ ρ²/4 + 31/16` (`IsPinned.disc_law`). The cut step holds with `r + 1` in place
  of the registry's `r` (`IsPinned.cut_disc`). The outer face is not covered.
* `WALLS2:Z2′` (ii), for a point `y` of the boundary walk of a bounded face: with
  `ρ₀ = √(2u + 1/4)`, if `len(W) > 2ρ₀` then `dist(y, T) ≤ ρ₀` (`IsPinned.depth_bound`). Part (i)
  (the outer face) is not covered.
* `WALLS2:Z6` (rim law), for one bounded face: `a_F(R) < 4|C|/R` (`IsPinned.rim_law`). The
  several-face form and the outer face are not covered.
* `KCOUNT:K′` (b), for a corner `v` of a bounded face with `Δ = dist(v, T) ≥ 1`: if `len F ≥ Δ + 1`
  then `Δ < 2√u`; if `len F < Δ + 1` then `len F ≤ 2√(u + 1)` (`IsPinned.rim_bound`).

## Theorems, in plain words

* `mem_discEdges`, `mem_coreDisc`: membership.
* `lipschitz_dist_pt`: `v ↦ dist v y` is 1-Lipschitz.
* `OnSide`, `IsFacePolygon.onSide_of_corner`: the points of the sides; corners are among them.
* `IsFacePolygon.exists_corner_near`: a point of a side is within `1/2` of a corner.
* `IsPinned.cut_disc`: for `1/2 < r ≤ ρ` (with (a) and (b)), at least `r + 1` unit pairs leave
  `C ∩ B(y, r)`.
* `IsPinned.disc_law`: `WALLS2:Z2` for bounded faces (stated above).
* `IsNormalForm.disc_law`: the same for every set in normal form.
* `IsPinned.depth_bound`, `IsNormalForm.depth_bound`: `WALLS2:Z2′` (ii) (stated above).
* `IsPinned.rim_bound`: `KCOUNT:K′` (b) (stated above).
* `deepCore`, `mem_deepCore`: `S^R`, the core points farther than `R` from `T`.
* `sidesIn_mono`: more points, more sides counted.
* `IsPinned.rim_law`, `IsNormalForm.rim_law`: `WALLS2:Z6` for one bounded face (stated above); when
  `a_F(R) > 0`, also `R (6 + a_F(R)) ≤ 2u`.
* `IsNormalForm.rim_bound`: the same for every set in normal form.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- `E_ρ(y)`: the unit pairs of `A` with an end in the open disc `B(y, ρ)`. -/
noncomputable def discEdges (A : Finset ℝ²) (y : ℝ²) (ρ : ℝ) : Finset (Sym2 ℝ²) :=
  (unitEdges A).filter (fun e => ∃ x ∈ e, dist x y < ρ)

/-- `C ∩ B(y, r)`. -/
noncomputable def coreDisc (A : Finset ℝ²) (y : ℝ²) (r : ℝ) : Finset ℝ² :=
  (core A).filter (fun v => dist v y < r)

theorem mem_discEdges (A : Finset ℝ²) (y : ℝ²) (ρ : ℝ) (e : Sym2 ℝ²) :
    e ∈ discEdges A y ρ ↔ e ∈ unitEdges A ∧ ∃ x ∈ e, dist x y < ρ := by
  unfold discEdges
  rw [Finset.mem_filter]

theorem mem_coreDisc (A : Finset ℝ²) (y : ℝ²) (r : ℝ) (v : ℝ²) :
    v ∈ coreDisc A y r ↔ v ∈ core A ∧ dist v y < r := by
  unfold coreDisc
  rw [Finset.mem_filter]

theorem lipschitz_dist_pt (y : ℝ²) : LipschitzWith 1 (fun v : ℝ² => dist v y) :=
  LipschitzWith.of_dist_le_mul fun v w => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_dist_sub_le v w y

/-- `y` lies on a side of the face polygon `P`: a point of the boundary walk of the face. -/
def OnSide (P : Finset ℂ) (y : ℝ²) : Prop :=
  ∃ a b, IsSide (cornersR P) a b ∧ y ∈ segment ℝ a b

/-- Every corner lies on a side. -/
theorem IsFacePolygon.onSide_of_corner {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    {y : ℝ²} (hy : Erdos99.toC y ∈ P) : OnSide P y := by
  obtain ⟨a, b, hya, -, -⟩ := exists_two_sides_at hP.inConvexPosition
    (hP.three_le_card hsep htf hF hb) ((mem_cornersR P y).2 hy)
  exact ⟨y, a, hya, left_mem_segment ℝ y a⟩

/-- A point of a side is within `1/2` of one of the side's two corners. -/
theorem IsFacePolygon.exists_corner_near {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : ℝ²} (hy : OnSide P y) :
    ∃ c, Erdos99.toC c ∈ P ∧ dist c y ≤ 1 / 2 := by
  obtain ⟨a, b, hab, hyab⟩ := hy
  have h1 := dist_add_dist_of_mem_segment hyab
  have h2 := hP.isSide_unit a b hab
  rcases le_total (dist a y) (1 / 2) with h | h
  · exact ⟨a, (mem_cornersR P a).1 hab.1, h⟩
  · refine ⟨b, (mem_cornersR P b).1 hab.2.1, ?_⟩
    rw [dist_comm]
    linarith

/-- **The cut step of `WALLS2:Z2`.** For `y` on a side of a bounded face, (a) and (b) as in
`IsPinned.disc_law`, and `1/2 < r ≤ ρ`: `∂(C ∩ B(y, r)) ≥ r + 1`. -/
theorem IsPinned.cut_disc {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : ℝ²} (hy : OnSide P y) (ρ : ℝ)
    (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t) (hlen : 2 * ρ ≤ P.card)
    (r : ℝ) (hr1 : 1 / 2 < r) (hr2 : r ≤ ρ) :
    r + 1 ≤ ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
  obtain ⟨c, hc, hcy⟩ := hP.exists_corner_near hy
  have hcC : c ∈ core A := hP.cornersR_subset_core ((mem_cornersR P c).2 hc)
  have hcS : c ∈ sublevelCore A (fun v => dist v y) r :=
    (mem_sublevelCore A _ r c).2 ⟨hcC, by show dist c y < r; linarith⟩
  have hSC : sublevelCore A (fun v => dist v y) r ⊆ core A :=
    fun v hv => ((mem_sublevelCore A _ r v).1 hv).1
  have hST : ∀ p ∈ sublevelCore A (fun v => dist v y) r, p ∉ diamPoints A := by
    intro p hp hpT
    have h1 : dist p y < r := ((mem_sublevelCore A _ r p).1 hp).2
    have h2 := ha p hpT
    rw [dist_comm] at h2
    linarith
  have hj : (⌊r - 1⌋₊ : ℝ) + 1 / 2 < r := by
    rcases le_or_gt 1 r with h | h
    · have := Nat.floor_le (show (0 : ℝ) ≤ r - 1 by linarith)
      linarith
    · rw [Nat.floor_eq_zero.2 (by linarith : r - 1 < 1), Nat.cast_zero]
      linarith
  have hj2 : r - 1 < (⌊r - 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjP : 2 * ⌊r - 1⌋₊ ≤ P.card := by
    have h : (2 * ⌊r - 1⌋₊ : ℝ) ≤ P.card := by linarith
    exact_mod_cast h
  have hwalk := hP.walk_sidesIn hsep htf hF hb hc ⌊r - 1⌋₊ hjP
    (sublevelCore A (fun v => dist v y) r)
    (fun x hx hxc => (mem_sublevelCore A _ r x).2 ⟨hx, by
      show dist x y < r
      linarith [dist_triangle x c y]⟩)
  have hcut := hA.cut_ineq_polygon hsep htf _ ⟨c, hcS⟩ hSC hST hF hP
  have h1 : (2 * ⌊r - 1⌋₊ : ℝ) ≤
      ((sidesIn P (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    exact_mod_cast hwalk
  have h2 : (6 : ℝ) + ((sidesIn P (sublevelCore A (fun v => dist v y) r)).card : ℝ) ≤
      2 * ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    exact_mod_cast hcut
  linarith

/-- **`WALLS2:Z2` (disc law) for a bounded face.** Let `y` be a point of a side of a bounded face
`F` (corner set `P`), and `ρ > 1/2` with (a) no diametral point in `B(y, ρ)` and (b)
`len(W) = |P| ≥ 2ρ`. Then `E_ρ(y) ≥ ρ²/2 - 1/8` and `|C ∩ B(y, ρ + 1)| ≥ ρ²/4 + 31/16`. -/
theorem IsPinned.disc_law {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : ℝ²} (hy : OnSide P y) (ρ : ℝ) (hρ : 1 / 2 < ρ)
    (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t) (hlen : 2 * ρ ≤ P.card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) := by
  have hZ1 := coarea_sublevel A (fun v => dist v y) (lipschitz_dist_pt y) (1 / 2) ρ
  have hlow : ∫ r in (1 / 2 : ℝ)..ρ, r ≤
      ∫ r in (1 / 2 : ℝ)..ρ, ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hρ.le
    · exact continuous_id.intervalIntegrable _ _
    · exact intervalIntegrable_card_edgesLeaving A _ (1 / 2) ρ
    · intro r hr
      have h := hA.cut_disc hsep htf hF hb hP hy ρ ha hlen r hr.1 hr.2.le
      linarith
  have hI : ∫ r in (1 / 2 : ℝ)..ρ, r = ρ ^ 2 / 2 - 1 / 8 := by
    rw [integral_id]
    ring
  rw [hI] at hlow
  have hsub : touchedEdges A (fun v => dist v y) (1 / 2) ρ ⊆ discEdges A y ρ := by
    intro e he
    unfold touchedEdges at he
    rw [Finset.mem_filter] at he
    obtain ⟨x, hx, hxρ⟩ := he.2.1
    exact (mem_discEdges A y ρ e).2 ⟨he.1, x, hx, hxρ⟩
  have hE : ((touchedEdges A (fun v => dist v y) (1 / 2) ρ).card : ℝ) ≤
      ((discEdges A y ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hfirst : ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) := by linarith
  refine ⟨hfirst, ?_⟩
  -- the unit graph on `C ∩ B(y, ρ + 1)` has at most `2v - 4` edges
  have hsubA : coreDisc A y (ρ + 1) ⊆ A :=
    fun v hv => core_subset A ((mem_coreDisc A y _ v).1 hv).1
  have hsubE : discEdges A y ρ ⊆ unitEdges (coreDisc A y (ρ + 1)) := by
    intro e he
    obtain ⟨heU, x, hx, hxy⟩ := (mem_discEdges A y ρ e).1 he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have key : dist p y < ρ + 1 ∧ dist q y < ρ + 1 := by
      rcases Sym2.mem_iff.1 hx with h | h
      · rw [h] at hxy
        exact ⟨by linarith, by linarith [dist_triangle q p y]⟩
      · rw [h] at hxy
        exact ⟨by linarith [dist_triangle p q y], by linarith⟩
    rw [mk_mem_unitEdges]
    exact ⟨(mem_coreDisc A y _ p).2 ⟨hpC, key.1⟩, (mem_coreDisc A y _ q).2 ⟨hqC, key.2⟩, hpq⟩
  -- three core points: a corner `c` near `y` and its two neighbours on the walk
  obtain ⟨c, hc, hcy⟩ := hP.exists_corner_near hy
  have hcC : c ∈ core A := hP.cornersR_subset_core ((mem_cornersR P c).2 hc)
  obtain ⟨a, b, hca, hbc, hab⟩ := exists_two_sides_at hP.inConvexPosition
    (hP.three_le_card hsep htf hF hb) ((mem_cornersR P c).2 hc)
  have hda : dist c a = 1 := hP.isSide_unit _ _ hca
  have hdb : dist b c = 1 := hP.isSide_unit _ _ hbc
  have haC : a ∈ core A := hP.cornersR_subset_core hca.2.1
  have hbC : b ∈ core A := hP.cornersR_subset_core hbc.1
  have hcA' : c ∈ coreDisc A y (ρ + 1) :=
    (mem_coreDisc A y _ c).2 ⟨hcC, by linarith⟩
  have haA' : a ∈ coreDisc A y (ρ + 1) :=
    (mem_coreDisc A y _ a).2 ⟨haC, by linarith [dist_triangle a c y, dist_comm c a]⟩
  have hbA' : b ∈ coreDisc A y (ρ + 1) :=
    (mem_coreDisc A y _ b).2 ⟨hbC, by linarith [dist_triangle b c y]⟩
  have hcc : c ∈ core (coreDisc A y (ρ + 1)) :=
    (mem_core _ c).2 ⟨hcA', a, haA', hda⟩
  have hac : a ∈ core (coreDisc A y (ρ + 1)) :=
    (mem_core _ a).2 ⟨haA', c, hcA', by rw [dist_comm]; exact hda⟩
  have hbc' : b ∈ core (coreDisc A y (ρ + 1)) :=
    (mem_core _ b).2 ⟨hbA', c, hcA', hdb⟩
  have h3 : 3 ≤ (core (coreDisc A y (ρ + 1))).card :=
    Finset.two_lt_card.mpr ⟨c, hcc, a, hac, b, hbc', hca.2.2.1, Ne.symm hbc.2.2.1, hab⟩
  have hsep' : ∀ p ∈ coreDisc A y (ρ + 1), ∀ q ∈ coreDisc A y (ρ + 1), p ≠ q → 1 ≤ dist p q :=
    fun p hp q hq hpq => hsep p (hsubA hp) q (hsubA hq) hpq
  have htf' : TriangleFree (coreDisc A y (ρ + 1)) := by
    intro hX
    apply htf
    obtain ⟨p, hp, q, hq, r, hr, h⟩ := hX
    exact ⟨p, hsubA hp, q, hsubA hq, r, hsubA hr, h⟩
  have hedge := card_unitEdges_add_four_le _ hsep' htf' h3
  have hcore := card_core_le (coreDisc A y (ρ + 1))
  have hdisc := Finset.card_le_card hsubE
  have hN : (discEdges A y ρ).card + 4 ≤ 2 * (coreDisc A y (ρ + 1)).card := by omega
  have hR : ((discEdges A y ρ).card : ℝ) + 4 ≤ 2 * ((coreDisc A y (ρ + 1)).card : ℝ) := by
    exact_mod_cast hN
  linarith

theorem IsNormalForm.disc_law {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : ℝ²} (hy : OnSide P y) (ρ : ℝ) (hρ : 1 / 2 < ρ)
    (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t) (hlen : 2 * ρ ≤ P.card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) :=
  hA.isPinned.disc_law hsep htf hF hb hP hy ρ hρ ha hlen

/-- **`WALLS2:Z2′` (ii) for a bounded face.** With `ρ₀ = √(2u + 1/4)`: if `len(W) = |P| > 2ρ₀`,
then every point `y` of a side of the face has `dist(y, T) ≤ ρ₀`. -/
theorem IsPinned.depth_bound {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : ℝ²} (hy : OnSide P y)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < P.card) :
    Metric.infDist y (diamPoints A : Set ℝ²) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
  by_contra hcon
  have hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist y (diamPoints A : Set ℝ²) := not_le.1 hcon
  have hsq : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ^ 2 =
      2 * ((unitEdges A).card : ℝ) + 1 / 4 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (2 * ((unitEdges A).card : ℝ) + 1 / 4)
  have hu0 : (0 : ℝ) ≤ ((unitEdges A).card : ℝ) := Nat.cast_nonneg _
  have hhalf : 1 / 2 ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by nlinarith
  have hρ0 : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      min (Metric.infDist y (diamPoints A : Set ℝ²)) ((P.card : ℝ) / 2) :=
    lt_min hc (by linarith)
  have ha : ∀ t ∈ diamPoints A,
      min (Metric.infDist y (diamPoints A : Set ℝ²)) ((P.card : ℝ) / 2) ≤ dist y t :=
    fun t ht => (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 ht))
  have hl : 2 * min (Metric.infDist y (diamPoints A : Set ℝ²)) ((P.card : ℝ) / 2) ≤ P.card := by
    have h := min_le_right (Metric.infDist y (diamPoints A : Set ℝ²)) ((P.card : ℝ) / 2)
    linarith
  obtain ⟨h1, -⟩ := hA.disc_law hsep htf hF hb hP hy _ (by linarith) ha hl
  have hU : ((discEdges A y (min (Metric.infDist y (diamPoints A : Set ℝ²))
      ((P.card : ℝ) / 2))).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  nlinarith [mul_pos (sub_pos.2 hρ0) (by linarith : (0 : ℝ) <
    min (Metric.infDist y (diamPoints A : Set ℝ²)) ((P.card : ℝ) / 2) +
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4))]

theorem IsNormalForm.depth_bound {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : ℝ²} (hy : OnSide P y)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < P.card) :
    Metric.infDist y (diamPoints A : Set ℝ²) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) :=
  hA.isPinned.depth_bound hsep htf hF hb hP hy hlen

/-- **`KCOUNT:K′` (b) at a corner `v` of a bounded face** with `Δ = dist(v, T) ≥ 1`: if
`len F = |P| ≥ Δ + 1` then `Δ < 2√u`; if `len F < Δ + 1` then `len F ≤ 2√(u + 1)`. -/
theorem IsPinned.rim_bound {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {v : ℝ²} (hv : Erdos99.toC v ∈ P)
    (hΔ : 1 ≤ Metric.infDist v (diamPoints A : Set ℝ²)) :
    (Metric.infDist v (diamPoints A : Set ℝ²) + 1 ≤ P.card →
        Metric.infDist v (diamPoints A : Set ℝ²) < 2 * Real.sqrt ((unitEdges A).card : ℝ)) ∧
      ((P.card : ℝ) < Metric.infDist v (diamPoints A : Set ℝ²) + 1 →
        (P.card : ℝ) ≤ 2 * Real.sqrt (((unitEdges A).card : ℝ) + 1)) := by
  set Δ := Metric.infDist v (diamPoints A : Set ℝ²) with hΔdef
  have hvC : v ∈ core A := hP.cornersR_subset_core ((mem_cornersR P v).2 hv)
  have hvT : ∀ t ∈ diamPoints A, Δ ≤ dist t v := fun t ht => by
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 ht)
  have hu0 : (0 : ℝ) ≤ ((unitEdges A).card : ℝ) := Nat.cast_nonneg _
  have hk4 : (4 : ℝ) ≤ P.card := by exact_mod_cast hP.four_le_card hsep htf hF hb
  constructor
  · intro hk
    have hf1 : (⌊Δ / 2⌋₊ : ℝ) ≤ Δ / 2 := Nat.floor_le (by linarith)
    have hf2 : Δ / 2 < (⌊Δ / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfP : 2 * ⌊Δ / 2⌋₊ ≤ P.card := by
      have h : (2 * ⌊Δ / 2⌋₊ : ℝ) ≤ P.card := by linarith
      exact_mod_cast h
    set I := (core A).filter (fun x => dist x v ≤ ⌊Δ / 2⌋₊) with hIdef
    have hvI : v ∈ I := Finset.mem_filter.2 ⟨hvC, by rw [dist_self]; positivity⟩
    have hIC : I ⊆ core A := Finset.filter_subset _ _
    have hD : ∀ t ∈ diamPoints A, Δ - ⌊Δ / 2⌋₊ ≤ Metric.infDist t (I : Set ℝ²) := by
      intro t ht
      rw [Metric.le_infDist ⟨v, Finset.mem_coe.2 hvI⟩]
      intro x hx
      have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      have h1 := hvT t ht
      have h2 := dist_triangle t x v
      linarith
    have hwalk := hP.walk_sidesIn hsep htf hF hb hv ⌊Δ / 2⌋₊ hfP I
      (fun x hx hxv => Finset.mem_filter.2 ⟨hx, hxv⟩)
    have hk1 := hA.kcount_polygon hsep htf I ⟨v, hvI⟩ hIC (Δ - ⌊Δ / 2⌋₊) (by linarith) hD hF hP
    have hT : ((touchedEdges A (fun x => Metric.infDist x (I : Set ℝ²)) 0
        (Δ - ⌊Δ / 2⌋₊)).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
      exact_mod_cast card_touchedEdges_le A _ 0 _
    have hw : (2 * ⌊Δ / 2⌋₊ : ℝ) ≤ ((sidesIn P I).card : ℝ) := by exact_mod_cast hwalk
    have hA1 : (6 + 2 * (⌊Δ / 2⌋₊ : ℝ)) * (Δ - ⌊Δ / 2⌋₊) ≤ 2 * ((unitEdges A).card : ℝ) := by
      have hd0 : (0 : ℝ) ≤ Δ - ⌊Δ / 2⌋₊ := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hw hd0]
    have hθ : 0 ≤ (Δ - 2 * ⌊Δ / 2⌋₊) * (2 - (Δ - 2 * ⌊Δ / 2⌋₊)) :=
      mul_nonneg (by linarith) (by linarith)
    have hkey : (Δ / 2) ^ 2 < ((unitEdges A).card : ℝ) := by nlinarith
    have hsq : Real.sqrt ((Δ / 2) ^ 2) < Real.sqrt ((unitEdges A).card : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) hkey
    rw [Real.sqrt_sq (by linarith)] at hsq
    linarith
  · intro hk
    have hD : ∀ t ∈ diamPoints A, Δ - (P.card : ℝ) / 2 ≤
        Metric.infDist t ((cornersR P : Finset ℝ²) : Set ℝ²) := by
      intro t ht
      rw [Metric.le_infDist ⟨v, Finset.mem_coe.2 ((mem_cornersR P v).2 hv)⟩]
      intro x hx
      have hx' := (mem_cornersR P x).1 (Finset.mem_coe.1 hx)
      have h0 := hP.two_mul_dist_le_card hsep htf hF hb hv hx'
      have h1 := hvT t ht
      have h2 := dist_triangle t x v
      linarith
    have hall : sidesIn P (cornersR P) = Erdos99.cSides P := by
      unfold sidesIn
      apply Finset.filter_true_of_mem
      intro e he z hz
      have hzP : z ∈ P := by
        induction e using Sym2.ind with
        | mk a b =>
          have hs := hP.side_unit a b he
          rcases Sym2.mem_iff.1 hz with h | h
          · rw [h]
            exact hs.1
          · rw [h]
            exact hs.2.1
      rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
      exact hzP
    have hcard : (sidesIn P (cornersR P)).card = P.card := by
      rw [hall, ← hP.2.2.2]
      exact hP.card_bdryEdges hF
    have hk1 := hA.kcount_polygon hsep htf (cornersR P) ⟨v, (mem_cornersR P v).2 hv⟩
      hP.cornersR_subset_core (Δ - (P.card : ℝ) / 2) (by linarith) hD hF hP
    rw [hcard] at hk1
    have hT : ((touchedEdges A (fun x => Metric.infDist x ((cornersR P : Finset ℝ²) : Set ℝ²)) 0
        (Δ - (P.card : ℝ) / 2)).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
      exact_mod_cast card_touchedEdges_le A _ 0 _
    have hpos : 0 < (6 + (P.card : ℝ)) * ((Δ - (P.card : ℝ) / 2) - ((P.card : ℝ) / 2 - 1)) :=
      mul_pos (by linarith) (by linarith)
    have hkey : ((P.card : ℝ) / 2) ^ 2 ≤ ((unitEdges A).card : ℝ) + 1 := by nlinarith
    have hsq : Real.sqrt (((P.card : ℝ) / 2) ^ 2) ≤ Real.sqrt (((unitEdges A).card : ℝ) + 1) :=
      Real.sqrt_le_sqrt hkey
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith

theorem IsNormalForm.rim_bound {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {v : ℝ²} (hv : Erdos99.toC v ∈ P)
    (hΔ : 1 ≤ Metric.infDist v (diamPoints A : Set ℝ²)) :
    (Metric.infDist v (diamPoints A : Set ℝ²) + 1 ≤ P.card →
        Metric.infDist v (diamPoints A : Set ℝ²) < 2 * Real.sqrt ((unitEdges A).card : ℝ)) ∧
      ((P.card : ℝ) < Metric.infDist v (diamPoints A : Set ℝ²) + 1 →
        (P.card : ℝ) ≤ 2 * Real.sqrt (((unitEdges A).card : ℝ) + 1)) :=
  hA.isPinned.rim_bound hsep htf hF hb hP hv hΔ

/- ### `WALLS2:Z6` (rim law) for one bounded face -/

/-- `S^R`: the core points farther than `R` from the diametral points. -/
noncomputable def deepCore (A : Finset ℝ²) (R : ℝ) : Finset ℝ² :=
  (core A).filter (fun v => R < Metric.infDist v (diamPoints A : Set ℝ²))

theorem mem_deepCore (A : Finset ℝ²) (R : ℝ) (v : ℝ²) :
    v ∈ deepCore A R ↔ v ∈ core A ∧ R < Metric.infDist v (diamPoints A : Set ℝ²) := by
  unfold deepCore
  rw [Finset.mem_filter]

theorem sidesIn_mono (P : Finset ℂ) {S S' : Finset ℝ²} (h : S ⊆ S') : sidesIn P S ⊆ sidesIn P S' := by
  intro e he
  unfold sidesIn at he ⊢
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun z hz => h (he.2 z hz)⟩

/-- **`WALLS2:Z6` (rim law) for a bounded face.** For `R > 0`, the number `a_F(R)` of sides of a
bounded face `F` with both ends farther than `R` from `T` satisfies `a_F(R) < 4|C|/R`; if it is
positive, `R (6 + a_F(R)) ≤ 2u`. -/
theorem IsPinned.rim_law {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (R : ℝ) (hR : 0 < R) :
    ((sidesIn P (deepCore A R)).card : ℝ) < 4 * ((core A).card : ℝ) / R ∧
      (0 < (sidesIn P (deepCore A R)).card →
        R * (6 + ((sidesIn P (deepCore A R)).card : ℝ)) ≤ 2 * ((unitEdges A).card : ℝ)) := by
  have hC4 : 4 ≤ (core A).card := by
    have h1 := Finset.card_le_card hP.1
    rw [cVerts_card] at h1
    exact (hP.four_le_card hsep htf hF hb).trans h1
  have hC4' : (4 : ℝ) ≤ ((core A).card : ℝ) := by exact_mod_cast hC4
  have hU := card_unitEdges_add_four_le A hsep htf (by omega)
  have hU' : ((unitEdges A).card : ℝ) + 4 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast hU
  -- the bound when some side is counted
  have hpos : 0 < (sidesIn P (deepCore A R)).card →
      R * (6 + ((sidesIn P (deepCore A R)).card : ℝ)) ≤ 2 * ((unitEdges A).card : ℝ) := by
    intro ha
    obtain ⟨e, he⟩ := Finset.card_pos.1 ha
    have he' := he
    unfold sidesIn at he'
    rw [Finset.mem_filter] at he'
    obtain ⟨z, hz⟩ : ∃ z, z ∈ e := ⟨e.out.1, Sym2.out_fst_mem e⟩
    have hc := (mem_deepCore A R _).1 (he'.2 z hz)
    set ψ : ℝ² → ℝ := fun v => -Metric.infDist v (diamPoints A : Set ℝ²) with hψ
    have hψL : LipschitzWith 1 ψ := by
      refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      rw [hψ, dist_neg_neg]
      exact (Metric.lipschitz_infDist_pt (diamPoints A : Set ℝ²)).dist_le_mul x y
    have hcut : ∀ r ∈ Set.Ioo (-R) 0, (6 + ((sidesIn P (deepCore A R)).card : ℝ)) / 2 ≤
        ((edgesLeaving A (sublevelCore A ψ r)).card : ℝ) := by
      intro r hr
      have hsub : deepCore A R ⊆ sublevelCore A ψ r := by
        intro v hv
        have hv' := (mem_deepCore A R v).1 hv
        rw [mem_sublevelCore]
        refine ⟨hv'.1, ?_⟩
        show -Metric.infDist v (diamPoints A : Set ℝ²) < r
        linarith [hr.1, hv'.2]
      have hne : (sublevelCore A ψ r).Nonempty := ⟨_, hsub (he'.2 z hz)⟩
      have hSC : sublevelCore A ψ r ⊆ core A := fun v hv => ((mem_sublevelCore A ψ r v).1 hv).1
      have hST : ∀ p ∈ sublevelCore A ψ r, p ∉ diamPoints A := by
        intro p hp hpT
        have h1 : -Metric.infDist p (diamPoints A : Set ℝ²) < r := ((mem_sublevelCore A ψ r p).1 hp).2
        rw [Metric.infDist_zero_of_mem (Finset.mem_coe.2 hpT)] at h1
        linarith [hr.2]
      have h1 := hA.cut_ineq_polygon hsep htf _ hne hSC hST hF hP
      have h2 := Finset.card_le_card (sidesIn_mono P hsub)
      have h1' : (6 : ℝ) + ((sidesIn P (sublevelCore A ψ r)).card : ℝ) ≤
          2 * ((edgesLeaving A (sublevelCore A ψ r)).card : ℝ) := by exact_mod_cast h1
      have h2' : ((sidesIn P (deepCore A R)).card : ℝ) ≤ ((sidesIn P (sublevelCore A ψ r)).card : ℝ) := by
        exact_mod_cast h2
      linarith
    have hint := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : -R ≤ (0 : ℝ))
      intervalIntegrable_const (intervalIntegrable_card_edgesLeaving A ψ (-R) 0) hcut
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add] at hint
    have hZ1 := coarea_sublevel A ψ hψL (-R) 0
    have hT : ((touchedEdges A ψ (-R) 0).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
      exact_mod_cast card_touchedEdges_le A ψ (-R) 0
    nlinarith
  refine ⟨?_, hpos⟩
  rw [lt_div_iff₀ hR]
  rcases Nat.eq_zero_or_pos (sidesIn P (deepCore A R)).card with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul]
    linarith
  · have h := hpos h0
    linarith

theorem IsNormalForm.rim_law {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (R : ℝ) (hR : 0 < R) :
    ((sidesIn P (deepCore A R)).card : ℝ) < 4 * ((core A).card : ℝ) / R ∧
      (0 < (sidesIn P (deepCore A R)).card →
        R * (6 + ((sidesIn P (deepCore A R)).card : ℝ)) ≤ 2 * ((unitEdges A).card : ℝ)) :=
  hA.isPinned.rim_law hsep htf hF hb hP R hR

end Erdos99Lean
