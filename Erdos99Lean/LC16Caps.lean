module

public import Erdos99Lean.K5Outer

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC16 (part one): `CAPS:C5(a)` from `Bonnesen` alone

Workspace file `data/erdos-99/lean/Erdos99Lean/LC16Caps.lean` (Lean push LC16, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `CAPS:C5(a)` (`data/erdos-99/g3/CAPS.md`, Theorem C5 (a)): if every edge of `conv T` has length at most `εD`, the
  caps hold at most `(ε·tan(arcsin ε) + o(1))·n` rattlers. This is LC15's named hypothesis `C5aCaps` (`K5Outer.lean`),
  with its statement unchanged, proved here from the one named hypothesis `Bonnesen` (`S0a.lean`; Bonnesen's
  inequality, 1921): `c5aCaps_of_bonnesen`. The Lean proves the sharper coefficient `ε²` (`ε² ≤ ε·tan(arcsin ε)`).
* `KCOUNT:§K5` item 3 and `KCOUNT:K0.1`: LC15's `k5Outer_of_b42` and its compositions with `C5aCaps` discharged
  (`k5Outer_of_bonnesen_b42`; the compositions are in `LC16Chain.lean`).

## Route against the prose

The write-up bounds each cap by a triangle (`CAPS:C2` (b), `CAPS:C4`) and sums. The Lean takes a shorter route to the
same stated bound, with no cap, no triangle and no `PalCompletion`:

1. `o` is the centre and `R_A` the radius of the smallest disc holding `conv A`; `ρ_A = ((R_A − D/2)(R_A + D/2))^{1/2}`.
   Every diametral pair's midpoint is within `ρ_A` of `o` (`s0b_hull`, the hull variant of `FAMILIES:S0` (b)), so every
   point of `T` is at distance at least `D/2 − ρ_A` from `o`, and `T` is symmetric about `o` up to `2ρ_A`.
2. **The inscribed disc.** If every edge of `conv T` has length at most `L` (`2ρ_A ≤ L`, `L/2 ≤ D/2 − ρ_A`), then in
   every direction `u` some point of `T` has `⟨u, t − o⟩ ≥ ((D/2 − ρ_A)² − L²/4)^{1/2} − 2ρ_A`: otherwise every point
   of `T` is farther than `L/2` from the line through `o` in direction `u`, on both sides of it, and the bridge (the
   pair of points on the two sides whose segment crosses that line highest) is an edge of `conv T` longer than `L`.
   So the open disc about `o` of that radius lies in `conv T`.
3. A cap rattler is a point of `A` outside the interior of `conv T`, hence outside that disc, and inside `B̄(o, R_A)`.
   The truncated cells of the cap rattlers are disjoint, of area at least `√3/2`, and lie in the annulus between the
   radii `c − 1/√3` and `R_A + 1/√3`.
4. With `Bonnesen`: `R_A − D/2 ≤ (2D/√3)^{1/2}` (`IsOptimal.s0a_hull_bon`), so `ρ_A` and `R_A − D/2` are `O(D^{3/4})`;
   with `P:Theorem 11`'s upper half (`diamUpper`), `n ≥ (π/(2√3))(D − 2/√3)²`. The annulus has area
   `πD²(ε²/4 + O(D^{−1/4}))`, which gives `(ε² + θ)·n` for large `n`.

## Credit

The statement and the setting are `CAPS.md` C5 (a)'s; the route above is this push's. Uses LC4's and LC5's hull variant
of `FAMILIES:S0` (`s0b_hull`, `IsOptimal.s0a_hull_bon`, `hull_facts`, `hullRadius_ge`; `S0a.lean`, `L4Hull.lean`),
LC8's truncated cells (`card_mul_le_volume`, `TruncCells.lean`; the Factory's `E99.DensityBound.voronoiCell`,
Apache-2.0, vendored), LC3's `diamUpper` (`DiamBounds.lean`), LC1's `card_le_nine_diam_sq` and `le_of_sq_le_sq'`
(`CaseH.lean`), LC10's `dist_lt_of_mem_voronoiCell` (`Z4Count.lean`), LC8's frame lemmas (`norm_sq_eq_frame`,
`inner_rot_eq_det2`, `unit_coord`; `Tube.lean`, `Collars.lean`), LC3's `abs_det2_le` and `midpoint_apply`
(`Centre.lean`), LC12's Hahn–Banach pattern (`Z5Rim.lean`, `exists_unit_sep`), LC15's `C5aCaps`, `capRattlers`,
`k5Outer_of_b42` (`K5Outer.lean`). Mathlib: `geometric_hahn_banach_closed_point`, `EuclideanSpace.volume_ball_fin_two`,
`Real.tan_arcsin`.

## Theorems, in plain words

* `lt_or_lt_neg_of_sq_lt`: `a ≥ 0` and `a² < x²` give `a < x` or `x < −a`.
* `det2_eq_frame`: for a unit `u`, `det2 a b = ⟨u, a⟩·det2 u b − det2 u a·⟨u, b⟩`.
* **`exists_bridge`**: a finite set with points on both sides of a line and none on it (coordinates `X ≠ 0` across,
  `Y` along) has a pair `v` (`X v > 0`), `w` (`X w < 0`) with every point of the set on or below the line through
  them: `(X v − X w)(Y y − Y w) − (Y v − Y w)(X y − X w) ≤ 0`.
* **`exists_support_ge`**: (`T` finite and non-empty, `‖u‖ = 1`, `0 ≤ ρ`, `2ρ ≤ L`, `L/2 ≤ r`; every `t ∈ T` has a
  partner `t′ ∈ T` with `‖(t − o) + (t′ − o)‖ ≤ 2ρ`; every `t ∈ T` has `|t − o| ≥ r`; every pair `a ≠ b` of `T` with all
  of `T` on the closed left of the line from `a` to `b` has `|a − b| ≤ L`) some `t ∈ T` has
  `⟨u, t − o⟩ ≥ (r² − L²/4)^{1/2} − 2ρ`.
* `ball_subset_convexHull_of_support`: if in every unit direction `u` some `t ∈ T` has `⟨u, t − o⟩ ≥ c`, the open disc
  `B(o, c)` lies in `conv T`.
* **`ball_subset_hull_diamPoints`**: for every finite non-empty `A` whose edges of `conv T` all have length at most `L`,
  with `2ρ_A ≤ L` and `L/2 ≤ D/2 − ρ_A`: `B(o_A, ((D/2 − ρ_A)² − L²/4)^{1/2} − 2ρ_A) ⊆ conv T`.
* **`card_annulus_le`**: for a 1-separated `A` and `Y ⊆ A` with `c ≤ |y − o| ≤ R` for `y ∈ Y` (`1/√3 ≤ c ≤ R`):
  `|Y|·√3/2 + π(c − 1/√3)² ≤ π(R + 1/√3)²`.
* `caps_annulus_arith`: the arithmetic of the annulus: with `ρ ≤ κD`, `D/2 ≤ R ≤ D/2 + κD`, `1/√3 ≤ κD`,
  `40κ ≤ 1 − ε²`, `εD/2 ≤ D/2 − ρ`, the inner radius `c = ((D/2 − ρ)² − (εD)²/4)^{1/2} − 2ρ` has `1/√3 ≤ c ≤ R`, and the
  count above gives `N·√3/2 ≤ πD²(ε²/4 + 10κ)`.
* **`capRattlers_card_mul_le`**: for every 1-separated finite non-empty `A` whose edges of `conv T` all have length at
  most `εD` (`0 < ε < 1`), with `ρ_A ≤ κD`, `R_A ≤ D/2 + κD`, `1/√3 ≤ κD`, `2κ ≤ ε`, `40κ ≤ 1 − ε²`:
  `|capRattlers A|·√3/2 ≤ πD²(ε²/4 + 10κ)`. No optimality and no named hypothesis.
* `rho_radius_le`: for `D ≥ 1`, `κ > 0`, `(2/κ)⁴ ≤ D`, `D/2 ≤ R` and `R − D/2 ≤ (2D/√3)^{1/2}`:
  `((R − D/2)(R + D/2))^{1/2} ≤ κD`, `R ≤ D/2 + κD` and `1/√3 ≤ κD`.
* `pi_mul_sq_le_of_diamUpper`: `D ≤ (2√3·n/π)^{1/2} + 2/√3` and `D ≥ 2/√3` give `π(D − 2/√3)² ≤ 2√3·n`.
* `caps_final_arith`: from `N·√3/2 ≤ πD²(ε²/4 + 10κ)`, `π(D − 2/√3)² ≤ 2√3·n`, `1/√3 ≤ κD` and `κ(44 + 4θ) ≤ θ`:
  `N ≤ (ε² + θ)·n`.
* **`capRattlers_card_le_sq`**: (`Bonnesen`) for `0 < ε < 1` and `θ > 0` there is `N` such that every lex-minimal
  optimum of size `n ≥ N` whose edges of `conv T` all have length at most `εD` has at most `(ε² + θ)·n` cap rattlers.
* **`c5aCaps_of_bonnesen`**: `Bonnesen → C5aCaps` (`CAPS:C5(a)`, LC15's statement unchanged).
* `k5Outer_of_bonnesen_b42`: `Bonnesen → B42Pockets → K5Outer` (`KCOUNT:§K5` item 3).

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Two small facts -/

/-- `a ≥ 0` and `a² < x²` give `a < x` or `x < -a`. -/
theorem lt_or_lt_neg_of_sq_lt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x ^ 2) : a < x ∨ x < -a := by
  have ha' : 0 ≤ a := ha
  rcases lt_or_ge x 0 with hx | hx
  · right
    by_contra hc
    have hc' : -a ≤ x := not_lt.1 hc
    have h1 : (-x) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    linarith
  · left
    by_contra hc
    have h1 : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx (not_lt.1 hc) 2
    linarith

/-- For a unit `u`: `det2 a b = ⟨u, a⟩·det2 u b − det2 u a·⟨u, b⟩`. -/
theorem det2_eq_frame {u : ℝ²} (hu : ‖u‖ = 1) (a b : ℝ²) :
    Erdos99.det2 a b = inner ℝ u a * Erdos99.det2 u b - Erdos99.det2 u a * inner ℝ u b := by
  have h := unit_coord hu
  rw [Erdos99.inner_coord, Erdos99.inner_coord]
  unfold Erdos99.det2
  linear_combination (-(a 0 * b 1 - a 1 * b 0)) * h

/- ### The bridge -/

/-- **The bridge.** A finite set with a point on each side of a line (`X > 0`, `X < 0`) and none on it has a pair
`v`, `w` on the two sides with every point of the set on or below the line through them. -/
theorem exists_bridge (T : Finset ℝ²) (X Y : ℝ² → ℝ) (hpos : ∃ v ∈ T, 0 < X v) (hneg : ∃ w ∈ T, X w < 0)
    (hne : ∀ y ∈ T, X y ≠ 0) :
    ∃ v ∈ T, ∃ w ∈ T, 0 < X v ∧ X w < 0 ∧
      ∀ y ∈ T, (X v - X w) * (Y y - Y w) - (Y v - Y w) * (X y - X w) ≤ 0 := by
  obtain ⟨v0, hv0, hv0X⟩ := hpos
  obtain ⟨w0, hw0, hw0X⟩ := hneg
  have hPne : ((T.filter (fun v => 0 < X v)) ×ˢ (T.filter (fun w => X w < 0))).Nonempty :=
    ⟨(v0, w0), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hv0, hv0X⟩, Finset.mem_filter.2 ⟨hw0, hw0X⟩⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image ((T.filter (fun v => 0 < X v)) ×ˢ (T.filter (fun w => X w < 0)))
    (fun q : ℝ² × ℝ² => (X q.1 * Y q.2 - X q.2 * Y q.1) / (X q.1 - X q.2)) hPne
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  obtain ⟨hvT, hvX⟩ := Finset.mem_filter.1 hp1
  obtain ⟨hwT, hwX⟩ := Finset.mem_filter.1 hp2
  refine ⟨p.1, hvT, p.2, hwT, hvX, hwX, fun y hy => ?_⟩
  have hd : 0 < X p.1 - X p.2 := by linarith
  rcases lt_or_gt_of_ne (hne y hy) with hyX | hyX
  · -- `X y < 0`: compare with the pair `(p.1, y)`
    have hmem : (p.1, y) ∈ (T.filter (fun v => 0 < X v)) ×ˢ (T.filter (fun w => X w < 0)) :=
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hvT, hvX⟩, Finset.mem_filter.2 ⟨hy, hyX⟩⟩
    have h1 : (X p.1 * Y y - X y * Y p.1) / (X p.1 - X y) ≤
        (X p.1 * Y p.2 - X p.2 * Y p.1) / (X p.1 - X p.2) := hmax (p.1, y) hmem
    have hd' : 0 < X p.1 - X y := by linarith
    rw [div_le_div_iff₀ hd' hd] at h1
    have key : X p.1 * ((X p.1 - X p.2) * (Y y - Y p.2) - (Y p.1 - Y p.2) * (X y - X p.2)) =
        (X p.1 * Y y - X y * Y p.1) * (X p.1 - X p.2) - (X p.1 * Y p.2 - X p.2 * Y p.1) * (X p.1 - X y) := by
      ring
    by_contra hcon
    have hpos' := mul_pos hvX (not_le.1 hcon)
    linarith
  · -- `0 < X y`: compare with the pair `(y, p.2)`
    have hmem : (y, p.2) ∈ (T.filter (fun v => 0 < X v)) ×ˢ (T.filter (fun w => X w < 0)) :=
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hy, hyX⟩, Finset.mem_filter.2 ⟨hwT, hwX⟩⟩
    have h1 : (X y * Y p.2 - X p.2 * Y y) / (X y - X p.2) ≤
        (X p.1 * Y p.2 - X p.2 * Y p.1) / (X p.1 - X p.2) := hmax (y, p.2) hmem
    have hd' : 0 < X y - X p.2 := by linarith
    rw [div_le_div_iff₀ hd' hd] at h1
    have key : (-(X p.2)) * ((X p.1 - X p.2) * (Y y - Y p.2) - (Y p.1 - Y p.2) * (X y - X p.2)) =
        (X y * Y p.2 - X p.2 * Y y) * (X p.1 - X p.2) - (X p.1 * Y p.2 - X p.2 * Y p.1) * (X y - X p.2) := by
      ring
    by_contra hcon
    have hpos' := mul_pos (neg_pos.2 hwX) (not_le.1 hcon)
    linarith

/- ### The support bound -/

/-- **The support bound.** Let `T` be finite and non-empty, `u` a unit vector, `0 ≤ ρ`, `2ρ ≤ L`, `L/2 ≤ r`. Suppose
every `t ∈ T` has a partner `t' ∈ T` with `‖(t − o) + (t' − o)‖ ≤ 2ρ`, every `t ∈ T` is at distance at least `r` from
`o`, and every edge of `conv T` (a pair `a ≠ b` of `T` with all of `T` on the closed left of the line from `a` to `b`)
has length at most `L`. Then some `t ∈ T` has `⟨u, t − o⟩ ≥ (r² − L²/4)^{1/2} − 2ρ`. -/
theorem exists_support_ge {T : Finset ℝ²} {o u : ℝ²} {r ρ L : ℝ} (hu : ‖u‖ = 1) (hT : T.Nonempty)
    (hρ : 0 ≤ ρ) (hρL : 2 * ρ ≤ L) (hLr : L / 2 ≤ r)
    (hpair : ∀ t ∈ T, ∃ t' ∈ T, ‖(t - o) + (t' - o)‖ ≤ 2 * ρ)
    (hr : ∀ t ∈ T, r ≤ dist t o)
    (hedge : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (∀ y ∈ T, 0 ≤ Erdos99.det2 (b - a) (y - a)) → dist a b ≤ L) :
    ∃ t ∈ T, Real.sqrt (r ^ 2 - L ^ 2 / 4) - 2 * ρ ≤ inner ℝ u (t - o) := by
  by_contra hcon
  have hYlt : ∀ t ∈ T, inner ℝ u (t - o) < Real.sqrt (r ^ 2 - L ^ 2 / 4) - 2 * ρ := by
    intro t ht
    by_contra hge
    exact hcon ⟨t, ht, not_lt.1 hge⟩
  have hL0 : 0 ≤ L := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hq : (L / 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hLr 2
  have hq' : L ^ 2 / 4 ≤ r ^ 2 := by
    have e : (L / 2) ^ 2 = L ^ 2 / 4 := by ring
    rw [← e]
    exact hq
  have hS0 : 0 ≤ Real.sqrt (r ^ 2 - L ^ 2 / 4) := Real.sqrt_nonneg _
  have hSsq : Real.sqrt (r ^ 2 - L ^ 2 / 4) ^ 2 = r ^ 2 - L ^ 2 / 4 := Real.sq_sqrt (by linarith)
  generalize Real.sqrt (r ^ 2 - L ^ 2 / 4) = S at hYlt hS0 hSsq
  -- the frame: across `X = det2 u (· - o)`, along `Y = ⟨u, · - o⟩`
  have hXY : ∀ y : ℝ², dist y o ^ 2 = Erdos99.det2 u (y - o) ^ 2 + inner ℝ u (y - o) ^ 2 := by
    intro y
    rw [dist_eq_norm, norm_sq_eq_frame hu (y - o), inner_rot_eq_det2]
  have hYgt : ∀ t ∈ T, -S < inner ℝ u (t - o) := by
    intro t ht
    obtain ⟨t', ht', hn⟩ := hpair t ht
    have h1 := abs_real_inner_le_norm u ((t - o) + (t' - o))
    rw [hu, one_mul, inner_add_right] at h1
    have h2 := neg_abs_le (inner ℝ u (t - o) + inner ℝ u (t' - o))
    have h3 := hYlt t' ht'
    linarith
  have hXbig : ∀ t ∈ T, (L / 2) ^ 2 < Erdos99.det2 u (t - o) ^ 2 := by
    intro t ht
    have h1 := hXY t
    have h3 : r ^ 2 ≤ dist t o ^ 2 := pow_le_pow_left₀ hr0 (hr t ht) 2
    have h4 := hYlt t ht
    have h6 : inner ℝ u (t - o) ^ 2 < S ^ 2 := sq_lt_sq' (hYgt t ht) (by linarith)
    have h7 : (L / 2) ^ 2 = L ^ 2 / 4 := by ring
    linarith
  have hXside : ∀ t ∈ T, L / 2 < Erdos99.det2 u (t - o) ∨ Erdos99.det2 u (t - o) < -(L / 2) :=
    fun t ht => lt_or_lt_neg_of_sq_lt (by linarith) (hXbig t ht)
  -- a point on each side
  obtain ⟨t0, ht0⟩ := hT
  obtain ⟨t1, ht1, hn01⟩ := hpair t0 ht0
  have hsum : |Erdos99.det2 u (t0 - o) + Erdos99.det2 u (t1 - o)| ≤ 2 * ρ := by
    have h1 := abs_det2_le u ((t0 - o) + (t1 - o))
    rw [hu, one_mul] at h1
    have h2 : Erdos99.det2 u ((t0 - o) + (t1 - o)) = Erdos99.det2 u (t0 - o) + Erdos99.det2 u (t1 - o) := by
      simp only [Erdos99.det2, PiLp.add_apply]
      ring
    rw [h2] at h1
    exact h1.trans hn01
  obtain ⟨hsum1, hsum2⟩ := abs_le.1 hsum
  have hpos : ∃ v ∈ T, 0 < Erdos99.det2 u (v - o) := by
    rcases hXside t0 ht0 with h | h
    · exact ⟨t0, ht0, by linarith⟩
    · rcases hXside t1 ht1 with h' | h'
      · exact ⟨t1, ht1, by linarith⟩
      · exfalso
        linarith
  have hneg : ∃ w ∈ T, Erdos99.det2 u (w - o) < 0 := by
    rcases hXside t0 ht0 with h | h
    · rcases hXside t1 ht1 with h' | h'
      · exfalso
        linarith
      · exact ⟨t1, ht1, by linarith⟩
    · exact ⟨t0, ht0, by linarith⟩
  have hne : ∀ y ∈ T, Erdos99.det2 u (y - o) ≠ 0 := by
    intro y hy h0
    rcases hXside y hy with h | h
    · linarith
    · linarith
  obtain ⟨v, hv, w, hw, hvX, hwX, hbr⟩ := exists_bridge T (fun y : ℝ² => Erdos99.det2 u (y - o))
    (fun y : ℝ² => inner ℝ u (y - o)) hpos hneg hne
  have hvX' : 0 < Erdos99.det2 u (v - o) := hvX
  have hwX' : Erdos99.det2 u (w - o) < 0 := hwX
  have hbr' : ∀ y ∈ T, (Erdos99.det2 u (v - o) - Erdos99.det2 u (w - o)) * (inner ℝ u (y - o) - inner ℝ u (w - o)) -
      (inner ℝ u (v - o) - inner ℝ u (w - o)) * (Erdos99.det2 u (y - o) - Erdos99.det2 u (w - o)) ≤ 0 := hbr
  -- the bridge is an edge of `conv T`, from `w` to `v`
  have hwv : w ≠ v := by
    intro h
    rw [h] at hwX'
    linarith
  have hlin : ∀ a b : ℝ², Erdos99.det2 u (a - b) = Erdos99.det2 u (a - o) - Erdos99.det2 u (b - o) := by
    intro a b
    rw [show a - b = (a - o) - (b - o) by abel, Erdos99.det2_sub_right]
  have hlin' : ∀ a b : ℝ², inner ℝ u (a - b) = inner ℝ u (a - o) - inner ℝ u (b - o) := by
    intro a b
    rw [show a - b = (a - o) - (b - o) by abel, inner_sub_right]
  have hdet : ∀ y ∈ T, 0 ≤ Erdos99.det2 (v - w) (y - w) := by
    intro y hy
    have h1 := hbr' y hy
    rw [det2_eq_frame hu (v - w) (y - w), hlin v w, hlin y w, hlin' v w, hlin' y w]
    linarith
  have hle := hedge w hw v hv hwv hdet
  -- but it is longer than `L`
  have hvL : L / 2 < Erdos99.det2 u (v - o) := by
    rcases hXside v hv with h | h
    · exact h
    · linarith
  have hwL : Erdos99.det2 u (w - o) < -(L / 2) := by
    rcases hXside w hw with h | h
    · linarith
    · exact h
  have h7 : dist w v ^ 2 = Erdos99.det2 u (w - v) ^ 2 + inner ℝ u (w - v) ^ 2 := by
    rw [dist_eq_norm, norm_sq_eq_frame hu (w - v), inner_rot_eq_det2]
  have h8 : L ^ 2 < dist w v ^ 2 := by
    rw [h7, hlin w v]
    have hp := mul_pos (show 0 < Erdos99.det2 u (v - o) - Erdos99.det2 u (w - o) - L by linarith)
      (show 0 < Erdos99.det2 u (v - o) - Erdos99.det2 u (w - o) + L by linarith)
    nlinarith [sq_nonneg (inner ℝ u (w - v))]
  have h9 : dist w v ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
  linarith

/- ### The disc in the hull -/

/-- If in every unit direction `u` some `t ∈ T` has `⟨u, t − o⟩ ≥ c`, the open disc `B(o, c)` lies in `conv T`. -/
theorem ball_subset_convexHull_of_support {T : Finset ℝ²} {o : ℝ²} {c : ℝ}
    (h : ∀ u : ℝ², ‖u‖ = 1 → ∃ t ∈ T, c ≤ inner ℝ u (t - o)) :
    Metric.ball o c ⊆ convexHull ℝ (T : Set ℝ²) := by
  intro y hy
  by_contra hyT
  obtain ⟨f, c0, hfT, hfy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (T : Set ℝ²))
    (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hyT
  have hwf : ∀ x : ℝ², inner ℝ ((InnerProductSpace.toDual ℝ ℝ²).symm f) x = f x :=
    fun x => InnerProductSpace.toDual_symm_apply
  have hneg : ∀ t ∈ T, inner ℝ ((InnerProductSpace.toDual ℝ ℝ²).symm f) (t - y) < 0 := by
    intro t ht
    rw [inner_sub_right, hwf, hwf]
    have := hfT t (subset_convexHull ℝ _ (Finset.mem_coe.2 ht))
    linarith
  generalize (InnerProductSpace.toDual ℝ ℝ²).symm f = w at hneg
  obtain ⟨e, he⟩ := exists_norm_eq ℝ² (zero_le_one (α := ℝ))
  by_cases hw0 : w = 0
  · obtain ⟨t, ht, -⟩ := h e he
    have h0 := hneg t ht
    rw [hw0, inner_zero_left] at h0
    exact lt_irrefl 0 h0
  · have hun : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    obtain ⟨t, ht, htc⟩ := h (‖w‖⁻¹ • w) hun
    have h1 : inner ℝ (‖w‖⁻¹ • w) (t - y) < 0 := by
      rw [real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hw0)) (hneg t ht)
    have h2 : inner ℝ (‖w‖⁻¹ • w) (y - o) ≤ ‖‖w‖⁻¹ • w‖ * ‖y - o‖ := real_inner_le_norm _ _
    rw [hun, one_mul, ← dist_eq_norm] at h2
    have h3 : inner ℝ (‖w‖⁻¹ • w) (t - o) =
        inner ℝ (‖w‖⁻¹ • w) (t - y) + inner ℝ (‖w‖⁻¹ • w) (y - o) := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have h4 := Metric.mem_ball.1 hy
    linarith

/-- **The inscribed disc of `conv T`.** For a finite non-empty `A` whose edges of `conv T` all have length at most `L`,
with `2ρ_A ≤ L` and `L/2 ≤ D/2 − ρ_A`: the open disc about `o_A` of radius `((D/2 − ρ_A)² − L²/4)^{1/2} − 2ρ_A` lies in
`conv T`. -/
theorem ball_subset_hull_diamPoints {A : Finset ℝ²} (hA : A.Nonempty) {L : ℝ}
    (hedge : ∀ v w : ℝ², IsEdgeT A v w → dist v w ≤ L) (h1 : 2 * hullRho A ≤ L)
    (h2 : L / 2 ≤ Metric.diam (A : Set ℝ²) / 2 - hullRho A) :
    Metric.ball (hullCentre A)
      (Real.sqrt ((Metric.diam (A : Set ℝ²) / 2 - hullRho A) ^ 2 - L ^ 2 / 4) - 2 * hullRho A) ⊆
      convexHull ℝ (diamPoints A : Set ℝ²) := by
  apply ball_subset_convexHull_of_support
  intro u hu
  have hρ0 : 0 ≤ hullRho A := by
    unfold hullRho
    exact Real.sqrt_nonneg _
  obtain ⟨t0, ht0, w0, hw0, htw0⟩ := exists_dist_eq_diam A hA
  have hT : (diamPoints A).Nonempty := ⟨t0, (mem_diamPoints A t0).2 ⟨ht0, w0, hw0, htw0⟩⟩
  have hmid : ∀ t ∈ diamPoints A, ∃ t' ∈ diamPoints A, dist t t' = Metric.diam (A : Set ℝ²) ∧
      dist (midpoint ℝ t t') (hullCentre A) ≤ hullRho A := by
    intro t ht
    obtain ⟨htA, q, hq, htq⟩ := (mem_diamPoints A t).1 ht
    have hqt : dist q t = Metric.diam (A : Set ℝ²) := by
      rw [dist_comm]
      exact htq
    exact ⟨q, (mem_diamPoints A q).2 ⟨hq, t, htA, hqt⟩, htq, (s0b_hull htA hq htq).1⟩
  refine exists_support_ge hu hT hρ0 h1 h2 ?_ ?_ ?_
  · intro t ht
    obtain ⟨t', ht', -, hm⟩ := hmid t ht
    refine ⟨t', ht', ?_⟩
    have e : (t - hullCentre A) + (t' - hullCentre A) = (2 : ℝ) • (midpoint ℝ t t' - hullCentre A) := by
      rw [Erdos99.plane_ext_iff]
      constructor
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, midpoint_apply]
        ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, midpoint_apply]
        ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← dist_eq_norm]
    linarith
  · intro t ht
    obtain ⟨t', ht', htt', hm⟩ := hmid t ht
    have e3 : (1 / 2 : ℝ) • (t - t') = (t - hullCentre A) - (midpoint ℝ t t' - hullCentre A) := by
      rw [Erdos99.plane_ext_iff]
      constructor
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, midpoint_apply]
        ring
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, midpoint_apply]
        ring
    have h4 := norm_sub_le (t - hullCentre A) (midpoint ℝ t t' - hullCentre A)
    rw [← e3, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← dist_eq_norm,
      ← dist_eq_norm, ← dist_eq_norm, htt'] at h4
    linarith
  · intro a ha b hb hab hdet
    have hT' : IsEdgeT A a b := by
      unfold IsEdgeT
      exact ⟨ha, hb, hab, hdet⟩
    exact hedge a b hT'

/- ### The count in an annulus -/

/-- **The count in an annulus.** For a 1-separated `A` and `Y ⊆ A` with `c ≤ |y − o| ≤ R` for every `y ∈ Y`
(`1/√3 ≤ c ≤ R`): `|Y|·√3/2 + π(c − 1/√3)² ≤ π(R + 1/√3)²` (the truncated cells lie between the two radii). -/
theorem card_annulus_le {A Y : Finset ℝ²} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hYA : Y ⊆ A)
    {o : ℝ²} {R c : ℝ} (hc : Real.sqrt 3 / 3 ≤ c) (hcR : c ≤ R)
    (hout : ∀ y ∈ Y, dist y o ≤ R) (hin : ∀ y ∈ Y, c ≤ dist y o) :
    (Y.card : ℝ) * (Real.sqrt 3 / 2) + Real.pi * (c - Real.sqrt 3 / 3) ^ 2 ≤
      Real.pi * (R + Real.sqrt 3 / 3) ^ 2 := by
  have hr0 : (0 : ℝ) ≤ Real.sqrt 3 / 3 := by positivity
  have hBm : MeasurableSet (Metric.ball o (c - Real.sqrt 3 / 3)) := Metric.isOpen_ball.measurableSet
  have hcells : ∀ y ∈ Y, E99.DensityBound.voronoiCell A y ⊆
      Metric.closedBall o (R + Real.sqrt 3 / 3) \ Metric.ball o (c - Real.sqrt 3 / 3) := by
    intro y hy z hz
    have hzy := dist_lt_of_mem_voronoiCell hz
    have h1 := hout y hy
    have h2 := hin y hy
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      have h3 := dist_triangle z y o
      linarith
    · rw [Metric.mem_ball, not_lt]
      have h3 := dist_triangle y z o
      rw [dist_comm y z] at h3
      linarith
  have hcount := card_mul_le_volume hsep hYA hcells
  have hsub : Metric.ball o (c - Real.sqrt 3 / 3) ⊆
      Metric.closedBall o (R + Real.sqrt 3 / 3) ∩ Metric.ball o (c - Real.sqrt 3 / 3) := by
    intro z hz
    refine ⟨?_, hz⟩
    rw [Metric.mem_closedBall]
    have h1 := Metric.mem_ball.1 hz
    linarith
  have hmono : MeasureTheory.volume (Metric.ball o (c - Real.sqrt 3 / 3)) ≤
      MeasureTheory.volume (Metric.closedBall o (R + Real.sqrt 3 / 3) ∩ Metric.ball o (c - Real.sqrt 3 / 3)) :=
    MeasureTheory.measure_mono hsub
  have htot : ENNReal.ofReal ((Y.card : ℝ) * (Real.sqrt 3 / 2)) +
      MeasureTheory.volume (Metric.ball o (c - Real.sqrt 3 / 3)) ≤
      MeasureTheory.volume (Metric.closedBall o (R + Real.sqrt 3 / 3)) := by
    have hadd := add_le_add hcount hmono
    rw [MeasureTheory.measure_sdiff_add_inter _ hBm] at hadd
    exact hadd
  rw [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_closedBall_fin_two] at htot
  have hc0 : (0 : ℝ) ≤ c - Real.sqrt 3 / 3 := by linarith
  have hR0 : (0 : ℝ) ≤ R + Real.sqrt 3 / 3 := by linarith
  have hN0 : (0 : ℝ) ≤ (Y.card : ℝ) * (Real.sqrt 3 / 2) := by positivity
  have hfin1 : ENNReal.ofReal (c - Real.sqrt 3 / 3) ^ 2 * ENNReal.ofReal Real.pi ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hfin2 : ENNReal.ofReal (R + Real.sqrt 3 / 3) ^ 2 * ENNReal.ofReal Real.pi ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin2 htot
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin1, ENNReal.toReal_ofReal hN0] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal hR0,
    ENNReal.toReal_ofReal Real.pi_pos.le] at hreal
  linarith

/- ### The arithmetic of the annulus -/

/-- **The arithmetic of the annulus.** With `ρ ≤ κD`, `D/2 ≤ R ≤ D/2 + κD`, `1/√3 ≤ κD`, `40κ ≤ 1 − ε²` and
`εD/2 ≤ D/2 − ρ`: the inner radius `c = ((D/2 − ρ)² − (εD)²/4)^{1/2} − 2ρ` has `1/√3 ≤ c ≤ R`, and the count
`N·√3/2 + π(c − 1/√3)² ≤ π(R + 1/√3)²` gives `N·√3/2 ≤ πD²(ε²/4 + 10κ)`. -/
theorem caps_annulus_arith {N D R ρ ε κ : ℝ} (hD0 : 0 < D) (hρ0 : 0 ≤ ρ) (hε0 : 0 < ε) (hκ0 : 0 < κ)
    (hκ40 : 40 * κ ≤ 1 - ε ^ 2) (hρ : ρ ≤ κ * D) (hRge : D / 2 ≤ R) (hR : R ≤ D / 2 + κ * D)
    (h3 : Real.sqrt 3 / 3 ≤ κ * D) (h2 : ε * D / 2 ≤ D / 2 - ρ) :
    Real.sqrt 3 / 3 ≤ Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) - 2 * ρ ∧
    Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) - 2 * ρ ≤ R ∧
    (N * (Real.sqrt 3 / 2) +
        Real.pi * (Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) - 2 * ρ - Real.sqrt 3 / 3) ^ 2 ≤
        Real.pi * (R + Real.sqrt 3 / 3) ^ 2 →
      N * (Real.sqrt 3 / 2) ≤ Real.pi * D ^ 2 * (ε ^ 2 / 4 + 10 * κ)) := by
  have hs0 : (0 : ℝ) < Real.sqrt 3 / 3 := by positivity
  have hκ1 : κ ≤ 1 := by nlinarith [sq_nonneg ε]
  have hεD : 0 ≤ ε * D / 2 := by positivity
  have hq : (ε * D / 2) ^ 2 ≤ (D / 2 - ρ) ^ 2 := pow_le_pow_left₀ hεD h2 2
  have hx : 0 ≤ (D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4 := by
    have e : (ε * D / 2) ^ 2 = (ε * D) ^ 2 / 4 := by ring
    linarith
  have hS0 : 0 ≤ Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) := Real.sqrt_nonneg _
  have hSsq : Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) ^ 2 = (D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4 :=
    Real.sq_sqrt hx
  generalize Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) = S at hS0 hSsq ⊢
  have hDD : 0 < D * D := mul_pos hD0 hD0
  have p1 : D * ρ ≤ κ * (D * D) := by
    have h := mul_le_mul_of_nonneg_left hρ hD0.le
    linarith
  have p2 : 10 * κ * (D * D) ≤ (1 - ε ^ 2) / 4 * (D * D) := by
    have h := mul_le_mul_of_nonneg_right hκ40 hDD.le
    linarith
  have p3 : κ * κ * (D * D) ≤ κ * (D * D) := by
    have h := mul_le_mul_of_nonneg_right hκ1 (mul_nonneg hκ0.le hDD.le)
    linarith
  have hS1 : D * D / 4 - κ * (D * D) - ε ^ 2 * (D * D) / 4 ≤ S ^ 2 := by
    rw [hSsq]
    nlinarith [sq_nonneg ρ]
  have hb0 : 0 ≤ 2 * ρ + Real.sqrt 3 / 3 := by linarith
  have hb1 : 2 * ρ + Real.sqrt 3 / 3 ≤ 3 * κ * D := by linarith
  have hb2 : (2 * ρ + Real.sqrt 3 / 3) ^ 2 ≤ 9 * (κ * κ * (D * D)) := by
    have h := pow_le_pow_left₀ hb0 hb1 2
    have e : (3 * κ * D) ^ 2 = 9 * (κ * κ * (D * D)) := by ring
    linarith
  have hbS : 2 * ρ + Real.sqrt 3 / 3 ≤ S := by
    apply le_of_sq_le_sq' hS0
    linarith
  have hr0 : 0 ≤ D / 2 - ρ := by linarith
  have hSD : S ≤ D / 2 := by
    apply le_of_sq_le_sq' (by linarith)
    have h4 : (D / 2 - ρ) ^ 2 ≤ (D / 2) ^ 2 := pow_le_pow_left₀ hr0 (by linarith) 2
    rw [hSsq]
    nlinarith [sq_nonneg (ε * D)]
  refine ⟨by linarith, by linarith, fun hcnt => ?_⟩
  have q1 : (R + Real.sqrt 3 / 3) ^ 2 ≤ (D / 2 + 2 * κ * D) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have q2 : (D / 2 + 2 * κ * D) ^ 2 ≤ D * D / 4 + 6 * κ * (D * D) := by
    have e : (D / 2 + 2 * κ * D) ^ 2 = D * D / 4 + 2 * κ * (D * D) + 4 * (κ * κ * (D * D)) := by ring
    linarith
  have q3 : S * (2 * ρ + Real.sqrt 3 / 3) ≤ D / 2 * (3 * κ * D) := mul_le_mul hSD hb1 hb0 (by linarith)
  have q4 : S ^ 2 - 3 * κ * (D * D) ≤ (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2 := by
    have e : (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2 =
        S ^ 2 - 2 * (S * (2 * ρ + Real.sqrt 3 / 3)) + (2 * ρ + Real.sqrt 3 / 3) ^ 2 := by ring
    have e2 : D / 2 * (3 * κ * D) = 3 / 2 * κ * (D * D) := by ring
    nlinarith [sq_nonneg (2 * ρ + Real.sqrt 3 / 3)]
  have q5 : (R + Real.sqrt 3 / 3) ^ 2 - (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2 ≤ D * D * (ε ^ 2 / 4 + 10 * κ) := by
    have e : D * D * (ε ^ 2 / 4 + 10 * κ) = ε ^ 2 * (D * D) / 4 + 10 * κ * (D * D) := by ring
    linarith
  have q6 := mul_le_mul_of_nonneg_left q5 Real.pi_pos.le
  have e6 : Real.pi * ((R + Real.sqrt 3 / 3) ^ 2 - (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2) =
      Real.pi * (R + Real.sqrt 3 / 3) ^ 2 - Real.pi * (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2 := by ring
  have e7 : Real.pi * (D * D * (ε ^ 2 / 4 + 10 * κ)) = Real.pi * D ^ 2 * (ε ^ 2 / 4 + 10 * κ) := by ring
  linarith

/- ### The cap rattlers of a separated set -/

/-- **The cap rattlers of a separated set.** For a 1-separated finite non-empty `A` whose edges of `conv T` all have
length at most `εD` (`0 < ε < 1`), with `ρ_A ≤ κD`, `R_A ≤ D/2 + κD`, `1/√3 ≤ κD`, `2κ ≤ ε` and `40κ ≤ 1 − ε²`:
`|capRattlers A|·√3/2 ≤ πD²(ε²/4 + 10κ)`. -/
theorem capRattlers_card_mul_le {A : Finset ℝ²} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (hA : A.Nonempty) {ε κ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hκ0 : 0 < κ) (hκε : 2 * κ ≤ ε)
    (hκ40 : 40 * κ ≤ 1 - ε ^ 2)
    (hedge : ∀ v w : ℝ², IsEdgeT A v w → dist v w ≤ ε * Metric.diam (A : Set ℝ²))
    (hρ : hullRho A ≤ κ * Metric.diam (A : Set ℝ²))
    (hR : hullRadius A ≤ Metric.diam (A : Set ℝ²) / 2 + κ * Metric.diam (A : Set ℝ²))
    (h3 : Real.sqrt 3 / 3 ≤ κ * Metric.diam (A : Set ℝ²)) :
    ((capRattlers A).card : ℝ) * (Real.sqrt 3 / 2) ≤
      Real.pi * Metric.diam (A : Set ℝ²) ^ 2 * (ε ^ 2 / 4 + 10 * κ) := by
  have hs0 : (0 : ℝ) < Real.sqrt 3 / 3 := by positivity
  have hD0 : 0 < Metric.diam (A : Set ℝ²) := by
    by_contra hle
    have h0 := mul_nonpos_of_nonneg_of_nonpos hκ0.le (not_lt.1 hle)
    linarith
  have hρ0 : 0 ≤ hullRho A := by
    unfold hullRho
    exact Real.sqrt_nonneg _
  have hRge := hullRadius_ge hA
  have hε1' : 0 ≤ 1 - ε := sub_nonneg.2 hε1.le
  have hκ20 : 20 * κ ≤ 1 - ε := by
    nlinarith [mul_nonneg hε1' hε1']
  have h1 : 2 * hullRho A ≤ ε * Metric.diam (A : Set ℝ²) := by
    have h := mul_le_mul_of_nonneg_right hκε hD0.le
    linarith
  have h2 : ε * Metric.diam (A : Set ℝ²) / 2 ≤ Metric.diam (A : Set ℝ²) / 2 - hullRho A := by
    have h := mul_le_mul_of_nonneg_right (show ε / 2 + κ ≤ 1 / 2 by linarith) hD0.le
    linarith
  have hball := ball_subset_hull_diamPoints hA hedge h1 h2
  obtain ⟨hc1, hc2, hfin⟩ := caps_annulus_arith (N := ((capRattlers A).card : ℝ)) hD0 hρ0 hε0 hκ0 hκ40 hρ hRge
    hR h3 h2
  apply hfin
  obtain ⟨-, -, -, -, hsubA, hballA⟩ := hull_facts hA
  have hmem : ∀ y ∈ capRattlers A,
      y ∈ rattlers A ∧ y ∉ interior (convexHull ℝ (diamPoints A : Set ℝ²)) := by
    intro y hy
    unfold capRattlers at hy
    exact Finset.mem_filter.1 hy
  have hYA : capRattlers A ⊆ A := fun y hy => ((mem_rattlers A y).1 (hmem y hy).1).1
  refine card_annulus_le (o := hullCentre A) hsep hYA hc1 hc2 (fun y hy => ?_) (fun y hy => ?_)
  · exact Metric.mem_closedBall.1 (hballA (hsubA (Finset.mem_coe.2 (hYA hy))))
  · by_contra hlt
    have hyI : y ∈ interior (convexHull ℝ (diamPoints A : Set ℝ²)) :=
      interior_maximal hball Metric.isOpen_ball (Metric.mem_ball.2 (not_le.1 hlt))
    exact (hmem y hy).2 hyI

/- ### The sizes of `ρ_A` and `R_A` -/

/-- For `D ≥ 1`, `κ > 0`, `(2/κ)⁴ ≤ D`, `D/2 ≤ R` and `R − D/2 ≤ (2D/√3)^{1/2}`:
`((R − D/2)(R + D/2))^{1/2} ≤ κD`, `R ≤ D/2 + κD` and `1/√3 ≤ κD`. -/
theorem rho_radius_le {D R κ : ℝ} (hD1 : 1 ≤ D) (hκ0 : 0 < κ) (hD4 : (2 / κ) ^ 4 ≤ D) (hRge : D / 2 ≤ R)
    (hM : R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3)) :
    Real.sqrt ((R - D / 2) * (R + D / 2)) ≤ κ * D ∧ R ≤ D / 2 + κ * D ∧ Real.sqrt 3 / 3 ≤ κ * D := by
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.sqrt (Real.sqrt D) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact Real.sqrt_nonneg _
  have hv2 : v ^ 2 = Real.sqrt D := by
    rw [hv]
    exact Real.sq_sqrt (Real.sqrt_nonneg D)
  have hv4 : v ^ 4 = D := by
    have e : v ^ 4 = (v ^ 2) ^ 2 := by ring
    rw [e, hv2, Real.sq_sqrt hD0]
  have hsD : 1 ≤ Real.sqrt D := by
    have h := Real.sqrt_le_sqrt hD1
    rwa [Real.sqrt_one] at h
  have hv1 : 1 ≤ v := by
    have h := Real.sqrt_le_sqrt hsD
    rw [Real.sqrt_one] at h
    rw [hv]
    exact h
  have hv2' : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  have hv3 : 1 ≤ v ^ 3 := one_le_pow₀ hv1
  have hv23 : v ^ 2 ≤ v ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hv1 (sq_nonneg v)
    have e : v ^ 2 * v = v ^ 3 := by ring
    linarith
  have hv24 : v ^ 2 ≤ v ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hv2' (sq_nonneg v)
    have e : v ^ 2 * v ^ 2 = v ^ 4 := by ring
    linarith
  have hκv : 2 / κ ≤ v := by
    refine (pow_le_pow_iff_left₀ (by positivity) hv0 (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [hv4]
    exact hD4
  have hκv' : 2 ≤ v * κ := (div_le_iff₀ hκ0).1 hκv
  have hκD : 2 * v ^ 3 ≤ κ * D := by
    have h := mul_le_mul_of_nonneg_right hκv' (pow_nonneg hv0 3)
    have e : v * κ * v ^ 3 = κ * v ^ 4 := by ring
    rw [e, hv4] at h
    exact h
  have hs1 : 1 ≤ Real.sqrt 3 := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num)
    rwa [Real.sqrt_one] at h
  have hs3 : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hM2 : Real.sqrt (2 * D / Real.sqrt 3) ≤ 3 / 2 * v ^ 2 := by
    have e : (3 / 2 * v ^ 2) ^ 2 = 9 / 4 * D := by
      rw [← hv4]
      ring
    have h1 : 2 * D / Real.sqrt 3 ≤ 2 * D := div_le_self (by linarith) hs1
    have h := Real.sqrt_le_sqrt (show 2 * D / Real.sqrt 3 ≤ (3 / 2 * v ^ 2) ^ 2 by rw [e]; linarith)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hm0 : 0 ≤ R - D / 2 := by linarith
  have hm1 : R - D / 2 ≤ 3 / 2 * v ^ 2 := hM.trans hM2
  have hκD0 : 0 ≤ κ * D := mul_nonneg hκ0.le hD0
  refine ⟨?_, by linarith, by linarith⟩
  have hp1 : R + D / 2 ≤ 5 / 2 * v ^ 4 := by linarith
  have hprod : (R - D / 2) * (R + D / 2) ≤ 3 / 2 * v ^ 2 * (5 / 2 * v ^ 4) :=
    mul_le_mul hm1 hp1 (by linarith) (by positivity)
  have h4 : 3 / 2 * v ^ 2 * (5 / 2 * v ^ 4) ≤ (2 * v ^ 3) ^ 2 := by
    have e1 : 3 / 2 * v ^ 2 * (5 / 2 * v ^ 4) = 15 / 4 * v ^ 6 := by ring
    have e2 : (2 * v ^ 3) ^ 2 = 4 * v ^ 6 := by ring
    have h6 : 0 ≤ v ^ 6 := pow_nonneg hv0 6
    linarith
  have h5 : (2 * v ^ 3) ^ 2 ≤ (κ * D) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hv0 3)) hκD 2
  exact Real.sqrt_le_iff.2 ⟨hκD0, by linarith⟩

/- ### The closing arithmetic -/

/-- `D ≤ (2√3·n/π)^{1/2} + 2/√3` and `D ≥ 2/√3` give `π(D − 2/√3)² ≤ 2√3·n` (`2/√3` written `2·(√3/3)`). -/
theorem pi_mul_sq_le_of_diamUpper {D n : ℝ} (hn0 : 0 ≤ n) (hD2 : 2 * (Real.sqrt 3 / 3) ≤ D)
    (hD : D ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) + 2 / Real.sqrt 3) :
    Real.pi * (D - 2 * (Real.sqrt 3 / 3)) ^ 2 ≤ 2 * Real.sqrt 3 * n := by
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2s : 2 / Real.sqrt 3 = 2 * (Real.sqrt 3 / 3) := by
    rw [div_eq_iff hs0.ne']
    nlinarith
  rw [h2s] at hD
  have hnn : 0 ≤ 2 * Real.sqrt 3 * n / Real.pi :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0.le) hn0) Real.pi_pos.le
  have hSsq := Real.mul_self_sqrt hnn
  have hDS : D - 2 * (Real.sqrt 3 / 3) ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by linarith
  have hsq := mul_self_le_mul_self (by linarith) hDS
  have hSsq' : Real.pi * (2 * Real.sqrt 3 * n / Real.pi) = 2 * Real.sqrt 3 * n := by
    field_simp
  calc Real.pi * (D - 2 * (Real.sqrt 3 / 3)) ^ 2
      = Real.pi * ((D - 2 * (Real.sqrt 3 / 3)) * (D - 2 * (Real.sqrt 3 / 3))) := by ring
    _ ≤ Real.pi * (Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) * Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) :=
        mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    _ = 2 * Real.sqrt 3 * n := by rw [hSsq, hSsq']

/-- **The closing arithmetic.** From `N·√3/2 ≤ πD²(ε²/4 + 10κ)`, `π(D − 2/√3)² ≤ 2√3·n`, `1/√3 ≤ κD` and
`κ(44 + 4θ) ≤ θ` (`ε² ≤ 1`): `N ≤ (ε² + θ)·n`. -/
theorem caps_final_arith {N n D ε θ κ : ℝ}
    (hN : N * (Real.sqrt 3 / 2) ≤ Real.pi * D ^ 2 * (ε ^ 2 / 4 + 10 * κ)) (hD0 : 0 < D)
    (hn : Real.pi * (D - 2 * (Real.sqrt 3 / 3)) ^ 2 ≤ 2 * Real.sqrt 3 * n)
    (h3 : Real.sqrt 3 / 3 ≤ κ * D) (hκ0 : 0 < κ) (hκθ : κ * (44 + 4 * θ) ≤ θ) (hε : ε ^ 2 ≤ 1) (hθ : 0 < θ) :
    N ≤ (ε ^ 2 + θ) * n := by
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hpi := Real.pi_pos
  have hDD : 0 < D * D := mul_pos hD0 hD0
  have a1 : Real.sqrt 3 / 3 * D ≤ κ * D * D := mul_le_mul_of_nonneg_right h3 hD0.le
  have a2 : Real.pi * (Real.sqrt 3 / 3 * D) ≤ Real.pi * (κ * D * D) := mul_le_mul_of_nonneg_left a1 hpi.le
  have a3 : 0 ≤ Real.pi * (Real.sqrt 3 / 3) ^ 2 := by positivity
  have e2 : Real.pi * (D * D) * (1 - 4 * κ) ≤ 2 * Real.sqrt 3 * n := by
    have e : Real.pi * (D - 2 * (Real.sqrt 3 / 3)) ^ 2 =
        Real.pi * (D * D) - 4 * (Real.pi * (Real.sqrt 3 / 3 * D)) + 4 * (Real.pi * (Real.sqrt 3 / 3) ^ 2) := by
      ring
    have e' : Real.pi * (D * D) * (1 - 4 * κ) = Real.pi * (D * D) - 4 * (Real.pi * (κ * D * D)) := by ring
    linarith
  have a4 : ε ^ 2 + 40 * κ ≤ (ε ^ 2 + θ) * (1 - 4 * κ) := by
    have e : (ε ^ 2 + θ) * (1 - 4 * κ) - (ε ^ 2 + 40 * κ) = (θ - κ * (44 + 4 * θ)) + 4 * (κ * (1 - ε ^ 2)) := by
      ring
    have h0 : 0 ≤ κ * (1 - ε ^ 2) := mul_nonneg hκ0.le (sub_nonneg.2 hε)
    linarith
  have a5 : Real.pi * (D * D) * (ε ^ 2 + 40 * κ) ≤ Real.pi * (D * D) * ((ε ^ 2 + θ) * (1 - 4 * κ)) :=
    mul_le_mul_of_nonneg_left a4 (mul_nonneg hpi.le hDD.le)
  have a6 : (ε ^ 2 + θ) * (Real.pi * (D * D) * (1 - 4 * κ)) ≤ (ε ^ 2 + θ) * (2 * Real.sqrt 3 * n) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  have key : 2 * Real.sqrt 3 * N ≤ 2 * Real.sqrt 3 * ((ε ^ 2 + θ) * n) := by
    have e1 : 2 * Real.sqrt 3 * N = 4 * (N * (Real.sqrt 3 / 2)) := by ring
    have e3 : 4 * (Real.pi * D ^ 2 * (ε ^ 2 / 4 + 10 * κ)) = Real.pi * (D * D) * (ε ^ 2 + 40 * κ) := by ring
    have e4 : Real.pi * (D * D) * ((ε ^ 2 + θ) * (1 - 4 * κ)) =
        (ε ^ 2 + θ) * (Real.pi * (D * D) * (1 - 4 * κ)) := by ring
    have e5 : (ε ^ 2 + θ) * (2 * Real.sqrt 3 * n) = 2 * Real.sqrt 3 * ((ε ^ 2 + θ) * n) := by ring
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

/- ### `CAPS:C5(a)` -/

/-- **`CAPS:C5(a)` with the coefficient `ε²`** (`Bonnesen`): for `0 < ε < 1` and `θ > 0` there is `N` such that every
lex-minimal optimum of size `n ≥ N` whose edges of `conv T` all have length at most `εD` has at most `(ε² + θ)·n`
cap rattlers. -/
theorem capRattlers_card_le_sq (hBon : Bonnesen) {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsLexMinimalOptimum n A →
      (∀ v w : ℝ², IsEdgeT A v w → dist v w ≤ ε * Metric.diam (A : Set ℝ²)) →
      ((capRattlers A).card : ℝ) ≤ (ε ^ 2 + θ) * (n : ℝ) := by
  have hε2 : ε ^ 2 < 1 := by nlinarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (min (θ / (44 + 4 * θ)) ((1 - ε ^ 2) / 40)) (ε / 2) := ⟨_, rfl⟩
  have h44 : (0 : ℝ) < 44 + 4 * θ := by linarith
  have hκ0 : 0 < κ := by
    rw [hκdef]
    exact lt_min (lt_min (div_pos hθ h44) (div_pos (by linarith) (by norm_num))) (by linarith)
  have hκ1 : κ ≤ θ / (44 + 4 * θ) := by
    rw [hκdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ (1 - ε ^ 2) / 40 := by
    rw [hκdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ ε / 2 := by
    rw [hκdef]
    exact min_le_right _ _
  have hκθ : κ * (44 + 4 * θ) ≤ θ := by
    calc κ * (44 + 4 * θ) ≤ θ / (44 + 4 * θ) * (44 + 4 * θ) := mul_le_mul_of_nonneg_right hκ1 h44.le
      _ = θ := div_mul_cancel₀ θ h44.ne'
  have hκε : 2 * κ ≤ ε := by linarith
  have hκ40 : 40 * κ ≤ 1 - ε ^ 2 := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max 2 ((2 / κ) ^ 4) := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by
    rw [hm]
    exact le_max_left _ _
  have hm4 : (2 / κ) ^ 4 ≤ m := by
    rw [hm]
    exact le_max_right _ _
  refine ⟨Nat.ceil (9 * m ^ 2) + 2, fun n hn A h hedge => ?_⟩
  have hopt : IsOptimal n A := h.1.1
  have hsep := hopt.sep
  have hcard : A.card = n := hopt.1
  have hD1 : 1 ≤ Metric.diam (A : Set ℝ²) := one_le_diam A hopt.2.1
  have hA : A.Nonempty := nonempty_of_diam_pos (by linarith)
  have hn9 : (A.card : ℝ) ≤ 9 * Metric.diam (A : Set ℝ²) ^ 2 := card_le_nine_diam_sq A hsep hD1
  rw [hcard] at hn9
  have hceil : 9 * m ^ 2 ≤ (n : ℝ) := by
    have h1 : 9 * m ^ 2 ≤ ((Nat.ceil (9 * m ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (9 * m ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 ((Nat.le_add_right _ 2).trans hn)
    linarith
  have hDm : m ≤ Metric.diam (A : Set ℝ²) := le_of_sq_le_sq' (by linarith) (by linarith)
  have hD2 : 2 ≤ Metric.diam (A : Set ℝ²) := hm2.trans hDm
  have hD4 : (2 / κ) ^ 4 ≤ Metric.diam (A : Set ℝ²) := hm4.trans hDm
  have hM := hopt.s0a_hull_bon hBon hD2
  obtain ⟨hρκ, hRκ, h3κ⟩ := rho_radius_le hD1 hκ0 hD4 (hullRadius_ge hA) hM
  have hρκ' : hullRho A ≤ κ * Metric.diam (A : Set ℝ²) := hρκ
  have hcnt := capRattlers_card_mul_le hsep hA hε0 hε1 hκ0 hκε hκ40 hedge hρκ' hRκ h3κ
  have hDU : Metric.diam (A : Set ℝ²) ≤
      Real.sqrt (2 * Real.sqrt 3 * (A.card : ℝ) / Real.pi) + 2 / Real.sqrt 3 := diamUpper n A hopt
  rw [hcard] at hDU
  have hs3 : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hn' := pi_mul_sq_le_of_diamUpper (Nat.cast_nonneg n) (by linarith) hDU
  exact caps_final_arith hcnt (by linarith) hn' h3κ hκ0 hκθ hε2.le hθ

/-- **`CAPS:C5(a)`** (LC15's named hypothesis `C5aCaps`, its statement unchanged), from `Bonnesen` alone. -/
theorem c5aCaps_of_bonnesen (hBon : Bonnesen) : C5aCaps := by
  intro ε hε0 hε1 θ hθ
  obtain ⟨N, hN⟩ := capRattlers_card_le_sq hBon hε0 hε1 hθ
  refine ⟨N, fun n hn A h hedge => ?_⟩
  have h1 := hN n hn A h hedge
  have hx : 0 < 1 - ε ^ 2 := by nlinarith
  have hsq0 : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.2 hx
  have hsq1 : Real.sqrt (1 - ε ^ 2) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by nlinarith [sq_nonneg ε]⟩
  have htan : ε ≤ Real.tan (Real.arcsin ε) := by
    rw [Real.tan_arcsin, le_div_iff₀ hsq0]
    have h2 := mul_le_mul_of_nonneg_left hsq1 hε0.le
    linarith
  have hmul : ε ^ 2 ≤ ε * Real.tan (Real.arcsin ε) := by
    have h2 := mul_le_mul_of_nonneg_left htan hε0.le
    have e : ε * ε = ε ^ 2 := by ring
    linarith
  calc ((capRattlers A).card : ℝ) ≤ (ε ^ 2 + θ) * (n : ℝ) := h1
    _ ≤ (ε * Real.tan (Real.arcsin ε) + θ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- **`KCOUNT:§K5` item 3** (`K5Outer`) from `Bonnesen` and `BAYS:B4.2`: LC15's `k5Outer_of_b42` with `C5aCaps`
discharged. -/
theorem k5Outer_of_bonnesen_b42 (hBon : Bonnesen) (hB42 : B42Pockets) : K5Outer :=
  k5Outer_of_b42 hBon (c5aCaps_of_bonnesen hBon) hB42

end Erdos99Lean
