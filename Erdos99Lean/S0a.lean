module

public import Erdos99Lean.ConvexPerimeter

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC4: `FAMILIES:S0` (a) as a composition, and a variant without Pál

Workspace file `data/erdos-99/lean/Erdos99Lean/S0a.lean` (Lean push LC4, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

`FAMILIES:S0` (a) and its proof are the write-up's (`g3/FAMILIES.md` §F6, Lemma S0); the classical inputs are Pál 1920
(LC2's `PalCompletion`), Barbier 1860 (proved in `ConvexPerimeter.lean`, `barbier`), Bonnesen 1921 (a named hypothesis
here), Eggleston 1958 ch. 7 (proved in `ConvexPerimeter.lean`, `constWidth_incircle`) and the row `SCOPE_G3o:L4`
(GR, its area half, a named hypothesis here). 1337isnot1337's FS.1 is an outside copy of S0, and their note
`l33_58-full-source-geometry-audit.md` (our saved copy, `scratch/g3/fam/outside/`) applies Bonnesen to the hull of the
set itself with `per ≤ πD`, which is the route of the hull variant below (`s0a_hull_of_area`); their
`rdc_README.md` (line 80) states the inscribed-disc step `K ⊆ B(o, D − r)` in prose. Prior art in Lean, not used:
rathmango's S0 (a) lemmas (Lean v4.36.0, not held here; the owner's answer of 2026-12-11 is to write our own, so none
was read): by our saved notes (`scratch/lean-outside/helperB_rathmango.md`, statements only), their
`CircularityAndWidthStability` line 1540 puts every point of a minimiser within `D/2 + (3π/8)((√3/2 − c_n)D + √3/π)^{1/2}`
of the hull's Steiner point (about `1.096·√D`, unconditional, by the Fourier series of the hull's support function),
and `HullDefectScaling` line 123 has `polyPerim_le_pi_mul_diam`. The Factory chain's quantitative isodiametric bound
`Erdos99.volume_le_of_circumradius` (`vendor/factory/Reduction/Core02.lean`, commit `6ac62e9`, Apache-2.0) bounds the
area of a set of diameter `d` whose circumradius exceeds `d/2`; with `SCOPE_G3o:L4` it gives `R − d/2 = O(d^{2/3})`, a
weaker exponent than the row's `1/2`. The proofs here are ours.

## Rows proposed (the registry holds the reviewed verdict)

* `FAMILIES:S0` (a): COVERS, given the named hypotheses `PalCompletion` (LC2's), `Bonnesen` and `L4Area` (below), in
  the row's class restricted to `SCOPE_G3o:L4`'s range `D ≥ 2` (`IsOptimal.s0a`): for every optimal set with
  `D ≥ 2`, `R* − D/2 ≤ (2D/√3)^{1/2}`; and `ρ² = M(M + D)` with `M = R* − D/2`, `ρ² ≤ S(S + D)` for
  `S = (2D/√3)^{1/2}` (`IsOptimal.s0a_rho`), `ρ ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}` (`IsOptimal.rho_le_rpow`), which is
  the row's `ρ ≤ 1.0367·D^{3/4}(1 + o(1))` as an explicit inequality. The setting's statement that `o` is the common
  centre of `K*`'s in- and circumcircles, `r* + R* = D`, is proved (`palBody_incircle`). The same two bounds hold for
  every optimal set with `D > 0` (`IsOptimal.s0a_pos`, `IsOptimal.rho_le_rpow_pos`: below `D = 5`, `R* ≤ 0.9·D`
  suffices), which is the row's whole class, every optimum (every optimal `n`-set with `n ≥ 2`).
* A variant of the whole row for the hull's own smallest disc, with no `PalCompletion` (not the row's objects; for the
  main session to weigh): with `o_A`, `R_A` the centre and radius of the smallest disc holding `conv A` and
  `ρ_A = ((R_A − D/2)(R_A + D/2))^{1/2}`, every optimal set with `D ≥ 2` has `R_A − D/2 ≤ (2D/√3)^{1/2}` and
  `ρ_A ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}` given `Bonnesen` and `L4Area` only (`IsOptimal.s0a_hull`,
  `IsOptimal.rho_hull_le_rpow`), and every diametral pair's midpoint is within `ρ_A` of `o_A`, its line too, for every
  finite set (`s0b_hull`). Since `conv A ⊆ K*`, `R_A ≤ R*` (`hullRadius_le_palRadius`).

## Setting and words (the write-up's, `g3/FAMILIES.md` §F6)

The row's statement cell, word for word: `(a) R* − D/2 ≤ (2D/√3)^{1/2}, so ρ ≤ 1.0367·D^{3/4}(1 + o(1)); (b) every
diametral pair's midpoint is within ρ of o, so its line passes within ρ of o.` The write-up's statement line of (a),
word for word: `(a) R* − D/2 ≤ (2D/√3)^{1/2} = 1.0746·√D, so ρ ≤ (1.0746·√D·(D + 1.0746·√D))^{1/2} =
1.0367·D^{3/4}(1 + o(1)).` They agree; the write-up adds the decimal `1.0746` (`IsOptimal.s0a_decimal`) and the exact
intermediate bound (`IsOptimal.s0a_rho`). The proof's last step quantifies over every optimal set of diameter `D`, and
its input `SCOPE_G3o:L4` holds for `D ≥ 2`; so the range here is `D ≥ 2` (T94).

* `K*`, `o`, `R*`, `ρ`: LC3's `palBody`, `palCentre`, `palRadius`, `palRho` (`Centre.lean`): a compact convex set of
  constant width `D = diam A` holding `A` (Pál), the centre and radius of its smallest enclosing disc, and
  `ρ = ((R* − D/2)(R* + D/2))^{1/2}`. `r*` is `inRadius K*` (`ConvexPerimeter.lean`).
* `o_A`, `R_A`, `ρ_A`: `hullCentre A`, `hullRadius A`, `hullRho A`, the same three objects for `conv A` in place of
  `K*` (LC3's `encCentre`, `encRadius` of `conv A`).
* `per`, `area`: `convexPerimeter` (Cauchy's formula) and `planeArea` (Lebesgue measure), `ConvexPerimeter.lean`.
* `M = R* − D/2`; `S = (2D/√3)^{1/2}` (Mathlib's `Real.sqrt`); `D^{1/4}` is `√√D` in `rho_bound` and Mathlib's
  `D ^ (1/4 : ℝ)` in `rho_bound_rpow` (the same number for `D ≥ 0`).
* **Decimals, rounded the safe way:** each decimal is an upper bound for the exact constant it stands for, proved from
  `√3 > 1.732`: `1.0746 ≥ (2/√3)^{1/2} = 1.07457…`; `1.0367² ≥ (2/√3)^{1/2}` (`1.0367 ≥ (2/√3)^{1/4} = 1.03661…`);
  `2·1.0367·0.5571 ≥ 2/√3 = 1.15470…` (`0.5571` is rounded up from `(2/√3)^{3/4}/2 = 0.55697…`). They are
  `s0a_consts`.

Exists: the body `K*`: `PalCompletion` applied to `A` (non-empty, as `D > 0`), LC3's `palBody_spec`.
Exists: the centre `o` and radius `R*` of the smallest disc holding `K*`: LC3's `exists_encDisc`, `encCentre_spec`.
Exists: the centre `o_A` and radius `R_A` of the smallest disc holding `conv A`: the same, for `conv A` (compact,
non-empty), `hull_facts`.
Exists: the common centre of the in- and circumcircles of `K*`: `palCentre` itself (`palBody_incircle`).
Exists: the diametral pair `(t, w)` used for `R ≥ D/2` and `R ≤ 0.9·D`: `exists_dist_eq_diam` (`Defs.lean`).
Exists: the interior points that `Bonnesen` asks for: in `K*`, the disc `B̄(o, D − R*)` with `D − R* ≥ D/10 > 0`
(`palBody_interior`); in `conv A` for `D ≥ 5`, positive area (`interior_convexHull_of_area`); for `2 ≤ D < 5` the hull
variant does not use `Bonnesen` (`R_A ≤ 0.9·D` suffices there).
Exists: the midpoint of a diametral pair: Mathlib's `midpoint ℝ t w`.

Named hypotheses (`lean/WORKING_RULES.md` rule 14), each with its classical statement and a source:
* `PalCompletion` (LC2's, `MinWidth.lean`): Pál 1920, every non-empty finite planar set lies in a compact convex set of
  constant width its diameter. Not used by the hull variant.
* `Bonnesen`: **Bonnesen's inequality** (T. Bonnesen, 1921, and Les problèmes des isopérimètres et des isépiphanes,
  1929; R. Osserman, Bonnesen-style isoperimetric inequalities, Amer. Math. Monthly 86 (1979) 1-29; Burago and
  Zalgaller, Geometric Inequalities, 1988): for a planar convex body `K` (compact, convex, with interior points) with
  perimeter `L`, area `A`, circumradius `R` and inradius `r`, `L² − 4πA ≥ π²(R − r)²`. Stated with `convexPerimeter`
  (equal to the boundary length for a convex body, Cauchy's formula), `planeArea`, LC3's `encRadius` and `inRadius`.
* `L4Area`: **`SCOPE_G3o:L4`, its area half.** The row's statement cell, word for word: `For every optimum with D ≥ 2:
  area(conv A) ≥ πD²/4 − (2π/√3)D and per(conv A) ≥ πD − 4π/√3 − O(1/D).` Only the area half is used and carried:
  every optimal `n`-set with `D ≥ 2` has `area(conv A) ≥ πD²/4 − (2π/√3)·D` (`L4AreaAt`).

## Theorems, in plain words

* `nonempty_of_diam_pos`: a finite set of positive diameter is non-empty.
* `encRadius_le_of_pair`: if every two points of `K` are at most `D` apart and `t, w ∈ K` are `D` apart, `K` lies in
  the disc of radius `0.9·D` about their midpoint, so `encRadius K ≤ 0.9·D`.
* `s0a_arith`: **the arithmetic of S0 (a):** from `π²(R − r)² ≤ L² − 4πa`, `L² ≤ (πD)²`, `a ≥ πD²/4 − (2π/√3)D`,
  `r ≤ D − R` and `R ≥ D/2`, `R − D/2 ≤ (2D/√3)^{1/2}`.
* `s0a_of_body`: **S0 (a)'s computation, for any body.** If `A` (finite, non-empty) lies in a compact convex `K` of
  constant width `D = diam A`, Bonnesen's inequality holds at `K` and `SCOPE_G3o:L4`'s area bound holds at `A`, then
  `encRadius K − D/2 ≤ (2D/√3)^{1/2}`.
* `palBody_incircle`: **`o` is the common centre:** `B̄(o, D − R*) ⊆ K*` and `r* = D − R*` (so `r* + R* = D`).
* `palRadius_le_nine_tenths`: `R* ≤ 0.9·D`.
* `palBody_interior`: for `D > 0`, `K*` has interior points.
* `s0a`: **`FAMILIES:S0` (a), given `PalCompletion`, `Bonnesen` and L4's area bound at `A`:** for a finite set with
  `D > 0`, `R* − D/2 ≤ (2D/√3)^{1/2}`.
* `IsOptimal.s0a`: **`FAMILIES:S0` (a) in the row's class:** given `PalCompletion`, `Bonnesen`, `L4Area`, every
  optimal `n`-set with `D ≥ 2` has `R* − D/2 ≤ (2D/√3)^{1/2}`.
* `palRho_sq`: `ρ² = M(M + D)`, `M = R* − D/2`.
* `IsOptimal.s0a_rho`: `ρ² = M(M + D)` and `ρ² ≤ S(S + D)`, `S = (2D/√3)^{1/2}` (the write-up's
  `(1.0746·√D·(D + 1.0746·√D))^{1/2}` before rounding).
* `s0a_consts`: the decimals, rounded up (above).
* `IsOptimal.s0a_decimal`: `R* − D/2 ≤ 1.0746·√D`.
* `rho_bound`, `rho_bound_rpow`: **the arithmetic of `ρ`:** for `D ≥ 0`, `D/2 ≤ R` and `R − D/2 ≤ (2D/√3)^{1/2}`,
  `((R − D/2)(R + D/2))^{1/2} ≤ 1.0367·(√√D)³ + 0.5571·√√D = 1.0367·D^{3/4} + 0.5571·D^{1/4}`.
* `IsOptimal.rho_le`: `ρ ≤ 1.0367·(√√D)³ + 0.5571·√√D`.
* `IsOptimal.rho_le_rpow`: **the row's `ρ ≤ 1.0367·D^{3/4}(1 + o(1))`, explicit:** `ρ ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}`.
* `hull_facts`: `conv A` (`A` finite, non-empty) is compact, convex, non-empty, of diameter `D`, holds `A`, and lies in
  `B̄(o_A, R_A)`.
* `hullRadius_ge`: `R_A ≥ D/2`.
* `hullRadius_le_palRadius`: given `PalCompletion`, `R_A ≤ R*`.
* `interior_convexHull_of_area`: a finite set whose hull has positive area has a hull with interior points.
* `s0a_hull_of_area`: **S0 (a) for the hull:** if Bonnesen's inequality holds at `conv A` and L4's area bound at `A`,
  `R_A − D/2 ≤ (2D/√3)^{1/2}` (Barbier's inequality `per(conv A) ≤ πD` in place of Barbier's theorem).
* `IsOptimal.s0a_hull`: **the hull variant of `FAMILIES:S0` (a), without `PalCompletion`:** given `Bonnesen` and
  `L4Area`, every optimal `n`-set with `D ≥ 2` has `R_A − D/2 ≤ (2D/√3)^{1/2}`.
* `s0b_hull`: **the hull variant of `FAMILIES:S0` (b), no hypothesis:** for every finite set, every diametral pair's
  midpoint is within `ρ_A` of `o_A`, and its line passes within `ρ_A` of `o_A`.
* `IsOptimal.rho_hull_le_rpow`: given `Bonnesen` and `L4Area`, every optimal `n`-set with `D ≥ 2` has
  `ρ_A ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}`.
* `s0a_small`: for `0 ≤ D ≤ 5` and `R ≤ 0.9·D`, `R − D/2 ≤ (2D/√3)^{1/2}` (no hypothesis).
* `IsOptimal.s0a_pos`, `IsOptimal.rho_le_rpow_pos`: **`FAMILIES:S0` (a) for every optimal set with `D > 0`** (the
  row's whole class, `n ≥ 2`), given `PalCompletion`, `Bonnesen` and `L4Area`; below `D = 5` from `R* ≤ 0.9·D` alone.
* `IsOptimal.s0a_hull_pos`, `IsOptimal.rho_hull_le_rpow_pos`: the hull variant for every optimal set with `D > 0`,
  given `Bonnesen` and `L4Area`; below `D = 2` from `R_A ≤ 0.9·D` alone.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### The named hypotheses -/

/-- Bonnesen's inequality at one body: `π²(R − r)² ≤ per(K)² − 4π·area(K)`. -/
def BonnesenAt (K : Set ℝ²) : Prop :=
  Real.pi ^ 2 * (encRadius K - inRadius K) ^ 2 ≤ convexPerimeter K ^ 2 - 4 * Real.pi * planeArea K

/-- **Bonnesen's inequality** (1921), as a named hypothesis: it holds at every planar convex body. -/
def Bonnesen : Prop :=
  ∀ K : Set ℝ², IsCompact K → Convex ℝ K → (interior K).Nonempty → BonnesenAt K

/-- `SCOPE_G3o:L4`'s area half at one set: `area(conv A) ≥ πD²/4 − (2π/√3)·D`. -/
def L4AreaAt (A : Finset ℝ²) : Prop :=
  Real.pi * Metric.diam (A : Set ℝ²) ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * Metric.diam (A : Set ℝ²) ≤
    planeArea (convexHull ℝ (A : Set ℝ²))

/-- **`SCOPE_G3o:L4`, its area half**, for every optimum with `D ≥ 2`. -/
def L4Area : Prop :=
  ∀ (n : ℕ) (A : Finset ℝ²), IsOptimal n A → 2 ≤ Metric.diam (A : Set ℝ²) → L4AreaAt A

/- ### S0 (a) for any body -/

theorem nonempty_of_diam_pos {A : Finset ℝ²} (hD : 0 < Metric.diam (A : Set ℝ²)) : A.Nonempty := by
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h, Finset.coe_empty, Metric.diam_empty] at hD
    exact absurd hD (lt_irrefl 0)
  · exact h

/-- Two points `D` apart in a set of diameter at most `D`: the set lies in the disc of radius `0.9·D` about their
midpoint. -/
theorem encRadius_le_of_pair {K : Set ℝ²} {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    {t w : ℝ²} (ht : t ∈ K) (hw : w ∈ K) (htw : dist t w = D) : encRadius K ≤ 9 / 10 * D := by
  apply encRadius_le ⟨t, ht⟩ (c := midpoint ℝ t w)
  intro y hy
  rw [Metric.mem_closedBall]
  have hdiam : Metric.diam (((({t, w} : Finset ℝ²)) : Set ℝ²)) = D := by
    rw [Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair, htw]
  have hsub : (({t, w} : Finset ℝ²) : Set ℝ²) ⊆ Metric.closedBall y D := by
    intro z hz
    rw [Finset.coe_insert, Finset.coe_singleton] at hz
    rw [Metric.mem_closedBall]
    rcases Set.mem_insert_iff.1 hz with h1 | h1
    · rw [h1]
      exact hD _ ht _ hy
    · rw [Set.mem_singleton_iff.1 h1]
      exact hD _ hw _ hy
  have h := midpoint_dist_sq_le hsub (Finset.mem_insert_self t {w})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) (by rw [hdiam, htw])
  rw [hdiam] at h
  have h2 : dist (midpoint ℝ t w) y ^ 2 ≤ (9 / 10 * D) ^ 2 := by nlinarith [sq_nonneg D]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 h2

/-- **The arithmetic of S0 (a).** -/
theorem s0a_arith {R r L a D : ℝ} (hBon : Real.pi ^ 2 * (R - r) ^ 2 ≤ L ^ 2 - 4 * Real.pi * a)
    (hL : L ^ 2 ≤ (Real.pi * D) ^ 2) (ha : Real.pi * D ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * D ≤ a)
    (hr : r ≤ D - R) (hR : D / 2 ≤ R) : R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkey : Real.pi ^ 2 * (R - r) ^ 2 ≤ Real.pi ^ 2 * (8 * D / Real.sqrt 3) := by
    have h4 : 4 * Real.pi * (Real.pi * D ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * D) ≤ 4 * Real.pi * a :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    have e : (Real.pi * D) ^ 2 - 4 * Real.pi * (Real.pi * D ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * D) =
        Real.pi ^ 2 * (8 * D / Real.sqrt 3) := by
      ring
    linarith
  have hsq : (R - r) ^ 2 ≤ 8 * D / Real.sqrt 3 := le_of_mul_le_mul_left hkey (by positivity)
  have h2 : (2 * R - D) ^ 2 ≤ (R - r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : (R - D / 2) ^ 2 ≤ 2 * D / Real.sqrt 3 := by
    have e1 : (R - D / 2) ^ 2 = (2 * R - D) ^ 2 / 4 := by ring
    have e2 : 2 * D / Real.sqrt 3 = 8 * D / Real.sqrt 3 / 4 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (h2.trans hsq) (by norm_num)
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)

/-- **S0 (a)'s computation, for any body:** if `A` lies in a compact convex `K` of constant width `D = diam A`,
Bonnesen's inequality holds at `K` and `SCOPE_G3o:L4`'s area bound at `A`, then `encRadius K − D/2 ≤ (2D/√3)^{1/2}`. -/
theorem s0a_of_body {K : Set ℝ²} {A : Finset ℝ²} (hA : A.Nonempty) (hAK : (A : Set ℝ²) ⊆ K)
    (hconv : Convex ℝ K) (hK : IsCompact K)
    (hw : ∀ u : ℝ², ‖u‖ = 1 → dirWidth K u = Metric.diam (A : Set ℝ²))
    (hBon : BonnesenAt K) (hL4 : L4AreaAt A) :
    encRadius K - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  have hKne : K.Nonempty := (Finset.coe_nonempty.2 hA).mono hAK
  have hbd : Bornology.IsBounded K := hK.isBounded
  -- Barbier: `per(K) = πD`
  have hper : convexPerimeter K = Real.pi * Metric.diam (A : Set ℝ²) := barbier hKne hbd hw
  -- `area(K) ≥ area(conv A)`
  have harea : planeArea (convexHull ℝ (A : Set ℝ²)) ≤ planeArea K :=
    ENNReal.toReal_mono hK.measure_lt_top.ne (MeasureTheory.measure_mono (convexHull_min hAK hconv))
  -- `r ≤ D − R`
  obtain ⟨-, hdist⟩ := dist_le_of_constWidth hKne hbd hw
  have hr : inRadius K ≤ Metric.diam (A : Set ℝ²) - encRadius K := inRadius_le_sub hKne hdist
  -- `R ≥ D/2`
  obtain ⟨t, ht, w, hw', htw⟩ := exists_dist_eq_diam A hA
  have hR : Metric.diam (A : Set ℝ²) / 2 ≤ encRadius K := by
    have h0 := half_dist_le_encRadius hbd (hAK (Finset.mem_coe.2 ht)) (hAK (Finset.mem_coe.2 hw'))
    rwa [htw] at h0
  have hL : convexPerimeter K ^ 2 ≤ (Real.pi * Metric.diam (A : Set ℝ²)) ^ 2 := le_of_eq (by rw [hper])
  unfold L4AreaAt at hL4
  exact s0a_arith hBon hL (hL4.trans harea) hr hR

/- ### The completion `K*`: its incircle and interior -/

/-- **`o` is the common centre** of `K*`'s in- and circumcircles: `B̄(o, D − R*) ⊆ K*` and `r* = D − R*`. -/
theorem palBody_incircle (hPal : PalCompletion) {A : Finset ℝ²} (hA : A.Nonempty) :
    Metric.closedBall (palCentre hPal A) (Metric.diam (A : Set ℝ²) - palRadius hPal A) ⊆ palBody hPal A ∧
      inRadius (palBody hPal A) = Metric.diam (A : Set ℝ²) - palRadius hPal A := by
  obtain ⟨hAK, hconv, hK, hw⟩ := palBody_spec hPal hA
  exact constWidth_incircle ((Finset.coe_nonempty.2 hA).mono hAK) hK hconv hw

theorem palRadius_le_nine_tenths (hPal : PalCompletion) {A : Finset ℝ²} (hA : A.Nonempty) :
    palRadius hPal A ≤ 9 / 10 * Metric.diam (A : Set ℝ²) := by
  obtain ⟨hAK, -, hK, hw⟩ := palBody_spec hPal hA
  have hKne : (palBody hPal A).Nonempty := (Finset.coe_nonempty.2 hA).mono hAK
  obtain ⟨hD0, hdist⟩ := dist_le_of_constWidth hKne hK.isBounded hw
  obtain ⟨t, ht, w, hw', htw⟩ := exists_dist_eq_diam A hA
  exact encRadius_le_of_pair hD0 hdist (hAK (Finset.mem_coe.2 ht)) (hAK (Finset.mem_coe.2 hw')) htw

theorem palBody_interior (hPal : PalCompletion) {A : Finset ℝ²} (hD : 0 < Metric.diam (A : Set ℝ²)) :
    (interior (palBody hPal A)).Nonempty := by
  have hA := nonempty_of_diam_pos hD
  have h1 := palRadius_le_nine_tenths hPal hA
  exact interior_nonempty_of_closedBall_subset (by linarith) (palBody_incircle hPal hA).1

/- ### `FAMILIES:S0` (a) -/

/-- **`FAMILIES:S0` (a)**, given `PalCompletion`, `Bonnesen` and `SCOPE_G3o:L4`'s area bound at `A`. -/
theorem s0a (hPal : PalCompletion) (hBon : Bonnesen) {A : Finset ℝ²} (hD : 0 < Metric.diam (A : Set ℝ²))
    (hL4 : L4AreaAt A) :
    palRadius hPal A - Metric.diam (A : Set ℝ²) / 2 ≤
      Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  have hA := nonempty_of_diam_pos hD
  obtain ⟨hAK, hconv, hK, hw⟩ := palBody_spec hPal hA
  exact s0a_of_body hA hAK hconv hK hw (hBon _ hK hconv (palBody_interior hPal hD)) hL4

/-- **`FAMILIES:S0` (a) in the row's class:** every optimal `n`-set with `D ≥ 2` has `R* − D/2 ≤ (2D/√3)^{1/2}`. -/
theorem IsOptimal.s0a (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    palRadius hPal A - Metric.diam (A : Set ℝ²) / 2 ≤
      Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) :=
  Erdos99Lean.s0a hPal hBon (by linarith) (hL4 n A hA hD)

/- ### `ρ` -/

theorem palRho_sq (hPal : PalCompletion) {A : Finset ℝ²} (hA : A.Nonempty) :
    palRho hPal A ^ 2 = (palRadius hPal A - Metric.diam (A : Set ℝ²) / 2) *
      (palRadius hPal A - Metric.diam (A : Set ℝ²) / 2 + Metric.diam (A : Set ℝ²)) := by
  have h := palRadius_ge hPal hA
  have hD : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  unfold palRho
  rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
  ring

/-- `ρ² = M(M + D)` and `ρ² ≤ S(S + D)`, `M = R* − D/2`, `S = (2D/√3)^{1/2}`. -/
theorem IsOptimal.s0a_rho (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    palRho hPal A ^ 2 = (palRadius hPal A - Metric.diam (A : Set ℝ²) / 2) *
        (palRadius hPal A - Metric.diam (A : Set ℝ²) / 2 + Metric.diam (A : Set ℝ²)) ∧
      palRho hPal A ^ 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) *
        (Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) + Metric.diam (A : Set ℝ²)) := by
  have hne := nonempty_of_diam_pos (by linarith : 0 < Metric.diam (A : Set ℝ²))
  have hM := hA.s0a hPal hBon hL4 hD
  have hM0 := palRadius_ge hPal hne
  have hsq := palRho_sq hPal hne
  refine ⟨hsq, ?_⟩
  rw [hsq]
  exact mul_le_mul hM (by linarith) (by linarith) (Real.sqrt_nonneg _)

/-- The decimals, rounded up: `(2/√3)^{1/2} ≤ 1.0746`, `(2/√3)^{1/2} ≤ 1.0367²`, `2/√3 ≤ 2·1.0367·0.5571`. -/
theorem s0a_consts :
    Real.sqrt (2 / Real.sqrt 3) ≤ 10746 / 10000 ∧ Real.sqrt (2 / Real.sqrt 3) ≤ (10367 / 10000) ^ 2 ∧
      Real.sqrt (2 / Real.sqrt 3) ^ 2 ≤ 2 * (10367 / 10000) * (5571 / 10000) := by
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hnn : (0 : ℝ) ≤ 2 / Real.sqrt 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hp]
    nlinarith
  · rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hp]
    nlinarith
  · rw [Real.sq_sqrt hnn, div_le_iff₀ hp]
    nlinarith

/-- `R* − D/2 ≤ 1.0746·√D` for every optimal set with `D ≥ 2`. -/
theorem IsOptimal.s0a_decimal (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    palRadius hPal A - Metric.diam (A : Set ℝ²) / 2 ≤ 10746 / 10000 * Real.sqrt (Metric.diam (A : Set ℝ²)) := by
  have hM := hA.s0a hPal hBon hL4 hD
  have e : Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) =
      Real.sqrt (2 / Real.sqrt 3) * Real.sqrt (Metric.diam (A : Set ℝ²)) := by
    rw [show 2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3 = 2 / Real.sqrt 3 * Metric.diam (A : Set ℝ²) by ring,
      Real.sqrt_mul (by positivity)]
  rw [e] at hM
  have hc := s0a_consts.1
  have h1 := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (Metric.diam (A : Set ℝ²)))
  linarith

/-- **The arithmetic of `ρ`:** for `D ≥ 0`, `D/2 ≤ R` and `R − D/2 ≤ (2D/√3)^{1/2}`,
`((R − D/2)(R + D/2))^{1/2} ≤ 1.0367·(√√D)³ + 0.5571·√√D`. -/
theorem rho_bound {D R : ℝ} (hD0 : 0 ≤ D) (hR : D / 2 ≤ R) (hM : R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3)) :
    Real.sqrt ((R - D / 2) * (R + D / 2)) ≤
      10367 / 10000 * Real.sqrt (Real.sqrt D) ^ 3 + 5571 / 10000 * Real.sqrt (Real.sqrt D) := by
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (Real.sqrt D) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (2 / Real.sqrt 3) := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.sqrt_nonneg _
  have hs : Real.sqrt D = q ^ 2 := by
    rw [hq, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hDq : D = q ^ 4 := by
    have h0 := Real.sq_sqrt hD0
    rw [hs] at h0
    linear_combination -h0
  have hS : Real.sqrt (2 * D / Real.sqrt 3) = c * q ^ 2 := by
    rw [show 2 * D / Real.sqrt 3 = 2 / Real.sqrt 3 * D by ring, Real.sqrt_mul (by positivity), hs, hc]
  rw [hS] at hM
  obtain ⟨-, hca, hcb⟩ := s0a_consts
  rw [← hc] at hca hcb
  have hρ : (R - D / 2) * (R + D / 2) ≤ c * q ^ 2 * (c * q ^ 2 + D) := by
    have e : (R - D / 2) * (R + D / 2) = (R - D / 2) * (R - D / 2 + D) := by ring
    rw [e]
    exact mul_le_mul hM (by linarith) (by linarith) (mul_nonneg hc0 (pow_nonneg hq0 2))
  have k1 : c * q ^ 6 ≤ (10367 / 10000) ^ 2 * q ^ 6 := mul_le_mul_of_nonneg_right hca (by positivity)
  have k2 : c ^ 2 * q ^ 4 ≤ 2 * (10367 / 10000) * (5571 / 10000) * q ^ 4 :=
    mul_le_mul_of_nonneg_right hcb (by positivity)
  have k3 : 0 ≤ (5571 / 10000 : ℝ) ^ 2 * q ^ 2 := by positivity
  have e1 : c * q ^ 2 * (c * q ^ 2 + D) = c ^ 2 * q ^ 4 + c * q ^ 6 := by
    rw [hDq]
    ring
  have e2 : (10367 / 10000 * q ^ 3 + 5571 / 10000 * q) ^ 2 = (10367 / 10000) ^ 2 * q ^ 6 +
      2 * (10367 / 10000) * (5571 / 10000) * q ^ 4 + (5571 / 10000) ^ 2 * q ^ 2 := by ring
  have hb0 : 0 ≤ 10367 / 10000 * q ^ 3 + 5571 / 10000 * q :=
    add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq0 3)) (mul_nonneg (by norm_num) hq0)
  have hsq : (R - D / 2) * (R + D / 2) ≤ (10367 / 10000 * q ^ 3 + 5571 / 10000 * q) ^ 2 := by
    rw [e1] at hρ
    rw [e2]
    linarith
  calc Real.sqrt ((R - D / 2) * (R + D / 2))
      ≤ Real.sqrt ((10367 / 10000 * q ^ 3 + 5571 / 10000 * q) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 10367 / 10000 * q ^ 3 + 5571 / 10000 * q := Real.sqrt_sq hb0

/-- `rho_bound` with Mathlib's real powers: `≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}`. -/
theorem rho_bound_rpow {D R : ℝ} (hD0 : 0 ≤ D) (hR : D / 2 ≤ R)
    (hM : R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3)) :
    Real.sqrt ((R - D / 2) * (R + D / 2)) ≤ 10367 / 10000 * D ^ ((3 : ℝ) / 4) + 5571 / 10000 * D ^ ((1 : ℝ) / 4) := by
  have h := rho_bound hD0 hR hM
  have e1 : Real.sqrt (Real.sqrt D) = D ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD0]
    norm_num
  have e2 : (D ^ ((1 : ℝ) / 4)) ^ 3 = D ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]
    norm_num
  rw [e1, e2] at h
  exact h

/-- `ρ ≤ 1.0367·(√√D)³ + 0.5571·√√D` for every optimal set with `D ≥ 2`. -/
theorem IsOptimal.rho_le (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    palRho hPal A ≤ 10367 / 10000 * Real.sqrt (Real.sqrt (Metric.diam (A : Set ℝ²))) ^ 3 +
      5571 / 10000 * Real.sqrt (Real.sqrt (Metric.diam (A : Set ℝ²))) :=
  rho_bound (by linarith) (palRadius_ge hPal (nonempty_of_diam_pos (by linarith))) (hA.s0a hPal hBon hL4 hD)

/-- **The row's `ρ ≤ 1.0367·D^{3/4}(1 + o(1))`, explicit:** `ρ ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}` for every optimal
set with `D ≥ 2`. -/
theorem IsOptimal.rho_le_rpow (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    palRho hPal A ≤ 10367 / 10000 * Metric.diam (A : Set ℝ²) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow (by linarith) (palRadius_ge hPal (nonempty_of_diam_pos (by linarith))) (hA.s0a hPal hBon hL4 hD)

/- ### The hull variant: no completion -/

/-- **`o_A`**: the centre of the smallest closed disc holding `conv A`. -/
noncomputable def hullCentre (A : Finset ℝ²) : ℝ² :=
  encCentre (convexHull ℝ (A : Set ℝ²))

/-- **`R_A`**: the radius of the smallest closed disc holding `conv A`. -/
noncomputable def hullRadius (A : Finset ℝ²) : ℝ :=
  encRadius (convexHull ℝ (A : Set ℝ²))

/-- **`ρ_A := ((R_A − D/2)(R_A + D/2))^{1/2}`**, `D = diam A`. -/
noncomputable def hullRho (A : Finset ℝ²) : ℝ :=
  Real.sqrt ((hullRadius A - Metric.diam (A : Set ℝ²) / 2) * (hullRadius A + Metric.diam (A : Set ℝ²) / 2))

theorem hull_facts {A : Finset ℝ²} (hA : A.Nonempty) :
    IsCompact (convexHull ℝ (A : Set ℝ²)) ∧ Convex ℝ (convexHull ℝ (A : Set ℝ²)) ∧
      (convexHull ℝ (A : Set ℝ²)).Nonempty ∧
      (∀ x ∈ convexHull ℝ (A : Set ℝ²), ∀ y ∈ convexHull ℝ (A : Set ℝ²), dist x y ≤ Metric.diam (A : Set ℝ²)) ∧
      (A : Set ℝ²) ⊆ convexHull ℝ (A : Set ℝ²) ∧
      convexHull ℝ (A : Set ℝ²) ⊆ Metric.closedBall (hullCentre A) (hullRadius A) := by
  have hK : IsCompact (convexHull ℝ (A : Set ℝ²)) := A.finite_toSet.isCompact_convexHull ℝ
  have hsub : (A : Set ℝ²) ⊆ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _
  have hne : (convexHull ℝ (A : Set ℝ²)).Nonempty := (Finset.coe_nonempty.2 hA).mono hsub
  refine ⟨hK, convex_convexHull ℝ _, hne, ?_, hsub, encCentre_spec hK hne⟩
  intro x hx y hy
  have h := Metric.dist_le_diam_of_mem hK.isBounded hx hy
  rwa [convexHull_diam] at h

theorem hullRadius_ge {A : Finset ℝ²} (hA : A.Nonempty) : Metric.diam (A : Set ℝ²) / 2 ≤ hullRadius A := by
  obtain ⟨hK, -, -, -, hsub, -⟩ := hull_facts hA
  obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hA
  have h0 := half_dist_le_encRadius hK.isBounded (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw))
  rw [htw] at h0
  exact h0

/-- Given `PalCompletion`: `R_A ≤ R*` (as `conv A ⊆ K*`). -/
theorem hullRadius_le_palRadius (hPal : PalCompletion) {A : Finset ℝ²} (hA : A.Nonempty) :
    hullRadius A ≤ palRadius hPal A := by
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hA
  obtain ⟨-, hconv, -, -⟩ := palBody_spec hPal hA
  obtain ⟨-, -, hne, -, -, -⟩ := hull_facts hA
  exact encRadius_le hne ((convexHull_min hAK hconv).trans hKB)

theorem interior_convexHull_of_area {A : Finset ℝ²} (h : 0 < planeArea (convexHull ℝ (A : Set ℝ²))) :
    (interior (convexHull ℝ (A : Set ℝ²))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  have h1 := MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume (affineSpan ℝ (A : Set ℝ²)) hne
  have h2 := MeasureTheory.measure_mono_null (convexHull_subset_affineSpan (𝕜 := ℝ) (A : Set ℝ²)) h1
  unfold planeArea at h
  rw [h2, ENNReal.toReal_zero] at h
  exact lt_irrefl 0 h

/-- **S0 (a) for the hull:** Bonnesen's inequality at `conv A` and L4's area bound at `A` give
`R_A − D/2 ≤ (2D/√3)^{1/2}`. -/
theorem s0a_hull_of_area {A : Finset ℝ²} (hA : A.Nonempty) (hBon : BonnesenAt (convexHull ℝ (A : Set ℝ²)))
    (hL4 : L4AreaAt A) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  obtain ⟨hK, -, hne, hdist, -, -⟩ := hull_facts hA
  obtain ⟨hper0, hper⟩ := convexPerimeter_le_pi_mul_diam hne hK.isBounded
  rw [convexHull_diam] at hper
  have hL : convexPerimeter (convexHull ℝ (A : Set ℝ²)) ^ 2 ≤ (Real.pi * Metric.diam (A : Set ℝ²)) ^ 2 :=
    pow_le_pow_left₀ hper0 hper 2
  have hr := inRadius_le_sub hne hdist
  have hR := hullRadius_ge hA
  unfold L4AreaAt at hL4
  exact s0a_arith hBon hL hL4 hr hR

/-- **The hull variant of `FAMILIES:S0` (a), without `PalCompletion`:** given `Bonnesen` and `L4Area`, every optimal
`n`-set with `D ≥ 2` has `R_A − D/2 ≤ (2D/√3)^{1/2}`. -/
theorem IsOptimal.s0a_hull (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  have hne := nonempty_of_diam_pos (by linarith : 0 < Metric.diam (A : Set ℝ²))
  have hL := hL4 n A hA hD
  have hs1 : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
  rcases lt_or_ge (Metric.diam (A : Set ℝ²)) 5 with h5 | h5
  · -- `2 ≤ D < 5`: `R_A ≤ 0.9·D` already suffices
    obtain ⟨-, -, -, hdist, hsub, -⟩ := hull_facts hne
    obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hne
    have h9 : hullRadius A ≤ 9 / 10 * Metric.diam (A : Set ℝ²) :=
      encRadius_le_of_pair Metric.diam_nonneg hdist (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw)) htw
    have h4 : 2 / 5 * Metric.diam (A : Set ℝ²) ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
      rw [Real.le_sqrt (by linarith) (div_nonneg (by linarith) hp.le), le_div_iff₀ hp]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < Metric.diam (A : Set ℝ²))
          (by linarith : (0 : ℝ) < 5 - Metric.diam (A : Set ℝ²)),
        mul_nonneg (sq_nonneg (Metric.diam (A : Set ℝ²))) (by linarith : (0 : ℝ) ≤ 2 - Real.sqrt 3)]
    linarith
  · -- `D ≥ 5`: the hull has positive area, so interior points, and Bonnesen applies
    have hpi := Real.pi_pos
    have hq : 2 / Real.sqrt 3 < Metric.diam (A : Set ℝ²) / 4 := by
      rw [div_lt_div_iff₀ hp (by norm_num)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Metric.diam (A : Set ℝ²) - 5)
        (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 17 / 10)]
    have hlt : 2 * Real.pi / Real.sqrt 3 * Metric.diam (A : Set ℝ²) <
        Real.pi * Metric.diam (A : Set ℝ²) ^ 2 / 4 := by
      have e1 : 2 * Real.pi / Real.sqrt 3 * Metric.diam (A : Set ℝ²) =
          (Real.pi * Metric.diam (A : Set ℝ²)) * (2 / Real.sqrt 3) := by ring
      have e2 : Real.pi * Metric.diam (A : Set ℝ²) ^ 2 / 4 =
          (Real.pi * Metric.diam (A : Set ℝ²)) * (Metric.diam (A : Set ℝ²) / 4) := by ring
      rw [e1, e2]
      exact mul_lt_mul_of_pos_left hq (mul_pos hpi (by linarith))
    have harea : 0 < planeArea (convexHull ℝ (A : Set ℝ²)) := by
      unfold L4AreaAt at hL
      linarith
    obtain ⟨hK, hconv, -, -, -, -⟩ := hull_facts hne
    exact s0a_hull_of_area hne (hBon _ hK hconv (interior_convexHull_of_area harea)) hL

/-- **The hull variant of `FAMILIES:S0` (b), no hypothesis:** for every finite set, every diametral pair's midpoint is
within `ρ_A` of `o_A`, and its line passes within `ρ_A` of `o_A`. -/
theorem s0b_hull {A : Finset ℝ²} {t w : ℝ²} (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set ℝ²)) :
    dist (midpoint ℝ t w) (hullCentre A) ≤ hullRho A ∧
      Metric.infDist (hullCentre A) (affineSpan ℝ {t, w} : Set ℝ²) ≤ hullRho A := by
  have hA : A.Nonempty := ⟨t, ht⟩
  obtain ⟨-, -, -, -, hsub, hball⟩ := hull_facts hA
  have h := midpoint_dist_sq_le (hsub.trans hball) ht hw htw
  have h1 : dist (midpoint ℝ t w) (hullCentre A) ≤ hullRho A := by
    unfold hullRho
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt h
  refine ⟨h1, ?_⟩
  have hmem : midpoint ℝ t w ∈ (affineSpan ℝ {t, w} : Set ℝ²) :=
    AffineMap.lineMap_mem_affineSpan_pair _ _ _
  calc Metric.infDist (hullCentre A) (affineSpan ℝ {t, w} : Set ℝ²)
      ≤ dist (hullCentre A) (midpoint ℝ t w) := Metric.infDist_le_dist_of_mem hmem
    _ = dist (midpoint ℝ t w) (hullCentre A) := dist_comm _ _
    _ ≤ hullRho A := h1

/- ### Every optimal set with `D > 0`: below `D = 5`, `R ≤ 0.9·D` alone suffices -/

/-- For `0 ≤ D ≤ 5` and `R ≤ 0.9·D`: `R − D/2 ≤ (2D/√3)^{1/2}` (no Bonnesen, no L4). -/
theorem s0a_small {D R : ℝ} (hD0 : 0 ≤ D) (hD5 : D ≤ 5) (hR : R ≤ 9 / 10 * D) :
    R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3) := by
  have hs2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h4 : 2 / 5 * D ≤ Real.sqrt (2 * D / Real.sqrt 3) := by
    rw [Real.le_sqrt (by linarith) (div_nonneg (by linarith) hp.le), le_div_iff₀ hp]
    nlinarith [mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ 5 - D),
      mul_nonneg (sq_nonneg D) (by linarith : (0 : ℝ) ≤ 2 - Real.sqrt 3)]
  linarith

/-- **`FAMILIES:S0` (a) for every optimal set with `D > 0`**, given `PalCompletion`, `Bonnesen`, `L4Area` (these two
are used only for `D ≥ 5`). -/
theorem IsOptimal.s0a_pos (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²}
    (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    palRadius hPal A - Metric.diam (A : Set ℝ²) / 2 ≤
      Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  rcases lt_or_ge (Metric.diam (A : Set ℝ²)) 5 with h5 | h5
  · exact s0a_small hD.le h5.le (palRadius_le_nine_tenths hPal (nonempty_of_diam_pos hD))
  · exact hA.s0a hPal hBon hL4 (by linarith)

/-- `ρ ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}` for every optimal set with `D > 0`. -/
theorem IsOptimal.rho_le_rpow_pos (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ}
    {A : Finset ℝ²} (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    palRho hPal A ≤ 10367 / 10000 * Metric.diam (A : Set ℝ²) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow hD.le (palRadius_ge hPal (nonempty_of_diam_pos hD)) (hA.s0a_pos hPal hBon hL4 hD)

/-- The hull variant for every optimal set with `D > 0`, given `Bonnesen` and `L4Area`. -/
theorem IsOptimal.s0a_hull_pos (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 0 < Metric.diam (A : Set ℝ²)) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := by
  rcases lt_or_ge (Metric.diam (A : Set ℝ²)) 2 with h2 | h2
  · have hne := nonempty_of_diam_pos hD
    obtain ⟨-, -, -, hdist, hsub, -⟩ := hull_facts hne
    obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hne
    have h9 : hullRadius A ≤ 9 / 10 * Metric.diam (A : Set ℝ²) :=
      encRadius_le_of_pair Metric.diam_nonneg hdist (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw)) htw
    exact s0a_small hD.le (by linarith) h9
  · exact hA.s0a_hull hBon hL4 h2

/-- `ρ_A ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}` for every optimal set with `D > 0`, given `Bonnesen` and `L4Area`. -/
theorem IsOptimal.rho_hull_le_rpow_pos (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²}
    (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    hullRho A ≤ 10367 / 10000 * Metric.diam (A : Set ℝ²) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow hD.le (hullRadius_ge (nonempty_of_diam_pos hD)) (hA.s0a_hull_pos hBon hL4 hD)

/-- Given `Bonnesen` and `L4Area`, every optimal `n`-set with `D ≥ 2` has `ρ_A ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}`. -/
theorem IsOptimal.rho_hull_le_rpow (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    hullRho A ≤ 10367 / 10000 * Metric.diam (A : Set ℝ²) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow (by linarith) (hullRadius_ge (nonempty_of_diam_pos (by linarith))) (hA.s0a_hull hBon hL4 hD)

end Erdos99Lean
