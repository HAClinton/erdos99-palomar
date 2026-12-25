module

public import Erdos99Lean.Z3Hull
public import Erdos99Lean.DiscBudget

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC1: case (H) defined, and `KCOUNT:K0.1` as a composition

Workspace file `data/erdos-99/lean/Erdos99Lean/CaseH.lean` (Lean push LC1, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

From the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: N. Stewart's density bound
`E99.DensityBound.card_le_density_mul_sq` (a 1-separated set has at most `π/(2√3) (diam + 2)²`
points: the half `D² ≥ (2√3/π) n (1 - o(1))` of `P:Theorem 11`), `Erdos99.cSides`,
`Erdos99.card_cSides`, `Erdos99.cVerts`, `Erdos99.mem_cVerts`, `Erdos99.toC`,
`Erdos99.boundedFace_subset_hull` and `Erdos99.cUnitEdges_isPlaneGraph`. None is stated with
`Core01`'s redefined `Erdos99.IsOptimal`, and none is one of the audit's trap declarations (T53).
Our own earlier files: `Split.lean` (`G3oLex`), `Defs.lean`, `Bridge.lean` (normal form),
`Faces.lean`, `FaceWalk.lean` (face polygons), `Separation.lean` (`WALLS2:Z5′`,
`IsLexMinimalOptimum.rim_width`, `rho0_lt`, `subset_coreFace`, depth), `Z3Hull.lean`
(`WALLS2:Z3` (b), `IsNormalForm.hull_form_of_le`, `freeCentres`). The proof follows referee sk48's
composition (`data/erdos-99/scratch/g3/review/k01/sk48_notes.md` §2), with one change of route for
the area, stated below.

## Rows proposed (the registry holds the reviewed verdict)

* `KCOUNT:K0.1` (G3(o) ⇒ (H), with M2; CONFIRMED (fix), K01R, sk48), as a composition: every
  sequence of lex-minimal optima with `n_k → ∞` and `|C_k|/n_k → 0` is in case (H)
  (`isCaseH_of_lexMin_seq`; the G3oLex form `caseH_of_not_G3oLex`), with the inputs not yet in our
  Lean taken as the named hypotheses below.
* The bridge the registry flags under `WALLS2:Z5′` (the row's case (H) rests on the prose's
  remark that F° qualifies for large n, not in Lean): the main face qualifies at every
  size once `Ω_{ρ*}` is non-empty and the face is bounded (`caseH_bounds`, from a free disc of
  radius `2√|C|` inside the face; no collar area needed).

## Setting and words

`A` is a finite set of points, `n = |A|`, `C = core A`, `T = diamPoints A`, `D = diam A`, `G` the
unit graph on `C` drawn in `ℂ` through `Erdos99.toC`; a face is a member of `coreFaces A`.

* `cArea X`: the area of a set `X` of `ℂ`, measured in `ℝ²` through the drawing isometry
  (`volume (toC ⁻¹' X)`, as a real number).
* `sym2Len e`: the length of the segment with the two ends of `e`.
* `hullCorners S`, `polyPerimeter S`: the corners of `conv S` (its points that are extreme points),
  and the sum of the lengths of the sides of the corner polygon (`Erdos99.cSides`). For a set whose
  hull has interior points this is the perimeter of `conv S`; every hypothesis below that uses it
  asks for interior points.
* `omegaStar A`: `Ω_{ρ*} = freeCentres A (2√|C|)`, the centres of open discs of radius `ρ* = 2√|C|`
  inside `conv A` that miss `G` (`WALLS2` §Z4).
* `nThinBound A = 150·D·√|C| + 30|C| + 44D + 17√|C| + 3` (`WALLS2:Z4(a)`'s bound on `N_thin`),
  `z5Bound A = 83·D·√|C| + 18|C| + 27D + 10√|C| + 2` (`WALLS2:Z5` (ii)'s bound on `d*²`),
  `k5Bound ε = 8.83 ε + ε·tan(arcsin ε)` (`KCOUNT:§K5` item 3 without its `o(1)`; 8.83 is the row's
  constant, an upper bound rounded up from `16√3/π = 8.8213…`, `BAYS:B4.2`'s registry note).
* `mainFace A`: **the main face `F°`**, the face holding `conv(Ω_{ρ*})` when one exists (chosen; it
  is unique once `Ω_{ρ*}` is non-empty), and `∅` otherwise.
* The rate functions `rateG1`, `rateE2`, `rateX`, `rateEta` of `s = |C|/n` and `u = 1/√n`
  (explicit; `rateEta s u → 0` as `s, u → 0`, `tendsto_rateEta`).

Exists: the main face `F°_k`: `mainFace_spec`, from `Ω_{ρ*} ≠ ∅` (`IsNormalForm.hull_form_of_le`),
and `Ω_{ρ*} ≠ ∅` from `Z4aCount` once `n - |C| > N_thin` (`one_face`). The corner set `P` of a
bounded face: `IsNormalForm.exists_facePolygon`. The free disc that makes `F°` qualify for
`WALLS2:Z5′`: any point of `Ω_{ρ*}`. The outer face in `K5Outer`: the hypothesis speaks of every
unbounded face of `G` (there is exactly one, `existsUnique_unbounded_unitFace`).

## The named hypotheses (each carries its row's statement, `lean/WORKING_RULES.md` rule 14)

* `Z4aCount` (`WALLS2:Z4(a)`, CONFIRMED (fix)), as the write-up's `WALLS2.md` §Z4 (a) states it:
  for every lex-minimal optimum, the rattlers outside `Ω_{ρ*}` number less than
  `150·D·√|C| + 30|C| + 44D + 17√|C| + 3` (`Z4aAt`). The registry cell says: outside the main face;
  the write-up's statement counts the rattlers outside `Ω_{ρ*}` (the main face holds `conv Ω_{ρ*}`,
  so these include every rattler outside it), and is what sk48's step 1 uses (the main face needs
  `Ω_{ρ*} ≠ ∅` to exist). The write-up's opening clause, if `Ω_{ρ*} ≠ ∅`, is read as introducing
  `F°` only: the proof of (a) never uses it, and the write-up's own corollary (case (M)) derives
  `Ω_{ρ*} ≠ ∅` for large `n` from the count, as `one_face` does.
* `Z5Rim` (`WALLS2:Z5` (ii), CONFIRMED): for every lex-minimal optimum with `Ω_{ρ*} ≠ ∅`, every
  core point is within `d*` of the frontier of `conv A`, `d*² < 83·D·√|C| + 18|C| + 27D + 10√|C| + 2`
  (`Z5At`). Clause (iii) is `WALLS2:Z3` (b), already in Lean (`mainFace_spec`); clause (i) is not
  used (below).
* `K5Outer` (`KCOUNT:§K5` item 3, CONFIRMED): for every `δ` with `0 < δ` and `155δ < 1`
  (`ε = (155δ)^{1/3} < 1`) and every `θ > 0`, for all large `n`, every lex-minimal optimum of size
  `n` with `|C| ≤ δn` has at most `(8.83ε + ε·tan(arcsin ε) + θ)·n` rattlers in the unbounded face
  of `G` (the row's `o(1)` read as `θ`, uniform over the class for fixed `δ`).
* `DiamUpper` (`P:Theorem 11`, the half bounding `D(n)` above): every optimal `n`-set has
  `D ≤ √(2√3·n/π) + 2/√3` (`DiamUpperAt`).
* `RattlersPerFace` (`SCOPE:§2.4 Consequences (rattlers per face)`, CONFIRMED): every bounded face
  `F` of a lex-minimal optimum holds at most `(2/√3)·area(F)` rattlers (`RattlersPerFaceAt`).
* `Isoperimetric` (classical, the isoperimetric inequality for convex polygons):
  `4π·area(int conv S) ≤ per(S)²` for every finite `S` of `ℂ` whose hull has interior points.
* `BarbierBound` (classical: Barbier's theorem with a constant-width completion, or Cauchy's
  formula: a convex polygon has perimeter at most `π` times its diameter): `per(S) ≤ π·diam S`.
* `PerimeterMono` (classical, Cauchy's formula or Archimedes: a convex polygon inside another has
  the smaller perimeter): `S ⊆ conv S'` gives `per(S) ≤ per(S')`.

**The change of route (the area, sk48 step 3).** sk48's main route reads
`area(K) ≥ πD²/4 - (2π/√3)D - (√3/2)(|C| + N_thin)` from the proof of `WALLS2:Z5` (i); the row's
statement (i), `area(conv A ∖ K) ≤ δA`, gives no lower bound on `area(F°)` without one on
`area(conv A)`, and rule 14 forbids a value read from a proof. sk48's own alternative (fix 2, step
3's last sentence) is used: `SCOPE:§2.4 Consequences (rattlers per face)` with `P:Theorem 11`'s
upper half, which gives the sharper `area(F°) ≥ πD²/4 - (π/√3)D - (√3/2)(|C| + N_thin)`.
`RattlersPerFace` is therefore a named hypothesis the brief did not list.

## Case (H): which clause of `IsCaseH` states which of sk48's (H1) to (H4)

`IsCaseH A`: there are faces `F k` and **one sequence `η k → 0`** (`Filter.Tendsto η atTop (𝓝 0)`,
never a constant the statement picks) such that for all large `k`:
* (H0) `F k` is a **bounded** face of `G_k` (so the outer region never qualifies);
* (H1) the rattlers not in `F k` number at most `η_k·n_k` (sk48's `≤ N_thin(k) = o(n_k)`);
* (H2) `area(F k) ≥ (π/4 - η_k)·D_k²` (sk48's `(π/4 - o(1))·D²`);
* (H3) `F k` is the interior of a strictly convex polygon `P` (`IsFacePolygon`: corners extreme,
  corners core points, sides exactly the boundary edges) with unit sides, `2√(π·area F) ≤ |P|`,
  `|P| ≥ (π - η_k)·D_k` (sk48's `k ≥ πD - o(D)`), and `0 ≤ per(conv A_k) - |P| ≤ η_k·D_k` (T1R's
  form, `o(D)`);
* (H4) every core point has depth (distance to the frontier of `conv T`) at most `η_k·D_k`
  (sk48's `≤ ρ₀ < 2√|C| = o(D)`, `WALLS2:Z5′`), and lies within `η_k·D_k` of the frontier of
  `conv A` (sk48's `d* = o(D)`, `Z5`(ii)).
Left out of (H4), with the reason: sk48's last sentence (every edge of conv T is shorter than
`ε_k D` with `ε_k → 0`, Theorem K, so the caps have height `o(D)`, `CAPS:C4`). It needs
`KCOUNT:Theorem K` and `CAPS:C4`, which are not among this push's hypotheses (Theorem K enters K0.1
only through §K5, which is used only to rule out the outer face), and no consumer of (H) in sk48's
§4 list (a) to (e) uses it. Of (H3) and (H4), the parts that rest on a named hypothesis: (H3)'s
`2√(π·area) ≤ |P|` on `Isoperimetric`, `|P| ≤ per(conv A)` on `PerimeterMono`, `per(conv A) ≤ πD`
on `BarbierBound`; (H4)'s rim clause on `Z5Rim`; (H4)'s depth clause on no hypothesis (our
`WALLS2:Z5′`). The explicit (non-asymptotic) bounds are `one_face` and `caseH_bounds`.

## Theorems, in plain words

* `IsFacePolygon.hullCorners_eq`: the corners of a face polygon are all corners of its hull.
* `IsFacePolygon.sym2Len_eq_one`: every side of a face polygon has length 1.
* `IsFacePolygon.polyPerimeter_eq`: the perimeter of a face polygon `P` is `|P|`.
* `diam_cVerts`: drawing a set in `ℂ` keeps its diameter.
* `IsLexMinimalOptimum.mem_convexHull_diamPoints_of_mem_face`: a point in a bounded face of a
  lex-minimal optimum lies in `conv T`.
* `mainFace_spec`: (lex-minimal, `Ω_{ρ*} ≠ ∅`) the main face is a face and holds `conv(Ω_{ρ*})`.
* `card_rattlers_add_core`: an optimal `n`-set has `|R| + |C| = n`.
* `card_split`: the points of a finite set drawn inside a set `F` of `ℂ` and those drawn outside it
  make up the set.
* `one_face`: **sk48 step 1.** (`Z4aCount`; lex-minimal; `N_thin < n - |C|`) `Ω_{ρ*}` is non-empty,
  the main face holds `conv(Ω_{ρ*})`, and fewer than `N_thin` rattlers lie outside it.
* `quarter_pi_bound`: `D ≤ √(2√3 n/π) + 2/√3` gives `(π/4)D² - (π/√3)D ≤ (√3/2)n`.
* `diam_sq_le_five`: the same hypothesis and `n ≥ 1` give `D² ≤ 5n`.
* `card_le_nine_diam_sq`: a 1-separated set of diameter `D ≥ 1` has at most `9D²` points.
* `le_of_sq_le_sq'`: `X² ≤ Y²` and `Y ≥ 0` give `X ≤ Y`.
* `caseH_numeric`: the arithmetic of the rates: `N_thin ≤ n·rateG1`, `1 ≤ 3uD`, `√|C| ≤ 3√s·D`,
  `z5Bound ≤ D²·rateX` (with `D² ≤ 5n ≤ 45D²`, `s = |C|/n`, `u²n = 1`).
* `isoperimetric_step`: `area ≥ (π/4 - e)D²` and `4π·area ≤ k²` give `k ≥ (π - 4e)D`.
* `caseH_bounds`: **sk48 steps 3 to 5, explicit.** (named hypotheses; lex-minimal; `Ω_{ρ*} ≠ ∅`;
  the main face bounded) `area(F°) ≥ (√3/2)(n - |C| - #outside)`; `(π/4)D² - (π/√3)D ≤ (√3/2)n`;
  `F°` is a unit polygon `P` with `4π·area(F°) ≤ |P|² `, `|P| ≤ per(conv A) ≤ πD`; every core point
  has depth `≤ ρ₀ < 2√|C|` in `conv T`; the `Z5` (ii) rim bound.
* `rpow_third_fortieth`: `(155 · (1/9920000))^{1/3} = 1/40`.
* `k5Bound_fortieth_le`: `8.83/40 + (1/40)·tan(arcsin(1/40)) ≤ 23/100`.
* `rate_facts`: the rate functions are non-negative and each is at most `rateEta`.
* `tendsto_rateEta`, `tendsto_rateG1`: `rateEta s_k u_k → 0` and `rateG1 s_k u_k → 0` when
  `s_k, u_k → 0`.
* `sqrt3_consts`: `√3 > 0`, `√3/2 ≤ 1` and `π/√3 ≤ 2`.
* `caseH_arith`: the arithmetic of steps 3 to 5: from the explicit bounds (`m < N_thin ≤ n·g₁`,
  `1 ≤ 3uD`, `√|C| ≤ 3√s·D`, `n ≤ 9D²`, `z5Bound ≤ D²X`, the two area bounds, `4π·area ≤ k²`,
  `per ≤ πD`, `ρ₀ < 2√|C|`, `d² < z5Bound`) to the clauses of case (H) with `η = rateEta s u`.
* `caseH_at`: **case (H) at one set.** (seven named hypotheses; lex-minimal; `n ≥ 1`;
  `s = |C|/n`, `u²n = 1`, `s + g₁(s, u) < 1/4`; at most `0.48n` rattlers in each unbounded face)
  the main face is a bounded face and every clause of case (H) holds at this set with
  `η = rateEta s u`.
* `isCaseH_of_lexMin_seq`: **`KCOUNT:K0.1` as a composition.** Under the eight named hypotheses,
  every sequence of lex-minimal optima with `n_k → ∞` and `|C_k|/n_k → 0` is in case (H), with the
  main faces `mainFace (A k)` and `η_k = rateEta(|C_k|/n_k, 1/√n_k)`.
* `caseH_of_not_G3oLex`: under the same hypotheses, if `G3oLex` fails then some sequence of
  lex-minimal optima with `n_k → ∞` and `|C_k|/n_k → 0` is in case (H) (with
  `erdos_99_iff_split_lex`: Erdős 99 reduces to G2 and: no such sequence in case (H)).

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Words -/

/-- The area of a set of `ℂ`, measured in `ℝ²` through the drawing isometry `toC`. -/
noncomputable def cArea (X : Set ℂ) : ℝ :=
  (MeasureTheory.volume (Erdos99.toC ⁻¹' X : Set ℝ²)).toReal

/-- The length of the segment joining the two ends of `e`. -/
noncomputable def sym2Len (e : Sym2 ℂ) : ℝ :=
  Sym2.lift ⟨fun a b => dist a b, fun a b => dist_comm a b⟩ e

/-- The corners of `conv S`: the points of `S` that are extreme points of `conv S`. -/
noncomputable def hullCorners (S : Finset ℂ) : Finset ℂ :=
  S.filter (fun z => z ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)))

/-- The perimeter of `conv S`: the total length of the sides of its corner polygon. -/
noncomputable def polyPerimeter (S : Finset ℂ) : ℝ :=
  ∑ e ∈ Erdos99.cSides (hullCorners S), sym2Len e

/-- `Ω_{ρ*}`, `ρ* = 2√|C|`: the centres of open `ρ*`-discs inside `conv A` that miss `G`. -/
noncomputable def omegaStar (A : Finset ℝ²) : Set ℝ² :=
  freeCentres A (2 * Real.sqrt ((core A).card : ℝ))

/-- `WALLS2:Z4(a)`'s bound: `150·D·√|C| + 30|C| + 44D + 17√|C| + 3`. -/
noncomputable def nThinBound (A : Finset ℝ²) : ℝ :=
  150 * Metric.diam (A : Set ℝ²) * Real.sqrt ((core A).card : ℝ) + 30 * ((core A).card : ℝ) +
    44 * Metric.diam (A : Set ℝ²) + 17 * Real.sqrt ((core A).card : ℝ) + 3

/-- `WALLS2:Z5` (ii)'s bound on `d*²`: `83·D·√|C| + 18|C| + 27D + 10√|C| + 2`. -/
noncomputable def z5Bound (A : Finset ℝ²) : ℝ :=
  83 * Metric.diam (A : Set ℝ²) * Real.sqrt ((core A).card : ℝ) + 18 * ((core A).card : ℝ) +
    27 * Metric.diam (A : Set ℝ²) + 10 * Real.sqrt ((core A).card : ℝ) + 2

/-- `KCOUNT:§K5` item 3's coefficient without its `o(1)`: `8.83 ε + ε·tan(arcsin ε)`. -/
noncomputable def k5Bound (ε : ℝ) : ℝ := 883 / 100 * ε + ε * Real.tan (Real.arcsin ε)

/-- **The main face `F°`**: the face holding `conv(Ω_{ρ*})` when there is one, `∅` otherwise. -/
noncomputable def mainFace (A : Finset ℝ²) : Set ℂ :=
  if h : ∃ F ∈ coreFaces A, ∀ x ∈ convexHull ℝ (omegaStar A), Erdos99.toC x ∈ F then
    Classical.choose h else ∅

/- ### The named hypotheses -/

/-- `WALLS2:Z4(a)` at one set: the rattlers outside `Ω_{ρ*}` number less than the bound. -/
def Z4aAt (A : Finset ℝ²) : Prop :=
  (((rattlers A).filter (fun x => x ∉ omegaStar A)).card : ℝ) < nThinBound A

/-- **`WALLS2:Z4(a)`** for every lex-minimal optimum. -/
def Z4aCount : Prop :=
  ∀ (n : ℕ) (A : Finset ℝ²), IsLexMinimalOptimum n A → Z4aAt A

/-- `WALLS2:Z5` (ii) at one set: if `Ω_{ρ*} ≠ ∅`, every core point is within `d*` of the frontier
of `conv A`, with `d*² < 83·D·√|C| + 18|C| + 27D + 10√|C| + 2`. -/
def Z5At (A : Finset ℝ²) : Prop :=
  (omegaStar A).Nonempty → ∃ d : ℝ, d ^ 2 < z5Bound A ∧
    ∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (A : Set ℝ²))) ≤ d

/-- **`WALLS2:Z5` (ii)** for every lex-minimal optimum. -/
def Z5Rim : Prop :=
  ∀ (n : ℕ) (A : Finset ℝ²), IsLexMinimalOptimum n A → Z5At A

/-- **`KCOUNT:§K5` item 3**: for `0 < δ`, `155δ < 1`, `ε = (155δ)^{1/3}` and every `θ > 0`, for
all large `n` every lex-minimal optimum of size `n` with `|C| ≤ δn` has at most
`(8.83ε + ε·tan(arcsin ε) + θ)·n` rattlers in the unbounded face of `G`. -/
def K5Outer : Prop :=
  ∀ δ : ℝ, 0 < δ → 155 * δ < 1 → ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℝ², IsLexMinimalOptimum n A → ((core A).card : ℝ) ≤ δ * (n : ℝ) →
      ∀ F ∈ coreFaces A, ¬ Bornology.IsBounded F →
        (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤
          (k5Bound ((155 * δ) ^ ((1 : ℝ) / 3)) + θ) * (n : ℝ)

/-- `P:Theorem 11`'s upper half at one set: `D ≤ √(2√3·|A|/π) + 2/√3`. -/
def DiamUpperAt (A : Finset ℝ²) : Prop :=
  Metric.diam (A : Set ℝ²) ≤
    Real.sqrt (2 * Real.sqrt 3 * (A.card : ℝ) / Real.pi) + 2 / Real.sqrt 3

/-- **`P:Theorem 11`, the half bounding `D(n)` above**, for every optimal set. -/
def DiamUpper : Prop :=
  ∀ (n : ℕ) (A : Finset ℝ²), IsOptimal n A → DiamUpperAt A

/-- `SCOPE:§2.4 Consequences (rattlers per face)` at one set: every bounded face `F` holds at most
`(2/√3)·area(F)` rattlers. -/
def RattlersPerFaceAt (A : Finset ℝ²) : Prop :=
  ∀ F ∈ coreFaces A, Bornology.IsBounded F →
    (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤ 2 / Real.sqrt 3 * cArea F

/-- **`SCOPE:§2.4 Consequences (rattlers per face)`** for every lex-minimal optimum. -/
def RattlersPerFace : Prop :=
  ∀ (n : ℕ) (A : Finset ℝ²), IsLexMinimalOptimum n A → RattlersPerFaceAt A

/-- **The isoperimetric inequality for convex polygons** (classical). -/
def Isoperimetric : Prop :=
  ∀ S : Finset ℂ, (interior (convexHull ℝ (S : Set ℂ))).Nonempty →
    4 * Real.pi * cArea (interior (convexHull ℝ (S : Set ℂ))) ≤ polyPerimeter S ^ 2

/-- **Barbier's bound** (classical): a convex polygon has perimeter at most `π` times its
diameter. -/
def BarbierBound : Prop :=
  ∀ S : Finset ℂ, (interior (convexHull ℝ (S : Set ℂ))).Nonempty →
    polyPerimeter S ≤ Real.pi * Metric.diam (S : Set ℂ)

/-- **Monotonicity of the perimeter** (classical): a convex polygon inside another has the smaller
perimeter. -/
def PerimeterMono : Prop :=
  ∀ S S' : Finset ℂ, (interior (convexHull ℝ (S : Set ℂ))).Nonempty →
    (S : Set ℂ) ⊆ convexHull ℝ (S' : Set ℂ) → polyPerimeter S ≤ polyPerimeter S'

/- ### Case (H) -/

/-- **Case (H)** for a sequence of sets `A k` (`n_k = |A k|`, `D_k = diam (A k)`): faces `F k` and
one sequence `η k → 0` such that, for all large `k`, (H0) `F k` is a bounded face of `G_k`;
(H1) at most `η_k n_k` rattlers lie outside it; (H2) its area is at least `(π/4 - η_k) D_k²`;
(H3) it is the interior of a strictly convex unit polygon `P` with `2√(π·area) ≤ |P|`,
`|P| ≥ (π - η_k) D_k` and `0 ≤ per(conv A_k) - |P| ≤ η_k D_k`; (H4) every core point has depth at
most `η_k D_k` in `conv T_k` and lies within `η_k D_k` of the frontier of `conv A_k`. -/
def IsCaseH (A : ℕ → Finset ℝ²) : Prop :=
  ∃ (F : ℕ → Set ℂ) (η : ℕ → ℝ), Filter.Tendsto η Filter.atTop (nhds 0) ∧
    ∀ᶠ k in Filter.atTop,
      F k ∈ coreFaces (A k) ∧ Bornology.IsBounded (F k) ∧
      (((rattlers (A k)).filter (fun x => Erdos99.toC x ∉ F k)).card : ℝ) ≤
        η k * ((A k).card : ℝ) ∧
      (Real.pi / 4 - η k) * Metric.diam (A k : Set ℝ²) ^ 2 ≤ cArea (F k) ∧
      (∃ P : Finset ℂ, IsFacePolygon (A k) (F k) P ∧ (∀ e ∈ Erdos99.cSides P, sym2Len e = 1) ∧
        2 * Real.sqrt (Real.pi * cArea (F k)) ≤ (P.card : ℝ) ∧
        (Real.pi - η k) * Metric.diam (A k : Set ℝ²) ≤ (P.card : ℝ) ∧
        (P.card : ℝ) ≤ polyPerimeter (Erdos99.cVerts (A k)) ∧
        polyPerimeter (Erdos99.cVerts (A k)) ≤ (P.card : ℝ) + η k * Metric.diam (A k : Set ℝ²)) ∧
      (∀ v ∈ core (A k),
        Metric.infDist v (frontier (convexHull ℝ (diamPoints (A k) : Set ℝ²))) ≤
          η k * Metric.diam (A k : Set ℝ²)) ∧
      (∀ v ∈ core (A k), Metric.infDist v (frontier (convexHull ℝ (A k : Set ℝ²))) ≤
          η k * Metric.diam (A k : Set ℝ²))

/- ### Face polygons: corners, unit sides, perimeter -/

theorem IsFacePolygon.hullCorners_eq {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) : hullCorners P = P :=
  Finset.filter_true_of_mem (fun z hz => hP.2.1 z hz)

theorem IsFacePolygon.sym2Len_eq_one {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) : ∀ e ∈ Erdos99.cSides P, sym2Len e = 1 := by
  intro e he
  induction e using Sym2.ind with
  | mk a b =>
    have h1 := hP.side_unit a b he
    show dist a b = 1
    exact h1.2.2.2

theorem IsFacePolygon.polyPerimeter_eq {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) : polyPerimeter P = (P.card : ℝ) := by
  unfold polyPerimeter
  rw [hP.hullCorners_eq, Finset.sum_congr rfl hP.sym2Len_eq_one, Finset.sum_const,
    Erdos99.card_cSides hP.2.1 (hP.nonempty_interior hF), nsmul_eq_mul, mul_one]

theorem diam_cVerts (A : Finset ℝ²) :
    Metric.diam (Erdos99.cVerts A : Set ℂ) = Metric.diam (A : Set ℝ²) := by
  unfold Erdos99.cVerts
  rw [Finset.coe_image]
  exact Erdos99.toC.diam_image _

theorem IsLexMinimalOptimum.mem_convexHull_diamPoints_of_mem_face {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hb : Bornology.IsBounded F) {x : ℝ²} (hx : Erdos99.toC x ∈ F) :
    x ∈ convexHull ℝ (diamPoints A : Set ℝ²) := by
  have hsep := h.1.isOptimal.sep
  have hplane := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have h1 := Erdos99.boundedFace_subset_hull hplane hF hb hx
  rw [toC_mem_convexHull_iff] at h1
  exact convexHull_min h.core_subset_convexHull_diamPoints (convex_convexHull ℝ _) h1

/- ### Step 1: one face (`WALLS2:Z4(a)` and `Z3(b)`) -/

theorem mainFace_spec {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (hΩ : (omegaStar A).Nonempty) :
    mainFace A ∈ coreFaces A ∧ ∀ x ∈ convexHull ℝ (omegaStar A), Erdos99.toC x ∈ mainFace A := by
  have hm := h.1
  have hex : ∃ F ∈ coreFaces A, ∀ x ∈ convexHull ℝ (omegaStar A), Erdos99.toC x ∈ F :=
    (h.isNormalForm.hull_form_of_le hm.1.sep hm.2.1 _ le_rfl).2 hΩ
  unfold mainFace
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- `|R| + |C| = n` for an optimal `n`-set. -/
theorem card_rattlers_add_core {n : ℕ} {A : Finset ℝ²} (h : IsOptimal n A) :
    (rattlers A).card + (core A).card = n := by
  have h1 := Finset.card_sdiff_add_card_eq_card (core_subset A)
  rw [h.1] at h1
  exact h1

/-- The points of `R` drawn in `F` and the others make up `R`. -/
theorem card_split (R : Finset ℝ²) (F : Set ℂ) :
    (R.filter (fun x => Erdos99.toC x ∈ F)).card + (R.filter (fun x => Erdos99.toC x ∉ F)).card =
      R.card := by
  convert Finset.card_filter_add_card_filter_not (s := R) (fun x => Erdos99.toC x ∈ F)

/-- **sk48 step 1.** If `N_thin < n - |C|`, then `Ω_{ρ*} ≠ ∅`, the main face holds `conv(Ω_{ρ*})`,
and fewer than `N_thin` rattlers lie outside it. -/
theorem one_face (hZ4 : Z4aCount) {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (hbig : nThinBound A < (n : ℝ) - ((core A).card : ℝ)) :
    (omegaStar A).Nonempty ∧ mainFace A ∈ coreFaces A ∧
      (∀ x ∈ convexHull ℝ (omegaStar A), Erdos99.toC x ∈ mainFace A) ∧
      (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ) < nThinBound A := by
  have hZ : Z4aAt A := hZ4 n A h
  unfold Z4aAt at hZ
  have hR := card_rattlers_add_core h.1.1
  have hR' : ((rattlers A).card : ℝ) = (n : ℝ) - ((core A).card : ℝ) := by
    have h1 : (((rattlers A).card + (core A).card : ℕ) : ℝ) = (n : ℝ) := by rw [hR]
    push_cast at h1
    linarith
  have hΩ : (omegaStar A).Nonempty := by
    by_contra hne
    have hall : (rattlers A).filter (fun x => x ∉ omegaStar A) = rattlers A :=
      Finset.filter_true_of_mem (fun x _ hx => hne ⟨x, hx⟩)
    rw [hall, hR'] at hZ
    linarith
  have hspec := mainFace_spec h hΩ
  refine ⟨hΩ, hspec.1, hspec.2, ?_⟩
  have hsub : (rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A) ⊆
      (rattlers A).filter (fun x => x ∉ omegaStar A) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun hxΩ => hx.2 (hspec.2 x (subset_convexHull ℝ _ hxΩ))⟩
  have h1 : (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ) ≤
      (((rattlers A).filter (fun x => x ∉ omegaStar A)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/- ### The arithmetic -/

/-- `D ≤ √(2√3 n/π) + 2/√3` gives `(π/4)D² - (π/√3)D ≤ (√3/2)n`. -/
theorem quarter_pi_bound {n D : ℝ} (hn : 0 ≤ n) (hD : 0 ≤ D)
    (h : D ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) + 2 / Real.sqrt 3) :
    Real.pi / 4 * D ^ 2 - Real.pi / Real.sqrt 3 * D ≤ Real.sqrt 3 / 2 * n := by
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hσ0 : Real.sqrt 3 ≠ 0 := hσ.ne'
  have hπ := Real.pi_pos
  have hπ0 : Real.pi ≠ 0 := hπ.ne'
  have hR0 : 0 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := Real.sqrt_nonneg _
  have hR2 : Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) ^ 2 = 2 * Real.sqrt 3 * n / Real.pi :=
    Real.sq_sqrt (by positivity)
  have hb0 : 0 < 2 / Real.sqrt 3 := by positivity
  have key : D ^ 2 - 2 * (2 / Real.sqrt 3) * D ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) ^ 2 := by
    rcases le_or_gt (2 / Real.sqrt 3) D with h1 | h1
    · have h2 : D - 2 / Real.sqrt 3 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by linarith
      have h3 : 0 ≤ D - 2 / Real.sqrt 3 := by linarith
      nlinarith [mul_le_mul h2 h2 h3 hR0]
    · nlinarith [mul_nonneg hD (show (0 : ℝ) ≤ 2 * (2 / Real.sqrt 3) - D by linarith),
        sq_nonneg (Real.sqrt (2 * Real.sqrt 3 * n / Real.pi))]
  have e1 : Real.pi / 4 * (2 * Real.sqrt 3 * n / Real.pi) = Real.sqrt 3 / 2 * n := by
    field_simp
    ring
  have e2 : Real.pi / Real.sqrt 3 * D = Real.pi / 4 * (2 * (2 / Real.sqrt 3) * D) := by
    field_simp
    ring
  rw [hR2] at key
  have h4 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ Real.pi / 4)
  rw [e2]
  linarith

/-- `D ≤ √(2√3 n/π) + 2/√3` and `n ≥ 1` give `D² ≤ 5n`. -/
theorem diam_sq_le_five {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D)
    (h : D ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) + 2 / Real.sqrt 3) : D ^ 2 ≤ 5 * n := by
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hσ2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσle : Real.sqrt 3 ≤ 7 / 4 := by nlinarith
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hR0 : 0 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := Real.sqrt_nonneg _
  have hR2 : Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) ^ 2 = 2 * Real.sqrt 3 * n / Real.pi :=
    Real.sq_sqrt (by positivity)
  have hRn : 2 * Real.sqrt 3 * n / Real.pi ≤ 7 / 6 * n := by
    rw [div_le_iff₀ hπ]
    nlinarith [mul_nonneg (sub_nonneg.2 hσle) (by linarith : (0 : ℝ) ≤ n),
      mul_nonneg (sub_nonneg.2 hπ3.le) (by linarith : (0 : ℝ) ≤ n)]
  have hb2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, hσ2]
    norm_num
  have hb0 : 0 < 2 / Real.sqrt 3 := by positivity
  have h1 : D ^ 2 ≤ (Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) + 2 / Real.sqrt 3) ^ 2 :=
    pow_le_pow_left₀ hD h 2
  nlinarith [sq_nonneg (Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) - 2 / Real.sqrt 3)]

/-- A 1-separated set of diameter `D ≥ 1` has at most `9D²` points (Stewart's density bound). -/
theorem card_le_nine_diam_sq (A : Finset ℝ²) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD : 1 ≤ Metric.diam (A : Set ℝ²)) : (A.card : ℝ) ≤ 9 * Metric.diam (A : Set ℝ²) ^ 2 := by
  have h := E99.DensityBound.card_le_density_mul_sq A hsep
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hσ2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσge : 17 / 10 ≤ Real.sqrt 3 := by nlinarith
  have hπ := Real.pi_lt_d2
  have hk : Real.pi / (2 * Real.sqrt 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 : 0 ≤ (Metric.diam (A : Set ℝ²) + 2) ^ 2 := sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_right hk h2
  nlinarith

/-- `X² ≤ Y²` and `Y ≥ 0` give `X ≤ Y`. -/
theorem le_of_sq_le_sq' {X Y : ℝ} (hY : 0 ≤ Y) (h : X ^ 2 ≤ Y ^ 2) : X ≤ Y := by
  nlinarith

/-- **The arithmetic of the rates.** With `s = |C|/n`, `u = 1/√n`, `D² ≤ 5n` and `n ≤ 9D²`. -/
theorem caseH_numeric {n D c s u : ℝ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcs : c = s * n) (hu0 : 0 ≤ u) (hun : u ^ 2 * n = 1) (hD5 : D ^ 2 ≤ 5 * n)
    (hn9 : n ≤ 9 * D ^ 2) :
    150 * D * Real.sqrt c + 30 * c + 44 * D + 17 * Real.sqrt c + 3 ≤
        n * (467 * Real.sqrt s + 30 * s + 135 * u) ∧
      1 ≤ 3 * u * D ∧ Real.sqrt c ≤ 3 * Real.sqrt s * D ∧
      83 * D * Real.sqrt c + 18 * c + 27 * D + 10 * Real.sqrt c + 2 ≤
        D ^ 2 * (279 * Real.sqrt s + 162 * s + 87 * u) := by
  have hr0 := Real.sqrt_nonneg c
  have hr2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0
  have hq0 := Real.sqrt_nonneg s
  have hq2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have i1 : D * Real.sqrt c ≤ 3 * Real.sqrt s * n := by
    apply le_of_sq_le_sq' (by positivity)
    have e1 : (D * Real.sqrt c) ^ 2 = D ^ 2 * c := by rw [mul_pow, hr2]
    have e2 : (3 * Real.sqrt s * n) ^ 2 = 9 * s * n ^ 2 := by
      rw [mul_pow, mul_pow, hq2]
      ring
    rw [e1, e2, hcs]
    nlinarith [mul_le_mul_of_nonneg_right hD5 (mul_nonneg hs0 hn0), mul_nonneg hs0 (sq_nonneg n)]
  have i2 : D ≤ 3 * n * u := by
    apply le_of_sq_le_sq' (by positivity)
    have e1 : (3 * n * u) ^ 2 = 9 * n * (u ^ 2 * n) := by ring
    rw [e1, hun]
    nlinarith
  have i3 : Real.sqrt c ≤ Real.sqrt s * n := by
    apply le_of_sq_le_sq' (by positivity)
    rw [hr2, mul_pow, hq2, hcs]
    nlinarith [mul_le_mul_of_nonneg_left (show n ≤ n ^ 2 by nlinarith) hs0]
  have i4 : 1 ≤ n * u := by
    have h0 : 0 ≤ n * u := by positivity
    have h5 : (n * u) ^ 2 = n := by
      rw [show (n * u) ^ 2 = n * (u ^ 2 * n) by ring, hun, mul_one]
    nlinarith
  have ib : 1 ≤ 3 * u * D := by
    have h0 : 0 ≤ 3 * u * D := by positivity
    have h1 : 1 ≤ (3 * u * D) ^ 2 := by
      have e1 : (3 * u * D) ^ 2 = 9 * u ^ 2 * D ^ 2 := by ring
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left hn9 (sq_nonneg u)]
    nlinarith
  have ic : Real.sqrt c ≤ 3 * Real.sqrt s * D := by
    apply le_of_sq_le_sq' (by positivity)
    rw [hr2, show (3 * Real.sqrt s * D) ^ 2 = 9 * Real.sqrt s ^ 2 * D ^ 2 by ring, hq2, hcs]
    nlinarith [mul_le_mul_of_nonneg_left hn9 hs0]
  refine ⟨?_, ib, ic, ?_⟩
  · nlinarith
  · have d1 : D * Real.sqrt c ≤ 3 * Real.sqrt s * D ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ic hD0]
    have d2 : c ≤ 9 * s * D ^ 2 := by
      rw [hcs]
      nlinarith [mul_le_mul_of_nonneg_left hn9 hs0]
    have d3 : D ≤ 3 * u * D ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ib hD0]
    have d4 : Real.sqrt c ≤ 3 * Real.sqrt s * D ^ 2 := by
      have h1 : 3 * Real.sqrt s * D ≤ 3 * Real.sqrt s * D ^ 2 := by
        have h2 : D ≤ D ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt s)]
      linarith
    have d5 : 1 ≤ 3 * u * D ^ 2 := by
      have h2 : D ≤ D ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * u)]
    nlinarith

/-- **The isoperimetric step.** `area ≥ (π/4 - e)D²` and `4π·area ≤ k²` give `k ≥ (π - 4e)D`. -/
theorem isoperimetric_step {p e D a q : ℝ} (hp : 0 < p) (he : 0 ≤ e) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (ha : (p / 4 - e) * D ^ 2 ≤ a) (hiso : 4 * p * a ≤ q ^ 2) : (p - 4 * e) * D ≤ q := by
  by_cases h : (p - 4 * e) * D ≤ 0
  · linarith
  · rw [not_le] at h
    have h1 : 0 < p - 4 * e := by
      by_contra h2
      rw [not_lt] at h2
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(p - 4 * e) by linarith) hD]
    have h3 : (p - 4 * e) ^ 2 ≤ p ^ 2 - 4 * p * e := by nlinarith [mul_nonneg he h1.le]
    have h4 : (p - 4 * e) ^ 2 * D ^ 2 ≤ (p ^ 2 - 4 * p * e) * D ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg D)
    have h5 : (p ^ 2 - 4 * p * e) * D ^ 2 = 4 * p * ((p / 4 - e) * D ^ 2) := by ring
    have h6 : 4 * p * ((p / 4 - e) * D ^ 2) ≤ 4 * p * a := mul_le_mul_of_nonneg_left ha (by linarith)
    have h7 : ((p - 4 * e) * D) ^ 2 ≤ q ^ 2 := by
      have e1 : ((p - 4 * e) * D) ^ 2 = (p - 4 * e) ^ 2 * D ^ 2 := by ring
      rw [e1]
      linarith
    exact le_of_sq_le_sq' hq h7

/- ### Steps 3 to 5, explicit -/

/-- **sk48 steps 3 to 5, explicit.** For a lex-minimal optimum with `Ω_{ρ*} ≠ ∅` whose main face
is bounded: the area of the main face from the rattlers it holds and `P:Theorem 11`; its corner
polygon `P` with unit sides, `4π·area ≤ |P|²` and `|P| ≤ per(conv A) ≤ πD`; every core point at
depth `≤ ρ₀ < 2√|C|` in `conv T` (`WALLS2:Z5′`, the main face qualifying); `Z5` (ii)'s rim. -/
theorem caseH_bounds (hZ5 : Z5Rim) (hP11 : DiamUpper) (hRF : RattlersPerFace)
    (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hΩ : (omegaStar A).Nonempty)
    (hb : Bornology.IsBounded (mainFace A)) :
    Real.sqrt 3 / 2 * ((n : ℝ) - ((core A).card : ℝ) -
        (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ)) ≤
      cArea (mainFace A) ∧
    Real.pi / 4 * Metric.diam (A : Set ℝ²) ^ 2 -
        Real.pi / Real.sqrt 3 * Metric.diam (A : Set ℝ²) ≤ Real.sqrt 3 / 2 * (n : ℝ) ∧
    (∃ P : Finset ℂ, IsFacePolygon A (mainFace A) P ∧ (∀ e ∈ Erdos99.cSides P, sym2Len e = 1) ∧
      4 * Real.pi * cArea (mainFace A) ≤ (P.card : ℝ) ^ 2 ∧
      (P.card : ℝ) ≤ polyPerimeter (Erdos99.cVerts A) ∧
      polyPerimeter (Erdos99.cVerts A) ≤ Real.pi * Metric.diam (A : Set ℝ²)) ∧
    (∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) ≤
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)) ∧
    Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) ∧
    (∃ d : ℝ, d ^ 2 < z5Bound A ∧
      ∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (A : Set ℝ²))) ≤ d) := by
  have hm := h.1
  have hopt := hm.1
  have hsep := hopt.sep
  have htf := hm.2.1
  have hNF := h.isNormalForm
  obtain ⟨hF, hFΩ⟩ := mainFace_spec h hΩ
  have hz5 : Z5At A := hZ5 n A h
  have hz5' := hz5 hΩ
  set F := mainFace A with hF_def
  -- (H2): the rattlers in the main face and `P:Theorem 11`
  have hR := card_rattlers_add_core hopt
  have hsplit := card_split (rattlers A) F
  have hRFk : RattlersPerFaceAt A := hRF n A h
  have hRF1 := hRFk F hF hb
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hH2a : Real.sqrt 3 / 2 * ((n : ℝ) - ((core A).card : ℝ) -
      (((rattlers A).filter (fun x => Erdos99.toC x ∉ F)).card : ℝ)) ≤ cArea F := by
    have e1 : Real.sqrt 3 / 2 * (2 / Real.sqrt 3 * cArea F) = cArea F := by
      field_simp
    have e2 := mul_le_mul_of_nonneg_left hRF1 (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)
    have e3 : (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) +
        (((rattlers A).filter (fun x => Erdos99.toC x ∉ F)).card : ℝ) +
        ((core A).card : ℝ) = (n : ℝ) := by
      have e4 : ((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card +
          ((rattlers A).filter (fun x => Erdos99.toC x ∉ F)).card + (core A).card = n := by
        omega
      exact_mod_cast e4
    have e5 : (n : ℝ) - ((core A).card : ℝ) -
        (((rattlers A).filter (fun x => Erdos99.toC x ∉ F)).card : ℝ) =
        (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) := by linarith
    rw [e5]
    linarith
  have hP11k : DiamUpperAt A := hP11 n A hopt
  unfold DiamUpperAt at hP11k
  rw [hopt.1] at hP11k
  have hH2b := quarter_pi_bound (Nat.cast_nonneg n) Metric.diam_nonneg hP11k
  -- (H3): the corner polygon
  obtain ⟨P, hP⟩ := hNF.exists_facePolygon hsep hF hb
  have hint := hP.nonempty_interior hF
  have hper : polyPerimeter P = (P.card : ℝ) := hP.polyPerimeter_eq hF
  have hiso := hIso P hint
  rw [hper, ← hP.2.2.1] at hiso
  have hPA : (P : Set ℂ) ⊆ convexHull ℝ (Erdos99.cVerts A : Set ℂ) := by
    intro w hw
    apply subset_convexHull
    have h1 := hP.1 (Finset.mem_coe.1 hw)
    exact Finset.mem_coe.2 (Finset.image_subset_image (core_subset A) h1)
  have hmono := hMono P (Erdos99.cVerts A) hint hPA
  rw [hper] at hmono
  have hint' : (interior (convexHull ℝ (Erdos99.cVerts A : Set ℂ))).Nonempty :=
    hint.mono (interior_mono (convexHull_min hPA (convex_convexHull ℝ _)))
  have hbar := hBar (Erdos99.cVerts A) hint'
  rw [diam_cVerts] at hbar
  -- (H4): the main face qualifies for `WALLS2:Z5′`
  have hC3 : 3 ≤ (core A).card := by
    have h3 := hP.three_le_card hsep htf hF hb
    have h4 := Finset.card_le_card hP.cornersR_subset_core
    omega
  have hρ0 := rho0_lt hsep htf hC3
  obtain ⟨z, hz⟩ := hΩ
  have hz' : z ∈ freeCentres A (2 * Real.sqrt ((core A).card : ℝ)) := hz
  rw [mem_freeCentres] at hz'
  have hc0 : (0 : ℝ) < ((core A).card : ℝ) := by
    have h1 : 0 < (core A).card := by omega
    exact_mod_cast h1
  have hρpos : 0 < 2 * Real.sqrt ((core A).card : ℝ) := mul_pos two_pos (Real.sqrt_pos.2 hc0)
  have hzF : Erdos99.toC z ∈ F := hFΩ z (subset_convexHull ℝ _ hz)
  have hball : ∀ w ∈ Metric.ball z (2 * Real.sqrt ((core A).card : ℝ)), Erdos99.toC w ∈ F :=
    subset_coreFace hF (convex_ball z _).isPreconnected hz'.2 (Metric.mem_ball_self hρpos) hzF
  have hlen4 := hP.four_mul_le_card hsep htf hF hb hρpos hball
  have hzQ : z ∈ convexHull ℝ (diamPoints A : Set ℝ²) :=
    h.mem_convexHull_diamPoints_of_mem_face hF hb hzF
  have hAne : A.Nonempty := Finset.Nonempty.mono (core_subset A) (core_nonempty A hopt.2.1)
  have hfne : (frontier (convexHull ℝ (diamPoints A : Set ℝ²))).Nonempty := by
    obtain ⟨t, ht⟩ := diamPoints_nonempty hAne
    exact ⟨t, diamPoints_subset_frontier A (Finset.mem_coe.2 ht)⟩
  have hdepth : 2 * Real.sqrt ((core A).card : ℝ) ≤
      Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) :=
    le_infDist_frontier_of_ball_subset hfne
      (fun w hw => h.mem_convexHull_diamPoints_of_mem_face hF hb (hball w hw))
  have hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      (faceLen (core A) F : ℝ) := by
    have hfl : faceLen (core A) F = P.card := hP.card_bdryEdges hF
    rw [hfl]
    have hsq := Real.sqrt_nonneg ((core A).card : ℝ)
    linarith
  obtain ⟨-, hrim, hρ⟩ := h.rim_width hF hb hlen hzQ hzF (lt_of_lt_of_le hρ0 hdepth)
  exact ⟨hH2a, hH2b, ⟨P, hP, hP.sym2Len_eq_one, hiso, hmono, hbar⟩, hrim, hρ, hz5'⟩

/- ### The outer face is ruled out (`KCOUNT:§K5` at `δ₀ = 1/9920000`, `ε₀ = 1/40`) -/

theorem rpow_third_fortieth : ((155 : ℝ) * (1 / 9920000)) ^ ((1 : ℝ) / 3) = 1 / 40 := by
  have h1 : (155 : ℝ) * (1 / 9920000) = (1 / 40) ^ (3 : ℕ) := by norm_num
  have h2 : ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [h1, h2]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem k5Bound_fortieth_le : k5Bound (1 / 40) ≤ 23 / 100 := by
  unfold k5Bound
  rw [Real.tan_arcsin]
  have h1 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - (1 / 40) ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h2 : (1 / 40 : ℝ) / Real.sqrt (1 - (1 / 40) ^ 2) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

/- ### The rates -/

/-- `g₁(s, u) = 467√s + 30s + 135u`: `N_thin ≤ n·g₁`. -/
noncomputable def rateG1 (s u : ℝ) : ℝ := 467 * Real.sqrt s + 30 * s + 135 * u

/-- `e₂(s, u) = 6u + 9(s + g₁)`: the area deficit rate of (H2). -/
noncomputable def rateE2 (s u : ℝ) : ℝ := 6 * u + 9 * (s + rateG1 s u)

/-- `X(s, u) = 279√s + 162s + 87u`: `z5Bound ≤ D²·X`. -/
noncomputable def rateX (s u : ℝ) : ℝ := 279 * Real.sqrt s + 162 * s + 87 * u

/-- `η(s, u) = g₁ + 4e₂ + 6√s + √X`, the one sequence of case (H). -/
noncomputable def rateEta (s u : ℝ) : ℝ :=
  rateG1 s u + 4 * rateE2 s u + 6 * Real.sqrt s + Real.sqrt (rateX s u)

theorem rate_facts {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    0 ≤ rateG1 s u ∧ 0 ≤ rateE2 s u ∧ 0 ≤ rateX s u ∧ rateG1 s u ≤ rateEta s u ∧
      4 * rateE2 s u ≤ rateEta s u ∧ 6 * Real.sqrt s ≤ rateEta s u ∧
      Real.sqrt (rateX s u) ≤ rateEta s u := by
  have hq := Real.sqrt_nonneg s
  have hg : 0 ≤ rateG1 s u := by
    unfold rateG1
    linarith
  have he : 0 ≤ rateE2 s u := by
    unfold rateE2
    linarith
  have hX : 0 ≤ rateX s u := by
    unfold rateX
    linarith
  have hXs := Real.sqrt_nonneg (rateX s u)
  refine ⟨hg, he, hX, ?_, ?_, ?_, ?_⟩ <;> unfold rateEta <;> linarith

theorem tendsto_rateG1 {s u : ℕ → ℝ} (hs : Filter.Tendsto s Filter.atTop (nhds 0))
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => rateG1 (s k) (u k)) Filter.atTop (nhds 0) := by
  have hq : Filter.Tendsto (fun k => Real.sqrt (s k)) Filter.atTop (nhds 0) := by
    have h1 := hs.sqrt
    rw [Real.sqrt_zero] at h1
    exact h1
  have h1 := ((hq.const_mul 467).add (hs.const_mul 30)).add (hu.const_mul 135)
  simp only [mul_zero, add_zero] at h1
  exact h1

theorem tendsto_rateEta {s u : ℕ → ℝ} (hs : Filter.Tendsto s Filter.atTop (nhds 0))
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => rateEta (s k) (u k)) Filter.atTop (nhds 0) := by
  have hq : Filter.Tendsto (fun k => Real.sqrt (s k)) Filter.atTop (nhds 0) := by
    have h1 := hs.sqrt
    rw [Real.sqrt_zero] at h1
    exact h1
  have hg := tendsto_rateG1 hs hu
  have he : Filter.Tendsto (fun k => rateE2 (s k) (u k)) Filter.atTop (nhds 0) := by
    have h1 := (hu.const_mul 6).add ((hs.add hg).const_mul 9)
    simp only [mul_zero, add_zero] at h1
    exact h1
  have hX : Filter.Tendsto (fun k => Real.sqrt (rateX (s k) (u k))) Filter.atTop (nhds 0) := by
    have h1 := (((hq.const_mul 279).add (hs.const_mul 162)).add (hu.const_mul 87)).sqrt
    simp only [mul_zero, add_zero, Real.sqrt_zero] at h1
    exact h1
  have h1 := ((hg.add (he.const_mul 4)).add (hq.const_mul 6)).add hX
  simp only [mul_zero, add_zero] at h1
  exact h1

/- ### `KCOUNT:K0.1` as a composition -/

/-- The constants: `√3 > 0`, `√3/2 ≤ 1`, `π/√3 ≤ 2`. -/
theorem sqrt3_consts : 0 < Real.sqrt 3 ∧ Real.sqrt 3 / 2 ≤ 1 ∧ Real.pi / Real.sqrt 3 ≤ 2 := by
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hσ2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσge : 17 / 10 ≤ Real.sqrt 3 := by nlinarith
  have hσle : Real.sqrt 3 ≤ 2 := by nlinarith
  refine ⟨hσ, by linarith, ?_⟩
  rw [div_le_iff₀ hσ]
  linarith [Real.pi_lt_d2]

/-- **The arithmetic of steps 3 to 5.** From the explicit bounds of `one_face`, `caseH_numeric` and
`caseH_bounds` to the clauses of case (H) with `η = rateEta s u`. -/
theorem caseH_arith {n D c m a k per r d s u nth z5 : ℝ}
    (hn : 0 < n) (hD0 : 0 ≤ D) (hc : c = s * n) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u) (hk0 : 0 ≤ k)
    (hm0 : 0 ≤ m) (hm : m < nth) (hN : nth ≤ n * rateG1 s u) (hib : 1 ≤ 3 * u * D)
    (hic : Real.sqrt c ≤ 3 * Real.sqrt s * D) (hn9 : n ≤ 9 * D ^ 2) (hz5 : z5 ≤ D ^ 2 * rateX s u)
    (hH2a : Real.sqrt 3 / 2 * (n - c - m) ≤ a)
    (hH2b : Real.pi / 4 * D ^ 2 - Real.pi / Real.sqrt 3 * D ≤ Real.sqrt 3 / 2 * n)
    (hiso : 4 * Real.pi * a ≤ k ^ 2) (hbar : per ≤ Real.pi * D)
    (hr : r < 2 * Real.sqrt c) (hd : d ^ 2 < z5) :
    m ≤ rateEta s u * n ∧ (Real.pi / 4 - rateEta s u) * D ^ 2 ≤ a ∧
      2 * Real.sqrt (Real.pi * a) ≤ k ∧ (Real.pi - rateEta s u) * D ≤ k ∧
      per ≤ k + rateEta s u * D ∧ r ≤ rateEta s u * D ∧ d ≤ rateEta s u * D := by
  obtain ⟨hσ, hσ1, hπσ⟩ := sqrt3_consts
  obtain ⟨hg0, he0, hX0, hgη, heη, hqη, hXη⟩ := rate_facts hs0 hu0
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg hs0 hn.le
  have hπ := Real.pi_pos
  have p1 : Real.sqrt 3 / 2 * (c + m) ≤ c + m := mul_le_of_le_one_left (by linarith) hσ1
  have p2 : Real.pi / Real.sqrt 3 * D ≤ 2 * D := mul_le_mul_of_nonneg_right hπσ hD0
  have p3 : D * 1 ≤ D * (3 * u * D) := mul_le_mul_of_nonneg_left hib hD0
  have p4 : n * (s + rateG1 s u) ≤ 9 * D ^ 2 * (s + rateG1 s u) :=
    mul_le_mul_of_nonneg_right hn9 (by linarith)
  have he : rateE2 s u = 6 * u + 9 * (s + rateG1 s u) := rfl
  have hAe : (Real.pi / 4 - rateE2 s u) * D ^ 2 ≤ a := by
    rw [he]
    linarith
  have h1 : rateE2 s u ≤ rateEta s u := by linarith
  have hk := isoperimetric_step hπ he0 hD0 hk0 hAe hiso
  have q1 : n * rateG1 s u ≤ n * rateEta s u := mul_le_mul_of_nonneg_left hgη hn.le
  have q2 : rateE2 s u * D ^ 2 ≤ rateEta s u * D ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg D)
  have q3 : 4 * rateE2 s u * D ≤ rateEta s u * D := mul_le_mul_of_nonneg_right heη hD0
  have q4 : 6 * Real.sqrt s * D ≤ rateEta s u * D := mul_le_mul_of_nonneg_right hqη hD0
  have q5 : Real.sqrt (rateX s u) * D ≤ rateEta s u * D := mul_le_mul_of_nonneg_right hXη hD0
  have hsq : Real.sqrt (Real.pi * a) ≤ k / 2 := by
    calc Real.sqrt (Real.pi * a) ≤ Real.sqrt ((k / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = k / 2 := Real.sqrt_sq (by linarith)
  have hdX : d ≤ Real.sqrt (rateX s u) * D := by
    apply le_of_sq_le_sq' (mul_nonneg (Real.sqrt_nonneg _) hD0)
    have e1 : (Real.sqrt (rateX s u) * D) ^ 2 = D ^ 2 * rateX s u := by
      rw [mul_pow, Real.sq_sqrt hX0]
      ring
    rw [e1]
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Case (H) at one set** (sk48's steps 1 to 5 for one `k`): a lex-minimal optimum with
`s = |C|/n`, `u = 1/√n`, `s + g₁(s, u) < 1/4`, and at most `0.48 n` rattlers in each unbounded face
satisfies every clause of case (H) with the main face and `η = rateEta s u`. -/
theorem caseH_at (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hP11 : DiamUpper) (hRF : RattlersPerFace)
    (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 1 ≤ n) {s u : ℝ}
    (hs0 : 0 ≤ s) (hu0 : 0 ≤ u) (hcs : ((core A).card : ℝ) = s * (n : ℝ))
    (hun : u ^ 2 * (n : ℝ) = 1) (hsmall : s + rateG1 s u < 1 / 4)
    (hout : ∀ F ∈ coreFaces A, ¬ Bornology.IsBounded F →
      (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤ 48 / 100 * (n : ℝ)) :
    mainFace A ∈ coreFaces A ∧ Bornology.IsBounded (mainFace A) ∧
      (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ) ≤
        rateEta s u * (A.card : ℝ) ∧
      (Real.pi / 4 - rateEta s u) * Metric.diam (A : Set ℝ²) ^ 2 ≤ cArea (mainFace A) ∧
      (∃ P : Finset ℂ, IsFacePolygon A (mainFace A) P ∧ (∀ e ∈ Erdos99.cSides P, sym2Len e = 1) ∧
        2 * Real.sqrt (Real.pi * cArea (mainFace A)) ≤ (P.card : ℝ) ∧
        (Real.pi - rateEta s u) * Metric.diam (A : Set ℝ²) ≤ (P.card : ℝ) ∧
        (P.card : ℝ) ≤ polyPerimeter (Erdos99.cVerts A) ∧
        polyPerimeter (Erdos99.cVerts A) ≤ (P.card : ℝ) + rateEta s u * Metric.diam (A : Set ℝ²)) ∧
      (∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set ℝ²))) ≤
        rateEta s u * Metric.diam (A : Set ℝ²)) ∧
      (∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (A : Set ℝ²))) ≤
        rateEta s u * Metric.diam (A : Set ℝ²)) := by
  have hm := h.1
  have hopt := hm.1
  have hsep := hopt.sep
  have hcard : A.card = n := hopt.1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hD1 : 1 ≤ Metric.diam (A : Set ℝ²) := one_le_diam A hopt.2.1
  have hD0 : 0 ≤ Metric.diam (A : Set ℝ²) := by linarith
  have hc0 : (0 : ℝ) ≤ ((core A).card : ℝ) := Nat.cast_nonneg _
  have hP11k : DiamUpperAt A := hP11 n A hopt
  unfold DiamUpperAt at hP11k
  rw [hcard] at hP11k
  have hD5 := diam_sq_le_five hn1 hD0 hP11k
  have hn9 : (n : ℝ) ≤ 9 * Metric.diam (A : Set ℝ²) ^ 2 := by
    have h5 := card_le_nine_diam_sq A hsep hD1
    rw [hcard] at h5
    exact h5
  obtain ⟨hN, hib, hic, hz5⟩ := caseH_numeric hn1 hD1 hc0 hs0 hcs hu0 hun hD5 hn9
  have hN' : nThinBound A ≤ (n : ℝ) * rateG1 s u := hN
  have hz5' : z5Bound A ≤ Metric.diam (A : Set ℝ²) ^ 2 * rateX s u := hz5
  have h5 : (n : ℝ) * (s + rateG1 s u) < (n : ℝ) * (1 / 4) := mul_lt_mul_of_pos_left hsmall hnpos
  have hbig : nThinBound A < (n : ℝ) - ((core A).card : ℝ) := by linarith
  obtain ⟨hΩ, hFmem, -, hcount⟩ := one_face hZ4 h hbig
  have hsplit := card_split (rattlers A) (mainFace A)
  have hR := card_rattlers_add_core hopt
  have e3 : (((rattlers A).filter (fun x => Erdos99.toC x ∈ mainFace A)).card : ℝ) +
      (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ) +
      ((core A).card : ℝ) = (n : ℝ) := by
    have e4 : ((rattlers A).filter (fun x => Erdos99.toC x ∈ mainFace A)).card +
        ((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card + (core A).card = n := by
      omega
    exact_mod_cast e4
  have hb : Bornology.IsBounded (mainFace A) := by
    by_contra hnb
    have hK := hout (mainFace A) hFmem hnb
    linarith
  obtain ⟨hH2a, hH2b, ⟨P, hP, hunit, hiso, hmono, hbar⟩, hrim, hρ, ⟨d, hd, hdv⟩⟩ :=
    caseH_bounds hZ5 hP11 hRF hIso hBar hMono h hΩ hb
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := caseH_arith hnpos hD0 hcs hs0 hu0 (Nat.cast_nonneg P.card)
    (Nat.cast_nonneg _) hcount hN' hib hic hn9 hz5' hH2a hH2b hiso hbar hρ hd
  refine ⟨hFmem, hb, ?_, c2, ⟨P, hP, hunit, c3, c4, hmono, c5⟩, fun v hv => (hrim v hv).trans c6,
    fun v hv => (hdv v hv).trans c7⟩
  rw [hcard]
  exact c1

/-- **`KCOUNT:K0.1` as a composition.** Under the eight named hypotheses, every sequence of
lex-minimal optima `A k` of sizes `ν k → ∞` with `|C(A k)|/ν k → 0` is in case (H). -/
theorem isCaseH_of_lexMin_seq (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer) (hP11 : DiamUpper)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    {ν : ℕ → ℕ} {A : ℕ → Finset ℝ²} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℝ, ∀ k, s k = ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ) :=
    ⟨_, fun k => rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ → ℝ, ∀ k, u k = Real.sqrt (((ν k : ℕ) : ℝ)⁻¹) :=
    ⟨_, fun k => rfl⟩
  have hs : Filter.Tendsto s Filter.atTop (nhds 0) := by
    have e : s = fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ) := funext hs_def
    rw [e]
    exact hδ
  have hnR : Filter.Tendsto (fun k => ((ν k : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hν
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have e : u = fun k : ℕ => Real.sqrt (((ν k : ℕ) : ℝ)⁻¹) := funext hu_def
    rw [e]
    have h1 := (tendsto_inv_atTop_zero.comp hnR).sqrt
    rw [Real.sqrt_zero] at h1
    exact h1
  have hg := tendsto_rateG1 hs hu
  obtain ⟨N₀, hN₀⟩ := hK5 (1 / 9920000) (by norm_num) (by norm_num) (1 / 4) (by norm_num)
  rw [rpow_third_fortieth] at hN₀
  have hk5 := k5Bound_fortieth_le
  have ev1 : ∀ᶠ k in Filter.atTop, N₀ ≤ ν k := hν.eventually (Filter.eventually_ge_atTop N₀)
  have ev2 : ∀ᶠ k in Filter.atTop, 1 ≤ ν k := hν.eventually (Filter.eventually_ge_atTop 1)
  have ev3 : ∀ᶠ k in Filter.atTop, s k < 1 / 9920000 :=
    (tendsto_order.1 hs).2 (1 / 9920000) (by norm_num)
  have ev4 : ∀ᶠ k in Filter.atTop, s k + rateG1 (s k) (u k) < 1 / 4 := by
    have h1 := hs.add hg
    rw [add_zero] at h1
    exact (tendsto_order.1 h1).2 (1 / 4) (by norm_num)
  refine ⟨fun k => mainFace (A k), fun k => rateEta (s k) (u k), tendsto_rateEta hs hu, ?_⟩
  filter_upwards [ev1, ev2, ev3, ev4] with k h1 h2 h3 h4
  have hn0 : (0 : ℝ) ≤ ((ν k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnpos : (0 : ℝ) < ((ν k : ℕ) : ℝ) := by
    have h5 : (1 : ℝ) ≤ ((ν k : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hs0 : 0 ≤ s k := by
    rw [hs_def]
    exact div_nonneg (Nat.cast_nonneg _) hn0
  have hcs : ((core (A k)).card : ℝ) = s k * ((ν k : ℕ) : ℝ) := by
    rw [hs_def, div_mul_cancel₀ _ hnpos.ne']
  have hu0 : 0 ≤ u k := by
    rw [hu_def]
    exact Real.sqrt_nonneg _
  have hun : u k ^ 2 * ((ν k : ℕ) : ℝ) = 1 := by
    rw [hu_def, Real.sq_sqrt (inv_nonneg.2 hn0), inv_mul_cancel₀ hnpos.ne']
  have hout : ∀ F ∈ coreFaces (A k), ¬ Bornology.IsBounded F →
      (((rattlers (A k)).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤
        48 / 100 * ((ν k : ℕ) : ℝ) := by
    intro F hF hnb
    have hcδ : ((core (A k)).card : ℝ) ≤ 1 / 9920000 * ((ν k : ℕ) : ℝ) := by
      rw [hcs]
      exact mul_le_mul_of_nonneg_right h3.le hn0
    have hK := hN₀ (ν k) h1 (A k) (hA k) hcδ F hF hnb
    have h5 := mul_le_mul_of_nonneg_right hk5 hn0
    linarith
  exact caseH_at hZ4 hZ5 hP11 hRF hIso hBar hMono (hA k) h2 hs0 hu0 hcs hun h4 hout

/-- **The G3oLex form.** Under the same hypotheses, if `G3oLex` fails then some sequence of
lex-minimal optima with sizes tending to infinity and core density tending to 0 is in case (H). -/
theorem caseH_of_not_G3oLex (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer) (hP11 : DiamUpper)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A := by
  unfold G3oLex at hG
  obtain ⟨ν, A, hν, hA, hδ⟩ := not_not.1 hG
  exact ⟨ν, A, hν, hA, hδ,
    isCaseH_of_lexMin_seq hZ4 hZ5 hK5 hP11 hRF hIso hBar hMono hν hA hδ⟩

end Erdos99Lean
