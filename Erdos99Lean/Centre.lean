module

public import Erdos99Lean.PocketApex
public import Erdos99Lean.MinWidth

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC3: the centre `o`, the radius `ρ`, `FAMILIES:S0` (b) and `BAYS:B3(d)`'s type B bound

Workspace file `data/erdos-99/lean/Erdos99Lean/Centre.lean` (Lean push LC3, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

`FAMILIES:S0`'s setting and (b) are the write-up's (`g3/FAMILIES.md` §F6, its paragraph `Setting.`, and S0's proof); the facts are
classical (Pál 1920, Barbier, Bonnesen, Eggleston ch. 7, Chakerian and Groemer 1983, as the row's note lists them;
1337isnot1337's FS.1 is an outside copy). The two-lines bound behind `BAYS:B3(d)`'s type B clause is the write-up's
(`g3/BAYS.md`, Theorem B3 (d)); the proofs here are ours. This file uses our earlier files only: LC2's `PalCompletion`
and `dirWidth` (`MinWidth.lean`), `IsLexMinimalOptimum.b3a` (`PocketTriangle.lean`), `IsLexMinimalOptimum.b3d` and
`det2_eq_zero_of_mem_segment` (`PocketApex.lean`), `cos_sin_of_det2` (`PocketSlice.lean`), `det2_eq`
(`PocketSides.lean`), never edited; and, through them, the Factory chain's `Erdos99.det2`, `Erdos99.dist_sq_coord`,
`E99.Skeleton.inner_eq_coord` (commit `6ac62e9`, Apache-2.0, vendored unchanged; none a trap declaration, T53).
Prior art found after this file compiled (the push's prior-art grep, `lean/lc3/prior_art.txt`): the vendored Factory
lemma `Erdos99.exists_circumcenter` (`vendor/factory/Reduction/Core02.lean`, line 2827) proves the existence of a
smallest enclosing disc of a compact non-empty set, with two contact points at an angle of at least π/2 at its centre.
`exists_encDisc` here proves the existence part again, independently (no code taken); it is not used here.

## Rows proposed (the registry holds the reviewed verdict)

* `FAMILIES:S0` (b): COVERS, given `PalCompletion` (`s0b`): for every non-empty finite set `A` (the row's class, any
  optimal `n`-set, is inside it; no minimality used), every diametral pair's midpoint is within `ρ` of `o`, and its
  line passes within `ρ` of `o`. The objects `K*`, `o`, `R*`, `ρ` are the setting's (below). S0 (a) is not here
  (pushes LC4 to LC6: the concentric incircle, `r* + R* = D`).
* `BAYS:B3(b)`, its first clause `dist(o, L^±) ≤ ρ`: COVERS, given `PalCompletion` (`IsLexMinimalOptimum.b3b_lines`).
  Its second clause (no pocket holds `B̄(o, λ)` with `λ > ρ`) is not here.
* `BAYS:B3(d)`, type B's bound: with LC2's `IsLexMinimalOptimum.b3d`, the row is complete given `PalCompletion`
  (`IsLexMinimalOptimum.b3d_typeB`): in type B (`w⁻ ≠ w⁺`) the apex `z` is interior to both segments and
  `|z − o| ≤ ρ/sin(ψ*/2)`, `ψ = π − θ⁻ − θ⁺`, `ψ* = min(ψ, π − ψ)`.

## Setting and words (the write-up's, `g3/FAMILIES.md` §F6)

The write-up, word for word: `A any optimal n-set (no minimality or normal form needed), D = D(n). Let K* ⊇ A be a
body of constant width D (Pál), o its centre (incircle and circumcircle of K* are concentric, r* + R* = D), and
ρ := ((R* − D/2)(R* + D/2))^{1/2}.`

* `encRadius K`: the radius of a smallest closed disc holding `K` (the infimum of the radii of the closed discs that
  hold `K`); `encCentre K`: a centre of such a disc (chosen; one exists for a compact non-empty `K`,
  `exists_encDisc`, and then it holds `K`, `encCentre_spec`). For a body of constant width this is its circumcircle.
* `palBody hPal A`: **the body `K*`**, a compact convex set of constant width `diam A` holding `A`, chosen by Pál's
  completion (`PalCompletion`, the named hypothesis `hPal`); `∅` for an empty `A`.
* `palCentre hPal A`: **the centre `o`** = `encCentre K*`, the circumcentre of `K*` (the write-up's `o`; that it is
  also the incentre is S0 (a)'s business and is not used: (b)'s proof needs only `A ⊆ K* ⊆ B̄(o, R*)`).
* `palRadius hPal A`: **`R*`** = `encRadius K*`, the circumradius of `K*`.
* `palRho hPal A`: **`ρ`** = `√((R* − D/2)(R* + D/2))`, `D = diam A` (Mathlib's `Real.sqrt`; the product is
  non-negative, `palRadius_ge`, so this is the write-up's square root).
* `psiStar ψ = min(ψ, π − ψ)`: the write-up's `ψ_i*` (`g3/BAYS.md`, Theorem B3).
* A line through `p` and `q` is Mathlib's `affineSpan ℝ {p, q}` in `s0b` and `b3b_lines`, and the set
  `{y : det2(q − p, y − p) = 0}` in `PocketApex.lean`'s `b3d` (the same set, `det2_eq_zero_of_mem_segment`).

Exists: the body `K*`: `PalCompletion` applied to `A` (non-empty), `palBody_spec`.
Exists: the centre `o` and radius `R*` of a smallest disc holding `K*`: `exists_encDisc` (`K*` compact and
non-empty), `encCentre_spec`; it is smallest: `encRadius_le`.
Exists: the apex `z` of type B: LC2's `b3d` (Hopf and Pannwitz), its type B clause.
Exists: the midpoint of a diametral pair: Mathlib's `midpoint ℝ t w`.

Named hypotheses (`lean/WORKING_RULES.md` rule 14): `PalCompletion` only (LC2's, `MinWidth.lean`: Pál's classical
completion theorem, which `FAMILIES:S0`'s setting cites), in `palBody` and every statement about `o`, `R*` or `ρ`.

## Theorems, in plain words

* `encRadius_le`: if `K` (non-empty) lies in the closed disc of radius `r` about `c`, then `encRadius K ≤ r`.
* `exists_encDisc`: a compact non-empty set lies in a closed disc of radius `encRadius K` (a smallest disc exists).
* `encCentre_spec`: a compact non-empty `K` lies in the closed disc of radius `encRadius K` about `encCentre K`.
* `palBody_spec`: `K*` holds `A`, is convex and compact, and has width `diam A` in every direction.
* `subset_palBall`: `A ⊆ K* ⊆ B̄(o, R*)`.
* `palRadius_le`: `R*` is at most the radius of every closed disc holding `K*`.
* `midpoint_apply`: the coordinates of a midpoint.
* `midpoint_dist_sq_le`: **S0 (b)'s computation, for any disc:** if `A` lies in `B̄(o, R)`, every diametral pair `(t, w)`
  of `A` has `|m − o|² ≤ (R − D/2)(R + D/2)`, `m` its midpoint.
* `palRadius_ge`: `R* ≥ D/2` (for a non-empty `A`), so `ρ²` is `(R* − D/2)(R* + D/2)`.
* `s0b`: **`FAMILIES:S0` (b), given `PalCompletion`:** for every non-empty finite set `A`, every diametral pair's
  midpoint is within `ρ` of `o`, and its line passes within `ρ` of `o`.
* `IsOptimal.s0b`: the same in the row's class, every optimal `n`-set.
* `abs_det2_le`: `|det2(a, y)| ≤ ‖a‖·‖y‖`.
* `norm_le_of_two_lines`: **the two-lines bound:** if `‖a‖ = ‖b‖ = D > 0`, `⟨a, b⟩ = D² cos ψ` with `0 < ψ < π`, and
  `|det2(a, x)|, |det2(b, x)| ≤ D ρ` (the point `z + x` is within `ρ` of the lines through `z` in the directions `a`
  and `b`), then `‖x‖ ≤ ρ/sin(ψ*/2)`.
* `IsLexMinimalOptimum.inner_partners`: in `b3a`'s setting, `⟨w⁻ − t_i, w⁺ − t_{i+1}⟩ = D² cos ψ`,
  `ψ = π − θ⁻ − θ⁺` (the two diametral chords cross at the apex angle).
* `IsLexMinimalOptimum.b3b_lines`: **`BAYS:B3(b)`, first clause, given `PalCompletion`:** in `b3a`'s setting the lines
  `L⁻ = line(t_i, w⁻)` and `L⁺ = line(t_{i+1}, w⁺)` pass within `ρ` of `o`.
* `IsLexMinimalOptimum.b3d_typeB`: **`BAYS:B3(d)`, type B, given `PalCompletion`:** in `b3a`'s setting with
  `w⁻ ≠ w⁺`, the apex `z` (where `[t_i, w⁻]` and `[t_{i+1}, w⁺]` meet) is interior to both segments, `0 < ψ < π`, and
  `|z − o| ≤ ρ/sin(ψ*/2)`.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### A smallest closed disc holding a set -/

/-- The radius of a smallest closed disc holding `K`: the infimum of the radii of the closed discs that hold `K`. -/
noncomputable def encRadius (K : Set ℝ²) : ℝ :=
  sInf {r : ℝ | ∃ c : ℝ², K ⊆ Metric.closedBall c r}

/-- A centre of a smallest closed disc holding `K` (chosen; one exists for compact non-empty `K`, `exists_encDisc`). -/
noncomputable def encCentre (K : Set ℝ²) : ℝ² :=
  if h : ∃ c : ℝ², K ⊆ Metric.closedBall c (encRadius K) then Classical.choose h else 0

theorem encRadius_le {K : Set ℝ²} (hne : K.Nonempty) {c : ℝ²} {r : ℝ} (h : K ⊆ Metric.closedBall c r) :
    encRadius K ≤ r := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, h⟩
  rintro r' ⟨c', hc'⟩
  obtain ⟨k, hk⟩ := hne
  exact dist_nonneg.trans (Metric.mem_closedBall.1 (hc' hk))

theorem exists_encDisc {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ c : ℝ², K ⊆ Metric.closedBall c (encRadius K) := by
  obtain ⟨k₀, hk₀⟩ := hne
  have hSne : {r : ℝ | ∃ c : ℝ², K ⊆ Metric.closedBall c r}.Nonempty := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ²)).1 hK.isBounded
    exact ⟨r, 0, hr⟩
  have hstep : ∀ m : ℕ, ∃ c : ℝ², K ⊆ Metric.closedBall c (encRadius K + 1 / ((m : ℝ) + 1)) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨c, hc⟩, hr⟩ := exists_lt_of_csInf_lt hSne
      (show encRadius K < encRadius K + 1 / ((m : ℝ) + 1) by linarith)
    exact ⟨c, hc.trans (Metric.closedBall_subset_closedBall hr.le)⟩
  choose c hc using hstep
  have hcb : ∀ m, c m ∈ Metric.closedBall k₀ (encRadius K + 1) := by
    intro m
    have h1 := Metric.mem_closedBall.1 (hc m hk₀)
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    rw [Metric.mem_closedBall, dist_comm]
    linarith
  obtain ⟨c₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall k₀ (encRadius K + 1)).tendsto_subseq hcb
  refine ⟨c₀, fun x hx => ?_⟩
  rw [Metric.mem_closedBall]
  have hd : Filter.Tendsto (fun m => dist x (c (φ m))) Filter.atTop (nhds (dist x c₀)) :=
    tendsto_const_nhds.dist hlim
  have h0 : Filter.Tendsto (fun m => 1 / (((φ m : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hr : Filter.Tendsto (fun m => encRadius K + 1 / (((φ m : ℕ) : ℝ) + 1)) Filter.atTop
      (nhds (encRadius K)) := by
    have := (tendsto_const_nhds (x := encRadius K)).add h0
    rw [add_zero] at this
    exact this
  exact le_of_tendsto_of_tendsto' hd hr (fun m => Metric.mem_closedBall.1 (hc (φ m) hx))

theorem encCentre_spec {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) :
    K ⊆ Metric.closedBall (encCentre K) (encRadius K) := by
  have h := exists_encDisc hK hne
  unfold encCentre
  rw [dif_pos h]
  exact Classical.choose_spec h

/- ### The body `K*`, the centre `o`, the radii `R*` and `ρ` -/

/-- **The body `K*`**: a compact convex set of constant width `diam A` holding `A`, chosen by Pál's completion. -/
noncomputable def palBody (hPal : PalCompletion) (A : Finset ℝ²) : Set ℝ² :=
  if h : A.Nonempty then Classical.choose (hPal A h) else ∅

/-- **The centre `o`**: the centre of the smallest closed disc holding `K*` (its circumcentre). -/
noncomputable def palCentre (hPal : PalCompletion) (A : Finset ℝ²) : ℝ² :=
  encCentre (palBody hPal A)

/-- **`R*`**: the radius of the smallest closed disc holding `K*` (its circumradius). -/
noncomputable def palRadius (hPal : PalCompletion) (A : Finset ℝ²) : ℝ :=
  encRadius (palBody hPal A)

/-- **`ρ := ((R* − D/2)(R* + D/2))^{1/2}`**, `D = diam A`. -/
noncomputable def palRho (hPal : PalCompletion) (A : Finset ℝ²) : ℝ :=
  Real.sqrt ((palRadius hPal A - Metric.diam (A : Set ℝ²) / 2) *
    (palRadius hPal A + Metric.diam (A : Set ℝ²) / 2))

/-- `ψ* := min(ψ, π − ψ)`. -/
noncomputable def psiStar (ψ : ℝ) : ℝ := min ψ (Real.pi - ψ)

theorem palBody_spec (hPal : PalCompletion) {A : Finset ℝ²} (hA : A.Nonempty) :
    (A : Set ℝ²) ⊆ palBody hPal A ∧ Convex ℝ (palBody hPal A) ∧ IsCompact (palBody hPal A) ∧
      ∀ u : ℝ², ‖u‖ = 1 → dirWidth (palBody hPal A) u = Metric.diam (A : Set ℝ²) := by
  unfold palBody
  rw [dif_pos hA]
  exact Classical.choose_spec (hPal A hA)

/-- `A ⊆ K* ⊆ B̄(o, R*)`. -/
theorem subset_palBall (hPal : PalCompletion) {A : Finset ℝ²} (hA : A.Nonempty) :
    (A : Set ℝ²) ⊆ palBody hPal A ∧
      palBody hPal A ⊆ Metric.closedBall (palCentre hPal A) (palRadius hPal A) := by
  obtain ⟨hAK, -, hK, -⟩ := palBody_spec hPal hA
  have hKne : (palBody hPal A).Nonempty := (Finset.coe_nonempty.2 hA).mono hAK
  exact ⟨hAK, encCentre_spec hK hKne⟩

/-- `R*` is at most the radius of every closed disc holding `K*`. -/
theorem palRadius_le (hPal : PalCompletion) {A : Finset ℝ²} (hA : A.Nonempty) {c : ℝ²} {r : ℝ}
    (h : palBody hPal A ⊆ Metric.closedBall c r) : palRadius hPal A ≤ r := by
  obtain ⟨hAK, -⟩ := subset_palBall hPal hA
  exact encRadius_le ((Finset.coe_nonempty.2 hA).mono hAK) h

/- ### `FAMILIES:S0` (b) -/

theorem midpoint_apply (t w : ℝ²) (i : Fin 2) : midpoint ℝ t w i = (t i + w i) / 2 := by
  rw [midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, invOf_eq_inv]
  ring

/-- **S0 (b)'s computation, for any disc:** if `A ⊆ B̄(o, R)`, a diametral pair's midpoint `m` has
`|m − o|² ≤ (R − D/2)(R + D/2)`. -/
theorem midpoint_dist_sq_le {A : Finset ℝ²} {o : ℝ²} {R : ℝ} (hA : (A : Set ℝ²) ⊆ Metric.closedBall o R)
    {t w : ℝ²} (ht : t ∈ A) (hw : w ∈ A) (htw : dist t w = Metric.diam (A : Set ℝ²)) :
    dist (midpoint ℝ t w) o ^ 2 ≤ (R - Metric.diam (A : Set ℝ²) / 2) * (R + Metric.diam (A : Set ℝ²) / 2) := by
  have h1 := Metric.mem_closedBall.1 (hA (Finset.mem_coe.2 ht))
  have h2 := Metric.mem_closedBall.1 (hA (Finset.mem_coe.2 hw))
  have h1' : dist t o ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
  have h2' : dist w o ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  have h3 := Erdos99.dist_sq_coord t w
  rw [Erdos99.dist_sq_coord] at h1' h2'
  rw [← htw, Erdos99.dist_sq_coord, midpoint_apply, midpoint_apply]
  nlinarith [h1', h2', h3]

/-- `R* ≥ D/2` for a non-empty `A`. -/
theorem palRadius_ge (hPal : PalCompletion) {A : Finset ℝ²} (hA : A.Nonempty) :
    Metric.diam (A : Set ℝ²) / 2 ≤ palRadius hPal A := by
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hA
  obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hA
  have h1 := Metric.mem_closedBall.1 (hKB (hAK (Finset.mem_coe.2 ht)))
  have h2 := Metric.mem_closedBall.1 (hKB (hAK (Finset.mem_coe.2 hw)))
  have h3 := dist_triangle_right t w (palCentre hPal A)
  linarith

/-- **`FAMILIES:S0` (b), given `PalCompletion`:** for a non-empty finite set `A`, every diametral pair's midpoint is
within `ρ` of `o`, and its line passes within `ρ` of `o`. -/
theorem s0b (hPal : PalCompletion) {A : Finset ℝ²} {t w : ℝ²} (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set ℝ²)) :
    dist (midpoint ℝ t w) (palCentre hPal A) ≤ palRho hPal A ∧
      Metric.infDist (palCentre hPal A) (affineSpan ℝ {t, w} : Set ℝ²) ≤ palRho hPal A := by
  have hA : A.Nonempty := ⟨t, ht⟩
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hA
  have h := midpoint_dist_sq_le (hAK.trans hKB) ht hw htw
  have h1 : dist (midpoint ℝ t w) (palCentre hPal A) ≤ palRho hPal A := by
    unfold palRho
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt h
  refine ⟨h1, ?_⟩
  have hmem : midpoint ℝ t w ∈ (affineSpan ℝ {t, w} : Set ℝ²) :=
    AffineMap.lineMap_mem_affineSpan_pair _ _ _
  calc Metric.infDist (palCentre hPal A) (affineSpan ℝ {t, w} : Set ℝ²)
      ≤ dist (palCentre hPal A) (midpoint ℝ t w) := Metric.infDist_le_dist_of_mem hmem
    _ = dist (midpoint ℝ t w) (palCentre hPal A) := dist_comm _ _
    _ ≤ palRho hPal A := h1

/-- `FAMILIES:S0` (b) in the row's class: every optimal `n`-set. -/
theorem IsOptimal.s0b (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (_hA : IsOptimal n A) {t w : ℝ²}
    (ht : t ∈ A) (hw : w ∈ A) (htw : dist t w = Metric.diam (A : Set ℝ²)) :
    dist (midpoint ℝ t w) (palCentre hPal A) ≤ palRho hPal A ∧
      Metric.infDist (palCentre hPal A) (affineSpan ℝ {t, w} : Set ℝ²) ≤ palRho hPal A :=
  Erdos99Lean.s0b hPal ht hw htw

/- ### Two lines near `o` -/

theorem abs_det2_le (a y : ℝ²) : |Erdos99.det2 a y| ≤ ‖a‖ * ‖y‖ := by
  have hN : ∀ x : ℝ², ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, E99.Skeleton.inner_eq_coord]
    ring
  have h : Erdos99.det2 a y ^ 2 ≤ (‖a‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, hN, hN, det2_eq]
    nlinarith [sq_nonneg (a 0 * y 0 + a 1 * y 1)]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖a‖ * ‖y‖), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- **The two-lines bound.** If `‖a‖ = ‖b‖ = D > 0`, `⟨a, b⟩ = D² cos ψ` with `0 < ψ < π`, and
`|det2(a, x)| ≤ D ρ`, `|det2(b, x)| ≤ D ρ`, then `‖x‖ ≤ ρ/sin(ψ*/2)`. -/
theorem norm_le_of_two_lines {a b x : ℝ²} {D ρ ψ : ℝ} (hD : 0 < D) (ha : ‖a‖ = D) (hb : ‖b‖ = D)
    (hab : inner ℝ a b = D ^ 2 * Real.cos ψ) (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi)
    (hxa : |Erdos99.det2 a x| ≤ D * ρ) (hxb : |Erdos99.det2 b x| ≤ D * ρ) :
    ‖x‖ ≤ ρ / Real.sin (psiStar ψ / 2) := by
  have hN : ∀ y : ℝ², ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    intro y
    rw [← real_inner_self_eq_norm_sq, E99.Skeleton.inner_eq_coord]
    ring
  have hI : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := E99.Skeleton.inner_eq_coord a b
  obtain ⟨α, hα⟩ : ∃ α, α = Erdos99.det2 a x := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = Erdos99.det2 x b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Erdos99.det2 a b := ⟨_, rfl⟩
  have hαb : |α| ≤ D * ρ := by rw [hα]; exact hxa
  have hβb : |β| ≤ D * ρ := by
    have e : β = -Erdos99.det2 b x := by
      rw [hβ, det2_eq, det2_eq]
      ring
    rw [e, abs_neg]
    exact hxb
  have hρ : 0 ≤ ρ := by
    have h0 : 0 ≤ D * ρ := (abs_nonneg α).trans hαb
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hD hneg
    linarith
  -- the Cramer identity, squared, and Lagrange's identity
  have key1 : d ^ 2 * ‖x‖ ^ 2 = ‖b‖ ^ 2 * α ^ 2 + ‖a‖ ^ 2 * β ^ 2 + 2 * α * β * inner ℝ a b := by
    rw [hN x, hN a, hN b, hI, hα, hβ, hd]
    simp only [det2_eq]
    ring
  have key2 : d ^ 2 + inner ℝ a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [hN a, hN b, hI, hd]
    simp only [det2_eq]
    ring
  rw [ha, hb, hab] at key1 key2
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos ψ := ⟨_, rfl⟩
  rw [← hc] at key1 key2
  have hα2 : α ^ 2 ≤ (D * ρ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hαb 2
  have hβ2 : β ^ 2 ≤ (D * ρ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hβb 2
  have hαβ : α * β * c ≤ (D * ρ) ^ 2 * |c| := by
    calc α * β * c ≤ |α * β * c| := le_abs_self _
      _ = |α| * |β| * |c| := by rw [abs_mul, abs_mul]
      _ ≤ (D * ρ) * (D * ρ) * |c| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg c)
        exact mul_le_mul hαb hβb (abs_nonneg β) (by positivity)
      _ = (D * ρ) ^ 2 * |c| := by ring
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have k1 := mul_le_mul_of_nonneg_left hα2 hD2
  have k2 := mul_le_mul_of_nonneg_left hβ2 hD2
  have k3 := mul_le_mul_of_nonneg_left hαβ hD2
  have hmain : D ^ 4 * ((1 - c ^ 2) * ‖x‖ ^ 2) ≤ D ^ 4 * (2 * ρ ^ 2 * (1 + |c|)) := by
    have hd2 : d ^ 2 = D ^ 4 * (1 - c ^ 2) := by linear_combination key2
    have e : D ^ 4 * ((1 - c ^ 2) * ‖x‖ ^ 2) = d ^ 2 * ‖x‖ ^ 2 := by rw [hd2]; ring
    rw [e, key1]
    linarith [k1, k2, k3]
  have hD4 : 0 < D ^ 4 := by positivity
  have h5 : (1 - c ^ 2) * ‖x‖ ^ 2 ≤ 2 * ρ ^ 2 * (1 + |c|) := le_of_mul_le_mul_left hmain hD4
  have hc1 : 0 < 1 + |c| := by
    have := abs_nonneg c
    linarith
  have h6 : (1 + |c|) * ((1 - |c|) * ‖x‖ ^ 2) ≤ (1 + |c|) * (2 * ρ ^ 2) := by
    have e : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    rw [e] at h5
    linarith [h5]
  have h7 : (1 - |c|) * ‖x‖ ^ 2 ≤ 2 * ρ ^ 2 := le_of_mul_le_mul_left h6 hc1
  -- `|cos ψ| = cos ψ*` and `1 − cos ψ* = 2 sin²(ψ*/2)`
  have hps0 : 0 < psiStar ψ := lt_min hψ0 (by linarith)
  have hps1 : psiStar ψ ≤ Real.pi / 2 := by
    unfold psiStar
    rcases le_total ψ (Real.pi - ψ) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  have habs : |c| = Real.cos (psiStar ψ) := by
    rw [hc]
    unfold psiStar
    rcases le_total ψ (Real.pi - ψ) with h | h
    · rw [min_eq_left h, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
    · rw [min_eq_right h, Real.cos_pi_sub,
        abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))]
  have hhalf : 1 - Real.cos (psiStar ψ) = 2 * Real.sin (psiStar ψ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (psiStar ψ / 2)
    have h2 := Real.sin_sq_add_cos_sq (psiStar ψ / 2)
    rw [show 2 * (psiStar ψ / 2) = psiStar ψ by ring] at h1
    linarith
  have hs : 0 < Real.sin (psiStar ψ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [habs, hhalf] at h7
  have hsx : Real.sin (psiStar ψ / 2) * ‖x‖ ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have h8 := mul_self_lt_mul_self hρ hlt
    have e1 : Real.sin (psiStar ψ / 2) * ‖x‖ * (Real.sin (psiStar ψ / 2) * ‖x‖) =
        Real.sin (psiStar ψ / 2) ^ 2 * ‖x‖ ^ 2 := by ring
    have e2 : 2 * Real.sin (psiStar ψ / 2) ^ 2 * ‖x‖ ^ 2 = 2 * (Real.sin (psiStar ψ / 2) ^ 2 * ‖x‖ ^ 2) := by ring
    rw [e1] at h8
    rw [e2] at h7
    have e3 : ρ * ρ = ρ ^ 2 := by ring
    rw [e3] at h8
    linarith
  rw [le_div_iff₀ hs]
  linarith

/- ### `BAYS:B3(b)`, first clause, and `BAYS:B3(d)`, type B -/

/-- In `b3a`'s setting, the two diametral chords cross at the apex angle: `⟨w⁻ − t_i, w⁺ − t_{i+1}⟩ = D² cos ψ`,
`ψ = π − θ⁻ − θ⁺`. -/
theorem IsLexMinimalOptimum.inner_partners {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) {θm θp : ℝ} {wm wp : ℝ²} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set ℝ²)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set ℝ²)) (hθwp : ∠ v w wp = θp) :
    inner ℝ (wm - v) (wp - w) = Metric.diam (A : Set ℝ²) ^ 2 * Real.cos (Real.pi - θm - θp) := by
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hang : ∀ a b x : ℝ², ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro a b x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have hsC := (h.isCcwHullSide_core_iff_edgeT v w).2 hs
  have hwmC : wm ∈ core A :=
    diamPoints_subset_core n A h ((mem_diamPoints A wm).2 ⟨hwm, v, hvA, by rw [dist_comm]; exact hvwm⟩)
  have hwpC : wp ∈ core A :=
    diamPoints_subset_core n A h ((mem_diamPoints A wp).2 ⟨hwp, w, hwA, by rw [dist_comm]; exact hwwp⟩)
  have hwm_side : 0 ≤ 1 * Erdos99.det2 (w - v) (wm - v) := by
    rw [one_mul]
    exact hsC.2.2.2 wm hwmC
  have hwp_side : 0 ≤ -1 * Erdos99.det2 (v - w) (wp - w) := by
    have e : -1 * Erdos99.det2 (v - w) (wp - w) = Erdos99.det2 (w - v) (wp - v) := by
      simp only [det2_eq, PiLp.sub_apply]
      ring
    rw [e]
    exact hsC.2.2.2 wp hwpC
  obtain ⟨hcm, hsm⟩ := cos_sin_of_det2 (Or.inl rfl) hwm_side
  obtain ⟨hcp, hsp⟩ := cos_sin_of_det2 (Or.inr rfl) hwp_side
  rw [← hang, hθwm] at hcm
  rw [← hang, hθwm] at hsm
  rw [← hang, hθwp] at hcp
  rw [← hang, hθwp] at hsp
  have hnm : ‖wm - v‖ = Metric.diam (A : Set ℝ²) := by rw [← dist_eq_norm, dist_comm]; exact hvwm
  have hnp : ‖wp - w‖ = Metric.diam (A : Set ℝ²) := by rw [← dist_eq_norm, dist_comm]; exact hwwp
  have hne : ‖v - w‖ = ‖w - v‖ := norm_sub_rev v w
  rw [hnm] at hcm hsm
  rw [hnp, hne] at hcp hsp
  have hvw : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hs.2.2.1))
  have hid : ‖w - v‖ ^ 2 * inner ℝ (wm - v) (wp - w) =
      inner ℝ (wm - v) (w - v) * (-inner ℝ (wp - w) (v - w)) +
      (1 * Erdos99.det2 (w - v) (wm - v)) * (-1 * Erdos99.det2 (v - w) (wp - w)) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [E99.Skeleton.inner_eq_coord, det2_eq, PiLp.sub_apply]
    ring
  rw [hcm, hsm, hcp, hsp] at hid
  have hcos : Real.cos (Real.pi - θm - θp) = Real.sin θm * Real.sin θp - Real.cos θm * Real.cos θp := by
    rw [show Real.pi - θm - θp = Real.pi - (θm + θp) by ring, Real.cos_pi_sub, Real.cos_add]
    ring
  rw [hcos]
  have hz : ‖w - v‖ ^ 2 * (inner ℝ (wm - v) (wp - w) - Metric.diam (A : Set ℝ²) ^ 2 *
      (Real.sin θm * Real.sin θp - Real.cos θm * Real.cos θp)) = 0 := by
    linear_combination hid
  rcases mul_eq_zero.1 hz with h0 | h0
  · exfalso
    have := pow_pos hvw 2
    linarith
  · linarith

/-- **`BAYS:B3(b)`, first clause, given `PalCompletion`:** in `b3a`'s setting the lines `L⁻ = line(t_i, w⁻)` and
`L⁺ = line(t_{i+1}, w⁺)` pass within `ρ` of `o`. -/
theorem IsLexMinimalOptimum.b3b_lines (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²}
    (_h : IsLexMinimalOptimum n A) {v w : ℝ²} (hs : IsEdgeT A v w) {wm wp : ℝ²} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set ℝ²)) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set ℝ²)) :
    Metric.infDist (palCentre hPal A) (affineSpan ℝ {v, wm} : Set ℝ²) ≤ palRho hPal A ∧
      Metric.infDist (palCentre hPal A) (affineSpan ℝ {w, wp} : Set ℝ²) ≤ palRho hPal A :=
  ⟨(s0b hPal (diamPoints_subset A hs.1) hwm hvwm).2, (s0b hPal (diamPoints_subset A hs.2.1) hwp hwwp).2⟩

/-- **`BAYS:B3(d)`, type B, given `PalCompletion`.** In `b3a`'s setting with `w⁻ ≠ w⁺`, the apex `z`, where `[t_i, w⁻]`
and `[t_{i+1}, w⁺]` meet, is interior to both segments, `0 < ψ < π` for `ψ = π − θ⁻ − θ⁺`, and
`|z − o| ≤ ρ/sin(ψ*/2)`. -/
theorem IsLexMinimalOptimum.b3d_typeB (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : ℝ²} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set ℝ²)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set ℝ²)) (hθwp : ∠ v w wp = θp) (hmp : wm ≠ wp) :
    ∃ z, z ∈ openSegment ℝ v wm ∧ z ∈ openSegment ℝ w wp ∧
      0 < Real.pi - θm - θp ∧ Real.pi - θm - θp < Real.pi ∧
      dist z (palCentre hPal A) ≤ palRho hPal A / Real.sin (psiStar (Real.pi - θm - θp) / 2) := by
  obtain ⟨⟨hθm0, hθm1⟩, ⟨hθp0, hθp1⟩, -, -, -, -⟩ :=
    h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  obtain ⟨z, hz1, hz2, -, -, -, hB⟩ := h.b3d hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  obtain ⟨hzo1, hzo2⟩ := hB hmp
  have hψ0 : 0 < Real.pi - θm - θp := by linarith
  have hψ1 : Real.pi - θm - θp < Real.pi := by linarith
  refine ⟨z, hzo1, hzo2, hψ0, hψ1, ?_⟩
  have hmin : IsMinimalOptimum n A := h.1
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le zero_lt_one (one_le_diam A hmin.1.2.1)
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  obtain ⟨o, ho⟩ : ∃ o, o = palCentre hPal A := ⟨_, rfl⟩
  rw [← ho]
  -- the two lines pass within `ρ` of `o`, as determinants
  have hline : ∀ p q : ℝ², p ∈ A → q ∈ A → dist p q = Metric.diam (A : Set ℝ²) →
      Erdos99.det2 (q - p) (z - p) = 0 →
      |Erdos99.det2 (q - p) (o - z)| ≤ Metric.diam (A : Set ℝ²) * palRho hPal A := by
    intro p q hp hq hpq hzl
    have hm := (s0b hPal hp hq hpq).1
    rw [← ho] at hm
    have e : Erdos99.det2 (q - p) (o - z) =
        Erdos99.det2 (q - p) (o - midpoint ℝ p q) - Erdos99.det2 (q - p) (z - p) := by
      simp only [det2_eq, PiLp.sub_apply, midpoint_apply]
      ring
    rw [e, hzl, sub_zero]
    have hn : ‖q - p‖ = Metric.diam (A : Set ℝ²) := by rw [← dist_eq_norm, dist_comm]; exact hpq
    calc |Erdos99.det2 (q - p) (o - midpoint ℝ p q)| ≤ ‖q - p‖ * ‖o - midpoint ℝ p q‖ := abs_det2_le _ _
      _ = Metric.diam (A : Set ℝ²) * dist (midpoint ℝ p q) o := by rw [hn, ← dist_eq_norm, dist_comm]
      _ ≤ Metric.diam (A : Set ℝ²) * palRho hPal A := mul_le_mul_of_nonneg_left hm hD.le
  have hxa := hline v wm hvA hwm hvwm (det2_eq_zero_of_mem_segment hz1)
  have hxb := hline w wp hwA hwp hwwp (det2_eq_zero_of_mem_segment hz2)
  have hnm : ‖wm - v‖ = Metric.diam (A : Set ℝ²) := by rw [← dist_eq_norm, dist_comm]; exact hvwm
  have hnp : ‖wp - w‖ = Metric.diam (A : Set ℝ²) := by rw [← dist_eq_norm, dist_comm]; exact hwwp
  have hab := h.inner_partners hs hwm hvwm hθwm hwp hwwp hθwp
  have := norm_le_of_two_lines hD hnm hnp hab hψ0 hψ1 hxa hxb
  rw [dist_comm, dist_eq_norm]
  exact this

end Erdos99Lean
