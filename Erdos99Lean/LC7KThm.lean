module

public import Erdos99Lean.LC7K3
public import Erdos99Lean.KCount

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC7: `KCOUNT:Theorem K` (a long edge of `conv T` costs unit pairs)

Workspace file `data/erdos-99/lean/Erdos99Lean/LC7KThm.lean` (Lean push LC7, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The statement and the route are the write-up's (`g3/KCOUNT.md` §K4, Theorem K and its proof; the thresholds are
referee sk32's fix, log KCR: positivity for `ε²D^{1/4} ≥ 23.2`, half the main term, so `ε³/310`, for `≥ 45.3`, in
place of the write-up's `(23/ε²)⁴`). The Lean proofs are ours. This file uses, and does not re-prove: this push's
`IsLexMinimalOptimum.k3_of_disc` and `IsPocketWalk` (`LC7K3.lean`, `KCOUNT:K3`); stage 3 push 2's
`IsLexMinimalOptimum.kcount_dist` (`KCount.lean`: the count form of `KCOUNT:K2′`, which stands in for the write-up's
Menger step, as referee sk36's note on that row says) with `card_touchedEdges_le` (`Coarea.lean`) and
`card_unitEdges_add_two_le` (`Cut.lean`); LC3's `IsOptimal.sqrt_sub_two_le_diam` (`DiamBounds.lean`, `P:Theorem 11`'s
lower half with the constant 2, on the Factory's vendored density bound) and `subset_palBall`, `s0b` (`Centre.lean`);
LC4's `s0a_consts`, `IsOptimal.s0a_decimal`, `IsOptimal.rho_le_rpow`, `IsOptimal.rho_hull_le_rpow_pos`, `hull_facts`,
`s0b_hull` (`S0a.lean`) and the Lean twin's `l4Area`, `IsOptimal.s0a_hull_pos_bon` (`L4Hull.lean`, LC5); Mathlib's
`Real.pi_lt_d4`. Prior art for the device: 1337isnot1337's radial-diameter-competitor package uses Menger and
max-flow/min-cut for long disjoint paths (a different lemma; credited in `KCOUNT.md`, log KCR); nothing of theirs is
used here.

## Rows proposed (the registry holds the reviewed verdict)

* `KCOUNT:Theorem K` (the registry: an edge of conv T of length ℓ forces |U| ≥ (ℓ/4 + 1)(3ℓ²/(64D) − M − ρ); ℓ ≥ εD
  gives |C| ≥ (ε³/155)n(1 − o(1)); fix: use ε²D^{1/4} ≥ 23.2 (positive) or ≥ 45.3 (ε³/310), not (23/ε²)⁴).
  * First clause: `IsLexMinimalOptimum.theoremK` with the row's `M = R* − D/2`, `ρ` (given `PalCompletion`, which
    names them), `IsLexMinimalOptimum.theoremK_row` with the write-up's bounds on `M` and `ρ` beside it (given
    `PalCompletion` and `Bonnesen`), and `IsLexMinimalOptimum.theoremK_hull` in LC4's hull variant (no named
    hypothesis). All are cases of `IsLexMinimalOptimum.theoremK_of_disc`.
  * Second clause, given `Bonnesen` only (it speaks of `|C|`, `n`, `ε`, so the hull variant serves):
    `theoremK_asymptotic` (for every `ε, η > 0` there is `N` with `|C| ≥ (ε³/155)·n·(1 − η)` for every lex-minimal
    optimum of `n ≥ N` points with an edge of `conv T` of length at least `εD`), and the fix's two thresholds:
    `IsLexMinimalOptimum.theoremK_bracket` (the bracket is positive once `ε²D^{1/4} ≥ 23.2`, at least half its main
    term once `≥ 45.3`) and `IsLexMinimalOptimum.theoremK_half` (then `|U| ≥ (3/512)ε³D²`, `|C| ≥ (3/1024)ε³D²` and
    `|C| ≥ (ε³/310)·n·(1 − 4/s(n))`, `s(n) = √(2√3·n/π)`).
  * The row's note (X_cap): `xcap_of_core_lt`.

## Words

* `D = diam A`, `T = diamPoints A`, `C = core A`, `U` the unit pairs of `A` as unordered pairs (`unitEdges A`),
  `n = |A|`. An edge `v → w` of `conv T` is `IsEdgeT A v w`, `ℓ = dist v w`.
* The **bracket** is `3ℓ²/(64D) − M − ρ`, with `M = R − D/2` for the disc `B̄(o, R)` used: the row's `R*`, `ρ`
  (`palRadius`, `palRho`, LC3), or the hull variant `R_A`, `ρ_A` (`hullRadius`, `hullRho`, LC4).
* `D^{1/4}` is Mathlib's real power `D ^ ((1 : ℝ) / 4)`; `s(n) = √(2√3·n/π)`.

Exists: the walk and the two runs: `IsLexMinimalOptimum.k3_of_disc` (`LC7K3.lean`).
Exists: the outer face of the unit graph on the core: `outerFace_spec` (`Sides.lean`).

Named hypotheses (`lean/WORKING_RULES.md` rule 14): `PalCompletion` (LC2's, Pál 1920) where the row's `R*`, `ρ` are
named; `Bonnesen` (LC4's, Bonnesen 1921) wherever `FAMILIES:S0` (a)'s bounds on `M` and `ρ` are used (the thresholds
and the asymptotic clause). `theoremK_of_disc` and `theoremK_hull` carry none.

## Theorems, in plain words

* `IsPocketWalk.card_le_faceLenIn`: for a set `J` of indices `j` with `j + 1 < m` and both `c j`, `c (j + 1)` in a
  set `I`, the steps `c j → c (j + 1)`, `j ∈ J`, are `|J|` distinct boundary edges of the outer face with both ends in
  `I`: `|J| ≤ a′(I, O)`.
* `IsLexMinimalOptimum.theoremK_of_disc`: **Theorem K's inequality, any disc.** `A` lex-minimal, `v → w` an edge of
  `conv T` with `ℓ > 8`, `A ⊆ B̄(o, R)`, every diametral pair's midpoint within `ρ` of `o`:
  `(ℓ/4 + 1)(3ℓ²/(64D) − (R − D/2) − ρ) ≤ |U|`.
* `IsLexMinimalOptimum.theoremK` (given `PalCompletion`): **`KCOUNT:Theorem K`, first clause**, with the row's `M`, `ρ`.
* `IsLexMinimalOptimum.theoremK_row` (given `PalCompletion`, `Bonnesen`): the same with `M ≤ 1.0746·√D` and
  `ρ ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}` beside it.
* `IsLexMinimalOptimum.theoremK_hull`: the first clause in the hull variant, no named hypothesis.
* `kthm_arith`: for `y > 0`, `0 < ε ≤ 1`, `M ≤ 1.0746y²`, `ρ ≤ 1.0367y³ + 0.5571y`: `3ε²y⁴/64 − M − ρ` is positive
  once `ε²y ≥ 23.2` and at least `3ε²y⁴/128` once `ε²y ≥ 45.3`.
* `kthm_arith_frac`: for `y ≥ 1` and the same bounds: `(1 − τ)·3ε²y⁴/64 ≤ 3ε²y⁴/64 − M − ρ` once `τε²y ≥ 64`.
* `kthm_eight_lt`: `0 < ε ≤ 1`, `y > 0`, `y⁴ = D`, `εD ≤ ℓ`, `ε²y ≥ 9` give `ℓ > 8`.
* `kthm_frac_le_of_pi`: `2√3·Q ≤ π·D²` gives `Q ≤ 0.907·D²`.
* `IsOptimal.hull_bounds_quarter` (given `Bonnesen`): for an optimal set with `D > 0` and `y = D^{1/4}`: `y > 0`,
  `y⁴ = D`, `R_A − D/2 ≤ 1.0746y²`, `ρ_A ≤ 1.0367y³ + 0.5571y`.
* `IsOptimal.kthm_n_frac_le`: for an optimal `n`-set, `2√3·n·(1 − 4/s(n)) ≤ π·D²`.
* `IsLexMinimalOptimum.kthm_counts`: with `ℓ > 8`, `ℓ ≥ εD` and `0 ≤ c ≤` the hull bracket: `(εD/4)·c ≤ |U|` and
  `(εD/8)·c ≤ |C|`.
* `IsLexMinimalOptimum.theoremK_bracket` (given `Bonnesen`): **the fix's thresholds.** With `ℓ ≥ εD`: the hull
  bracket is positive once `ε²D^{1/4} ≥ 23.2`, and at least `3ε²D/128` once `ε²D^{1/4} ≥ 45.3`.
* `IsLexMinimalOptimum.theoremK_half` (given `Bonnesen`): with `ℓ ≥ εD` and `ε²D^{1/4} ≥ 45.3`:
  `|U| ≥ (3/512)ε³D²`, `|C| ≥ (3/1024)ε³D²`, `|C| ≥ (ε³/310)·n·(1 − 4/s(n))`.
* `kthm_le_of_pow_four`: `Y⁴ ≤ y⁴` and `y ≥ 0` give `Y ≤ y`.
* `IsLexMinimalOptimum.theoremK_frac` (given `Bonnesen`): with `ℓ ≥ εD`, `τ ≤ 1` and `τ·ε²D^{1/4} ≥ 64`:
  `|U| ≥ (3/256)(1 − τ)ε³D²` and `|C| ≥ (3/512)(1 − τ)ε³D²`.
* `kthm_exists_N`: for `ε, η > 0` there is `N` with `s(n) ≥ 8/η` and `s(n) ≥ (128/(ε²η))⁴ + 2` for all `n ≥ N`.
* `IsLexMinimalOptimum.theoremK_frac_of_large` (given `Bonnesen`): with `ℓ ≥ εD`, `0 < η ≤ 1` and
  `s(n) ≥ (128/(ε²η))⁴ + 2`: `|C| ≥ (3/512)(1 − η/2)ε³D²`.
* `kthm_frac_ge`: `s ≥ 8/η` gives `1 − η/2 ≤ 1 − 4/s`.
* `kthm_asym_arith`: with `1 − η/2 ≤ t`, `n·t ≤ 0.907·D²` and `(3/512)(1 − η/2)ε³D² ≤ C`:
  `(ε³/155)·n·(1 − η) ≤ C`.
* `theoremK_asymptotic` (given `Bonnesen`): **`KCOUNT:Theorem K`, second clause.** For every `ε > 0` and `η > 0`
  there is `N` such that every lex-minimal optimum of `n ≥ N` points with an edge of `conv T` of length at least `εD`
  has `|C| ≥ (ε³/155)·n·(1 − η)`.
* `xcap_of_core_lt` (given `Bonnesen`): **(X_cap).** For every `ε > 0` there is `N` such that a lex-minimal optimum
  of `n ≥ N` points with `|C| < (ε³/310)·n` has every edge of `conv T` shorter than `εD`.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### The walk's edges on the outer face -/

/-- The steps `c j → c (j + 1)`, `j ∈ J`, of a pocket walk with both ends in `I` are `|J|` distinct boundary edges of
the outer face with both ends in `I`. -/
theorem IsPocketWalk.card_le_faceLenIn {A : Finset ℝ²} {v w : ℝ²} {S : Finset ℂ} {c : ℕ → ℝ²} {m : ℕ}
    (hW : IsPocketWalk A v w S c m) (I : Finset ℝ²) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j + 1 < m ∧ c j ∈ I ∧ c (j + 1) ∈ I) :
    J.card ≤ faceLenIn A I (outerFace (core A)) := by
  obtain ⟨-, -, -, -, -, -, hinj, -, -, -, -, -, hout⟩ := hW
  have hne : ∀ a b : ℕ, a < b → b < m → Erdos99.toC (c a) ≠ Erdos99.toC (c b) :=
    fun a b hab hb e => hinj a b hab hb (Erdos99.toC.injective e)
  unfold faceLenIn
  refine Finset.card_le_card_of_injOn (fun j => s(Erdos99.toC (c j), Erdos99.toC (c (j + 1))))
    (fun j hj => ?_) ?_
  · obtain ⟨hjm, h1, h2⟩ := hJ j (Finset.mem_coe.1 hj)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hout j hjm, fun z hz => ?_⟩)
    have hz' : z ∈ s(Erdos99.toC (c j), Erdos99.toC (c (j + 1))) := hz
    rcases Sym2.mem_iff.1 hz' with rfl | rfl
    · rw [LinearIsometryEquiv.symm_apply_apply]
      exact h1
    · rw [LinearIsometryEquiv.symm_apply_apply]
      exact h2
  · intro j hj k hk hjk
    obtain ⟨hjm, -, -⟩ := hJ j (Finset.mem_coe.1 hj)
    obtain ⟨hkm, -, -⟩ := hJ k (Finset.mem_coe.1 hk)
    have hjk' : s(Erdos99.toC (c j), Erdos99.toC (c (j + 1))) =
        s(Erdos99.toC (c k), Erdos99.toC (c (k + 1))) := hjk
    by_contra hcon
    rcases Sym2.eq_iff.1 hjk' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rcases lt_or_gt_of_ne hcon with hlt | hlt
      · exact hne j k hlt (by omega) h1
      · exact hne k j hlt (by omega) h1.symm
    · rcases lt_or_gt_of_ne hcon with hlt | hlt
      · exact hne j (k + 1) (by omega) hkm h1
      · exact hne k (j + 1) (by omega) hjm h2.symm

/- ### Theorem K's inequality -/

/-- **Theorem K's inequality, for any disc.** `A` lex-minimal, `v → w` an edge of `conv T` with `ℓ = |v w| > 8`,
`A ⊆ B̄(o, R)`, every diametral pair's midpoint within `ρ` of `o`. Then
`(ℓ/4 + 1)(3ℓ²/(64D) − (R − D/2) − ρ) ≤ |U|`. -/
theorem IsLexMinimalOptimum.theoremK_of_disc {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) {o : ℝ²} {R ρ : ℝ}
    (hAo : (A : Set ℝ²) ⊆ Metric.closedBall o R)
    (hρ : ∀ t ∈ A, ∀ u ∈ A, dist t u = Metric.diam (A : Set ℝ²) → dist (midpoint ℝ t u) o ≤ ρ) :
    (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
      (R - Metric.diam (A : Set ℝ²) / 2) - ρ) ≤ ((unitEdges A).card : ℝ) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
      (R - Metric.diam (A : Set ℝ²) / 2) - ρ := ⟨_, rfl⟩
  obtain ⟨S, c, m, j₁, j₂, k₁, k₂, hW, -, hj2m, -, hk2m, hjq, hkq, -, -, hdisj, hfar⟩ :=
    h.k3_of_disc hs hℓ hAo hρ
  rw [← hd] at hfar ⊢
  rcases le_or_gt d 0 with hd0 | hd0
  · have h1 : (dist v w / 4 + 1) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hd0
    have h2 : (0 : ℝ) ≤ ((unitEdges A).card : ℝ) := Nat.cast_nonneg _
    linarith
  · have hj3 : j₁ + 2 < j₂ := by
      have h1 : (j₁ : ℝ) + 2 < (j₂ : ℝ) := by linarith
      exact_mod_cast h1
    have hk3 : k₁ + 2 < k₂ := by
      have h1 : (k₁ : ℝ) + 2 < (k₂ : ℝ) := by linarith
      exact_mod_cast h1
    obtain ⟨-, -, -, -, -, -, -, -, hcC, -, -, -, -⟩ := id hW
    -- `I`: the vertices of the two runs
    obtain ⟨I, hI⟩ : ∃ I : Finset ℝ², I = (Finset.Ioo j₁ j₂ ∪ Finset.Ioo k₁ k₂).image c := ⟨_, rfl⟩
    have hmemI : ∀ j, (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) → c j ∈ I := by
      intro j hj
      rw [hI]
      refine Finset.mem_image.2 ⟨j, Finset.mem_union.2 ?_, rfl⟩
      rcases hj with hj | hj
      · exact Or.inl (Finset.mem_Ioo.2 hj)
      · exact Or.inr (Finset.mem_Ioo.2 hj)
    have hIne : I.Nonempty := ⟨c (j₁ + 1), hmemI (j₁ + 1) (Or.inl ⟨by omega, by omega⟩)⟩
    have hIC : I ⊆ core A := by
      intro x hx
      rw [hI] at hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hcC j
    have hDI : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set ℝ²) := by
      intro p hp
      rw [Metric.le_infDist (Finset.coe_nonempty.2 hIne)]
      intro y hy
      rw [Finset.mem_coe, hI] at hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      have hj' : (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) := by
        rcases Finset.mem_union.1 hj with h1 | h1
        · exact Or.inl (Finset.mem_Ioo.1 h1)
        · exact Or.inr (Finset.mem_Ioo.1 h1)
      rw [dist_comm]
      exact (hfar j hj').2 p hp
    -- the count form of `KCOUNT:K2′` on the outer face
    have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset h.1.1.2.1.1 (core_subset A)
    have hF : outerFace (core A) ∈ coreFaces A := (outerFace_spec (core A) hsC).1
    have hK := h.kcount_dist I hIne hIC d hd0.le hDI (outerFace (core A)) hF
    have hT := card_touchedEdges_le A (fun v => Metric.infDist v (I : Set ℝ²)) 0 d
    -- the edges inside the runs
    obtain ⟨qj, hqj⟩ : ∃ q : ℕ, j₂ = j₁ + 2 + q := ⟨j₂ - j₁ - 2, by omega⟩
    obtain ⟨qk, hqk⟩ : ∃ q : ℕ, k₂ = k₁ + 2 + q := ⟨k₂ - k₁ - 2, by omega⟩
    have hdisjJ : Disjoint (Finset.Ioo j₁ (j₂ - 1)) (Finset.Ioo k₁ (k₂ - 1)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [Finset.mem_Ioo] at h1 h2
      exact hdisj j ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩
    have hJcard : (Finset.Ioo j₁ (j₂ - 1) ∪ Finset.Ioo k₁ (k₂ - 1)).card = qj + qk := by
      rw [Finset.card_union_of_disjoint hdisjJ, Nat.card_Ioo, Nat.card_Ioo]
      omega
    have hJle := hW.card_le_faceLenIn I (Finset.Ioo j₁ (j₂ - 1) ∪ Finset.Ioo k₁ (k₂ - 1)) (by
      intro j hj
      rcases Finset.mem_union.1 hj with h1 | h1
      · rw [Finset.mem_Ioo] at h1
        exact ⟨by omega, hmemI j (Or.inl ⟨h1.1, by omega⟩), hmemI (j + 1) (Or.inl ⟨by omega, by omega⟩)⟩
      · rw [Finset.mem_Ioo] at h1
        exact ⟨by omega, hmemI j (Or.inr ⟨h1.1, by omega⟩), hmemI (j + 1) (Or.inr ⟨by omega, by omega⟩)⟩)
    rw [hJcard] at hJle
    have hqjR : (j₂ : ℝ) = (j₁ : ℝ) + 2 + (qj : ℝ) := by exact_mod_cast hqj
    have hqkR : (k₂ : ℝ) = (k₁ : ℝ) + 2 + (qk : ℝ) := by exact_mod_cast hqk
    have ha : ((qj + qk : ℕ) : ℝ) ≤ (faceLenIn A I (outerFace (core A)) : ℝ) := by exact_mod_cast hJle
    push_cast at ha
    have hTR : ((touchedEdges A (fun v => Metric.infDist v (I : Set ℝ²)) 0 d).card : ℝ) ≤
        ((unitEdges A).card : ℝ) := by exact_mod_cast hT
    have h6 : dist v w / 2 + 2 ≤ 6 + (faceLenIn A I (outerFace (core A)) : ℝ) := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hd0.le
    nlinarith [h7, hK, hTR]

/-- **`KCOUNT:Theorem K`, first clause**, with the row's `M = R* − D/2` and `ρ` (`FAMILIES:S0`'s objects;
`PalCompletion` names them): an edge of `conv T` of length `ℓ > 8` forces `|U| ≥ (ℓ/4 + 1)(3ℓ²/(64D) − M − ρ)`. -/
theorem IsLexMinimalOptimum.theoremK (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) {v w : ℝ²} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
      (palRadius hPal A - Metric.diam (A : Set ℝ²) / 2) - palRho hPal A) ≤ ((unitEdges A).card : ℝ) := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hne
  exact h.theoremK_of_disc hs hℓ (hAK.trans hKB) (fun t ht u hu htu => (Erdos99Lean.s0b hPal ht hu htu).1)

/-- **`KCOUNT:Theorem K`, first clause, with the write-up's bounds beside it** (given `PalCompletion` and `Bonnesen`):
`|U| ≥ (ℓ/4 + 1)(3ℓ²/(64D) − M − ρ)`, `M ≤ 1.0746·√D`, `ρ ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}`. -/
theorem IsLexMinimalOptimum.theoremK_row (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) {v w : ℝ²} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
      (palRadius hPal A - Metric.diam (A : Set ℝ²) / 2) - palRho hPal A) ≤ ((unitEdges A).card : ℝ) ∧
    palRadius hPal A - Metric.diam (A : Set ℝ²) / 2 ≤
      10746 / 10000 * Real.sqrt (Metric.diam (A : Set ℝ²)) ∧
    palRho hPal A ≤ 10367 / 10000 * Metric.diam (A : Set ℝ²) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) := by
  have hD2 : 2 ≤ Metric.diam (A : Set ℝ²) := by
    have h1 := dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
    linarith
  exact ⟨h.theoremK hPal hs hℓ, h.1.1.s0a_decimal hPal hBon l4Area hD2,
    h.1.1.rho_le_rpow hPal hBon l4Area hD2⟩

/-- **Theorem K's inequality in the hull variant** (`R_A`, `ρ_A` of LC4 in place of `R*`, `ρ`): no named
hypothesis. -/
theorem IsLexMinimalOptimum.theoremK_hull {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
      (hullRadius A - Metric.diam (A : Set ℝ²) / 2) - hullRho A) ≤ ((unitEdges A).card : ℝ) := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨-, -, -, -, hsub, hball⟩ := hull_facts hne
  exact h.theoremK_of_disc hs hℓ (hsub.trans hball) (fun t ht u hu htu => (s0b_hull ht hu htu).1)

/- ### The arithmetic of the thresholds -/

/-- **Referee sk32's thresholds, as arithmetic.** With `y = D^{1/4}`, `M ≤ 1.0746y²`, `ρ ≤ 1.0367y³ + 0.5571y` and
`0 < ε ≤ 1`: the bracket `3ε²y⁴/64 − M − ρ` is positive once `ε²y ≥ 23.2`, and at least half its main term once
`ε²y ≥ 45.3`. -/
theorem kthm_arith {y ε M ρ : ℝ} (hy : 0 < y) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : M ≤ 10746 / 10000 * y ^ 2) (hρ : ρ ≤ 10367 / 10000 * y ^ 3 + 5571 / 10000 * y) :
    (232 / 10 ≤ ε ^ 2 * y → 0 < 3 * ε ^ 2 * y ^ 4 / 64 - M - ρ) ∧
    (453 / 10 ≤ ε ^ 2 * y → 3 * ε ^ 2 * y ^ 4 / 128 ≤ 3 * ε ^ 2 * y ^ 4 / 64 - M - ρ) := by
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hxy : ε ^ 2 * y ≤ y := by nlinarith [mul_nonneg (sub_nonneg.2 hε2) hy.le]
  have hy3 : 0 ≤ y ^ 3 := by positivity
  constructor
  · intro hx
    have hyy : 232 / 10 ≤ y := le_trans hx hxy
    have h1 : 232 / 10 * y ^ 3 ≤ ε ^ 2 * y * y ^ 3 := mul_le_mul_of_nonneg_right hx hy3
    have hin : (0 : ℝ) < (3 * (232 / 10) / 64 - 10367 / 10000) * y ^ 2 - 10746 / 10000 * y - 5571 / 10000 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hyy) hy.le]
    have h3 := mul_pos hy hin
    have e : 3 * ε ^ 2 * y ^ 4 / 64 = 3 * (ε ^ 2 * y * y ^ 3) / 64 := by ring
    rw [e]
    nlinarith [h3, h1, hM, hρ]
  · intro hx
    have hyy : 453 / 10 ≤ y := le_trans hx hxy
    have h1 : 453 / 10 * y ^ 3 ≤ ε ^ 2 * y * y ^ 3 := mul_le_mul_of_nonneg_right hx hy3
    have hin : (0 : ℝ) ≤ (3 * (453 / 10) / 128 - 10367 / 10000) * y ^ 2 - 10746 / 10000 * y - 5571 / 10000 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hyy) hy.le]
    have h3 := mul_nonneg hy.le hin
    have e : 3 * ε ^ 2 * y ^ 4 / 64 = 3 * (ε ^ 2 * y * y ^ 3) / 64 := by ring
    have e' : 3 * ε ^ 2 * y ^ 4 / 128 = 3 * (ε ^ 2 * y * y ^ 3) / 128 := by ring
    rw [e, e']
    nlinarith [h3, h1, hM, hρ]

/-- With `y ≥ 1` and the same bounds on `M` and `ρ`: the bracket keeps the fraction `1 − τ` of its main term once
`τ·ε²y ≥ 64`. -/
theorem kthm_arith_frac {y ε M ρ τ : ℝ} (hy1 : 1 ≤ y)
    (hM : M ≤ 10746 / 10000 * y ^ 2) (hρ : ρ ≤ 10367 / 10000 * y ^ 3 + 5571 / 10000 * y)
    (hτx : 64 ≤ τ * (ε ^ 2 * y)) :
    (1 - τ) * (3 * ε ^ 2 * y ^ 4 / 64) ≤ 3 * ε ^ 2 * y ^ 4 / 64 - M - ρ := by
  have hy0 : 0 ≤ y := by linarith
  have h2 : y ^ 2 ≤ y ^ 3 := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 hy1)]
  have h1 : y ≤ y ^ 3 := by nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy1), h2]
  have h4 : (0 : ℝ) ≤ 3 * y ^ 3 / 64 := by positivity
  have h3 : 64 * (3 * y ^ 3 / 64) ≤ τ * (ε ^ 2 * y) * (3 * y ^ 3 / 64) := mul_le_mul_of_nonneg_right hτx h4
  nlinarith [h3, h2, h1, hM, hρ]

/-- `0 < ε ≤ 1`, `y > 0`, `y⁴ = D`, `εD ≤ ℓ` and `ε²y ≥ 9` give `ℓ > 8`. -/
theorem kthm_eight_lt {ε D y ℓ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hy : 0 < y) (hy4 : y ^ 4 = D)
    (hεℓ : ε * D ≤ ℓ) (hx : 9 ≤ ε ^ 2 * y) : 8 < ℓ := by
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε21 : ε ^ 2 ≤ 1 := by linarith
  have hxy : ε ^ 2 * y ≤ y := by nlinarith [mul_nonneg (sub_nonneg.2 hε21) hy.le]
  have hy1 : 1 ≤ y := by linarith
  have hy3 : 1 ≤ y ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by positivity : (0 : ℝ) ≤ y ^ 2 + y + 1)]
  have hD0 : 0 ≤ D := by
    rw [← hy4]
    positivity
  have h1 : ε ^ 2 * D ≤ ε * D := mul_le_mul_of_nonneg_right hε2 hD0
  have h2 : 9 * 1 ≤ ε ^ 2 * y * y ^ 3 := mul_le_mul hx hy3 (by norm_num) (by positivity)
  have e : ε ^ 2 * y * y ^ 3 = ε ^ 2 * D := by
    rw [← hy4]
    ring
  linarith

/-- `2√3·Q ≤ π·D²` gives `Q ≤ 0.907·D²` (`π < 3.1416`, `√3 > 1.732`). -/
theorem kthm_frac_le_of_pi {Q D : ℝ} (hQ : 2 * Real.sqrt 3 * Q ≤ Real.pi * D ^ 2) :
    Q ≤ 907 / 1000 * D ^ 2 := by
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  rcases le_or_gt Q 0 with h0 | h0
  · nlinarith
  · nlinarith [mul_pos (sub_pos.2 h3) h0, mul_nonneg (sub_nonneg.2 hpi.le) hD2]

/- ### `FAMILIES:S0` (a) and `P:Theorem 11` in the form used -/

/-- (`Bonnesen`) For an optimal set with `D > 0` and `y = D^{1/4}`: `y > 0`, `y⁴ = D`, `R_A − D/2 ≤ 1.0746·y²`
and `ρ_A ≤ 1.0367·y³ + 0.5571·y` (the hull variant of `FAMILIES:S0` (a), LC4 and LC5). -/
theorem IsOptimal.hull_bounds_quarter (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 0 < Metric.diam (A : Set ℝ²)) :
    0 < Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) ∧
    (Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4)) ^ 4 = Metric.diam (A : Set ℝ²) ∧
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤
      10746 / 10000 * (Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4)) ^ 2 ∧
    hullRho A ≤ 10367 / 10000 * (Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4)) ^ 3 +
      5571 / 10000 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) := by
  have hM := hA.s0a_hull_pos_bon hBon hD
  have hρ := hA.rho_hull_le_rpow_pos hBon l4Area hD
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set ℝ²) := ⟨_, rfl⟩
  rw [← hDd] at hD hM hρ ⊢
  have e1 : Real.sqrt (Real.sqrt D) = D ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD.le]
    norm_num
  have e2 : (D ^ ((1 : ℝ) / 4)) ^ 3 = D ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
    norm_num
  have hs : Real.sqrt D = (D ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [← e1, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h4 : (D ^ ((1 : ℝ) / 4)) ^ 4 = D := by
    have h0 := Real.sq_sqrt hD.le
    rw [hs] at h0
    linear_combination h0
  refine ⟨Real.rpow_pos_of_pos hD _, h4, ?_, ?_⟩
  · have e : Real.sqrt (2 * D / Real.sqrt 3) = Real.sqrt (2 / Real.sqrt 3) * Real.sqrt D := by
      rw [show 2 * D / Real.sqrt 3 = 2 / Real.sqrt 3 * D by ring, Real.sqrt_mul (by positivity)]
    rw [e, hs] at hM
    have hc := s0a_consts.1
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (D ^ ((1 : ℝ) / 4)))
    linarith
  · rw [e2]
    exact hρ

/-- For an optimal `n`-set: `2√3·n·(1 − 4/s(n)) ≤ π·D²`, `s(n) = √(2√3·n/π)` (from `D ≥ s(n) − 2`, LC3). -/
theorem IsOptimal.kthm_n_frac_le {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) :
    2 * Real.sqrt 3 * ((n : ℝ) * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi))) ≤
      Real.pi * Metric.diam (A : Set ℝ²) ^ 2 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hpi := Real.pi_pos
  have hlow := hA.sqrt_sub_two_le_diam
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : 2 ≤ n := hA.1 ▸ two_le_card A hA.2.1
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnn : 0 ≤ 2 * Real.sqrt 3 * n / Real.pi := by positivity
  have hs2 := Real.sq_sqrt hnn
  have hR : 0 ≤ Real.pi * Metric.diam (A : Set ℝ²) ^ 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := ⟨_, rfl⟩
  rw [← hs] at hlow hs2 ⊢
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have h1 : s ^ 2 * Real.pi = 2 * Real.sqrt 3 * n := by
    rw [hs2, div_mul_cancel₀ _ hpi.ne']
  have hs_pos : 0 < s := by
    rcases hs0.eq_or_lt with h0 | h0
    · exfalso
      rw [← h0] at h1
      nlinarith [mul_le_mul_of_nonneg_left hn2R h3.le]
    · exact h0
  rcases le_or_gt s 4 with h4 | h4
  · have ht : 1 - 4 / s ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hs_pos]
      linarith
    have hL : 2 * Real.sqrt 3 * ((n : ℝ) * (1 - 4 / s)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hn0 ht)
    linarith
  · obtain ⟨t, ht⟩ : ∃ t, t = 1 - 4 / s := ⟨_, rfl⟩
    rw [← ht]
    have hts : t * s = s - 4 := by
      rw [ht, sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne']
    have hDs : s ^ 2 * t ≤ Metric.diam (A : Set ℝ²) ^ 2 := by
      have e : s ^ 2 * t = s * (t * s) := by ring
      rw [e, hts]
      nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ s - 2) hlow]
    have e : 2 * Real.sqrt 3 * ((n : ℝ) * t) = Real.pi * (s ^ 2 * t) := by
      linear_combination (-t) * h1
    rw [e]
    exact mul_le_mul_of_nonneg_left hDs hpi.le

/- ### From the bracket to the counts -/

/-- With `ℓ > 8`, `ℓ ≥ εD` and `0 ≤ c ≤` the hull bracket: `(εD/4)·c ≤ |U|` and `(εD/8)·c ≤ |C|`
(`|C| ≥ |U|/2 + 1` is `WALLS2:Z1`'s last sentence in the Factory's weaker form, `card_unitEdges_add_two_le`). -/
theorem IsLexMinimalOptimum.kthm_counts {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) {ε c : ℝ}
    (hεℓ : ε * Metric.diam (A : Set ℝ²) ≤ dist v w) (hc0 : 0 ≤ c)
    (hc : c ≤ 3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
      (hullRadius A - Metric.diam (A : Set ℝ²) / 2) - hullRho A) :
    ε * Metric.diam (A : Set ℝ²) / 4 * c ≤ ((unitEdges A).card : ℝ) ∧
    ε * Metric.diam (A : Set ℝ²) / 8 * c ≤ ((core A).card : ℝ) := by
  have hK := h.theoremK_hull hs hℓ
  have h1 : ε * Metric.diam (A : Set ℝ²) / 4 * c ≤
      (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
        (hullRadius A - Metric.diam (A : Set ℝ²) / 2) - hullRho A) :=
    mul_le_mul (by linarith) hc hc0 (by linarith)
  have hU : ε * Metric.diam (A : Set ℝ²) / 4 * c ≤ ((unitEdges A).card : ℝ) := h1.trans hK
  have hCne : (core A).Nonempty := core_nonempty A h.1.1.2.1
  have h2 := card_unitEdges_add_two_le A h.1.1.2.1.1 h.1.triangleFree hCne
  have h2R : ((unitEdges A).card : ℝ) + 2 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast h2
  exact ⟨hU, by linarith⟩

/- ### The thresholds of the fix -/

/-- **`KCOUNT:Theorem K`'s thresholds (referee sk32's fix), given `Bonnesen`.** `A` lex-minimal, `v → w` an edge of
`conv T` with `ℓ ≥ εD`, `ε > 0`. The bracket `3ℓ²/(64D) − M − ρ` (hull variant) is positive once `ε²D^{1/4} ≥ 23.2`,
and at least `3ε²D/128`, half its main term, once `ε²D^{1/4} ≥ 45.3`. -/
theorem IsLexMinimalOptimum.theoremK_bracket (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) {v w : ℝ²} (hs : IsEdgeT A v w) {ε : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set ℝ²) ≤ dist v w) :
    (232 / 10 ≤ ε ^ 2 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) →
      0 < 3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
        (hullRadius A - Metric.diam (A : Set ℝ²) / 2) - hullRho A) ∧
    (453 / 10 ≤ ε ^ 2 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) →
      3 * ε ^ 2 * Metric.diam (A : Set ℝ²) / 128 ≤
        3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
          (hullRadius A - Metric.diam (A : Set ℝ²) / 2) - hullRho A) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set ℝ²) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le hℓ0 hℓD
  obtain ⟨hy, hy4, hM, hρ⟩ := h.1.1.hull_bounds_quarter hBon hD
  obtain ⟨y, hyd⟩ : ∃ y, y = Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hyd] at hy hy4 hM hρ ⊢
  obtain ⟨M, hMd⟩ : ∃ M, M = hullRadius A - Metric.diam (A : Set ℝ²) / 2 := ⟨_, rfl⟩
  rw [← hMd] at hM ⊢
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set ℝ²) := ⟨_, rfl⟩
  rw [← hDd] at hεℓ hℓD hD hy4 ⊢
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hD]
  have hmain : 3 * ε ^ 2 * D / 64 ≤ 3 * dist v w ^ 2 / (64 * D) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hD)]
    nlinarith [mul_le_mul hεℓ hεℓ (mul_nonneg hε.le hD.le) hℓ0.le]
  obtain ⟨hA1, hA2⟩ := kthm_arith hy hε hε1 hM hρ
  rw [hy4] at hA1 hA2
  constructor
  · intro hx
    linarith [hA1 hx]
  · intro hx
    linarith [hA2 hx]

/-- **`KCOUNT:Theorem K` with the fix's second threshold, given `Bonnesen`.** `A` lex-minimal of `n` points, `v → w`
an edge of `conv T` with `ℓ ≥ εD`, `ε > 0`, and `ε²D^{1/4} ≥ 45.3`. Then `|U| ≥ (3/512)ε³D²`, `|C| ≥ (3/1024)ε³D²`
and `|C| ≥ (ε³/310)·n·(1 − 4/s(n))`, `s(n) = √(2√3·n/π)`. -/
theorem IsLexMinimalOptimum.theoremK_half (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) {v w : ℝ²} (hs : IsEdgeT A v w) {ε : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set ℝ²) ≤ dist v w)
    (hth : 453 / 10 ≤ ε ^ 2 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4)) :
    3 / 512 * ε ^ 3 * Metric.diam (A : Set ℝ²) ^ 2 ≤ ((unitEdges A).card : ℝ) ∧
    3 / 1024 * ε ^ 3 * Metric.diam (A : Set ℝ²) ^ 2 ≤ ((core A).card : ℝ) ∧
    ε ^ 3 / 310 * n * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) ≤ ((core A).card : ℝ) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set ℝ²) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le hℓ0 hℓD
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hD]
  obtain ⟨hy, hy4, -, -⟩ := h.1.1.hull_bounds_quarter hBon hD
  have hℓ8 : 8 < dist v w := kthm_eight_lt hε hε1 hy hy4 hεℓ (by linarith)
  have hbr := (h.theoremK_bracket hBon hs hε hεℓ).2 hth
  have hc0 : 0 ≤ 3 * ε ^ 2 * Metric.diam (A : Set ℝ²) / 128 := by positivity
  obtain ⟨hU, hC⟩ := h.kthm_counts hs hℓ8 hεℓ hc0 hbr
  have hn := h.1.1.kthm_n_frac_le
  have hQ := kthm_frac_le_of_pi hn
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set ℝ²) := ⟨_, rfl⟩
  rw [← hDd] at hU hC hQ ⊢
  have eU : ε * D / 4 * (3 * ε ^ 2 * D / 128) = 3 / 512 * ε ^ 3 * D ^ 2 := by ring
  have eC : ε * D / 8 * (3 * ε ^ 2 * D / 128) = 3 / 1024 * ε ^ 3 * D ^ 2 := by ring
  rw [eU] at hU
  rw [eC] at hC
  refine ⟨hU, hC, ?_⟩
  have hε3 : 0 ≤ ε ^ 3 := by positivity
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = (n : ℝ) * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) := ⟨_, rfl⟩
  rw [← hQd] at hQ
  have e : ε ^ 3 / 310 * n * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) = ε ^ 3 / 310 * Q := by
    rw [hQd]
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hQ hε3, hC, mul_nonneg hε3 (sq_nonneg D)]

/- ### The asymptotic clause and (X_cap) -/

/-- `Y⁴ ≤ y⁴` and `y ≥ 0` give `Y ≤ y`. -/
theorem kthm_le_of_pow_four {y Y : ℝ} (hy : 0 ≤ y) (h : Y ^ 4 ≤ y ^ 4) : Y ≤ y := by
  by_contra hcon
  rw [not_le] at hcon
  have h2 := mul_self_lt_mul_self hy hcon
  have h4 := mul_self_lt_mul_self (mul_self_nonneg y) h2
  nlinarith [h4]

/-- **`KCOUNT:Theorem K` with any fraction of the main term, given `Bonnesen`.** `A` lex-minimal, `v → w` an edge of
`conv T` with `ℓ ≥ εD`, `ε > 0`, `τ ≤ 1` and `τ·ε²D^{1/4} ≥ 64`. Then `|U| ≥ (3/256)(1 − τ)ε³D²` and
`|C| ≥ (3/512)(1 − τ)ε³D²`. -/
theorem IsLexMinimalOptimum.theoremK_frac (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) {v w : ℝ²} (hs : IsEdgeT A v w) {ε τ : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set ℝ²) ≤ dist v w) (hτ1 : τ ≤ 1)
    (hth : 64 ≤ τ * (ε ^ 2 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4))) :
    3 / 256 * (1 - τ) * ε ^ 3 * Metric.diam (A : Set ℝ²) ^ 2 ≤ ((unitEdges A).card : ℝ) ∧
    3 / 512 * (1 - τ) * ε ^ 3 * Metric.diam (A : Set ℝ²) ^ 2 ≤ ((core A).card : ℝ) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set ℝ²) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le hℓ0 hℓD
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    linarith [mul_lt_mul_of_pos_right hcon hD]
  obtain ⟨hy, hy4, hM, hρ⟩ := h.1.1.hull_bounds_quarter hBon hD
  have hx0 : 0 ≤ ε ^ 2 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) := mul_nonneg (sq_nonneg ε) hy.le
  have hx64 : 64 ≤ ε ^ 2 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) := by
    linarith [mul_nonneg (sub_nonneg.2 hτ1) hx0]
  have hℓ8 : 8 < dist v w := kthm_eight_lt hε hε1 hy hy4 hεℓ (by linarith)
  have hε21 : ε ^ 2 ≤ 1 := by
    have h5 := mul_le_mul hε1 hε1 hε.le (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hy1 : 1 ≤ Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) := by
    linarith [mul_nonneg (sub_nonneg.2 hε21) hy.le]
  have hfr := kthm_arith_frac hy1 hM hρ hth
  rw [hy4] at hfr
  have hmain : 3 * ε ^ 2 * Metric.diam (A : Set ℝ²) / 64 ≤
      3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hD)]
    linarith [mul_le_mul hεℓ hεℓ (mul_nonneg hε.le hD.le) hℓ0.le]
  have hc0 : 0 ≤ (1 - τ) * (3 * ε ^ 2 * Metric.diam (A : Set ℝ²) / 64) :=
    mul_nonneg (by linarith) (by positivity)
  obtain ⟨hU, hC⟩ := h.kthm_counts hs hℓ8 hεℓ hc0 (by linarith)
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set ℝ²) := ⟨_, rfl⟩
  rw [← hDd] at hU hC ⊢
  have eU : ε * D / 4 * ((1 - τ) * (3 * ε ^ 2 * D / 64)) = 3 / 256 * (1 - τ) * ε ^ 3 * D ^ 2 := by ring
  have eC : ε * D / 8 * ((1 - τ) * (3 * ε ^ 2 * D / 64)) = 3 / 512 * (1 - τ) * ε ^ 3 * D ^ 2 := by ring
  rw [eU] at hU
  rw [eC] at hC
  exact ⟨hU, hC⟩

/-- For `ε, η > 0` there is `N` with `s(n) ≥ 8/η` and `s(n) ≥ (128/(ε²η))⁴ + 2` for every `n ≥ N`,
`s(n) = √(2√3·n/π)`. -/
theorem kthm_exists_N {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 8 / η ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) ∧
      (128 / (ε ^ 2 * η)) ^ 4 + 2 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = 128 / (ε ^ 2 * η) := ⟨_, rfl⟩
  rw [← hYd]
  have hY0 : 0 < Y := by
    rw [hYd]
    positivity
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = max (8 / η) (Y ^ 4 + 2) := ⟨_, rfl⟩
  have hK1 : 8 / η ≤ K := by
    rw [hKd]
    exact le_max_left _ _
  have hK2 : Y ^ 4 + 2 ≤ K := by
    rw [hKd]
    exact le_max_right _ _
  have hK0 : 0 < K := by linarith [pow_pos hY0 4]
  refine ⟨Nat.ceil (K ^ 2), fun n hn => ?_⟩
  have hnK : K ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsK : K ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
    rw [Real.le_sqrt' hK0, le_div_iff₀ hpi0]
    linarith [mul_le_mul_of_nonneg_right hnK hpi0.le,
      mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ 2 * Real.sqrt 3 - Real.pi)]
  exact ⟨hK1.trans hsK, hK2.trans hsK⟩

/-- (`Bonnesen`) `KCOUNT:Theorem K` with the fraction `1 − η/2`, once `s(n) ≥ (128/(ε²η))⁴ + 2`:
`|C| ≥ (3/512)(1 − η/2)ε³D²`. -/
theorem IsLexMinimalOptimum.theoremK_frac_of_large (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) {v w : ℝ²} (hs : IsEdgeT A v w) {ε η : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set ℝ²) ≤ dist v w) (hη : 0 < η) (hη1 : η ≤ 1)
    (hsY : (128 / (ε ^ 2 * η)) ^ 4 + 2 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) :
    3 / 512 * (1 - η / 2) * ε ^ 3 * Metric.diam (A : Set ℝ²) ^ 2 ≤ ((core A).card : ℝ) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set ℝ²) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le hℓ0 hℓD
  obtain ⟨hy, hy4, -, -⟩ := h.1.1.hull_bounds_quarter hBon hD
  have hlow := h.1.1.sqrt_sub_two_le_diam
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = 128 / (ε ^ 2 * η) := ⟨_, rfl⟩
  rw [← hYd] at hsY
  have hne : ε ^ 2 * η ≠ 0 := by positivity
  have hYη : η * (ε ^ 2 * Y) = 128 := by
    rw [hYd, show η * (ε ^ 2 * (128 / (ε ^ 2 * η))) = 128 / (ε ^ 2 * η) * (ε ^ 2 * η) by ring,
      div_mul_cancel₀ _ hne]
  have hyY : Y ≤ Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) :=
    kthm_le_of_pow_four hy.le (by rw [hy4]; linarith)
  have hηε : 0 ≤ η * ε ^ 2 := mul_nonneg hη.le (sq_nonneg ε)
  have hth : 64 ≤ η / 2 * (ε ^ 2 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4)) := by
    linarith [mul_le_mul_of_nonneg_left hyY hηε]
  exact (h.theoremK_frac hBon hs hε hεℓ (by linarith) hth).2

/-- `s ≥ 8/η`, `η > 0` give `1 − η/2 ≤ 1 − 4/s`. -/
theorem kthm_frac_ge {η s : ℝ} (hη : 0 < η) (hs8 : 8 / η ≤ s) : 1 - η / 2 ≤ 1 - 4 / s := by
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos (by norm_num) hη) hs8
  have h8 := (div_le_iff₀ hη).1 hs8
  have h10 : 4 / s ≤ η / 2 := by
    rw [div_le_iff₀ hs_pos]
    linarith
  linarith

/-- The last step of the asymptotic clause, as arithmetic: with `a = 1 − η/2 ≤ t`, `n·t ≤ 0.907·D²` and
`(3/512)·a·ε³D² ≤ C`: `(ε³/155)·n·(1 − η) ≤ C`. -/
theorem kthm_asym_arith {ε η nR t D C : ℝ} (hε : 0 < ε) (hη1 : η < 1) (hn0 : 0 ≤ nR)
    (hat : 1 - η / 2 ≤ t) (hQ : nR * t ≤ 907 / 1000 * D ^ 2)
    (hC : 3 / 512 * (1 - η / 2) * ε ^ 3 * D ^ 2 ≤ C) :
    ε ^ 3 / 155 * nR * (1 - η) ≤ C := by
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = 1 - η / 2 := ⟨_, rfl⟩
  rw [← had] at hat hC
  have ha0 : 0 ≤ a := by
    rw [had]
    linarith
  have s1 : 1 - η ≤ a * a := by
    rw [had]
    linarith [sq_nonneg η]
  have s2 : a * a ≤ a * t := mul_le_mul_of_nonneg_left hat ha0
  have s3 : nR * (1 - η) ≤ nR * (a * t) := mul_le_mul_of_nonneg_left (s1.trans s2) hn0
  have s4 : a * (nR * t) ≤ a * (907 / 1000 * D ^ 2) := mul_le_mul_of_nonneg_left hQ ha0
  have hε3 : 0 ≤ ε ^ 3 := pow_nonneg hε.le 3
  have s5 : nR * (1 - η) ≤ 907 / 1000 * a * D ^ 2 := by linarith
  have s6 := mul_le_mul_of_nonneg_left s5 hε3
  have s7 : 0 ≤ a * ε ^ 3 * D ^ 2 := mul_nonneg (mul_nonneg ha0 hε3) (sq_nonneg D)
  linarith

/-- **`KCOUNT:Theorem K`, second clause, given `Bonnesen`.** For every `ε > 0` and `η > 0` there is `N` such that
every lex-minimal optimum `A` of `n ≥ N` points with an edge of `conv T` of length at least `εD` has
`|C| ≥ (ε³/155)·n·(1 − η)`. -/
theorem theoremK_asymptotic (hBon : Bonnesen) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsLexMinimalOptimum n A → ∀ v w : ℝ², IsEdgeT A v w →
      ε * Metric.diam (A : Set ℝ²) ≤ dist v w → ε ^ 3 / 155 * n * (1 - η) ≤ ((core A).card : ℝ) := by
  rcases le_or_gt 1 η with hη1 | hη1
  · refine ⟨0, fun n _ A _ v w _ _ => ?_⟩
    have h1 : ε ^ 3 / 155 * (n : ℝ) * (1 - η) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h2 : (0 : ℝ) ≤ ((core A).card : ℝ) := Nat.cast_nonneg _
    linarith
  · obtain ⟨N, hN⟩ := kthm_exists_N hε hη
    refine ⟨N, fun n hn A h v w hs hεℓ => ?_⟩
    obtain ⟨hs8, hsY⟩ := hN n hn
    have hC := h.theoremK_frac_of_large hBon hs hε hεℓ hη hη1.le hsY
    have hQ := kthm_frac_le_of_pi h.1.1.kthm_n_frac_le
    exact kthm_asym_arith hε hη1 (Nat.cast_nonneg n) (kthm_frac_ge hη hs8) hQ hC

/-- **(X_cap), given `Bonnesen`.** For every `ε > 0` there is `N` such that a lex-minimal optimum of `n ≥ N` points
whose core has fewer than `(ε³/310)·n` points has every edge of `conv T` shorter than `εD`. -/
theorem xcap_of_core_lt (hBon : Bonnesen) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsLexMinimalOptimum n A →
      ((core A).card : ℝ) < ε ^ 3 / 310 * n → ∀ v w : ℝ², IsEdgeT A v w →
        dist v w < ε * Metric.diam (A : Set ℝ²) := by
  obtain ⟨N, hN⟩ := theoremK_asymptotic hBon hε (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨N, fun n hn A h hC v w hs => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := hN n hn A h v w hs hcon
  have e : ε ^ 3 / 155 * (n : ℝ) * (1 - 1 / 2) = ε ^ 3 / 310 * n := by ring
  rw [e] at h1
  linarith

end Erdos99Lean
