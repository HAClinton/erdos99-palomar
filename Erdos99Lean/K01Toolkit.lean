module

public import Erdos99Lean.DiamBounds
public import Erdos99Lean.PolyPerimeter

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC8: `KCOUNT:K0.1` with Barbier and monotonicity discharged

Workspace file `data/erdos-99/lean/Erdos99Lean/K01Toolkit.lean` (Lean push LC8, 2026-12-14).

## Rows proposed (the registry holds the reviewed verdict)

* `KCOUNT:K0.1` G3(o) ⇒ (H) (with M2), as a composition: LC1's `isCaseH_of_lexMin_seq` with `DiamUpper` discharged by
  LC3 (`DiamBounds.lean`) and now `BarbierBound`, `PerimeterMono` discharged by `PolyPerimeter.lean`. Five named
  hypotheses remain: `Z4aCount` (`WALLS2:Z4(a)`), `Z5Rim` (`WALLS2:Z5` (ii)), `K5Outer` (`KCOUNT:§K5` item 3),
  `RattlersPerFace` (`SCOPE:§2.4`), `Isoperimetric` (classical). PARTLY: the composition, not the inputs.

## Credit

LC1's `isCaseH_of_lexMin_seq` and `caseH_of_not_G3oLex` (`CaseH.lean`), LC3's `diamUpper` (`DiamBounds.lean`), this
push's `barbierBound` and `perimeterMono` (`PolyPerimeter.lean`).

## Theorems, in plain words

* `isCaseH_of_lexMin_seq_LC8`: under the five named hypotheses above, every sequence of lex-minimal optima `A k` of
  sizes `ν k → ∞` with `|C(A k)|/ν k → 0` is in case (H).
* `caseH_of_not_G3oLex_LC8`: under the same five, if G3(o) fails for lex-minimal optima there is such a sequence in
  case (H).

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

/-- **`KCOUNT:K0.1` as a composition, with five named hypotheses.** -/
theorem isCaseH_of_lexMin_seq_LC8 (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric)
    {ν : ℕ → ℕ} {A : ℕ → Finset ℝ²} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq hZ4 hZ5 hK5 diamUpper hRF hIso barbierBound perimeterMono hν hA hδ

/-- LC1's `caseH_of_not_G3oLex` with `DiamUpper`, `BarbierBound` and `PerimeterMono` discharged. -/
theorem caseH_of_not_G3oLex_LC8 (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex hZ4 hZ5 hK5 diamUpper hRF hIso barbierBound perimeterMono hG

end Erdos99Lean
