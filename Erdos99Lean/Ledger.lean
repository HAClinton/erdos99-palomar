module

public import Erdos99Lean.WalkCount

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 16: route L's ledger arithmetic, given the count

Workspace file `data/erdos-99/lean/Erdos99Lean/Ledger.lean` (stage 3, push 16, 2026-12-06).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The ledger is the G2 pockets board's: NUMBER_THEORY's N4 and N5, ALGEBRA's Proposition N₁ and Theorem P
(`data/erdos-99/g2/pboard/`), as referee LR reviewed and fixed them (`g2/pboard/review/lr/lr_notes.md` §4, §10.3: a₂'s
constant with C_2 = 95002.9, at most 11938, and Proposition N₁ (δ) with the hinge form, `c_b ≥ q_b + 0.45·D − 1`).
Its design is N. Stewart's, as the Factory formalizes it in the finite-multiplicity class (credited per LR §6; the
names are in this push's report, `data/erdos-99/lean/LEDGER.md` §5). The walk form is the board's and referee sk58's
(`WalkCount.lean`); the count is push 15's. **Nothing here is new mathematics:** this file is the arithmetic only,
every prose step of the ledger a named field of `LedgerCensus` or of `LedgerCensus.MantelSplit`.

## Rows proposed (the registry holds the reviewed verdict)

* `PBOARD:L2 ledger (given the count)` (CONFIRMED (fix)): **PARTLY, the arithmetic**: `LedgerCensus.ledger_a`,
  `LedgerCensus.ledger_b`, `LedgerCensus.ledger_c`, `LedgerCensus.ledger_d`, `LedgerCensus.nbay_le` and the clause for
  `X ≤ D/20`, `LedgerCensus.small_excess`, each from the census's fields. The fields stand for the rows the prose
  cites (`PBOARD:NT-N1 length lemma`, `PBOARD:NT-N2 unit hull edges`, `PBOARD:NT-N3`, `PBOARD:ALG-U⁺ (hinge form)`,
  `DEFECTS:D1`, `DEFECTS:D4`, `DEFECTS:D8`, Hopf and Pannwitz, `G2:Fact O`), none of which is proved here.
* `PBOARD:L3 size (given the count)` (CONFIRMED): **PARTLY, the arithmetic of N5 (a) and (b)**:
  `LedgerCensus.size_linear`, `LedgerCensus.size_mantel`, and `LedgerCensus.size_explicit`, the bound
  `|K| ≤ 64·X² + E` with the o(D²) written out as the explicit term E. The step from E to o(D²) (η := D^(−1/5)) and
  N5 (c) are not here.
* Two fields are Lean-checked at every lex-minimal optimum: the count (`IsLexMinimalOptimum.ledger_count`, push 15's
  `IsLexMinimalOptimum.ellOut_add_excessB_le` in real form) and the walk form (`IsLexMinimalOptimum.ledger_walk`,
  `IsLexMinimalOptimum.walk_form` in real form).
* LR's fixed constants, as roundings Lean checks: `ledger_ends_N2` (at most 11938), `ledger_ends_a2` (59690),
  `ledger_ends_gamma` (2400), `ledger_coupled_a2` (C_2 = 95002.9 gives 9.5003·10⁸·√D).

## Definitions

* `ledgerA0 D = 20400·√D + 11938`, `ledgerA2 D = 9.5003·10⁸·√D + 59690`, `ledgerED D = 8160·√D + 2404`,
  `ledgerAEta D η = (2040·√D + 597)/η` (LR §4, NUMBER_THEORY N5 (b), ALGEBRA Theorem P).
* `LedgerCensus`: the numbers of one component K = C of diameter D (walks by length, bays, ribbons, cells) and the
  prose steps as fields. `LedgerCensus.MantelSplit`: the split of the cells for N5 (b) at one η.

## Theorems, in plain words

* `pi_lt_ledger`: `π < 3927/1250 = 3.1416` (Mathlib's bound).
* `ledger_ends_N2`: fewer than `2·47.5·πD/(D/20)` ribbons, two ends each, give at most 11938 ends.
* `ledger_ends_a2`: fewer than `2·47.5·πD/(D/100)` ribbons, two ends each, give at most 59690 ends.
* `ledger_ends_gamma`: fewer than `2·47.5·πD/(D/8)` ribbons number at most 2400.
* `ledger_coupled_a2`: `C_2·D^(5/2)/T²` with `C_2 = 95002.9`, `T = D/100` is at most `9.5003·10⁸·√D`.
* `IsLexMinimalOptimum.ledger_count`, `IsLexMinimalOptimum.ledger_walk`: the count and the walk form, in ℝ.
* `LedgerCensus.nbay_le`: `N_bay ≤ 20π`.
* `LedgerCensus.ledger_a`: `S_mid + (P_bay − |𝓢|) ≤ a₀ + 4X + 2N_bay` (N4 (a)).
* `LedgerCensus.ledger_b`: `n_2 ≤ a₂ + 5X + (P_bay − |𝓢|)` (N4 (b)).
* `LedgerCensus.ledger_c`: `|𝓞| ≤ 2a₀ + a₂ + 16X + 3N_bay` (N4 (c)).
* `LedgerCensus.ledger_d`: `m ≤ |𝓢| + 2a₀ + a₂ + 14X + 3N_bay` (N4 (d)).
* `LedgerCensus.giant_bound`: `|𝒢|·(0.45·D − 3) + rest ≤ 4X + E_D` (Theorem P (a) with the hinge form).
* `LedgerCensus.small_excess`: if `D ≥ 33000²` and `X ≤ D/20` then `𝒢 = ∅`, `𝓢 = ∅` and
  `Σ_{c≥3} (c − 2)·n_c ≤ 4X + E_D` (the clause of `PBOARD:L2` for `X ≤ D/20`; Theorem P (b)).
* `LedgerCensus.ribbons_le`: the ribbons number at most `m + 2X`.
* `LedgerCensus.size_linear`: `|K| ≤ |𝓞|·(m + 2X) + 2m + X` and
  `|K| ≤ (16X + 2a₀ + a₂ + 189)·(πD + 2X) + 2πD + X` (N5 (a)).
* `LedgerCensus.MantelSplit.nBig_le`: the long ribbons number at most `|𝓞| + a_η`.
* `LedgerCensus.size_mantel`: `|K| ≤ (|𝓞| + a_η)²/4 + ηD·(m + 2X) + 2m + X` (N5 (b)).
* `LedgerCensus.size_explicit`: `|K| ≤ 64·X² + (8X·B + B²/4 + ηD·(πD + 2X) + 2πD + X)` with
  `B = 2a₀ + a₂ + 189 + a_η` (L3's size bound, its o(D²) written out).

Namespaces: everything here is `Erdos99Lean`. Dialect: the site checker's (`context/checker-rules.md`); stage 3 is
private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

-- LR's constants

/-- `a₀ = 20400·√D + 11938` (`PBOARD:NT-N2 unit hull edges`, LR's fix: at most 11938). -/
noncomputable def ledgerA0 (D : ℝ) : ℝ := 20400 * Real.sqrt D + 11938

/-- `a₂ = 9.5003·10⁸·√D + 59690` (NUMBER_THEORY N4 (b), LR's fix: `C_2 = 95002.9`). -/
noncomputable def ledgerA2 (D : ℝ) : ℝ := 950030000 * Real.sqrt D + 59690

/-- `E_D = 8160·√D + 2404` (ALGEBRA Theorem P). -/
noncomputable def ledgerED (D : ℝ) : ℝ := 8160 * Real.sqrt D + 2404

/-- `a_η = (2040·√D + 597)/η` (NUMBER_THEORY N5 (b)). -/
noncomputable def ledgerAEta (D η : ℝ) : ℝ := (2040 * Real.sqrt D + 597) / η

/-- `π < 3.1416` (Mathlib's `Real.pi_lt_d4`), as a fraction. -/
theorem pi_lt_ledger : Real.pi < 3927 / 1250 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)

/-- **At most 11938** (`PBOARD:NT-N2`, LR's fix): fewer than `2·47.5·πD/(D/20)` ribbons with more than `D/20` bad
cells, two ends each. -/
theorem ledger_ends_N2 {D : ℝ} (hD : 0 < D) (r : ℕ) (hr : (r : ℝ) * (D / 20) < 2 * (95 / 2) * Real.pi * D) :
    2 * r ≤ 11938 := by
  have hpi := pi_lt_ledger
  have h1 : (r : ℝ) < 1900 * Real.pi := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hD.le
    linarith
  have h2 : (r : ℝ) < 5970 := by linarith
  have h3 : r < 5970 := by exact_mod_cast h2
  omega

/-- **59690** (NUMBER_THEORY N4 (b)): fewer than `2·47.5·πD/(D/100)` ribbons, two ends each. -/
theorem ledger_ends_a2 {D : ℝ} (hD : 0 < D) (r : ℕ) (hr : (r : ℝ) * (D / 100) < 2 * (95 / 2) * Real.pi * D) :
    2 * r ≤ 59690 := by
  have hpi := pi_lt_ledger
  have h1 : (r : ℝ) < 9500 * Real.pi := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hD.le
    linarith
  have h2 : (r : ℝ) < 29846 := by linarith
  have h3 : r < 29846 := by exact_mod_cast h2
  omega

/-- **2400** (ALGEBRA Proposition N₁ (γ)): fewer than `2·47.5·πD/(D/8)` ribbons. -/
theorem ledger_ends_gamma {D : ℝ} (hD : 0 < D) (r : ℕ) (hr : (r : ℝ) * (D / 8) < 2 * (95 / 2) * Real.pi * D) :
    r ≤ 2400 := by
  have hpi := pi_lt_ledger
  have h1 : (r : ℝ) < 760 * Real.pi := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hD.le
    linarith
  have h2 : (r : ℝ) < 2400 := by linarith
  have h3 : r < 2400 := by exact_mod_cast h2
  omega

/-- **`C_2 = 95002.9` gives `9.5003·10⁸·√D`** (NUMBER_THEORY N4 (b), LR's fix): at most `C_2·D^(5/2)/T²` T-coupled
walks with `T = D/100`. -/
theorem ledger_coupled_a2 {D : ℝ} (hD : 0 < D) (t : ℝ)
    (ht : t * (D / 100) ^ 2 ≤ 950029 / 10 * (D ^ 2 * Real.sqrt D)) : t ≤ 950030000 * Real.sqrt D := by
  have hs := Real.sqrt_nonneg D
  have hD2 : 0 < D ^ 2 := by positivity
  have h1 : t ≤ 950029000 * Real.sqrt D := by
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_right hc hD2
    nlinarith
  linarith

-- The count and the walk form in ℝ, at every lex-minimal optimum

/-- The count (`G2BOARD:S-C9`, push 15's `IsLexMinimalOptimum.ellOut_add_excessB_le`), in ℝ. -/
theorem IsLexMinimalOptimum.ledger_count {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    (ellOut (core A) : ℝ) + (excessB (core A) : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) := by
  have h := hA.ellOut_add_excessB_le
  have h' := (Int.cast_le (R := ℝ)).2 h
  push_cast at h'
  linarith

/-- The walk form (`PBOARD:L1 walk form`, `IsLexMinimalOptimum.walk_form`), in ℝ. -/
theorem IsLexMinimalOptimum.ledger_walk {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    (excessB (core A) : ℝ) + ∑ k ∈ Finset.Icc 3 (ellOut (core A)), ((k : ℝ) - 2) * (walkNum A k : ℝ) +
      2 * (((edgesT A).card : ℝ) - ((diamEdges A).card : ℝ)) ≤ (walkNum A 1 : ℝ) := by
  have h := hA.walk_form
  have h' := (Int.cast_le (R := ℝ)).2 h
  push_cast at h'
  linarith

-- The census

/-- **Route L's census of one component** K = C (LR §4; NUMBER_THEORY N4, N5; ALGEBRA Proposition N₁ and Theorem P):
the numbers, and each prose step of the ledger as a named field. Counts are real numbers; `D` is the diameter. -/
structure LedgerCensus where
  /-- the diameter -/
  D : ℝ
  /-- the face excess -/
  X : ℝ
  /-- the walks (hull vertices of K) -/
  m : ℝ
  /-- the diameter pairs, `|Δ|` -/
  nDiam : ℝ
  /-- the length of the outer walk -/
  L : ℝ
  /-- the walks of length 1 (unit hull edges) -/
  n1 : ℝ
  /-- the walks of length 2 -/
  n2 : ℝ
  /-- `S_mid = Σ_{3 ≤ c ≤ D/10} (c − 2)·n_c` -/
  Smid : ℝ
  /-- the walks with `3 ≤ c ≤ D/10` -/
  Nmid : ℝ
  /-- `P_bay`: the sides of the bays (walks longer than `D/10`) -/
  Pbay : ℝ
  /-- the bays -/
  Nbay : ℝ
  /-- `Σ_{c ≥ 3} (c − 2)·n_c` -/
  W3 : ℝ
  /-- `|𝓢|`: through ribbons of fewer than `D/10` cells from unit hull edges -/
  nS : ℝ
  /-- `|𝓞|`: the other ribbons -/
  nO : ℝ
  /-- the pool sides (ends of ribbons on bounded faces of length at least 5) -/
  ps : ℝ
  /-- the ribbons -/
  nR : ℝ
  /-- `|K|` -/
  nK : ℝ
  /-- the cells -/
  cells : ℝ
  /-- Proposition N₁'s split of the unit hull edges: (α) not through, (β) both ends unit, (γ) long, (δ) feeders -/
  nPool : ℝ
  nBoth : ℝ
  nLong : ℝ
  nFeed : ℝ
  /-- the giant pockets `𝒢` (walk indices), their lengths and their feeders `q_b` -/
  giant : Finset ℕ
  cw : ℕ → ℝ
  qf : ℕ → ℝ
  /-- `Σ_{k ∉ 𝒢, c_k ≥ 3} (c_k − 2)` -/
  rest : ℝ
  /-- NUMBER_THEORY N4 (b)'s split of the walks of length 2 -/
  n2Coupled : ℝ
  n2Pool : ℝ
  n2Bad : ℝ
  n2Far : ℝ
  rBad2 : ℕ
  hD : 0 < D
  hX : 0 ≤ X
  hn1 : 0 ≤ n1
  hn2 : 0 ≤ n2
  hSmid : 0 ≤ Smid
  hNmid : 0 ≤ Nmid
  hNbay : 0 ≤ Nbay
  hS : 0 ≤ nS
  hO : 0 ≤ nO
  /-- the count `L + X ≤ 2|Δ|` (`G2BOARD:S-C9`; Lean: `IsLexMinimalOptimum.ledger_count`) -/
  count : L + X ≤ 2 * nDiam
  /-- the walk form (`PBOARD:L1 walk form`; Lean: `IsLexMinimalOptimum.ledger_walk`) -/
  walk : X + W3 + 2 * (m - nDiam) ≤ n1
  /-- Hopf and Pannwitz, `|Δ| ≤ m` (classical; the vendored `Erdos99.diamPairs_card_le_hullVertices` bounds `|Δ|`
  by the hull vertices; the bridge to `m` is not written) -/
  hopf : nDiam ≤ m
  /-- `m ≤ πD` (N4 (a)'s proof: `2m ≤ 2πD`) -/
  mPi : m ≤ Real.pi * D
  /-- `L = Σ c_k` sorted by length (`G2:Fact O`; N4 (c)) -/
  lenSplit : L = n1 + 2 * n2 + Smid + 2 * Nmid + Pbay
  /-- every walk has a length at least 1 (N4 (d)) -/
  walkSplit : m = n1 + n2 + Nmid + Nbay
  /-- a bay has more than `D/10 ≥ 3` sides, so it sits in `W3` -/
  excessSplit : W3 = Smid + (Pbay - 2 * Nbay)
  /-- `c − 2 ≥ 1` for `c ≥ 3` -/
  midLe : Nmid ≤ Smid
  /-- a bay has more than `D/10` sides -/
  baySides : Nbay * (D / 10) ≤ Pbay
  /-- the pool sides, `ps ≤ 5X` (`DEFECTS:D1`) -/
  pools : ps ≤ 5 * X
  /-- `PBOARD:NT-N2 unit hull edges` (b) -/
  nt2 : n1 ≤ ledgerA0 D + 5 * X + nS
  /-- N4 (b): a walk of length 2 is T-coupled, or has an edge whose ribbon is not through, has many bad cells, or is
  short and ends in a bay -/
  n2Split : n2 ≤ n2Coupled + n2Pool + n2Bad + n2Far
  /-- `DEFECTS:D8` (a) with `C_2 = 95002.9`, `T = D/100` -/
  n2CoupledLe : n2Coupled * (D / 100) ^ 2 ≤ 950029 / 10 * (D ^ 2 * Real.sqrt D)
  /-- not a through ribbon: an end on a pool side -/
  n2PoolLe : n2Pool ≤ ps
  /-- at least `2T` cells, more than `T` bad: two ends on each of `rBad2` ribbons -/
  n2BadLe : n2Bad ≤ 2 * (rBad2 : ℝ)
  /-- `B_K < 47.5·πD` and a bad cell lies on two ribbons (`DEFECTS:D4` (a), (f)) -/
  rBad2Lt : (rBad2 : ℝ) * (D / 100) < 2 * (95 / 2) * Real.pi * D
  /-- fewer than `2T` cells: `PBOARD:NT-N1 length lemma` at `c_a = 2` and `PBOARD:NT-N2` (a) -/
  n2FarLe : n2Far ≤ Pbay - nS
  /-- each ribbon has two ends (`DEFECTS:D4` (a)) -/
  ribbonEnds : 2 * nO = L + ps - 2 * nS
  /-- the ribbons, two ends each -/
  ribbons : 2 * nR = L + ps
  /-- `NONPRODUCT:N6` (a) -/
  sizeCells : nK ≤ cells + 2 * m + X - 2
  /-- every cell has a ribbon in `𝓞` (`PBOARD:NT-N3`) and lies on two ribbons (`DEFECTS:D4` (a)) -/
  cellsLin : cells ≤ nO * nR
  /-- Proposition N₁: the four kinds of unit hull edges -/
  unitSplit : n1 ≤ nPool + nBoth + nLong + nFeed
  /-- (α), `DEFECTS:D1` -/
  poolLe : nPool ≤ 5 * X
  /-- (β), `SCOPE_PC:PC-A` -/
  bothLe : nBoth ≤ 4
  /-- (γ), `DEFECTS:D8` (b) at `c = 1` and `DEFECTS:D4` (f) -/
  longLe : nLong ≤ 8160 * Real.sqrt D + 2400
  /-- (δ): the feeders of the giant pockets -/
  feedEq : nFeed = ∑ b ∈ giant, qf b
  /-- (δ) with `PBOARD:ALG-U⁺ (hinge form)` (LR's fix): `c_b ≥ q_b + 0.45·D − 1` -/
  giantLen : ∀ b ∈ giant, qf b + 45 / 100 * D - 1 ≤ cw b
  /-- the walks of `𝒢` have length at least 3, so they sit in `W3` -/
  giantSplit : W3 = ∑ b ∈ giant, (cw b - 2) + rest
  restNonneg : 0 ≤ rest
  /-- a ribbon of `𝓢` starts at a feeder edge (it ends in a bay, `PBOARD:NT-N2` (a)) -/
  sFeed : nS ≤ nFeed

namespace LedgerCensus

/-- **`N_bay ≤ 20π`** (NUMBER_THEORY N4 (a)). -/
theorem nbay_le (h : LedgerCensus) : h.Nbay ≤ 20 * Real.pi := by
  have hD := h.hD
  have hP : h.Pbay ≤ 2 * Real.pi * h.D := by
    linarith [h.lenSplit, h.count, h.hopf, h.mPi, h.hX, h.hn1, h.hn2, h.hSmid, h.hNmid]
  by_contra hc
  rw [not_le] at hc
  have := mul_lt_mul_of_pos_right hc hD
  linarith [h.baySides]

/-- **N4 (a)**: `S_mid + (P_bay − |𝓢|) ≤ a₀ + 4X + 2N_bay`. -/
theorem ledger_a (h : LedgerCensus) : h.Smid + (h.Pbay - h.nS) ≤ ledgerA0 h.D + 4 * h.X + 2 * h.Nbay := by
  linarith [h.walk, h.excessSplit, h.hopf, h.nt2]

/-- **N4 (b)**: `n_2 ≤ a₂ + 5X + (P_bay − |𝓢|)`. -/
theorem ledger_b (h : LedgerCensus) : h.n2 ≤ ledgerA2 h.D + 5 * h.X + (h.Pbay - h.nS) := by
  have h1 := ledger_coupled_a2 h.hD h.n2Coupled h.n2CoupledLe
  have h2 := ledger_ends_a2 h.hD h.rBad2 h.rBad2Lt
  have h3 : (2 * h.rBad2 : ℝ) ≤ 59690 := by exact_mod_cast h2
  unfold ledgerA2
  linarith [h.n2Split, h.n2PoolLe, h.pools, h.n2BadLe, h.n2FarLe]

/-- **N4 (c)**: `|𝓞| ≤ 2a₀ + a₂ + 16X + 3N_bay`. -/
theorem ledger_c (h : LedgerCensus) : h.nO ≤ 2 * ledgerA0 h.D + ledgerA2 h.D + 16 * h.X + 3 * h.Nbay := by
  linarith [h.ledger_a, h.ledger_b, h.nt2, h.ribbonEnds, h.lenSplit, h.midLe, h.pools]

/-- **N4 (d)**: `m ≤ |𝓢| + 2a₀ + a₂ + 14X + 3N_bay`. -/
theorem ledger_d (h : LedgerCensus) : h.m ≤ h.nS + 2 * ledgerA0 h.D + ledgerA2 h.D + 14 * h.X + 3 * h.Nbay := by
  linarith [h.ledger_a, h.ledger_b, h.nt2, h.walkSplit, h.midLe]

/-- **Theorem P (a) with the hinge form**: `|𝒢|·(0.45·D − 3) + rest ≤ 4X + E_D`. -/
theorem giant_bound (h : LedgerCensus) :
    (h.giant.card : ℝ) * (45 / 100 * h.D - 3) + h.rest ≤ 4 * h.X + ledgerED h.D := by
  have h1 : ∑ b ∈ h.giant, (h.qf b + (45 / 100 * h.D - 3)) ≤ ∑ b ∈ h.giant, (h.cw b - 2) :=
    Finset.sum_le_sum (fun b hb => by linarith [h.giantLen b hb])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  unfold ledgerED
  linarith [h.walk, h.hopf, h.giantSplit, h.unitSplit, h.poolLe, h.bothLe, h.longLe, h.feedEq]

/-- **The clause of `PBOARD:L2` for `X ≤ D/20`** (Theorem P (b)): for `D ≥ 33000²`, `𝒢 = ∅`, `𝓢 = ∅` and
`Σ_{c≥3} (c − 2)·n_c ≤ 4X + 8160·√D + 2404`. -/
theorem small_excess (h : LedgerCensus) (hD : (33000 : ℝ) ^ 2 ≤ h.D) (hX : h.X ≤ h.D / 20) :
    h.giant = ∅ ∧ h.nS = 0 ∧ h.W3 ≤ 4 * h.X + ledgerED h.D := by
  have hs : (33000 : ℝ) ≤ Real.sqrt h.D := by
    have h1 := Real.sqrt_le_sqrt hD
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hsq : Real.sqrt h.D ^ 2 = h.D := Real.sq_sqrt h.hD.le
  have hgap : 4 * h.X + ledgerED h.D < 45 / 100 * h.D - 3 := by
    unfold ledgerED
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hs)]
  have hG := h.giant_bound
  have hr := h.restNonneg
  have hpos : 0 < 45 / 100 * h.D - 3 := by nlinarith [h.hX]
  have hc : (h.giant.card : ℝ) < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hpos.le
    linarith
  have hc' : h.giant.card = 0 := by
    have : h.giant.card < 1 := by exact_mod_cast hc
    omega
  have hg : h.giant = ∅ := Finset.card_eq_zero.1 hc'
  refine ⟨hg, ?_, ?_⟩
  · have h1 := h.sFeed
    rw [h.feedEq, hg, Finset.sum_empty] at h1
    linarith [h.hS]
  · have h1 := h.giantSplit
    rw [hg, Finset.sum_empty] at h1
    rw [hc', Nat.cast_zero, zero_mul, zero_add] at hG
    linarith

/-- The ribbons number at most `m + 2X` (N5's proof). -/
theorem ribbons_le (h : LedgerCensus) : h.nR ≤ h.m + 2 * h.X := by
  linarith [h.ribbons, h.count, h.hopf, h.pools]

/-- **N5 (a), the linear form**: `|K| ≤ |𝓞|·(m + 2X) + 2m + X`, and with N4 (c),
`|K| ≤ (16X + 2a₀ + a₂ + 189)·(πD + 2X) + 2πD + X`. -/
theorem size_linear (h : LedgerCensus) :
    h.nK ≤ h.nO * (h.m + 2 * h.X) + 2 * h.m + h.X ∧
      h.nK ≤ (16 * h.X + 2 * ledgerA0 h.D + ledgerA2 h.D + 189) * (Real.pi * h.D + 2 * h.X) +
        2 * Real.pi * h.D + h.X := by
  have hR := h.ribbons_le
  have h1 : h.nK ≤ h.nO * (h.m + 2 * h.X) + 2 * h.m + h.X := by
    have := mul_le_mul_of_nonneg_left hR h.hO
    linarith [h.sizeCells, h.cellsLin]
  refine ⟨h1, ?_⟩
  have hpi : Real.pi < 315 / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  have hO : h.nO ≤ 16 * h.X + 2 * ledgerA0 h.D + ledgerA2 h.D + 189 := by
    linarith [h.ledger_c, h.nbay_le]
  have hm := h.mPi
  have hmX : 0 ≤ h.m + 2 * h.X := by linarith [h.walkSplit, h.hn1, h.hn2, h.hNmid, h.hNbay, h.hX]
  have h2 := mul_le_mul hO (by linarith : h.m + 2 * h.X ≤ Real.pi * h.D + 2 * h.X) hmX
    (le_trans h.hO hO)
  linarith

/-- **N5 (b)'s split of the cells at one `η`**: cells on a short ribbon, and cells on two long crossing ribbons
(Mantel on the crossing graph, triangle-free by `DEFECTS:D4` (d)); the long ribbons of `𝓢` have many good cells
(`DEFECTS:D8` (b), `C_1 = 1020`) or many bad ones (`DEFECTS:D4` (f)). -/
structure MantelSplit (h : LedgerCensus) where
  η : ℝ
  small : ℝ
  big : ℝ
  nBig : ℝ
  sGood : ℝ
  sBad : ℝ
  hη : 0 < η
  cellsSplit : h.cells ≤ small + big
  smallLe : small ≤ η * h.D * h.nR
  bigLe : big ≤ nBig ^ 2 / 4
  nBig0 : 0 ≤ nBig
  nBigLe : nBig ≤ h.nO + sGood + sBad
  sGoodLe : sGood * (η * h.D / 2) ≤ 1020 * (h.D * Real.sqrt h.D)
  sBadLt : sBad * (η * h.D / 2) < 2 * (95 / 2) * Real.pi * h.D

/-- The long ribbons number at most `|𝓞| + a_η`. -/
theorem MantelSplit.nBig_le {h : LedgerCensus} (M : h.MantelSplit) : M.nBig ≤ h.nO + ledgerAEta h.D M.η := by
  have hD := h.hD
  have hη := M.hη
  have hpi := pi_lt_ledger
  have hg : M.sGood * M.η ≤ 2040 * Real.sqrt h.D := by
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < h.D / 2)
    nlinarith [M.sGoodLe]
  have hb : M.sBad * M.η ≤ 597 := by
    by_contra hc
    rw [not_le] at hc
    have h1 := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < h.D / 2)
    have h2 := mul_lt_mul_of_pos_right hpi hD
    nlinarith [M.sBadLt]
  have hg' : M.sGood ≤ 2040 * Real.sqrt h.D / M.η := by rw [le_div_iff₀ hη]; exact hg
  have hb' : M.sBad ≤ 597 / M.η := by rw [le_div_iff₀ hη]; exact hb
  unfold ledgerAEta
  rw [add_div]
  linarith [M.nBigLe]

/-- **N5 (b), the Mantel form**: `|K| ≤ (|𝓞| + a_η)²/4 + ηD·(m + 2X) + 2m + X`. -/
theorem size_mantel (h : LedgerCensus) (M : h.MantelSplit) :
    h.nK ≤ (h.nO + ledgerAEta h.D M.η) ^ 2 / 4 + M.η * h.D * (h.m + 2 * h.X) + 2 * h.m + h.X := by
  have hN := M.nBig_le
  have h0 := M.nBig0
  have hsq : M.nBig ^ 2 ≤ (h.nO + ledgerAEta h.D M.η) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hN) (add_nonneg h0 (le_trans h0 hN))]
  have hηD : 0 ≤ M.η * h.D := (mul_pos M.hη h.hD).le
  have hR := mul_le_mul_of_nonneg_left h.ribbons_le hηD
  linarith [h.sizeCells, M.cellsSplit, M.smallLe, M.bigLe]

/-- **L3's size bound, its o(D²) written out**: `|K| ≤ 64·X² + (8X·B + B²/4 + ηD·(πD + 2X) + 2πD + X)` with
`B = 2a₀ + a₂ + 189 + a_η`. -/
theorem size_explicit (h : LedgerCensus) (M : h.MantelSplit) :
    h.nK ≤ 64 * h.X ^ 2 + (8 * h.X * (2 * ledgerA0 h.D + ledgerA2 h.D + 189 + ledgerAEta h.D M.η) +
      (2 * ledgerA0 h.D + ledgerA2 h.D + 189 + ledgerAEta h.D M.η) ^ 2 / 4 +
      M.η * h.D * (Real.pi * h.D + 2 * h.X) + 2 * Real.pi * h.D + h.X) := by
  have h1 := h.size_mantel M
  have hpi : Real.pi < 315 / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  have hO : h.nO ≤ 16 * h.X + 2 * ledgerA0 h.D + ledgerA2 h.D + 189 := by
    linarith [h.ledger_c, h.nbay_le]
  have hA : 0 ≤ ledgerAEta h.D M.η := by
    unfold ledgerAEta
    exact div_nonneg (by positivity) M.hη.le
  have h0 : 0 ≤ h.nO + ledgerAEta h.D M.η := add_nonneg h.hO hA
  have hle : h.nO + ledgerAEta h.D M.η ≤
      16 * h.X + (2 * ledgerA0 h.D + ledgerA2 h.D + 189 + ledgerAEta h.D M.η) := by linarith
  have hsq : (h.nO + ledgerAEta h.D M.η) ^ 2 ≤
      (16 * h.X + (2 * ledgerA0 h.D + ledgerA2 h.D + 189 + ledgerAEta h.D M.η)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (add_nonneg h0 (le_trans h0 hle))]
  have hηD : 0 ≤ M.η * h.D := (mul_pos M.hη h.hD).le
  have hm := mul_le_mul_of_nonneg_left (by linarith [h.mPi] : h.m + 2 * h.X ≤ Real.pi * h.D + 2 * h.X) hηD
  linarith [h.mPi]

end LedgerCensus

end Erdos99Lean
