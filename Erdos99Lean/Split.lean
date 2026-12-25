module

public import Erdos99Lean.Defs

@[expose] public section

/-!
# Erdős 99 in Lean, Tier 1: the split into G2(ε) for every ε and G3(o)

Workspace file `data/erdos-99/lean/Erdos99Lean/Split.lean` (pilot, 2026-12-03).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* The T36 split, `STRATEGY_2026-12-02.md` §3.1(a) (confirmed by referee sk18):
  `erdos_99_iff_split`.
* `CHORDS:C2`, part (a) only (Erdős 99 ⇔ G2*_min ∧ G3*_min, the split of minimal optima at core
  density 1/2): `erdos_99_iff_half_split`. Parts (b), (c) are NOT here.
* `SCOPE_G3o:§1.1 Consequence` (registry status AMBIGUOUS, so a flagged assumption in prose): its
  logical content, with G3(o) asked of lex-minimal optima only, is `erdos_99_iff_split_lex`. The
  sentence after it in the prose (which results still apply to lex-minimal optima) is NOT here.
* `G2:§2 case split` is NOT covered: it speaks of normal-form optima, which are not defined here.

## Definitions, in plain words

* `G2 ε`: there is `N` such that for every `n ≥ N` no minimal optimum of size `n` has
  `|C(A)| ≥ ε n`.
* `G3o`: there is no sequence of minimal optima `A k` of sizes `ν k` with `ν k → ∞` and
  `|C(A k)| / ν k → 0`. The sizes need not increase and need not be distinct.
* `G3oLex`: the same with lex-minimal optima.
* `G2starMin`: there is `N` such that for `n ≥ N` no minimal optimum of size `n` has `2|C| ≥ n`.
* `G3starMin`: there is `N` such that for `n ≥ N` no minimal optimum of size `n` has `2|C| < n`.

## Theorems, in plain words

* `G2_mono`: if `ε₁ ≤ ε₂` then `G2 ε₁` implies `G2 ε₂`.
* `G2_of_one_lt`: `G2 ε` holds for every `ε > 1` (a core has at most `n` points). Together these
  two show the inequality in `G2` points the intended way.
* `erdos_99_iff_no_triangleFree_optimum`: Erdős 99 (formal-conjectures' statement) holds exactly
  when, for all large `n`, there is no triangle-free optimal `n`-set.
* `erdos_99_iff_no_minimalOptimum`: ... exactly when, for all large `n`, there is no minimal
  optimum of size `n`.
* `noVanishingCore_iff`: for any class `P` of finite sets, there is no sequence of `P`-sets with
  sizes tending to infinity and core density tending to 0, exactly when there are `ε > 0` and `N`
  such that every `P`-set of size `n ≥ N` has `|C| ≥ ε n`.
* `G3o_iff`: `G3o` holds exactly when there are `ε > 0` and `N` such that every minimal optimum of
  size `n ≥ N` has `|C| ≥ ε n`. (The sequence form and the uniform form agree.)
* `G3oLex_iff`: the same for lex-minimal optima.
* `erdos_99_iff_split`: Erdős 99 ⇔ ((G2 ε for every ε > 0) and G3o).
* `erdos_99_iff_split_lex`: Erdős 99 ⇔ ((G2 ε for every ε > 0) and G3oLex).
* `G2starMin_iff`: `G2starMin` is `G2 (1/2)`.
* `erdos_99_iff_half_split`: Erdős 99 ⇔ (G2starMin and G3starMin).

Dialect: the site checker's (`context/checker-rules.md`).
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- `G2(ε)`: for all large `n`, no minimal optimum of size `n` has `|C| ≥ ε n`. -/
def G2 (ε : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsMinimalOptimum n A →
    ¬ (ε * (n : ℝ) ≤ ((core A).card : ℝ))

/-- `G3(o)`: no sequence of minimal optima has sizes tending to infinity and core density
tending to 0. -/
def G3o : Prop :=
  ¬ ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²),
      Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, IsMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0)

/-- `G3(o)` for lex-minimal optima only. -/
def G3oLex : Prop :=
  ¬ ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²),
      Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0)

/-- `G2*_min`: for all large `n`, no minimal optimum of size `n` has `|C| ≥ n/2`. -/
def G2starMin : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsMinimalOptimum n A → ¬ (n ≤ 2 * (core A).card)

/-- `G3*_min`: for all large `n`, no minimal optimum of size `n` has `|C| < n/2`. -/
def G3starMin : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsMinimalOptimum n A → ¬ (2 * (core A).card < n)

/- ### Two sanity checks on the direction of `G2` -/

/-- `G2` gets weaker as `ε` grows. -/
theorem G2_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (h1 : G2 ε₁) : G2 ε₂ := by
  obtain ⟨N, hN⟩ := h1
  refine ⟨N, fun n hn A hA hle => hN n hn A hA ?_⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 : ε₁ * (n : ℝ) ≤ ε₂ * (n : ℝ) := mul_le_mul_of_nonneg_right h hn0
  linarith

/-- `G2 ε` holds for trivial reasons when `ε > 1`: the core has at most `n` points. -/
theorem G2_of_one_lt {ε : ℝ} (h : 1 < ε) : G2 ε := by
  refine ⟨1, fun n hn A hA hle => ?_⟩
  have h1 : ((core A).card : ℝ) ≤ (n : ℝ) := by
    have h0 := card_core_le A
    rw [hA.1.1] at h0
    exact_mod_cast h0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : 0 < (ε - 1) * (n : ℝ) := mul_pos (sub_pos.2 h) (lt_of_lt_of_le zero_lt_one hn1)
  nlinarith

/- ### Erdős 99 as the absence of minimal optima -/

/-- Erdős 99 holds exactly when, for all large `n`, no triangle-free optimal `n`-set exists. -/
theorem erdos_99_iff_no_triangleFree_optimum :
    Erdos99.Statement ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ ∃ A : Finset ℝ², IsOptimal n A ∧ TriangleFree A := by
  refine erdos_99_iff_isOptimal.trans ?_
  rw [Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rintro ⟨A, hA, hT⟩
    exact hT (hN n hn A hA)
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn A hA => ?_⟩
    by_contra hT
    exact hN n hn ⟨A, hA, hT⟩

/-- Erdős 99 holds exactly when, for all large `n`, no minimal optimum of size `n` exists. -/
theorem erdos_99_iff_no_minimalOptimum :
    Erdos99.Statement ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ ∃ A : Finset ℝ², IsMinimalOptimum n A := by
  refine erdos_99_iff_no_triangleFree_optimum.trans ?_
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rintro ⟨A, hA⟩
    exact hN n hn ⟨A, hA.1, hA.2.1⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn h => ?_⟩
    exact hN n hn (exists_isMinimalOptimum n h)

/- ### The sequence form and the uniform form of G3(o) -/

/-- For any class `P` of sets: no sequence of `P`-sets has sizes tending to infinity and core
density tending to 0, exactly when some `ε > 0` bounds the core density of every large `P`-set
from below. -/
theorem noVanishingCore_iff (P : ℕ → Finset ℝ² → Prop) :
    (¬ ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²),
      Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, P (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0)) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², P n A →
      ε * (n : ℝ) ≤ ((core A).card : ℝ) := by
  constructor
  · intro h
    by_contra hcon
    apply h
    have key : ∀ k : ℕ, ∃ n : ℕ, k + 1 ≤ n ∧ ∃ A : Finset ℝ², P n A ∧
        ((core A).card : ℝ) < (1 / ((k : ℝ) + 1)) * (n : ℝ) := by
      intro k
      by_contra hk
      apply hcon
      refine ⟨1 / ((k : ℝ) + 1), by positivity, k + 1, fun n hn A hA => ?_⟩
      by_contra hlt
      exact hk ⟨n, hn, A, hA, not_le.1 hlt⟩
    choose ν hν A hA hlt using key
    refine ⟨ν, A, ?_, hA, ?_⟩
    · refine Filter.tendsto_atTop_mono (fun k => ?_) Filter.tendsto_id
      exact le_trans (Nat.le_succ k) (hν k)
    · refine squeeze_zero (fun k => by positivity) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hpos : (0 : ℝ) < ((ν k : ℕ) : ℝ) := by
        have h1 : 0 < ν k := Nat.lt_of_lt_of_le (Nat.succ_pos k) (hν k)
        exact_mod_cast h1
      rw [div_le_iff₀ hpos]
      exact le_of_lt (hlt k)
  · rintro ⟨ε, hε, N, hN⟩ ⟨ν, A, hν, hA, hlim⟩
    have h1 : ∀ᶠ k in Filter.atTop, N ≤ ν k := hν.eventually (Filter.eventually_ge_atTop N)
    have h2 : ∀ᶠ k in Filter.atTop, 1 ≤ ν k := hν.eventually (Filter.eventually_ge_atTop 1)
    have h3 : ∀ᶠ k in Filter.atTop, ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ) < ε :=
      (tendsto_order.1 hlim).2 ε hε
    obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
    have hpos : (0 : ℝ) < ((ν k : ℕ) : ℝ) := by exact_mod_cast hk2
    have h4 := hN (ν k) hk1 (A k) (hA k)
    rw [div_lt_iff₀ hpos] at hk3
    linarith

/-- `G3o` in uniform form: some `ε > 0` bounds the core density of every large minimal optimum
from below. -/
theorem G3o_iff :
    G3o ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsMinimalOptimum n A →
      ε * (n : ℝ) ≤ ((core A).card : ℝ) :=
  noVanishingCore_iff IsMinimalOptimum

/-- `G3oLex` in uniform form. -/
theorem G3oLex_iff :
    G3oLex ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ²,
      IsLexMinimalOptimum n A → ε * (n : ℝ) ≤ ((core A).card : ℝ) :=
  noVanishingCore_iff IsLexMinimalOptimum

/- ### The split -/

/-- **The T36 split.** Erdős 99, as stated in formal-conjectures, is equivalent to: `G2 ε` for
every `ε > 0`, together with `G3o`. -/
theorem erdos_99_iff_split :
    Erdos99.Statement ↔ ((∀ ε > 0, G2 ε) ∧ G3o) := by
  refine erdos_99_iff_no_minimalOptimum.trans ?_
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨fun ε _ => ⟨N, fun n hn A hA _ => hN n hn ⟨A, hA⟩⟩, ?_⟩
    rw [G3o_iff]
    exact ⟨1, one_pos, N, fun n hn A hA => (hN n hn ⟨A, hA⟩).elim⟩
  · rintro ⟨h2, h3⟩
    rw [G3o_iff] at h3
    obtain ⟨ε, hε, N1, hN1⟩ := h3
    obtain ⟨N2, hN2⟩ := h2 ε hε
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rintro ⟨A, hA⟩
    exact hN2 n (le_trans (le_max_right _ _) hn) A hA
      (hN1 n (le_trans (le_max_left _ _) hn) A hA)

/-- The split with `G3(o)` asked of lex-minimal optima only (the logical content of
`SCOPE_G3o:§1.1 Consequence`). -/
theorem erdos_99_iff_split_lex :
    Erdos99.Statement ↔ ((∀ ε > 0, G2 ε) ∧ G3oLex) := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := erdos_99_iff_no_minimalOptimum.1 h
    refine ⟨fun ε _ => ⟨N, fun n hn A hA _ => hN n hn ⟨A, hA⟩⟩, ?_⟩
    rw [G3oLex_iff]
    exact ⟨1, one_pos, N, fun n hn A hA => (hN n hn ⟨A, hA.1⟩).elim⟩
  · rintro ⟨h2, h3⟩
    rw [G3oLex_iff] at h3
    obtain ⟨ε, hε, N1, hN1⟩ := h3
    obtain ⟨N2, hN2⟩ := h2 ε hε
    refine erdos_99_iff_no_triangleFree_optimum.2 ⟨max N1 N2, fun n hn hex => ?_⟩
    obtain ⟨A, hA⟩ := exists_isLexMinimalOptimum n hex
    exact hN2 n (le_trans (le_max_right _ _) hn) A hA.1
      (hN1 n (le_trans (le_max_left _ _) hn) A hA)

/- ### The split at core density 1/2 (`CHORDS:C2` (a)) -/

/-- `G2starMin` is `G2 (1/2)`. -/
theorem G2starMin_iff : G2starMin ↔ G2 (1 / 2) := by
  have key : ∀ (n : ℕ) (A : Finset ℝ²),
      (n ≤ 2 * (core A).card) ↔ ((1 / 2 : ℝ) * (n : ℝ) ≤ ((core A).card : ℝ)) := by
    intro n A
    constructor
    · intro h
      have h1 : (n : ℝ) ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast h
      linarith
    · intro h
      have h1 : (n : ℝ) ≤ 2 * ((core A).card : ℝ) := by linarith
      exact_mod_cast h1
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn A hA h => hN n hn A hA ((key n A).2 h)⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn A hA h => hN n hn A hA ((key n A).1 h)⟩

/-- `CHORDS:C2` (a): Erdős 99 ⇔ `G2starMin` ∧ `G3starMin`. -/
theorem erdos_99_iff_half_split :
    Erdos99.Statement ↔ (G2starMin ∧ G3starMin) := by
  refine erdos_99_iff_no_minimalOptimum.trans ?_
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨⟨N, fun n hn A hA _ => hN n hn ⟨A, hA⟩⟩, ⟨N, fun n hn A hA _ => hN n hn ⟨A, hA⟩⟩⟩
  · rintro ⟨⟨N1, hN1⟩, ⟨N2, hN2⟩⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rintro ⟨A, hA⟩
    rcases Nat.lt_or_ge (2 * (core A).card) n with h | h
    · exact hN2 n (le_trans (le_max_right _ _) hn) A hA h
    · exact hN1 n (le_trans (le_max_left _ _) hn) A hA h

end Erdos99Lean
