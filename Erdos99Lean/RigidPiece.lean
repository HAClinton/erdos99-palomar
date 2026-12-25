module

public import Erdos99Lean.HingePM

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 13: the one-rigid-piece lemma (translations, and with a rotation)

Workspace file `data/erdos-99/lean/Erdos99Lean/RigidPiece.lean` (stage 3, push 13, 2026-12-05).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

* The lemma is referee sk51's principle, stated precisely by referee sk52 (the registry row
  `SCOPE_PC:HSR: the one-rigid-piece lemma`, CONFIRMED (fix), log HSR in `data/erdos-99/g2/SCOPE_PC.md`);
  sk52 calls it a specialisation of `CHORDS:C-H⁺`, not a new result.
* In prose it is the Factory Droid team's E-04 S11 (b), (c) for translations of a subset and S12 (a),
  (b) for rigid motions of a subset (their `logs/E-04.md` lines 89–97, refereed in their E-23; prose,
  no Lean). Their vendored `E99.ContactMinimal.exists_crossing_unit_pair` is the Lean case of a
  translation of a set closed under diametral partners, for contact-minimal sets.
* The translation form is, in prose, the Factory's E-14 Lemma 10 (translating one side of a cut) in
  its contact-minimal form and Corollary 10a (2) (their `logs/E-14.md` lines 120 to 132: if
  `⟨d, a⟩ ≥ 0` on the crossing unit pairs for some `a ≠ 0`, some crossing diametral pair has
  `⟨d, a⟩ ≥ 0`), and the exact rotation of one side about a centre is their Lemma 11 (line 140);
  refereed correct in their `logs/E-43.md`, S16 to S23. E-14 calls the contact-minimal form one
  substitution into their Lean `perturbation_strong` and says the substitution is not
  machine-checked. Found by this push's prior-art grep
  (`data/erdos-99/scratch/g2/review/lean-hinge2/prior_art.txt`).
* Used unchanged from the Factory chain (`factory-ahmet-demirbas/erdos99-reduction`, commit
  `6ac62e9`, Apache-2.0, vendored in `data/erdos-99/lean/vendor/factory/`):
  `E99.ContactMinimal.perturbation_of_unit_min` (`SkeletonChain/ContactMinimal.lean`) and
  `E99.Skeleton.inner_eq_coord`. What is ours: the statements and proofs below.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `SCOPE_PC:HSR: the one-rigid-piece lemma` (CONFIRMED (fix)): the whole statement, with both of
  its fix's alternatives for (a) (`ω = 0`, or no diametral pair inside `S`): `IsMinimalOptimum.rigidPiece`;
  the translation case `ω = 0`: `IsMinimalOptimum.rigidPiece_translate`.
* `CAPS:C8 translation cone` (CONFIRMED, G3): its first-order core, for any vertex set `S` of a
  minimal optimum (a cap in C8): every translation `β` that shortens no crossing unit pair to first
  order and moves some unit pair is blocked by a crossing diametral pair with `⟨t - t', β⟩ ≥ 0`
  (`IsMinimalOptimum.rigidPiece_translate`). The cone's width and the bound on `|d|` are prose.
* `SCOPE_PC:HRR: sk51's minimal-optimum form`: re-derived as a case of the lemma
  (`IsMinimalOptimum.hinge_pm_of_rigidPiece`, the velocity `±rot90 u` on `H`), as the HSR log says.

## Definitions, in plain words

* `pieceVel S β ω c`: the velocity field of one rigid piece: `β + ω • rot90 (x - c)` at a point `x`
  of `S` (a translation by `β` plus a rotation with angular speed `ω` about `c`), and `0` off `S`.

## Theorems, in plain words

* `rot90_sub`: `rot90 (x - y) = rot90 x - rot90 y`.
* `pieceVel_of_mem`, `pieceVel_of_not_mem`: the values of `pieceVel`.
* `pieceVel_zero`: with `ω = 0` the piece velocity is push 12's `cutVel S β`.
* `pieceVel_sub_of_mem`: inside `S`, `v x - v y = ω • rot90 (x - y)` (a rotation keeps every
  distance inside `S` to first order).
* `IsMinimalOptimum.exists_diam_of_moved` (the engine): in a minimal optimum, a velocity that
  shortens no unit pair to first order and moves the two ends of some unit pair differently is
  unequal at the two ends of some diametral pair and does not shorten it to first order (the
  contrapositive of the Factory's `perturbation_of_unit_min`).
* `IsMinimalOptimum.rigidPiece` (**the one-rigid-piece lemma**, `SCOPE_PC:HSR`): in a minimal
  optimum `A`, for any finite `S` (the row's `S ⊆ A` is not needed), `β`, `ω`, `c` with (a) `ω = 0`
  or no diametral pair inside `S`, (b) no
  crossing unit pair `p ∈ S`, `q ∉ S` shortened to first order (`⟨p - q, β + ω J(p - c)⟩ ≥ 0`), (c)
  some unit pair moved (`v p ≠ v q`): some crossing diametral pair `t ∈ S`, `t' ∉ S` has
  `v t = β + ω J(t - c) ≠ 0` and `⟨t - t', v t⟩ ≥ 0`.
* `IsLexMinimalOptimum.rigidPiece`: the same for lex-minimal optima.
* `moved_iff_translate`: for a translation (`cutVel S β`) and `S ⊆ A`, some unit pair is moved
  exactly when `β ≠ 0` and some unit pair crosses from `S` to `A \ S`.
* `IsMinimalOptimum.rigidPiece_translate` (**translations**, `ω = 0`): in a minimal optimum, if a
  translation `β` of `S` shortens no crossing unit pair to first order and moves some unit pair,
  then `β ≠ 0` and some crossing diametral pair `t ∈ S`, `t' ∉ S` has `⟨t - t', β⟩ ≥ 0`.
* `IsMinimalOptimum.rigidPiece_translate'`: the same with (c) written as `β ≠ 0` and a crossing unit
  pair.
* `IsLexMinimalOptimum.rigidPiece_translate`: the same for lex-minimal optima.
* `IsMinimalOptimum.hinge_pm_of_rigidPiece`: `IsMinimalOptimum.hinge_pm` (`HingePM.lean`) again,
  from the translation case with `β = rot90 u` and `β = -rot90 u`.

## Proofs

The field `v = pieceVel S β ω c`. Pairs inside `S` have `v x - v y = ω J(x - y)`, orthogonal to
`x - y`, so `⟨x - y, v x - v y⟩ = 0`; pairs outside `S` have `v = 0` at both ends; crossing unit
pairs are not shortened by (b). The engine then gives a diametral pair with unequal ends that is not
shortened. It is not inside `S` (by (a): if `ω = 0` the ends are equal, otherwise no diametral pair is
inside `S`) and not outside `S`; so it crosses, and its end in `S` is the `t` of the conclusion
(either order of the pair, with the sign bookkeeping `⟨x - y, -v y⟩ = ⟨y - x, v y⟩`).

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private. Names of the Factory
are always written in full; nothing of theirs is opened.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. The velocity of one rigid piece -/

theorem rot90_sub (x y : ℝ²) : rot90 (x - y) = rot90 x - rot90 y := by
  ext i
  fin_cases i
  · show rot90 (x - y) 0 = rot90 x 0 - rot90 y 0
    rw [rot90_apply_zero, rot90_apply_zero, rot90_apply_zero]
    show -(x 1 - y 1) = -x 1 - -y 1
    ring
  · show rot90 (x - y) 1 = rot90 x 1 - rot90 y 1
    rw [rot90_apply_one, rot90_apply_one, rot90_apply_one]
    rfl

/-- The velocity of one rigid piece: `β + ω • rot90 (x - c)` on `S`, `0` off `S`. -/
noncomputable def pieceVel (S : Finset ℝ²) (β : ℝ²) (ω : ℝ) (c x : ℝ²) : ℝ² :=
  if x ∈ S then β + ω • rot90 (x - c) else 0

theorem pieceVel_of_mem {S : Finset ℝ²} {β : ℝ²} {ω : ℝ} {c x : ℝ²} (h : x ∈ S) :
    pieceVel S β ω c x = β + ω • rot90 (x - c) := if_pos h

theorem pieceVel_of_not_mem {S : Finset ℝ²} {β : ℝ²} {ω : ℝ} {c x : ℝ²} (h : x ∉ S) :
    pieceVel S β ω c x = 0 := if_neg h

theorem pieceVel_zero (S : Finset ℝ²) (β c : ℝ²) : pieceVel S β 0 c = cutVel S β := by
  funext x
  by_cases h : x ∈ S
  · rw [pieceVel_of_mem h, cutVel_of_mem h, zero_smul, add_zero]
  · rw [pieceVel_of_not_mem h, cutVel_of_not_mem h]

theorem pieceVel_sub_of_mem {S : Finset ℝ²} {β : ℝ²} {ω : ℝ} {c x y : ℝ²} (hx : x ∈ S)
    (hy : y ∈ S) : pieceVel S β ω c x - pieceVel S β ω c y = ω • rot90 (x - y) := by
  rw [pieceVel_of_mem hx, pieceVel_of_mem hy, add_sub_add_left_eq_sub, ← smul_sub, ← rot90_sub,
    sub_sub_sub_cancel_right]

/- ### 2. The engine -/

/-- The contrapositive of the Factory's `perturbation_of_unit_min`: in a minimal optimum, a
velocity that shortens no unit pair to first order but moves the two ends of some unit pair
differently is unequal at the two ends of some diametral pair and does not shorten it. -/
theorem IsMinimalOptimum.exists_diam_of_moved {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    (v : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q))
    (hmove : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ v p ≠ v q) :
    ∃ x ∈ A, ∃ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) ∧ v x ≠ v y ∧
      0 ≤ inner ℝ (x - y) (v x - v y) := by
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 hA
  by_contra hno
  push Not at hno
  obtain ⟨p, hp, q, hq, hpq, hne⟩ := hmove
  apply hne
  refine E99.ContactMinimal.perturbation_of_unit_min hT hU v hunit ?_ p hp q hq hpq
  intro x hx y hy hxy
  by_cases h : v x = v y
  · exact Or.inl h
  · exact Or.inr (hno x hx y hy hxy h)

/- ### 3. The one-rigid-piece lemma -/

/-- **The one-rigid-piece lemma** (`SCOPE_PC:HSR`, with both alternatives of its fix (a)). In a
minimal optimum `A`, let `S ⊆ A` move with the velocity `β + ω J(x - c)` and the rest stay still.
If (a) `ω = 0` or no diametral pair lies inside `S`, (b) no crossing unit pair `p ∈ S`, `q ∉ S` is
shortened to first order, and (c) some unit pair is moved, then some crossing diametral pair
`t ∈ S`, `t' ∉ S` has `β + ω J(t - c) ≠ 0` and `⟨t - t', β + ω J(t - c)⟩ ≥ 0`. The row's `S ⊆ A`
is not needed as a hypothesis (the statement holds for every finite `S`; with `S ⊆ A` it is the
row's). -/
theorem IsMinimalOptimum.rigidPiece {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {S : Finset ℝ²} (β : ℝ²) (ω : ℝ) (c : ℝ²)
    (ha : ω = 0 ∨ ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ Metric.diam (A : Set ℝ²))
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) (β + ω • rot90 (p - c)))
    (hc : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ pieceVel S β ω c p ≠ pieceVel S β ω c q) :
    ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
      β + ω • rot90 (t - c) ≠ 0 ∧ 0 ≤ inner ℝ (t - t') (β + ω • rot90 (t - c)) := by
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) := by
    intro x hx y hy hxy
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · rw [pieceVel_sub_of_mem hxS hyS, inner_smul_right, inner_rot90_self, mul_zero]
    · rw [pieceVel_of_mem hxS, pieceVel_of_not_mem hyS, sub_zero]
      exact hb x hxS y hy hyS hxy
    · have h := hb y hyS x hx hxS (by rw [dist_comm]; exact hxy)
      rw [pieceVel_of_not_mem hxS, pieceVel_of_mem hyS, zero_sub, inner_neg_right, ← neg_sub y x,
        inner_neg_left, neg_neg]
      exact h
    · rw [pieceVel_of_not_mem hxS, pieceVel_of_not_mem hyS, sub_self, inner_zero_right]
  obtain ⟨x, hx, y, hy, hxy, hne, hin⟩ := hA.exists_diam_of_moved (pieceVel S β ω c) hunit hc
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · exfalso
    rcases ha with h0 | hnod
    · apply hne
      rw [← sub_eq_zero, pieceVel_sub_of_mem hxS hyS, h0, zero_smul]
    · exact hnod x hxS y hyS hxy
  · rw [pieceVel_of_mem hxS, pieceVel_of_not_mem hyS] at hne
    rw [pieceVel_of_mem hxS, pieceVel_of_not_mem hyS, sub_zero] at hin
    exact ⟨x, hxS, y, hy, hyS, hxy, hne, hin⟩
  · rw [pieceVel_of_not_mem hxS, pieceVel_of_mem hyS] at hne
    rw [pieceVel_of_not_mem hxS, pieceVel_of_mem hyS, zero_sub, inner_neg_right, ← neg_sub y x,
      inner_neg_left, neg_neg] at hin
    exact ⟨y, hyS, x, hx, hxS, by rw [dist_comm]; exact hxy, fun h => hne h.symm, hin⟩
  · exfalso
    apply hne
    rw [pieceVel_of_not_mem hxS, pieceVel_of_not_mem hyS]

/-- **The one-rigid-piece lemma, lex-minimal optima** (a lex-minimal optimum is a minimal one). -/
theorem IsLexMinimalOptimum.rigidPiece {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {S : Finset ℝ²} (β : ℝ²) (ω : ℝ) (c : ℝ²)
    (ha : ω = 0 ∨ ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ Metric.diam (A : Set ℝ²))
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) (β + ω • rot90 (p - c)))
    (hc : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ pieceVel S β ω c p ≠ pieceVel S β ω c q) :
    ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
      β + ω • rot90 (t - c) ≠ 0 ∧ 0 ≤ inner ℝ (t - t') (β + ω • rot90 (t - c)) :=
  hA.1.rigidPiece β ω c ha hb hc

/- ### 4. Translations (`ω = 0`) -/

/-- For a translation of `S`, some unit pair is moved exactly when `β ≠ 0` and some unit pair
crosses from `S` to `A \ S`. -/
theorem moved_iff_translate {A S : Finset ℝ²} (hSA : S ⊆ A) (β : ℝ²) :
    (∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ cutVel S β p ≠ cutVel S β q) ↔
      β ≠ 0 ∧ ∃ p ∈ S, ∃ q ∈ A, q ∉ S ∧ dist p q = 1 := by
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hne⟩
    by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
    · exact (hne (by rw [cutVel_of_mem hpS, cutVel_of_mem hqS])).elim
    · rw [cutVel_of_mem hpS, cutVel_of_not_mem hqS] at hne
      exact ⟨hne, p, hpS, q, hq, hqS, hpq⟩
    · rw [cutVel_of_not_mem hpS, cutVel_of_mem hqS] at hne
      exact ⟨fun h => hne h.symm, q, hqS, p, hp, hpS, by rw [dist_comm]; exact hpq⟩
    · exact (hne (by rw [cutVel_of_not_mem hpS, cutVel_of_not_mem hqS])).elim
  · rintro ⟨hβ, p, hpS, q, hq, hqS, hpq⟩
    exact ⟨p, hSA hpS, q, hq, hpq, by rw [cutVel_of_mem hpS, cutVel_of_not_mem hqS]; exact hβ⟩

/-- **The one-rigid-piece lemma for translations** (`ω = 0`; the first-order core of
`CAPS:C8 translation cone`, and the Factory's E-04 S11 (b), (c) in prose). In a minimal optimum `A`,
if translating `S ⊆ A` by `β` (the rest still) shortens no crossing unit pair `p ∈ S`, `q ∉ S` to
first order and moves some unit pair, then `β ≠ 0` and some crossing diametral pair `t ∈ S`,
`t' ∉ S` has `⟨t - t', β⟩ ≥ 0`. -/
theorem IsMinimalOptimum.rigidPiece_translate {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {S : Finset ℝ²} (β : ℝ²)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) β)
    (hc : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ cutVel S β p ≠ cutVel S β q) :
    β ≠ 0 ∧ ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
      0 ≤ inner ℝ (t - t') β := by
  have hb' : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 →
      0 ≤ inner ℝ (p - q) (β + (0 : ℝ) • rot90 (p - 0)) := by
    intro p hp q hq hqS hpq
    rw [zero_smul, add_zero]
    exact hb p hp q hq hqS hpq
  have hc' : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ pieceVel S β 0 0 p ≠ pieceVel S β 0 0 q := by
    rw [pieceVel_zero]
    exact hc
  obtain ⟨t, ht, t', ht', ht'S, hd, hne, hin⟩ := hA.rigidPiece β 0 0 (Or.inl rfl) hb' hc'
  rw [zero_smul, add_zero] at hne hin
  exact ⟨hne, t, ht, t', ht', ht'S, hd, hin⟩

/-- The same, with (c) written as `β ≠ 0` and a crossing unit pair. -/
theorem IsMinimalOptimum.rigidPiece_translate' {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {S : Finset ℝ²} (hSA : S ⊆ A) (β : ℝ²) (hβ : β ≠ 0)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) β)
    (hcross : ∃ p ∈ S, ∃ q ∈ A, q ∉ S ∧ dist p q = 1) :
    ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
      0 ≤ inner ℝ (t - t') β :=
  (hA.rigidPiece_translate β hb ((moved_iff_translate hSA β).2 ⟨hβ, hcross⟩)).2

/-- **The one-rigid-piece lemma for translations, lex-minimal optima.** -/
theorem IsLexMinimalOptimum.rigidPiece_translate {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) {S : Finset ℝ²} (β : ℝ²)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) β)
    (hc : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ cutVel S β p ≠ cutVel S β q) :
    β ≠ 0 ∧ ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
      0 ≤ inner ℝ (t - t') β :=
  hA.1.rigidPiece_translate β hb hc

/- ### 5. The hinge as a case of the lemma -/

/-- **The hinge for cuts with rungs `u` or `-u`, from the one-rigid-piece lemma**: the translation
case with `β = rot90 u` gives the first clause and `β = -rot90 u` the second (the same statement as
`IsMinimalOptimum.hinge_pm`). -/
theorem IsMinimalOptimum.hinge_pm_of_rigidPiece {n : ℕ} {A : Finset ℝ²} (hA : IsMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) := by
  have hu0 := exists_rung_ne_pm hpm hrung
  have hperp : ∀ σ : ℝ, ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 →
      0 ≤ inner ℝ (p - q) (σ • rot90 u) := by
    intro σ p hp q hq hqH hpq
    rcases hpm p hp q hq hqH hpq with h | h
    · rw [h, inner_smul_right, inner_rot90_self, mul_zero]
    · rw [h, inner_neg_left, inner_smul_right, inner_rot90_self, mul_zero, neg_zero]
  constructor
  · obtain ⟨t, ht, t', ht', ht'H, hd, hin⟩ := hA.rigidPiece_translate' hHA ((1 : ℝ) • rot90 u)
      (by rw [one_smul]; exact rot90_ne_zero hu0) (hperp 1) hrung
    rw [one_smul] at hin
    exact ⟨t, ht, t', ht', ht'H, hd, hin⟩
  · obtain ⟨t, ht, t', ht', ht'H, hd, hin⟩ := hA.rigidPiece_translate' hHA ((-1 : ℝ) • rot90 u)
      (by rw [neg_one_smul, neg_ne_zero]; exact rot90_ne_zero hu0) (hperp (-1)) hrung
    rw [neg_one_smul, inner_neg_right] at hin
    exact ⟨t, ht, t', ht', ht'H, hd, by linarith⟩

end Erdos99Lean
