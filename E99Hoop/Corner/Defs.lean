module

public import E99Hoop.Close.RingCount
public import Erdos99Lean.ConvexPerimeter

@[expose] public section

/-!
# E99Hoop, Proposition 1.31: the definitions and the named steps (Lean push HCORNER)

The setting is `Close.Ring n A X o R δ`: a lex-minimal optimum `A` with a large cell `X` and no common corner of `X` and `F = conv (diamPoints A)`.

**Support functions in place of polar distances.** The text measures the ring between the cell and `F` by `H_R(θ) = ρ_F(θ) - ρ_P(θ)`. Here
`thick A X θ = h_F(e θ) - h_X(e θ)`, the difference of the support functions. A strip that starts on the side of the cell with outer normal `e φ` and ends on
`F` ends on a parallel side of `F` with the same normal, so `thick A X φ` is exactly the sum of `⟪e φ, step⟫` over its steps: (1.37) without an error term.
The perimeters differ by exactly `∫ thick`, and the diameter of the new set is bounded by its widths.

* `Walk X o R ε v φ`: the corners `v i` of the cell, counterclockwise, period `card X`; the outer normal of side number `i` is `e (φ i)`.
* `ArcData H φ K M m C α a b ε`: what Sections 1.8.2 and 1.8.3 give for one set (Lemmas 1.28, 1.29), as a statement on real numbers.
* `LimitData N m α a b H Z S`: the hypotheses of `SecOne.exists_shift`.
* `Member`: what Section 1.9 needs of one set.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

noncomputable section

/-- The thickness of the ring in the direction `e θ`: the support function of `F` less that of the cell. -/
def thick (A X : Finset ℝ²) (θ : ℝ) : ℝ := supportFn (diamPoints A : Set ℝ²) (e θ) - supportFn (X : Set ℝ²) (e θ)

/-- The corners `v i` of a polygon with unit sides, counterclockwise from `v 0`, and the angles `φ i` of the outer normals of its sides `v i → v (i + 1)`. -/
structure Walk (X : Finset ℝ²) (o : ℝ²) (R ε : ℝ) (v : ℕ → ℝ²) (φ : ℕ → ℝ) : Prop where
  side : ∀ i, IsSide X (v i) (v (i + 1))
  dir : ∀ i, v (i + 1) - v i = J (e (φ i))
  per_v : ∀ i, v (i + X.card) = v i
  per_φ : ∀ i, φ (i + X.card) = φ i + 2 * Real.pi
  surj : ∀ x ∈ X, ∃ i < X.card, v i = x
  inj : ∀ i < X.card, ∀ j < X.card, v i = v j → i = j
  mono : Monotone φ
  /-- The normal turns at constant speed `1 / R`, up to `ε`. -/
  lin : ∀ i j, i ≤ j → j ≤ i + 2 * X.card → |φ j - φ i - ((j : ℝ) - i) / R| ≤ ε
  pos : ∀ i, ‖v i - o - R • e (φ i)‖ ≤ ε * R
  start : 0 ≤ φ 0 ∧ φ 0 < 2 * Real.pi

/-- **Lemmas 1.28 and 1.29 for one set, as a statement on real numbers.** `M` long strips with directions `e (α j)`, which lie over the arcs `[a j, b j]`;
`C i` = the strips that the connecting strip at side `i` of the cell crosses (empty if there is no connecting strip); `H` = the thickness; `m = q - p`. -/
structure ArcData (H : ℝ → ℝ) (φ : ℕ → ℝ) (K M : ℕ) (m : ℤ) (C : ℕ → Finset (Fin M)) (α a b : Fin M → ℝ) (ε : ℝ) : Prop where
  cont : Continuous H
  per : Function.Periodic H (2 * Real.pi)
  M_le : M ≤ K
  /-- Lemma 1.28. -/
  M_le' : (M : ℤ) ≤ 2 * m + 7
  m_le : m ≤ K
  /-- Lemma 1.29 (b). -/
  m_le_int : (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ
  α_abs : ∀ j, |α j| ≤ 20
  lo : ∀ j, α j - Real.pi / 6 ≤ a j
  hi : ∀ j, b j ≤ α j + Real.pi / 6
  a_le_b : ∀ j, a j ≤ b j
  /-- (1.37), exact. -/
  eq : ∀ i, (C i).Nonempty → H (φ i) = ∑ j ∈ C i, Real.cos (φ i - α j)
  /-- Near every angle there is a connecting strip, with nearly the same thickness. -/
  near : ∀ θ, ∃ i, (C i).Nonempty ∧ ∃ k : ℤ, |θ + k * (2 * Real.pi) - φ i| ≤ ε ∧ |H θ - H (φ i)| ≤ ε
  /-- (1.36), first half. -/
  mem_arc : ∀ i, ∀ j ∈ C i, ∃ k : ℤ, a j ≤ φ i + k * (2 * Real.pi) ∧ φ i + k * (2 * Real.pi) ≤ b j
  /-- (1.36), second half: a connecting strip over the inside of the arc crosses the long strip. -/
  arc_mem : ∀ i, (C i).Nonempty → ∀ j, ∀ k : ℤ, a j + ε ≤ φ i + k * (2 * Real.pi) → φ i + k * (2 * Real.pi) ≤ b j - ε → j ∈ C i

/-- The hypotheses of `SecOne.exists_shift` (Lemma 1.29 in the limit). -/
structure LimitData (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)) : Prop where
  fin : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite
  Zper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z
  ab : ∀ j, a j < b j
  lo : ∀ j, α j - Real.pi / 6 ≤ a j
  hi : ∀ j, b j ≤ α j + Real.pi / 6
  ends : ∀ j, a j ∈ Z ∧ b j ∈ Z
  cont : Continuous H
  per : Function.Periodic H (2 * Real.pi)
  mem : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j
  ne : ∀ θ ∉ Z, (S θ).Nonempty
  eq : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)
  N_le : (N : ℤ) ≤ 2 * m + 7
  m_le : (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ

/-- What Section 1.9 needs of one set `A` with its large cell: `r i` = the number of long strips over side `i` of the cell (0 for the few sides without
a connecting strip). -/
structure Member (A X : Finset ℝ²) (o : ℝ²) (R ε : ℝ) (K : ℕ) (v : ℕ → ℝ²) (φ : ℕ → ℝ) (r : ℕ → ℕ) : Prop where
  walk : Walk X o R ε v φ
  conv : InConvexPosition X
  sub : X ⊆ A
  sep : Sep (A : Set ℝ²)
  diam : Metric.diam (A : Set ℝ²) = 2 * R
  r_le : ∀ i, r i ≤ K
  few : ((Finset.range X.card).filter (fun i => r i = 0)).card ≤ K
  /-- Lemma 1.29 (c), exact: the points of `A` outside the cell. -/
  count : (A.filter (fun x => x ∉ convexHull ℝ (X : Set ℝ²))).card ≤ ∑ i ∈ Finset.range X.card, r i + K

/- ### The strips -/

/-- `p` is a connecting strip, run from the large cell to `F`. -/
def IsConn (A X : Finset ℝ²) (p : ℝ² × ℝ²) : Prop :=
  IsStrip (core A) p ∧ IsSide X p.2 p.1 ∧ IsEdgeT A (hopEnd (core A) p).2 (hopEnd (core A) p).1

/-- The connecting strip `p` crosses the inner strip `q`, and its step there is the direction of the edges of `q`. -/
def PosCross (A X : Finset ℝ²) (p q : ℝ² × ℝ²) : Prop :=
  IsConn A X p ∧ q ∈ innerStrips A X ∧ ∃ k < hopLen (core A) p, ∃ l < hopLen (core A) q,
    rhombAt (core A) p k = rhombAt (core A) q l ∧ mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1

/-- The inner strips that some connecting strip crosses, each with the orientation that makes the crossing positive. -/
def posStrips (A X : Finset ℝ²) : Finset (ℝ² × ℝ²) := (innerStrips A X).filter (fun q => ∃ p, PosCross A X p q)

/-- The strips that the connecting strip `p` crosses (empty if `p` is no connecting strip). -/
def crossSet (A X : Finset ℝ²) (p : ℝ² × ℝ²) : Finset (ℝ² × ℝ²) := (innerStrips A X).filter (fun q => PosCross A X p q)

end

end E99Hoop.Corner
