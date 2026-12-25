module

public import E99Hoop.Corner.Defs
public import E99Hoop.SecOne.Shift

@[expose] public section

/-!
# E99Hoop, Proposition 1.31: the statements of the steps (Lean push HCORNER)

Each step is a `def … : Prop`; its proof stands in the file named beside it. `Corner/Main.lean` puts them together.

* `RingBound`: Proposition 1.25 (push HCLOSE).
* `StripRev`, `StripThick`, `StripBetween` (`Corner/Strips*.lean`): the inner strips that connecting strips cross.
* `InnerCount` (Lemma 1.28), `FewSides`, `OutsideCount` (Lemma 1.29 (c)) (`Corner/Cells*.lean`).
* `WalkExists`, `NearStrip`, `PerimeterThick` (`Corner/Walk.lean`, `Corner/Thick.lean`).
* `LayerExists`: Lemmas 1.28, 1.29 for one large set. `ArcLimit`: the limit of a sequence of such sets.
* `Glue`: rows of new points over blocks of sides, separation and diameter. `Rebuild`: Section 1.9 for one large set near the limit.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

/-- **Proposition 1.25** for sets without a common corner. -/
def RingBound : Prop :=
  ∃ κ₀ > (0 : ℝ), ∃ K₀ : ℕ, ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → δ ≤ κ₀ * R →
    smallW A X ≤ K₀ ∧ ((edgesT A).card : ℤ) - X.card ≤ K₀

/-- A long strip runs on one side of the centre: no strip is crossed positively in both of its orientations. -/
def StripRev : Prop :=
  ∀ K : ℕ, ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → (innerStrips A X).card ≤ K →
    2 * (posStrips A X).card ≤ (innerStrips A X).card

/-- (1.37), exact: along a connecting strip the thickness is the sum of the steps, one for each strip that it crosses; all terms are above `√3/2`. -/
def StripThick : Prop :=
  ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → ∀ (p : ℝ² × ℝ²) (φ : ℝ), IsConn A X p →
    p.1 - p.2 = J (e φ) →
      thick A X φ = ∑ q ∈ crossSet A X p, inner ℝ (e φ) (q.2 - q.1) ∧ (∀ q ∈ crossSet A X p, √3 / 2 < inner ℝ (e φ) (q.2 - q.1)) ∧
        (crossSet A X p).card = hopLen (core A) p

/-- (1.36): a connecting strip between two others that cross the inner strip `q`, not too near them, crosses it too. -/
def StripBetween : Prop :=
  ∀ K : ℕ, ∃ (C₀ : ℕ) (R₀ η : ℝ), 0 < η ∧ ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ ε : ℝ) (v : ℕ → ℝ²) (φ : ℕ → ℝ), Ring n A X o R δ →
    R₀ ≤ R → δ ≤ η * R → ε ≤ η → (innerStrips A X).card ≤ K → Walk X o R ε v φ → ∀ (q : ℝ² × ℝ²) (α : ℝ) (i₁ i i₂ : ℕ),
      q.2 - q.1 = e α → i₁ + C₀ ≤ i → i + C₀ ≤ i₂ → |φ i₁ - α| ≤ Real.pi / 6 → |φ i₂ - α| ≤ Real.pi / 6 →
      q ∈ crossSet A X (v (i₁ + 1), v i₁) → q ∈ crossSet A X (v (i₂ + 1), v i₂) → IsConn A X (v (i + 1), v i) →
        q ∈ crossSet A X (v (i + 1), v i)

/-- **Lemma 1.28** (the oriented strips count twice). -/
def InnerCount : Prop :=
  ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ →
    ((innerStrips A X).card : ℤ) ≤ 4 * (((edgesT A).card : ℤ) - X.card) + 14

/-- All but a few sides of the cell have a connecting strip. -/
def FewSides : Prop :=
  ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ →
    ((((ccwSides X).filter (fun s => ¬ IsConn A X (s.2, s.1))).card : ℕ) : ℤ) ≤ 5 * smallW A X

/-- **Lemma 1.29 (c)**, exact: the points of `A` outside the cell, against the lengths of the connecting strips. -/
def OutsideCount : Prop :=
  ∀ K₀ : ℕ, ∃ K₁ : ℕ, ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ → smallW A X ≤ K₀ →
    ((edgesT A).card : ℤ) - X.card ≤ K₀ → K₁ ≤ R → K₁ * δ ≤ R →
      (A.filter (fun x => x ∉ convexHull ℝ (X : Set ℝ²))).card ≤
        ∑ s ∈ (ccwSides X).filter (fun s => IsConn A X (s.2, s.1)), hopLen (core A) (s.2, s.1) + K₁

/-- The walk round the large cell. -/
def WalkExists : Prop :=
  ∀ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → δ ≤ κ * R →
    ∃ v φ, Walk X o R ε v φ

/-- Near every angle there is a connecting strip, with nearly the same thickness. -/
def NearStrip : Prop :=
  ∀ (K : ℕ), ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ) (v : ℕ → ℝ²) (φ : ℕ → ℝ),
    Ring n A X o R δ → R₀ ≤ R → δ ≤ η * R → Walk X o R η v φ →
    ((Finset.range X.card).filter (fun i => ¬ IsConn A X (v (i + 1), v i))).card ≤ K → (innerStrips A X).card ≤ K →
      ∀ θ, ∃ i, IsConn A X (v (i + 1), v i) ∧ ∃ k : ℤ, |θ + k * (2 * Real.pi) - φ i| ≤ ε ∧ |thick A X θ - thick A X (φ i)| ≤ ε

/-- Lemma 1.29 (b), exact. -/
def PerimeterThick : Prop :=
  ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ →
    ((edgesT A).card : ℝ) - X.card ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), thick A X θ

/-- **Lemmas 1.28 and 1.29 for one large set without a common corner.** -/
def LayerExists : Prop :=
  ∃ K : ℕ, ∀ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → δ ≤ κ * R →
    ∃ (M : ℕ) (m : ℤ) (v : ℕ → ℝ²) (φ : ℕ → ℝ) (C : ℕ → Finset (Fin M)) (α a b : Fin M → ℝ),
      Member A X o R ε K v φ (fun i => (C i).card) ∧ ArcData (thick A X) φ K M m C α a b ε

/-- **The limit** of a sequence of such data; all late members of a subsequence are near it. -/
def ArcLimit : Prop :=
  ∀ (K : ℕ) (H : ℕ → ℝ → ℝ) (φ : ℕ → ℕ → ℝ) (M : ℕ → ℕ) (m : ℕ → ℤ) (C : ∀ k, ℕ → Finset (Fin (M k))) (α a b : ∀ k, Fin (M k) → ℝ) (ε : ℕ → ℝ),
    (∀ k, ArcData (H k) (φ k) K (M k) (m k) (C k) (α k) (a k) (b k) (ε k)) → Filter.Tendsto ε Filter.atTop (nhds 0) →
    ∃ (N : ℕ) (m' : ℤ) (α' a' b' : Fin N → ℝ) (H' : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)), LimitData N m' α' a' b' H' Z S ∧
      ∀ η > (0 : ℝ), ∀ k₀ : ℕ, ∃ k ≥ k₀, (∀ θ, |H k θ - H' θ| ≤ η) ∧
        ∀ i, (C k i).Nonempty → (∀ z ∈ Z, η ≤ |φ k i - z|) → (C k i).card = (S (φ k i)).card

/-- A set of new points over a block of `B` sides, in the frame of its first side: `(ξ, y)` = along the side and outwards. -/
def Pattern (B : ℕ) (Y ρ : ℝ) (Q : Finset (ℝ × ℝ)) : Prop :=
  (∀ c ∈ Q, 3 ≤ c.1 ∧ c.1 ≤ B - 3 ∧ √3 / 2 + ρ ≤ c.2 ∧ c.2 ≤ Y ∧ (1 + ρ ≤ c.2 ∨ ∃ k : ℤ, c.1 = k + 1 / 2)) ∧
    ∀ c ∈ Q, ∀ c' ∈ Q, c ≠ c' → 1 ≤ (c.1 - c'.1) ^ 2 + (c.2 - c'.2) ^ 2

/-- **Section 1.9, separation and diameter.** Keep the points of `A` in the cell and put a pattern over each of some disjoint blocks of `B` sides; if all heights
stay `ε₀` below `H + f`, `f` odd under the half turn, the new set is 1-separated and has a smaller diameter. -/
def Glue : Prop :=
  ∀ (H f : ℝ → ℝ), Continuous H → Function.Periodic H (2 * Real.pi) → Continuous f → Function.Periodic f (2 * Real.pi) →
    (∀ θ, f (θ + Real.pi) = -f θ) → ∀ ε₀ > (0 : ℝ), (∀ θ, ε₀ ≤ H θ + f θ) → ∀ (B : ℕ) (Y ρ : ℝ), 0 < ρ →
    ∃ η > (0 : ℝ), ∃ R₀ : ℝ, ∀ (A X : Finset ℝ²) (o : ℝ²) (R : ℝ) (K : ℕ) (v : ℕ → ℝ²) (φ : ℕ → ℝ) (r : ℕ → ℕ),
      Member A X o R η K v φ r → R₀ ≤ R → (∀ θ, |thick A X θ - H θ| ≤ η) → ∀ (T : Finset ℕ) (Q : ℕ → Finset (ℝ × ℝ)),
        (∀ t ∈ T, (t + 1) * B ≤ X.card) → (∀ t ∈ T, Pattern B Y ρ (Q t)) →
        (∀ t ∈ T, ∀ c ∈ Q t, c.2 ≤ H (φ (t * B)) + f (φ (t * B)) - ε₀) →
        ∃ A' : Finset ℝ², A'.card = (A.filter (fun x => x ∈ convexHull ℝ (X : Set ℝ²))).card + ∑ t ∈ T, (Q t).card ∧
          Sep (A' : Set ℝ²) ∧ Metric.diam (A' : Set ℝ²) < Metric.diam (A : Set ℝ²)

/-- **Section 1.9** for one large set near the limit: at least as many points, 1-separated, with a smaller diameter. -/
def Rebuild : Prop :=
  ∀ (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)), LimitData N m α a b H Z S → ∀ K : ℕ,
    ∃ η > (0 : ℝ), ∃ R₀ : ℝ, ∀ (A X : Finset ℝ²) (o : ℝ²) (R : ℝ) (v : ℕ → ℝ²) (φ : ℕ → ℝ) (r : ℕ → ℕ),
      Member A X o R η K v φ r → R₀ ≤ R → (∀ θ, |thick A X θ - H θ| ≤ η) →
      (∀ i, r i ≠ 0 → (∀ z ∈ Z, η ≤ |φ i - z|) → r i = (S (φ i)).card) →
        ∃ A' : Finset ℝ², A.card ≤ A'.card ∧ Sep (A' : Set ℝ²) ∧ Metric.diam (A' : Set ℝ²) < Metric.diam (A : Set ℝ²)

end E99Hoop.Corner
