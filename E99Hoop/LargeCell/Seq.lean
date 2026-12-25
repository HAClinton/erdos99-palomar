module

public import E99Hoop.SecOne.SatUses
public import E99Hoop.Interfaces.SectionOne
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section

/-!
# E99Hoop, Section 1: one large cell (Lean push HLARGE): the setting and the statements between the parts

A sequence of lex-minimal optima whose sizes tend to infinity; every "o(1)" of the text's sections 1.5.4 and 1.6 is a statement "for all ε,
eventually along the ultrafilter `U`". `S.D k` is the diameter, `S.R k = D/2`, `S.o k` the centre, `S.pl k p` the scaled midpoint of an edge p.

The chain (the order in which the constants are chosen is the order of the quantifiers here):
* `ShortSides S`: all sides of F have length o(R) (Lemma 1.18, first part);
* `SmallCells S`: all exceptional cells have o(R) sides (case (B)); otherwise `LargeCell κ` holds along `U` (case (A));
* `IsPhase S ω`: for all θ, c > 0 only o(R) strips with at least cR rhombi have an edge direction farther than θ from the six directions
  `e (ω + mπ/3)` (Lemmas 1.20, 1.21);
* `S.net k ω J`: over the family of `e ω`, the number of strips that start in J less the number of those that end in J;
  `EqOne`, `EqTwo` (the two equations of Lemma 1.22, sharp, on an arc);
* `HasProfile S ω` (Lemma 1.22, solved): the net numbers on the two sides of the circle below the height x are `R · prof x`;
* `Spans S ω`: a strip of the family goes from the bottom to the top;
* three such families are impossible (Lemma 1.14).
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

/-- The ultrafilter along which all limits are taken. -/
def U : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

/-- A sequence of lex-minimal optima whose sizes tend to infinity. -/
structure LexSeq where
  n : ℕ → ℕ
  A : ℕ → Finset ℝ²
  lex : ∀ k, IsLexMinimalOptimum (n k) (A k)
  three : ∀ k, 3 ≤ n k
  tend : Tendsto n atTop atTop

variable (S : LexSeq)

namespace LexSeq

/-- The diameter. -/
def D (k : ℕ) : ℝ := Metric.diam (S.A k : Set ℝ²)

/-- Half the diameter. -/
def R (k : ℕ) : ℝ := S.D k / 2

/-- The centre. -/
def o (k : ℕ) : ℝ² := hullCentre (S.A k)

/-- The scaled midpoint of a directed edge. -/
def pl (k : ℕ) (p : ℝ² × ℝ²) : ℝ² := place (S.o k) (S.R k) p

/-- The last edge of the strip that starts at p. -/
def fin (k : ℕ) (p : ℝ² × ℝ²) : ℝ² × ℝ² := hopEnd (core (S.A k)) p

/-- The strip that starts at p, run backwards. -/
def rv (k : ℕ) (p : ℝ² × ℝ²) : ℝ² × ℝ² := revDart (S.fin k p)

/-- The number of rhombi of the strip that starts at p. -/
def len (k : ℕ) (p : ℝ² × ℝ²) : ℕ := hopLen (core (S.A k)) p

/-- The (oriented) strips. -/
def st (k : ℕ) : Finset (ℝ² × ℝ²) := strips (S.A k)

/-- The sides of the exceptional cells, with their cells. -/
def exS (k : ℕ) : Finset ((_ : Finset ℝ²) × (ℝ² × ℝ²)) := (excCells (S.A k)).sigma (fun X => ccwSides X)

/-- `f = o(R)` (from above). -/
def Negl (f : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ k in U, f k ≤ ε * S.R k

/-- `f = o(R²)` (from above). -/
def Negl2 (f : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ k in U, f k ≤ ε * S.R k ^ 2

/-- The family of the strips whose edge direction is near `e ω` (one orientation of each strip). -/
def fam (k : ℕ) (ω : ℝ) : Finset (ℝ² × ℝ²) := (S.st k).filter (fun p => ‖edir p - e ω‖ ≤ 1 / 20)

end LexSeq

/-- The indicator of a set of places. -/
def ind (J : Set ℝ²) (y : ℝ²) : ℝ := if y ∈ J then 1 else 0

namespace LexSeq

/-- Starts less ends of the family of `e ω` in the set J of places. -/
def net (k : ℕ) (ω : ℝ) (J : Set ℝ²) : ℝ := ∑ p ∈ S.fam k ω, (ind J (S.pl k p) - ind J (S.pl k (S.fin k p)))

end LexSeq

/-- The convex cone of the directions from a to b (for `a < b < a + π`), closed at a and open at b. -/
def cone (a b : ℝ) : Set ℝ² := {y | 0 ≤ cross (e a) y ∧ 0 < cross y (e b)}

/-- All sides of F are short. -/
def ShortSides : Prop := ∀ c > 0, ∀ᶠ k in U, ∀ p ∈ edgesT (S.A k), dist p.1 p.2 ≤ c * S.R k

/-- Case (B) of Lemma 1.18: all exceptional cells are small. -/
def SmallCells : Prop := ∀ c > 0, ∀ᶠ k in U, ∀ X ∈ excCells (S.A k), (X.card : ℝ) ≤ c * S.R k

/-- Long strips have the six directions of `ω` (Lemma 1.21). -/
def IsPhase (ω : ℝ) : Prop := ∀ θ > 0, ∀ c > 0, S.Negl (fun k =>
  (((S.st k).filter (fun p => c * S.R k ≤ S.len k p ∧ ∀ m : ℤ, θ < ‖edir p - e (ω + m * (Real.pi / 3))‖)).card : ℝ))

/-- The first equation of Lemma 1.22, on the arc from a to b. -/
def EqOne (ω a b : ℝ) : Prop := Tendsto (fun k => (S.R k)⁻¹ • (S.net k ω (cone a b) • e ω +
  S.net k (ω + 2 * Real.pi / 3) (cone a b) • e (ω + 2 * Real.pi / 3) +
  S.net k (ω - 2 * Real.pi / 3) (cone a b) • e (ω - 2 * Real.pi / 3))) U (nhds (e b - e a))

/-- The second equation of Lemma 1.22 on the arc from a to b, with the three signs given. -/
def EqTwo (ω a b s₀ s₁ s₂ : ℝ) : Prop := Tendsto (fun k => (S.R k)⁻¹ * (s₀ * S.net k ω (cone a b) +
  s₁ * S.net k (ω + 2 * Real.pi / 3) (cone a b) + s₂ * S.net k (ω - 2 * Real.pi / 3) (cone a b))) U (nhds 0)

/-- The limit of (net number of starts on one side of the circle below the height x)/R, for `-1 ≤ x ≤ 0`: the primitive of the F of Lemma 1.22. -/
def prof (x : ℝ) : ℝ := if x ≤ -(1 / 2) then 2 / √3 * (1 + x) else 2 * √(1 - x ^ 2) - 2 / √3

/-- Places on the left of the axis of the family of `e ω`, not higher than x. The height of y is `cross (e ω) y`. -/
def lowL (ω x : ℝ) : Set ℝ² := {y | inner ℝ (e ω) y < 0 ∧ cross (e ω) y ≤ x}

/-- Places on the right of the axis, not higher than x. -/
def lowR (ω x : ℝ) : Set ℝ² := {y | 0 ≤ inner ℝ (e ω) y ∧ cross (e ω) y ≤ x}

/-- Lemma 1.22 for the family of `e ω`, lower half. (For the upper half take `ω + π`.) -/
def HasProfile (ω : ℝ) : Prop := ∀ x, -1 < x → x ≤ 0 →
  Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (lowL ω x)) U (nhds (prof x)) ∧
  Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (lowR ω x)) U (nhds (prof x))

/-- A strip of the family of `e ω` goes from the bottom to the top. -/
def Spans (ω : ℝ) : Prop := ∀ η > 0, ∀ᶠ k in U, ∃ p ∈ S.fam k ω,
  cross (e ω) (S.pl k p) ≤ -1 + η ∧ 1 - η ≤ cross (e ω) (S.pl k (S.fin k p))

end

end E99Hoop.LargeC
