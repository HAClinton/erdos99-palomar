module

public import E99Hoop.Rim.Statement
public import E99Hoop.Price.Coords

@[expose] public section

/-!
# Section 6.7, a shortest bad run: the parts and their statements (Lean push HRIM)

The proof of `RimPrice b` (Theorem 6.1) goes by induction on the length of a run (in place of a shortest bad run). It differs from the text in case (T): no block limit with
traces is taken at the rim. In its place stands a choice of two scales inside the run (`LongStep`), where all but a small share of the run is clean at every scale between them; the limit
is only used for `StripPrice`, a statement on one finite set in a rectangle.

* `Right`: the runs of the text's class 𝒬; `NotBad`: the negation of the text's word bad; `share V a N`: the number of the exceptional sides of the run;
* `FirstRun`: the first run `Q₀` (density points, Lemma 2.3); `ExcFew`: few exceptional sides; `SharpFew`: few sides in sharply turning runs (in place of C7);
* `LongStep b`: case (T); its parts: `FlatWindow` (a short piece of the rim is a straight line), `RimPay b` ((T1)), `StripPrice b` ((T2) with (6.10));
* cases (F) and (H) are HFLAT's `ShortRun` and `BlockPrice b`.

Rows proposed (the registry holds the reviewed verdict): none of its own; Theorem 6.1 of the text from Lemma 6.2 and Proposition 6.3.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace ShortRun

open Rim Price

noncomputable section

variable {A : Finset ℝ²}

/-- The rectangle with positions in `[t₁, t₂]` along `e φ` and levels in `[y₁, y₂]` along `e (φ + 90°)`, both measured from `z₀`. -/
def win (z₀ : ℝ²) (φ t₁ t₂ y₁ y₂ : ℝ) : Set ℝ² := {z | (t₁ ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ t₂) ∧ y₁ ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ y₂}

/-- **The class 𝒬 of 6.7**: clean runs with a lattice whose direction is near the reference direction `θr`. -/
structure Right (H : RimData A) (ι σ ϑ η θr : ℝ) (a : ℤ) (N : ℕ) : Prop where
  clean : H.Clean ι ϑ a N
  lat : ∃ (θ : ℝ) (p : ℝ²), H.FitsStrip ι σ a N θ p ∧ tiltDist θ θr ≤ 4 * η / N

/-- The number of the sides of the run that are in `V`. -/
def share (V : Finset ℤ) (a : ℤ) (N : ℕ) : ℝ := ((V.filter fun j => a ≤ j ∧ j < a + N).card : ℝ)

/-- The run is not bad: it costs more than `g` a side, less its exceptional sides. -/
def NotBad (H : RimData A) (ι g : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ) : Prop := g * N - share V a N < H.cost ι a N

/-- Any two lattices that fit the strip of one run have nearly one direction: the second claim of (6.1), for given constants. -/
def Unique (ι σ η N₀ : ℝ) : Prop :=
  ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 →
    ∀ (θ θ' : ℝ) (p p' : ℝ²), H.FitsStrip ι σ a N θ p → H.FitsStrip ι σ a N θ' p' → tiltDist θ θ' ≤ η / (2 * N)

/-- **Case (T).** A run that is long against `√D` is not bad if no shorter run of the class inside it is bad. -/
def LongStep (b : ℝ) : Prop :=
  ∃ ι₀ > 0, ∀ ι : ℝ, 0 < ι → ι ≤ ι₀ → ∀ η σ ϑ N₀ : ℝ, 0 < η → η < 1 / 100 → 0 < σ → σ ≤ ι₀ → 0 < ϑ → ϑ ≤ ι * b / 8 → Unique ι σ η N₀ →
    ∃ Λ : ℝ, ∃ ρ₀ > 0, ∃ D₀ : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), 0 ≤ g → g ≤ √3 * b → D₀ ≤ H.D →
      Λ * √H.D ≤ N → (N : ℝ) ≤ ρ₀ * H.D → Right H ι σ ϑ η θr a N →
      (∀ (a' : ℤ) (N' : ℕ), a ≤ a' → a' + N' ≤ a + N → N' < N → N₀ ≤ N' → Right H ι σ ϑ η θr a' N' → NotBad H ι g V a' N') → NotBad H ι g V a N

/-- **The first run.** At almost every angle `α` where the class `i` has the trace, the runs over short arcs round `e α` are clean, cost at most `a(α) + ε` a side, and the tilt
of every side against their lattice is near the tilt of the class. -/
def FirstRun : Prop :=
  ∃ σ₀ > 0, ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i →
    ∀ ι σ ϑ N₀ : ℝ, 0 < ι → ι ≤ 1 / 100 → 0 < σ → σ ≤ σ₀ → 0 < ϑ →
      (∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 → H.Clean ι ϑ a N → ∃ (θ : ℝ) (p : ℝ²), H.FitsStrip ι σ a N θ p) →
      ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∀ᶠ n in Filter.atTop, ∃ (H : RimData (A n)) (a : ℤ) (N : ℕ) (θr : ℝ) (p : ℝ²),
        ρ / 2 * H.D ≤ N ∧ (N : ℝ) ≤ ρ * H.D ∧ H.Clean ι ϑ a N ∧ H.FitsStrip ι σ a N θr p ∧ H.cost ι a N ≤ (L.a α * (1 + 10 * ι) + ε) * N ∧
        ∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) (L.tilt i α) ≤ 3 * ρ

/-- **Few exceptional sides.** At almost every tilt `τ₀`: in a run whose sides have tilts within `3ρ` of `τ₀`, all but `εN` sides have a good tilt `τ` within `1/√D` of their own
with `w τ ≥ w τ₀ - ε`. -/
def ExcFew : Prop :=
  ∀ᵐ τ₀ : ℝ, GoodTilt τ₀ ∧ NoCoincidence τ₀ ∧ ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ D₀ : ℝ,
    ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (θr : ℝ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
      (∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ 3 * ρ) →
      ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ j, a ≤ j → j < a + N → j ∉ V →
        ∃ τ, GoodTilt τ ∧ √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ w τ₀ - ε ≤ w τ

/-- **Few sides in sharply turning runs.** -/
def SharpFew : Prop :=
  ∀ ε > 0, ∃ K : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 100 → ∃ D₀ : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
    ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ (a' : ℤ) (N' : ℕ), 1 ≤ N' → a ≤ a' → a' + N' ≤ a + N →
      H.turn a' N' ≤ K * N' / H.D ∨ ∀ j, a' ≤ j → j < a' + N' → j ∈ V

/-- **A short piece of the rim is nearly straight.** Seen from the corner `a`, along the side `a` (levels count inwards), with all errors at most `κN`:
* `deep`: a point whose position is well inside the run `(a + u, v)` lies in the column of that run, its depth is its level, and it is far from the end radii;
* `shallow`: the same for the points of the hull near the rim;
* `above`: the hull stays above the level `-κN`; `corner`, `side`: the corners are where they would be on a line, and the sides have nearly one direction. -/
structure Flat (H : RimData A) (κ : ℝ) (a : ℤ) (N : ℕ) : Prop where
  deep : ∀ (u v : ℕ) (z : ℝ²), u + v ≤ N → u + κ * N ≤ pos (H.c a) (H.α a) z → pos (H.c a) (H.α a) z ≤ u + v - κ * N →
    κ * N ≤ lvl (H.c a) (H.α a) z → lvl (H.c a) (H.α a) z ≤ N / 5 →
    z ∈ H.band (a + u) v (lvl (H.c a) (H.α a) z - κ * N) (lvl (H.c a) (H.α a) z + κ * N) ∧ z ∈ H.ends (a + u) v
  shallow : ∀ (u v : ℕ) (z : ℝ²) (y : ℝ), u + v ≤ N → u + κ * N ≤ pos (H.c a) (H.α a) z → pos (H.c a) (H.α a) z ≤ u + v - κ * N →
    z ∈ hull A → lvl (H.c a) (H.α a) z ≤ y → 0 ≤ y → y ≤ N / 5 → z ∈ H.band (a + u) v 0 (y + κ * N)
  above : ∀ z ∈ hull A, 0 ≤ pos (H.c a) (H.α a) z → pos (H.c a) (H.α a) z ≤ N → -(κ * N) ≤ lvl (H.c a) (H.α a) z
  corner : ∀ j : ℕ, j ≤ N → |pos (H.c a) (H.α a) (H.c (a + j)) - j| ≤ κ * N ∧ |lvl (H.c a) (H.α a) (H.c (a + j))| ≤ κ * N
  side : ∀ j : ℕ, j ≤ N → 0 ≤ H.α (a + j) - H.α a ∧ H.α (a + j) - H.α a ≤ κ

/-- Runs that are short against `D` are nearly straight. -/
def FlatWindow : Prop :=
  ∀ κ > 0, κ ≤ 1 / 100 → ∃ ρ₀ > 0, ∃ N₀ : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ ρ₀ * H.D → Flat H κ a N

/-- **(T1).** The rim over a clean run that is long against `√D` costs at least `b` a side, whatever its lattice: only few sides are nearly parallel to a row. -/
def RimPay (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 200 → ∀ κ > 0, ∃ ϑ > 0, ∃ Λ : ℝ, ∃ ρ₀ > 0, ∃ D₀ : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), D₀ ≤ H.D →
    Λ * √H.D ≤ N → (N : ℝ) ≤ ρ₀ * H.D → exIn H.tri (H.band a N (ι * N / 64) (ι * N)) ≤ ϑ * N →
    (b - C * ι - κ) * N ≤ exIn H.tri (H.band a N 0 (ι * N / 2))

/-- **(T2), (6.10).** `K` squares of side `S` stand in a row. At the levels `[q₁S, q₂S]` one lattice fits (up to a small share), over some of the squares, at the levels `[p₁S, p₂S]`,
other lattices, turned by `≥ M/S` against the first; these strips have little excess. Then the excess between the levels `p₁S` and `q₂S` is at least `b` per unit of length of
these squares. `M` and `S₀` depend on the shape and `δ` only. -/
def StripPrice (b : ℝ) : Prop :=
  ∃ σ₀ > 0, ∀ (K : ℕ) (p₁ p₂ q₁ q₂ κ δ : ℝ), 0 < κ → κ < 1 / 4 → 0 < p₁ → p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → 0 < δ → ∃ M S₀ : ℝ,
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ S θ : ℝ) (o : ℝ²) (W : Finset ℕ) (θW : ℕ → ℝ) (oW : ℕ → ℝ²), S₀ ≤ S → Sep (Y : Set ℝ²) →
      IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) → win z₀ φ 0 (K * S) (p₁ * S) (q₂ * S) ⊆ hull Y →
      Fits (unitLattice θ o) Y (win z₀ φ (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) σ₀ (K * (q₂ - q₁) / 4000 * S ^ 2) →
      exIn 𝒯 (win z₀ φ (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) ≤ b * (q₂ - q₁) / 4 * S →
      (∀ k ∈ W, k < K ∧ Fits (unitLattice (θW k) (oW k)) Y (win z₀ φ ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) σ₀ ((p₂ - p₁) / 4000 * S ^ 2) ∧
        exIn 𝒯 (win z₀ φ ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) ≤ b * (p₂ - p₁) / 4 * S ∧ M ≤ S * tiltDist (θW k) θ) →
      (b * (1 - 2 * κ) * W.card - δ) * S ≤ exIn 𝒯 (win z₀ φ 0 (K * S) (p₁ * S) (q₂ * S))

end

end ShortRun

end E99Hoop
