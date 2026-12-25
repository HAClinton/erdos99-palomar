module

public import E99Hoop.Interfaces.WallCosts

@[expose] public section

/-!
# Flat walls: the statements the files of `E99Hoop/Wall/` share (Lean push HWALL)

Each `def … : Prop` is a target of one file; the others may take it as a hypothesis until that file stands. Nothing is proved here but small facts.

* `LatSum`: the sum over the sites of a unit lattice in a stretch of a piecewise linear function of the height is its integral.
* `StretchChange`: the ramp cost of a wall doesn't depend on the ramp.
* `Equidist`: at a good tilt the sites with depth in an interval have the right frequency, uniformly.
* `Tmpl`, `ListValid`, `ListBound`: Lemma 4.7 for real templates at one tilt.
* `RepeatWall`: a good finite stretch at a good tilt gives walls at all near tilts (Lemma 4.4).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- The part of the lattice over a stretch. -/
def latStretch (τ : ℝ) (o : ℝ²) (s N : ℝ) : Set ℝ² := {p ∈ unitLattice τ o | s ≤ p 0 ∧ p 0 < s + N}

/-- **Lattice sums of a function of the height.** `φ` is Lipschitz with constant `L`, bounded by 1, zero off `[A, B]`, and affine on the interval of radius 2 round
every height that is farther than 2 from all kinks. Then `(√3/2)·Σ φ(p 1)` over a stretch is `N ∫φ`, up to `C(L·(number of kinks)·(N + 1) + (B - A + 1))`. -/
def LatSum : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (o : ℝ²) (φ : ℝ → ℝ) (L A B : ℝ) (kinks : Finset ℝ) (s N : ℝ), 0 ≤ L → A ≤ B → 0 ≤ N →
    (∀ y z, |φ y - φ z| ≤ L * |y - z|) → (∀ y, |φ y| ≤ 1) → (∀ y, y ∉ Set.Icc A B → φ y = 0) →
    (∀ y, (∀ k ∈ kinks, 2 < |y - k|) → ∃ a b : ℝ, ∀ z, |z - y| ≤ 2 → φ z = a * z + b) →
    |√3 / 2 * (∑ᶠ p ∈ latStretch τ o s N, φ (p 1)) - N * ∫ y, φ y| ≤ C * (L * kinks.card * (N + 1) + (B - A + 1))

/-- **The ramp doesn't matter** (Lemmas 4.1, X1): for one wall two ramps give the same cost, up to `C·N(1/K + 1/K')` and end terms. -/
def StretchChange : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (o : ℝ²) (X : Set ℝ²) (T₀ T K T' K' s N : ℝ), IsWallBelow (unitLattice τ o) X T₀ → 0 ≤ T₀ → T₀ ≤ T → T₀ ≤ T' → 1 ≤ K → 1 ≤ K' →
    0 ≤ N → |stretchCost X T K s N - stretchCost X T' K' s N| ≤ C * (N * (1 / K + 1 / K') + (T + K + T' + K' + 1))

/-- The sites of a stretch with depth in `(lo, hi]`. -/
def depthSites (τ : ℝ) (o : ℝ²) (s N lo hi : ℝ) : Set ℝ² := {p ∈ latStretch τ o s N | lo < -p 1 ∧ -p 1 ≤ hi}

/-- **Lemma 4.3 (c), first part**: at a good tilt the number of sites over a stretch with depth in `(lo, hi]` is `(hi - lo)N/h + o(N)`, uniformly in the
stretch and in the position of the lattice. (`h = √3/2`.) -/
def Equidist : Prop :=
  ∀ τ : ℝ, GoodTilt τ → ∀ lo hi : ℝ, lo ≤ hi → ∀ ε > 0, ∃ N₀ : ℝ, ∀ N ≥ N₀, ∀ (o : ℝ²) (s : ℝ),
    |√3 / 2 * ((depthSites τ o s N lo hi).ncard : ℝ) - (hi - lo) * N| ≤ ε * N

/-- The site `(i, j)` of the lattice `L₀ = unitLattice 0 0`. -/
def site0 (c : ℤ × ℤ) : ℝ² := (c.1 : ℝ) • e 0 + (c.2 : ℝ) • e (0 + π / 3)

/-- The height `⟨v, n(τ)⟩ = v 0 sin τ + v 1 cos τ` of a vector of the frame of `L₀`: the second coordinate of `rot τ v`. -/
def ht (τ : ℝ) (v : ℝ²) : ℝ := v 0 * Real.sin τ + v 1 * Real.cos τ

theorem rot_one (τ : ℝ) (v : ℝ²) : (rot τ v) 1 = ht τ v := by
  simp only [rot, ht, PiLp.add_apply, PiLp.smul_apply, J_one_coord, smul_eq_mul]
  ring

/-- **A window**: near every site of depth in `(lo, hi]` the sites of `Z` are taken out and the points of `A` put in. Both are written in the frame of `L₀`, seen
from the site. -/
structure Tmpl where
  Z : Finset (ℤ × ℤ)
  A : Finset ℝ²
  lo : ℝ
  hi : ℝ

/-- The gain of a window: points put in, less sites taken out. -/
def Tmpl.gain (t : Tmpl) : ℝ := (t.A.card : ℝ) - t.Z.card

/-- **(T), (W1), (W2) at the one tilt `τ`**, for real templates. A gain isn't asked to be positive. -/
structure ListValid {ι : Type} (τ : ℝ) (W : ι → Tmpl) : Prop where
  /-- (T) -/
  sep : ∀ i, Sep ((W i).A : Set ℝ²)
  /-- (W1), the window and the new points -/
  lo_nonneg : ∀ i, 0 ≤ (W i).lo
  lo_le : ∀ i, (W i).lo ≤ (W i).hi
  low : ∀ i, ∀ a ∈ (W i).A, ht τ a ≤ (W i).lo
  /-- (W1), the sites that are too near to a new point and aren't taken out -/
  high : ∀ i, ∀ a ∈ (W i).A, ∀ c : ℤ × ℤ, c ∉ (W i).Z → dist a (site0 c) < 1 → (W i).hi ≤ ht τ (site0 c)
  /-- (W2) -/
  apart : ∀ i i', ∀ c : ℤ × ℤ, (i = i' → c ≠ 0) → ∀ a ∈ (W i).A, ∀ a' ∈ (W i').A, dist (a - a') (site0 c) < 1 →
    (W i).hi - ht τ (site0 c) ≤ (W i').lo ∨ (W i').hi ≤ (W i).lo - ht τ (site0 c)

/-- **Lemma 4.7**: a valid list gives a wall of cost `√3/4 - Σ g(hi - lo)`. -/
def ListBound : Prop :=
  ∀ (n : ℕ) (τ : ℝ) (W : Fin n → Tmpl), GoodTilt τ → ListValid τ W →
    √3 / 4 - ∑ i, (W i).gain * ((W i).hi - (W i).lo) ∈ wallCosts τ

/-- **The heart of Lemma 4.4, for finite pieces.** `τ₀` is a good tilt. There is a constant `C`, and for every `ε` a bound `S`, such that every finite piece of a wall
at tilt `τ₀` over a stretch `[0, N)`, with skin depth `T`, ramp `K ≥ 10` and cost at most `c·N`, gives walls at all tilts near `τ₀` (how near depends on the piece) of
cost at most `c + ε + C/K + S(T + K + 1)/N`. (The error is linear in `T + K`: `WallFinite` needs that.) -/
def RepeatWall : Prop :=
  ∀ τ₀ : ℝ, GoodTilt τ₀ → ∃ C : ℝ, ∀ ε > 0, ∃ S : ℝ, 0 ≤ S ∧ ∀ (T K N c : ℝ) (o : ℝ²) (X : Set ℝ²), 0 ≤ T → 10 ≤ K → 1 ≤ N → Sep X → (∀ p ∈ X, p 1 ≤ 0) →
    (∀ p : ℝ², 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ₀ o)) → stretchCost X T K 0 N ≤ c * N →
    ∃ r > 0, ∀ τ : ℝ, |τ - τ₀| ≤ r → ∃ c' ∈ wallCosts τ, c' ≤ c + ε + C / K + S * (T + K + 1) / N

theorem w_le_of_mem (hb : WallPacking) {τ c : ℝ} (h : c ∈ wallCosts τ) : w τ ≤ c := csInf_le (hb.bddBelow τ) h

end

end E99Hoop
