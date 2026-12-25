module

public import E99Hoop.Basic
public import E99Hoop.Frame

@[expose] public section

/-!
# Interface: the limit of a sequence of hoops, and what Sections 2 to 6 and GAIN30 say about it

`HoopSeq A`: bare hoops that are minimal optima, with diameters → ∞ (Section 2.5). `HoopLimit A`: the limit object along the sequence `A`,
by its defining properties only: the triangulations, the limit measure `μ` of the excess, the classes `E i` with their directions, the
density `a` of `μ` on the unit circle. Everything else is a statement about it, one `def … : Prop` each:

* `LimitExists` (Section 2), `TraceParts` (Lemma 2.2 (b)), `OneClassOfNoMass` (end of 8.1), `RimMass` (measure theory);
* `RimFloor b` (Corollary 3.12), `FluxBound b` (Proposition 3.10 with Gauss–Green, in the density calculus);
* `Exchange` (Theorem 5.1), `ExchangeFree` (Corollary 5.2), `RimPrice b` (Theorem 6.1), `RimPrice30` (Theorem G).

`b` is the floor, .2044 in the text. In the density calculus `μ(open disk)/b` takes the place of the text's length `H¹(J)`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

noncomputable section

/-- Bare hoops that are minimal optima, with diameters tending to ∞. -/
structure HoopSeq (A : ℕ → Finset ℝ²) : Prop where
  opt : ∀ n, Erdos99Lean.IsMinimalOptimum (A n).card (A n)
  bare : ∀ n, Erdos99Lean.IsBareHoop (A n)
  diam : Tendsto (fun n => Metric.diam (A n : Set ℝ²)) atTop atTop

/-- Half the diameter, the scale `R`. -/
def radius (A : Finset ℝ²) : ℝ := Metric.diam (A : Set ℝ²) / 2

/-- The centroid of a triangle. -/
def centroid (T : Finset ℝ²) : ℝ² := (1 / 3 : ℝ) • ∑ t ∈ T, t

/-- The class `E` has the trace at the point `e α` of the unit circle: it fills the disk near this point up to `o(r²)`. -/
def HasTrace (E : Set ℝ²) (α : ℝ) : Prop :=
  Tendsto (fun r : ℝ => volume.real ((Metric.ball 0 1 ∩ Metric.ball (e α) r) \ E) / r ^ 2) (𝓝[>] 0) (𝓝 0)

/-- The limit object of Section 2.5 along the whole sequence `A` (pass to a subsequence first). -/
structure HoopLimit (A : ℕ → Finset ℝ²) where
  /-- the centres -/
  o : ℕ → ℝ²
  /-- one Delaunay triangulation of each hoop -/
  tri : ℕ → Finset (Finset ℝ²)
  del : ∀ n, IsDelaunay (A n) (tri n)
  /-- C5: the scaled hulls tend to the unit disk -/
  round : ∀ ε > 0, ∀ᶠ n in atTop, Metric.closedBall (o n) ((1 - ε) * radius (A n)) ⊆ convexHull ℝ (A n : Set ℝ²) ∧
    convexHull ℝ (A n : Set ℝ²) ⊆ Metric.closedBall (o n) ((1 + ε) * radius (A n))
  /-- the limit measure -/
  μ : Measure ℝ²
  fin : IsFiniteMeasure μ
  /-- (2.6): the excess, divided by `R` and placed at the scaled centroids, converges weakly to `μ` -/
  weak : ∀ f : ℝ² → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o n))) atTop (𝓝 (∫ x, f x ∂μ))
  /-- the index set of the classes -/
  ι : Type
  countable : Countable ι
  /-- the classes, disjoint measurable subsets of the open unit disk that cover it up to area 0 -/
  E : ι → Set ℝ²
  meas : ∀ i, MeasurableSet (E i)
  disj : Pairwise (Function.onFun Disjoint E)
  sub : ∀ i, E i ⊆ Metric.ball 0 1
  cover : volume (Metric.ball (0 : ℝ²) 1 \ ⋃ i, E i) = 0
  /-- the directions `θ_i^n` and their limits `θ_i`, modulo 60° -/
  dir : ι → ℕ → ℝ
  θ : ι → ℝ
  dir_lim : ∀ i, Tendsto (fun n => tiltDist (dir i n) (θ i)) atTop (𝓝 0)
  /-- 2.1 (a): the directions of different classes are far apart at the scale `1/R` -/
  far : ∀ i j, i ≠ j → Tendsto (fun n => radius (A n) * tiltDist (dir i n) (dir j n)) atTop atTop
  /-- 2.1 (b): near almost every point of `E i` lattices of the direction of the class, up to `O(1/R)`, fit the hoops on small disks,
  as well as one likes -/
  fits : ∀ i, ∀ᵐ x, x ∈ E i → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ (y : ℝ²) (s : ℝ), 0 < s → s ≤ s₀ → dist x y ≤ s / 4 →
    ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (θL : ℝ) (oL : ℝ²),
      Fits (unitLattice θL oL) (A n : Set ℝ²) (Metric.closedBall (o n + radius (A n) • y) (radius (A n) * s)) σ (ε * (radius (A n) * s) ^ 2) ∧
      radius (A n) * tiltDist θL (dir i n) ≤ C
  /-- the density of `μ` on the unit circle -/
  a : ℝ → ℝ
  a_lim : ∀ᵐ α, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a α))

attribute [instance] HoopLimit.fin HoopLimit.countable

namespace HoopLimit

variable {A : ℕ → Finset ℝ²} (L : HoopLimit A)

/-- `K_E`: the angles at which the class `i` has the trace. -/
def K (i : L.ι) : Set ℝ := {α | HasTrace (L.E i) α}

/-- `τ_E(α) = α + 90° - θ_E`: the tilt of the class `i` against the rim at `e α`. -/
def tilt (i : L.ι) (α : ℝ) : ℝ := α + π / 2 - L.θ i

/-- The mass of the closed unit disk, the limit of `Ex(A_n)/R_n`. -/
def mass : ℝ := L.μ.real (Metric.closedBall 0 1)

/-- The mass of the open unit disk. -/
def inner : ℝ := L.μ.real (Metric.ball 0 1)

end HoopLimit

/-- One full turn of angles. -/
abbrev turn : Set ℝ := Set.Ioc 0 (2 * π)

/-- **Section 2**: every sequence of hoops has a subsequence with a limit object. -/
def LimitExists : Prop :=
  ∀ A : ℕ → Finset ℝ², HoopSeq A → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (HoopLimit (A ∘ φ))

/-- **Lemma 2.2 (b)**: the trace sets are measurable, and at almost every angle some class has the trace. -/
def TraceParts : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ L : HoopLimit A, (∀ i, MeasurableSet (L.K i)) ∧ ∀ᵐ α, ∃ i, α ∈ L.K i

/-- **End of 8.1**: if the open disk has no mass, one class has the trace at almost every angle. -/
def OneClassOfNoMass : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ L : HoopLimit A, L.inner = 0 → ∃ i, ∀ᵐ α, α ∈ L.K i

/-- The density on the circle and the open disk together have at most the mass of the closed disk. (Differentiation of measures; nothing on hoops.) -/
def RimMass : Prop :=
  ∀ (A : ℕ → Finset ℝ²) (L : HoopLimit A), IntegrableOn L.a turn ∧ (∫ α in turn, L.a α) + L.inner ≤ L.mass

/-- **Corollary 3.12**: the rim costs at least `b` per unit of length. -/
def RimFloor (b : ℝ) : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ L : HoopLimit A, ∀ᵐ α, b ≤ L.a α

/-- **Proposition 3.10 with Gauss–Green (P3 (c), P4, P5 of the density calculus)**: give each class `i` a Lipschitz function `ψ i`, any two of them
with a `κ`-Lipschitz difference. The integrals of the derivatives of `ψ i` along the rim over the parts `K i` add up to at most `κ·μ(open disk)/b`. -/
def FluxBound (b : ℝ) : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ (L : HoopLimit A) (ψ : L.ι → ℝ² → ℝ) (Λ κ : NNReal), (∀ i, LipschitzWith Λ (ψ i)) →
    (∀ i j, LipschitzWith κ (fun z => ψ i z - ψ j z)) →
    ∑' i, ∫ α in L.K i ∩ turn, deriv (fun t => ψ i (e t)) α ≤ κ * (L.inner / b)

/-- **Theorem 5.1**: keep the class `i` over the part `S` of its rim, put flat walls over its lattice elsewhere. -/
def Exchange : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι) (S : Set ℝ), MeasurableSet S → S ⊆ L.K i →
    L.mass ≤ (∫ α in turn ∩ S, L.a α) + ∫ α in turn \ S, w (L.tilt i α)

/-- **Corollary 5.2**, without a class and without a limit object: the excess of long hoops is at most the integral of `w` over a full turn,
in the limit. -/
def ExchangeFree : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ 𝒯 : ℕ → Finset (Finset ℝ²), (∀ n, IsDelaunay (A n) (𝒯 n)) →
    ∀ ε > 0, ∀ᶠ n in atTop, Ex (𝒯 n) ≤ ((∫ α in turn, w α) + ε) * radius (A n)

/-- **Theorem 6.1**: the rim costs at least the best free wall at its tilt, or `√3·b`. -/
def RimPrice (b : ℝ) : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i → min (w (L.tilt i α)) (√3 * b) ≤ L.a α

/-- **Theorem G**: near tilt 30° the rim costs at least `c_* - ε`. (The proof gives one `x₀` for all hoops; the last step needs it for one limit
object only, and this weaker form is what is asked for.) -/
def RimPrice30 : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ (L : HoopLimit A), ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ᵐ α, α ∈ L.K i →
    tiltDist (L.tilt i α) (π / 6) ≤ x₀ → cStar - ε ≤ L.a α

end

end E99Hoop
