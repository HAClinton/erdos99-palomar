module

public import E99Hoop.Rim.Parts
public import E99Hoop.Zigzag.Defs
public import E99Hoop.Box.Defs
public import E99Hoop.Dens.HalfRim

@[expose] public section

/-!
# The block at the scale `√D` and the calibration (Sections 6.3, 6.4 (6.5), 6.6): the setting and the lemmas as statements (Lean push HBLK)

`Runs`: a sequence of runs of hoops `A n`, `N n / √D n → lam`, that turn by at most `K N / D`. The scale is `R n = √D n`, the origin `o n` the last corner of the run, and the
frame `φ` is the limit of `α (i n) + 180°`: `e φ` points against the sides, `e (φ + 90°)` is the outer normal. Nothing is turned: only the limits of the directions enter.

`S.G' ι` is the open rectangle `0 < pos < lam`, `-3 ι lam < lvl < 1`; `S.G ι` its part under the line `lvl = 0`, the block; the rim is `lvl = 0` in between, with the length measure `S.σ ι`.

`Blk S ι θ`: the limit object: a finite measure `μ` that holds the excess at the rim too, the classes on the block (push HBOX's `Box.Classes`), and the class `p` of the
lattices `θ n` of the strips (the text's `E_θ`). A class `j` is the text's `E_p` if `S.Along (K.dir j)`: its directions stay within `O(1/√D)` of those of the sides.

The statements: `BlockExists` (6.3, (6.3)), `RimOther` (3.11), `RimOwn` ((6.8)), `PairSupply` ((6.5)), `VectorExists` and `Calibration` (6.6), measure theory only.
From other pushes: `Box.PairFloor b` (3.10, HBOX), `Rim.FlatSlab` (6.2 in a rectangle, HFLAT), `Zigzag.PriceBounds b`, `Zigzag.SawtoothWall` (HZIG).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

/-- **A sequence of runs at the scale `√D`.** -/
structure Runs where
  A : ℕ → Finset ℝ²
  H : ∀ n, Rim.RimData (A n)
  a : ℕ → ℤ
  N : ℕ → ℕ
  i : ℕ → ℤ
  /-- the frame: the limit of `α (i n) + 180°` -/
  φ : ℝ
  lam : ℝ
  K : ℝ
  lam_pos : 0 < lam
  top : Tendsto (fun n => (H n).D) atTop atTop
  len : Tendsto (fun n => (N n : ℝ) / √(H n).D) atTop (𝓝 lam)
  turn : ∀ n, (H n).turn (a n) (N n) ≤ K * N n / (H n).D
  lo : ∀ n, a n ≤ i n
  hi : ∀ n, i n < a n + N n
  dir : Tendsto (fun n => e ((H n).α (i n) + π)) atTop (𝓝 (e φ))

namespace Runs

variable (S : Runs)

/-- The scale. -/
def R (n : ℕ) : ℝ := √(S.H n).D

/-- The origin: the last corner of the run. -/
def o (n : ℕ) : ℝ² := (S.H n).c (S.a n + S.N n)

/-- The direction of the side `i n`. -/
def β (n : ℕ) : ℝ := (S.H n).α (S.i n)

/-- The triangulations. -/
def tri (n : ℕ) : Finset (Finset ℝ²) := (S.H n).tri

/-- The outer normal of the limit rim. -/
def ν : ℝ² := e (S.φ + π / 2)

/-- The rectangle with the rim inside it. -/
def G' (ι : ℝ) : Set ℝ² := {z | 0 < pos 0 S.φ z ∧ pos 0 S.φ z < S.lam ∧ -(3 * ι * S.lam) < lvl 0 S.φ z ∧ lvl 0 S.φ z < 1}

/-- The block. -/
def G (ι : ℝ) : Set ℝ² := Dens.halfPlane 0 S.ν ∩ S.G' ι

/-- Length on the rim. -/
def σ (ι : ℝ) : Measure ℝ² := Dens.lineMeasure 0 (e S.φ) (S.G' ι)

/-- The strip of depths `ι lam` to `2 ι lam`. -/
def strip (ι : ℝ) : Set ℝ² := {z | 0 < pos 0 S.φ z ∧ pos 0 S.φ z < S.lam ∧ -(2 * ι * S.lam) < lvl 0 S.φ z ∧ lvl 0 S.φ z < -(ι * S.lam)}

/-- Directions that stay within `O(1/√D)` of those of the sides of the run. -/
def Along (d : ℕ → ℝ) : Prop := Limit.Near S.R d S.β

/-- A subsequence. -/
def comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : Runs where
  A := S.A ∘ ψ
  H := fun n => S.H (ψ n)
  a := S.a ∘ ψ
  N := S.N ∘ ψ
  i := S.i ∘ ψ
  φ := S.φ
  lam := S.lam
  K := S.K
  lam_pos := S.lam_pos
  top := S.top.comp hψ.tendsto_atTop
  len := S.len.comp hψ.tendsto_atTop
  turn := fun n => S.turn (ψ n)
  lo := fun n => S.lo (ψ n)
  hi := fun n => S.hi (ψ n)
  dir := S.dir.comp hψ.tendsto_atTop

end Runs

/-- **The limit of the blocks.** -/
structure Blk (S : Runs) (ι : ℝ) (θ : ℕ → ℝ) where
  μ : Measure ℝ²
  fin : IsFiniteMeasure μ
  /-- the scaled excess converges weakly, up to the rim -/
  weak : ∀ f : ℝ² → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ S.G' ι →
    Tendsto (fun n => (S.R n)⁻¹ * ∑ T ∈ S.tri n, exF T * f ((S.R n)⁻¹ • (centroid T - S.o n))) atTop (𝓝 (∫ x, f x ∂μ))
  /-- all the mass comes from the costs of the runs -/
  mass : ∀ c : ℝ, (∀ᶠ n in atTop, (S.H n).cost ι (S.a n) (S.N n) ≤ c * S.R n) → μ.real Set.univ ≤ c
  lim : Box.Lim (S.G ι) S.R S.A S.o S.tri (μ.restrict (S.G ι))
  K : Box.Classes (S.G ι) S.R S.A S.o (μ.restrict (S.G ι))
  /-- the class of the lattices of the strips -/
  p : K.ι
  near : Limit.Near S.R (K.dir p) θ
  /-- every class stays along the sides, or gets far from them -/
  along : ∀ j, S.Along (K.dir j) ∨ Tendsto (fun n => S.R n * tiltDist (K.dir j n) (S.β n)) atTop atTop

attribute [instance] Blk.fin

/-- **The block has a limit**, and the class of `θ` fills almost all of the strip: (6.3). `C` and `σ₁` are absolute; `η` is the accuracy of the lattice of the strip, divided by `ι`. -/
def BlockExists : Prop :=
  ∃ σ₁ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Runs) (ι η c : ℝ) (θ : ℕ → ℝ) (p : ℕ → ℝ²), 0 < ι → ι ≤ 1 / 100 → 0 < η → η ≤ 1 → ι * η ≤ σ₁ →
    (∀ n, (S.H n).FitsStrip ι (ι * η) (S.a n) (S.N n) (θ n) (p n)) → (∀ n, (S.H n).cost ι (S.a n) (S.N n) ≤ c * S.R n) →
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (B : Blk (S.comp hψ) ι (θ ∘ ψ)), volume.real (S.strip ι \ B.K.E B.p) ≤ C * η * ι * S.lam ^ 2

/-- The class `i` has the trace at the rim point `x`, and the block has density 0 there. -/
structure RimPoint (S : Runs) (ι : ℝ) (m : Measure ℝ²) (E : Set ℝ²) (x : ℝ²) : Prop where
  mem : x ∈ S.G' ι
  rim : lvl 0 S.φ x = 0
  thin : Tendsto (fun r : ℝ => (m.restrict (S.G ι)).real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 0)
  fills : Tendsto (fun r : ℝ => volume.real ((S.G ι ∩ Metric.ball x r) \ E) / r ^ 2) (𝓝[>] 0) (𝓝 0)

/-- **The rim over a class that isn't along the sides** costs at least `b` (Proposition 3.11 at the scale of the block). -/
def RimOther (b : ℝ) : Prop :=
  ∀ (S : Runs) (ι : ℝ) (θ : ℕ → ℝ) (B : Blk S ι θ) (j : B.K.ι) (x : ℝ²) (D : ℝ), 0 < ι → ¬ S.Along (B.K.dir j) → RimPoint S ι B.μ (B.K.E j) x →
    Tendsto (fun r : ℝ => B.μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) → b ≤ D

/-- **The rim over the class of the strips**, (6.8): it costs at least `W - C√η` if at almost all indices some good tilt within `B/√D` of the tilt of the run has `W ≤ w`. -/
def RimOwn : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0,
    ∀ (S : Runs) (ι : ℝ) (θ τ : ℕ → ℝ) (B : Blk S ι θ) (x : ℝ²) (D W B₀ : ℝ), 0 < ι → RimPoint S ι B.μ (B.K.E B.p) x →
      Tendsto (fun r : ℝ => B.μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) →
      (∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r) → (∀ n, GoodTilt (τ n)) → (∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) → (∀ᶠ n in atTop, W ≤ w (τ n)) →
      W - C * √η ≤ D

/-- **The hoops supply windows**, (6.5): where the class of the strips meets a class along the sides, with the normal `c` that points into the latter, windows for the normal
`e (γ - φ + 90°)` (`c / ‖c‖ = e (γ + 90°)`) cost at most `(1 + 8h)/‖c‖` per unit of length. `t n` is the direction `θ n - β n` up to 60°. -/
def PairSupply : Prop :=
  ∀ (S : Runs) (ι : ℝ) (θ : ℕ → ℝ) (B : Blk S ι θ) (Z : Zigzag.Para) (j : B.K.ι) (x c : ℝ²) (γ : ℝ), 0 < ι → S.Along (B.K.dir j) → x ∈ S.G ι → B.p ≠ j → c ≠ 0 →
    ‖c‖⁻¹ • c = e (γ + π / 2) → Dens.FlatAt (B.μ.restrict (S.G ι)) x c → Dens.FillsHalf (B.K.E B.p) x (-c) → Dens.FillsHalf (B.K.E j) x c →
    0 < Z.η → 0 < Z.h → Z.h ≤ 1 / 8 → 0 ≤ Z.B → (Z.𝒰 : Filter ℕ) ≤ atTop → (∀ n, Z.H n = S.R n) → (∀ n, tiltDist (Z.t n) (θ n - S.β n) = 0) →
    Z.Supplied (e (γ - S.φ + π / 2)) ((1 + 8 * Z.h) / ‖c‖)

/-- **The vector of 6.6**: under a price `F` on the unit vectors, invariant under the turn by 60°, for which every boundary with the mean normal `e_y` costs at least `m`. -/
def VectorExists : Prop :=
  ∀ (F : ℝ² → ℝ) (a C m : ℝ), 0 < a → (∀ ν : ℝ², ‖ν‖ = 1 → a ≤ F ν ∧ F ν ≤ C) → (∀ ν, F (rot (π / 3) ν) = F ν) → 0 ≤ m →
    (∀ (k : ℕ) (lam : Fin k → ℝ) (ν : Fin k → ℝ²), (∀ i, 0 ≤ lam i) → (∀ i, ‖ν i‖ = 1) → ∑ i, lam i • ν i = e (π / 2) → m ≤ ∑ i, lam i * F (ν i)) →
    ∃ v : ℝ², (inner ℝ v (e (π / 2)) : ℝ) = m ∧ ‖v‖ ≤ 2 / √3 * m ∧ ∀ ν : ℝ², ‖ν‖ = 1 → (inner ℝ v ν : ℝ) ≤ F ν

/-- **The calibration**, measure theory only: a rectangle of length `lam` and depth `3 ι lam` under the rim, a partition with P0, constants `co i` in `[0, 1]` with `co p = 1`, a
vector `v` with the component `m₀` along the outer normal. If the jumps of `co i • v` cost at most `q` times the density at the boundaries, and `co i m₀` is at most the density at
the rim, up to `err`, then `m₀ lam ≤ q μ(ℝ²) + (err + C (ι + η)) lam`. -/
def Calibration : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Runs) (ι η m₀ q err : ℝ) (μ : Measure ℝ²) [IsFiniteMeasure μ] {J : Type} [Countable J] (E : J → Set ℝ²) (p : J) (co : J → ℝ) (v : ℝ²),
    0 < ι → ι ≤ 1 / 100 → 0 < η → 0 ≤ m₀ → 1 ≤ q → 0 ≤ err → Dens.IsPartition (S.G ι) E → (∃ C' : ℝ, 0 ≤ C' ∧ Dens.Iso (S.G ι) (μ.restrict (S.G ι)) E C') →
    volume.real (S.strip ι \ E p) ≤ η * ι * S.lam ^ 2 → (∀ i, 0 ≤ co i ∧ co i ≤ 1) → co p = 1 → ‖v‖ ≤ 1 → (inner ℝ v S.ν : ℝ) = m₀ →
    (∀ᵐ x ∂(μ.restrict (S.G ι)), ∀ (i j : J) (c : ℝ²), x ∈ S.G ι → i ≠ j → c ≠ 0 → Dens.FlatAt (μ.restrict (S.G ι)) x c → Dens.FillsHalf (E i) x (-c) →
      Dens.FillsHalf (E j) x c → (co i - co j) * (inner ℝ v c : ℝ) ≤ q) →
    (∀ (x : ℝ²) (i : J) (D : ℝ), RimPoint S ι μ (E i) x → Tendsto (fun r : ℝ => μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) → co i * m₀ ≤ D + err) →
    m₀ * S.lam ≤ q * μ.real Set.univ + (err + C * (ι + η)) * S.lam

end

end E99Hoop.Block
