module

public import E99Hoop.Interfaces.Prices
public import E99Hoop.Dens.Pair
public import E99Hoop.Limit.Extract
public import E99Hoop.Lattice.Statements

@[expose] public section

/-!
# Boxes near 30°: the limit setting of Section 2.1 in general, and the lemmas of 9.5 to 9.8 as statements (Lean push HBOX)

`Lim G R Y o tri μ`: finite 1-separated sets `Y n` with Delaunay triangulations, scales `R n → ∞`, origins `o n`, clean on the scaled copies of the closed disks in the
open set `G`, and the weak limit `μ` of the scaled excess on `G`. `Classes`: the classes of Proposition 2.1 on `G`, with P0 (`Dens.Iso`).
The hoops are the case `G` = open unit disk (`HoopLimit`); here `G` is the open rectangle `rect Hb = (0, 1) × (0, Hb)`.

The statements: `ClassesExist` (2.1), `CollarFits` and `SideFits` (Lemma 2.3), `PairFloor` (3.10), `LemmaA` (9.6), `BoxLimits` (9.5 (a), (b)), `VertFloor` and `VertStrip`.
The last two take the place of the slices 9.5 (c) to (e), of Vitali's theorem (h) and of 9.8 (b) to (d): the flux identity of the density calculus with vertical fields.

Rows proposed (the registry holds the reviewed verdict): none of its own; the lemmas serve `GAINR:BOX`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

/-- The disk `B̄(y, s)` of the limit, scaled up by `R` about `o`. -/
def disk (R : ℝ) (o y : ℝ²) (s : ℝ) : Set ℝ² := Metric.closedBall (o + R • y) (R * s)

/-- **The setting of Section 2.1** on the open set `G`. -/
structure Lim (G : Set ℝ²) (R : ℕ → ℝ) (Y : ℕ → Finset ℝ²) (o : ℕ → ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (μ : Measure ℝ²) : Prop where
  isOpen : IsOpen G
  sep : ∀ n, Sep (Y n : Set ℝ²)
  del : ∀ n, IsDelaunay (Y n) (tri n)
  top : Tendsto R atTop atTop
  /-- (2.1) -/
  clean : ∀ (y : ℝ²) (s : ℝ), 0 ≤ s → Metric.closedBall y s ⊆ G → ∀ᶠ n in atTop, CleanOn (tri n) (disk (R n) (o n) y s)
  /-- the scaled excess converges weakly on `G` -/
  weak : ∀ f : ℝ² → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ G →
    Tendsto (fun n => (R n)⁻¹ * ∑ T ∈ tri n, exF T * f ((R n)⁻¹ • (centroid T - o n))) atTop (𝓝 (∫ x, f x ∂μ))

/-- Lattices with the directions `d n` fit the sets on the disk `B̄(y, s)`, for large `n`. -/
def FitsAt (R : ℕ → ℝ) (Y : ℕ → Finset ℝ²) (o : ℕ → ℝ²) (σ ε : ℝ) (d : ℕ → ℝ) (y : ℝ²) (s : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ oL : ℝ², Fits (unitLattice (d n) oL) (Y n : Set ℝ²) (disk (R n) (o n) y s) σ (ε * (R n * s) ^ 2)

/-- Lattices with the directions `d n` fit the sets on the slab of shape `(l, a, c)` and size `ρ`, for large `n`. -/
def FitsSlab (R : ℕ → ℝ) (Y : ℕ → Finset ℝ²) (o : ℕ → ℝ²) (σ ε : ℝ) (d : ℕ → ℝ) (x : ℝ²) (φ l a c ρ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ oL : ℝ², Fits (unitLattice (d n) oL) (Y n : Set ℝ²)
    (slab (o n + R n • x) φ (R n * (l * ρ)) (R n * (a * ρ)) (R n * (c * ρ))) σ (ε * (R n * ρ) ^ 2)

/-- **The classes of Proposition 2.1** on `G`. -/
structure Classes (G : Set ℝ²) (R : ℕ → ℝ) (Y : ℕ → Finset ℝ²) (o : ℕ → ℝ²) (μ : Measure ℝ²) where
  /-- the index set -/
  ι : Type
  countable : Countable ι
  /-- the classes -/
  E : ι → Set ℝ²
  part : Dens.IsPartition G E
  /-- the directions -/
  dir : ι → ℕ → ℝ
  /-- 2.1 (a) -/
  far : ∀ i j, i ≠ j → Tendsto (fun n => R n * tiltDist (dir i n) (dir j n)) atTop atTop
  /-- 2.1 (b), for concentric disks -/
  fits : ∀ᵐ x, ∀ i, x ∈ E i → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ d, FitsAt R Y o σ ε d x s ∧ Limit.Near R d (dir i)
  /-- P0 -/
  iso : ∃ C : ℝ, 0 ≤ C ∧ Dens.Iso G μ E C

attribute [instance] Classes.countable

/-- **Proposition 2.1.** -/
def ClassesExist : Prop :=
  ∀ {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ],
    G.Nonempty → Lim G R Y o tri μ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Classes G (R ∘ φ) (Y ∘ φ) (o ∘ φ) μ)

/-- **Lemma 2.3 (i)** for one rectangle: a slab of size `ρ` whose neighbourhood lies in `G` and has mass less than `ϑρ` carries one lattice; its direction is near that of every
class that fills half of the slab. -/
def CollarFits : Prop :=
  ∀ (l a c κ : ℝ), 0 < l → a < c → 0 < κ → ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0,
    ∀ {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ], Lim G R Y o tri μ →
      ∀ (K : Classes G R Y o μ) (x : ℝ²) (φ ρ : ℝ), 0 < ρ → slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ) ⊆ G →
        μ.real (slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ)) < ϑ * ρ →
        ∃ d : ℕ → ℝ, FitsSlab R Y o σ ε d x φ l a c ρ ∧
          ∀ i, volume.real (slab x φ (l * ρ) (a * ρ) (c * ρ) \ K.E i) ≤ l * (c - a) * ρ ^ 2 → Limit.Near R d (K.dir i)

/-- **Lemma 2.3 (ii)** at a flat point: on the side of the class `j` a slab off the tangent carries, at every small size `ρ`, a lattice whose direction is within `η/(Rρ)` of that
of the class, with one `η` as small as wanted. -/
def SideFits : Prop :=
  ∀ {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ], Lim G R Y o tri μ →
    ∀ (K : Classes G R Y o μ) (j : K.ι) (x c : ℝ²) (φ : ℝ), x ∈ G → c ≠ 0 → ‖c‖⁻¹ • c = e (φ + π / 2) → Dens.FlatAt μ x c → Dens.FillsHalf (K.E j) x c →
      ∀ (l a c' σ ε η : ℝ), 0 < l → 0 < a → a < c' → 0 < σ → 0 < ε → 0 < η → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (K.dir j n) ≤ η) ∧ FitsSlab R Y o σ ε d x φ l a c' ρ

/-- **Proposition 3.10** at a flat point: the density `1/‖c‖` of `μ` along the line is at least `b`. -/
def PairFloor (b : ℝ) : Prop :=
  ∀ {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ], Lim G R Y o tri μ →
    ∀ (K : Classes G R Y o μ) (i j : K.ι) (x c : ℝ²), x ∈ G → i ≠ j → c ≠ 0 → Dens.FlatAt μ x c → Dens.FillsHalf (K.E i) x (-c) → Dens.FillsHalf (K.E j) x c →
      b * ‖c‖ ≤ 1

/-- **Lemma A**, at a flat point: `L` below with a direction within `O(1/R)` of 30°, `P` above with a direction within `O(1/R)` of 0. The density `1/‖c‖` is at least `c_* ν_y`,
`ν = c/‖c‖`. -/
def LemmaA : Prop :=
  ∀ {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ], Lim G R Y o tri μ →
    ∀ (K : Classes G R Y o μ) (P L : K.ι) (x c : ℝ²), x ∈ G → P ≠ L → c ≠ 0 → Limit.Near R (K.dir P) (fun _ => 0) → Limit.Near R (K.dir L) (fun _ => π / 6) →
      Dens.FlatAt μ x c → Dens.FillsHalf (K.E L) x (-c) → Dens.FillsHalf (K.E P) x c → cStar * c 1 ≤ 1

/-- The open rectangle `(0, 1) × (0, Hb)`. -/
def rect (Hb : ℝ) : Set ℝ² := {z | 0 < z 0 ∧ z 0 < 1 ∧ 0 < z 1 ∧ z 1 < Hb}

/-- The open part of the rectangle between the levels `y₁` and `y₂`. -/
def band (y₁ y₂ : ℝ) : Set ℝ² := {z | 0 < z 0 ∧ z 0 < 1 ∧ y₁ < z 1 ∧ z 1 < y₂}

open Classical in
/-- The excess of the triangles with centroid in `U`, with the weights `g`. -/
def exWith (𝒯 : Finset (Finset ℝ²)) (U : Set ℝ²) (g : Finset ℝ² → ℝ) : ℝ := ∑ T ∈ 𝒯 with centroid T ∈ U, exF T * g T

/-- **The limit of good boxes, 9.5 (a) and (b)**, along a sequence (pass to a subsequence first). The boxes are `boxPart (a n) 0 (ℓ n) 0 (H n)`. -/
structure BoxLim (κ b M Hb : ℝ) (Y : ℕ → Finset ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (a : ℕ → ℝ²) (ℓ H x : ℕ → ℝ) (μ : Measure ℝ²) where
  lim : Lim (rect Hb) ℓ Y a tri μ
  K : Classes (rect Hb) ℓ Y a μ
  Hb_ge : 4 * κ ≤ Hb
  Hb_le : Hb ≤ 200
  height : Tendsto (fun n => H n / ℓ n) atTop (𝓝 Hb)
  /-- the triangles of the box, their scaled centroids: weak convergence on the whole plane -/
  weakBox : ∀ f : ℝ² → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (ℓ n)⁻¹ * exWith (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) fun T => f ((ℓ n)⁻¹ • (centroid T - a n))) atTop (𝓝 (∫ z, f z ∂μ))
  mass : μ.real Set.univ ≤ M
  /-- `μ` lives on the closed rectangle -/
  supp : μ {z | ¬ (0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ Hb)} = 0
  /-- `E_P` -/
  P : K.ι
  /-- `E_L` -/
  L : K.ι
  ne : P ≠ L
  dirP : Limit.Near ℓ (K.dir P) fun _ => 0
  dirL : Limit.Near ℓ (K.dir L) fun n => π / 6 + x n
  /-- (a) -/
  areaP : volume.real (band (Hb - κ) Hb \ K.E P) ≤ κ / 16
  areaL : volume.real (band 0 κ \ K.E L) ≤ κ / 16
  /-- (b), before the division by `b` -/
  massP : μ.real (band (Hb - κ) Hb) ≤ κ * b / 16
  massL : μ.real (band 0 κ) ≤ κ * b / 16

/-- **Sequences of good boxes have a limit** (9.5, setting, (a), (b)). `c₂` is absolute; the text's `η₂ = c₁κη` is below it. -/
def BoxLimits : Prop :=
  ∃ c₂ > 0, ∀ (κ b M η η₂ : ℝ), 0 < κ → κ ≤ 1 / 100 → 0 < b → 0 ≤ M → 0 ≤ η → 0 ≤ η₂ → η₂ ≤ c₂ →
    ∀ (Y : ℕ → Finset ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (a : ℕ → ℝ²) (ℓ H x : ℕ → ℝ), (∀ n, Sep (Y n : Set ℝ²)) → (∀ n, IsDelaunay (Y n) (tri n)) →
      (∀ n, 1 ≤ ℓ n) → Tendsto ℓ atTop atTop → (∀ n, |x n| ≤ 1 / 100) → (∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)) →
      (∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) ≤ M * ℓ n) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Hb : ℝ) (μ : Measure ℝ²), IsFiniteMeasure μ ∧
        Nonempty (BoxLim κ b M Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ)

/-- What the vertical flux argument asks of a measure and a partition of the rectangle: `P` nearly fills the upper collar, `L` the lower one; two classes that meet along a line
pay at least `b` per unit of length, and `L` under `P` pays at least `s ν_y`. -/
structure Vert (κ b s Hb : ℝ) {ι : Type} (m : Measure ℝ²) (E : ι → Set ℝ²) (P L : ι) : Prop where
  κ_pos : 0 < κ
  b_pos : 0 < b
  s_pos : 0 < s
  height : 4 * κ ≤ Hb
  part : Dens.IsPartition (rect Hb) E
  iso : ∃ C : ℝ, 0 ≤ C ∧ Dens.Iso (rect Hb) m E C
  ne : P ≠ L
  areaP : volume.real (band (Hb - κ) Hb \ E P) ≤ κ / 16
  areaL : volume.real (band 0 κ \ E L) ≤ κ / 16
  massP : m.real (band (Hb - κ) Hb) ≤ κ * b / 16
  massL : m.real (band 0 κ) ≤ κ * b / 16
  priceAll : ∀ᵐ x ∂m, x ∈ rect Hb → ∀ (i j : ι) (c : ℝ²), i ≠ j → c ≠ 0 → Dens.FlatAt m x c → Dens.FillsHalf (E i) x (-c) → Dens.FillsHalf (E j) x c → b * ‖c‖ ≤ 1
  pricePL : ∀ᵐ x ∂m, x ∈ rect Hb → ∀ c : ℝ², c ≠ 0 → Dens.FlatAt m x c → Dens.FillsHalf (E L) x (-c) → Dens.FillsHalf (E P) x c → s * c 1 ≤ 1

/-- **The lower bound by vertical fluxes** (in place of the slices of 9.5 and of (9.12)): if `s ≤ 2b`, the rectangle has mass at least `s`. -/
def VertFloor : Prop :=
  ∀ {κ b s Hb : ℝ} {ι : Type} [Countable ι] {m : Measure ℝ²} [IsFiniteMeasure m] {E : ι → Set ℝ²} {P L : ι}, Vert κ b s Hb m E P L → s ≤ 2 * b →
    s ≤ m.real (rect Hb)

/-- **The case of equality** (in place of 9.8 (b), (c), (d)): if `s < 2b` and the rectangle has mass at most `s`, the mass lies between two levels `lo ≤ hi` with
`hi - lo ≤ s/b`, which keep the distance `3κ/4` from the bottom and the top. -/
def VertStrip : Prop :=
  ∀ {κ b s Hb : ℝ} {ι : Type} [Countable ι] {m : Measure ℝ²} [IsFiniteMeasure m] {E : ι → Set ℝ²} {P L : ι}, Vert κ b s Hb m E P L → s < 2 * b →
    m.real (rect Hb) ≤ s → ∃ lo hi : ℝ, 3 * κ / 4 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Hb - 3 * κ / 4 ∧ hi - lo ≤ s / b ∧ m (band 0 lo) = 0 ∧ m (band hi Hb) = 0

end

end E99Hoop.Box
