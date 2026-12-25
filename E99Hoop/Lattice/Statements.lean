module

public import E99Hoop.Lattice.LocDefs

@[expose] public section

/-!
# One lattice on a clean disk, 3: the statements of the pieces (Lean push HD2)

Each is a `def … : Prop`, proved in a file of its own; the assembly takes them as proved theorems.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### Geometry of the triangulation -/

/-- **Local rigidity.** Where the triangulation is clean, some unit lattice fits `Y` near `z` up to a constant times the local excess. -/
def LocRigid : Prop := ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (z : ℝ²), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
  CleanOn 𝒯 (Metric.closedBall z 50) → ∃ (θ : ℝ) (o : ℝ²), LocFit Y z θ o (K * exMeet 𝒯 (Metric.closedBall z 50))

/-- In a clean region every point is within 1 of `Y`. -/
def CoverOfClean : Prop := ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (U : Set ℝ²) (z : ℝ²), IsDelaunay Y 𝒯 → CleanOn 𝒯 U → z ∈ U →
  ∃ y ∈ Y, dist y z ≤ 1

/-- **From the triangulation to waves.** Relative to any unit lattice `(θ, o)` and centre `x` there are waves on the nodes that obey the local law,
with errors a constant times the local excess; a lattice that fits at a node has waves near 1 there and small tilt; and if the waves are near those of a second lattice
at a node and its three successors, the second lattice fits there. -/
def WavesExist : Prop := ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (x : ℝ²) (θ : ℝ) (o : ℝ²) (D : ℝ), 1 ≤ D →
  Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall x (3 / 5 * D + 62)) →
  ∃ (δ : G → ℝ) (u : Fin 3 → G → ℂ) (μ : G → ℝ), WaveData D δ u μ ∧ (∀ n ∈ HX D, μ n = K * locEx 𝒯 (nd θ x n)) ∧
    (∀ n ∈ HX D, ∀ r, 0 ≤ r → LocFit Y (nd θ x n) θ o r → |δ n| ≤ K * (r + μ n) ∧ ∀ i, ‖wv δ u i n - 1‖ ≤ K * (r + μ n)) ∧
    (∀ (θ' : ℝ) (o' : ℝ²), |θ' - θ| ≤ 1 / 100 → ∀ n ∈ HX D, (∀ j, n + E j ∈ HX D) → ∀ t, 0 ≤ t →
      (∀ i, ‖wv δ u i n - rel θ o θ' o' i (nd θ x n)‖ ≤ t) →
      (∀ i j, ‖wv δ u i (n + E j) - rel θ o θ' o' i (nd θ x (n + E j))‖ ≤ t) → LocFit Y (nd θ x n) θ' o' (K * (t + μ n)))

/-- **Turning a lattice.** A plane wave with small `l` is, up to second order, the wave of a turned and shifted lattice. -/
def TurnLattice : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ (θ : ℝ) (o x : ℝ²) (l : ℝ) (c : Fin 3 → ℂ), |l| ≤ 1 / 100 → (∀ i, ‖c i‖ = 1) → c 0 * c 1 * c 2 = 1 →
  ∃ (ω : ℝ) (o' : ℝ²), |ω| ≤ |l| ∧ ∀ (n : G) (i : Fin 3), ‖rel θ o (θ + ω) o' i (nd θ x n) - plane l c i n‖ ≤ K * l ^ 2 * hN n

/-- The local excesses at the nodes add up to at most a constant times the excess. -/
def SumLocEx : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (x : ℝ²) (θ D : ℝ), 1 ≤ D → IsDelaunay Y 𝒯 →
  CleanOn 𝒯 (Metric.closedBall x (3 / 5 * D + 62)) →
  ∑ n ∈ HX D, locEx 𝒯 (nd θ x n) ≤ C * exMeet 𝒯 (Metric.closedBall x (3 / 5 * D + 62))

/-- Fits pass from one 1-separated net of points to another. -/
def Transfer : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Set ℝ²) (θ : ℝ) (o : ℝ²) (A B : Finset ℝ²) (m : ℝ), Sep (A : Set ℝ²) → Sep (B : Set ℝ²) →
  (∀ z ∈ B, ∀ w : ℝ², dist w z ≤ 6 → ∃ a ∈ A, dist w a ≤ 1) → GoodOn Y θ o A m → GoodOn Y θ o B (C * m)

/-- The net of nodes: 1-separated, covers the inscribed disk, lies in a disk. -/
def NetFacts : Prop := ∀ (θ : ℝ) (x : ℝ²) (r : ℝ), Sep (net θ x r : Set ℝ²) ∧ (∀ w : ℝ², dist w x + 1 ≤ r / 2 → ∃ a ∈ net θ x r, dist w a ≤ 1) ∧
  (∀ a ∈ net θ x r, dist a x ≤ 3 / 5 * r) ∧ Function.Injective (nd θ x)

/-- From fits at the nodes to the fit of the interface. -/
def FitsOfGood : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Set ℝ²) (θ₁ θ : ℝ) (o x : ℝ²) (r ρ m σ : ℝ), Sep Y → 0 < σ → ρ + 1 ≤ r / 2 →
  GoodOn Y θ o (net θ₁ x r) m → Fits (unitLattice θ o) Y (Metric.closedBall x ρ) σ (C * m / σ)

/-- **A centre that is good at all scales** (Vitali). -/
def GoodCentre : Prop := ∃ c₀ > 0, ∃ H₁ : ℝ, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (c : ℝ²) (H η ϑ : ℝ), H₁ ≤ H → 0 < η → 0 ≤ ϑ → ϑ ≤ c₀ * η →
  IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ * H →
  ∃ x : ℝ², dist x c ≤ H / 20 ∧ ∀ t, 1 ≤ t → t ≤ 9 / 10 * H → exMeet 𝒯 (Metric.closedBall x t) ≤ η * t

/- ### Sums on the grid -/

/-- **Near constant.** A function that hardly changes under the shifts along two of the three directions is nearly constant. -/
def NearConst : Prop := ∀ τ > 0, ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (a : G → ℂ) (K : ℝ) (j k : Fin 3), 0 ≤ K → j ≠ k →
  (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r k t K) →
  ∃ A : ℂ, ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K

/-- **Carrying values along lines.** `W i` hardly changes along direction `i` in the hexagon of size `1.15 r`, and all three are near 1 in that of size `0.9 r`.
Then each `W i` is near 1 on a set `A i`, and every node of the large hexagon is in two of the three sets. -/
def Carry : Prop := ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (W : Fin 3 → G → ℂ) (K K' : ℝ), 0 ≤ K → 0 ≤ K' →
  (∀ (i : Fin 3) (t : ℕ), ShiftLE (W i) (115 / 100 * r) i t K) → (∀ i, ∑ n ∈ HX (9 / 10 * r), ‖W i n - 1‖ ≤ K') →
  ∃ A : Fin 3 → Finset G, (∀ n ∈ HX (115 / 100 * r), ∃ i j, i ≠ j ∧ n ∈ A i ∧ n ∈ A j) ∧
    ∀ i, A i ⊆ HX (115 / 100 * r) ∧ ∑ n ∈ A i, ‖W i n - 1‖ ≤ C * (K + K')

/-- **Plane waves.** Three unit waves with product 1, the `i`-th nearly constant along direction `i`, all near 1 in mean, are one family of plane waves. -/
def PlaneWaves : Prop := ∃ ε₂ > 0, ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (u : Fin 3 → G → ℂ) (K : ℝ), 0 ≤ K → K ≤ ε₂ * r ^ 2 →
  (∀ i n, ‖u i n‖ = 1) → (∀ n, u 0 n * u 1 n * u 2 n = 1) → (∀ (i : Fin 3) (t : ℕ), ShiftLE (u i) r i t K) →
  (∀ i, ∑ n ∈ HX r, ‖u i n - 1‖ ≤ ε₂ * r ^ 2) →
  ∃ (l : ℝ) (c : Fin 3 → ℂ), (∀ i, ‖c i‖ = 1) ∧ c 0 * c 1 * c 2 = 1 ∧ |l| * r ≤ 1 / 100 ∧
    ∀ i, ∑ n ∈ HX (95 / 100 * r), ‖u i n - plane l c i n‖ ≤ C * K

/- ### Symbols -/

/-- The factor that turns the second-order law into a second difference. -/
def LawSymbol : Prop := ∃ (g : ℝ → ℂ) (C : ℝ), (∀ δ, ‖g δ‖ ≤ C) ∧ (∀ δ δ', ‖g δ - g δ'‖ ≤ C * |δ - δ'|) ∧ (∀ δ, chi δ = 0 → g δ = 0) ∧
  ∀ δ, (chi δ : ℂ) * (zt δ 0 - 1) = (zt δ 1 - zt δ 2) ^ 2 * g δ

/-- The mean of `m` powers. -/
def geo (m : ℕ) (δ : ℝ) (k : Fin 3) : ℂ := (1 / (m : ℂ)) * ∑ t ∈ Finset.range m, zt δ k ^ t

/-- What the double average along all three directions does to a wave of tilt `δ`. -/
def fm (m : ℕ) (δ : ℝ) : ℂ := (geo m δ 0 * geo m δ 1 * geo m δ 2) ^ 2

def AvgSymbol : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (δ : ℝ), 1 ≤ m → ∃ f : ℝ, fm m δ = f ∧ 0 ≤ f ∧ f ≤ 1 ∧ (1 / 2 ≤ f → |δ| ≤ 1 / 3 → |δ| ≤ C / m)

def ZtLip : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ δ' : ℝ) (k : Fin 3), ‖zt δ k - zt δ' k‖ ≤ C * |δ - δ'|

/- ### The theorem on disks -/

/-- D2 on a tenth of the disk. -/
def CoreD2 : Prop := ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0, ∃ H₀ : ℝ, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (c : ℝ²) (H : ℝ), H₀ ≤ H → Sep (Y : Set ℝ²) →
  IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ * H →
  ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall c (H / 10)) σ (ε * H ^ 2)

/-- **Theorem D2** in the form of `LDTWO:D2`: for all `H ≥ H₀(σ, ε)`. -/
def OneLatticeDiskLarge : Prop := ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0, ∃ H₀ : ℝ, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (c : ℝ²) (H : ℝ), H₀ ≤ H →
  Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ * H →
  ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall c H) σ (ε * H ^ 2)

end

end E99Hoop.Lat
