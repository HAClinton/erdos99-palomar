module

public import E99Hoop.Exchange.WindowSetup

@[expose] public section

/-!
# The exchange: the statements between the windows and Theorem 5.1 (Lean push HEXCH)

* `Recenter`: the centres of a limit object may be taken as the centres of the hoops in the sense of `RoundAt`.
* `WindowStep`, `WindowAt`: all of a kept window at finite `n` (Lemmas 2.3, 5.4, 5.5 together): at almost every angle of the trace, for every small width.
* `farCell`, `nearCell`, `CellCount`: the cells of directions off the windows, those well inside a window, and how few the others are.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.Exchange

noncomputable section

/-- Another limit object of the same hoops with the same measure and classes, whose centres are those of `RoundAt`. -/
def Recenter : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ L : HoopLimit A, ∃ L' : HoopLimit A, (∀ᶠ n in atTop, RoundAt (A n) (L'.o n)) ∧ L'.mass = L.mass ∧ L'.a = L.a ∧
    ∃ f : L.ι → L'.ι, ∀ i, L'.K (f i) = L.K i ∧ L'.θ (f i) = L.θ i

/-- **A kept window** at the angle `x`, of width `ρ`, against the lattices of the direction `θ`. `t` is the turn from them to the lattice of the window; for every
direction `d` that is generic after this turn there are the moved kept points `K`, their bad area `Kb` and the kept points `G` of the rim, at the cost `c`
per unit of `R`. -/
def WindowStep (A : Finset ℝ²) (o : ℝ²) (x ρ h S θ c : ℝ) : Prop :=
  ∃ t : ℝ, ∀ o₀ d : ℝ², (⟨θ + t, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew (rot t d) → GenDir A (rot t d) →
    ∃ (K : Finset ℝ²) (Kb : Set ℝ²) (G : Finset ℝ²), Sep (K : Set ℝ²) ∧ (∀ p ∈ K, p ∈ interior (hull A)) ∧
      (∀ p ∈ K, |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 ∧ -(4 * h * (radius A * ρ)) ≤ wlvl A o x p) ∧ volume Kb ≠ ⊤ ∧
      (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → (∃ p ∈ K, dist y p < 1) → z ∈ Kb) ∧
      (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → y ∉ interior (hull A) → |wpos A o x z| ≤ radius A * ρ * (1 / 2 - h) →
        -(h / 4 * (radius A * ρ)) ≤ wlvl A o x z → z ∈ Kb) ∧
      (∀ p ∈ A, p ∈ frontier (hull A) → |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) → -(h / 4 * (radius A * ρ)) ≤ wlvl A o x p → p ∈ G) ∧
      volume.real Kb - √3 / 2 * (K.card : ℝ) + √3 / 4 * (G.card : ℝ) ≤ c * radius A

/-- **Kept windows exist** at almost every angle at which the class has the trace, for every small width, with an error of the order of `h`. -/
def WindowAt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ∀ A : ℕ → Finset ℝ², HoopSeq A → ∀ L : HoopLimit A, (∀ᶠ n in atTop, RoundAt (A n) (L.o n)) → ∀ i : L.ι,
    ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 (L.θ i)) → (∀ n, tiltDist (θ n) (L.dir i n) = 0) → ∀ᵐ x : ℝ, x ∈ L.K i → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ S : ℝ, 0 ≤ S ∧
      ∀ᶠ n in atTop, WindowStep (A n) (L.o n) x ρ h S (θ n) (L.μ.real (Metric.closedBall (e x) ((1 / 2 + 8 * h) * ρ)) + C * h * ρ)

/-- The cell `q` of `Q` in the round that starts at `a`, all of whose directions of sides (outward normal 90° less) are off the windows. -/
def farCell (a : ℝ) (Q : ℕ) {M : ℕ} (x r : Fin M → ℝ) (q : ℕ) : Prop :=
  ∀ y, a + q * (2 * π / Q) ≤ y → y ≤ a + (q + 1) * (2 * π / Q) → ∀ (l : Fin M) (m : ℤ), r l / 2 ≤ |y - π / 2 - x l - 2 * π * m|

/-- The cell `q` lies well inside a window. -/
def nearCell (h a : ℝ) (Q : ℕ) {M : ℕ} (x r : Fin M → ℝ) (q : ℕ) : Prop :=
  ∃ (l : Fin M) (m : ℤ), ∀ y, a + q * (2 * π / Q) ≤ y → y ≤ a + (q + 1) * (2 * π / Q) → |y - π / 2 - x l - 2 * π * m| ≤ r l * (1 / 2 - 2 * h)

open Classical in
/-- **Counting cells.** The cells off the windows cost at most the integral off `S`; few cells are neither off the windows nor well inside one. -/
def CellCount : Prop :=
  ∀ (M : ℕ) (x r : Fin M → ℝ) (h : ℝ), 0 < h → h ≤ 1 / 8 → (∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π) →
    (Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2))) →
    ∀ ε > 0, ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 0 < Q → ∀ a : ℝ, 0 ≤ a → a ≤ 2 * π →
      2 * π / Q * (((Finset.range Q).filter fun q => ¬ farCell a Q x r q ∧ ¬ nearCell h a Q x r q).card : ℝ) ≤ 200 * h + ε ∧
      ∀ F : ℝ → ℝ, Measurable F → Function.Periodic F (2 * π) → (∀ t, 0 ≤ F t ∧ F t ≤ 1) → ∀ S : Set ℝ, MeasurableSet S → S ⊆ turn →
        volume (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ≤ ENNReal.ofReal ε →
        ∑ q ∈ (Finset.range Q).filter (farCell a Q x r), ∫ y in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), F (y - π / 2) ≤
          (∫ t in turn \ S, F t) + ε

end

end E99Hoop.Exchange
