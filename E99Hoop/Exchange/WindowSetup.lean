module

public import E99Hoop.Exchange.Setup
public import E99Hoop.Cut.Statement
public import E99Hoop.Limit.Local

@[expose] public section

/-!
# The exchange: the statements of the parts of its second half (Lean push HEXCH)

* A *window* at the angle `x`, of angular width `ρ`: positions and levels are measured from `o + R e(x)`, along `e(x - 90°)` and `e(x)` (`wpos`, `wlvl`), as in `Cut`.
  - `CollarSmall`: Lemma 2.3 (i), (ii) at the rim, with `ρK(x, ρ) → 0`.
  - `WindowChoice`: finitely many disjoint windows for a set of angles (Vitali), with the masses near them (5.2 (3)).
  - `KeptCount`: the count above the cut in a window (Lemma 5.4).
  - `WindowMove`: the kept points slid and lowered into the hull, against the lattice `L₀` (Lemma 5.5, and 5.5 (a), (b)).
  - `WindowRim`: windows, blocks of the rim and each other: what is apart, what lies inside, how many sides.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.Exchange

noncomputable section

/-- Position in the window at the angle `x`. -/
def wpos (A : Finset ℝ²) (o : ℝ²) (x : ℝ) (z : ℝ²) : ℝ := pos (o + radius A • e x) (x - π / 2) z

/-- Level in the window at the angle `x`; the rim is near level 0. -/
def wlvl (A : Finset ℝ²) (o : ℝ²) (x : ℝ) (z : ℝ²) : ℝ := lvl (o + radius A • e x) (x - π / 2) z

/-- **Lemma 2.3 at the rim.** At almost every angle at which the class `i` has the trace, in every small window a unit lattice fits the hoops on the collar at depths
`hρ/2` to `3hρ`, as well as one likes, and its turn against the direction of the class is small against `1/(Rρ)`. -/
def CollarSmall : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ x : ℝ, x ∈ L.K i → ∀ κ > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
    ∃ (θl : ℝ) (ol : ℝ²), Fits (unitLattice θl ol) (A n : Set ℝ²) (slab (L.o n + radius (A n) • e x) (x - π / 2) (3 / 5 * (radius (A n) * ρ))
        (-(3 * h * (radius (A n) * ρ))) (-(h / 2 * (radius (A n) * ρ)))) κ (κ * (radius (A n) * ρ) ^ 2) ∧
      radius (A n) * ρ * tiltDist θl (L.dir i n) ≤ κ

/-- **The choice of the windows** (5.2 (3)). `P x ρ` is what a window has to fulfil. -/
def WindowChoice : Prop :=
  ∀ (μ : Measure ℝ²) [IsFiniteMeasure μ] (a : ℝ → ℝ), (∀ᵐ x : ℝ, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e x) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a x))) →
    IntegrableOn a turn → ∀ S : Set ℝ, MeasurableSet S → S ⊆ turn → ∀ P : ℝ → ℝ → Prop, (∀ᵐ x : ℝ, x ∈ S → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P x ρ) →
    ∀ lam : ℝ, 0 < lam → ∀ ε > 0, ∃ (M : ℕ) (x r : Fin M → ℝ), (∀ l, 0 < r l ∧ r l ≤ ε ∧ P (x l) (r l) ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π) ∧
      (Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2))) ∧
      volume (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ≤ ENNReal.ofReal ε ∧
      ∑ l, μ.real (Metric.closedBall (e (x l)) (lam * r l)) ≤ 2 * lam * (∫ t in S, a t) + ε

open Classical in
/-- The kept points: those of the column above the cut. -/
def kept (A : Finset ℝ²) (Q : Cut) : Finset ℝ² := {p ∈ A | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p}

open Classical in
/-- The kept points on the rim. -/
def keptRim (A : Finset ℝ²) (Q : Cut) : Finset ℝ² := {p ∈ A | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull A)}

/-- The part of the hull in the column above the level `c - 10`. -/
def topPart (A : Finset ℝ²) (Q : Cut) : Set ℝ² := {z ∈ hull A | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z}

/-- `Q` is a cut in the window at `x`, of width `ρ`, with the collar number `h` and the accuracy `κ`. -/
structure InWindow (A : Finset ℝ²) (o : ℝ²) (x ρ h κ : ℝ) (Q : Cut) : Prop where
  z₀ : Q.z₀ = o + radius A • e x
  φ : Q.φ = x - π / 2
  ℓ : Q.ℓ = radius A * ρ * (1 - 2 * h)
  σ : Q.σ = κ
  lo : -(3 * h * (radius A * ρ)) ≤ Q.c
  hi : Q.c ≤ -(h / 2 * (radius A * ρ))

/-- **The count above the cut in a window** (Lemma 5.4). -/
def KeptCount : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ∃ κ₀ > (0 : ℝ), ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → ρ ≤ h / 10 → ∃ D₀ : ℝ,
    ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (o : ℝ²) (𝒯 : Finset (Finset ℝ²)), Hoop A k v → Erdos99Lean.IsMinimalOptimum A.card A → RoundAt A o → IsDelaunay A 𝒯 →
      D₀ ≤ Metric.diam (A : Set ℝ²) → ∀ (x θl : ℝ) (ol : ℝ²),
      Fits (unitLattice θl ol) (A : Set ℝ²) (slab (o + radius A • e x) (x - π / 2) (3 / 5 * (radius A * ρ))
        (-(3 * h * (radius A * ρ))) (-(h / 2 * (radius A * ρ)))) κ (κ * (radius A * ρ) ^ 2) →
      ∃ Q : Cut, InWindow A o x ρ h κ Q ∧ Q.θ = θl ∧ ∀ d : ℝ², Q.Skew d → GenDir A d →
        volume.real (topPart A Q \ Q.lowD d) - √3 / 2 * ((kept A Q).card : ℝ) + √3 / 4 * ((keptRim A Q).card : ℝ) ≤
          exIn 𝒯 (Metric.closedBall (o + radius A • e x) (radius A * ((1 / 2 + 8 * h) * ρ))) + C * h * (radius A * ρ)

/-- The tile of two opposite unit triangles, those whose middle corner across `d` is 0. It is `Cut.D` at the site 0. -/
def dT (θ : ℝ) (d : ℝ²) : Set ℝ² := (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).D d 0

/-- **The kept points, slid along the rim and lowered by about `δ`** (Lemma 5.5 and 5.5 (a), (b)). `L₀ = unitLattice θ o₀` with the tile `dT θ d`; `K` the new
place of the kept points, `Kb` their bad area. `S` bounds the slides. -/
def WindowMove : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ₀ h δ : ℝ), GoodTilt τ₀ → 0 < h → h ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → ∃ κ₀ > (0 : ℝ), ∃ S : ℝ, 0 ≤ S ∧ ∃ ρ₀ > (0 : ℝ), ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ →
    0 < ρ → ρ ≤ ρ₀ → ∃ D₀ : ℝ, ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (o : ℝ²), Hoop A k v → RoundAt A o → D₀ ≤ Metric.diam (A : Set ℝ²) →
      ∀ (x : ℝ) (Q : Cut), InWindow A o x ρ h κ Q → tiltDist Q.θ (x - π / 2 + τ₀) ≤ κ₀ → ∀ (θ : ℝ) (o₀ d : ℝ²), |θ - Q.θ| * (radius A * ρ) ≤ κ₀ → Q.Skew (rot (Q.θ - θ) d) →
        ∃ (K : Finset ℝ²) (Kb : Set ℝ²), Sep (K : Set ℝ²) ∧ K.card = (kept A Q).card ∧ (∀ p ∈ K, p ∈ interior (hull A)) ∧
          (∀ p ∈ K, |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 ∧ -(4 * h * (radius A * ρ)) ≤ wlvl A o x p) ∧ volume Kb ≠ ⊤ ∧
          (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → (∃ p ∈ K, dist y p < 1) → z ∈ Kb) ∧
          (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → y ∉ interior (hull A) → |wpos A o x z| ≤ radius A * ρ * (1 / 2 - h) →
            -(h / 4 * (radius A * ρ)) ≤ wlvl A o x z → z ∈ Kb) ∧
          volume.real Kb ≤ volume.real (topPart A Q \ Q.lowD (rot (Q.θ - θ) d)) + C * (h + δ) * (radius A * ρ)

/-- **Windows and blocks of the rim.** (i) the walls of the blocks off the window are apart from what is kept in it; (ii) the blocks well inside the window lie in it, near the
rim, and (iii) their sides are at most as many as the corners there; (iv) two disjoint windows are apart. -/
def WindowRim : Prop :=
  ∀ (N : ℕ) (B S h : ℝ), 4 ≤ N → 0 ≤ B → 0 ≤ S → 0 < h → h ≤ 1 / 8 → ∀ ρ ρ' : ℝ, 0 < ρ → ρ ≤ h / 10 → 0 < ρ' → ρ' ≤ h / 10 → ∃ D₀ : ℝ, 400 ≤ D₀ ∧
    ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (α : ℤ → ℝ) (o : ℝ²) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set ℝ²) → ∀ x : ℝ,
      (∀ η : ℝ, 0 < η → η ≤ 1 / 8 → ∀ j, (∀ m : ℤ, ρ / 2 ≤ |bd α N j - π / 2 - x - 2 * π * m|) → ∀ p q, 1 ≤ bf v α N η j p 0 → bf v α N η j p 0 ≤ N - 1 →
        -B ≤ bf v α N η j p 1 → bf v α N η j p 1 ≤ 0 → |wpos A o x q| ≤ radius A * ρ * (1 / 2 - h) + S + 1 → -(4 * h * (radius A * ρ)) ≤ wlvl A o x q →
        1 ≤ dist p q) ∧
      (∀ j, (∃ m : ℤ, |bd α N j - π / 2 - x - 2 * π * m| ≤ ρ * (1 / 2 - 2 * h)) → ∀ z, dist z (bv v N j) ≤ N + 8 →
        |wpos A o x z| ≤ radius A * ρ * (1 / 2 - h) ∧ -(h / 4 * (radius A * ρ)) ≤ wlvl A o x z) ∧
      (∀ J : Finset ℕ, (∀ j ∈ J, j < k / N ∧ ∃ m : ℤ, |bd α N j - π / 2 - x - 2 * π * m| ≤ ρ * (1 / 2 - 2 * h)) → ∀ G : Finset ℝ²,
        (∀ p ∈ A, p ∈ frontier (hull A) → |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) → -(h / 4 * (radius A * ρ)) ≤ wlvl A o x p → p ∈ G) → N * J.card ≤ G.card) ∧
      (∀ x' : ℝ, (∀ m : ℤ, (ρ + ρ') / 2 ≤ |x - x' - 2 * π * m|) → ∀ p q, |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 → -(4 * h * (radius A * ρ)) ≤ wlvl A o x p →
        |wpos A o x' q| ≤ radius A * ρ' * (1 / 2 - h) + S + 1 → -(4 * h * (radius A * ρ')) ≤ wlvl A o x' q → 1 ≤ dist p q)

end

end E99Hoop.Exchange
