module

public import E99Hoop.Interfaces.HoopLimit
public import E99Hoop.Interfaces.Prices
public import E99Hoop.Limit.Local

@[expose] public section

/-!
# The collars of 2.4: the statement (Lean push HPRICE)

`Collar` is Lemma 2.3 of the text in the form both prices use, for one rectangle at the scale of the limit: the slab
`slab x φ (l * ρ) (a * ρ) (c * ρ)` of shape `(l, a, c)` and size `ρ`. If the slab wider by `κρ` on every side lies in the open unit disk and has mass less than
`ϑρ`, and the class `i` fills at least half of the slab, then for large `n` one unit lattice fits the hoop on the scaled slab, up to `σ`, with misfit at most
`ε(Rρ)²`, and its directions stay within `O(1/R)` of the directions of the class. `ϑ` depends on `σ`, `ε` and the shape only.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Price

noncomputable section

/-- **Lemma 2.3 (i) and the first half of (ii)** for one rectangle. -/
def Collar : Prop :=
  ∀ (l a c κ : ℝ), 0 < l → a < c → 0 < κ → ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0,
    ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι) (x : ℝ²) (φ ρ : ℝ), 0 < ρ →
      slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ) ⊆ Metric.ball 0 1 →
      L.μ.real (slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ)) < ϑ * ρ →
      volume.real (slab x φ (l * ρ) (a * ρ) (c * ρ) \ L.E i) ≤ l * (c - a) * ρ ^ 2 →
      ∃ d : ℕ → ℝ, Limit.Near (fun n => radius (A n)) d (L.dir i) ∧
        ∀ᶠ n in atTop, ∃ oL : ℝ², Fits (unitLattice (d n) oL) (A n : Set ℝ²)
          (slab (L.o n + radius (A n) • x) φ (radius (A n) * (l * ρ)) (radius (A n) * (a * ρ)) (radius (A n) * (c * ρ))) σ (ε * (radius (A n) * ρ) ^ 2)

end

end E99Hoop.Price
