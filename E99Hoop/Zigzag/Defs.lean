module

public import E99Hoop.Interfaces.Prices

@[expose] public section

/-!
# The price of a boundary between two lattices, and Lemma 6.4: the statements (Sections 6.4, 6.5 of the text; Lean push HZIG)

The frame is that of the block: `e 0` runs along a side of the run, the lattice of `E_p` has the direction 0, the lattice of `E_θ` at the index `n` the direction `t n`
(the text's `Θ_n - p_n`; the tilt `α i - θ` of `Rim.BlockPrice` is its negative, and `w`, `eRim` are even: `w_neg`, `eRim_neg`). `H n` stands for `√D_n`.

* `Para`: the numbers `η`, `h = h_c`, `L = L₀`, `B`, the sequences `t`, `H`, and an ultrafilter `𝒰` on the indices.
* `Para.Win n α c`: at the index `n` there is an `η`-window for the normal `e (α + 90°)`, of length `ℓ` with `h ℓ ≥ L` and `ℓ (1 + B) ≤ η H n`, that costs at most `c ℓ`.
* `Para.Supplied ν c`: for every `ε > 0`, for `𝒰`-almost all `n`, some window with a normal within `ε` of `ν` costs at most `c + ε` per unit of length: (6.6).
* `Para.price ν`: **`φ(ν)`**, the least such `c`.
* `PriceBounds`: (6.4). `SawtoothWall`: **Lemma 6.4**, for finite sums.

*Why an ultrafilter.* The text passes to a subsequence along which `lim_n inf_I Φⁿ` exists for countably many arcs `I`. An ultrafilter `𝒰 ≤ atTop` does this at once for all arcs, and
nothing has to be chosen again: a limit along `atTop` is a limit along `𝒰`, and windows for two normals are there at common indices (Lemma 6.4 needs this).

*Why no `w̄`.* `Rim.BlockPrice` (push HFLAT) speaks of single good tilts within `B/√D` of the tilt of the run. So Lemma 6.4 has a number `W` such that for almost all `n` some tilt
within `B / H n` of `t n` has `eRim ≥ W`; `w ≤ eRim`, and the text's `w̄`, less any `ε > 0`, is such a `W`.
-/

open scoped EuclideanGeometry Topology
open Real Filter

namespace E99Hoop

namespace Zigzag

noncomputable section

/-- The numbers of Section 6.4. -/
structure Para where
  /-- accuracy of the windows -/
  η : ℝ
  /-- the text's `h_c` -/
  h : ℝ
  /-- the text's `L₀` -/
  L : ℝ
  /-- the text's `B` -/
  B : ℝ
  /-- direction of the lower lattice at the index `n`, seen from the upper one -/
  t : ℕ → ℝ
  /-- the scale `√D_n` -/
  H : ℕ → ℝ
  /-- the indices that count -/
  𝒰 : Ultrafilter ℕ

namespace Para

variable (S : Para)

/-- At the index `n` there is an `η`-window for the unit normal `e (α + 90°)` that costs at most `c` per unit of length. -/
def Win (n : ℕ) (α c : ℝ) : Prop :=
  ∃ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (ℓ : ℝ), 1 ≤ ℓ ∧ S.L ≤ S.h * ℓ ∧ ℓ * (1 + S.B) ≤ S.η * S.H n ∧
    IsWindow Y 𝒯 α ℓ S.h S.η (S.t n) ∧ windowEx 𝒯 α ℓ S.h ≤ c * ℓ

/-- Windows with normals as near to `ν` as wanted cost at most `c`, up to as little as wanted, at almost all indices. -/
def Supplied (ν : ℝ²) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in (S.𝒰 : Filter ℕ), ∃ α : ℝ, dist (e (α + π / 2)) ν ≤ ε ∧ S.Win n α (c + ε)

/-- **`φ(ν)`**, the price per unit of length of a boundary with the normal `ν`, which points into the lattice of direction 0. -/
def price (ν : ℝ²) : ℝ := sInf {c | S.Supplied ν c}

/-- What the lemmas of 6.4 and 6.5 ask of the numbers: `η ≤ η₁`, `L ≥ L₁`, `h ≤ η ≤ 2h`, `H n → ∞`, and tilts within `r` of `τ₀`. -/
structure Ok (τ₀ η₁ L₁ r : ℝ) : Prop where
  η_pos : 0 < S.η
  η_le : S.η ≤ η₁
  h_pos : 0 < S.h
  h_le : S.h ≤ S.η
  le_h : S.η ≤ 2 * S.h
  L_ge : L₁ ≤ S.L
  B_nonneg : 0 ≤ S.B
  H_top : Tendsto S.H (S.𝒰 : Filter ℕ) atTop
  tilt : ∀ᶠ n in (S.𝒰 : Filter ℕ), |S.t n - τ₀| ≤ r

/-- `W` is a floor for the walls that carry the row, at some tilt within `B / H n` of `t n`, for almost all `n`. -/
def Floor (W : ℝ) : Prop := ∀ᶠ n in (S.𝒰 : Filter ℕ), ∃ τ : ℝ, |τ - S.t n| ≤ S.B / S.H n ∧ W ≤ eRim τ

end Para

/-- **(6.4)**: `b/2 ≤ φ ≤ C`, with an absolute `C`, and the infimum is attained. `L₁` and `r` depend on `η` and `τ₀`. -/
def PriceBounds (b : ℝ) : Prop :=
  ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ L₁ : ℝ, ∃ r > 0, ∀ S : Para, S.η = η → S.Ok τ₀ η₁ L₁ r →
    ∀ ν : ℝ², ‖ν‖ = 1 → S.Supplied ν (S.price ν) ∧ b / 2 ≤ S.price ν ∧ S.price ν ≤ C

/-- **Lemma 6.4.** `Σ lam_i φ(ν_i) ≥ W - C√η` for all finite sums with `lam_i ≥ 0`, `Σ lam_i ν_i = e_y`; so `φ**(e_y) ≥ W - C√η`. `C` is absolute, `L₁` and `r` depend
on `η` and `τ₀` only. -/
def SawtoothWall : Prop :=
  ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ L₁ : ℝ, ∃ r > 0, ∀ S : Para, S.η = η → S.Ok τ₀ η₁ L₁ r →
    ∀ (W : ℝ) (m : ℕ) (lam : Fin m → ℝ) (ν : Fin m → ℝ²), S.Floor W → (∀ i, 0 ≤ lam i) → (∀ i, ‖ν i‖ = 1) → ∑ i, lam i • ν i = e (π / 2) →
      W - C * √η ≤ ∑ i, lam i * S.price (ν i)

/-- **The density of the moves**: near a tilt `τ₀` that is no coincidence angle, a vector of bounded length brings two unit lattices, of the directions 0 and `τ`, to any two
prescribed places at once, up to `ε`. -/
def Moves : Prop :=
  ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ ε > 0, ∃ R : ℝ, 0 ≤ R ∧ ∃ r > 0, ∀ τ : ℝ, |τ - τ₀| ≤ r → ∀ x y : ℝ², ∃ v : ℝ², ‖v‖ ≤ R ∧
    (∃ p ∈ latVec 0, ‖v - x - p‖ ≤ ε) ∧ ∃ q ∈ latVec τ, ‖v - y - q‖ ≤ ε

/-- **`ZigzagWall`** of `Interfaces/Prices` without `η ≤ 2 h`, as Lemma 6.4 needs it: the tilt of the wall may differ from that of the windows by `η/ℓ`, so the windows count
with `2η` in place of `η`. -/
def ZigzagWall' : Prop :=
  ∀ M : ℝ, ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ L₀ : ℝ, ∃ r > 0,
    ∀ (τ h : ℝ) (Y Y' : Finset ℝ²) (𝒯 𝒯' : Finset (Finset ℝ²)) (φ φ' ℓ ℓ' lam lam' : ℝ), |τ - τ₀| ≤ r → 0 < h → h ≤ η →
      1 ≤ ℓ → 1 ≤ ℓ' → L₀ ≤ h * ℓ → L₀ ≤ h * ℓ' → IsWindow Y 𝒯 φ ℓ h η τ → IsWindow Y' 𝒯' φ' ℓ' h η τ →
      0 ≤ lam → 0 ≤ lam' → lam + lam' ≤ M → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * (windowEx 𝒯 φ ℓ h / ℓ) + lam' * (windowEx 𝒯' φ' ℓ' h / ℓ') + C * √η

theorem ZigzagWall'.zigzagWall (h : ZigzagWall') : ZigzagWall := by
  intro M
  obtain ⟨η₁, h1, C, hC⟩ := h M
  refine ⟨η₁, h1, C, fun τ₀ hτ η h2 h3 => ?_⟩
  obtain ⟨L₀, r, hr, h4⟩ := hC τ₀ hτ η h2 h3
  exact ⟨L₀, r, hr, fun τ h Y Y' 𝒯 𝒯' φ φ' ℓ ℓ' lam lam' a1 a2 a3 _ => h4 τ h Y Y' 𝒯 𝒯' φ φ' ℓ ℓ' lam lam' a1 a2 a3⟩

end

end Zigzag

end E99Hoop
