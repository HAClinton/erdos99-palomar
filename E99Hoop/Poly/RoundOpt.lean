module

public import E99Hoop.Poly.Round
public import Erdos99Lean.LBonCore
public import Erdos99Lean.LBon4Main

@[expose] public section

/-!
# The polygon of a bare hoop: optima have a small smallest disk (Lean push HPOLY)

`smallDisk_of_isOptimal`: `SmallDisk A` for every optimum with `D > 0`. With it N1 and "round hoop" of `Round.lean` hold for every bare hoop
that is an optimum with `D ≥ 400` (`Hoop.exists_roundAt_opt`, `Hoop.round_hoop_opt`).
Credit: Bonnesen's inequality (Bonnesen 1921) as proved in `Erdos99Lean` (`LBon2Core` to `LBon4Main`), `IsOptimal.s0a_hull_pos_bon_R`.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

/-- Bonnesen's inequality at the hulls of finite sets, with every hypothesis discharged. -/
theorem bonnesenRHull_holds : Erdos99Lean.BonnesenRHull :=
  Erdos99Lean.bonnesenRHull_of_solid (Erdos99Lean.bonnesenRSolid_of_centred
    (Erdos99Lean.bonnesenRCentred_of_supportArea
      (Erdos99Lean.supportAreaBound_of_interior Erdos99Lean.supportAreaInterior_holds)))

theorem smallDisk_of_isOptimal {n : ℕ} {A : Finset ℝ²} (hA : Erdos99Lean.IsOptimal n A) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    SmallDisk A := hA.s0a_hull_pos_bon_R bonnesenRHull_holds hD

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²}

/-- **N1** for optima. -/
theorem Hoop.exists_roundAt_opt (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) :
    ∃ o, RoundAt A o := h.exists_roundAt (smallDisk_of_isOptimal hA (by linarith)) hD

/-- **Round hoop** for optima. -/
theorem Hoop.round_hoop_opt (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) :
    ∃ o, RoundAt A o ∧
      (∀ i, |dist (v i) o - Metric.diam (A : Set ℝ²) / 2| ≤ 11 / 10 * √(Metric.diam (A : Set ℝ²))) ∧
      ∀ i, (1 - 22 / 5 / √(Metric.diam (A : Set ℝ²))) * ‖midpoint ℝ (v i) (v (i + 1)) - o‖ ≤
        inner ℝ (-J (v (i + 1) - v i)) (midpoint ℝ (v i) (v (i + 1)) - o) :=
  h.round_hoop (smallDisk_of_isOptimal hA (by linarith)) hD

end E99Hoop
