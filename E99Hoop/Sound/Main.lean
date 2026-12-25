module

public import E99Hoop.Sound.Cover
public import E99Hoop.Sound.Position
public import E99Hoop.Sound.Turn
public import E99Hoop.Sound.LineA
public import E99Hoop.Sound.LineB
public import E99Hoop.Sound.TipLine
public import E99Hoop.Sound.BoundsR
public import E99Hoop.Sound.BoundsA

@[expose] public section

/-!
# Soundness of certificate A.1 (push HSOUND)

* `soundness_of_good`: `Soundness` for constants with `Good C` (`3·l0 ≤ g2`, `100·g2 ≤ g4`). The condition enters at one place, the first bound of
  `longCost` for `B` away from 0; `constR` and `constA` fulfil it with room (`good_R`, `good_A`);
* `sortedCert_R`, `sortedCert_A`: `SortedCert` for each table from its certificate ALONE;
* **`existsWave_of_two_certificates`**: `ExistsWave 0.2044` from the two certificates, the only hypotheses left.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

/-- **The soundness theorem,** for constants with `Good C`. -/
theorem soundness_of_good (ws : List WaveCoef) (C : StepConst) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    (hC : StepBounds ws C) (hs : ClaimSymm (tablePhi ws)) (hc : Certificate ws C) : SortedCert (tablePhi ws) :=
  sortedCert_of_lemmas hC (StepBounds.four_self hC hws) hs (nclaim_of_grid hC (positionLemma ws) hws) (lineBLemma hC) (lineALemma hC hws hG)
    (tipLineLemma hC) hc

/-- Table R: the certificate gives the inequality for all sorted shapes. -/
theorem sortedCert_R (h : Certificate (tableR.map IntWave.toCoef) constR) : SortedCert phiR :=
  soundness_of_good _ _ good_R small_R stepBounds_R claimSymm_R h

/-- Table A: the same. -/
theorem sortedCert_A (h : Certificate (tableA.map IntWave.toCoef) constA) : SortedCert phiA :=
  soundness_of_good _ _ good_A small_A stepBounds_A claimSymm_A h

/-- **`ExistsWave 0.2044` from the two certificates** of push PAIRCERT, and nothing else. -/
theorem existsWave_of_two_certificates (cR : Certificate (tableR.map IntWave.toCoef) constR)
    (cA : Certificate (tableA.map IntWave.toCoef) constA) : ExistsWave 0.2044 :=
  existsWave_of_sortedCert (sortedCert_R cR) (sortedCert_A cA)

end

end E99Hoop.Sound
