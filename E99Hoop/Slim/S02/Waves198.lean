module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S12.Lower

@[expose] public section

/-!
# The two wave hypotheses from the data of the tables for the floor .198

What every root needs, whatever tree it stands on: `ExistsWave .198` and `RowWave .2049894` (`= 1.0353 * .198`, below `|P_R| = .2057911…`), from the certificates (`Two`) or
from the data (`two_of_data`: Table R on 24, Table A on 24 and 32 positions a side).
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S02.Waves198

/-- The two hypotheses of S06's roots. -/
def Two : Prop := ExistsWave 0.198 ∧ S12.RowWave 0.2049894

theorem rowWave (hR : SortedCert W15b198.phiR) : S12.RowWave 0.2049894 := by
  obtain ⟨D, hD⟩ := wavesR_of _ W15b198.pR W15b198.tableP_R (W15b198.condC_R_of_sorted hR)
  refine ⟨D, fun θ o => ⟨_, _, hD θ o 0, ?_⟩⟩
  rw [real_inner_smul_left, inner_e_e, show θ + ((0 : ℤ) : ℝ) * (π / 3) + π / 2 - (θ + π / 2) = 0 by push_cast; ring, Real.cos_zero, mul_one]
  exact le_trans (by norm_num) W15b198.pR_ge

theorem two_of_sorted (hR : SortedCert W15b198.phiR) (hA : SortedCert W15b198.phiA) : Two := ⟨W15b198.existsWave_of_sortedCert hR hA, rowWave hR⟩

/-- **From the data**, Table R on 24, Table A on 24 and 32 positions a side. -/
theorem two_of_data {L : List (List (List S04.PanE))} {M : List Bool} {w₁ : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w₁ Tr R)
    {L₁ L₂ : List (List (List S04.PanE))} {M₁ M₂ : List Bool} {w₂ : ℕ} {Tr' : LvT} {R' : List Rec}
    (cA : CertM W15b198.tableA lA15 kA15N24 kA15N32 L₁ L₂ M₁ M₂ w₂ Tr' R') : Two := two_of_sorted (sorted_R (cR.toK kR15N32)) (sorted_A cA.toK)

end E99Hoop.Slim.S02.Waves198
