module

public import E99Hoop.Slim.S02.Waves198
public import E99Hoop.Slim.S08.New.RootB

@[expose] public section

/-!
# From the data of the two tables for the floor .198 to the statement, the walls proved

Over the ordinary tree (root `S06/RootD.lean`). `erdos_99_of_dataM198`: the walls as a hypothesis; `erdos_99_of_certs198`, `erdos_99_of_data198B`: with S08's walls
`w ≤ .3843` (`New/WallsB.lean`), so nothing but the two certificates is left open.
-/

set_option autoImplicit false

open Real MeasureTheory E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S02.End198

theorem erdos_99_of_two (h : Waves198.Two) (hC : ∀ᵐ τ : ℝ, w τ ≤ 0.391248) : Erdos99.Statement :=
  S06.D.erdos_99_of_waves (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2 (hC.mono fun _ h => h.trans (by norm_num))

/-- **`erdos_99`** from the data of the two tables, Table A on both grids of positions, and one bound for the walls. -/
theorem erdos_99_of_dataM198 {L : List (List (List S04.PanE))} {M : List Bool} {w₁ : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w₁ Tr R)
    {L₁ L₂ : List (List (List S04.PanE))} {M₁ M₂ : List Bool} {w₂ : ℕ} {Tr' : LvT} {R' : List Rec}
    (cA : CertM W15b198.tableA lA15 kA15N24 kA15N32 L₁ L₂ M₁ M₂ w₂ Tr' R') (hC : ∀ᵐ τ : ℝ, w τ ≤ 0.391248) : Erdos99.Statement :=
  erdos_99_of_two (Waves198.two_of_data cR cA) hC

theorem walls198 : ∀ᵐ τ : ℝ, w τ ≤ 0.391248 := S08.w_le.mono fun _ h => h.trans (by norm_num)

/-- **`erdos_99`** from the two certificates alone. -/
theorem erdos_99_of_certs198 (hR : SortedCert W15b198.phiR) (hA : SortedCert W15b198.phiA) : Erdos99.Statement :=
  erdos_99_of_two (Waves198.two_of_sorted hR hA) walls198

/-- **`erdos_99`** from the data of the two tables alone. -/
theorem erdos_99_of_data198B {L : List (List (List S04.PanE))} {M : List Bool} {w₁ : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w₁ Tr R)
    {L₁ L₂ : List (List (List S04.PanE))} {M₁ M₂ : List Bool} {w₂ : ℕ} {Tr' : LvT} {R' : List Rec}
    (cA : CertM W15b198.tableA lA15 kA15N24 kA15N32 L₁ L₂ M₁ M₂ w₂ Tr' R') : Erdos99.Statement := erdos_99_of_dataM198 cR cA walls198

end E99Hoop.Slim.S02.End198
