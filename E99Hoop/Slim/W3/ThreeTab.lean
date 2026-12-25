module

public import E99Hoop.Slim.W3.Stmt
public import E99Hoop.Slim.S04.FB5R
public import E99Hoop.Slim.S04.FB5A

@[expose] public section

/-!
# The constants of order at most three of the tables of `b = .198`

* `three_of`: from the bounds of the changed table (`StepBounds`, `FiveLow`), for `|p|, |q| ≤ 4`;
* `kRq`, `kAq` in `ℚ`, `kR`, `kA` their casts; **`three_R15`, `three_A15`**.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05

set_option autoImplicit false

namespace E99Hoop.Slim.W3

/-- The nine constants in `ℝ`. -/
noncomputable def K3.cast (K : K3 ℚ) : K3 ℝ := ⟨K.c30, K.c21, K.c12, K.c03, K.c20, K.c11, K.c02, K.c10, K.c01⟩

/-- Table R of `W15b198`. -/
def kRq : K3 ℚ := ⟨1511 / 10, 6413 / 100, 323 / 10, 4433 / 100, 1164 / 100, 4947 / 1000, 6737 / 1000, 884 / 1000, 1205 / 1000⟩

/-- Table A of `W15b198`. -/
def kAq : K3 ℚ := ⟨1243 / 10, 6571 / 100, 3799 / 100, 5481 / 100, 9668 / 1000, 5136 / 1000, 7852 / 1000, 793 / 1000, 1307 / 1000⟩

noncomputable section

def kR : K3 ℝ := kRq.cast

def kA : K3 ℝ := kAq.cast

/-- For small `|p|, |q|` the constants of the changed table serve the table itself. -/
theorem three_of {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (h : StepBounds ws C) (h5 : FiveLow (ws.map changed) C5)
    (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) :
    Three ws ⟨C5.c30, C.c21, C.c12, C.c03, C5.c20, C.c11, C.c02, C5.c10, C.c01⟩ := by
  have k := derivSum_le_changed ws hws
  exact ⟨fun t => (k _ _ t).trans (h5.k30 t), fun t => (k _ _ t).trans (h.k21 t), fun t => (k _ _ t).trans (h.k12 t),
    fun t => (k _ _ t).trans (h.k03 t), fun t => (k _ _ t).trans (h5.k20 t), fun t => (k _ _ t).trans (h.k11 t),
    fun t => (k _ _ t).trans (h.k02 t), fun t => (k _ _ t).trans (h5.k10 t), fun t => (k _ _ t).trans (h.k01 t)⟩

/-- **The nine constants of Table R of `W15b198`.** -/
theorem three_R15 : Three (W15b198.tableR.map IntWave.toCoef) kR := by
  have h5 : FiveLow ((W15b198.tableR.map IntWave.toCoef).map changed) low5R15 := by
    rw [FB_.R15.tab_split]
    exact FiveLow.split _ _ FB_.R15.isSum FB_.R15N5.low
  have h := three_of FB15.stepBounds_R15 h5 deg4_R15
  have e : (⟨low5R15.c30, constR15.c21, constR15.c12, constR15.c03, low5R15.c20, constR15.c11, constR15.c02, low5R15.c10, constR15.c01⟩ : K3 ℝ) = kR := by
    norm_num [kR, kRq, K3.cast, low5R15, constR15]
  rwa [e] at h

/-- **The nine constants of Table A of `W15b198`.** -/
theorem three_A15 : Three (W15b198.tableA.map IntWave.toCoef) kA := by
  have h := three_of FB15.stepBounds_A15 FB_.A15N5.low deg4_A15
  have e : (⟨low5A15.c30, constA15.c21, constA15.c12, constA15.c03, low5A15.c20, constA15.c11, constA15.c02, low5A15.c10, constA15.c01⟩ : K3 ℝ) = kA := by
    norm_num [kA, kAq, K3.cast, low5A15, constA15]
  rwa [e] at h

end

end E99Hoop.Slim.W3
