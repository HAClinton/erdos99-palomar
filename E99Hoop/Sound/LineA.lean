module

public import E99Hoop.Sound.LineAWalk
public import E99Hoop.Sound.Long

@[expose] public section

/-!
# The a-lines (push HSOUND, helper LINEA)

`lineALemma`: along a line with `b₁`, `b₂` fixed the second derivative of the sum less the excess is at least `-boundA`
(`cert/CERT_READY.md`, 3, 5, 6, 7). The walk is in `LineAWalk.lean`, the longest side in `Long.lean`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

theorem lineALemma {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (hG : Good C) :
    LineALemma ws C :=
  LineAH.lineA_of_long hC fun m t _ hI _ _ _ hc h0 h1 => long_side hC hws hG m t hI hc h0 h1

end E99Hoop.Sound
