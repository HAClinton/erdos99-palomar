module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S02.LPart

@[expose] public section

/-!
# A level in parts, for the end of the chain

`holdL_parts`: the twin of `holdL_pan` for a level whose tests are evaluated in `k` parts of `c` tests (`S02.Lev.headOK`, `partOK`, `pan_parts`).
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05

namespace E99Hoop.Slim.S08.LevEnd

variable {T : List IntWave}

/-- **The panels of a level from its parts**: any layout, any grid of positions. -/
theorem holdL_parts {s : List ℤ} (hp : GroupPerm T) {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : S02.Lev.LP}
    (hT : S02.Lev.TabL (S02.Kn.groupsC s T) P G circ gs) (hR : S02.Lev.LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) {N : ℕ} (hN : 2 * l.H = N) {ps : List Pan}
    (hn : ∀ p ∈ ps, p.n = P.n) {c k : ℕ} (h0 : S02.Lev.headOK P.con.st c k ps = true) (h : ∀ i < k, S02.Lev.partOK P l G circ c i ps = true) : HoldL s N T ps := by
  subst hN
  exact holdL_of hp (S02.Lev.pan_parts hT hR h0 h) hn

end E99Hoop.Slim.S08.LevEnd
