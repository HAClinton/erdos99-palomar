module

public import E99Hoop.Slim.S02.LPart
public import E99Hoop.Slim.S02.K32_A_h9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B7D
import E99Hoop.Slim.S04.Dat.A136p4

@[expose] public section

/-! Written by `slimboard/S08/N1/mk_tips.py`; don't edit by hand. Evaluations of the chunk A144, file 4 of 4. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

namespace E99Hoop.Slim.S04.Dat.A144_

theorem k3 : Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A144.getD 3 []).map PanE.p) = true := by decide +kernel

end E99Hoop.Slim.S04.Dat.A144_
