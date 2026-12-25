module

public import E99Hoop.Slim.S02.LPart
public import E99Hoop.Slim.S02.K32_A_h9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B6D
import E99Hoop.Slim.S04.Dat.A117p10

@[expose] public section

/-! Written by `slimboard/S08/N1/mk_tips.py`; don't edit by hand. Evaluations of the chunk A123, file 1 of 6. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

namespace E99Hoop.Slim.S04.Dat.A123_

theorem k0_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 0 ((A123.getD 0 []).map PanE.p) = true := by decide +kernel

end E99Hoop.Slim.S04.Dat.A123_
