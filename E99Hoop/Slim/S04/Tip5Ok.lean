module

public import E99Hoop.Slim.S04.Tip5
public import E99Hoop.Slim.S04.Five15

@[expose] public section

/-!
# The turn error near the two tips, without hypotheses

`okRunit` … of `Tip5.lean` with the bounds of order five (`Five15.lean`).
-/

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05

set_option autoImplicit false

namespace E99Hoop.Slim.S04.Tip5

theorem tipRunit : kRunit.Ok ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) := okRunit five_R15N24
theorem tipRzero : kRzero.Ok ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) := okRzero five_R15N24
theorem tipAunit : kAunit.Ok ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) := okAunit five_A15N32
theorem tipAzero : kAzero.Ok ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) := okAzero five_A15N32

end E99Hoop.Slim.S04.Tip5
