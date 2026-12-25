module

public import E99Hoop.Slim.S02.LMain
public import E99Hoop.Slim.S02.LSide
public import E99Hoop.Slim.S02.LInt
public import E99Hoop.Slim.S02.LEd
public import E99Hoop.Slim.S08.LevTab
public import E99Hoop.Slim.S08.LevPos
public import E99Hoop.Slim.S18.Link
public import E99Hoop.Slim.S18.LevReal
public import E99Hoop.Slim.S18.XPos
public import E99Hoop.Slim.S18.XGroup

@[expose] public section

/-!
# The level function is right

`panStmt2`: `panOK P l G circ ps = true`, one evaluation in the kernel, gives `Pan.Holds` for every panel of the list, for any layout with `TabL` and `LevRoom`. No hypothesis.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

theorem xStmt : XStmt := S18.xStmt S18.csStmt (S18.groupStmt S18.csStmt)

theorem coreStmt : CoreStmt := core_of (intStmt sideStmt ctlStmt recStmt cutStmt (posStmt xStmt) (tabStmt xStmt) tripStmt) eStmt S18.realStmt

theorem panStmt2 : PanStmt2 := pan_of coreStmt S18.linkStmt lvl_Dc

end E99Hoop.Slim.S02.Lev
