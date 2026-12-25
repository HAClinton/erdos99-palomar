module

public import E99Hoop.Slim.S03.PackW
public import E99Hoop.Slim.S03.MulW
public import E99Hoop.Slim.S03.CornerW
public import E99Hoop.Slim.S03.ProdW

@[expose] public section

/-!
# The front of the wide kernel function is right

The join of the four pieces: `xW` of a shape holds the digits `Xint` of `E99Hoop/Cert`'s model, bias `6·2^sx` (`xW_holds : XWStmt`), from the circle table in wide form
(`PackW.lean`), the turn (`PackW.lean`), the product through the bits and `E99Hoop/Cert`'s table of `E` in wide form (`MulW.lean`), `G` of a corner (`CornerW.lean`) and the products of
the three corners (`ProdW.lean`).
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S03

open E99Hoop.PairCert

/-- **The front:** the double pack `xW` of a shape holds `Xint`, bias `6·2^sx`. -/
theorem xW_holds : XWStmt :=
  xWStmt slotStmt rotWStmt mulWStmt (cornerWStmt slotStmt (wideTStmt slotStmt) rotWStmt) (denseEStmt slotStmt)

end E99Hoop.Slim.S03
