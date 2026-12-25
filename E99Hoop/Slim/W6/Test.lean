module

public import E99Hoop.Slim.W5.LevX
public import E99Hoop.Slim.W4.PosES

@[expose] public section

/-!
# The test function of the faster levels

Most files of `Slim/W6/Fast/` evaluate the level function `panOKF` with the test named here; those whose names end in `q` use `panOKQ` with the test `posGQ`.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W6.L

/-- The test: W4's with 30 products of 16 limbs. -/
abbrev test : Nat → List (List PairCert.Wave) → Nat → Nat → Nat → Bool := W4.E.posGE

/-- It is right. -/
theorem test_ok : W5.TestOK test := W4.E.posGE_sound

end E99Hoop.Slim.W6.L
