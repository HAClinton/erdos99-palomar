module

public import E99Hoop.Slim.S04.FB5

@[expose] public section

/-!
# The constants of order five for the tables of `b = .198`

In the order `c50, c41, c32, c23, c14, c05, c30, c20, c10, c00` (`c_ji`: order `j` in the direction, weight `(π‖K‖)^i`). `c50` is about twice the value
found in floats, the others are 5 to 16 percent above. The proofs: `five_R15N24`, `five_A15N32` in `Five15.lean`.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

/-- Table R of `W15b198` on the 24-grid. -/
def const5R15N24 : StepConst5 := ⟨105000, 17528, 7147, 3263, 2127, 3005, 166.4, 12.82, 0.974, 0.278⟩

/-- Table A of `W15b198` on the 32-grid. -/
def const5A15N32 : StepConst5 := ⟨105000, 18526, 7978, 4242, 2734, 3723, 129.2, 10.05, 0.824, 0.266⟩

end

end E99Hoop.Slim.S04
