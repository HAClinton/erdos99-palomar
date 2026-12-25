module

public import E99Hoop.Slim.S08.LevGen

@[expose] public section

/-!
# Levels with lowered margins

Written by a script; don't edit by hand. The definitions that `LevL.lean` and the files of evaluations with the faster test function share.
-/

open E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W6.L

/-- The levels number `ids` of a chunk. -/
def pick (c : List (List PanE)) (ids : List ℕ) : List (List PanE) := ids.map (fun i : ℕ => c.getD i [])

/-- What the margins of the levels in `Fast/*f.lean` are lowered by, in the unit `2^-60`: 3.0 millionths. -/
def cutM : ℕ := 3458764513821

/-- Levels with both margins lowered by `cutM`. -/
def low (c : List (List PanE)) : List (List PanE) := c.map (fun l : List PanE => l.map (fun e : PanE => { p := { e.p with m := e.p.m - cutM }, n1 := e.n1, n3 := e.n3, m' := e.m' - cutM }))

end E99Hoop.Slim.W6.L
