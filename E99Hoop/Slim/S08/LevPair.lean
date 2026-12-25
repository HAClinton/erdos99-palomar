module

public import E99Hoop.Slim.S08.LevEnd

@[expose] public section

/-!
# A level of several panels, each evaluated as a level of its own

`S02.Lev.lvlOf` builds a level from all its panels only if twice the step is a whole number of turns; else it takes the first panel alone. A list with several panels at an uneven
step is therefore split: `HoldL.split`.
-/

set_option autoImplicit false

open E99Hoop.PairCert E99Hoop.Slim.S04

namespace E99Hoop.Slim.S08.LevEnd

/-- **A level from its first `k` panels and the others.** -/
theorem HoldL.split {s : List ℤ} {N : ℕ} {T : List IntWave} {l : List S04.PanE} (k : ℕ) (ha : HoldL s N T ((l.take k).map S04.PanE.p))
    (hb : HoldL s N T ((l.drop k).map S04.PanE.p)) : HoldL s N T (l.map S04.PanE.p) := by
  have h := ha.append hb
  rwa [← List.map_append, List.take_append_drop] at h

end E99Hoop.Slim.S08.LevEnd
