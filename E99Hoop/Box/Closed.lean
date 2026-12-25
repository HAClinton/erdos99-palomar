module

public import E99Hoop.Box.Main
public import E99Hoop.Zigzag.Main

@[expose] public section

/-!
# Proposition B from the wave certificate alone (Lean push HBOX)

`boxPrice : ExistsWave 0.2044 → BoxPrice 0.2044`: `boxPrice_of` with Lemma 6.4, `Zigzag.zigzagWall` (push HZIG).

Rows proposed (the registry holds the reviewed verdict): `GAINR:BOX`.
-/

namespace E99Hoop.Box

/-- **Proposition B** (`GAINR:BOX`) from the wave certificate. -/
theorem boxPrice (hw : ExistsWave 0.2044) : BoxPrice 0.2044 :=
  boxPrice_of Zigzag.zigzagWall hw

end E99Hoop.Box
