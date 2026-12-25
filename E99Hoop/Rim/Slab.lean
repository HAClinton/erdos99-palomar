module

public import E99Hoop.Rim.Pieces
public import E99Hoop.Rim.FlatSlab

@[expose] public section

/-!
# Lemma 6.2 in a rectangle, with nothing assumed (Lean push HFLAT)

`flatSlab : FlatSlab`, from `wallOfPieces` (helper A) and `flatSlab_of` (helper B).
-/

namespace E99Hoop.Rim

/-- **Lemma 6.2 in a rectangle.** -/
theorem flatSlab : FlatSlab := flatSlab_of wallOfPieces

end E99Hoop.Rim
