module

public import E99Hoop.Corner.Layer
public import E99Hoop.Corner.Limit
public import E99Hoop.Corner.Rebuild
public import E99Hoop.Close.Main

@[expose] public section

/-!
# E99Hoop, Proposition 1.31: a common corner of the large cell and the diameter polygon (Lean push HCORNER)

`commonCorner : CommonCorner`, the interface statement of `Interfaces/SectionOne.lean`: if `LargeCell κ` holds for some `κ`, then for all large `n`
every lexicographically smallest optimal set has a cell that carries the large one and shares a corner with the diameter polygon.

* `layerExists` (Lemmas 1.28, 1.29): the data of one large set without a common corner;
* `arcLimit`: along a sequence of such sets the arcs and the thickness converge;
* `rebuild` (Lemma S8, Section 1.9): near the limit there is a set with at least as many points and a smaller diameter.
-/

namespace E99Hoop.Corner

theorem commonCorner : CommonCorner := commonCorner_of layerExists arcLimit rebuild

/-- With Lemma 1.26 (push HCLOSE): of Section 1 only the large cell is left. -/
theorem section1_of_oneLargeCell (h : OneLargeCell) : Section1 := section1_of_parts h commonCorner Close.hoopOfCommonCorner

end E99Hoop.Corner
