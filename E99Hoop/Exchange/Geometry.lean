module

public import E99Hoop.Exchange.RimApart
public import E99Hoop.Exchange.RimCover

@[expose] public section

/-!
# The exchange: the geometry of the blocks of the rim, put together (Lean push HEXCH)

`blockGeometry : BlockGeometry` from `block_below`, `block_inside`, `block_apart`, `block_cover`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Exchange

/-- **The blocks of the rim of a long hoop.** -/
theorem blockGeometry : BlockGeometry := by
  intro N B η h1 h2 h3 h4
  obtain ⟨b1, hb1, D1, hD1, H1⟩ := block_below N B η h1 h2 h3 h4
  obtain ⟨b2, hb2, D2, hD2, H2⟩ := block_inside N B η h1 h2 h3 h4
  obtain ⟨b3, hb3, D3, hD3, H3⟩ := block_apart N B η h1 h2 h3 h4
  obtain ⟨b4, hb4, D4, hD4, H4⟩ := block_cover N B η h1 h2 h3 h4
  have hb : 0 < min (min b1 b2) (min b3 b4) := lt_min (lt_min hb1 hb2) (lt_min hb3 hb4)
  refine ⟨min (min b1 b2) (min b3 b4), hb, max (max D1 D2) (max D3 D4), le_max_of_le_left (le_max_of_le_left hD1), ?_⟩
  intro A k v α o φ g1 g2 g3 g4 hD
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ : (D1 ≤ _ ∧ D2 ≤ _) ∧ D3 ≤ _ ∧ D4 ≤ _ := by simpa only [max_le_iff] using hD
  exact ⟨H1 _ hb ((min_le_left _ _).trans (min_le_left _ _)) A k v α o φ g1 g2 g3 g4 d1,
    H2 _ hb ((min_le_left _ _).trans (min_le_right _ _)) A k v α o φ g1 g2 g3 g4 d2,
    H3 _ hb ((min_le_right _ _).trans (min_le_left _ _)) A k v α o φ g1 g2 g3 g4 d3,
    H4 _ hb ((min_le_right _ _).trans (min_le_right _ _)) A k v α o φ g1 g2 g3 g4 d4⟩

end E99Hoop.Exchange
