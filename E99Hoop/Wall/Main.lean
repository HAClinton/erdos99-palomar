module

public import E99Hoop.Wall.BareRim
public import E99Hoop.Wall.CertFinal
public import E99Hoop.Wall.Equi
public import E99Hoop.Wall.FamilyNumbers
public import E99Hoop.Wall.FloorRow
public import E99Hoop.Wall.ListBound
public import E99Hoop.Wall.Near30
public import E99Hoop.Wall.Packing
public import E99Hoop.Wall.RepeatRow

@[expose] public section

/-!
# Flat walls: the results (Section 4 of the text, its certificate A.4, and what 9.1 says of straight walls; Lean push HWALL)

Without hypotheses:
* `listBound_holds`: Lemma 4.7, a valid list of local changes gives a wall of the cost it promises;
* `wallBasics_holds`: Lemmas 4.2 and 4.4, `w` is measurable and lies between 0 and `√3/4`;
* `wallCert_holds`: Lemma 4.8 (c) and Theorem 4.9, the certified walls (437 lists, 8 families, all checked by the kernel);
* `cStarUpper_holds`: (9.2), `c_* ≤ (3 - √3)/4`;
* `wallFinite_holds`, `rowFinite_holds`: finite pieces of walls cost no less than whole walls.

From the wave `ExistsWave 0.2044` (Proposition 3.3 with Corollary 3.6):
* `cStarFloor_of_wave`: `c_* ≥ .2044`;
* `wallNear30_of_wave`, `wallNear30Half_of_wave`: Lemma X4, walls near 30° cost at most `c_* - (c_* - C0)²` in the limit.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

/-- **Lemma 4.7.** -/
theorem listBound_holds : ListBound := by
  refine listBound equidist fun τ => ⟨12, by norm_num, fun T K N hT hK hN => ?_⟩
  obtain ⟨s, -, h⟩ := bare_finite τ hT hK (by linarith : (0 : ℝ) ≤ N)
  exact ⟨s, h⟩

/-- **Lemmas 4.2 and 4.4.** -/
theorem wallBasics_holds : WallBasics :=
  ⟨measurable_w_of_packing wallPacking, fun τ => ⟨w_nonneg τ, w_le_sqrt3_div_four wallPacking τ⟩⟩

/-- **Lemma 4.8 (c) and Theorem 4.9**, the certified walls. -/
theorem wallCert_holds : WallCert := wallCert_of wallPacking listBound_holds (Fam.families_cost listBound_holds)

/-- **(9.2)** -/
theorem cStarUpper_holds : CStarUpper := cStarUpper wallPacking

theorem wallFinite_holds : WallFinite := wallFinite_of_packing wallPacking

theorem rowFinite_holds : RowFinite := rowFinite_of wallPacking

/-- **(9.1) in the form of GAIN30**: `c_* ≥ .2044`, from the wave. -/
theorem cStarFloor_of_wave (h : ExistsWave 0.2044) : CStarFloor 0.2044 := cStarFloor h (by norm_num)

/-- **Lemma X4** with the full gain, from the wave. -/
theorem wallNear30_of_wave (h : ExistsWave 0.2044) : WallNear30 := wallNear30_of_floor wallPacking (cStarFloor_of_wave h)

theorem wallNear30Half_of_wave (h : ExistsWave 0.2044) : WallNear30Half := (wallNear30_of_wave h).half

end E99Hoop
