module

public import E99Hoop.Slim.S06.RootD
public import E99Hoop.Slim.S08.New.WallsB

@[expose] public section

/-!
# The root theorem on the walls of `New/WallsB.lean`

`E99Hoop.Slim.S06.D.erdos_99_of_waves` asks of the walls one bound only, `w τ ≤ c + .9407 b` at almost every tilt, where `b` is the floor of the waves in every
direction and `c` the floor straight across the rows; `w_le` is that bound for the floors below.
-/

namespace E99Hoop.Slim.S08

/-- Waves with the floors `b` in every direction and `c` straight across the rows are enough when `c + .9407 b` is at least `.3843`. -/
theorem erdos_99_of_floors {b c : ℝ} (hb : 19 / 100 ≤ b) (hb2 : b ≤ 0.48) (hbc : b ≤ c) (hc : c ≤ 1.0353 * b) (h : 0.3843 ≤ c + 0.9407 * b)
    (hw : ExistsWave b) (hr : S12.RowWave c) : Erdos99.Statement :=
  S06.D.erdos_99_of_waves hb hb2 hbc hc hw hr (w_le.mono fun _ h' => h'.trans h)

/-- The floors `.1945` and `.20134`. -/
theorem erdos_99_of_existsWave_1945 (hw : ExistsWave 0.1945) (hr : S12.RowWave 0.20134) : Erdos99.Statement :=
  erdos_99_of_floors (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw hr

end E99Hoop.Slim.S08
