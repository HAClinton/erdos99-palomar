module

public import E99Hoop.Slim.S12.Lower

@[expose] public section

/-! # What the proof needs of the waves

The one interface between the proof and the certificate of the waves. `Certificate.lean` proves `WaveData` and is the only file that knows the data; `Main.lean`
proves the theorem from `WaveData` and knows no data. Another certificate, with other floors, replaces `Certificate.lean` and what only that file imports. -/

namespace E99Hoop.Final

/-- Waves exist with a floor `b` in every direction and a floor `c` straight across the rows, where `b` and `c` are as large as the count of the proof needs. -/
def WaveData : Prop :=
  ∃ b c : ℝ, 19 / 100 ≤ b ∧ b ≤ 0.48 ∧ b ≤ c ∧ c ≤ 1.0353 * b ∧ 0.3843 ≤ c + 0.9407 * b ∧ ExistsWave b ∧ Slim.S12.RowWave c

end E99Hoop.Final
