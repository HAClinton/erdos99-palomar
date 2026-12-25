module

public import Erdos99Lean.PlaneStatement
public import E99Hoop.Final.WaveData
public import E99Hoop.Slim.S08.New.RootB

@[expose] public section

namespace E99Hoop.Final

/-- **The theorem from the waves alone.** -/
theorem erdos_99_of_waveData (h : WaveData) : Erdos99.Statement := by
  obtain ⟨b, c, hb, hb2, hbc, hc, hw, hB, hR⟩ := h
  exact Slim.S08.erdos_99_of_floors hb hb2 hbc hc hw hB hR

end E99Hoop.Final
