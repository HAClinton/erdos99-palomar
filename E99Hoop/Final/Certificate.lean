module

public import E99Hoop.Final.WaveData
public import E99Hoop.Slim.S02.Waves198
public import E99Hoop.Slim.W6.CertL

@[expose] public section

/-! The certificate with the floor .198, its four corners proved by rays: the only file of the proof that names it. -/

namespace E99Hoop.Final

theorem waveData : WaveData :=
  have h := Slim.S02.Waves198.two_of_sorted (Slim.W6.L.sortedR Slim.W6.L.levR) (Slim.W6.L.sortedA Slim.W6.L.levA)
  ⟨0.198, 0.2049894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, h.1, h.2⟩

end E99Hoop.Final
