module

public import E99Hoop.Slim.W5.LevX
public import E99Hoop.Slim.W4.PosQS

@[expose] public section

/-!
# The level function with the test for 32 positions a side

`panOKQ`: W5's `panOKP` with `posGQ`; `layQ`: what `posGQ` asks of a layout, one check for all levels of the layout; `chunkQ`: the chunk theorem. Copies of `panOKF`, `layW`, `testF_ok`,
`panF`, `chunkF` of `Slim/W5/LevX.lean` with `H = 16`, `tt = 32421`.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W4.Q

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev E99Hoop.Slim E99Hoop.Slim.S08.LevEnd

/-- The level function with `posGQ`. -/
def panOKQ (P : Par) (l : LP) (G : Glob) (T : Circ) (ps : List S04.Pan) : Bool :=
  W5.panOKP (fun Z a : Nat => posGQ (Nat.mul P.c P.nc) G.groups Z a (thMax P l 324)) P l G T ps

/-- What `posGQ` asks of a layout. -/
def layQ (P : Par) (l : LP) (G : Glob) : Bool :=
  andB (andB (Nat.beq P.F 64) (andB (Nat.beq (Nat.mod (Nat.mul P.c P.nc) 16) 0) (Nat.ble 1 (Nat.mul P.c P.nc))))
    (andB (andB (Nat.beq l.H 16) (andB (Nat.beq l.tt 32421) (Nat.beq l.bw 22))) (andB (rowsQ G.groups) (Nat.beq (lenL (flatL G.groups)) 15)))

variable {P : Par} {l : LP} {G : Glob}

theorem testQ_ok (h : layQ P l G = true) : W5.PosOK (fun Z a : Nat => posGQ (Nat.mul P.c P.nc) G.groups Z a (thMax P l 324)) P l G.groups (thMax P l 324) := by
  obtain ⟨a, b⟩ := LPack.and_iff.1 h
  obtain ⟨a1, a⟩ := LPack.and_iff.1 a
  obtain ⟨a2, a3⟩ := LPack.and_iff.1 a
  obtain ⟨b, c⟩ := LPack.and_iff.1 b
  obtain ⟨b1, b⟩ := LPack.and_iff.1 b
  obtain ⟨b2, b3⟩ := LPack.and_iff.1 b
  obtain ⟨c1, c2⟩ := LPack.and_iff.1 c
  have hk : kwOf G.groups = 15 := (slotStmt G.groups).2.2.symm.trans (Nat.eq_of_beq_eq_true c2)
  exact fun Z a z hz hp => posGQ_sound P G.groups l Z a (thMax P l 324) z (Nat.eq_of_beq_eq_true a1) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true a2)) (Nat.le_of_ble_eq_true a3)
    ⟨Nat.eq_of_beq_eq_true b1, Nat.eq_of_beq_eq_true b2, Nat.eq_of_beq_eq_true b3⟩ c1 hk hz hp

/-- **Panels from the kernel's check**, 32 positions a side. -/
theorem panQ {Ws : List (List WaveCoef)} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {ps : List S04.Pan} (hT : TabL Ws P G circ gs) (hL : LevRoom Ws P C D1 gs l 324)
    (hl : layQ P l G = true) (h : panOKQ P l G circ ps = true) : ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := W5.panP hT hL (testQ_ok hl) h

/-- **A chunk with one layout** from the kernel's checks, 32 positions a side. -/
theorem chunkQ {T : List IntWave} {s : List ℤ} (hp : GroupPerm T) {circ : Circ} {C : StepConst} {D1 gs : ℝ} (hT : TabL (S02.Kn.groupsC s T) P G circ gs)
    (hR : LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) (hl : layQ P l G = true) {N : ℕ} (hN : 2 * l.H = N) {cn : KConst} {c : List (List S04.PanE)}
    (h : ∀ lev ∈ c, panOKQ P l G circ (lev.map S04.PanE.p) = true) (hn : ∀ lev ∈ c, ∀ e ∈ lev, e.p.n = P.n) (he : S04.errsB cn c.flatten = true) : ChunkG s N T cn c := by
  subst hN
  exact ⟨fun lev hm => holdL_of hp (panQ hT hR hl (h lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact hn lev hm e h1, he⟩

end E99Hoop.Slim.W4.Q
