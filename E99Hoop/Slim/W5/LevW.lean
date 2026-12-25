module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.W5.LevP
public import E99Hoop.Slim.W4.PosGF

@[expose] public section

/-!
# The level function with W4's test

`panOKW`: `panOKP` (`LevP.lean`) with `W4.posGL` for the test of a pack, for the layouts with digits of 64 bits, 24 positions a side and 15 waves. `panW`, `ChunkG.ofW`: what `Lev.panStmt2`
and `ChunkG.of` say of `Lev.panOK`. Both take the hypothesis `PosGStmt`, the statement of the theorem `W4.posGL_sound`; `LevX.lean` proves it and takes it away.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W5

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev E99Hoop.Slim E99Hoop.Slim.S08.LevEnd

/-- **The statement of `W4.posGL_sound`** (`W4/ConvG.lean`). -/
def PosGStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.F = 64 → 16 ∣ P.n → 0 < P.n →
  (l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) → W4.rowsN groups = true → kwOf groups = 15 → ZHolds P l groups Z z → W4.posGL P.n groups Z a θ = true →
  ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ

/-- W4's test with the threshold of a level. -/
def posW (P : Par) (l : LP) (G : Glob) (Z a : Nat) : Bool := W4.posGL (Nat.mul P.c P.nc) G.groups Z a (thMax P l 324)

/-- **Some panels with the same `a`, `g`, `n`, `m`**, every test with W4's function. -/
def panOKW (P : Par) (l : LP) (G : Glob) (T : Circ) (ps : List S04.Pan) : Bool := panOKP (posW P l G) P l G T ps

/-- What `posGL` asks of a layout: one check for all levels of the layout. -/
def layW (P : Par) (l : LP) (G : Glob) : Bool :=
  andB (andB (Nat.beq P.F 64) (andB (Nat.beq (Nat.mod (Nat.mul P.c P.nc) 16) 0) (Nat.ble 1 (Nat.mul P.c P.nc))))
    (andB (andB (Nat.beq l.H 12) (andB (Nat.beq l.tt 32312) (Nat.beq l.bw 22))) (andB (W4.rowsN G.groups) (Nat.beq (lenL (flatL G.groups)) 15)))

variable {P : Par} {l : LP} {G : Glob}

theorem posW_ok (h4 : PosGStmt) (h : layW P l G = true) : PosOK (posW P l G) P l G.groups (thMax P l 324) := by
  obtain ⟨a, b⟩ := andB_iff.1 h
  obtain ⟨a1, a⟩ := andB_iff.1 a
  obtain ⟨a2, a3⟩ := andB_iff.1 a
  obtain ⟨b, c⟩ := andB_iff.1 b
  obtain ⟨b1, b⟩ := andB_iff.1 b
  obtain ⟨b2, b3⟩ := andB_iff.1 b
  obtain ⟨c1, c2⟩ := andB_iff.1 c
  have hk : kwOf G.groups = 15 := (slotStmt G.groups).2.2.symm.trans (Nat.eq_of_beq_eq_true c2)
  exact fun Z a z hz hp => h4 P G.groups l Z a (thMax P l 324) z (Nat.eq_of_beq_eq_true a1) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true a2)) (Nat.le_of_ble_eq_true a3)
    ⟨Nat.eq_of_beq_eq_true b1, Nat.eq_of_beq_eq_true b2, Nat.eq_of_beq_eq_true b3⟩ c1 hk hz hp

/-- **Panels from the kernel's check with W4's test.** -/
theorem panW (h4 : PosGStmt) {Ws : List (List WaveCoef)} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {ps : List S04.Pan} (hT : TabL Ws P G circ gs) (hL : LevRoom Ws P C D1 gs l 324)
    (hl : layW P l G = true) (h : panOKW P l G circ ps = true) : ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := panP hT hL (posW_ok h4 hl) h

/-- **A chunk with one layout** from the kernel's checks with W4's test; `S08`'s `ChunkG.of` for `panOKW`. -/
theorem chunkW (h4 : PosGStmt) {T : List IntWave} {s : List ℤ} (hp : GroupPerm T) {circ : Circ} {C : StepConst} {D1 gs : ℝ} (hT : TabL (S02.Kn.groupsC s T) P G circ gs)
    (hR : LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) (hl : layW P l G = true) {N : ℕ} (hN : 2 * l.H = N) {cn : KConst} {c : List (List S04.PanE)}
    (h : ∀ lev ∈ c, panOKW P l G circ (lev.map S04.PanE.p) = true) (hn : ∀ lev ∈ c, ∀ e ∈ lev, e.p.n = P.n) (he : S04.errsB cn c.flatten = true) : ChunkG s N T cn c := by
  subst hN
  exact ⟨fun lev hm => holdL_of hp (panW h4 hT hR hl (h lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact hn lev hm e h1, he⟩

end E99Hoop.Slim.W5
