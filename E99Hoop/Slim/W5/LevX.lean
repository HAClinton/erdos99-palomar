module

public import E99Hoop.Slim.W5.LevW
public import E99Hoop.Slim.W4.ConvG

@[expose] public section

/-!
# The level function with W4's test, no hypothesis open

`posGStmt`: the hypothesis `PosGStmt` of `LevW.lean` is W4's theorem `posGL_sound`. With it `panX` and `chunkX` are `panW` and `chunkW` without it.

`TestOK f`: what is asked of any test `f n groups Z a θ` of a pack for these layouts; `panOKF f` is the level function with this test, `chunkF` its chunk theorem: a new test (W4's
`posGD`) needs only its own `TestOK`.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W5

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev E99Hoop.Slim E99Hoop.Slim.S08.LevEnd

/-- W4's theorem. -/
theorem posGStmt : PosGStmt := W4.posGL_sound

/-- What is asked of a test. -/
def TestOK (f : Nat → List (List PairCert.Wave) → Nat → Nat → Nat → Bool) : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ),
  P.F = 64 → 16 ∣ P.n → 0 < P.n → (l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) → W4.rowsN groups = true → kwOf groups = 15 → ZHolds P l groups Z z → f P.n groups Z a θ = true →
  ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ

theorem posGL_test : TestOK W4.posGL := posGStmt

/-- The level function with the test `f`. -/
def panOKF (f : Nat → List (List PairCert.Wave) → Nat → Nat → Nat → Bool) (P : Par) (l : LP) (G : Glob) (T : Circ) (ps : List S04.Pan) : Bool :=
  panOKP (fun Z a : Nat => f (Nat.mul P.c P.nc) G.groups Z a (thMax P l 324)) P l G T ps

variable {P : Par} {l : LP} {G : Glob} {f : Nat → List (List PairCert.Wave) → Nat → Nat → Nat → Bool}

theorem testF_ok (hf : TestOK f) (h : layW P l G = true) : PosOK (fun Z a : Nat => f (Nat.mul P.c P.nc) G.groups Z a (thMax P l 324)) P l G.groups (thMax P l 324) := by
  obtain ⟨a, b⟩ := andB_iff.1 h
  obtain ⟨a1, a⟩ := andB_iff.1 a
  obtain ⟨a2, a3⟩ := andB_iff.1 a
  obtain ⟨b, c⟩ := andB_iff.1 b
  obtain ⟨b1, b⟩ := andB_iff.1 b
  obtain ⟨b2, b3⟩ := andB_iff.1 b
  obtain ⟨c1, c2⟩ := andB_iff.1 c
  have hk : kwOf G.groups = 15 := (slotStmt G.groups).2.2.symm.trans (Nat.eq_of_beq_eq_true c2)
  exact fun Z a z hz hp => hf P G.groups l Z a (thMax P l 324) z (Nat.eq_of_beq_eq_true a1) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true a2)) (Nat.le_of_ble_eq_true a3)
    ⟨Nat.eq_of_beq_eq_true b1, Nat.eq_of_beq_eq_true b2, Nat.eq_of_beq_eq_true b3⟩ c1 hk hz hp

/-- **Panels from the kernel's check with the test `f`.** -/
theorem panF (hf : TestOK f) {Ws : List (List WaveCoef)} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {ps : List S04.Pan} (hT : TabL Ws P G circ gs) (hL : LevRoom Ws P C D1 gs l 324)
    (hl : layW P l G = true) (h : panOKF f P l G circ ps = true) : ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := panP hT hL (testF_ok hf hl) h

/-- **A chunk with one layout** from the kernel's checks with the test `f`. -/
theorem chunkF (hf : TestOK f) {T : List IntWave} {s : List ℤ} (hp : GroupPerm T) {circ : Circ} {C : StepConst} {D1 gs : ℝ} (hT : TabL (S02.Kn.groupsC s T) P G circ gs)
    (hR : LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) (hl : layW P l G = true) {N : ℕ} (hN : 2 * l.H = N) {cn : KConst} {c : List (List S04.PanE)}
    (h : ∀ lev ∈ c, panOKF f P l G circ (lev.map S04.PanE.p) = true) (hn : ∀ lev ∈ c, ∀ e ∈ lev, e.p.n = P.n) (he : S04.errsB cn c.flatten = true) : ChunkG s N T cn c := by
  subst hN
  exact ⟨fun lev hm => holdL_of hp (panF hf hT hR hl (h lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact hn lev hm e h1, he⟩

/-- `panW` without a hypothesis on the test. -/
theorem panX {Ws : List (List WaveCoef)} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {ps : List S04.Pan} (hT : TabL Ws P G circ gs) (hL : LevRoom Ws P C D1 gs l 324)
    (hl : layW P l G = true) (h : panOKW P l G circ ps = true) : ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := panW posGStmt hT hL hl h

/-- `chunkW` without a hypothesis on the test. -/
theorem chunkX {T : List IntWave} {s : List ℤ} (hp : GroupPerm T) {circ : Circ} {C : StepConst} {D1 gs : ℝ} (hT : TabL (S02.Kn.groupsC s T) P G circ gs)
    (hR : LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) (hl : layW P l G = true) {N : ℕ} (hN : 2 * l.H = N) {cn : KConst} {c : List (List S04.PanE)}
    (h : ∀ lev ∈ c, panOKW P l G circ (lev.map S04.PanE.p) = true) (hn : ∀ lev ∈ c, ∀ e ∈ lev, e.p.n = P.n) (he : S04.errsB cn c.flatten = true) : ChunkG s N T cn c :=
  chunkW posGStmt hp hT hR hl hN h hn he

end E99Hoop.Slim.W5
