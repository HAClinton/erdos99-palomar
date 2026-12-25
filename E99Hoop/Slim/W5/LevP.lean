module

public import E99Hoop.Slim.S02.LAll
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# The level function with any test of a pack, without long divisions

`panOKP pos P l G T ps`: S02's `Lev.panOK` where every test is decided by `pos Z a` on the pack `Z` of the sum of its three recipes (`a` the constant of the test), and where the tables
of `E` take their remainders modulo `2^s - 1` by foldings (`foldAt_mod`, `modF_eq`).

**`panP`**: `panOKP pos … = true` gives `Pan.Holds` for every panel of the list, for every layout with `TabL` and `LevRoom`, if `pos` is right (`PosOK`): `pos Z a = true` bounds
`V(z) + tt·a` by `θ` at all positions and turns, for every pack `Z` with the digits `z`. S02's `posOK` is such a test (`posOK_ok`), W4's `posGL` another one.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W5

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev E99Hoop.Slim

/- ### 1. Remainders by folding -/

/-- One folding at the bit `k`. -/
def foldAt (k z : Nat) : Nat := Nat.add (Nat.land z (Nat.sub (Nat.shiftLeft 1 k) 1)) (Nat.shiftRight z k)

theorem foldAt_mod (s j z : ℕ) : foldAt (s * j) z % (2 ^ s - 1) = z % (2 ^ s - 1) := by
  have h1 : 1 ≡ 2 ^ s [MOD 2 ^ s - 1] := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl
  have hj : 1 ≡ 2 ^ (s * j) [MOD 2 ^ s - 1] := by simpa [pow_mul] using h1.pow j
  have e : foldAt (s * j) z = z % 2 ^ (s * j) + 1 * (z / 2 ^ (s * j)) := by
    change (z &&& (1 <<< (s * j)) - 1) + z >>> (s * j) = _
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, one_mul]
  rw [e]
  calc (z % 2 ^ (s * j) + 1 * (z / 2 ^ (s * j))) % (2 ^ s - 1)
      = (z % 2 ^ (s * j) + 2 ^ (s * j) * (z / 2 ^ (s * j))) % (2 ^ s - 1) := (hj.mul_right _).add_left _
    _ = z % (2 ^ s - 1) := by rw [Nat.mod_add_div]

/-- Five foldings, at `16 s, 8 s, 4 s, 2 s, s`, and the division of the short number that is left. -/
def modF (s z : Nat) : Nat :=
  Nat.mod (foldAt s (foldAt (Nat.mul s 2) (foldAt (Nat.mul s 4) (foldAt (Nat.mul s 8) (foldAt (Nat.mul s 16) z))))) (Nat.sub (Nat.pow 2 s) 1)

theorem modF_eq (s z : ℕ) : modF s z = z % (2 ^ s - 1) := by
  change foldAt s (foldAt (s * 2) (foldAt (s * 4) (foldAt (s * 8) (foldAt (s * 16) z)))) % (2 ^ s - 1) = _
  have h := foldAt_mod s 1 (foldAt (s * 2) (foldAt (s * 4) (foldAt (s * 8) (foldAt (s * 16) z))))
  rw [mul_one] at h
  rw [h, foldAt_mod, foldAt_mod, foldAt_mod, foldAt_mod]

section
variable (K : Con) (M : Nat → Nat → Nat)

def subMulM (C x y : Nat) : Nat := Nat.sub (Nat.mul (Nat.add C (Nat.pow 2 (Nat.add K.su 2))) K.r1) (M x y)
def dblCM (x : Nat) : Nat := Nat.sub (Nat.mul (Nat.mul 7 (Nat.pow 2 K.su)) K.r1) (Nat.mul 2 (M x x))
def dblSM (x y : Nat) : Nat := Nat.sub (Nat.mul 2 (M x y)) K.b1
def hornerM (t : Nat) (l : List Nat) (last : Nat) : Nat := @List.rec Nat (fun _ => Nat) last (fun C _ ih => subMulM K M C t ih) l
def powersUM (one zero c3 s3 : Nat) : Pw :=
  (fun d s : Nat => Pw.mk [one, c3, d, Nat.sub (Nat.add (M d c3) K.b1) (M s s3), dblCM K M s]
      [zero, s3, s, Nat.sub (Nat.add (M d s3) (M s c3)) K.b1, dblSM K M s d]) (dblCM K M s3) (dblSM K M s3 c3)
def dbl3M (one zero c0 s0 : Nat) : Pw :=
  (fun c1 s1 : Nat => (fun c2 s2 : Nat => powersUM K M one zero (dblCM K M s2) (dblSM K M s2 c2)) (dblCM K M s1) (dblSM K M s1 c1)) (dblCM K M s0) (dblSM K M s0 c0)
def powersM (cs sn : List Nat) (cl sl one zero : Nat) (w : Nat) : Pw :=
  (fun t : Nat => dbl3M K M one zero (hornerM K M t cs cl) (M w (hornerM K M t sn sl))) (M w w)
end

def denseEM (R : Nat → Nat) (K : Con) (e : List (List (List Pr))) : Pr :=
  (fun fl : List Pr => Pr.mk (catL K.fc (mapL (fun x : Pr => R x.re) fl)) (catL K.fc (mapL (fun x : Pr => R x.im) fl))) (flatL (flatL e))

def esWM (M : Nat → Nat → Nat) (R : Nat → Nat) (W : ConW) (K : Con) (G : Glob) (offs : List Off) : List EW :=
  mapL (fun o : Off => ewOf W (denseEM R K (eTable K G.groups (mapL (powersM K M G.cs G.sn G.cl G.sl G.one G.zero) (wChunks K G.sinT G.cosT o.x1 o.x2))))) offs

theorem esWM_eq (P : Par) (kw : ℕ) (G : Glob) (offs : List Off) :
    esWM (mulD P.con) (fun x => Nat.mod x (Nat.sub (Nat.pow 2 (Nat.mul 46 P.F)) 1)) (conW P kw) P.con G offs = esW (conW P kw) P.con G offs := rfl

/-- `mulD` with the foldings. -/
def mulF (K : Con) (s x y : Nat) : Nat :=
  modF s (Nat.land (Nat.shiftRight (Nat.add K.kpD (Nat.mul (Nat.add x K.topD) (Nat.add (Nat.land (Nat.mul y K.r46) K.m47) K.topS))) K.su) K.m48D)

theorem mulF_con (P : Par) : mulF P.con (Nat.mul P.F 47) = mulD P.con := by
  funext x y
  unfold mulF
  rw [modF_eq]
  rfl

/-- The tables of `E` without long divisions. -/
def esWF (W : ConW) (P : Par) (G : Glob) (offs : List Off) : List EW := esWM (mulF P.con (Nat.mul P.F 47)) (modF (Nat.mul 46 P.F)) W P.con G offs

theorem esWF_eq (P : Par) (kw : ℕ) (G : Glob) (offs : List Off) : esWF (conW P kw) P G offs = esW (conW P kw) P.con G offs := by
  unfold esWF
  rw [mulF_con, show modF (Nat.mul 46 P.F) = fun x => Nat.mod x (Nat.sub (Nat.pow 2 (Nat.mul 46 P.F)) 1) from funext fun x => modF_eq _ x]
  exact esWM_eq P kw G offs

/- ### 2. The level -/

section
variable (W : ConW) (Q : ConN) (pos : Nat → Nat → Bool)

/-- One test with its own transform, decided by `pos`. -/
def ndP (l : LP) (μ n z : Nat) (kP kM kV gP gM gV : List Nat) (d : Nd) : Bool :=
  andB (andB (Nat.ble d.s n) (andB (Nat.ble 1 (nthL 0 kP d.x)) (andB (Nat.ble 1 (nthL 0 kM d.y)) (Nat.ble 1 (nthL 0 kV d.v)))))
    ((fun q : Nat => andB (nodeC Q q) (pos (nodeZ Q q) (aOf μ (Nat.add (Nat.add (Nat.add (nthL 0 kP d.x) (nthL 0 kM d.y)) (nthL 0 kV d.v)) z))))
      (cutQ Q l Q.up3 (Nat.add (Nat.add (nthL 0 gP d.x) (nthL 0 gM d.y)) (rotZ W (nthL 0 gV d.v) d.s))))

/-- `xs` the packs of the sides, `ks` their constants. -/
def runP (l : LP) (μ n : Nat) (xs ks : List Nat) (L : Lvl) : Bool :=
  allL (fun e : S02.Lev.PanE => allL (ndP W Q pos l μ n (Nat.add (Nat.mul L.Dc L.m) l.er) (mapL (kapR l.e1 ks) L.rP) (mapL (kapR l.e1 ks) L.rM) (mapL (kapR l.e1 ks) L.rV)
    (mapL (recW W Q xs) L.rP) (mapL (recW W Q xs) L.rM) (mapL (recW W Q xs) L.rV)) e.nds) L.pe
end

/-- **A level**: all its tests are at most `-m/2^60` at all positions and turns, decided by `pos`. -/
def levOKP (pos : Nat → Nat → Bool) (P : Par) (l : LP) (G : Glob) (T : Circ) (L : Lvl) : Bool :=
  (fun (K : Con) (W : ConW) (tab : List Cs) (sa n : Nat) => (fun Q : ConN =>
    (fun (offs : List Off) (sds : List Sd) => andB (levC P l tab sa offs sds L)
        ((fun (TV : List Var) (Es : List EW) (ks : List Nat) =>
            (fun xs : List Nat => runP W Q pos l (Nat.mul (Nat.mul 6 (Nat.pow 2 (Nat.sub P.sx l.m1))) l.tt) n xs ks L)
              (mapL (fun d : Sd => ctlT W Q (sideW W K TV Es d)) sds))
          (mapL (fun cls : List (List Pr) => varOf W (wideT W cls)) T) (esWF W P G offs) (mapL (fun d : Sd => kapU sa d.A) sds)))
      (mapL (offA P.su sa) L.fs) (mapL (fillB (tabAt (Nat.add 21 P.ff)) sa) L.sd)) (conN W P l L.Dc))
    P.con (conW P (lenL (flatL G.groups))) (tabAt (Nat.add 20 P.ff)) (Cs.s (csU (Nat.add 1048576 L.a))) (Nat.mul P.c P.nc)

/-- **What a theorem evaluates: some panels with the same `a`, `g`, `n`, `m`.** -/
def panOKP (pos : Nat → Nat → Bool) (P : Par) (l : LP) (G : Glob) (T : Circ) (ps : List S04.Pan) : Bool :=
  (fun L : Lvl => andB (lnkOK P.con.st ps L) (levOKP pos P l G T L)) (lvlOf P.con.st 324 ps)

/- ### 3. It is right -/

/-- **What is asked of the test of a pack.** -/
def PosOK (pos : ℕ → ℕ → Bool) (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (θ : ℕ) : Prop :=
  ∀ (Z a : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), ZHolds P l groups Z z → pos Z a = true → ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ

open LPack LInt

variable {P : Par} {l : LP} {groups : List (List PairCert.Wave)} {L : Lvl} {td : Dig} {ed : Dig} {xs : List ℕ}

/-- S02's `testA` for any test `pos`. -/
theorem testP (hK : CutStmt) {pos : ℕ → ℕ → Bool} (hP : PosOK pos P l groups (thMax P l L.Dc)) (hG : P.Good) (hgr : GrpOK groups) (hR : PackRoom P l L.Dc)
    (hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV → RecP P l groups L.Dc (sdV P td ed L) (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs r) r) {d : Nd}
    (h : ndP (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) pos l (muN P l) P.n (Nat.add (Nat.mul L.Dc L.m) l.er)
      (mapL (kapR l.e1 (kapsOf P L)) L.rP) (mapL (kapR l.e1 (kapsOf P L)) L.rM) (mapL (kapR l.e1 (kapsOf P L)) L.rV)
      (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rP) (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rM)
      (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rV) d = true) : TestInt P l L groups td ed d := by
  obtain ⟨a, q⟩ := and_iff.1 h
  obtain ⟨a1, a⟩ := and_iff.1 a
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, a4⟩ := and_iff.1 a
  replace a1 := Nat.le_of_ble_eq_true a1
  replace a2 := Nat.le_of_ble_eq_true a2
  replace a3 := Nat.le_of_ble_eq_true a3
  replace a4 := Nat.le_of_ble_eq_true a4
  have x1 : d.x < L.rP.length := nth_lt (Nat.pos_iff_ne_zero.1 a2)
  have x2 : d.y < L.rM.length := nth_lt (Nat.pos_iff_ne_zero.1 a3)
  have x3 : d.v < L.rV.length := nth_lt (Nat.pos_iff_ne_zero.1 a4)
  obtain ⟨q1, q2⟩ := and_iff.1 q
  rw [nth_map _ _ _ [] _ x1] at a2
  rw [nth_map _ _ _ [] _ x2] at a3
  rw [nth_map _ _ _ [] _ x3] at a4
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q1
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3, nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q2
  obtain ⟨p1, b1⟩ := hrec _ (Or.inl (getD_mem [] x1))
  obtain ⟨p2, b2⟩ := hrec _ (Or.inr (Or.inl (getD_mem [] x2)))
  obtain ⟨p3, b3⟩ := hrec _ (Or.inr (Or.inr (getD_mem [] x3)))
  obtain ⟨r1, -⟩ := bR_le hR
  have F1 : (0 : ℤ) < 2 ^ P.F := by positivity
  have p4 := (p1.add p2).add (rotz hG p3 (fun D hD => by have := abs_le.1 (b3 D hD); constructor <;> linarith) a1)
  rw [trn_wd hG.n_pos] at p4
  have e : ∀ D, wd groups P.n (fun im p i j => tsV P.n (sdV P td ed L im p i) L d j) D = wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j) D +
      wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j) D +
      wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) ((j + d.s) % P.n)) D := fun _ => rfl
  obtain ⟨z, hz, hc⟩ := cutZ (c := 3) (X := fun im p i j => tsV P.n (sdV P td ed L im p i) L d j) hK hG hgr.len hR (Or.inr ⟨rfl, rfl⟩)
    (p4.congr fun D _ => by rw [e]; push_cast; ring)
    (fun D hD => by
      have c1 := abs_le.1 (b1 D hD)
      have c2 := abs_le.1 (b2 D hD)
      have c3 : |trn P.n d.s (wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) j)) D| ≤ ((bR P l L.Dc : ℕ) : ℤ) := b3 _ (idx hG.n_pos hD d.s)
      rw [trn_wd hG.n_pos] at c3
      have c3 := abs_le.1 c3
      rw [e, abs_le]
      push_cast
      constructor <;> linarith) q1
  have M0 : (0 : ℤ) < 2 ^ l.m1 := by positivity
  exact ⟨x1, x2, x3, a1, a2, a3, a4, _, z, aOf_ge (muN P l) _, fun p hp i hi j hj im => (hc p hp i hi j hj im).trans (by linarith), hP _ _ z hz q2⟩

/-- **The integers of a level**, S02's `intStmt` for any test `pos`. -/
theorem intP (hS : SideStmt) (hC : CtlStmt) (hR : RecStmt) (hK : CutStmt) {G : Glob} {circ : Circ} {pos : ℕ → ℕ → Bool} (hP : PosOK pos P l G.groups (thMax P l L.Dc)) (hG : P.Good)
    (hgr : GrpOK G.groups) (hRo : PackRoom P l L.Dc) (hCi : CircHolds P G.groups circ td) (hCb : CircBd P G.groups td)
    (hE : ∀ e < L.fs.length, ETabHolds P G.groups ((esL P G (offsOf P L)).getD e []) (ed e) ∧ EBd P G.groups (ed e)) (h : levOKP pos P l G circ L = true) :
    levS P l L = true ∧ ∀ e ∈ L.pe, ∀ d ∈ e.nds, TestInt P l L G.groups td ed d := by
  have ek : lenL (flatL G.groups) = kwOf G.groups := (slotStmt G.groups).2.2
  have es : esW (conW P (kwOf G.groups)) P.con G (offsOf P L) = ewsOf P G.groups (esL P G (offsOf P L)) := by
    unfold esW ewsOf esL
    rw [mapL_eq, mapL_eq, mapL_eq, List.map_map]
    rfl
  unfold levOKP at h
  rw [ek] at h
  obtain ⟨h1, h2⟩ := and_iff.1 h
  have h1 : levS P l L = true := h1
  refine ⟨h1, fun e he d hd => ?_⟩
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = mapL (fun d : Sd => ctlT (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc)
      (sideW (conW P (kwOf G.groups)) P.con (tvOf P G.groups circ) (esWF (conW P (kwOf G.groups)) P G (offsOf P L)) d)) (sdsOf P L) := ⟨_, rfl⟩
  have h3 : runP (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) pos l (muN P l) P.n xs (kapsOf P L) L = true := by
    rw [hxs]
    exact h2
  rw [esWF_eq, es] at hxs
  obtain ⟨-, b⟩ := and_iff.1 h1
  obtain ⟨b1, b⟩ := and_iff.1 b
  obtain ⟨b2, b⟩ := and_iff.1 b
  obtain ⟨b3, b4⟩ := and_iff.1 b
  have hl : xs.length = lenL L.sd := by rw [hxs, len_map, PackW.lenL_eq]; unfold sdsOf; rw [len_map]
  have hsd := sides hS hC hG hgr hRo hCi hCb hE (fun s hs => fits (by rw [PackW.lenL_eq]; unfold offsOf; rw [len_map]) (all_mem b1 hs)) hxs
  have hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV →
      RecP P l G.groups L.Dc (sdV P td ed L) (recW (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) xs r) r := fun r hr => by
    refine recP hR hG hRo hsd ?_
    rw [hl]
    rcases hr with hr | hr | hr
    · exact all_mem b2 hr
    · exact all_mem b3 hr
    · exact all_mem b4 hr
  unfold runP at h3
  have h5 := all_mem h3 he
  have h6 := all_mem (l := e.nds) h5 hd
  exact testP hK hP hG hgr hRo hrec h6

/-- **Panels from the kernel's check with any right test of a pack.** Nothing else is open. -/
theorem panP {Ws : List (List WaveCoef)} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {pos : ℕ → ℕ → Bool} {ps : List S04.Pan} (hT : TabL Ws P G circ gs)
    (hL : LevRoom Ws P C D1 gs l 324) (hP : PosOK pos P l G.groups (thMax P l 324)) (h : panOKP pos P l G circ ps = true) : ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := by
  intro p hp hn
  obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (lnkOK P.con.st ps (lvlOf P.con.st 324 ps)) (levOKP pos P l G circ (lvlOf P.con.st 324 ps)) = true from h)
  have hD : (lvlOf P.con.st 324 ps).Dc = 324 := lvl_Dc _ _ _
  generalize lvlOf P.con.st 324 ps = L at h1 h2 hD
  have hL' : LevRoom Ws P C D1 gs l L.Dc := hD.symm ▸ hL
  have hP' : PosOK pos P l G.groups (thMax P l L.Dc) := hD.symm ▸ hP
  have hS : levS P l L = true := (andB_iff.1 (show andB (levS P l L) _ = true from h2)).1
  obtain ⟨ed, e1, e2⟩ := eStmt Ws P G circ gs l L hT hS
  obtain ⟨td, t1, t2, t3⟩ := hT.tab
  have g : G.groups = wavesOf Ws := hT.groups
  obtain ⟨-, hd⟩ := intP sideStmt ctlStmt recStmt cutStmt hP' hT.good (g ▸ hT.grp) hL'.pack t1 t2 e1 h2
  exact S18.linkStmt Ws.flatten (2 * l.H) P.n P.con.st ps L hT.good.n_pos ((Nat.mul_comm P.n P.st).trans hT.good.st_eq) h1
    (fun e he d hd' x y hx hy t => S18.realStmt Ws P C D1 gs l L td ed hT.good hT.waves t3 (g ▸ t2) hT.gsum hT.gs_mem.1 hT.gs_mem.2 hT.EE_le hL' hS (g ▸ e2) d
      (g ▸ hd e he d hd') x y hx hy t) p hp hn

/-- S02's own test is right in this sense. -/
theorem posOK_ok {Ws : List (List WaveCoef)} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} (hT : TabL Ws P G circ gs) (hL : LevRoom Ws P C D1 gs l 324) :
    PosOK (fun Z a => posOK (cT P l (kwOf G.groups) 0) (dT P l G.groups 0 (Nat.sub (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.succ (thMax P l 324)))) Z a) P l G.groups (thMax P l 324) :=
  fun Z a z hz h => posStmt xStmt P G.groups l Z a (thMax P l 324) z hT.good (hT.groups.symm ▸ hT.grp) hL.trans hL.θ_le hz h

end E99Hoop.Slim.W5
