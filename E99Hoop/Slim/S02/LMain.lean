module

public import E99Hoop.Slim.S02.LevS
public import E99Hoop.Cert.XCorner
public import E99Hoop.Cert.RealsArc

@[expose] public section

/-!
# The level function is right: the pieces joined

`core_of`: from the integers of a level (`IntStmt`), the tables of `E` (`EStmt`) and the step to the real numbers (`RealStmt`) to `CoreStmt`; `pan_of`: with the links (`LinkStmt`)
to `PanStmt2`: `panOK … = true` gives `Pan.Holds` for every panel of the list.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound

theorem core_of (hI : IntStmt) (hE : EStmt) (hR : RealStmt) : CoreStmt := by
  intro Ws P G circ C D1 gs l L hT hL h
  have hS : levS P l L = true := (andB_iff.1 (show andB (levS P l L) _ = true from h)).1
  obtain ⟨ed, e1, e2⟩ := hE Ws P G circ gs l L hT hS
  obtain ⟨td, t1, t2, t3⟩ := hT.tab
  have g : G.groups = wavesOf Ws := hT.groups
  obtain ⟨-, hd⟩ := hI P G circ l L td ed hT.good (g ▸ hT.grp) hL.pack hL.trans hL.tab hL.θ_le t1 t2 e1 h
  intro e he d hd' x y hx hy t
  exact hR Ws P C D1 gs l L td ed hT.good hT.waves t3 (g ▸ t2) hT.gsum hT.gs_mem.1 hT.gs_mem.2 hT.EE_le hL hS (g ▸ e2) d (g ▸ hd e he d hd') x y hx hy t

theorem pan_of (hC : CoreStmt) (hL : LinkStmt) (hD : ∀ (st Dc : ℕ) (ps : List S04.Pan), (lvlOf st Dc ps).Dc = Dc) : PanStmt2 := by
  intro Ws P G circ C D1 gs l ps hT hR h p hp hn
  obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (lnkOK P.con.st ps (lvlOf P.con.st 324 ps)) (levOK P l G circ (lvlOf P.con.st 324 ps)) = true from h)
  have hR' : LevRoom Ws P C D1 gs l (lvlOf P.con.st 324 ps).Dc := (hD P.con.st 324 ps).symm ▸ hR
  exact hL Ws.flatten (2 * l.H) P.n P.con.st ps _ hT.good.n_pos ((Nat.mul_comm P.n P.st).trans hT.good.st_eq) h1 (hC Ws P G circ C D1 gs l _ hT hR' h2) p hp hn

end E99Hoop.Slim.S02.Lev
