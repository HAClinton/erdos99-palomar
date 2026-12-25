module

public import E99Hoop.Slim.S02.LAll

@[expose] public section

/-!
# A level in parts

The kernel keeps every result until a theorem ends, so a level with many tests on long digits needs too much memory in one evaluation. `headOK`: the links of the whole level and
the number of its parts; `partOK … c i`: the tests number `i c, …, i c + c - 1` alone; `pan_parts`: the head and all `k` parts give what `panOK` gives.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound

/-- All tests of a level. -/
def allNd (L : Lvl) : List Nd := flatL (mapL PanE.nds L.pe)

/-- `c` terms of a list from the term number `a` on, fewer at the end. -/
def subL (a c : Nat) (l : List Nd) : List Nd := mapL (fun j : Nat => nthL (Nd.mk 0 0 0 0) l (Nat.add a j)) (iota 0 (Nat.min c (Nat.sub (lenL l) a)))

/-- The level with the tests of one part only. -/
def partL (c i : Nat) (L : Lvl) : Lvl :=
  { a := L.a
    g := L.g
    fs := L.fs
    sd := L.sd
    rP := L.rP
    rM := L.rM
    rV := L.rV
    cV := L.cV
    ks := L.ks
    pe := [PanE.mk 0 0 (subL (Nat.mul i c) c (allNd L))]
    Dc := L.Dc
    m := L.m
    md := L.md }

/-- The links of a level, and `k` parts of `c` tests are all of them. -/
def headOK (st c k : Nat) (ps : List S04.Pan) : Bool :=
  (fun L : Lvl => andB (lnkOK st ps L) (andB (Nat.ble 1 c) (Nat.ble (lenL (allNd L)) (Nat.mul c k)))) (lvlOf st 324 ps)

/-- **The tests of one part.** -/
def partOK (P : Par) (l : LP) (G : Glob) (T : Circ) (c i : Nat) (ps : List S04.Pan) : Bool := levOK P l G T (partL c i (lvlOf P.con.st 324 ps))

theorem mem_part {L : Lvl} {c k : ℕ} (hc : 1 ≤ c) (hk : (allNd L).length ≤ c * k) {e : PanE} (he : e ∈ L.pe) {d : Nd} (hd : d ∈ e.nds) :
    ∃ i < k, d ∈ subL (Nat.mul i c) c (allNd L) := by
  have hm : d ∈ allNd L := by
    rw [allNd, PackW.flatL_eq, mapL_eq]
    exact List.mem_flatten.2 ⟨e.nds, List.mem_map.2 ⟨e, he, rfl⟩, hd⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
  have hq : j / c < k := Nat.div_lt_of_lt_mul (hj.trans_le hk)
  refine ⟨j / c, hq, ?_⟩
  have h1 : c * (j / c) + j % c = j := Nat.div_add_mod j c
  have h2 : j % c < c := Nat.mod_lt _ hc
  rw [subL, mapL_eq, iota_eq]
  refine List.mem_map.2 ⟨j % c, ?_, ?_⟩
  · rw [List.mem_range'_1]
    refine ⟨Nat.zero_le _, ?_⟩
    show j % c < 0 + min c ((lenL (allNd L)) - (j / c) * c)
    rw [PackW.lenL_eq, Nat.zero_add]
    have h3 : j / c * c = c * (j / c) := Nat.mul_comm _ _
    exact lt_min h2 (by omega)
  · show nthL (Nd.mk 0 0 0 0) (allNd L) (j / c * c + j % c) = _
    rw [nthL_eq, Nat.mul_comm, h1, List.getD_eq_getElem _ _ hj]

/-- **A level in parts gives what the whole level gives.** -/
theorem pan_parts {Ws : List (List WaveCoef)} {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : LP} {ps : List S04.Pan} (hT : TabL Ws P G circ gs)
    (hR : LevRoom Ws P C D1 gs l 324) {c k : ℕ} (h0 : headOK P.con.st c k ps = true) (h : ∀ i < k, partOK P l G circ c i ps = true) :
    ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := by
  intro p hp hn
  obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (lnkOK P.con.st ps (lvlOf P.con.st 324 ps)) (andB (Nat.ble 1 c) (Nat.ble (lenL (allNd (lvlOf P.con.st 324 ps))) (Nat.mul c k))) = true from h0)
  obtain ⟨h3, h4⟩ := andB_iff.1 h2
  have hc : 1 ≤ c := Nat.le_of_ble_eq_true h3
  have hk : (allNd (lvlOf P.con.st 324 ps)).length ≤ c * k := by
    have := Nat.le_of_ble_eq_true h4
    rwa [PackW.lenL_eq] at this
  refine S18.linkStmt Ws.flatten (2 * l.H) P.n P.con.st ps _ hT.good.n_pos ((Nat.mul_comm P.n P.st).trans hT.good.st_eq) h1 ?_ p hp hn
  intro e he d hd x y hx hy t
  obtain ⟨i, hi, hd'⟩ := mem_part hc hk he hd
  have hD : (partL c i (lvlOf P.con.st 324 ps)).Dc = 324 := lvl_Dc _ _ _
  have hR' : LevRoom Ws P C D1 gs l (partL c i (lvlOf P.con.st 324 ps)).Dc := hD.symm ▸ hR
  exact coreStmt Ws P G circ C D1 gs l (partL c i (lvlOf P.con.st 324 ps)) hT hR' (h i hi) _ (List.mem_singleton.2 rfl) d hd' x y hx hy t

/-- The parts one after the other. -/
theorem parts_nil {q : ℕ → Prop} : ∀ i < 0, q i := fun _ h => absurd h (Nat.not_lt_zero _)
theorem parts_snoc {q : ℕ → Prop} {k : ℕ} (h : ∀ i < k, q i) (hk : q k) : ∀ i < k + 1, q i := fun i hi =>
  (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) fun e => e ▸ hk

end E99Hoop.Slim.S02.Lev
