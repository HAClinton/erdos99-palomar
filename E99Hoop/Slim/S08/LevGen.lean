module

public import E99Hoop.Slim.S08.LevEnd
public import E99Hoop.Slim.S02.LAll

@[expose] public section

/-!
# The end of the level design for any table

* `holdL_pan`: a kernel theorem `panOK … = true` gives its panels, whatever the layout is, with the layout's `TabL` and `LevRoom`; nothing else is open (`S02.Lev.panStmt2`);
  `holdL_of`: the same from the conclusion of any other kernel function;
* `CertK.sorted`, `CertC.sorted`: the certificate of any table;
* `ChunkG`, `CertM`: the data in chunks on both grids of positions (24 and 32 a side);
* `existsWave_of_mixed`: `ExistsWave 0.198` with Table A on both grids.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05

namespace E99Hoop.Slim.S08.LevEnd

noncomputable section

variable {T : List IntWave} {K : LConst} {C C₁ C₂ : StepConst} {cn₁ cn₂ : KConst}

/-- **From any kernel theorem to its panels**: `h` is what the theorem of the kernel function gives for the groups of the table, on `N × N` positions and `n` turns. -/
theorem holdL_of {s : List ℤ} (hp : GroupPerm T) {N n : ℕ} {ps : List Pan} (h : ∀ p ∈ ps, p.n = n → p.Holds (S02.Kn.groupsC s T).flatten N) (hn : ∀ p ∈ ps, p.n = n) :
    HoldL s N T ps := fun p hq => holds_groups s hp p N (h p hq (hn p hq))

/-- **`holdL_of_panOK` with nothing open**: any layout, any grid of positions, `TabL` and `LevRoom` of the layout. -/
theorem holdL_pan {s : List ℤ} (hp : GroupPerm T) {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : S02.Lev.LP}
    (hT : S02.Lev.TabL (S02.Kn.groupsC s T) P G circ gs) (hR : S02.Lev.LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) {N : ℕ} (hN : 2 * l.H = N) {ps : List Pan}
    (hn : ∀ p ∈ ps, p.n = P.n) (h : S02.Lev.panOK P l G circ ps = true) : HoldL s N T ps := holdL_of_panOK S02.Lev.panStmt2 hp hT hR hN hn h

/-- **The certificate of a table from the kernel's checks.** -/
theorem CertK.sorted (hK : K.Is C) (hC : StepBounds (T.map IntWave.toCoef) C) (hG : Good C) (hs : ClaimSymm (tablePhi (T.map IntWave.toCoef)))
    (g₁ : GridOK (T.map IntWave.toCoef) s24 24 C₁ cn₁) (g₂ : GridOK (T.map IntWave.toCoef) s32 32 C₂ cn₂) {l₁ l₂ sw₁ sw₂ : List PanE} {w : ℕ} {Tr : LvT} {R : List Rec}
    (c : CertK T K cn₁ cn₂ l₁ l₂ sw₁ sw₂ w Tr R) : SortedCert (tablePhi (T.map IntWave.toCoef)) :=
  sortedCert_of_panels hK hC hG hs g₁ g₂ c.h₁.of_map c.h₂.of_map c.hw₁.of_map c.hw₂.of_map c.e₁ c.e₂ c.f₁ c.f₂ c.recs c.tip c.cov

/-- The same with 24 positions a side only. -/
theorem CertC.sorted (hK : K.Is C) (hC : StepBounds (T.map IntWave.toCoef) C) (hG : Good C) (hs : ClaimSymm (tablePhi (T.map IntWave.toCoef)))
    (g : GridOK (T.map IntWave.toCoef) s24 24 C₁ cn₁) {L : List (List (List PanE))} {M : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertC T K cn₁ L M w Tr R) :
    SortedCert (tablePhi (T.map IntWave.toCoef)) := by
  have k := c.toK cn₁
  exact sortedCert_of_panels (l₂ := []) (sw₂ := []) hK hC hG hs g g k.h₁.of_map (fun _ h => absurd h List.not_mem_nil) k.hw₁.of_map (fun _ h => absurd h List.not_mem_nil)
    k.e₁ rfl k.f₁ rfl k.recs k.tip k.cov

/- ### Both grids of positions, in chunks -/

/-- What a file of data proves, on the grid of positions `s`, `N`; `ChunkOK` for 24 positions a side. -/
structure ChunkG (s : List ℤ) (N : ℕ) (T : List IntWave) (cn : KConst) (c : List (List PanE)) : Prop where
  holds : ∀ lev ∈ c, HoldL s N T (lev.map PanE.p)
  errs : errsB cn c.flatten = true

theorem ChunkOK.toG {cn : KConst} {c : List (List PanE)} (h : ChunkOK T cn c) : ChunkG s24 24 T cn c := ⟨h.holds, h.errs⟩

/-- **A chunk with one layout**, from the kernel theorem of each of its levels. -/
theorem ChunkG.of {s : List ℤ} (hp : GroupPerm T) {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : S02.Lev.LP}
    (hT : S02.Lev.TabL (S02.Kn.groupsC s T) P G circ gs) (hR : S02.Lev.LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) {N : ℕ} (hN : 2 * l.H = N) {cn : KConst} {c : List (List PanE)}
    (h : ∀ lev ∈ c, S02.Lev.panOK P l G circ (lev.map PanE.p) = true) (hn : ∀ lev ∈ c, ∀ e ∈ lev, e.p.n = P.n) (he : errsB cn c.flatten = true) : ChunkG s N T cn c :=
  ⟨fun lev hl => holdL_pan hp hT hR hN (fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact hn lev hl e h1) (h lev hl), he⟩

theorem ChunkG.toOK {cn : KConst} {c : List (List PanE)} (h : ChunkG s24 24 T cn c) : ChunkOK T cn c := ⟨h.holds, h.errs⟩

/-- One level more, for `ChunkG.holds`. -/
theorem levsG_cons {s : List ℤ} {N : ℕ} {lev : List PanE} {c : List (List PanE)} (h : HoldL s N T (lev.map PanE.p)) (hc : ∀ x ∈ c, HoldL s N T (x.map PanE.p)) :
    ∀ x ∈ lev :: c, HoldL s N T (x.map PanE.p) := List.forall_mem_cons.2 ⟨h, hc⟩
theorem levsG_nil {s : List ℤ} {N : ℕ} : ∀ x ∈ ([] : List (List PanE)), HoldL s N T (x.map PanE.p) := fun _ h => absurd h List.not_mem_nil

theorem chunks_all {s : List ℤ} {N : ℕ} {cn : KConst} {L : List (List (List PanE))} (h : ∀ c ∈ L, ChunkG s N T cn c) :
    ∀ e ∈ L.flatten.flatten, e.p.Holds ((T.map IntWave.toCoef).map (chg s)) N ∧ panErrB cn e.p e.n1 e.n3 e.m' = true := fun e he => by
  obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
  obtain ⟨c, hc, hl⟩ := List.mem_flatten.1 hl
  exact ⟨((h c hc).holds lev hl).of_map e he, errsB_ok (h c hc).errs e (List.mem_flatten.2 ⟨lev, hl, he⟩)⟩

/-- A list of panels with all that is known of each. -/
theorem split_all {s : List ℤ} {N : ℕ} {cn : KConst} {l : List PanE} (h : ∀ e ∈ l, e.p.Holds ((T.map IntWave.toCoef).map (chg s)) N ∧ panErrB cn e.p e.n1 e.n3 e.m' = true) :
    HoldL s N T (l.map PanE.p) ∧ errsB cn l = true := by
  refine ⟨fun p hp => ?_, errsB_of l fun e he => (h e he).2⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  exact (h e he).1

/-- The records of the chunks `L₁` (24 positions a side) and `L₂` (32), then those of the panels marked in `M₁`, `M₂` with `b₁` and `b₂` exchanged. -/
def recsM (L₁ L₂ : List (List (List PanE))) (M₁ M₂ : List Bool) : List Rec :=
  L₁.flatten.flatten.map PanE.toRec ++ (L₂.flatten.flatten.map PanE.toRec ++
    ((pick M₁ L₁.flatten.flatten).map PanE.toRec ++ (pick M₂ L₂.flatten.flatten).map PanE.toRec).map Rec.swap)

/-- **All that the kernel checks for a table**, in chunks, on both grids. -/
structure CertM (T : List IntWave) (K : LConst) (cn₁ cn₂ : KConst) (L₁ L₂ : List (List (List PanE))) (M₁ M₂ : List Bool) (w : ℕ) (Tr : LvT) (R : List Rec) : Prop where
  chunks₁ : ∀ c ∈ L₁, ChunkOK T cn₁ c
  chunks₂ : ∀ c ∈ L₂, ChunkG s32 32 T cn₂ c
  recs : R = recsM L₁ L₂ M₁ M₂
  tip : tipRB K w R = true
  cov : covB K w R Tr 0 1048576 0 1572864 0 1572864 = true

theorem CertM.toK {L₁ L₂ : List (List (List PanE))} {M₁ M₂ : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (h : CertM T K cn₁ cn₂ L₁ L₂ M₁ M₂ w Tr R) :
    CertK T K cn₁ cn₂ L₁.flatten.flatten L₂.flatten.flatten (pick M₁ L₁.flatten.flatten) (pick M₂ L₂.flatten.flatten) w Tr R := by
  have a₁ := chunks_all fun c hc => (h.chunks₁ c hc).toG
  have a₂ := chunks_all h.chunks₂
  obtain ⟨h₁, e₁⟩ := split_all a₁
  obtain ⟨h₂, e₂⟩ := split_all a₂
  obtain ⟨k₁, f₁⟩ := split_all fun e he => a₁ e (pick_mem M₁ _ e he)
  obtain ⟨k₂, f₂⟩ := split_all fun e he => a₂ e (pick_mem M₂ _ e he)
  exact ⟨h₁, h₂, k₁, k₂, e₁, e₂, f₁, f₂, h.recs, h.tip, h.cov⟩

/-- **`ExistsWave 0.198`** with Table R on 24, Table A on 24 and 32 positions a side. -/
theorem existsWave_of_mixed {L : List (List (List PanE))} {M : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w Tr R)
    {L₁ L₂ : List (List (List PanE))} {M₁ M₂ : List Bool} {w' : ℕ} {Tr' : LvT} {R' : List Rec}
    (cA : CertM W15b198.tableA lA15 kA15N24 kA15N32 L₁ L₂ M₁ M₂ w' Tr' R') : ExistsWave 0.198 :=
  existsWave_of_certK (cR.toK _) cA.toK

end

end E99Hoop.Slim.S08.LevEnd
