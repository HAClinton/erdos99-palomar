module

public import E99Hoop.Slim.S08.LevGen

@[expose] public section

/-!
# Chunks of every kind to one certificate

A chunk of levels counts only through the claims of its records (`ClaimsOK`). So chunks on 24 and on 32 positions a side, and chunks whose errors are bounded in another way (the
levels near the tips), stand in one list, in any order.

* `ChunkG.claims`, `ChunkOK.claims`: the common chunks; `ClaimsOK.of_forall`: chunks of any other kind, from the claim of each record;
* `CertJ`: what is known of a table; `CertJ.sorted`: its certificate; `existsWave_of_joined`: two of them give `ExistsWave 0.198`.
-/

set_option autoImplicit false

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04

noncomputable section

variable {T : List IntWave} {K : LConst} {C C₁ : StepConst} {cn : KConst}

/-- The records of all panels of a chunk are true for the table `T`. -/
def ClaimsOK (T : List IntWave) (c : List (List PanE)) : Prop := ∀ e ∈ c.flatten, e.toRec.Claim (tablePhi (T.map IntWave.toCoef))

/-- The records of all chunks, in their order. -/
def recsJ (L : List (List (List PanE))) : List Rec := L.flatten.flatten.map PanE.toRec

/-- A chunk of any kind, from the claim of each of its records. -/
theorem ClaimsOK.of_forall {c : List (List PanE)} (h : ∀ lev ∈ c, ∀ e ∈ lev, e.toRec.Claim (tablePhi (T.map IntWave.toCoef))) : ClaimsOK T c := fun e he => by
  obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
  exact h lev hl e he

/-- A common chunk (errors by `errsB`), on any grid of positions. -/
theorem ChunkG.claims {s : List ℤ} {N : ℕ} (g : GridOK (T.map IntWave.toCoef) s N C₁ cn) {c : List (List PanE)} (h : ChunkG s N T cn c) : ClaimsOK T c := fun e he =>
  g.claims (l := c.flatten) (fun x hx => by
    obtain ⟨lev, hl, hx⟩ := List.mem_flatten.1 hx
    exact (h.holds lev hl).of_map x hx) h.errs _ (List.mem_map.2 ⟨e, he, rfl⟩)

/-- The same for `ChunkOK` (24 positions a side). -/
theorem ChunkOK.claims (g : GridOK (T.map IntWave.toCoef) s24 24 C₁ cn) {c : List (List PanE)} (h : ChunkOK T cn c) : ClaimsOK T c := ChunkG.claims g h.toG

/-- **All that is known of a table**: chunks of any kind in the list `L`, the covering `Tr`, the width `w` at the tip. -/
structure CertJ (T : List IntWave) (K : LConst) (L : List (List (List PanE))) (w : ℕ) (Tr : LvT) (R : List Rec) : Prop where
  chunks : ∀ c ∈ L, ClaimsOK T c
  recs : R = recsJ L
  tip : tipRB K w R = true
  cov : covB K w R Tr 0 1048576 0 1572864 0 1572864 = true

/-- **The certificate of a table.** -/
theorem CertJ.sorted (hK : K.Is C) (hC : StepBounds (T.map IntWave.toCoef) C) (hG : Good C) (hs : ClaimSymm (tablePhi (T.map IntWave.toCoef)))
    (hd : ∀ w ∈ T.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3) {L : List (List (List PanE))} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertJ T K L w Tr R) :
    SortedCert (tablePhi (T.map IntWave.toCoef)) := by
  refine sortedCert_of_records hK hC hG (fun w hw => ⟨(hd w hw).1.trans (by norm_num), (hd w hw).2.trans (by norm_num)⟩) hs (R := R) ?_ c.tip c.cov
  intro r hr
  rw [c.recs] at hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
  obtain ⟨d, hd, hl⟩ := List.mem_flatten.1 hl
  exact c.chunks d hd e (List.mem_flatten.2 ⟨lev, hl, he⟩)

/-- Table R of the floor .198. -/
theorem CertJ.sorted_R {L : List (List (List PanE))} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertJ W15b198.tableR lR15 L w Tr R) : SortedCert W15b198.phiR :=
  c.sorted lR15_is stepBounds_R15 good_R15 claimSymm_R15 grid24_R.deg

/-- Table A of the floor .198. -/
theorem CertJ.sorted_A {L : List (List (List PanE))} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertJ W15b198.tableA lA15 L w Tr R) : SortedCert W15b198.phiA :=
  c.sorted lA15_is stepBounds_A15 good_A15 claimSymm_A15 grid24_A.deg

/-- **The end**: the certificates of the two tables, from chunks of every kind, give `ExistsWave 0.198`. -/
theorem existsWave_of_joined {L : List (List (List PanE))} {w : ℕ} {Tr : LvT} {R : List Rec} (cR : CertJ W15b198.tableR lR15 L w Tr R)
    {L' : List (List (List PanE))} {w' : ℕ} {Tr' : LvT} {R' : List Rec} (cA : CertJ W15b198.tableA lA15 L' w' Tr' R') : ExistsWave 0.198 :=
  W15b198.existsWave_of_sortedCert cR.sorted_R cA.sorted_A

end

end E99Hoop.Slim.S04
