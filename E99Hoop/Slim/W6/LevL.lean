module

public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W6.CovLR
public import E99Hoop.Slim.W6.CovLA
public import E99Hoop.Slim.S02.End198B
public import E99Hoop.Slim.S04.JoinRay
public import E99Hoop.Slim.S04.JoinTip
public import E99Hoop.Slim.S04.Tip5Ok
public import E99Hoop.Slim.S04.RecsB
public import E99Hoop.Slim.S04.Dat.R000D
public import E99Hoop.Slim.S04.Dat.R001D
public import E99Hoop.Slim.S04.Dat.R002D
public import E99Hoop.Slim.S04.Dat.R003D
public import E99Hoop.Slim.S04.Dat.R004D
public import E99Hoop.Slim.S04.Dat.R005D
public import E99Hoop.Slim.S04.Dat.R006D
public import E99Hoop.Slim.S04.Dat.R007D
public import E99Hoop.Slim.S04.Dat.R008D
public import E99Hoop.Slim.S04.Dat.R009D
public import E99Hoop.Slim.S04.Dat.R010D
public import E99Hoop.Slim.S04.Dat.R011D
public import E99Hoop.Slim.S04.Dat.R012D
public import E99Hoop.Slim.S04.Dat.R013D
public import E99Hoop.Slim.S04.Dat.R014D
public import E99Hoop.Slim.S04.Dat.R015D
public import E99Hoop.Slim.S04.Dat.B2D
public import E99Hoop.Slim.S04.Dat.B3D
public import E99Hoop.Slim.S04.Dat.B5D
public import E99Hoop.Slim.S04.Dat.B7D
public import E99Hoop.Slim.S04.Dat.B8D
public import E99Hoop.Slim.S04.Dat.A000D
public import E99Hoop.Slim.S04.Dat.A001D
public import E99Hoop.Slim.S04.Dat.A002D
public import E99Hoop.Slim.S04.Dat.A003D
public import E99Hoop.Slim.S04.Dat.A004D
public import E99Hoop.Slim.S04.Dat.A005D
public import E99Hoop.Slim.S04.Dat.A006D
public import E99Hoop.Slim.S04.Dat.B4D
public import E99Hoop.Slim.S04.Dat.B6D

@[expose] public section

/-!
# Erdős 99 from the truth of the levels that are still needed

Written by a script; don't edit by hand. The corners at the zero shape and at the unit triangle are proved by rays (`Slim/W3/`), so 165 of the 2496 panels of both tables are left out.
The levels under `low` have margins lowered by `cutM`, so that a test function that rounds more coarsely serves them.
`LR`, `LA`: the chunks with only the levels that a covering or a ray uses. `erdos_99_of_levelsL`: the only hypotheses are that those levels hold.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

/-- Table R: the chunks, trimmed. -/
def LR : List (List (List PanE)) := [
  low (R000), low (R001), low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]), pick R002 [4], low (R003), low (R004), low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]), pick R005 [10], low (R006), low (R007), low (R008), low (R009),
  low (pick R010 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), pick R011 [10, 11], low (R012), low (R013), low (R014), low (R015), low (R016), low (R017), low (R018), low (R019), low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14]),
  pick R020 [6], low (R021), low (R022), low (R023), low (R024), low (R025), low (R026), low (R027), low (R028), low (pick R029 [0, 1]), pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], R030,
  low (R031), low (pick R032 [4, 5, 6, 7, 8, 9, 11, 12, 13, 14]), pick R032 [0, 1, 2, 3], low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13]), pick R033 [11], low (pick R034 [0, 1, 3, 5, 6, 7]), low (R035), low (R036), low (R037), low (pick R038 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12]), pick R038 [5, 10], low (R039),
  low (pick R040 [0, 2, 3, 4, 6, 7, 9, 10]), pick R040 [1, 5, 8, 11], low (pick R041 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]), pick R041 [6], low (R042), low (R043), low (pick R044 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]), low (R045), low (R047), low (R048), low (R049), low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13]),
  pick R050 [6, 7], low (R051), low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]), pick R052 [5], low (R053), low (R054), low (pick R055 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), low (R056), low (R057), low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14]), low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), low (R060),
  low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14]), pick R061 [1, 9, 10], low (R062), R065, R066, R067, pick R068 [0, 1, 2, 3, 4], pick R069 [5, 6, 7], pick R071 [0, 1, 2, 7, 8], R072, R073, pick R076 [0, 1],
  pick R077 [1, 2], pick R078 [0], pick R079 [0], pick R080 [7], pick R081 [2], pick R082 [5], pick R083 [0, 3], low (R084), R085, low (R086), low (pick R087 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14]), pick R087 [7, 8, 9]]

/-- Table A: the chunks, trimmed; `true`: on 32 positions a side. -/
def LA : List (List (List PanE) × Bool) := [
  (low (A000), false), (low (A001), false), (low (A002), false), (low (A003), false), (low (A004), false), (low (A005), false), (low (A006), false), (low (A007), false), (low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13]), false), (pick A008 [11, 12], false), (low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (low (pick A010 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), false),
  (pick A010 [1, 2], false), (low (A011), false), (low (A012), false), (low (A013), false), (low (A014), false), (low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]), false), (pick A015 [6], false), (low (A016), false), (low (pick A017 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13]), false), (pick A017 [14], false), (low (A018), false), (A019, false),
  (low (A020), false), (low (A021), false), (A022, true), (A023, true), (A024, false), (pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13], true), (A026, true), (A027, true), (A028, true), (A029, true), (low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), false), (pick A030 [12, 13, 14], false),
  (low (A031), false), (low (pick A032 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (low (A033), false), (low (A034), false), (low (A035), false), (low (A036), false), (low (pick A037 [1, 2, 3, 4]), false), (A038, true), (low (A039), false), (low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), false), (pick A040 [0], false), (low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13]), false),
  (pick A041 [11, 12], false), (low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]), false), (pick A042 [12], false), (A043, true), (A044, true), (low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13]), false), (pick A045 [10], false), (A046, true), (A047, true), (low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14]), false), (pick A048 [5, 6], false), (A049, true),
  (low (A050), false), (A051, true), (pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], true), (low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), false), (low (A054), false), (A055, true), (A056, true), (A057, true), (A058, true), (low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (pick A059 [3], false), (low (A060), false),
  (low (A061), false), (A062, true), (low (pick A063 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (pick A063 [1], false), (low (A064), false), (A065, true), (A066, true), (pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14], true), (low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14]), false), (low (A069), false), (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], true), (low (A071), false),
  (pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], true), (low (A073), false), (A074, true), (A075, true), (A076, false), (low (pick A077 [0]), false), (pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], false), (low (pick A078 [11]), false), (pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], false), (low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14]), false), (low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), false), (pick A080 [13, 14], false),
  (low (pick A081 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (low (A082), false), (low (A083), false), (low (A084), false), (low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (low (A086), false), (low (A087), false), (low (A088), false), (low (A089), false), (A090, true), (low (A091), false), (A092, true),
  (low (pick A093 [1, 2, 3, 4, 5]), false), (A094, true), (A095, true), (pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8], true), (low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]), false), (pick A097 [6], false), (low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), false), (A099, true), (A100, true), (A101, true), (low (A102), false), (low (pick A103 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]), false),
  (pick A103 [4], false), (low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]), false), (low (A105), false), (low (pick A106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), false), (A107, true), (pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9], true), (A109, true), (A110, true), (A112, true), (pick A113 [2, 3, 4, 5, 6, 7, 8], true), (A116, true), (A117, true),
  (pick A118 [4], true), (A119, true), (A120, true), (pick A121 [0, 1, 2], true), (A122, true), (A123, true), (A124, true), (A125, true), (A126, true), (A127, true), (A129, true), (pick A130 [0, 3], true),
  (pick A131 [0, 1], true), (pick A132 [2], true), (A133, true), (pick A134 [0], true), (pick A135 [2], true), (pick A136 [3], true), (pick A138 [2], true), (pick A139 [0], true), (A141, true), (pick A142 [0, 2], true), (pick A144 [3], true), (A145, true)]

/-- The levels of a chunk hold, on 32 (`true`) or 24 positions a side. -/
def LevU (T : List IntWave) (b : Bool) (c : List (List PanE)) : Prop :=
  if b = true then ∀ lev ∈ c, HoldL s32 32 T (lev.map PanE.p) else ∀ lev ∈ c, HoldL s24 24 T (lev.map PanE.p)

/-- The errors of a chunk: the common ones, or those near one of the two tips. -/
noncomputable def errsU (cn : KConst) (K₁ K₂ : Tip5.TipK) (c : List (List PanE)) : Bool :=
  errsB cn c.flatten || (errsTB cn K₁ c.flatten || errsTB cn K₂ c.flatten)

theorem errsU_iff {cn : KConst} {K₁ K₂ : Tip5.TipK} {c : List (List PanE)} (h : errsU cn K₁ K₂ c = true) :
    errsB cn c.flatten = true ∨ errsTB cn K₁ c.flatten = true ∨ errsTB cn K₂ c.flatten = true := by
  unfold errsU at h
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · exact Or.inl h
  · exact Or.inr ((Bool.or_eq_true _ _).mp h)

theorem errs_R : LR.all (errsU kR15N24 Tip5.kRunit Tip5.kRzero) = true := by decide +kernel

/-- The errors of a chunk of table A, by its mark. -/
noncomputable def errsM (x : List (List PanE) × Bool) : Bool :=
  match x.2 with
  | false => errsB kA15N24 x.1.flatten
  | true => errsU kA15N32 Tip5.kAunit Tip5.kAzero x.1

theorem errs_A : LA.all errsM = true := by decide +kernel

theorem recs_R : CovLR.recs = recsJ LR := recsJ_of (by decide +kernel)

theorem recs_A : CovLA.recs = recsJ (LA.map Prod.fst) := recsJ_of (by decide +kernel)

/-- The certificate of table R from its levels. -/
theorem sortedR (h : ∀ c ∈ LR, LevU W15b198.tableR false c) : SortedCert W15b198.phiR := by
  refine CovLR.sorted ?_
  rw [recs_R]
  refine claims_recsJ fun c hc => ?_
  have hl : ∀ lev ∈ c, HoldL s24 24 W15b198.tableR (lev.map PanE.p) := by simpa [LevU] using h c hc
  rcases errsU_iff (List.all_eq_true.mp errs_R c hc) with e | e | e
  · exact ChunkOK.claims grid24_R ⟨hl, e⟩
  · exact ChunkT.claims grid24_R Tip5.tipRunit ⟨hl, e⟩
  · exact ChunkT.claims grid24_R Tip5.tipRzero ⟨hl, e⟩

/-- The certificate of table A from its levels. -/
theorem sortedA (h : ∀ x ∈ LA, LevU W15b198.tableA x.2 x.1) : SortedCert W15b198.phiA := by
  refine CovLA.sorted ?_
  rw [recs_A]
  refine claims_recsJ fun c hc => ?_
  obtain ⟨⟨c', b⟩, hx, rfl⟩ := List.mem_map.mp hc
  have e := List.all_eq_true.mp errs_A _ hx
  have hl := h _ hx
  cases b with
  | false =>
    have hl' : ∀ lev ∈ c', HoldL s24 24 W15b198.tableA (lev.map PanE.p) := by simpa [LevU] using hl
    exact ChunkOK.claims grid24_A ⟨hl', e⟩
  | true =>
    have hl' : ∀ lev ∈ c', HoldL s32 32 W15b198.tableA (lev.map PanE.p) := by simpa [LevU] using hl
    rcases errsU_iff e with e | e | e
    · exact ChunkG.claims grid32_A ⟨hl', e⟩
    · exact ChunkT.claims grid32_A Tip5.tipAunit ⟨hl', e⟩
    · exact ChunkT.claims grid32_A Tip5.tipAzero ⟨hl', e⟩

/-- **`Erdos99.erdos_99` from the truth of the levels that are still needed.** -/
theorem erdos_99_of_levelsL (hR : ∀ c ∈ LR, LevU W15b198.tableR false c) (hA : ∀ x ∈ LA, LevU W15b198.tableA x.2 x.1) : Erdos99.Statement :=
  Slim.S02.End198.erdos_99_of_certs198 (sortedR hR) (sortedA hA)

end E99Hoop.Slim.W6.L

