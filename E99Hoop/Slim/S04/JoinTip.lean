module

public import E99Hoop.Slim.S04.Join
public import E99Hoop.Slim.S04.Tip5Num
public import E99Hoop.Slim.S04.Tip5Pan

@[expose] public section

/-!
# Chunks of levels near a tip

`errsTB`: the errors of a chunk with the turn error of a tip (`panErrTB`); `ChunkT.claims`: such a chunk gives `ClaimsOK`, as the common ones do (`ChunkG.claims`). The bound of
the turn error for the table, `TipK.Ok`, is a hypothesis.
-/

set_option autoImplicit false

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04

noncomputable section

/-- The errors of all panels of a list, near a tip. -/
def errsTB (cn : KConst) (K : Tip5.TipK) (l : List PanE) : Bool :=
  @List.rec PanE (fun _ => Bool) true (fun e _ ih => andB (Tip5.panErrTB cn K e.p e.n1 e.n3 e.m') ih) l

theorem errsTB_ok {cn : KConst} {K : Tip5.TipK} {l : List PanE} (h : errsTB cn K l = true) : ∀ e ∈ l, Tip5.panErrTB cn K e.p e.n1 e.n3 e.m' = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' : andB (Tip5.panErrTB cn K a.p a.n1 a.n3 a.m') (errsTB cn K l) = true := h
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact ih h2 e he

/-- **What a file of data near a tip proves**, on the grid of positions `s`, `N`. -/
structure ChunkT (s : List ℤ) (N : ℕ) (T : List IntWave) (cn : KConst) (K : Tip5.TipK) (c : List (List PanE)) : Prop where
  holds : ∀ lev ∈ c, HoldL s N T (lev.map PanE.p)
  errs : errsTB cn K c.flatten = true

/-- The records of a chunk near a tip are true. -/
theorem ChunkT.claims {T : List IntWave} {C₁ : StepConst} {cn : KConst} {s : List ℤ} {N : ℕ} (g : GridOK (T.map IntWave.toCoef) s N C₁ cn) {K : Tip5.TipK}
    (hK : K.Ok ((T.map IntWave.toCoef).map (chg s))) {c : List (List PanE)} (h : ChunkT s N T cn K c) : ClaimsOK T c := fun e he => by
  obtain ⟨lev, hl, hx⟩ := List.mem_flatten.1 he
  exact Tip5.panStmtT S18.sideFour_holds posStmt S18.rule_zero S18.rule_one S18.rule_two g.len g.pos g.deg g.norm g.four hK e.p e.m' ((h.holds lev hl).of_map e hx)
    (Tip5.panErrTB_ok g.is (errsTB_ok h.errs e he))

end

end E99Hoop.Slim.S04
