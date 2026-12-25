module

public import E99Hoop.Slim.S04.PanRec
public import E99Hoop.Slim.S04.PanNum
public import E99Hoop.Slim.S04.Cover
public import E99Hoop.Slim.S04.Pos
public import E99Hoop.Slim.S18.LevelAna

@[expose] public section

/-!
# From panels to the certificate of a table

`panStmt_holds`: the analysis of the level design without a hypothesis (S18's `cellLe_holds`, `sideFour_holds`, rules; `posStmt`). `sortedCert_of_panels`: the tests of all
panels (S02's kernel function), the check of their errors `errsB` and the check of the covering `covB` give `SortedCert` for the table.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

namespace E99Hoop.Slim.S04

noncomputable section

/-- **The analysis of the level design**, no hypothesis left. -/
theorem panStmt_holds : PanStmt :=
  panStmt S18.cellLe_holds S18.sideFour_holds posStmt S18.rule_zero S18.rule_one S18.rule_two

/-- A panel with the data of its errors: pieces of the arcs for the sides at the apex and for the far side, the margin that is left. -/
structure PanE where
  p : Pan
  n1 : ℕ
  n3 : ℕ
  m' : ℕ

/-- The record of a panel. -/
def PanE.toRec (e : PanE) : Rec := e.p.toRec e.m'

/-- The errors of all panels of a list. -/
def errsB (cn : KConst) (l : List PanE) : Bool :=
  @List.rec PanE (fun _ => Bool) true (fun e _ ih => andB (panErrB cn e.p e.n1 e.n3 e.m') ih) l

theorem errsB_ok {cn : KConst} {l : List PanE} (h : errsB cn l = true) : ∀ e ∈ l, panErrB cn e.p e.n1 e.n3 e.m' = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' : andB (panErrB cn a.p a.n1 a.n3 a.m') (errsB cn l) = true := h
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact ih h2 e he

/-- What a table and its changed table on a grid of positions have to have. -/
structure GridOK (ws : List WaveCoef) (s : List ℤ) (N : ℕ) (C : StepConst) (cn : KConst) : Prop where
  len : s.length + 3 ≤ N
  pos : ∀ i ≤ 3, 0 < kb s i
  deg : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3
  norm : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖
  four : FourBounds (ws.map (chg s)) C
  is : cn.Is C

theorem GridOK.claims {ws : List WaveCoef} {s : List ℤ} {N : ℕ} {C : StepConst} {cn : KConst} (g : GridOK ws s N C cn) {l : List PanE}
    (hH : ∀ e ∈ l, e.p.Holds (ws.map (chg s)) N) (hE : errsB cn l = true) : ∀ r ∈ l.map PanE.toRec, r.Claim (tablePhi ws) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  exact panStmt_holds ws C s N 3 g.len g.pos g.deg g.norm g.four e.p e.m' (hH e he) (panErrB_ok g.is (errsB_ok hE e he))

/-- **From the panels of a table to its certificate:** `l₁` on the coarse, `l₂` on the fine grid of positions; `sw` the records of `l₁`, `l₂` that are also used with `b₁` and `b₂`
exchanged. -/
theorem sortedCert_of_panels {ws : List WaveCoef} {C C₁ C₂ : StepConst} {K : LConst} {cn₁ cn₂ : KConst} {s₁ s₂ : List ℤ} {N₁ N₂ : ℕ} (hK : K.Is C) (hC : StepBounds ws C)
    (hG : Good C) (hs : ClaimSymm (tablePhi ws)) (g₁ : GridOK ws s₁ N₁ C₁ cn₁) (g₂ : GridOK ws s₂ N₂ C₂ cn₂) {l₁ l₂ sw₁ sw₂ : List PanE}
    (h₁ : ∀ e ∈ l₁, e.p.Holds (ws.map (chg s₁)) N₁) (h₂ : ∀ e ∈ l₂, e.p.Holds (ws.map (chg s₂)) N₂)
    (hw₁ : ∀ e ∈ sw₁, e.p.Holds (ws.map (chg s₁)) N₁) (hw₂ : ∀ e ∈ sw₂, e.p.Holds (ws.map (chg s₂)) N₂)
    (e₁ : errsB cn₁ l₁ = true) (e₂ : errsB cn₂ l₂ = true) (f₁ : errsB cn₁ sw₁ = true) (f₂ : errsB cn₂ sw₂ = true) {w : ℕ} {T : LvT} {R : List Rec}
    (hR : R = l₁.map PanE.toRec ++ (l₂.map PanE.toRec ++ ((sw₁.map PanE.toRec ++ sw₂.map PanE.toRec).map Rec.swap))) (ht : tipRB K w R = true)
    (h : covB K w R T 0 1048576 0 1572864 0 1572864 = true) : SortedCert (tablePhi ws) := by
  refine sortedCert_of_records hK hC hG (fun w hw => ⟨(g₁.deg w hw).1.trans (by norm_num), (g₁.deg w hw).2.trans (by norm_num)⟩) hs (R := R) ?_ ht h
  intro r hr
  rw [hR] at hr
  rcases List.mem_append.1 hr with hr | hr
  · exact g₁.claims h₁ e₁ r hr
  · rcases List.mem_append.1 hr with hr | hr
    · exact g₂.claims h₂ e₂ r hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      refine Rec.claim_swap hs ?_
      rcases List.mem_append.1 hq with hq | hq
      · exact g₁.claims hw₁ f₁ q hq
      · exact g₂.claims hw₂ f₂ q hq

end

end E99Hoop.Slim.S04
