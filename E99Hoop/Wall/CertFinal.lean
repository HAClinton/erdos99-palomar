module

public import E99Hoop.Wall.CertAssembly
public import E99Hoop.Wall.ListData

@[expose] public section

/-!
# `WallCert` from `WallPacking`, `ListBound` and the eight families (Lean push HWALL, helper G)

The list cells come from helper E's `lists_cost`; that his cells are the cells of `CertData.lean` is decided by the kernel. The families are taken in the form of
the table in `hwall/G/DATA_WANTED.md`.
-/

open Real

namespace E99Hoop

namespace Cert

/-- The cells of the lists are the cells the numbers were computed with. -/
theorem cells_eq : (WallChk.listData.map fun c => (c.r0, c.r1, c.val)) = cellsOf 0 pieces := by decide +kernel

theorem cells_cost (hL : ListBound) : ∀ c ∈ cellsOf 0 pieces, CellCost 16384 49152 c.1 c.2.1 c.2.2 := by
  intro c hc
  rw [← cells_eq] at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact WallChk.lists_cost hL d hd

/-- The table of the families. -/
def Families : Prop :=
  FamCost 1 0 0.35978 8.79 0.00262 ∧ FamCost 4 1 0.35904 28.98 0.00099 ∧ FamCost 3 1 0.36718 25.98 0.00092 ∧ FamCost 5 2 0.36291 24.86 0.00093 ∧
    FamCost 2 1 0.37045 14.70 0.00154 ∧ FamCost 3 2 0.36833 35.77 0.00067 ∧ FamCost 4 3 0.37833 26.70 0.00051 ∧ FamCost 1 1 0.37440 6.16 0.00264

theorem Families.famOK (h : Families) (i : ℕ) : FamOK i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  match i with
  | 0 => exact h0.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 1 => exact h1.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 2 => exact h2.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 3 => exact h3.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 4 => exact h4.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 5 => exact h5.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | 6 => exact h6.mono (by norm_num [fam]) (by norm_num [fam]) (by norm_num [fam])
  | n + 7 =>
    have e : fam (n + 7) = (1, 1, 3744000, 616, 264) := rfl
    unfold FamOK
    rw [e]
    exact h7.mono (by norm_num) (by norm_num) (by norm_num)

end Cert

/-- **`WallCert`** from Lemma 4.7 (`ListBound`), the families and `0 ≤` the costs of walls. -/
theorem wallCert_of (hb : WallPacking) (hL : ListBound) (hF : Cert.Families) : WallCert :=
  wallCert hb (Cert.cells_cost hL) hF.famOK

end E99Hoop
