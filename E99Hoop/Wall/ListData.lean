module

public import E99Hoop.Wall.CheckerSound
public import E99Hoop.Wall.CertForms
public import E99Hoop.Wall.ListData01
public import E99Hoop.Wall.ListData02
public import E99Hoop.Wall.ListData03
public import E99Hoop.Wall.ListData04
public import E99Hoop.Wall.ListData05
public import E99Hoop.Wall.ListData06
public import E99Hoop.Wall.ListData07
public import E99Hoop.Wall.ListData08

@[expose] public section

/-!
# All window lists of the wall certificate (Lean push HWALL, helper E)

`listData`: the 437 cells of `cells_wanted.json`, in the order of that file. Every one passes the checker (proved by the kernel in the files `ListData01`, …), so with
Lemma 4.7 every one gives walls: `lists_cost`. Written by `hwall/E/gen_e.py`.
-/

namespace E99Hoop.WallChk

/-- All cells of the certificate. -/
def listData : List Cell := listData01 ++ (listData02 ++ (listData03 ++ (listData04 ++ (listData05 ++ (listData06 ++ (listData07 ++ listData08))))))

theorem listData_ok : checkAll 16384 49152 listData = true :=
  checkAll_append listData01_ok (checkAll_append listData02_ok (checkAll_append listData03_ok (checkAll_append listData04_ok (checkAll_append listData05_ok (checkAll_append listData06_ok (checkAll_append listData07_ok (listData08_ok)))))))

/-- **The lists of windows give walls**: on each cell, at every good tilt, a wall of cost at most `√3/4 - (√3/2) cos τ · val / K`. -/
theorem lists_cost (hL : ListBound) : ∀ c ∈ listData, Cert.CellCost 16384 49152 c.r0 c.r1 c.val :=
  fun _ hc _ hg h0 h6 hl hr => checkAll_bound hL listData_ok hc hg h0 h6 hl hr

end E99Hoop.WallChk
