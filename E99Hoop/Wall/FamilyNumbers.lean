module

public import E99Hoop.Wall.FamilyCost
public import E99Hoop.Wall.FamilyData

@[expose] public section

/-!
# The eight families: the numbers (Lean push HWALL, helper F)

`families_cost` is what `WallCert` takes from the families. Made by `hwall/F/gen_final.py` with the windows and numbers of `hwall/G/DATA_WANTED.md`.
-/

open Real

namespace E99Hoop

namespace Fam

theorem fam10_key : fam10.map key = [(6, 1, 1, 120228722617, 24000000000000), (6, 2, 2, 104104392871, 34465711371060), (6, 3, 5, 59655919148, 39301133266412)] := by decide +kernel

theorem fam10_cost (hB : ListBound) : Cert.FamCost 1 0 0.35978 8.79 0.00262 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam10_check fam10_key (N := 1) (n := 100000000 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)

theorem fam41_key : fam41.map key = [(2, 1, 1, 143243598003, 144519517962663), (3, 2, 2, 176737205661, 229787850742857), (1, 1, 1, 202031597469, 84000000000003)] := by decide +kernel

theorem fam41_cost (hB : ListBound) : Cert.FamCost 4 1 0.35904 28.98 0.00099 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam41_check fam41_key (N := 21) (n := 458257570 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)

theorem fam31_key : fam31.map key = [(3, 1, 1, 121724342030, 140444712302017), (4, 2, 2, 173300753357, 189467329837997), (4, 3, 2, 195844418222, 101098015272585)] := by decide +kernel

theorem fam31_cost (hB : ListBound) : Cert.FamCost 3 1 0.36718 25.98 0.00092 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam31_check fam31_key (N := 13) (n := 360555128 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)

theorem fam52_key : fam52.map key = [(2, 1, 1, 523628902002, 336979992043542), (1, 1, 1, 243774791922, 180979992043548)] := by decide +kernel

theorem fam52_cost (hB : ListBound) : Cert.FamCost 5 2 0.36291 24.86 0.00093 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam52_check fam52_key (N := 39) (n := 624499800 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)

theorem fam21_key : fam21.map key = [(3, 1, 1, 139375935912, 105166010530855), (2, 1, 1, 110221417802, 42478067948920), (3, 2, 3, 134390811222, 104000000039651)] := by decide +kernel

theorem fam21_cost (hB : ListBound) : Cert.FamCost 2 1 0.37045 14.70 0.00154 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam21_check fam21_key (N := 7) (n := 264575132 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)

theorem fam32_key : fam32.map key = [(3, 1, 1, 218680790827, 263263139544460), (2, 1, 1, 242746272093, 204146791137356), (3, 2, 1, 123167092972, 138205237272608), (1, 1, 1, 49257305904, 32000000056616)] := by decide +kernel

theorem fam32_cost (hB : ListBound) : Cert.FamCost 3 2 0.36833 35.77 0.00067 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam32_check fam32_key (N := 19) (n := 435889895 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)

theorem fam43_key : fam43.map key = [(2, 1, 1, 240277862444, 342656261457325), (1, 1, 1, 263969896958, 219735130874215)] := by decide +kernel

theorem fam43_cost (hB : ListBound) : Cert.FamCost 4 3 0.37833 26.70 0.00051 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam43_check fam43_key (N := 37) (n := 608276254 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)

theorem fam11_key : fam11.map key = [(7, 3, 0, 1313, -16800)] := by decide +kernel

theorem fam11_cost (hB : ListBound) : Cert.FamCost 1 1 0.37440 6.16 0.00264 :=
  famCost_of hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) fam11_check fam11_key (N := 3) (n := 173205081 / 100000000) (by norm_num [nrm]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num [kOff, kA, kB]) (by norm_num)

/-- **The families near the eight lattice directions**, from Lemma 4.7. -/
theorem families_cost (hB : ListBound) :
    Cert.FamCost 1 0 0.35978 8.79 0.00262 ∧
      Cert.FamCost 4 1 0.35904 28.98 0.00099 ∧
      Cert.FamCost 3 1 0.36718 25.98 0.00092 ∧
      Cert.FamCost 5 2 0.36291 24.86 0.00093 ∧
      Cert.FamCost 2 1 0.37045 14.70 0.00154 ∧
      Cert.FamCost 3 2 0.36833 35.77 0.00067 ∧
      Cert.FamCost 4 3 0.37833 26.70 0.00051 ∧
      Cert.FamCost 1 1 0.37440 6.16 0.00264 :=
  ⟨fam10_cost hB, fam41_cost hB, fam31_cost hB, fam52_cost hB, fam21_cost hB, fam32_cost hB, fam43_cost hB, fam11_cost hB⟩

end Fam

end E99Hoop
