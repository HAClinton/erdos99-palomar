module

public import E99Hoop.Slim.S04.FB50
public import E99Hoop.Slim.S04.FB15A

@[expose] public section

/-!
# `c50` for Table A of `W15b198`

Written by a script; don't edit by hand. 138 directions, each checked by the kernel (`node5F` of
`FB50.lean`), in 3 chunks; the a priori bound of order 7 is 911897871. The constant is about twice the value found in floats.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_

namespace E99Hoop.Slim.S04

namespace FB_.A15N50

/-- The lines of the table with their weights in units of `2^-24`. -/
def fl : List (FW × ℕ) := [
  (⟨.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 19696, .ofNat 6400, .ofNat 0, .ofNat 3697, .ofNat 0, .ofNat 2817, .ofNat 0, .ofNat 0, .negSucc 10741, .ofNat 0, .negSucc 3963, .ofNat 0, .negSucc 2563⟩, 16818187),
  (⟨.ofNat 1, .ofNat 1, .ofNat 21744, .negSucc 11178, .negSucc 3019, .ofNat 1342, .negSucc 1085, .ofNat 1744, .negSucc 499, .negSucc 99, .negSucc 9950, .negSucc 698, .negSucc 130, .ofNat 1836, .ofNat 817, .ofNat 1100⟩, 16859258),
  (⟨.ofNat 1, .ofNat 0, .ofNat 21744, .negSucc 11178, .ofNat 3020, .negSucc 1341, .ofNat 1086, .negSucc 1743, .ofNat 500, .ofNat 100, .negSucc 9950, .negSucc 698, .negSucc 130, .ofNat 1836, .ofNat 817, .ofNat 1100⟩, 16818187),
  (⟨.ofNat 1, .ofNat 2, .ofNat 240, .ofNat 364, .ofNat 510, .negSucc 1619, .ofNat 1345, .ofNat 1159, .ofNat 366, .ofNat 843, .negSucc 1764, .negSucc 1693, .negSucc 1310, .negSucc 960, .negSucc 552, .negSucc 433⟩, 16979738),
  (⟨.ofNat 1, .negSucc 0, .ofNat 240, .ofNat 364, .negSucc 509, .ofNat 1620, .negSucc 1344, .negSucc 1158, .negSucc 365, .negSucc 842, .negSucc 1764, .negSucc 1693, .negSucc 1310, .negSucc 960, .negSucc 552, .negSucc 433⟩, 16859258),
  (⟨.ofNat 2, .ofNat 1, .ofNat 5969, .ofNat 297, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 6627, .negSucc 6169, .negSucc 3254, .negSucc 498, .negSucc 859, .negSucc 611⟩, 16979738),
  (⟨.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1165, .negSucc 975, .ofNat 0, .negSucc 2148, .ofNat 0, .negSucc 1057, .ofNat 0, .ofNat 0, .negSucc 3138, .ofNat 0, .negSucc 1895, .ofNat 0, .negSucc 233⟩, 16938374),
  (⟨.ofNat 2, .ofNat 2, .ofNat 1874, .negSucc 1140, .ofNat 37, .negSucc 1697, .negSucc 728, .negSucc 802, .ofNat 122, .negSucc 168, .negSucc 5461, .negSucc 1477, .ofNat 654, .ofNat 1660, .negSucc 833, .ofNat 142⟩, 17101079),
  (⟨.ofNat 2, .ofNat 0, .ofNat 1874, .negSucc 1140, .negSucc 36, .ofNat 1698, .ofNat 729, .ofNat 803, .negSucc 121, .ofNat 169, .negSucc 5461, .negSucc 1477, .ofNat 654, .ofNat 1660, .negSucc 833, .ofNat 142⟩, 16938374),
  (⟨.ofNat 1, .ofNat 3, .ofNat 116, .negSucc 30, .ofNat 1511, .ofNat 1891, .negSucc 414, .negSucc 1296, .negSucc 116, .negSucc 271, .ofNat 2557, .negSucc 655, .ofNat 2115, .ofNat 1650, .negSucc 594, .negSucc 184⟩, 17178729),
  (⟨.ofNat 1, .negSucc 1, .ofNat 116, .negSucc 30, .negSucc 1510, .negSucc 1890, .ofNat 415, .ofNat 1297, .ofNat 117, .ofNat 272, .ofNat 2557, .negSucc 655, .ofNat 2115, .ofNat 1650, .negSucc 594, .negSucc 184⟩, 16979738),
  (⟨.ofNat 2, .ofNat 3, .ofNat 196, .ofNat 510, .negSucc 19, .ofNat 945, .negSucc 386, .negSucc 450, .ofNat 255, .ofNat 539, .ofNat 370, .negSucc 1632, .negSucc 110, .negSucc 730, .ofNat 452, .negSucc 306⟩, 17301492),
  (⟨.ofNat 2, .negSucc 0, .ofNat 196, .ofNat 510, .ofNat 20, .negSucc 944, .ofNat 387, .ofNat 451, .negSucc 254, .negSucc 538, .ofNat 370, .negSucc 1632, .negSucc 110, .negSucc 730, .ofNat 452, .negSucc 306⟩, 16979738),
  (⟨.ofNat 3, .ofNat 2, .ofNat 632, .ofNat 1419, .ofNat 1426, .negSucc 207, .ofNat 856, .ofNat 952, .ofNat 391, .ofNat 129, .ofNat 1082, .negSucc 5194, .ofNat 251, .negSucc 188, .ofNat 725, .negSucc 95⟩, 17301492),
  (⟨.ofNat 3, .ofNat 1, .ofNat 632, .ofNat 1419, .negSucc 1425, .ofNat 208, .negSucc 855, .negSucc 951, .negSucc 390, .negSucc 128, .ofNat 1082, .negSucc 5194, .ofNat 251, .negSucc 188, .ofNat 725, .negSucc 95⟩, 17178729)]

def n0 : List (ℤ × ℕ) := [
  (-950, 23982), (23032, 24219), (47251, 24219), (71297, 24046), (94947, 23650), (118090, 23516), (141606, 23647), (165253, 24278), (189531, 24756),
  (214287, 24756), (238178, 23891), (260884, 22706), (283531, 23297), (306828, 24231), (331059, 25771), (356830, 25771), (381219, 24389),
  (404907, 23754), (428661, 23898), (452559, 25116), (477675, 25392), (503067, 25392), (527011, 23944), (550501, 24007), (574508, 24862),
  (599370, 25253), (624623, 25253), (648465, 23842), (672298, 23878), (696176, 24161), (720337, 25172), (745509, 25172), (769632, 24123),
  (793654, 24022), (817160, 23506), (840237, 23685), (863922, 24356), (888278, 24356), (912274, 24495), (936769, 24495), (960108, 23339),
  (982743, 22635), (1005177, 22910), (1028087, 23272), (1051359, 24061), (1075420, 24724), (1100144, 24724), (1123720, 23576), (1146495, 22775),
  (1169065, 23238)]
def n1 : List (ℤ × ℕ) := [
  (1192303, 24296), (1216599, 25397), (1241996, 25397), (1266870, 24874), (1290559, 24211), (1314770, 24782), (1339552, 26350), (1365902, 26350),
  (1390830, 24928), (1415598, 24821), (1440419, 25280), (1465699, 25544), (1491243, 25544), (1515923, 24680), (1540574, 25061), (1565635, 25190),
  (1590825, 25245), (1616070, 25245), (1640876, 24806), (1665599, 25378), (1690977, 25378), (1716170, 25193), (1741116, 24965), (1766081, 25156),
  (1791237, 25827), (1817064, 25827), (1842736, 25672), (1866942, 24844), (1891786, 25113), (1916899, 26096), (1942995, 26096), (1968025, 25030),
  (1991984, 24273), (2016257, 24563), (2040820, 24833), (2065653, 24840), (2090493, 24840), (2113932, 23439), (2136868, 23067), (2159935, 23694),
  (2183629, 24765), (2208394, 24765), (2232536, 24142), (2255443, 22907), (2278327, 22884), (2300583, 22898), (2323481, 23503), (2346984, 23829),
  (2370813, 24518), (2395331, 24518)]
def n2 : List (ℤ × ℕ) := [
  (2419230, 23899), (2443099, 23869), (2466270, 23593), (2489863, 23998), (2513861, 24484), (2538345, 25243), (2563588, 25243), (2587657, 24069),
  (2610770, 23824), (2634594, 24116), (2658710, 24884), (2683594, 25042), (2708636, 25042), (2732498, 23862), (2756117, 23910), (2780027, 24735),
  (2804762, 25141), (2829903, 25141), (2853532, 23629), (2877152, 23739), (2900891, 23958), (2924849, 25048), (2949897, 25048), (2974722, 24825),
  (2998262, 23540), (3021222, 23221), (3044443, 23663), (3068106, 24772), (3092878, 24772), (3117096, 24218), (3140428, 23332), (3163660, 23505),
  (3187165, 23654), (3210819, 24162), (3234981, 24162), (3258807, 23826), (3282599, 24031), (3306630, 24031)]

set_option maxRecDepth 100000 in
theorem ok0 : all5F fl 1912388443963392 1864043488648350190796800 n0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok1 : all5F fl 1912388443963392 1864043488648350190796800 n1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2 : all5F fl 1912388443963392 1864043488648350190796800 n2 = true := by decide +kernel

def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2))

theorem ok : ∀ n ∈ nodes, node5F fl 1912388443963392 1864043488648350190796800 n = true := by
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn
  · exact all5F_ok ok0 n hn
  · exact all5F_ok ok1 n hn
  · exact all5F_ok ok2 n hn

set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem bound (t : ℝ) : derivSum ((W15b198.tableA.map IntWave.toCoef).map changed) 5 0 t ≤ 101050 :=
  k50_of_check spans_nodes (L := fl) rfl (by decide +kernel) ok 911897871 (by decide +kernel) (by decide +kernel) (by norm_num) t

end FB_.A15N50

/-- **The bound of `Σ_k ‖w_k^(5)(t)‖` for Table A of `W15b198`**, changed by the 44 entries of `kerS`. -/
theorem k50_A15 (t : ℝ) : derivSum ((W15b198.tableA.map IntWave.toCoef).map changed) 5 0 t ≤ 101050 := FB_.A15N50.bound t

end E99Hoop.Slim.S04
