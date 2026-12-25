module

public import E99Hoop.Slim.S04.FB50
public import E99Hoop.Slim.S04.FB15R

@[expose] public section

/-!
# `c50` for Table R of `W15b198`

Written by a script; don't edit by hand. 133 directions, each checked by the kernel (`node5F` of
`FB50.lean`), in 3 chunks; the a priori bound of order 7 is 840301519. The constant is about twice the value found in floats.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_

namespace E99Hoop.Slim.S04

namespace FB_.R15N50

/-- The lines of the table with their weights in units of `2^-24`. -/
def fl : List (FW × ℕ) := [
  (⟨.negSucc 0, .ofNat 0, .ofNat 19184, .ofNat 8197, .negSucc 4813, .negSucc 1701, .negSucc 742, .negSucc 464, .ofNat 137, .negSucc 281, .negSucc 11022, .negSucc 7292, .negSucc 4825, .negSucc 820, .negSucc 588, .negSucc 152⟩, 16818187),
  (⟨.ofNat 1, .ofNat 1, .ofNat 19184, .ofNat 8197, .ofNat 4814, .ofNat 1702, .ofNat 743, .ofNat 465, .negSucc 136, .ofNat 282, .negSucc 11022, .negSucc 7292, .negSucc 4825, .negSucc 820, .negSucc 588, .negSucc 152⟩, 16859258),
  (⟨.ofNat 0, .ofNat 1, .ofNat 12744, .negSucc 8380, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 18307, .ofNat 2960, .negSucc 7551, .ofNat 1560, .negSucc 2649, .negSucc 747⟩, 16818187),
  (⟨.ofNat 0, .ofNat 1, .ofNat 12744, .negSucc 8380, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 18306, .ofNat 2961, .negSucc 7550, .ofNat 1560, .negSucc 2648, .negSucc 747⟩, 16818187),
  (⟨.negSucc 1, .negSucc 0, .ofNat 0, .ofNat 787, .ofNat 4969, .ofNat 0, .ofNat 991, .ofNat 0, .negSucc 959, .ofNat 0, .ofNat 0, .negSucc 5431, .ofNat 0, .negSucc 2368, .ofNat 0, .negSucc 1084⟩, 16979738),
  (⟨.negSucc 0, .ofNat 1, .ofNat 2457, .ofNat 1343, .negSucc 5, .negSucc 2833, .ofNat 1375, .ofNat 349, .ofNat 381, .negSucc 71, .negSucc 807, .negSucc 8281, .negSucc 1364, .negSucc 1818, .ofNat 635, .negSucc 583⟩, 16859258),
  (⟨.ofNat 1, .ofNat 2, .ofNat 2457, .ofNat 1343, .ofNat 6, .ofNat 2834, .negSucc 1374, .negSucc 348, .negSucc 380, .ofNat 72, .negSucc 807, .negSucc 8281, .negSucc 1364, .negSucc 1818, .ofNat 635, .negSucc 583⟩, 16979738),
  (⟨.negSucc 1, .ofNat 0, .ofNat 1326, .ofNat 250, .negSucc 583, .ofNat 536, .negSucc 638, .ofNat 205, .negSucc 193, .negSucc 197, .ofNat 1782, .negSucc 3911, .ofNat 769, .ofNat 170, .ofNat 203, .negSucc 8⟩, 16938374),
  (⟨.ofNat 2, .ofNat 2, .ofNat 1326, .ofNat 250, .ofNat 584, .negSucc 535, .ofNat 639, .negSucc 204, .ofNat 194, .ofNat 198, .ofNat 1782, .negSucc 3911, .ofNat 769, .ofNat 170, .ofNat 203, .negSucc 8⟩, 17101079),
  (⟨.ofNat 0, .ofNat 2, .ofNat 720, .negSucc 1225, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 9834, .negSucc 6967, .ofNat 596, .negSucc 3652, .ofNat 319, .negSucc 553⟩, 16938374),
  (⟨.negSucc 2, .negSucc 0, .negSucc 185, .ofNat 72, .negSucc 1586, .ofNat 269, .ofNat 1281, .ofNat 29, .ofNat 527, .ofNat 279, .negSucc 381, .ofNat 1674, .ofNat 1118, .negSucc 71, .negSucc 586, .negSucc 13⟩, 17178729),
  (⟨.ofNat 3, .ofNat 2, .negSucc 185, .ofNat 72, .ofNat 1587, .negSucc 268, .negSucc 1280, .negSucc 28, .negSucc 526, .negSucc 278, .negSucc 381, .ofNat 1674, .ofNat 1118, .negSucc 71, .negSucc 586, .negSucc 13⟩, 17301492),
  (⟨.negSucc 1, .ofNat 1, .ofNat 79, .ofNat 596, .ofNat 185, .negSucc 284, .ofNat 136, .ofNat 215, .negSucc 39, .ofNat 649, .ofNat 2516, .negSucc 1600, .negSucc 135, .negSucc 924, .negSucc 17, .ofNat 242⟩, 16979738),
  (⟨.ofNat 2, .ofNat 3, .ofNat 79, .ofNat 596, .negSucc 184, .ofNat 285, .negSucc 135, .negSucc 214, .ofNat 40, .negSucc 648, .ofNat 2516, .negSucc 1600, .negSucc 135, .negSucc 924, .negSucc 17, .ofNat 242⟩, 17301492),
  (⟨.negSucc 0, .ofNat 2, .ofNat 644, .ofNat 508, .ofNat 694, .ofNat 664, .negSucc 639, .ofNat 355, .ofNat 97, .negSucc 180, .ofNat 2021, .negSucc 2625, .ofNat 701, .negSucc 404, .negSucc 3, .ofNat 383⟩, 16979738),
  (⟨.ofNat 1, .ofNat 3, .ofNat 644, .ofNat 508, .negSucc 693, .negSucc 663, .ofNat 640, .negSucc 354, .negSucc 96, .ofNat 181, .ofNat 2021, .negSucc 2625, .ofNat 701, .negSucc 404, .negSucc 3, .ofNat 383⟩, 17178729)]

def n0 : List (ℤ × ℕ) := [
  (-950, 24961), (24011, 24961), (47490, 23479), (69912, 22422), (91654, 22214), (113868, 22632), (136500, 24135), (160635, 25393), (186028, 25393),
  (211377, 25349), (235339, 23962), (258842, 23603), (282445, 24007), (306452, 25560), (332012, 25822), (357834, 25822), (383152, 25318),
  (408153, 25400), (433553, 26004), (459557, 26901), (486458, 26901), (511880, 25422), (537240, 25873), (563113, 26367), (589480, 27660),
  (617140, 27660), (642785, 25645), (667586, 25517), (693103, 25862), (718965, 26625), (745590, 27038), (772628, 27038), (798450, 25822),
  (822770, 24320), (846705, 24212), (870917, 25407), (896324, 27570), (923894, 27570), (949374, 25480), (972636, 23262), (995570, 23327),
  (1018897, 24628), (1043525, 25684), (1069209, 26327), (1095536, 26327), (1120437, 24901), (1145295, 24858), (1169194, 23899), (1192895, 23701),
  (1215887, 23659)]
def n1 : List (ℤ × ℕ) := [
  (1239546, 25016), (1264562, 26151), (1290713, 26151), (1316094, 25381), (1340589, 24495), (1364507, 24478), (1388985, 25209), (1414194, 26496),
  (1440690, 26496), (1467129, 26439), (1492416, 25287), (1517238, 25415), (1542653, 26299), (1568952, 27042), (1595994, 27042), (1621244, 25250),
  (1645706, 25123), (1670829, 25858), (1696687, 27572), (1724259, 27572), (1750518, 26259), (1775328, 25444), (1800772, 25546), (1826318, 26812),
  (1853130, 26812), (1879561, 26431), (1904515, 24954), (1928984, 24478), (1953462, 24625), (1978087, 26007), (2004094, 26196), (2030290, 26196),
  (2054856, 24566), (2078355, 23621), (2101976, 23689), (2125665, 24441), (2150106, 25394), (2175500, 25654), (2201154, 25732), (2226886, 25732),
  (2252337, 25451), (2276442, 24105), (2299515, 23285), (2322800, 23680), (2346480, 25634), (2372114, 27139), (2399253, 27139), (2424333, 25080),
  (2448140, 24183), (2472323, 24697)]
def n2 : List (ℤ × ℕ) := [
  (2497020, 25900), (2522920, 27505), (2550425, 27505), (2576549, 26124), (2602312, 25763), (2627351, 25502), (2652853, 26423), (2679276, 27334),
  (2706610, 27334), (2732544, 25934), (2758047, 25845), (2783892, 26167), (2810059, 27114), (2837173, 27114), (2862330, 25157), (2887439, 25395),
  (2912834, 25816), (2938650, 26134), (2964784, 26134), (2989778, 24994), (3013658, 23880), (3036834, 23600), (3060434, 24284), (3084718, 25569),
  (3110287, 25569), (3135670, 25383), (3159402, 23732), (3181282, 21898), (3203180, 22216), (3225396, 23176), (3248572, 23925), (3272497, 25975),
  (3298472, 25975)]

set_option maxRecDepth 100000 in
theorem ok0 : all5F fl 1762240011173888 1759081514868942842101760 n0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok1 : all5F fl 1762240011173888 1759081514868942842101760 n1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2 : all5F fl 1762240011173888 1759081514868942842101760 n2 = true := by decide +kernel

def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2))

theorem ok : ∀ n ∈ nodes, node5F fl 1762240011173888 1759081514868942842101760 n = true := by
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
theorem bound (t : ℝ) : derivSum ((FB_.R15.tab.map IntWave.toCoef).map changed) 5 0 t ≤ 95360 :=
  k50_of_check spans_nodes (L := fl) rfl (by decide +kernel) ok 840301519 (by decide +kernel) (by decide +kernel) (by norm_num) t

end FB_.R15N50

/-- **The bound of `Σ_k ‖w_k^(5)(t)‖` for Table R of `W15b198`**, changed by the 44 entries of `kerS`. -/
theorem k50_R15 (t : ℝ) : derivSum ((W15b198.tableR.map IntWave.toCoef).map changed) 5 0 t ≤ 95360 := by
  rw [FB_.R15.tab_split]
  exact (derivSum_split_changed _ _ FB_.R15.isSum 5 0 t).trans (FB_.R15N50.bound t)

end E99Hoop.Slim.S04
