module

public import E99Hoop.Sound.BoundsBase
public import E99Hoop.Slim.S04.Tab15

@[expose] public section

/-!
# `StepBounds` for Table R with 15 waves

Written by a script; don't edit by hand.
The sixteen keys (order, weights, bound of the order two higher, constant), 243 directions `T/2^20` from below 0 to above `π`, each checked by the
kernel (`nodeOK`), in 11 chunks.
The check asks that no coefficient is over 32768 in modulus; one wave has the coefficient -36615, so the check runs over the list `tabS` with that wave split
in halves (`IsSum`), and the triangle inequality carries the bounds over (`derivSum_split`).
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05

namespace E99Hoop.Slim.S04

namespace Num_.R15

/- ### One wave split in two -/

/-- `r` is the sum of `a` and `b`, waves of the same frequency with three harmonics. -/
def IsSum (r a b : IntWave) : Prop :=
  (a.p = r.p ∧ a.q = r.q ∧ b.p = r.p ∧ b.q = r.q) ∧ (r.α.length = 3 ∧ a.α.length = 3 ∧ b.α.length = 3) ∧
    (r.c.1 = a.c.1 + b.c.1 ∧ r.c.2 = a.c.2 + b.c.2) ∧
    (∀ j < 3, (r.α.getD j (0, 0)).1 = (a.α.getD j (0, 0)).1 + (b.α.getD j (0, 0)).1 ∧
      (r.α.getD j (0, 0)).2 = (a.α.getD j (0, 0)).2 + (b.α.getD j (0, 0)).2) ∧
    ∀ j < 3, (r.β.getD j (0, 0)).1 = (a.β.getD j (0, 0)).1 + (b.β.getD j (0, 0)).1 ∧
      (r.β.getD j (0, 0)).2 = (a.β.getD j (0, 0)).2 + (b.β.getD j (0, 0)).2

theorem coef20_sum {x y z : ℤ × ℤ} (h1 : x.1 = y.1 + z.1) (h2 : x.2 = y.2 + z.2) : coef20 x = coef20 y + coef20 z := by
  apply Complex.ext
  · simp only [coef20, Complex.add_re]
    rw [h1]
    push_cast
    ring
  · simp only [coef20, Complex.add_im]
    rw [h2]
    push_cast
    ring

variable {r a b : IntWave}

theorem IsSum.k_eq (h : IsSum r a b) : a.toCoef.k = r.toCoef.k ∧ b.toCoef.k = r.toCoef.k := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h
  constructor
  · simp only [WaveCoef.k, IntWave.toCoef, h1, h2]
  · simp only [WaveCoef.k, IntWave.toCoef, h3, h4]

theorem IsSum.trigU_eq (h : IsSum r a b) (u : ℝ²) : r.toCoef.trigU u = a.toCoef.trigU u + b.toCoef.trigU u := by
  obtain ⟨-, ⟨l0, l1, l2⟩, -, hα, hβ⟩ := h
  simp only [WaveCoef.trigU, IntWave.toCoef]
  rw [l0, l1, l2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [coef20_sum (hα j hj').1 (hα j hj').2, coef20_sum (hβ j hj').1 (hβ j hj').2]
  ring

theorem IsSum.wt_eq (h : IsSum r a b) (t : ℝ) : wt r.toCoef t = wt a.toCoef t + wt b.toCoef t := by
  have hc : r.toCoef.c = a.toCoef.c + b.toCoef.c := coef20_sum h.2.2.1.1 h.2.2.1.2
  simp only [wt, WaveCoef.W]
  rw [h.trigU_eq, h.k_eq.1, h.k_eq.2, hc]
  ring

theorem IsSum.iter (h : IsSum r a b) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (wt r.toCoef) t = iteratedDeriv j (wt a.toCoef) t + iteratedDeriv j (wt b.toCoef) t := by
  induction j generalizing t with
  | zero => simp only [iteratedDeriv_zero, h.wt_eq]
  | succ j ih =>
    have h1 := (hasDerivAt_wt a.toCoef j t).add (hasDerivAt_wt b.toCoef j t)
    rw [iteratedDeriv_succ, show iteratedDeriv j (wt r.toCoef) = fun x : ℝ => iteratedDeriv j (wt a.toCoef) x + iteratedDeriv j (wt b.toCoef) x from funext ih]
    exact h1.deriv

theorem derivSum_split (l l' : List IntWave) (h : IsSum r a b) (j i : ℕ) (t : ℝ) :
    derivSum ((l ++ r :: l').map IntWave.toCoef) j i t ≤ derivSum ((l ++ a :: b :: l').map IntWave.toCoef) j i t := by
  have hp := Real.pi_pos
  have h1 : (π * ‖r.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt r.toCoef) t‖ ≤ (π * ‖a.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt a.toCoef) t‖ +
      (π * ‖b.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt b.toCoef) t‖ := by
    rw [h.k_eq.1, h.k_eq.2, h.iter, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith

theorem derivSum_split_changed (l l' : List IntWave) (h : IsSum r a b) (j i : ℕ) (t : ℝ) :
    derivSum (((l ++ r :: l').map IntWave.toCoef).map changed) j i t ≤ derivSum (((l ++ a :: b :: l').map IntWave.toCoef).map changed) j i t := by
  have hp := Real.pi_pos
  have ea : kerB a.toCoef.p.natAbs * kerB a.toCoef.q.natAbs = kerB r.toCoef.p.natAbs * kerB r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.1, h.1.2.1]
  have eb : kerB b.toCoef.p.natAbs * kerB b.toCoef.q.natAbs = kerB r.toCoef.p.natAbs * kerB r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.2.2.1, h.1.2.2.2]
  have h1 : (π * ‖(changed r.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed r.toCoef)) t‖ ≤
      (π * ‖(changed a.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed a.toCoef)) t‖ +
      (π * ‖(changed b.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed b.toCoef)) t‖ := by
    rw [k_changed, k_changed, k_changed, iteratedDeriv_wt_changed, iteratedDeriv_wt_changed, iteratedDeriv_wt_changed, ea, eb, h.k_eq.1, h.k_eq.2, h.iter,
      add_div, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith

/-- The constants of the longer list serve the shorter one. -/
theorem stepBounds_split (l l' : List IntWave) (h : IsSum r a b) {C : StepConst} (hC : StepBounds ((l ++ a :: b :: l').map IntWave.toCoef) C) :
    StepBounds ((l ++ r :: l').map IntWave.toCoef) C := by
  have d := derivSum_split l l' h
  have d' := derivSum_split_changed l l' h
  exact ⟨fun t => (d _ _ t).trans (hC.h20 t), fun t => (d _ _ t).trans (hC.h10 t), fun t => (d _ _ t).trans (hC.h11 t), fun t => (d _ _ t).trans (hC.h02 t),
    fun t => (d _ _ t).trans (hC.h01 t), fun t => (d' _ _ t).trans (hC.k40 t), fun t => (d' _ _ t).trans (hC.k31 t), fun t => (d' _ _ t).trans (hC.k22 t),
    fun t => (d' _ _ t).trans (hC.k21 t), fun t => (d' _ _ t).trans (hC.k13 t), fun t => (d' _ _ t).trans (hC.k12 t), fun t => (d' _ _ t).trans (hC.k11 t),
    fun t => (d' _ _ t).trans (hC.k04 t), fun t => (d' _ _ t).trans (hC.k03 t), fun t => (d' _ _ t).trans (hC.k02 t), fun t => (d' _ _ t).trans (hC.k01 t)⟩

def pre : List IntWave := [
  ⟨-1, 0, (19184, 8197), [(-4814, -1702), (-743, -465), (137, -282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩,
  ⟨1, 1, (19184, 8197), [(4814, 1702), (743, 465), (-137, 282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩]
def wR : IntWave := ⟨0, 1, (25488, -16762), [(0, 0), (0, 0), (0, 0)], [(-36615, 5921), (-15103, 3120), (-5299, -1496)]⟩
def wA : IntWave := ⟨0, 1, (12744, -8381), [(0, 0), (0, 0), (0, 0)], [(-18308, 2960), (-7552, 1560), (-2650, -748)]⟩
def wB : IntWave := ⟨0, 1, (12744, -8381), [(0, 0), (0, 0), (0, 0)], [(-18307, 2961), (-7551, 1560), (-2649, -748)]⟩
def post : List IntWave := [
  ⟨-2, -1, (0, 787), [(4969, 0), (991, 0), (-960, 0)], [(0, -5432), (0, -2369), (0, -1085)]⟩,
  ⟨-1, 1, (2457, 1343), [(-6, -2834), (1375, 349), (381, -72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨1, 2, (2457, 1343), [(6, 2834), (-1375, -349), (-381, 72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨-2, 0, (1326, 250), [(-584, 536), (-639, 205), (-194, -198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨2, 2, (1326, 250), [(584, -536), (639, -205), (194, 198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨0, 2, (720, -1226), [(0, 0), (0, 0), (0, 0)], [(-9835, -6968), (596, -3653), (319, -554)]⟩,
  ⟨-3, -1, (-186, 72), [(-1587, 269), (1281, 29), (527, 279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨3, 2, (-186, 72), [(1587, -269), (-1281, -29), (-527, -279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨-2, 1, (79, 596), [(185, -285), (136, 215), (-40, 649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨2, 3, (79, 596), [(-185, 285), (-136, -215), (40, -649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨-1, 2, (644, 508), [(694, 664), (-640, 355), (97, -181)], [(2021, -2626), (701, -405), (-4, 383)]⟩,
  ⟨1, 3, (644, 508), [(-694, -664), (640, -355), (-97, 181)], [(2021, -2626), (701, -405), (-4, 383)]⟩]

/-- Table R with one wave split in halves. -/
def tabS : List IntWave := pre ++ wA :: wB :: post

theorem tab_eq : W15b198.tableR = pre ++ wR :: post := rfl

theorem isSum : IsSum wR wA wB := by unfold IsSum; decide

def ka20 : Key := ⟨2, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217],
  5364514816, 213059894051345321164⟩
def ka10 : Key := ⟨1, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217],
  522773391, 16177794552643276767⟩
def ka11 : Key := ⟨1, [
  60861010, 60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  1881984205, 90259918752660836057⟩
def ka02 : Key := ⟨0, [
  220779325, 220779325, 220779325, 220779325, 662337964, 662337964, 662337964, 883117284, 883117284, 883117284, 1545455246, 1545455246, 1545455246,
  1545455246, 1545455246, 1545455246],
  859412890, 122965995995347871072⟩
def ka01 : Key := ⟨0, [
  60861010, 60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  134490358, 22043859168082914181⟩
def kc40 : Key := ⟨4, [
  16818187, 16859258, 16818187, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 17301492, 16979738, 17301492, 16979738,
  17178729],
  57823528484864, 47186771340549033033728⟩
def kc31 : Key := ⟨3, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  12550970277888, 16554108131746951620198⟩
def kc22 : Key := ⟨2, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  847593340928, 7559475721406174252236⟩
def kc21 : Key := ⟨2, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  69738692608, 1182989697446993545134⟩
def kc13 : Key := ⟨1, [
  802854642, 804815242, 802854642, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15296368624,
  15011903659, 15296368624, 15011903659, 15187833022],
  297353504359, 4410616508023953791385⟩
def kc12 : Key := ⟨1, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  24465794663, 595829833580818517196⟩
def kc11 : Key := ⟨1, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  1881984205, 91256042932641151844⟩
def kc04 : Key := ⟨0, [
  2912434552, 2919546822, 2912434552, 2912434552, 26463694125, 26275920605, 26463694125, 46931957668, 47382772331, 46931957668, 145768633427,
  146810328207, 144080111914, 146810328207, 144080111914, 145768633427],
  135787236557, 6137231753323167822643⟩
def kc03 : Key := ⟨0, [
  802854642, 804815242, 802854642, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15296368624,
  15011903659, 15296368624, 15011903659, 15187833022],
  11172367565, 817744164787544423137⟩
def kc02 : Key := ⟨0, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  859412890, 124275714824581249236⟩
def kc01 : Key := ⟨0, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  134490358, 22228326608820009697⟩

def keys : List Key := [ka20, ka10, ka11, ka02, ka01, kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01]

def n0 : List (ℤ × ℕ) := [
  (-950, 2029), (1079, 2037), (3116, 2093), (5209, 2268), (7477, 2536), (10013, 2865), (12878, 3253), (16131, 3761), (19892, 4495), (24387, 5557),
  (29944, 7045), (36989, 9050), (46039, 11655), (57694, 13606), (71300, 13606), (81830, 10530), (89701, 7871), (95704, 6003), (100439, 4735),
  (104210, 3771), (107416, 3206), (110405, 3076), (113481, 3276), (116757, 3872)]
def n1 : List (ℤ × ℕ) := [
  (120629, 4886), (125515, 6397), (131912, 8529), (140441, 11431), (151872, 11431), (162360, 10488), (171354, 8994), (179539, 8185), (187361, 8040),
  (195401, 8467), (203868, 9576), (213444, 11352), (224796, 13770), (238566, 16634), (255200, 17915), (273115, 18446), (291561, 18446),
  (309931, 18370), (327426, 17495), (344012, 16928), (360940, 17572), (378512, 19263), (397775, 19563), (417338, 19563)]
def n2 : List (ℤ × ℕ) := [
  (436286, 18948), (455153, 18867), (474016, 19045), (493061, 19526), (512587, 21116), (533703, 21218), (554921, 21218), (574376, 19455),
  (592864, 18928), (611792, 19370), (631162, 20555), (651717, 21977), (673694, 21977), (695565, 21871), (715272, 19707), (733433, 18161),
  (751285, 18119), (769404, 18489), (787893, 19362), (807255, 20661), (827916, 21096), (849012, 21096), (867202, 18190), (882443, 15241)]
def n3 : List (ℤ × ℕ) := [
  (895896, 13453), (908441, 12799), (921240, 13099), (934339, 14706), (949045, 16001), (965046, 16001), (979307, 14600), (993907, 14997),
  (1008904, 17189), (1026093, 17189), (1041397, 15304), (1055268, 13871), (1068339, 13146), (1081485, 13229), (1094714, 13229), (1107706, 13303),
  (1121009, 13310), (1134319, 14036), (1148355, 15757), (1164112, 16816), (1180928, 16816), (1194601, 13673), (1206469, 12218), (1218687, 12294)]
def n4 : List (ℤ × ℕ) := [
  (1230981, 14246), (1245227, 14246), (1259426, 14199), (1271938, 12512), (1284073, 12235), (1296308, 12729), (1309037, 14298), (1323335, 16776),
  (1340111, 19403), (1359514, 19434), (1378948, 19796), (1398744, 19796), (1417111, 18367), (1435153, 18248), (1453401, 18408), (1471809, 19371),
  (1491180, 21243), (1512423, 21243), (1533340, 20917), (1552260, 18920), (1570403, 18266), (1588669, 18706), (1607375, 20375), (1627750, 21241)]
def n5 : List (ℤ × ℕ) := [
  (1648991, 21509), (1670500, 21509), (1690171, 19671), (1708450, 18279), (1726456, 18312), (1744768, 19526), (1764294, 21736), (1786030, 21736),
  (1806846, 20816), (1825887, 19041), (1843873, 17986), (1861660, 18236), (1879896, 18716), (1898612, 19259), (1917871, 19681), (1937552, 19681),
  (1956533, 18981), (1972882, 16349), (1986520, 13638), (1998945, 12425), (2010772, 12159), (2022931, 12883), (2035814, 14672), (2050486, 14672)]
def n6 : List (ℤ × ℕ) := [
  (2063958, 13472), (2075916, 11958), (2087613, 12002), (2099615, 13650), (2113265, 16795), (2130060, 16795), (2145369, 15309), (2159317, 13948),
  (2172489, 13172), (2185331, 13224), (2198555, 13224), (2211488, 12933), (2224306, 13083), (2237389, 13709), (2251098, 15362), (2266460, 16961),
  (2283421, 16961), (2298418, 14997), (2312615, 14416), (2327031, 15678), (2342709, 15678), (2357728, 15019), (2370628, 12900), (2383090, 12690)]
def n7 : List (ℤ × ℕ) := [
  (2395780, 13416), (2409196, 15206), (2424402, 17795), (2442197, 20748), (2462945, 21070), (2484015, 21070), (2503116, 19101), (2521560, 18444),
  (2539530, 18170), (2557700, 18238), (2575938, 19545), (2595483, 21859), (2617342, 21986), (2639328, 21986), (2659559, 20231), (2678521, 18962),
  (2696915, 18893), (2715808, 19369), (2735177, 20876), (2756053, 21261), (2777314, 21261), (2796930, 19616), (2815518, 19032), (2834550, 19250)]
def n8 : List (ℤ × ℕ) := [
  (2853800, 19411), (2873211, 19913), (2893124, 19913), (2912136, 19012), (2929480, 17344), (2946250, 16897), (2963147, 17362), (2980509, 18368),
  (2998877, 18368), (3016875, 18247), (3035122, 18247), (3052212, 17090), (3066109, 13897), (3077747, 11638), (3087647, 9900), (3096177, 8530),
  (3104070, 8015), (3112085, 8072), (3120157, 8822), (3128979, 10225), (3139204, 11917), (3151121, 11917), (3159824, 8703), (3166536, 6712)]
def n9 : List (ℤ × ℕ) := [
  (3171593, 5057), (3175523, 3930), (3178634, 3111), (3181283, 2649), (3183848, 2588), (3186436, 2795), (3189231, 3330), (3192561, 4214),
  (3196775, 5510), (3202285, 7309), (3209594, 9719), (3219313, 12806), (3232119, 12806), (3244693, 12574), (3254271, 9578), (3261762, 7491),
  (3267610, 5848), (3272368, 4758), (3276300, 3932), (3279645, 3345), (3282592, 2947), (3285255, 2663), (3287611, 2356), (3289710, 2099)]
def n10 : List (ℤ × ℕ) := [
  (3291738, 2028), (3293283, 2029), (3295312, 2029)]

set_option maxRecDepth 100000 in
theorem ok0 : ∀ n ∈ n0, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n0.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok1 : ∀ n ∈ n1, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n1.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok2 : ∀ n ∈ n2, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n2.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok3 : ∀ n ∈ n3, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n3.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok4 : ∀ n ∈ n4, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n4.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok5 : ∀ n ∈ n5, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n5.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok6 : ∀ n ∈ n6, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n6.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok7 : ∀ n ∈ n7, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n7.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok8 : ∀ n ∈ n8, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n8.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok9 : ∀ n ∈ n9, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n9.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok10 : ∀ n ∈ n10, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n10.all (nodeOK tabS keys) = true)

def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2 ++ (n3 ++ (n4 ++ (n5 ++ (n6 ++ (n7 ++ (n8 ++ (n9 ++ (n10))))))))))

theorem ok : ∀ n ∈ nodes, nodeOK tabS keys n = true := by
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact ok0 n hn
  · exact ok1 n hn
  · exact ok2 n hn
  · exact ok3 n hn
  · exact ok4 n hn
  · exact ok5 n hn
  · exact ok6 n hn
  · exact ok7 n hn
  · exact ok8 n hn
  · exact ok9 n hn
  · exact ok10 n hn

set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem rows : ∀ r ∈ tabS, RowOK r ∧ RowN r := by decide +kernel

set_option maxRecDepth 100000 in
theorem bounds : StepBounds (tabS.map IntWave.toCoef) constR15 := by
  refine stepBounds_of_check spans_nodes rows ok 27572407 5984769 (by decide +kernel) (by decide +kernel)
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
  all_goals norm_num [kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01, ka20, ka10, ka11, ka02, ka01, constR15]

end Num_.R15

/-- **The sixteen constants of Table R with 15 waves.** -/
theorem stepBounds_R15 : StepBounds (W15b198.tableR.map IntWave.toCoef) constR15 := by
  rw [Num_.R15.tab_eq]
  exact Num_.R15.stepBounds_split _ _ Num_.R15.isSum Num_.R15.bounds

end E99Hoop.Slim.S04
