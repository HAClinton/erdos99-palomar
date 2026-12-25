module

public import E99Hoop.Slim.S02.LevS
public import E99Hoop.Slim.S02.PSmall
public import E99Hoop.Slim.S02.KBnd
public import E99Hoop.Slim.S02.KMain

@[expose] public section

/-!
# A layout of the level design from its parameters alone

`encK`: the turns and the circle table of a layout in ONE number, which a layout file lets the elaborator compute; `decK`, `decC` read them from the number. `tabL_R`, `tabL_A`: one
kernel check (`OKK`) and that number give `Lev.TabL` for the tables with 15 waves changed by `s24`. Modelled on `PSmall`; the tables of the 48 positions are gone.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

noncomputable section

/-- Digits of 64 bits, `L = 7`, `12·2^J` turns. -/
def layL (J : Nat) : Lay :=
  ⟨⟨64, 32, 3 * 2 ^ (J - 3), 30, 24, 28, 26, 1024, 30, 7, 11⟩, ⟨128, 32, 3 * 2 ^ (J - 3), 60, 10, 61, 34, 1024, 62, 7, 11⟩, ⟨64, 32, 12, 50, 58, 50, 64, 64, 30⟩,
    J, 16, 3 * 2 ^ (J - 4), 5, 9, 0, 1, 0⟩

variable (l : Lay) (K : List Nat) (gs : List (List PairCert.Wave))

/-- The small tables of `P` and those of the computation, without positions. -/
def gP : Glob := globF l.P l.J l.b l.m l.M (Trig.mk List.nil List.nil List.nil) gs

/-- **All large tables in one number.** -/
def encK (T : List IntWave) : Nat :=
  (fun G : Glob => catL (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (List.cons G.sinT (List.cons G.cosT (fT (circK K l.Q l.k (l.H gs) (groupsI T)))))) (gP l gs)

/-- The small tables from the number. -/
def decK (y : Nat) : Glob :=
  (fun (v : Nat) (G : Glob) => Glob.mk (cutR v y 0) (cutR v y 1) G.cs G.sn G.cl G.sl G.one G.zero G.tr G.groups) (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (gP l gs)
/-- The circle table from the number; `z`: the sizes of the groups. -/
def decC (z : List Nat) (y : Nat) : Circ :=
  dT (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) y z (Nat.div (Nat.mul 12 (Nat.pow 2 l.P.L)) (Nat.mul l.P.c l.P.nc)) 2

/-- **The kernel check of a layout.** -/
abbrev OKK : Prop :=
  goodOK l.P = true ∧ powOK l.P (gP l gs) l.M l.J l.b l.m = true ∧ powOK l.Q (l.H gs) l.M' l.J l.b l.m = true ∧ goodOK l.Q = true ∧ NumOK l.Q l.k l.P ∧
    Nat.blt (gP l gs).sinT (Nat.pow 2 (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))) = true ∧ Nat.blt (gP l gs).cosT (Nat.pow 2 (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))) = true ∧
      2560000 ≤ 2 ^ l.P.su

variable {l} {K} {gs}

theorem tabL_of {s : List ℤ} {T : List IntWave} {g : ℝ} {z : List ℕ} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK K s w) (hWs : WavesOK (groupsC s T)) (hg0 : 0 ≤ g)
    (hg : g ≤ 3 / 10) (hS : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ g) (hgs : wavesOf (groupsC s T) = gs) (hG : Lev.GrpOK gs)
    (hz : gs.map List.length = z) (h : OKK l gs) {y : ℕ} (hy : encK l K gs T = y) : Lev.TabL (groupsC s T) l.P (decK l gs y) (decC l z y) g := by
  obtain ⟨h0, h1, h2, h3, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩, c1, c2⟩, b2, b3, b4⟩ := h
  have hQ := good_of h3
  have hP := good_of h0
  obtain ⟨td, d1, d2, d3⟩ := circK_sound hT hWs (fun β => (hS β).trans hg)
    ⟨hQ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩ c1 (pow_of hQ h2)
    (show (l.H gs).groups = wavesOf (groupsC s T) from hgs.symm) c2
  rw [hgs] at d1 d2
  have hs := circ_small hP hG.len d1 d2
  rw [hz] at hs
  generalize hU : circK K l.Q l.k (l.H gs) (groupsI T) = U at d1 hs
  have h0' : y >>> (l.P.F * l.P.n * 0) = catL (l.P.F * l.P.n) (((gP l gs).sinT :: (gP l gs).cosT :: fT U) ++ [0]) := by
    have e : encK l K gs T = catL (l.P.F * l.P.n) ((gP l gs).sinT :: (gP l gs).cosT :: fT U) := by
      rw [← hU]
      rfl
    rw [mul_zero, Nat.shiftRight_zero, ← hy, e, catL_append]
    simp [catL_cons, catL_nil]
  obtain ⟨x1, -⟩ := st_cat _ 0 h0' fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Nat.blt_eq.mp b2
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Nat.blt_eq.mp b3
    simp only [fT_eq, fC_eq, fG_eq, List.mem_flatMap] at ha
    obtain ⟨c, hc, g, hg, v, hv, ha⟩ := ha
    obtain ⟨k1, k2⟩ := (hs c hc).2 g hg v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  obtain ⟨x1, x2⟩ := List.cons.inj x1
  obtain ⟨x2, x3⟩ := List.cons.inj x2
  have eT : decC l z y = U := by
    have := dT_eq U 2 (fun c hc => (hs c hc).1) x3
    rw [d1.1] at this
    exact this
  have eG : decK l gs y = gP l gs := by
    have key : ∀ (G : Glob) {a b : ℕ}, a = G.sinT → b = G.cosT → Glob.mk a b G.cs G.sn G.cl G.sl G.one G.zero G.tr G.groups = G := by
      rintro G _ _ rfl rfl
      rfl
    exact key (gP l gs) x1 x2
  rw [eG, eT]
  refine ⟨hP, hWs, hgs.symm, (by rw [hgs]; exact hG), ⟨l.M, pow_of hP h1⟩, ⟨td, ?_, ?_, d3⟩, fun i => hS _, ⟨hg0, hg.trans (by norm_num)⟩, ?_⟩
  · exact d1
  · exact d2
  · rw [le_div_iff₀ (by norm_num)]
    have b5 : ((2560000 : ℕ) : ℝ) ≤ ((2 ^ l.P.su : ℕ) : ℝ) := Nat.cast_le.2 b4
    push_cast at b5
    linarith

/- ### The two tables -/

/-- The sums of `s24`. -/
def K24 : List Nat := [11000634, 10888660, 10575194, 10086614]

theorem wavesOK_of {s : List ℤ} {T : List IntWave} (h : ∀ p < 5, ((groupsI T).getD p []).length ≤ 9 ∧ ∀ r ∈ (groupsI T).getD p [], r.p = (p : ℤ) ∧ r.q.natAbs ≤ 4) :
    WavesOK (groupsC s T) := by
  refine ⟨by simp [groupsC, groupsI], fun p hp => ?_⟩
  rw [groupsC_getD, List.length_map]
  refine ⟨(h p hp).1, fun w hw => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact (h p hp).2 r hr

theorem wavesOf_groupsC (s : List ℤ) (T : List IntWave) : wavesOf (groupsC s T) =
    ((groupsI T).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))).map fun g : List (ℕ × Bool) =>
      g.map fun x : ℕ × Bool => (⟨x.1, x.2⟩ : PairCert.Wave) := by
  simp only [wavesOf, groupsC, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- The waves of the two tables for the kernel. -/
def wR : List (List PairCert.Wave) :=
  [[⟨1, true⟩, ⟨2, true⟩], [⟨0, true⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨2, false⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨2, true⟩], []]
def wA : List (List PairCert.Wave) :=
  [[⟨1, true⟩, ⟨2, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨1, false⟩], [⟨2, true⟩, ⟨1, true⟩], []]

theorem wavesOf_R : wavesOf (groupsC s24 W15b198.tableR) = wR := by
  have h : ((groupsI W15b198.tableR).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))) =
      [[(1, true), (2, true)], [(0, true), (1, true), (1, false), (2, true), (2, false), (3, true)], [(1, true), (0, true), (2, true), (1, false), (3, true)], [(1, true), (2, true)], []] := by
    decide +kernel
  rw [wavesOf_groupsC, h]
  rfl
theorem wavesOf_A : wavesOf (groupsC s24 W15b198.tableA) = wA := by
  have h : ((groupsI W15b198.tableA).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))) =
      [[(1, true), (2, true)], [(1, true), (0, true), (2, true), (1, false), (3, true), (2, false)], [(1, true), (2, true), (0, true), (3, true), (1, false)], [(2, true), (1, true)], []] := by
    decide +kernel
  rw [wavesOf_groupsC, h]
  rfl

theorem grp_R : Lev.GrpOK wR := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem grp_A : Lev.GrpOK wA := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Table R:** one kernel check and one number. -/
theorem tabL_R (h : OKK l wR) {y : ℕ} (hy : encK l K24 wR W15b198.tableR = y) : Lev.TabL (groupsC s24 W15b198.tableR) l.P (decK l wR y) (decC l [2, 6, 5, 2, 0] y) (29 / 100) :=
  tabL_of (by decide +kernel) (wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) KBnd.gsum24_R wavesOf_R grp_R rfl h hy
/-- **Table A.** -/
theorem tabL_A (h : OKK l wA) {y : ℕ} (hy : encK l K24 wA W15b198.tableA = y) : Lev.TabL (groupsC s24 W15b198.tableA) l.P (decK l wA y) (decC l [2, 6, 5, 2, 0] y) (29 / 100) :=
  tabL_of (by decide +kernel) (wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) KBnd.gsum24_A wavesOf_A grp_A rfl h hy

/-- `ChBounds` for `LevRoom`. -/
theorem ch_R : ChBounds (groupsC s24 W15b198.tableR).flatten constR15N24 (233 / 100) := KBnd.ch24_R
theorem ch_A : ChBounds (groupsC s24 W15b198.tableA).flatten constA15N24 (233 / 100) := KBnd.ch24_A

end

end E99Hoop.Slim.S02.Kn
