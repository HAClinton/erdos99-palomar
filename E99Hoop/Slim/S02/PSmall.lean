module

public import E99Hoop.Slim.S02.PMain
public import E99Hoop.Cert.SmallTab
public import E99Hoop.Cert.CircSum
public import E99Hoop.Cert.GroupSound

@[expose] public section

/-!
# A layout from its parameters alone

`trigF`, `xsT`: the tables of the positions as functions. `encL`: all large tables of a layout (turns, positions, circle table) in ONE number, which a layout file lets the
elaborator compute; `decG`, `decT` read the tables from the number. `tab_R`, `tab_A`: one kernel check (`AllOK`) and that number give `TabOK`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02

open E99Hoop.PairCert

noncomputable section

/- ### The positions -/

def rowT (F A q : Nat) : Nat := catL F (mapL (fun y : Nat => digN F A (Nat.mod (Nat.mul q y) 48)) (iota 0 48))
def trigF (P : Par) : Trig :=
  (fun q : Pr => (fun A B : Nat => Trig.mk (mapL (rowT P.F A) (iota 0 5)) (mapL (rowT P.F B) (iota 0 5))
      (mapL (fun q : Nat => Nat.sub (Nat.mul (Nat.mul 2 P.tt) (rep P.F 48)) (rowT P.F B q)) (iota 0 5)))
    (rowC P.F P.tt 12 q.re q.im) (rowSn P.F P.tt 12 q.re q.im)) (quarter P.F P.tt 2 12 1)
def xsT (F : Nat) (tr : Trig) : List XRow :=
  (fun f : Nat → Nat → List Nat => mapL (fun x : Nat => XRow.mk (f (nthL 0 tr.c 1) x) (f (nthL 0 tr.s 1) x)) (iota 0 25))
    (fun A x => mapL (fun p : Nat => digN F A (Nat.mod (Nat.mul p x) 48)) (iota 0 5))

/- ### One number for all tables -/

def fG (g : List Pr) : List Nat := @List.rec Pr (fun _ => List Nat) List.nil (fun x _ ih => List.cons x.re (List.cons x.im ih)) g
def fC (c : List (List Pr)) : List Nat := @List.rec (List Pr) (fun _ => List Nat) List.nil (fun g _ ih => appL (fG g) ih) c
def fT (T : Circ) : List Nat := @List.rec (List (List Pr)) (fun _ => List Nat) List.nil (fun c _ ih => appL (fC c) ih) T

/-- The row number `s` of `w` bits. -/
def cutR (w x s : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul w s)) (Nat.sub (Nat.pow 2 w) 1)
def dG (w x n s : Nat) : List Pr := @Nat.rec (fun _ => Nat → List Pr) (fun _ => List.nil) (fun _ ih s => List.cons (Pr.mk (cutR w x s) (cutR w x (Nat.add s 1))) (ih (Nat.add s 2))) n s
def dC (w x : Nat) (z : List Nat) (s : Nat) : List (List Pr) :=
  @List.rec Nat (fun _ => Nat → List (List Pr)) (fun _ => List.nil) (fun a _ ih s => List.cons (dG w x a s) (ih (Nat.add s (Nat.mul 2 a)))) z s
def dT (w x : Nat) (z : List Nat) (n s : Nat) : Circ :=
  @Nat.rec (fun _ => Nat → Circ) (fun _ => List.nil) (fun _ ih s => List.cons (dC w x z s) (ih (Nat.add s (Nat.mul 2 (sumL z))))) n s

theorem fG_eq (g : List Pr) : fG g = g.flatMap fun v => [v.re, v.im] := by
  induction g with
  | nil => rfl
  | cons v g ih => rw [List.flatMap_cons, ← ih]; rfl
theorem fC_eq (c : List (List Pr)) : fC c = c.flatMap fG := by
  induction c with
  | nil => rfl
  | cons g c ih => rw [List.flatMap_cons, ← ih, ← appL_eq]; rfl
theorem fT_eq (T : Circ) : fT T = T.flatMap fC := by
  induction T with
  | nil => rfl
  | cons c T ih => rw [List.flatMap_cons, ← ih, ← appL_eq]; rfl
theorem fG_len (g : List Pr) : (fG g).length = 2 * g.length := by
  induction g with
  | nil => rfl
  | cons v g ih => show (fG g).length + 1 + 1 = 2 * (g.length + 1); omega
theorem fC_len (c : List (List Pr)) : (fC c).length = 2 * sumL (c.map List.length) := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    show (appL (fG g) (fC c)).length = 2 * (g.length + sumL (c.map List.length))
    rw [appL_eq, List.length_append, fG_len, ih, mul_add]

/-- The rows `s, s + 1, …` of `x` are `l`. -/
def St (w x s : ℕ) (l : List ℕ) : Prop := mapL (cutR w x) (iota s l.length) = l

theorem st_app {w x : ℕ} : ∀ (l m : List ℕ) (s : ℕ), St w x s (l ++ m) → St w x s l ∧ St w x (s + l.length) m
  | [], _, _, h => ⟨rfl, h⟩
  | a :: l, m, s, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj (h : cutR w x s :: mapL (cutR w x) (iota (s + 1) (l ++ m).length) = a :: (l ++ m))
    obtain ⟨i1, i2⟩ := st_app l m (s + 1) h2
    refine ⟨congrArg₂ List.cons h1 i1, ?_⟩
    rw [List.length_cons, show s + (l.length + 1) = s + 1 + l.length by omega]
    exact i2

theorem st_cat {w x z : ℕ} : ∀ (l : List ℕ) (s : ℕ), x >>> (w * s) = catL w (l ++ [z]) → (∀ a ∈ l, a < 2 ^ w) → St w x s l ∧ x >>> (w * (s + l.length)) = z
  | [], s, h, _ => ⟨rfl, by simpa [catL_cons, catL_nil] using h⟩
  | a :: l, s, h, hb => by
    have ha := hb a List.mem_cons_self
    rw [List.cons_append, catL_cons] at h
    have h1 : cutR w x s = a := by
      show (x >>> (w * s)) &&& (2 ^ w - 1) = a
      rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have h2 : x >>> (w * (s + 1)) = catL w (l ++ [z]) := by
      rw [Nat.mul_succ, Nat.shiftRight_add, h, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
    obtain ⟨i1, i2⟩ := st_cat l (s + 1) h2 fun b hb' => hb b (List.mem_cons_of_mem _ hb')
    exact ⟨congrArg₂ List.cons h1 i1, by rw [List.length_cons, show s + (l.length + 1) = s + 1 + l.length by omega]; exact i2⟩

theorem dG_eq {w x : ℕ} : ∀ (g : List Pr) (s : ℕ), St w x s (fG g) → dG w x g.length s = g
  | [], _, _ => rfl
  | ⟨a, b⟩ :: g, s, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj (h : cutR w x s :: cutR w x (s + 1) :: mapL (cutR w x) (iota (s + 2) (fG g).length) = a :: b :: fG g)
    obtain ⟨h3, h4⟩ := List.cons.inj h2
    exact congrArg₂ List.cons (congrArg₂ Pr.mk h1 h3) (dG_eq g (s + 2) h4)
theorem dC_eq {w x : ℕ} : ∀ (c : List (List Pr)) (s : ℕ), St w x s (fC c) → dC w x (c.map List.length) s = c
  | [], _, _ => rfl
  | g :: c, s, h => by
    rw [show fC (g :: c) = fG g ++ fC c from appL_eq _ _] at h
    obtain ⟨i, j⟩ := st_app _ _ _ h
    rw [fG_len] at j
    exact congrArg₂ List.cons (dG_eq g s i) (dC_eq c _ j)
theorem dT_eq {w x : ℕ} {z : List ℕ} : ∀ (T : Circ) (s : ℕ), (∀ c ∈ T, c.map List.length = z) → St w x s (fT T) → dT w x z T.length s = T
  | [], _, _, _ => rfl
  | c :: T, s, hz, h => by
    have e := hz c List.mem_cons_self
    rw [show fT (c :: T) = fC c ++ fT T from appL_eq _ _] at h
    obtain ⟨i, j⟩ := st_app _ _ _ h
    rw [fC_len, e] at j
    have k := dC_eq c s i
    rw [e] at k
    exact congrArg₂ List.cons k (dT_eq T _ (fun c hc => hz c (List.mem_cons_of_mem _ hc)) j)

/-- The rows of a table that holds small digits are small, and its groups have the right sizes. -/
theorem circ_small {P : Par} (hP : P.Good) {W : List (List PairCert.Wave)} (h5 : W.length = 5) {T : Circ} {td : Dig} (h : CircHolds P W T td) (hb : CircBd P W td) :
    ∀ c ∈ T, c.map List.length = W.map List.length ∧ ∀ g ∈ c, ∀ v ∈ g, v.re < 2 ^ (P.F * P.n) ∧ v.im < 2 ^ (P.F * P.n) := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
  have hr' : r < P.mm := h.1 ▸ hr
  obtain ⟨L, H⟩ := h.2 r hr'
  rw [List.getD_eq_getElem _ _ hr] at L H
  constructor
  · refine List.ext_getElem (by rw [List.length_map, List.length_map, L, h5]) fun p h1 h2 => ?_
    rw [List.length_map] at h1 h2
    have := (H p (by omega)).1
    rw [List.getD_eq_getElem _ _ h1, waveNum, List.getD_eq_getElem _ _ h2] at this
    rw [List.getElem_map, List.getElem_map, this]
  · intro g hg v hv
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hg
    have hp' : p < 5 := L ▸ hp
    obtain ⟨L2, H2⟩ := H p hp'
    rw [List.getD_eq_getElem _ _ hp] at L2 H2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hi' : i < waveNum W p := L2 ▸ hi
    obtain ⟨u1, u2⟩ := H2 i hi'
    rw [List.getD_eq_getElem _ _ hi] at u1 u2
    have hF : (2 : ℤ) * 2 ^ P.sm < 2 ^ P.F := by
      have := hP.smsw
      rw [← pow_succ']
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have key : ∀ j < P.n, |(td r p i j).1| < 2 ^ P.sm ∧ |(td r p i j).2| < 2 ^ P.sm := fun j hj => by
      have h0 := hb r hr' j hj
      have h1 := Finset.single_le_sum (f := fun i => |(td r p i j).1| + |(td r p i j).2|) (fun _ _ => by positivity) (Finset.mem_range.2 hi')
      have h2 := Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum W p), (|(td r p i j).1| + |(td r p i j).2|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_range.2 hp')
      have h3 := abs_nonneg (td r p i j).1
      have h4 := abs_nonneg (td r p i j).2
      have h5 : (0 : ℤ) < 2 ^ P.sm := by positivity
      constructor <;> linarith
    exact ⟨u1.lt (fun j hj => by have := (abs_lt.1 (key j hj).1).1; linarith) fun j hj => by have := (abs_lt.1 (key j hj).1).2; linarith,
      u2.lt (fun j hj => by have := (abs_lt.1 (key j hj).2).1; linarith) fun j hj => by have := (abs_lt.1 (key j hj).2).2; linarith⟩

/- ### Layouts -/

/-- What a layout is: `P`, the parameters `Q`, `k` of the computation, `12·2^J` turns in quarters of `m` blocks of `b`, `M`, `M'` terms of the series for `P`, `Q`; `en/ed`, `rest`: the errors. -/
structure Lay where
  P : Par
  Q : Par
  k : CP
  J : Nat
  b : Nat
  m : Nat
  M : Nat
  M' : Nat
  en : Nat
  ed : Nat
  rest : Nat

/-- Class c: digits of 64 bits, `L = 7`. -/
def layC (J rest : Nat) : Lay :=
  ⟨⟨64, 32, 3 * 2 ^ (J - 3), 30, 24, 28, 20, 54586, 30, 7, 11⟩, ⟨128, 32, 3 * 2 ^ (J - 3), 60, 10, 61, 34, 1024, 62, 7, 11⟩, ⟨64, 32, 12, 50, 58, 50, 64, 64, 30⟩,
    J, 16, 3 * 2 ^ (J - 4), 5, 9, 4, 25, rest⟩
/-- Class f: digits of 128 bits. -/
def layF (L J rest : Nat) : Lay :=
  ⟨⟨128, 32, 3 * 2 ^ (J - 3), 62, 50, 60, 39, 274877906944, 61, L, 40⟩, ⟨192, 32, 3 * 2 ^ (J - 3), 96, 10, 89, 68, 1024, 90, L, 40⟩,
    ⟨96, 32, 3 * 2 ^ (L - 5), 88, 89 + L, 75, 93, 128, 62⟩, J, 16, 3 * 2 ^ (J - 4), 10, 12, 1, 2, rest⟩

variable (l : Lay) (gs : List (List PairCert.Wave))

/-- The tables of `P` and those of the computation. -/
def Lay.G : Glob := globF l.P l.J l.b l.m l.M (trigF l.P) gs
def Lay.H : Glob := globF l.Q l.J l.b l.m l.M' (Trig.mk List.nil List.nil List.nil) gs

/-- **All large tables in one number.** -/
def encL (T : List IntWave) : Nat :=
  (fun (w : Nat) (G : Glob) => catL w (appL G.tr.c (appL G.tr.s (appL G.tr.s' (List.cons (catL (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))
    (List.cons G.sinT (List.cons G.cosT (fT (circF l.Q l.k (l.H gs) (groupsI T)))))) List.nil))))) (Nat.mul l.P.F 48) (l.G gs)

/-- The small tables from the number. -/
def decG (y : Nat) : Glob :=
  (fun (w v z : Nat) (G : Glob) => Glob.mk (cutR v z 0) (cutR v z 1) G.cs G.sn G.cl G.sl G.one G.zero
      (Trig.mk (mapL (cutR w y) (iota 0 5)) (mapL (cutR w y) (iota 5 5)) (mapL (cutR w y) (iota 10 5))) G.groups)
    (Nat.mul l.P.F 48) (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (Nat.shiftRight y (Nat.mul (Nat.mul l.P.F 48) 15)) (l.G gs)
/-- The circle table from the number. -/
def decT (y : Nat) : Circ :=
  dT (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (Nat.shiftRight y (Nat.mul (Nat.mul l.P.F 48) 15)) [3, 6, 7, 4, 1] (Nat.div (Nat.mul 12 (Nat.pow 2 l.P.L)) (Nat.mul l.P.c l.P.nc)) 2

/-- The conditions on the parameters. -/
abbrev NumOK (Q : Par) (k : CP) (P : Par) : Prop :=
  (6 ∣ Q.n ∧ Q.L ≤ 20 ∧ Q.su ≤ 90 ∧ k.b0 * k.m0 = 3 * 2 ^ Q.L ∧ 0 < k.b0 ∧ k.b0 ≤ 448 ∧ k.s + 2 ≤ k.F0 ∧ k.s ≤ 100 ∧ k.bc = k.s + Q.L + 1 ∧ 1 ≤ k.t ∧ k.t ≤ k.a + k.s + 21 ∧ 20 ≤ k.sm ∧
    Q.L + k.sg ≤ Q.sm + 4 ∧ Q.sm + 3 + k.t ≤ Q.F ∧ Q.sx + k.sg = k.sm + 1 + Q.sm ∧ k.sm + 5 ≤ k.sg ∧ k.sm + Q.L + 12 ≤ Q.se ∧ k.sm + 2 * Q.L + 4 ≤ k.s ∧ k.sm + Q.L + 3 ≤ k.a ∧
    Q.sx + 13 ≤ Q.se ∧ Q.sx + 5 ≤ k.F ∧ k.F * (Q.c + 1) ≤ 48 * Q.F ∧ k.sm ≤ Q.sx) ∧ k.sm ≤ 62 ∧ P.F = k.F ∧ P.sm = k.sm ∧ P.c = Q.c ∧ P.nc = Q.nc ∧ P.L = Q.L

/-- **The kernel check of a layout.** -/
abbrev AllOK (cn : KConst) (a10 : Nat) : Prop :=
  smallOK l.P cn a10 (l.G gs) (xsT l.P.F (trigF l.P)) l.M l.J l.b l.m l.en l.ed l.rest = true ∧ powOK l.Q (l.H gs) l.M' l.J l.b l.m = true ∧ goodOK l.Q = true ∧ NumOK l.Q l.k l.P ∧
    allL (fun x : Nat => Nat.blt x (Nat.pow 2 (Nat.mul l.P.F 48))) (appL (l.G gs).tr.c (appL (l.G gs).tr.s (l.G gs).tr.s')) = true ∧
      Nat.blt (l.G gs).sinT (Nat.pow 2 (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))) = true ∧ Nat.blt (l.G gs).cosT (Nat.pow 2 (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))) = true

variable {l} {gs}

theorem tab_of {T : List IntWave} {C : StepConst} {cn : KConst} {a10 : ℕ} (hcn : cn.Is C) (h10 : C.a10 = (a10 : ℝ) / 1000) (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK w)
    (hWs : WavesOK (groupsW T)) (hS : ∀ β : ℝ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (hgs : wavesOf (groupsW T) = gs)
    (hz : gs.map List.length = [3, 6, 7, 4, 1]) (h : AllOK l gs cn a10) {y : ℕ} (hy : encL l gs T = y) {eT : ℝ} (he : eT = (l.en : ℝ) / l.ed) :
    TabOK T C l.P (decG l gs y) (decT l y) (xsT l.P.F (decG l gs y).tr) eT (3 / 10) l.rest := by
  obtain ⟨h1, h2, h3, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩, c1, c2⟩, b1, b2, b3⟩ := h
  have hQ := good_of h3
  have hP : l.P.Good := by
    simp only [smallOK, Bool.and_eq_true] at h1
    exact good_of h1.1.1.1
  obtain ⟨td, d1, d2, d3⟩ := circF_sound hT hWs hS ⟨hQ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩ c1 (pow_of hQ h2)
    (show (l.H gs).groups = wavesOf (groupsW T) from hgs.symm) c2
  rw [hgs] at d1 d2
  have hs := circ_small hP (by simpa using congrArg List.length hz) d1 d2
  rw [hz] at hs
  generalize hU : circF l.Q l.k (l.H gs) (groupsI T) = U at d1 hs
  have h0 : y >>> (l.P.F * 48 * 0) = catL (l.P.F * 48) (((l.G gs).tr.c ++ ((l.G gs).tr.s ++ (l.G gs).tr.s')) ++ [catL (l.P.F * l.P.n) ((l.G gs).sinT :: (l.G gs).cosT :: fT U)]) := by
    rw [mul_zero, Nat.shiftRight_zero, ← hy, ← hU, List.append_assoc, List.append_assoc, ← appL_eq, ← appL_eq, ← appL_eq]
    rfl
  obtain ⟨u1, u2⟩ := st_cat _ 0 h0 fun a ha => by
    rw [allL_eq, List.all_eq_true, appL_eq, appL_eq] at b1
    exact Nat.blt_eq.mp (b1 a ha)
  obtain ⟨v1, v2⟩ := st_app _ _ _ u1
  obtain ⟨v2, v3⟩ := st_app _ _ _ v2
  replace u2 : y >>> (l.P.F * 48 * 15) = _ := u2
  have h0' : (y >>> (l.P.F * 48 * 15)) >>> (l.P.F * l.P.n * 0) = catL (l.P.F * l.P.n) (((l.G gs).sinT :: (l.G gs).cosT :: fT U) ++ [0]) := by
    rw [mul_zero, Nat.shiftRight_zero, u2, catL_append]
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
  have eT : decT l y = U := by
    have := dT_eq U 2 (fun c hc => (hs c hc).1) x3
    rw [d1.1] at this
    exact this
  have eG : decG l gs y = l.G gs := by
    have key : ∀ (G : Glob) {a b : ℕ} {c s s' : List ℕ}, a = G.sinT → b = G.cosT → c = G.tr.c → s = G.tr.s → s' = G.tr.s' →
        Glob.mk a b G.cs G.sn G.cl G.sl G.one G.zero ⟨c, s, s'⟩ G.groups = G := by
      rintro G _ _ _ _ _ rfl rfl rfl rfl rfl
      rfl
    exact key (l.G gs) x1 x2 v1 v2 v3
  rw [eG, eT]
  exact tabOK_of hcn h10 he hgs.symm h1 ⟨td, by rw [show (l.G gs).groups = gs from rfl]; exact ⟨d1, d2, d3⟩⟩ fun i => hS _

/-- The waves of the two tables for the kernel. -/
def gR : List (List PairCert.Wave) :=
  [[⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩], [⟨0, true⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨2, false⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩, ⟨4, true⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩], [⟨2, true⟩]]
def gA : List (List PairCert.Wave) :=
  [[⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨1, false⟩, ⟨4, true⟩, ⟨2, false⟩], [⟨2, true⟩, ⟨1, true⟩, ⟨3, true⟩, ⟨0, true⟩], [⟨2, true⟩]]

theorem tab_R (h : AllOK l gR kR 859) {y : ℕ} (hy : encL l gR tableR = y) {eT : ℝ} (he : eT = (l.en : ℝ) / l.ed) :
    TabOK tableR constR l.P (decG l gR y) (decT l y) (xsT l.P.F (decG l gR y).tr) eT (3 / 10) l.rest :=
  tab_of kR_is (by norm_num [constR]) (by decide +kernel) wavesOK_R CT.gsum_R wavesOf_R rfl h hy he
theorem tab_A (h : AllOK l gA kA 772) {y : ℕ} (hy : encL l gA tableA = y) {eT : ℝ} (he : eT = (l.en : ℝ) / l.ed) :
    TabOK tableA constA l.P (decG l gA y) (decT l y) (xsT l.P.F (decG l gA y).tr) eT (3 / 10) l.rest :=
  tab_of kA_is (by norm_num [constA]) (by decide +kernel) wavesOK_A CT.gsum_A wavesOf_A rfl h hy he

end

end E99Hoop.Slim.S02
