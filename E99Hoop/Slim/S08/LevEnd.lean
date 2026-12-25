module

public import E99Hoop.Slim.S04.Asm
public import E99Hoop.Slim.S04.Tab24
public import E99Hoop.Slim.S02.KRoom

@[expose] public section

/-!
# The end of the level design

From the kernel's theorems `panOK … = true` to `ExistsWave 0.198`. The kernel function works on the waves in groups by `p`, each brought to `p ≥ 0` (`Kn.groupsC`), not in
the order of the table; `holds_groups`: that is the same, as `k` and `-k` (with conjugated coefficients) give the same step.

* `HoldL s N T ps`: the panels `ps` hold for the table `T` changed by `s`, on `N × N` positions; `HoldL.append`; `holdL_of_panOK`: from `panOK`;
* `holdL_R`, `holdL_A`: the same with the layouts `layL J` on 24 positions a side (`J = 4, 5, 6`), nothing open but `PanStmt2`;
* `CertK`: all that the kernel has to check for one table; `existsWave_of_certK`: two of them give `ExistsWave 0.198`.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05

namespace E99Hoop.Slim.S08.LevEnd

open E99Hoop.Slim.S02.Lev (TabL LevRoom PanStmt2 panOK LP)

noncomputable section

/- ### The order of the waves -/

theorem stepU_groups (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (t : ℝ) (y : ℝ²) :
    stepU (S02.Kn.groupsC s T).flatten t y = stepU ((T.map IntWave.toCoef).map (chg s)) t y :=
  S02.KBnd.sum_gC s hT (fun w : WaveCoef => (w.W (e t) * w.E y).re) fun w => by
    rw [WaveCoef.W_conjNeg, WaveCoef.E_conjNeg, ← map_mul, Complex.conj_re]

theorem holds_groups (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (p : Pan) (N : ℕ) (h : p.Holds (S02.Kn.groupsC s T).flatten N) :
    p.Holds ((T.map IntWave.toCoef).map (chg s)) N := by
  have hG : Gs (S02.Kn.groupsC s T).flatten = Gs ((T.map IntWave.toCoef).map (chg s)) := by
    funext O R u v
    simp only [Gs, sideVal, stepU_groups s hT]
  have hL : fL (S02.Kn.groupsC s T).flatten = fL ((T.map IntWave.toCoef).map (chg s)) := by
    funext O α t x y
    simp only [fL, hG]
  unfold Pan.Holds LevelTests TestsAt testVal fI at h ⊢
  rwa [hL] at h

/- ### Lists of panels -/

/-- The panels hold for the table `T` changed by `s`, on `N × N` positions. -/
def HoldL (s : List ℤ) (N : ℕ) (T : List IntWave) (ps : List Pan) : Prop := ∀ p ∈ ps, p.Holds ((T.map IntWave.toCoef).map (chg s)) N

theorem HoldL.nil {s : List ℤ} {N : ℕ} {T : List IntWave} : HoldL s N T [] := fun _ h => absurd h List.not_mem_nil

theorem HoldL.append {s : List ℤ} {N : ℕ} {T : List IntWave} {a b : List Pan} (ha : HoldL s N T a) (hb : HoldL s N T b) : HoldL s N T (a ++ b) :=
  fun p hp => (List.mem_append.1 hp).elim (ha p) (hb p)

/-- Some of the panels, in any order. -/
theorem HoldL.sub {s : List ℤ} {N : ℕ} {T : List IntWave} {a b : List Pan} (ha : HoldL s N T a) (hb : ∀ p ∈ b, p ∈ a) : HoldL s N T b :=
  fun p hp => ha p (hb p hp)

/-- **From a kernel theorem to its panels**, any layout and any grid of positions. -/
theorem holdL_of_panOK (pan2 : PanStmt2) {s : List ℤ} {T : List IntWave} (hp : GroupPerm T) {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : LP}
    (hT : TabL (S02.Kn.groupsC s T) P G circ gs) (hR : LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) {N : ℕ} (hN : 2 * l.H = N) {ps : List Pan}
    (hn : ∀ p ∈ ps, p.n = P.n) (h : panOK P l G circ ps = true) : HoldL s N T ps := fun p hq => by
  subst hN
  exact holds_groups s hp p _ (pan2 _ P G circ C D1 gs l ps hT hR h p hq (hn p hq))

/-- **Table R, 24 positions a side**, 192, 384 or 768 turns. -/
theorem holdL_R (pan2 : PanStmt2) {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) {G : Glob} {circ : Circ}
    (hT : TabL (S02.Kn.groupsC s24 W15b198.tableR) (S02.Kn.layL J).P G circ (29 / 100)) {ps : List Pan} (hn : ∀ p ∈ ps, p.n = (S02.Kn.layL J).P.n)
    (h : panOK (S02.Kn.layL J).P S02.Kn.lpL G circ ps = true) : HoldL s24 24 W15b198.tableR ps :=
  holdL_of_panOK pan2 S02.KBnd.perm_R hT (S02.Kn.levRoom_R hJ) rfl hn h

/-- **Table A, 24 positions a side**, 192, 384 or 768 turns. -/
theorem holdL_A (pan2 : PanStmt2) {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) {G : Glob} {circ : Circ}
    (hT : TabL (S02.Kn.groupsC s24 W15b198.tableA) (S02.Kn.layL J).P G circ (29 / 100)) {ps : List Pan} (hn : ∀ p ∈ ps, p.n = (S02.Kn.layL J).P.n)
    (h : panOK (S02.Kn.layL J).P S02.Kn.lpL G circ ps = true) : HoldL s24 24 W15b198.tableA ps :=
  holdL_of_panOK pan2 S02.KBnd.perm_A hT (S02.Kn.levRoom_A hJ) rfl hn h

/- ### One table -/

/-- **What the kernel checks for a table**: the panels `l₁` on 24, `l₂` on 32 positions a side, `sw₁`, `sw₂` those that are used with `b₁` and `b₂` exchanged as well; the
errors of all of them; the covering `Tr` with the records of all panels, `w` the width at the tip. -/
structure CertK (T : List IntWave) (K : LConst) (cn₁ cn₂ : KConst) (l₁ l₂ sw₁ sw₂ : List PanE) (w : ℕ) (Tr : LvT) (R : List Rec) : Prop where
  h₁ : HoldL s24 24 T (l₁.map PanE.p)
  h₂ : HoldL s32 32 T (l₂.map PanE.p)
  hw₁ : HoldL s24 24 T (sw₁.map PanE.p)
  hw₂ : HoldL s32 32 T (sw₂.map PanE.p)
  e₁ : errsB cn₁ l₁ = true
  e₂ : errsB cn₂ l₂ = true
  f₁ : errsB cn₁ sw₁ = true
  f₂ : errsB cn₂ sw₂ = true
  recs : R = l₁.map PanE.toRec ++ (l₂.map PanE.toRec ++ ((sw₁.map PanE.toRec ++ sw₂.map PanE.toRec).map Rec.swap))
  tip : tipRB K w R = true
  cov : covB K w R Tr 0 1048576 0 1572864 0 1572864 = true

theorem HoldL.of_map {s : List ℤ} {N : ℕ} {T : List IntWave} {l : List PanE} (h : HoldL s N T (l.map PanE.p)) :
    ∀ e ∈ l, e.p.Holds ((T.map IntWave.toCoef).map (chg s)) N := fun e he => h e.p (List.mem_map.2 ⟨e, he, rfl⟩)

theorem grid24_R : GridOK (W15b198.tableR.map IntWave.toCoef) s24 24 constR15N24 kR15N24 := ⟨le_of_eq s24_length, kb_s24_pos, deg_R15, norm_R15, four_R15N24, kR15N24_is⟩
theorem grid32_R : GridOK (W15b198.tableR.map IntWave.toCoef) s32 32 constR15N32 kR15N32 := ⟨le_of_eq s32_length, kb_s32_pos, deg_R15, norm_R15, four_R15N32, kR15N32_is⟩
theorem grid24_A : GridOK (W15b198.tableA.map IntWave.toCoef) s24 24 constA15N24 kA15N24 := ⟨le_of_eq s24_length, kb_s24_pos, deg_A15, norm_A15, four_A15N24, kA15N24_is⟩
theorem grid32_A : GridOK (W15b198.tableA.map IntWave.toCoef) s32 32 constA15N32 kA15N32 := ⟨le_of_eq s32_length, kb_s32_pos, deg_A15, norm_A15, four_A15N32, kA15N32_is⟩

/-- **Table R:** the certificate from the kernel's checks. -/
theorem sorted_R {l₁ l₂ sw₁ sw₂ : List PanE} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertK W15b198.tableR lR15 kR15N24 kR15N32 l₁ l₂ sw₁ sw₂ w Tr R) :
    SortedCert W15b198.phiR :=
  sortedCert_of_panels lR15_is stepBounds_R15 good_R15 claimSymm_R15 grid24_R grid32_R c.h₁.of_map c.h₂.of_map c.hw₁.of_map c.hw₂.of_map c.e₁ c.e₂ c.f₁ c.f₂ c.recs c.tip c.cov

/-- **Table A.** -/
theorem sorted_A {l₁ l₂ sw₁ sw₂ : List PanE} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertK W15b198.tableA lA15 kA15N24 kA15N32 l₁ l₂ sw₁ sw₂ w Tr R) :
    SortedCert W15b198.phiA :=
  sortedCert_of_panels lA15_is stepBounds_A15 good_A15 claimSymm_A15 grid24_A grid32_A c.h₁.of_map c.h₂.of_map c.hw₁.of_map c.hw₂.of_map c.e₁ c.e₂ c.f₁ c.f₂ c.recs c.tip c.cov

/-- **The end:** what the kernel checks for the two tables gives wave functions with the floor `0.198`. -/
theorem existsWave_of_certK {l₁ l₂ sw₁ sw₂ : List PanE} {w : ℕ} {Tr : LvT} {R : List Rec} (cR : CertK W15b198.tableR lR15 kR15N24 kR15N32 l₁ l₂ sw₁ sw₂ w Tr R)
    {m₁ m₂ tw₁ tw₂ : List PanE} {v : ℕ} {Ts : LvT} {S : List Rec} (cA : CertK W15b198.tableA lA15 kA15N24 kA15N32 m₁ m₂ tw₁ tw₂ v Ts S) : ExistsWave 0.198 :=
  W15b198.existsWave_of_sortedCert (sorted_R cR) (sorted_A cA)

/- ### The data in chunks of levels, 24 positions a side only -/

/-- **What a file of data proves**: a chunk is a list of levels, a level a list of panels for one `panOK`. The panels hold, and their errors are right. -/
structure ChunkOK (T : List IntWave) (cn : KConst) (c : List (List PanE)) : Prop where
  holds : ∀ lev ∈ c, HoldL s24 24 T (lev.map PanE.p)
  errs : errsB cn c.flatten = true

/-- One level more, for `ChunkOK.holds`. -/
theorem levs_cons {T : List IntWave} {lev : List PanE} {c : List (List PanE)} (h : HoldL s24 24 T (lev.map PanE.p)) (hc : ∀ x ∈ c, HoldL s24 24 T (x.map PanE.p)) :
    ∀ x ∈ lev :: c, HoldL s24 24 T (x.map PanE.p) := List.forall_mem_cons.2 ⟨h, hc⟩
theorem levs_nil {T : List IntWave} : ∀ x ∈ ([] : List (List PanE)), HoldL s24 24 T (x.map PanE.p) := fun _ h => absurd h List.not_mem_nil

/-- The entries with the mark `true`. -/
def pick : List Bool → List PanE → List PanE
  | true :: m, x :: l => x :: pick m l
  | false :: m, _ :: l => pick m l
  | _, _ => []

theorem pick_mem : ∀ (m : List Bool) (l : List PanE), ∀ e ∈ pick m l, e ∈ l
  | true :: m, x :: l, e, h => by
    rcases List.mem_cons.1 (show e ∈ x :: pick m l from h) with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pick_mem m l e h)
  | false :: m, _ :: l, e, h => List.mem_cons_of_mem _ (pick_mem m l e h)
  | [], _, _, h => absurd h List.not_mem_nil
  | true :: _, [], _, h => absurd h List.not_mem_nil
  | false :: _, [], _, h => absurd h List.not_mem_nil

theorem errsB_of {cn : KConst} : ∀ l : List PanE, (∀ e ∈ l, panErrB cn e.p e.n1 e.n3 e.m' = true) → errsB cn l = true
  | [], _ => rfl
  | a :: l, h => andB_iff.2 ⟨h a List.mem_cons_self, errsB_of l fun e he => h e (List.mem_cons_of_mem _ he)⟩

/-- The records of all chunks `L`, then those of the panels marked in `M` with `b₁` and `b₂` exchanged. -/
def recsC (L : List (List (List PanE))) (M : List Bool) : List Rec :=
  L.flatten.flatten.map PanE.toRec ++ (pick M L.flatten.flatten).map fun e : PanE => e.toRec.swap

/-- **All that the kernel checks for a table**, the data in chunks. -/
structure CertC (T : List IntWave) (K : LConst) (cn : KConst) (L : List (List (List PanE))) (M : List Bool) (w : ℕ) (Tr : LvT) (R : List Rec) : Prop where
  chunks : ∀ c ∈ L, ChunkOK T cn c
  recs : R = recsC L M
  tip : tipRB K w R = true
  cov : covB K w R Tr 0 1048576 0 1572864 0 1572864 = true

theorem CertC.toK {T : List IntWave} {K : LConst} {cn : KConst} {L : List (List (List PanE))} {M : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (h : CertC T K cn L M w Tr R)
    (cn₂ : KConst) : CertK T K cn cn₂ L.flatten.flatten [] (pick M L.flatten.flatten) [] w Tr R := by
  have a : ∀ e ∈ L.flatten.flatten, e.p.Holds ((T.map IntWave.toCoef).map (chg s24)) 24 ∧ panErrB cn e.p e.n1 e.n3 e.m' = true := fun e he => by
    obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
    obtain ⟨c, hc, hl⟩ := List.mem_flatten.1 hl
    exact ⟨((h.chunks c hc).holds lev hl).of_map e he, errsB_ok (h.chunks c hc).errs e (List.mem_flatten.2 ⟨lev, hl, he⟩)⟩
  have b := fun e he => a e (pick_mem M _ e he)
  refine ⟨fun p hp => ?_, HoldL.nil, fun p hp => ?_, HoldL.nil, errsB_of _ fun e he => (a e he).2, rfl, errsB_of _ fun e he => (b e he).2, rfl, ?_, h.tip, h.cov⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact (a e he).1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact (b e he).1
  · rw [h.recs, recsC, List.map_nil, List.append_nil, List.nil_append, List.map_map]
    rfl

/-- **The end, from the data in chunks:** the kernel's checks for the two tables give `ExistsWave 0.198`. -/
theorem existsWave_of_chunks {L : List (List (List PanE))} {M : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w Tr R)
    {L' : List (List (List PanE))} {M' : List Bool} {w' : ℕ} {Tr' : LvT} {R' : List Rec} (cA : CertC W15b198.tableA lA15 kA15N24 L' M' w' Tr' R') : ExistsWave 0.198 :=
  existsWave_of_certK (cR.toK _) (cA.toK _)

end

end E99Hoop.Slim.S08.LevEnd
