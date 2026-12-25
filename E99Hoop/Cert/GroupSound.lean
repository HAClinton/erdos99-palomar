module

public import E99Hoop.Cert.Spec2
public import E99Hoop.Cert.XStage
public import E99Hoop.Cert.TestStage
public import E99Hoop.Cert.EStage
public import E99Hoop.Cert.RoundStage
public import E99Hoop.Cert.Interp
public import E99Hoop.Cert.Groups
public import E99Hoop.Cert.Reals
public import E99Hoop.Sound.BoundsR
public import E99Hoop.Sound.BoundsA

@[expose] public section

/-!
# One group of shapes: the join (push PAIRCERT, helper G)

`groupSound : GroupSound`: both kernel functions true and the tables right give the margin (`GridMargin`) of every shape of the group; `group_R`, `group_A`: the two tables with the
constants filled in. The way:
* `six_real`: the six tests for integers give the six tests for real numbers that are within `e` of them; the coefficients add up to at most `90/72`, so `5/4·e` is lost;
* `circSum_shift`, `circSum_turn`: `Φ` has the periods `e 0` in the centre and `2π` in the turn;
* `shape_six`: `shapeOK = true` gives the six tests for `Vint`, through `eStage`, `xStage9`, `testStageR`;
* `groupSound`: `roundStage`, `interpStage`, `realsSound` and the group form of the table.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

namespace GroupJoin

/- ### Six tests -/

/-- From integers to real numbers. -/
theorem six_real {t f0 f1 f2 f3 : ℤ} (h : Six t f0 f1 f2 f3) {D e g0 g1 g2 g3 x r c : ℝ} (hD : 0 < D) (h0 : |(f0 : ℝ) / D - g0| ≤ e) (h1 : |(f1 : ℝ) / D - g1| ≤ e)
    (h2 : |(f2 : ℝ) / D - g2| ≤ e) (h3 : |(f3 : ℝ) / D - g3| ≤ e) (hr : 5 / 4 * e ≤ r) (hc : c = (t : ℝ) / D - x + r) :
    g0 - x ≤ c ∧ -2 * (g0 - x) + 33 * (g1 - x) + 6 * (g2 - x) - (g3 - x) ≤ 36 * c ∧ -5 * (g0 - x) + 54 * (g1 - x) + 27 * (g2 - x) - 4 * (g3 - x) ≤ 72 * c ∧
      -(g0 - x) + 9 * (g1 - x) + 9 * (g2 - x) - (g3 - x) ≤ 16 * c ∧ -4 * (g0 - x) + 27 * (g1 - x) + 54 * (g2 - x) - 5 * (g3 - x) ≤ 72 * c ∧
      -(g0 - x) + 6 * (g1 - x) + 33 * (g2 - x) - 2 * (g3 - x) ≤ 36 * c := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  have he : 0 ≤ e := (abs_nonneg _).trans h0
  have key : ∀ (k0 k1 k2 k3 m : ℤ), k0 * f0 + k1 * f1 + k2 * f2 + k3 * f3 ≤ m * t →
      (k0 : ℝ) * ((f0 : ℝ) / D) + k1 * ((f1 : ℝ) / D) + k2 * ((f2 : ℝ) / D) + k3 * ((f3 : ℝ) / D) ≤ m * ((t : ℝ) / D) := by
    intro k0 k1 k2 k3 m hk
    have hk' : (k0 : ℝ) * f0 + k1 * f1 + k2 * f2 + k3 * f3 ≤ m * t := by exact_mod_cast hk
    have := div_le_div_of_nonneg_right hk' hD.le
    calc (k0 : ℝ) * ((f0 : ℝ) / D) + k1 * ((f1 : ℝ) / D) + k2 * ((f2 : ℝ) / D) + k3 * ((f3 : ℝ) / D) = ((k0 : ℝ) * f0 + k1 * f1 + k2 * f2 + k3 * f3) / D := by ring
      _ ≤ (m * t : ℝ) / D := this
      _ = m * ((t : ℝ) / D) := by ring
  have b0 := key 1 0 0 0 1 (by linarith)
  have b1 := key (-2) 33 6 (-1) 36 (by linarith)
  have b2 := key (-5) 54 27 (-4) 72 (by linarith)
  have b3 := key (-1) 9 9 (-1) 16 (by linarith)
  have b4 := key (-4) 27 54 (-5) 72 (by linarith)
  have b5 := key (-1) 6 33 (-2) 36 (by linarith)
  push_cast at b0 b1 b2 b3 b4 b5
  obtain ⟨l0, u0⟩ := abs_le.1 h0
  obtain ⟨l1, u1⟩ := abs_le.1 h1
  obtain ⟨l2, u2⟩ := abs_le.1 h2
  obtain ⟨l3, u3⟩ := abs_le.1 h3
  subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/- ### Periods -/

theorem circSum_shift (ws : List WaveCoef) {v : ℝ²} (hv : v ∈ latVec 0) (O : ℝ²) (ω α A₁ A₃ : ℝ) :
    circSum (tablePhi ws) (v + O) ω α A₁ A₃ = circSum (tablePhi ws) O ω α A₁ A₃ := by
  simp only [circSum, add_assoc v, tablePhi_add_lat ws hv]

theorem circSum_turn (Φ : ℝ² → ℝ² → ℝ) (O : ℝ²) (ω α A₁ A₃ : ℝ) (k : ℤ) : circSum Φ O (ω + k * (2 * π)) α A₁ A₃ = circSum Φ O ω α A₁ A₃ := by
  have h1 : ω + k * (2 * π) + 2 * A₃ = ω + 2 * A₃ + k * (2 * π) := by ring
  have h2 : ω + 2 * A₃ + k * (2 * π) + 2 * A₁ = ω + 2 * A₃ + 2 * A₁ + k * (2 * π) := by ring
  simp only [circSum, h1, h2, e_add_int_two_pi]

/-- Every position `x < 48` is a tested one, `x ≤ 24` or `x - 48`, up to the period `e 0`. -/
theorem position {x : ℕ} (hx : x < 48) (y : ℕ) : ∃ (σ : ℤ) (x' : ℕ), (σ = 1 ∨ σ = -1) ∧ x' < 25 ∧
    ∃ v ∈ latVec 0, gridPt x y = v + (((σ * (x' : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3) : ℝ²)) := by
  by_cases h : x < 25
  · refine ⟨1, x, Or.inl rfl, h, 0, (latVec 0).zero_mem, ?_⟩
    rw [zero_add, gridPt, Int.cast_one, one_mul]
  · refine ⟨-1, 48 - x, Or.inr rfl, by omega, e 0, mem_latVec.2 ⟨1, 0, by simp⟩, ?_⟩
    have h1 : ((x : ℝ) / 48) = 1 + ((-1 : ℤ) : ℝ) * ((48 - x : ℕ) : ℝ) / 48 := by
      rw [Nat.cast_sub hx.le]
      push_cast
      ring
    rw [gridPt, h1, add_smul, one_smul, add_assoc]

/-- The turn `j` modulo `n`. -/
def idx (n : ℕ) (j : ℤ) : ℕ := (j % (n : ℤ)).toNat

theorem idx_lt {n : ℕ} (hn : 0 < n) (j : ℤ) : idx n j < n := by
  have h1 := Int.emod_lt_of_pos j (by exact_mod_cast hn : (0 : ℤ) < n)
  have h2 := Int.emod_nonneg j (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
  unfold idx
  omega

theorem idx_cast {n : ℕ} (hn : 0 < n) (j : ℤ) : ((idx n j : ℕ) : ℤ) = j % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg j (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0))

theorem idx_add {n : ℕ} (hn : 0 < n) (j : ℤ) (k : ℕ) : (idx n j + k) % n = idx n (j + k) := by
  have h : (((idx n j + k) % n : ℕ) : ℤ) = ((idx n (j + k) : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Nat.cast_add, idx_cast hn, idx_cast hn, Int.emod_add_emod]
  exact_mod_cast h

theorem circSum_idx (Φ : ℝ² → ℝ² → ℝ) (O : ℝ²) (α A₁ A₃ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    circSum Φ O (0 + 2 * π * (j : ℝ) / (n : ℝ)) α A₁ A₃ = circSum Φ O (2 * π * ((idx n j : ℕ) : ℝ) / (n : ℝ)) α A₁ A₃ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (j : ℝ) = ((idx n j : ℕ) : ℝ) + n * ((j / (n : ℤ) : ℤ) : ℝ) := by
    have h2 := Int.emod_add_mul_ediv j n
    rw [← idx_cast hn] at h2
    exact_mod_cast h2.symm
  rw [← circSum_turn Φ O (2 * π * ((idx n j : ℕ) : ℝ) / (n : ℝ)) α A₁ A₃ (j / (n : ℤ))]
  congr 1
  rw [h1]
  field_simp
  ring

/- ### The kernel function for one shape -/

theorem rec_and2 : ∀ X Z : Bool, @Bool.rec (fun _ => Bool) false X Z = true → Z = true ∧ X = true := by decide

/-- The tables of `E` as the kernel makes them. -/
def esOf (P : Par) (G : Glob) (offs : List Off) : List (List (List (List Pr))) :=
  mapL (fun o : Off => eTable P.con G.groups (mapL (powers P.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks P.con G.sinT G.cosT o.x1 o.x2))) offs

/-- The sizes of the groups. -/
theorem wavesOf_small {Ws : List (List WaveCoef)} (hW : WavesOK Ws) :
    (wavesOf Ws).length = 5 ∧ (∀ g ∈ wavesOf Ws, ∀ w ∈ g, w.q < 5) ∧ ∀ g ∈ wavesOf Ws, g.length ≤ 9 := by
  obtain ⟨h5, hW⟩ := hW
  have key : ∀ g ∈ Ws, g.length ≤ 9 ∧ ∀ w ∈ g, w.q.natAbs ≤ 4 := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hg
    have h1 := hW p (by omega)
    rw [List.getD_eq_getElem _ _ hp] at h1
    exact ⟨h1.1, fun w hw => (h1.2 w hw).2⟩
  refine ⟨by rw [wavesOf, List.length_map, h5], ?_, ?_⟩
  · intro g hg w hw
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    exact Nat.lt_succ_of_le ((key g' hg').2 w' hw')
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    rw [List.length_map]
    exact (key g' hg').1

/-- **One shape:** the digits `ed` of the tables of `E` and the six tests for `Vint`. -/
theorem shape_six {P : Par} {G : Glob} {M : ℕ} {circ : Circ} {xs : List XRow} {td : Dig} {ct sn : ℕ → ℤ} {a : ℕ} {offs : List Off} {s : Shape} {R : ℝ}
    (hP : P.Good) (h5 : G.groups.length = 5) (hq : ∀ g ∈ G.groups, ∀ w ∈ g, w.q < 5) (h9 : ∀ g ∈ G.groups, g.length ≤ 9) (hM : PowOK P G M)
    (hT : CircHolds P G.groups circ td) (hB : CircBd P G.groups td) (hR : TrigHolds P G.tr ct sn) (hb : TrigBd P ct sn) (hsq : TrigSq P ct sn)
    (hx : ∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) (R0 : 1 / 2 ≤ R) (R1 : R ≤ 1) (hO : ∀ o ∈ offs, OffOK P R o ∧ o.f ≤ P.st) (hs : ShapeFits P a offs s) (ht : s.t ≤ 2 * P.k0)
    (hk : shapeOK P.con (twice P.con circ) G.groups G.tr xs a offs (esOf P G offs) s = true) :
    offsOK P.con a offs s = true ∧ ∃ ed : Dig,
      (∀ en < offs.length, ∀ p < 5, ∀ i < waveNum G.groups p, ∀ j < P.n,
        |((ed en p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤
            1 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
          |((ed en p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤
            1 + 2 ^ P.se * (2560 / 2 ^ P.su)) ∧
      ∀ xr ∈ xs, ∀ x : ℕ, XHolds P xr ct sn x → ∀ y < 48, ∀ j < P.n, ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
        Six ((s.t : ℤ) - P.k0) (Vint G.groups ct sn (Xint P td ed (corners P.con a s)) σ x y j) (Vint G.groups ct sn (Xint P td ed (corners P.con a s)) σ x y ((j + 1) % P.n))
          (Vint G.groups ct sn (Xint P td ed (corners P.con a s)) σ x y ((j + 2) % P.n)) (Vint G.groups ct sn (Xint P td ed (corners P.con a s)) σ x y ((j + 3) % P.n)) := by
  obtain ⟨k1, k2⟩ := rec_and2 _ _ hk
  refine ⟨k1, ?_⟩
  -- the tables of `E`
  have hE : ∀ en : ℕ, ∃ d : ℕ → ℕ → ℕ → ℤ × ℤ, en < offs.length → ETabHolds P G.groups ((esOf P G offs).getD en []) d ∧ EBd P G.groups d ∧
      ∀ p < 5, ∀ i < waveNum G.groups p, ∀ j < P.n,
        |((d p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤
            1 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
          |((d p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤
            1 + 2 ^ P.se * (2560 / 2 ^ P.su) := by
    intro en
    by_cases hen : en < offs.length
    · have hm : offs.getD en ⟨0, 0, 0⟩ ∈ offs := by
        rw [List.getD_eq_getElem _ _ hen]
        exact List.getElem_mem hen
      obtain ⟨o1, o2⟩ := hO _ hm
      obtain ⟨d, d1, d2, d3⟩ := eStage P G M R _ hP hM R0 R1 o1 o2 h5 hq
      refine ⟨d, fun _ => ⟨?_, d2, d3⟩⟩
      rw [esOf, mapL_eq, getD_map' _ _ en ⟨0, 0, 0⟩ [] hen]
      exact d1
    · exact ⟨fun _ _ _ => (0, 0), fun h => absurd h hen⟩
  choose ed hed using hE
  refine ⟨ed, fun en hen => (hed en hen).2.2, ?_⟩
  have hl : (esOf P G offs).length = offs.length := by rw [esOf, mapL_eq, List.length_map]
  obtain ⟨-, x2, x3⟩ := xStage9 P G.groups circ td (esOf P G offs) ed a offs s hP h5 h9 hT hB hl
    (fun en hen => ⟨(hed en (by rwa [hl] at hen)).1, (hed en (by rwa [hl] at hen)).2.1⟩) hs
  exact testStageR P G.groups G.tr ct sn xs (prods P circ G.groups (esOf P G offs) a s) (Xint P td ed (corners P.con a s)) s.t hP h5 hq h9 hR hb hsq ht x2 x3 hx k2

/- ### The two tables -/

theorem table_facts {T : List IntWave} {C : StepConst} (hT : T = tableR ∨ T = tableA) (hC : StepBounds (T.map IntWave.toCoef) C) :
    WavesOK (groupsW T) ∧ GroupPhi T ∧ ChBounds (groupsW T).flatten C (1.1 * C.a10 + C.c01) := by
  rcases hT with rfl | rfl
  · exact ⟨wavesOK_R, groupPhi_R, chBounds_R hC⟩
  · exact ⟨wavesOK_A, groupPhi_A, chBounds_A hC⟩

theorem mem_shs {g : Group} {ms : List ℕ} {Q : Shape → ℕ → Prop} (h : List.Forall₂ Q g.shapes ms) {s : Sh} (hs : s ∈ shs g ms) :
    ∃ s' ∈ g.shapes, ∃ m : ℕ, Q s' m ∧ s = ⟨g.a, s'.b1, s'.b2, m⟩ := by
  unfold shs at hs
  generalize g.shapes = l at h hs ⊢
  induction h with
  | nil => simp at hs
  | cons h1 _ ih =>
    rw [List.zipWith_cons_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨_, List.mem_cons_self, _, h1, rfl⟩
    · obtain ⟨s', m1, m, m2, m3⟩ := ih hs
      exact ⟨s', List.mem_cons_of_mem _ m1, m, m2, m3⟩

end GroupJoin

open GroupJoin

/-- **One group:** both kernel functions true, the tables right: every shape of the group has its margin. -/
theorem groupSound : GroupSound := by
  intro T C cn P G circ xs eT gs rest rho g ms hT hC hcn h h1 h2 sh hsh
  obtain ⟨hW, hPhi, hCh⟩ := table_facts hT hC
  obtain ⟨hP, hG, ⟨M, hM⟩, ⟨td, t1, t2, t3⟩, hgs, ⟨ct, sn, c1, c2, c3, c4, c5⟩, heT, hgs2, hEE, hrest⟩ := h
  obtain ⟨-, r2, r3⟩ := realsSound P C cn rest rho g ms hP hcn h2
  obtain ⟨s, hs, m, hg, rfl⟩ := mem_shs r3 hsh
  obtain ⟨w5, wq, w9⟩ := wavesOf_small hW
  -- the kernel function
  have h1' : allL (shapeOK P.con (twice P.con circ) G.groups G.tr xs g.a g.offs (esOf P G g.offs)) g.shapes = true := h1
  rw [allL_eq, List.all_eq_true] at h1'
  have hk := h1' s hs
  obtain ⟨-, -, hR0, hR1, hRs, -⟩ := hg.angle.basic
  have hR2 : 1 / 2 ≤ circR (π / 6 + ang g.a) := by
    have := Real.sin_le_one (π / 6 + ang g.a)
    nlinarith
  have hsix := shape_six (R := circR (π / 6 + ang g.a)) hP (by rw [hG]; exact w5) (by rw [hG]; exact wq) (by rw [hG]; exact w9) hM t1 t2 c1 c2
    (trigSq_of_OK hP c3 heT.2) c4 hR2 hR1 r2 hg.fits hg.t_le hk
  rw [hG] at hsix t2
  obtain ⟨ho, ed, e1, e2⟩ := hsix
  -- the claim
  have hn : 0 < P.n := hP.rd_n_pos
  have htt : (0 : ℝ) < P.tt := by
    have := hP.tt_lo
    exact_mod_cast (by omega : 0 < P.tt)
  have hD : (0 : ℝ) < 2 ^ P.sx * (P.tt : ℝ) ^ 2 := by positivity
  have hfine : 0 ≤ fine P 1 := by
    unfold fine
    positivity
  set α : ℝ := π / 6 + ang g.a with hα
  set c : ℝ := ((s.t : ℝ) - P.k0) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) - excess α (α + ang s.b1) (α + ang s.b2) + (rest : ℝ) / 2 ^ 60 with hc
  refine ⟨P.n, c, hn, ⟨0, fun x y hx hy => ?_⟩, ?_⟩
  swap
  · have := hg.margin
    change c + turnErr C (circR α) P.n ≤ -((m : ℝ) / 2 ^ 60)
    rw [hc]
    linarith
  obtain ⟨σ, x', hσ, hx', v, hv, hpt⟩ := position hx y
  obtain ⟨xr, hxr, hX⟩ := c5 x' hx'
  have hV := e2 xr hxr x' hX y hy
  -- integers against the sum over the three chords
  have herr : ∀ j < P.n, |(Vint (wavesOf (groupsW T)) ct sn (Xint P td ed (corners P.con g.a s)) σ x' y j : ℝ) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) -
      circSum (tablePhi ((T.map IntWave.toCoef).map changed)) (gridPt x y) (2 * π * j / P.n) α (α + ang s.b1) (π - (α + ang s.b1) - (α + ang s.b2))| ≤
      ErrBound P 2560 eT gs (groupsW T).flatten.length + (6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * (1.1 * C.a10 + C.c01) * fine P 1) := by
    intro j hj
    have a1 := roundStage P (groupsW T) td ed ct sn 2560 eT gs g.a g.offs s hP hW t3 t2 c3 (by norm_num) hEE heT.1 heT.2 hgs2.1 hgs2.2 hgs hg.fits ho e1 σ x' y j hσ hj
    have a2 := interpStage P (groupsW T) C (1.1 * C.a10 + C.c01) g.a g.offs s (fine P 1) hP hW hCh hfine hg.fits hg.angle hg.arc1 hg.arc2 hg.arc3 σ x' y j hσ
    rw [← hPhi, hpt, circSum_shift _ hv]
    exact (abs_sub_le _ _ _).trans (add_le_add a1 a2)
  intro j
  have i0 := idx_lt hn (j - 1)
  have q1 : (idx P.n (j - 1) + 1) % P.n = idx P.n j := by
    rw [idx_add hn]
    congr 1
    push_cast
    ring
  have q2 : (idx P.n (j - 1) + 2) % P.n = idx P.n (j + 1) := by
    rw [idx_add hn]
    congr 1
    push_cast
    ring
  have q3 : (idx P.n (j - 1) + 3) % P.n = idx P.n (j + 2) := by
    rw [idx_add hn]
    congr 1
    push_cast
    ring
  have s1 := hV _ i0 σ hσ
  rw [q1, q2, q3] at s1
  have s0 := hV _ (idx_lt hn j) σ hσ
  have hcc : c = (((s.t : ℤ) - P.k0 : ℤ) : ℝ) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) - excess α (α + ang s.b1) (α + ang s.b2) + (rest : ℝ) / 2 ^ 60 := by
    rw [hc]
    push_cast
    ring
  have hr : 5 / 4 * (ErrBound P 2560 eT gs (groupsW T).flatten.length + (6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * (1.1 * C.a10 + C.c01) * fine P 1)) ≤
      (rest : ℝ) / 2 ^ 60 := by
    rw [← add_assoc]
    exact hrest
  have z1 := six_real s1 hD (herr _ i0) (herr _ (idx_lt hn j)) (herr _ (idx_lt hn (j + 1))) (herr _ (idx_lt hn (j + 2))) hr hcc
  have z0 := six_real s0 hD (herr _ (idx_lt hn j)) (herr _ (Nat.mod_lt _ hn)) (herr _ (Nat.mod_lt _ hn)) (herr _ (Nat.mod_lt _ hn)) hr hcc
  simp only [gridVal, circSum_idx _ _ _ _ _ hn]
  exact ⟨z0.1, z1.2⟩

/-- **Table R:** a group of shapes with both kernel functions true. -/
theorem group_R {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT gs : ℝ} {rest rho : ℕ} {g : Group} {ms : List ℕ} (h : TabOK tableR constR P G circ xs eT gs rest)
    (h1 : groupOK P.con G circ xs g = true) (h2 : realOK P kR rest rho g ms = true) : ∀ s ∈ shs g ms, s.Holds (tableR.map IntWave.toCoef) constR :=
  groupSound tableR constR kR P G circ xs eT gs rest rho g ms (Or.inl rfl) Sound.stepBounds_R kR_is h h1 h2

/-- **Table A:** a group of shapes with both kernel functions true. -/
theorem group_A {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT gs : ℝ} {rest rho : ℕ} {g : Group} {ms : List ℕ} (h : TabOK tableA constA P G circ xs eT gs rest)
    (h1 : groupOK P.con G circ xs g = true) (h2 : realOK P kA rest rho g ms = true) : ∀ s ∈ shs g ms, s.Holds (tableA.map IntWave.toCoef) constA :=
  groupSound tableA constA kA P G circ xs eT gs rest rho g ms (Or.inr rfl) Sound.stepBounds_A kA_is h h1 h2

end

end E99Hoop.PairCert
