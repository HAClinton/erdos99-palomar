module

public import E99Hoop.Cert.RoundErr

@[expose] public section

/-!
# Stage 3: the rounding errors (push PAIRCERT, helper D)

`roundStage : RoundStage`: the integer model `Vint` is within `ErrBound` of `Vreal`. The parts: `RoundBook.lean` (nodes, turns, weights), `RoundCorner.lean` (one corner),
`RoundErr.lean` (one wave, the constants); here the three corners of a shape (`corners_eq`, `offs_eq`), one wave (`oneWave`) and the sum over all waves.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

namespace Round

/- ### The three corners -/

/-- The angles of a shape in units. -/
def a1 (a : ℕ) (s : Shape) : ℕ := 1048576 + a + s.b1
def a2 (a : ℕ) (s : Shape) : ℕ := 1048576 + a + s.b2
def a3 (a : ℕ) (s : Shape) : ℕ := 6291456 - (a1 a s + a2 a s)
/-- The places of the second and the third corner. -/
def pos2 (a : ℕ) (s : Shape) : ℕ := 2 * a3 a s % 12582912
def pos3 (a : ℕ) (s : Shape) : ℕ := 2 * (a3 a s + a1 a s) % 12582912

theorem corners_eq (P : Par) (a : ℕ) (s : Shape) : corners P.con a s =
    [cornerOf P.con 0 (a3 a s) s.B3 (a2 a s) s.B2 0, cornerOf P.con (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 s.e2,
      cornerOf P.con (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 s.e3] := rfl

theorem rec_and : ∀ X Y Z : Bool, @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false X Y) Z = true → Z = true ∧ Y = true ∧ X = true := by
  decide

theorem nthL_getD {α : Type} (d : α) (l : List α) (i : ℕ) : nthL d l i = l.getD i d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem getD_def {α : Type} (l : List α) (d d' : α) {i : ℕ} (h : i < l.length) : l.getD i d = l.getD i d' := by
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]

/-- The offsets of the tables of `E` are those of the corners. -/
theorem offs_eq {P : Par} (h : P.Good) {a : ℕ} {offs : List Off} {s : Shape} (hs : ShapeFits P a offs s) (ho : offsOK P.con a offs s = true) :
    (offs.getD 0 ⟨0, 0, 0⟩).f = 0 % P.st ∧ (offs.getD s.e2 ⟨0, 0, 0⟩).f = pos2 a s % P.st ∧ (offs.getD s.e3 ⟨0, 0, 0⟩).f = pos3 a s % P.st := by
  obtain ⟨hab, -, -, -, he2, he3, he0⟩ := hs
  obtain ⟨h0, h2, h3⟩ := rec_and _ _ _ ho
  replace h0 := Nat.eq_of_beq_eq_true h0
  replace h2 := Nat.eq_of_beq_eq_true h2
  replace h3 := Nat.eq_of_beq_eq_true h3
  simp only [nthL_getD] at h0 h2 h3
  rw [getD_def offs _ ⟨0, 0, 0⟩ he0] at h0
  rw [getD_def offs _ ⟨0, 0, 0⟩ he2] at h2
  rw [getD_def offs _ ⟨0, 0, 0⟩ he3] at h3
  have hst : P.st ∣ 12582912 := ⟨P.n, by rw [h.rd_st_eq]; norm_num⟩
  refine ⟨by rw [h0, Nat.zero_mod], ?_, ?_⟩
  · rw [h2, pos2, Nat.mod_mod_of_dvd _ hst]
    rfl
  · rw [h3, pos3, Nat.mod_mod_of_dvd _ hst]
    have e1 : 2 * (a3 a s + a1 a s) = 12582912 - 2 * (1048576 + a + s.b2) := by
      unfold a3 a1 a2
      omega
    rw [e1]
    rfl

/- ### One wave -/

/-- All costs of the three corners. -/
def allQ (P : Par) (a : ℕ) (s : Shape) (j : ℕ) (g : ℝ → ℂ) : ℝ :=
  cornQ P 0 (a3 a s) s.B3 (a2 a s) s.B2 j g + cornQ P (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j g + cornQ P (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j g

def allB (P : Par) (a : ℕ) (s : Shape) (j : ℕ) (g : ℝ → ℂ) : ℝ :=
  cornB P 0 (a3 a s) s.B3 (a2 a s) s.B2 j g + cornB P (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j g + cornB P (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j g

/-- The digits of `G` at a corner, scale 1. -/
theorem corner_one {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (td : Dig) (p i : ℕ)
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (r + P.mm * j)‖ ≤ √2) (pos Al Bl Ac Bc en j : ℕ) (k : ℤ)
    (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff)) (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) {θ : ℝ} (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) :
    ‖cz (Gint P td (cornerOf P.con pos Al Bl Ac Bc en) p i j) / ((2 ^ P.sm : ℝ) : ℂ) - cornerG' (lag4 P.nn g) θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc)‖ ≤
      √2 * 5.6 * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * cornQ P pos Al Bl Ac Bc j g := by
  have hS : (0 : ℝ) < 2 ^ P.sm := by positivity
  have hSc : ((2 ^ P.sm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have h1 := cornerErr h hg td p i hz pos Al Bl Ac Bc en j k hBl hBc hAc hθ
  set G : ℂ := cornerG' (lag4 P.nn g) θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc)
  set Z : ℂ := cz (Gint P td (cornerOf P.con pos Al Bl Ac Bc en) p i j)
  have e1 : Z / ((2 ^ P.sm : ℝ) : ℂ) - G = (Z - ((2 ^ P.sm : ℝ) : ℂ) * G) / ((2 ^ P.sm : ℝ) : ℂ) := by
    field_simp
  rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le]
  refine (div_le_div_of_nonneg_right h1 hS.le).trans (le_of_eq ?_)
  field_simp

/-- The digits of `E`, scale 1. -/
theorem ed_one {P : Par} (h : P.Good) (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (R : ℝ) (d : ℕ → ℤ × ℤ) (t : ℝ) (pos f : ℕ) (hf : f = pos % P.st)
    (hd : ∀ j < P.n, |((d j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t ∧
      |((d j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t) (j : ℕ) (k : ℤ) {θ : ℝ}
    (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) :
    ‖cz (d ((j + pos / P.st) % P.n)) / ((2 ^ P.se : ℝ) : ℂ) - w.E (R • e θ)‖ ≤ √2 * (1 / 2 ^ P.se + t) := by
  have hS : (0 : ℝ) < 2 ^ P.se := by positivity
  have hSc : ((2 ^ P.se : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have h1 := edErr h w p hp R d _ pos f hf hd j k hθ
  have e1 : cz (d ((j + pos / P.st) % P.n)) / ((2 ^ P.se : ℝ) : ℂ) - w.E (R • e θ) =
      (cz (d ((j + pos / P.st) % P.n)) - ((2 ^ P.se : ℝ) : ℂ) * w.E (R • e θ)) / ((2 ^ P.se : ℝ) : ℂ) := by
    field_simp
  rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le]
  refine (div_le_div_of_nonneg_right h1 hS.le).trans (le_of_eq ?_)
  field_simp

theorem norm_E (w : WaveCoef) (z : ℝ²) : ‖w.E z‖ = 1 := by
  rw [WaveCoef.E]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The factor of the position. -/
theorem pos_one {P : Par} (h : P.Good) {ct sn : ℕ → ℤ} {eT : ℝ} (hT : TrigOK P ct sn eT) (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (x y : ℕ) :
    ‖cz (ct (w.q.natAbs * y), (Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩) * sn (w.q.natAbs * y)) / ((P.tt : ℝ) : ℂ) * (cz (ct (p * x), σ * sn (p * x)) / ((P.tt : ℝ) : ℂ)) -
        w.E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3))‖ ≤ √2 * (eT / P.tt) * (2 + √2 * (eT / P.tt)) := by
  have hs : Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ = 1 ∨ Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ = -1 := by
    unfold Wave.sg
    by_cases h0 : 0 ≤ w.q
    · left
      simp [h0]
    · right
      simp [h0]
  have hq : ((Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) : ℝ) * ((w.q.natAbs : ℕ) : ℝ) = (w.q : ℝ) := by
    have h1 : Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * ((w.q.natAbs : ℕ) : ℤ) = w.q := by
      unfold Wave.sg
      by_cases h0 : 0 ≤ w.q
      · simp only [h0, decide_true, if_true]
        omega
      · simp only [h0, decide_false, Bool.false_eq_true, if_false]
        omega
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    rwa [Int.cast_mul, Int.cast_natCast] at h2
  have h1 := trigErr h hT _ hs (w.q.natAbs * y)
  have h2 := trigErr h hT σ hσ (p * x)
  have hpr : (w.p : ℝ) = (p : ℝ) := by
    rw [hp]
    simp
  have hE : w.E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) =
      Complex.exp ((2 * π * ((Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) * ((w.q.natAbs * y : ℕ) : ℝ)) / 48 : ℝ) * Complex.I) *
        Complex.exp ((2 * π * (σ * ((p * x : ℕ) : ℝ)) / 48 : ℝ) * Complex.I) := by
    rw [w.E_cell, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hpr, Nat.cast_mul, Nat.cast_mul, ← mul_assoc ((Wave.sg _ : ℤ) : ℝ), hq]
    congr 3
    ring
  rw [hE]
  rw [mul_div_assoc (√2)] at h1 h2
  set η : ℝ := √2 * (eT / P.tt)
  set u : ℂ := Complex.exp ((2 * π * ((Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) * ((w.q.natAbs * y : ℕ) : ℝ)) / 48 : ℝ) * Complex.I) with hu
  set v : ℂ := Complex.exp ((2 * π * (σ * ((p * x : ℕ) : ℝ)) / 48 : ℝ) * Complex.I) with hv
  have nu : ‖u‖ ≤ 1 := by
    rw [hu, Complex.norm_exp_ofReal_mul_I]
  have nv' : ‖v‖ ≤ 1 := by
    rw [hv, Complex.norm_exp_ofReal_mul_I]
  refine (prod_err h1 nu nv' h2).trans (le_of_eq ?_)
  ring

/-- **One wave:** integers against real numbers. -/
theorem oneWave {P : Par} (h : P.Good) (w : WaveCoef) (p i : ℕ) (hp : w.p = (p : ℤ)) (td ed : Dig) (ct sn : ℕ → ℤ) {t eT : ℝ} {a : ℕ} {offs : List Off} {s : Shape}
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P (gw w) (r + P.mm * j)‖ ≤ √2) (hT : TrigOK P ct sn eT) (hs : ShapeFits P a offs s)
    (ho : offsOK P.con a offs s = true) (R : ℝ)
    (hd : ∀ en < offs.length, ∀ j < P.n,
      |((ed en p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t ∧
      |((ed en p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (x y j : ℕ) {ε τ : ℝ} (hε : ε = √2 * (1 / 2 ^ P.se + t)) (hτ : τ = √2 * (eT / P.tt) * (2 + √2 * (eT / P.tt))) :
    ‖cz (ct (w.q.natAbs * y), (Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩) * sn (w.q.natAbs * y)) / ((P.tt : ℝ) : ℂ) * (cz (ct (p * x), σ * sn (p * x)) / ((P.tt : ℝ) : ℂ)) *
        (cz (Xint P td ed (corners P.con a s) p i j) / ((2 ^ P.sx : ℝ) : ℂ)) -
      w.E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
        cornerX' w (lag4 P.nn (gw w)) (2 * π * j / P.n) R (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
          (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)‖ ≤
      (1 + τ) * (√2 * (1 / 2) * (1 / 2 ^ P.sx) + (1 + ε) * (3 * (√2 * 5.6 * (1 / 2 ^ P.sm))) / 2) + (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw) * allQ P a s j (gw w) +
        ((1 + τ) * ε + τ) / 2 * allB P a s j (gw w) := by
  obtain ⟨o1, o2, o3⟩ := offs_eq h hs ho
  obtain ⟨hab, hB1, hB2, hB3, he2, he3, he0⟩ := hs
  have hle : a1 a s + a2 a s ≤ 6291456 := by
    unfold a1 a2
    omega
  have hA1 : π / 6 + ang a + ang s.b1 = ang (a1 a s) := by
    rw [a1, ang_add, ang_add, ang_unit]
  have hA2 : π / 6 + ang a + ang s.b2 = ang (a2 a s) := by
    rw [a2, ang_add, ang_add, ang_unit]
  have hA3 : π - ang (a1 a s) - ang (a2 a s) = ang (a3 a s) := by
    rw [a3, ang_sub hle, ang_add, ang_half]
    ring
  rw [hA1, hA2, hA3]
  have k1 : a1 a s ≤ 6291456 := by omega
  have k2 : a2 a s ≤ 6291456 := by omega
  have k3 : a3 a s ≤ 6291456 := by
    unfold a3
    omega
  -- the directions of the corners
  have t1 : 2 * π * (j : ℝ) / P.n = 2 * π * j / P.n + ang 0 + ((0 : ℤ) : ℝ) * (2 * π) := by
    unfold ang
    simp
  obtain ⟨l2, t2⟩ : ∃ l : ℤ, 2 * π * (j : ℝ) / P.n + 2 * ang (a3 a s) = 2 * π * j / P.n + ang (pos2 a s) + (l : ℝ) * (2 * π) := by
    refine ⟨((2 * a3 a s / 12582912 : ℕ) : ℤ), ?_⟩
    rw [pos2, ang_mod, two_mul (a3 a s), ang_add]
    push_cast
    ring
  obtain ⟨l3, t3⟩ : ∃ l : ℤ, 2 * π * (j : ℝ) / P.n + 2 * ang (a3 a s) + 2 * ang (a1 a s) = 2 * π * j / P.n + ang (pos3 a s) + (l : ℝ) * (2 * π) := by
    refine ⟨((2 * (a3 a s + a1 a s) / 12582912 : ℕ) : ℤ), ?_⟩
    rw [pos3, ang_mod, two_mul (a3 a s + a1 a s), ang_add, ang_add]
    push_cast
    ring
  have hg := gw_per w
  have G1 := corner_one h hg td p i hz 0 (a3 a s) s.B3 (a2 a s) s.B2 0 j 0 hB3 hB2 k2 t1
  have G2 := corner_one h hg td p i hz (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 s.e2 j l2 hB1 hB3 k3 t2
  have G3 := corner_one h hg td p i hz (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 s.e3 j l3 hB2 hB1 k1 t3
  have N1 := norm_cornerG'_le h hg 0 (a3 a s) s.B3 (a2 a s) s.B2 j 0 hB3 hB2 k2 t1
  have N2 := norm_cornerG'_le h hg (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j l2 hB1 hB3 k3 t2
  have N3 := norm_cornerG'_le h hg (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j l3 hB2 hB1 k1 t3
  have E1 := ed_one h w p hp R (ed 0 p i) t 0 _ o1 (hd 0 he0) j 0 t1
  have E2 := ed_one h w p hp R (ed s.e2 p i) t (pos2 a s) _ o2 (hd s.e2 he2) j l2 t2
  have E3 := ed_one h w p hp R (ed s.e3 p i) t (pos3 a s) _ o3 (hd s.e3 he3) j l3 t3
  rw [← hε] at E1 E2 E3
  have hX := Xint_cut h td ed (cornerOf P.con 0 (a3 a s) s.B3 (a2 a s) s.B2 0) (cornerOf P.con (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 s.e2)
    (cornerOf P.con (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 s.e3) p i j
  rw [← corners_eq] at hX
  have hP := pos_one h hT w p hp σ hσ x y
  rw [← hτ] at hP
  have key := waveErr (norm_E w _).le hP G1 G2 G3 N1 N2 N3 (norm_E w _).le (norm_E w _).le (norm_E w _).le E1 E2 E3 hX
  refine key.trans (le_of_eq ?_)
  unfold allQ allB
  ring

end Round

open Round

/- ### All waves -/

/-- **Stage 3, rounding:** the integer model is within `ErrBound` of `Vreal`. -/
theorem roundStage : RoundStage := by
  intro P Ws td ed ct sn EE eT gs a offs s h hW hC _ hT hEE hEE2 heT heT2 hgs _ hnode hs ho hd σ x y j hσ _
  obtain ⟨hlen, hwp⟩ := hW
  have htt : (1024 : ℝ) ≤ P.tt := by exact_mod_cast h.tt_lo
  have htt0 : (0 : ℝ) < P.tt := by linarith
  have hsx : (0 : ℝ) < 2 ^ P.sx := by positivity
  have hsu : (0 : ℝ) < 2 ^ P.su := by positivity
  set ε : ℝ := √2 * (1 / 2 ^ P.se + EE / 2 ^ P.su) with hε
  set τ : ℝ := √2 * (eT / P.tt) * (2 + √2 * (eT / P.tt)) with hτ
  -- the nodes
  have hν : ∀ ν : ℕ, ∑ z ∈ pairs Ws, ‖nv P (gw (waveAt Ws z.1 z.2)) ν‖ ≤ gs := by
    intro ν
    have h1 := hnode ν
    rw [flat_sum hlen] at h1
    exact h1
  have hcard : ((pairs Ws).card : ℝ) = (Ws.flatten.length : ℝ) := by
    have h1 := flat_sum hlen (fun _ : WaveCoef => (1 : ℝ))
    rw [List.map_const', List.sum_replicate, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h1
    exact h1.symm
  -- both sides as sums over the waves
  have hV : (Vint (wavesOf Ws) ct sn (Xint P td ed (corners P.con a s)) σ x y j : ℝ) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) =
      ∑ z ∈ pairs Ws, (cz (ct ((waveAt Ws z.1 z.2).q.natAbs * y), (Wave.sg ⟨(waveAt Ws z.1 z.2).q.natAbs, decide (0 ≤ (waveAt Ws z.1 z.2).q)⟩) *
          sn ((waveAt Ws z.1 z.2).q.natAbs * y)) / ((P.tt : ℝ) : ℂ) * (cz (ct (z.1 * x), σ * sn (z.1 * x)) / ((P.tt : ℝ) : ℂ)) *
            (cz (Xint P td ed (corners P.con a s) z.1 z.2 j) / ((2 ^ P.sx : ℝ) : ℂ))).re := by
    rw [Vint_re, pairs, Finset.sum_sigma, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [wavesOf_num, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wavesOf_at]
    rw [← Complex.div_ofReal_re]
    congr 1
    push_cast
    field_simp
  have hR : Vreal P Ws a s σ x y j = ∑ z ∈ pairs Ws, ((waveAt Ws z.1 z.2).E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
      cornerX' (waveAt Ws z.1 z.2) (lag4 P.nn (gw (waveAt Ws z.1 z.2))) (2 * π * j / P.n) (circR (π / 6 + ang a)) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)).re := by
    rw [pairs, Finset.sum_sigma]
    rfl
  rw [hV, hR, ← Finset.sum_sub_distrib]
  -- wave by wave
  have hone : ∀ z ∈ pairs Ws, |(cz (ct ((waveAt Ws z.1 z.2).q.natAbs * y), (Wave.sg ⟨(waveAt Ws z.1 z.2).q.natAbs, decide (0 ≤ (waveAt Ws z.1 z.2).q)⟩) *
          sn ((waveAt Ws z.1 z.2).q.natAbs * y)) / ((P.tt : ℝ) : ℂ) * (cz (ct (z.1 * x), σ * sn (z.1 * x)) / ((P.tt : ℝ) : ℂ)) *
            (cz (Xint P td ed (corners P.con a s) z.1 z.2 j) / ((2 ^ P.sx : ℝ) : ℂ))).re -
        ((waveAt Ws z.1 z.2).E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
      cornerX' (waveAt Ws z.1 z.2) (lag4 P.nn (gw (waveAt Ws z.1 z.2))) (2 * π * j / P.n) (circR (π / 6 + ang a)) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)).re| ≤
      (1 + τ) * (√2 * (1 / 2) * (1 / 2 ^ P.sx) + (1 + ε) * (3 * (√2 * 5.6 * (1 / 2 ^ P.sm))) / 2) +
        (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw) * allQ P a s j (gw (waveAt Ws z.1 z.2)) + ((1 + τ) * ε + τ) / 2 * allB P a s j (gw (waveAt Ws z.1 z.2)) := by
    intro z hzm
    obtain ⟨p, i⟩ := z
    rw [pairs, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hzm
    obtain ⟨hp5, hi⟩ := hzm
    simp only at hp5 hi ⊢
    have hw := (hwp p hp5).2 _ (waveAt_mem hi)
    have hzz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P (gw (waveAt Ws p i)) (r + P.mm * j)‖ ≤ √2 := by
      intro r hr j' hj'
      obtain ⟨c1, c2⟩ := hC r hr p hp5 i hi j' hj'
      have h1 := cz_err (d := td r p i j') (c := nv P (gw (waveAt Ws p i)) (r + P.mm * j')) c1 c2
      rwa [mul_one] at h1
    have hdd : ∀ en < offs.length, ∀ j < P.n,
        |((ed en p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p
          ⟨(waveAt Ws p i).q.natAbs, decide (0 ≤ (waveAt Ws p i).q)⟩)| ≤ 1 + 2 ^ P.se * (EE / 2 ^ P.su) ∧
        |((ed en p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p
          ⟨(waveAt Ws p i).q.natAbs, decide (0 ≤ (waveAt Ws p i).q)⟩)| ≤ 1 + 2 ^ P.se * (EE / 2 ^ P.su) := by
      intro en hen j' hj'
      have h1 := hd en hen p hp5 i (by rw [wavesOf_num]; exact hi) j' hj'
      rwa [wavesOf_at] at h1
    have h1 := oneWave h (waveAt Ws p i) p i hw.1 td ed ct sn hzz hT hs ho (circR (π / 6 + ang a)) hdd σ hσ x y j hε hτ
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hone).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hcard]
  -- the sums of the costs
  have hQ : ∑ z ∈ pairs Ws, allQ P a s j (gw (waveAt Ws z.1 z.2)) ≤ 72 * gs := by
    simp only [allQ, Finset.sum_add_distrib]
    have q1 := cornQ_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hν 0 (a3 a s) s.B3 (a2 a s) s.B2 j
    have q2 := cornQ_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hν (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j
    have q3 := cornQ_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hν (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j
    linarith
  have hB : ∑ z ∈ pairs Ws, allB P a s j (gw (waveAt Ws z.1 z.2)) ≤ 15 * gs := by
    simp only [allB, Finset.sum_add_distrib]
    have q1 := cornB_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hgs hν 0 (a3 a s) s.B3 (a2 a s) s.B2 j
    have q2 := cornB_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hgs hν (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j
    have q3 := cornB_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hgs hν (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j
    linarith
  -- the sizes
  have u0 : 0 ≤ eT / P.tt := by positivity
  have u1 : eT / P.tt ≤ 1 / 1000 := by
    rw [div_le_iff₀ htt0]
    linarith
  have v0 : 0 ≤ EE / 2 ^ P.su := by positivity
  have v1 : EE / 2 ^ P.su ≤ 1 / 1000 := by
    rw [div_le_iff₀ hsu]
    linarith
  have hse : (256 : ℝ) ≤ 2 ^ P.se := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ P.se := pow_le_pow_right₀ (by norm_num) h.se_lo
  have w1 : (1 : ℝ) / 2 ^ P.se ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) hse
  have w0 : (0 : ℝ) ≤ 1 / 2 ^ P.se := by positivity
  have hE0 : 0 ≤ 1 / 2 ^ P.se + EE / 2 ^ P.su := by linarith
  have hE1 : 1 / 2 ^ P.se + EE / 2 ^ P.su ≤ 5 / 1000 := by linarith
  have num := errNum (K := (Ws.flatten.length : ℝ)) (S := 1 / 2 ^ P.sm) (W := 1 / 2 ^ P.sw) (V := 1 / 2 ^ P.sx) (Nat.cast_nonneg _) hgs (by positivity)
    (by positivity) (by positivity) hE0 hE1 u0 u1 hε hτ
  have ε0 : 0 ≤ ε := by
    rw [hε]
    positivity
  have τ0 : 0 ≤ τ := by
    rw [hτ]
    positivity
  have m1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw))
  have m2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ ((1 + τ) * ε + τ) / 2)
  refine (add_le_add (add_le_add le_rfl m1) m2).trans (num.trans (le_of_eq ?_))
  unfold ErrBound
  ring

end

end E99Hoop.PairCert
