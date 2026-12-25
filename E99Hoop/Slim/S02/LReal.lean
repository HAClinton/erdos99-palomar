module

public import E99Hoop.Slim.S02.LevS
public import E99Hoop.Cert.RoundStage
public import E99Hoop.Cert.Interp

@[expose] public section

/-! # One side: the integers against the real function: `realSideStmt : RealSideStmt` -/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.PairCert.Round

noncomputable section

namespace LReal_

/- ### The positions -/

theorem trig1 {tt N : ℕ} {ct sn : ℕ → ℤ} {eT : ℝ} (ht : (0 : ℝ) < tt) (hT : TrigN tt N ct sn eT) (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    ‖cz (ct k, s * sn k) / ((tt : ℝ) : ℂ) - Complex.exp (((s : ℝ) * (2 * π * k / N) : ℝ) * Complex.I)‖ ≤ √2 * (eT / tt) := by
  have htc : ((tt : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  obtain ⟨h1, h2⟩ := hT k
  have h3 : ‖cz (ct k, s * sn k) - ((tt : ℝ) : ℂ) * Complex.exp (((s : ℝ) * (2 * π * k / N) : ℝ) * Complex.I)‖ ≤ √2 * eT := by
    have e1 : ((-1 : ℤ) : ℝ) * (2 * π * k / N) = -(2 * π * k / N) := by push_cast; ring
    apply cz_err
    · rw [Complex.exp_ofReal_mul_I_re]
      rcases hs with rfl | rfl
      · simpa only [Int.cast_one, one_mul] using h1
      · rwa [e1, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im]
      rcases hs with rfl | rfl
      · simpa only [Int.cast_one, one_mul] using h2
      · rw [e1, Real.sin_neg]
        rw [abs_sub_comm] at h2
        refine (le_of_eq ?_).trans h2
        push_cast
        congr 1
        ring
  have e1 : ∀ u : ℂ, cz (ct k, s * sn k) / ((tt : ℝ) : ℂ) - u = (cz (ct k, s * sn k) - ((tt : ℝ) : ℂ) * u) / ((tt : ℝ) : ℂ) := fun u => by field_simp
  rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact (div_le_div_of_nonneg_right h3 ht.le).trans (le_of_eq (mul_div_assoc _ _ _))

theorem pos1 {tt N : ℕ} {ct sn : ℕ → ℤ} {eT : ℝ} (ht : (0 : ℝ) < tt) (hT : TrigN tt N ct sn eT) (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (x y : ℕ) :
    ‖cz (ct (w.q.natAbs * y), PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * sn (w.q.natAbs * y)) / ((tt : ℝ) : ℂ) * (cz (ct (p * x), 1 * sn (p * x)) / ((tt : ℝ) : ℂ)) -
      w.E (S04.gridN N x y)‖ ≤ √2 * (eT / tt) * (2 + √2 * (eT / tt)) := by
  have hs : PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ = 1 ∧ (w.q.natAbs : ℤ) = w.q ∨ PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ = -1 ∧ (w.q.natAbs : ℤ) = -w.q := by
    unfold PairCert.Wave.sg
    by_cases h0 : 0 ≤ w.q
    · left; simp only [h0, decide_true, if_true, true_and]; omega
    · right; simp only [h0, decide_false, Bool.false_eq_true, if_false, true_and]; omega
  have hq : ((PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) : ℝ) * ((w.q.natAbs : ℕ) : ℝ) = (w.q : ℝ) := by
    have h1 : PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * ((w.q.natAbs : ℕ) : ℤ) = w.q := by
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> ring
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    rwa [Int.cast_mul, Int.cast_natCast] at h2
  have h1 := trig1 ht hT _ (hs.imp And.left And.left) (w.q.natAbs * y)
  have h2 := trig1 ht hT 1 (Or.inl rfl) (p * x)
  have hpr : (w.p : ℝ) = (p : ℝ) := by rw [hp, Int.cast_natCast]
  have hE : w.E (S04.gridN N x y) = Complex.exp ((((PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) : ℝ) * (2 * π * ((w.q.natAbs * y : ℕ) : ℝ) / N) : ℝ) * Complex.I) *
      Complex.exp ((((1 : ℤ) : ℝ) * (2 * π * ((p * x : ℕ) : ℝ) / N) : ℝ) * Complex.I) := by
    rw [S04.gridN, w.E_cell, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hpr, ← hq, Nat.cast_mul, Nat.cast_mul, Int.cast_one]
    congr 3
    ring
  rw [hE]
  exact (prod_err h1 (Complex.norm_exp_ofReal_mul_I _).le (Complex.norm_exp_ofReal_mul_I _).le h2).trans (le_of_eq (by ring))

/- ### One end of a side -/

/-- The cut of `G` for any two lists of nodes. -/
theorem half {P : Par} (h : P.Good) (td : Dig) (p i j : ℕ) (l m : List Node) (en r : ℕ) {L : ℂ} {q : ℝ}
    (hd : ‖cnd P (fun r j => cz (td r p i j)) l j - cnd P (fun r j => cz (td r p i j)) m j - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * L‖ ≤
      √2 * (5 / 2 * 2 ^ P.sw + 8) + 2 ^ P.sm * q) :
    ‖cz (Gint P td ⟨l, m, en, r⟩ p i j) / ((2 ^ P.sm : ℝ) : ℂ) - L‖ ≤ √2 * 3.108 * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * q := by
  have hS : (0 : ℝ) < 2 ^ P.sm := by positivity
  have hW : (0 : ℝ) < 2 ^ P.sw := by positivity
  have hSc : ((2 ^ P.sm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hWc : ((2 ^ P.sw : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have n1 : ‖((2 ^ P.sm : ℝ) : ℂ)‖ = 2 ^ P.sm := by rw [Complex.norm_real, Real.norm_of_nonneg hS.le]
  have n2 : ‖((2 ^ P.sw : ℝ) : ℂ)‖ = 2 ^ P.sw := by rw [Complex.norm_real, Real.norm_of_nonneg hW.le]
  have hcut := cut_err2 (ndSum P (fun r j => (td r p i j).1) l j - ndSum P (fun r j => (td r p i j).1) m j)
    (ndSum P (fun r j => (td r p i j).2) l j - ndSum P (fun r j => (td r p i j).2) m j) (m := P.sw) (by have := h.sw_lo; omega)
  have hAB : cz (ndSum P (fun r j => (td r p i j).1) l j - ndSum P (fun r j => (td r p i j).1) m j,
      ndSum P (fun r j => (td r p i j).2) l j - ndSum P (fun r j => (td r p i j).2) m j) =
        cnd P (fun r j => cz (td r p i j)) l j - cnd P (fun r j => cz (td r p i j)) m j := by
    rw [cnd_cz P (fun r j => td r p i j), cnd_cz P (fun r j => td r p i j)]
    apply Complex.ext <;> simp [cz]
  rw [hAB] at hcut
  change ‖cz (Gint P td ⟨l, m, en, r⟩ p i j) - _‖ ≤ _ at hcut
  generalize cnd P (fun r j => cz (td r p i j)) l j - cnd P (fun r j => cz (td r p i j)) m j = Y at hd hcut
  generalize cz (Gint P td ⟨l, m, en, r⟩ p i j) = Z at hcut ⊢
  have e : Z / ((2 ^ P.sm : ℝ) : ℂ) - L = (Z - Y / ((2 ^ P.sw : ℝ) : ℂ)) / ((2 ^ P.sm : ℝ) : ℂ) +
      (Y - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * L) / (((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ)) := by
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, n1, n2]
  refine (add_le_add (div_le_div_of_nonneg_right hcut hS.le) (div_le_div_of_nonneg_right hd (mul_pos hS hW).le)).trans ?_
  have hW2 : (1024 : ℝ) ≤ 2 ^ P.sw := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ P.sw := pow_le_pow_right₀ (by norm_num) h.sw_lo
  have h8 : (8 : ℝ) / 2 ^ P.sw ≤ 0.108 := by rw [div_le_iff₀ hW]; linarith
  have e2 : √2 * (1 / 2) / 2 ^ P.sm + (√2 * (5 / 2 * 2 ^ P.sw + 8) + 2 ^ P.sm * q) / (2 ^ P.sm * 2 ^ P.sw) =
      √2 * (3 + 8 / 2 ^ P.sw) * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * q := by
    field_simp
    ring
  rw [e2]
  have h9 : √2 * (3 + 8 / 2 ^ P.sw) * (1 / 2 ^ P.sm) ≤ √2 * 3.108 * (1 / 2 ^ P.sm) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)) (by positivity)
  linarith

/-- Two directions, with the sign `+` and with the sign `-`. -/
theorem ends {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (td : Dig) (p i : ℕ)
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (r + P.mm * j)‖ ≤ √2) (β β' j en r : ℕ) (k : ℤ) {γ γ' : ℝ}
    (e1 : γ = 2 * π * j / P.n + fine P β + k * (2 * π)) (e2 : γ' = 2 * π * j / P.n + fine P β' + k * (2 * π)) :
    ‖cz (Gint P td ⟨(interp P.con β).1 ++ (interp P.con β').1, (interp P.con β).2 ++ (interp P.con β').2, en, r⟩ p i j) / ((2 ^ P.sm : ℝ) : ℂ) -
        (lag4 P.nn g γ + lag4 P.nn g γ')‖ ≤ √2 * 3.108 * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * (Round.nodeQ P β j g + Round.nodeQ P β' j g) ∧
      ‖cz (Gint P td ⟨(interp P.con β).2 ++ (interp P.con β').2, (interp P.con β).1 ++ (interp P.con β').1, en, r⟩ p i j) / ((2 ^ P.sm : ℝ) : ℂ) -
        -(lag4 P.nn g γ + lag4 P.nn g γ')‖ ≤ √2 * 3.108 * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * (Round.nodeQ P β j g + Round.nodeQ P β' j g) ∧
      ‖lag4 P.nn g γ + lag4 P.nn g γ'‖ ≤ nodeB P β j g + nodeB P β' j g := by
  have d1 := dirErr h hg (fun r j => cz (td r p i j)) hz β j k
  have d2 := dirErr h hg (fun r j => cz (td r p i j)) hz β' j k
  have b1 := norm_lag4_le h hg β j k
  have b2 := norm_lag4_le h hg β' j k
  rw [← e1] at d1 b1
  rw [← e2] at d2 b2
  have d := (norm_add_le _ _).trans (add_le_add d1 d2)
  refine ⟨half h td p i j _ _ en r ?_, half h td p i j _ _ en r ?_, (norm_add_le _ _).trans (add_le_add b1 b2)⟩
  · rw [cnd_append, cnd_append]
    refine le_trans (le_of_eq ?_) (d.trans (le_of_eq (by ring)))
    congr 1
    ring
  · rw [cnd_append, cnd_append, ← norm_neg]
    refine le_trans (le_of_eq ?_) (d.trans (le_of_eq (by ring)))
    congr 1
    ring

/-- The cut of `X` for two corners. -/
theorem cut2 {P : Par} (h : P.Good) (td ed : Dig) (C₁ C₂ : Corner) (p i j : ℕ) :
    ‖cz (Xint P td ed [C₁, C₂] p i j) / ((2 ^ P.sx : ℝ) : ℂ) -
        (cz (Gint P td C₁ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₁.e p i ((j + C₁.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ)) +
          cz (Gint P td C₂ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₂.e p i ((j + C₂.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ)) + 0 * 0) / 2‖ ≤
      √2 * (1 / 2) * (1 / 2 ^ P.sx) := by
  have k := Xint_cut h td ed C₁ C₂ ⟨[], [], 0, 0⟩ p i j
  have hs : (2 : ℤ) ^ (P.sw - 1) / 2 ^ P.sw = 0 := Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by have := h.sw_lo; omega))
  have e0 : Gint P td ⟨[], [], 0, 0⟩ p i j = (0, 0) := by simp only [Gint, ndSum, List.map_nil, List.sum_nil, sub_self, zero_add, hs]
  have e : Xint P td ed [C₁, C₂, ⟨[], [], 0, 0⟩] p i j = Xint P td ed [C₁, C₂] p i j := by
    simp only [Xint, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, zero_mul, sub_zero, add_zero]
  have c0 : cz (0, 0) = 0 := by apply Complex.ext <;> simp [cz]
  rw [e, e0, c0, zero_div, zero_mul] at k
  rw [mul_zero]
  exact k

/- ### One wave -/

/-- The fine directions of the four steps of a side, and their costs. -/
def sQ (P : Par) (s : Sd) (j : ℕ) (g : ℝ → ℂ) : ℝ :=
  Round.nodeQ P (Round.dl P s.p1 s.A + s.B) j g + Round.nodeQ P (Round.dl P s.p1 s.A - s.B) j g +
    (Round.nodeQ P (Round.dr P s.p2 s.A + s.B) j g + Round.nodeQ P (Round.dr P s.p2 s.A - s.B) j g)
def sB (P : Par) (s : Sd) (j : ℕ) (g : ℝ → ℂ) : ℝ :=
  nodeB P (Round.dl P s.p1 s.A + s.B) j g + nodeB P (Round.dl P s.p1 s.A - s.B) j g + (nodeB P (Round.dr P s.p2 s.A + s.B) j g + nodeB P (Round.dr P s.p2 s.A - s.B) j g)

/-- The four steps of a side for one wave. -/
def fourE (w : WaveCoef) (g : ℝ → ℂ) (O z₁ z₂ : ℝ²) (γ₁ γ₂ γ₃ γ₄ : ℝ) : ℂ := w.E O * (((g γ₁ + g γ₂) * w.E z₁ + -(g γ₃ + g γ₄) * w.E z₂) / 2)

theorem oneWave {P : Par} (h : P.Good) (w : WaveCoef) (p i : ℕ) (hp : w.p = (p : ℤ)) (td ed : Dig) {tt N : ℕ} {ct sn : ℕ → ℤ} {t eT : ℝ} (ht : (0 : ℝ) < tt)
    (hT : TrigN tt N ct sn eT) (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P (gw w) (r + P.mm * j)‖ ≤ √2) (s : Sd)
    (hA : s.A ≤ 6291456) (hB : s.B ≤ 3 * 2 ^ (20 + P.ff)) (R : ℝ)
    (hd : ∀ z : ℕ × ℕ, z = (s.e1, s.p1) ∨ z = (s.e2, s.p2) → ∀ j < P.n,
      |((ed z.1 p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang (z.2 % P.st)) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t ∧
      |((ed z.1 p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang (z.2 % P.st)) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t)
    (x y j : ℕ) (l : ℤ) {θ₁ θ₂ γ₁ γ₂ γ₃ γ₄ : ℝ} (h1 : θ₁ = 2 * π * j / P.n + ang s.p1 + ((0 : ℤ) : ℝ) * (2 * π)) (h2 : θ₂ = 2 * π * j / P.n + ang s.p2 + l * (2 * π))
    (g1 : γ₁ = θ₁ + ang s.A + π / 2 + fine P s.B) (g2 : γ₂ = θ₁ + ang s.A + π / 2 - fine P s.B) (g3 : γ₃ = θ₂ + 3 * π / 2 - ang s.A + fine P s.B)
    (g4 : γ₄ = θ₂ + 3 * π / 2 - ang s.A - fine P s.B) {ε τ : ℝ} (hε : ε = √2 * (1 / 2 ^ P.se + t)) (hτ : τ = √2 * (eT / tt) * (2 + √2 * (eT / tt))) :
    ‖cz (ct (w.q.natAbs * y), PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * sn (w.q.natAbs * y)) / ((tt : ℝ) : ℂ) * (cz (ct (p * x), 1 * sn (p * x)) / ((tt : ℝ) : ℂ)) *
        (cz (Xint P td ed [cP P s, cM P s] p i j) / ((2 ^ P.sx : ℝ) : ℂ)) -
      fourE w (lag4 P.nn (gw w)) (S04.gridN N x y) (R • e θ₁) (R • e θ₂) γ₁ γ₂ γ₃ γ₄‖ ≤
      (1 + τ) * (√2 * (1 / 2) * (1 / 2 ^ P.sx) + (1 + ε) * (3 * (√2 * 5.6 * (0.37 * (1 / 2 ^ P.sm)))) / 2) + (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw) * sQ P s j (gw w) +
        ((1 + τ) * ε + τ) / 2 * sB P s j (gw w) := by
  obtain ⟨a1, a2, -, -⟩ := dirs (P := P) s.p1 s.A s.B s.A s.B hB hB hA
  obtain ⟨-, -, a3, a4⟩ := dirs (P := P) s.p2 s.A s.B s.A s.B hB hB hA
  obtain ⟨G1, -, N1⟩ := ends h (gw_per w) td p i hz (Round.dl P s.p1 s.A + s.B) (Round.dl P s.p1 s.A - s.B) j s.e1 (s.p1 / P.st) 0 (γ := γ₁) (γ' := γ₂)
    (by rw [a1, g1, h1]; ring) (by rw [a2, g2, h1]; ring)
  obtain ⟨-, G2, N2⟩ := ends h (gw_per w) td p i hz (Round.dr P s.p2 s.A + s.B) (Round.dr P s.p2 s.A - s.B) j s.e2 (s.p2 / P.st) l (γ := γ₃) (γ' := γ₄)
    (by rw [a3, g3, h2]; ring) (by rw [a4, g4, h2]; ring)
  rw [← norm_neg] at N2
  have E1 := ed_one h w p hp R (ed s.e1 p i) t s.p1 _ rfl (hd (s.e1, s.p1) (Or.inl rfl)) j 0 h1
  have E2 := ed_one h w p hp R (ed s.e2 p i) t s.p2 _ rfl (hd (s.e2, s.p2) (Or.inr rfl)) j l h2
  have hP := pos1 ht hT w p hp x y
  rw [← hε] at E1 E2
  rw [← hτ] at hP
  have ε0 : ‖(0 : ℂ) - 0‖ ≤ ε := by rw [sub_zero, norm_zero]; exact (norm_nonneg _).trans E1
  have key := waveErr (G₃ := 0) (G₃' := 0) (E₃ := 0) (E₃' := 0) (γ₃ := 0) (b₃ := 0) (w.norm_E _).le hP G1 G2 (by simp) N1 N2 (by simp) (w.norm_E _).le (w.norm_E _).le (by simp)
    E1 E2 ε0 (cut2 h td ed (cP P s) (cM P s) p i j)
  simp only [mul_zero, add_zero] at key
  refine key.trans (le_of_eq ?_)
  unfold sQ sB
  ring

/- ### The real side -/

theorem four_sum (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (O z₁ z₂ : ℝ²) (γ₁ γ₂ γ₃ γ₄ : ℝ) :
    (ws.map fun w : WaveCoef => (fourE w (G w) O z₁ z₂ γ₁ γ₂ γ₃ γ₄).re).sum =
      (sumW ws G γ₁ (O + z₁) + sumW ws G γ₂ (O + z₁) - sumW ws G γ₃ (O + z₂) - sumW ws G γ₄ (O + z₂)) / 2 := by
  induction ws with
  | nil => simp [sumW]
  | cons w ws ih =>
    have e1 : fourE w (G w) O z₁ z₂ γ₁ γ₂ γ₃ γ₄ =
        (G w γ₁ * w.E (O + z₁) + G w γ₂ * w.E (O + z₁) - G w γ₃ * w.E (O + z₂) - G w γ₄ * w.E (O + z₂)) / ((2 : ℝ) : ℂ) := by
      rw [fourE, w.E_add, w.E_add]
      push_cast
      ring
    rw [List.map_cons, List.sum_cons, ih, e1, Complex.div_ofReal_re, Complex.sub_re, Complex.sub_re, Complex.add_re, sumW_cons, sumW_cons, sumW_cons, sumW_cons]
    ring

theorem ang_le {a b : ℕ} (h : a ≤ b) : ang a ≤ ang b := by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  unfold ang
  gcongr

theorem bs_val (ws : List WaveCoef) (m : ℝ²) (t : ℝ) {R A : ℝ} (hR : R ≤ 1) (h0 : 0 ≤ A) (h1 : A ≤ π) :
    Sound.sideVal ws m t (S04.Bs R A) = Sound.sideVal ws m t (Real.arccos (R * Real.sin A)) := by
  unfold S04.Bs
  split_ifs with h
  · rfl
  · have e1 : R = 1 := le_antisymm hR (not_lt.1 h)
    rw [e1, one_mul, ← Real.cos_pi_div_two_sub]
    rcases le_total A (π / 2) with h2 | h2
    · rw [Real.arccos_cos (by linarith) (by linarith)]
    · rw [← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith), Sound.sideVal_neg]

theorem sd_eq (ws : List WaveCoef) (O : ℝ²) {R : ℝ} (hR : R ≤ 1) (n : ℕ) (s : Sd) (hA : s.A ≤ 6291456) (j : ℕ) {ψ : ℝ} (hψ : ψ = 2 * π * j / n + ang s.p1 + ang s.A) :
    sdG ws O R n s j + shr R s.A = Sound.sideVal ws (O + (R * Real.cos (ang s.A)) • e ψ) (ψ + π / 2) (Real.arccos (R * Real.sin (ang s.A))) := by
  have h1 : ang s.A ≤ π := by rw [← ang_half]; exact ang_le hA
  have h0 : 0 ≤ ang s.A := by unfold ang; positivity
  have e1 : 2 * π / (n : ℝ) * ((j : ℤ) : ℝ) + ang s.p1 = ψ - ang s.A := by rw [hψ, Int.cast_natCast]; ring
  rw [← bs_val ws _ _ hR h0 h1, sdG, e1, S04.Gs, shr, show (ψ - ang s.A + 2 * ang s.A - (ψ - ang s.A)) / 2 = ang s.A by ring,
    show (ψ - ang s.A + (ψ - ang s.A + 2 * ang s.A)) / 2 = ψ by ring, show ψ - ang s.A + 2 * ang s.A - (ψ - ang s.A) = 2 * ang s.A by ring]
  ring

end LReal_

open LReal_

/-- **A side, integers against real numbers.** -/
theorem realSideStmt : RealSideStmt := by
  intro P Ws C D1 td ed ct sn tt N eT gs a offs s h hW hC hO _ hT _ heT heT2 htt hgs _ hnode hsu hs hf1 hf2 hp ha hB hd x y j _
  obtain ⟨hlen, hwp⟩ := hW
  have htt1 : (1024 : ℝ) ≤ tt := by exact_mod_cast htt
  have htt0 : (0 : ℝ) < tt := by linarith
  have hsu0 : (0 : ℝ) < 2 ^ P.su := by positivity
  set R : ℝ := circR (π / 6 + ang a) with hRdef
  have hR : 0 ≤ R ∧ R ≤ 1 := by
    have a0 : 0 ≤ ang a := by unfold ang; positivity
    have a1 := ang_le ha
    rw [ang_unit] at a1
    exact Sound.Tree_.circR_nonneg (by linarith) (by linarith)
  set ε : ℝ := √2 * (1 / 2 ^ P.se + 2560 / 2 ^ P.su) with hε
  set τ : ℝ := √2 * (eT / tt) * (2 + √2 * (eT / tt)) with hτ
  -- the directions
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = 2 * π * j / P.n + ang s.p1 + ang s.A := ⟨_, rfl⟩
  have t1 : ψ - ang s.A = 2 * π * j / P.n + ang s.p1 + ((0 : ℤ) : ℝ) * (2 * π) := by rw [hψ, Int.cast_zero]; ring
  obtain ⟨l, t2⟩ : ∃ l : ℤ, ψ + ang s.A = 2 * π * j / P.n + ang s.p2 + (l : ℝ) * (2 * π) := by
    refine ⟨(((s.p1 + 2 * s.A) / 12582912 : ℕ) : ℤ), ?_⟩
    rw [← hp, ang_mod, two_mul s.A, ang_add, ang_add, hψ]
    generalize (s.p1 + (s.A + s.A)) / 12582912 = q
    push_cast
    ring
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
  -- the real side
  set b : ℝ := fine P s.B
  set B : ℝ := Real.arccos (R * Real.sin (ang s.A)) with hBdef
  have hcB : Real.cos B = R * Real.sin (ang s.A) := by
    have s0 : 0 ≤ Real.sin (ang s.A) := Real.sin_nonneg_of_nonneg_of_le_pi (by unfold ang; positivity) (by rw [← ang_half]; exact ang_le hs.A)
    exact Real.cos_arccos (by linarith [mul_nonneg hR.1 s0]) (mul_le_one₀ hR.2 s0 (Real.sin_le_one _))
  rw [sd_eq Ws.flatten _ hR.2 P.n s hs.A j hψ, sideVal_eq _ _ _ _ _ _ hcB]
  set O : ℝ² := S04.gridN N x y with hOdef
  have hD : 0 ≤ D1 := (add_nonneg (Sound.derivSum_nonneg _ 1 0 0) (Sound.derivSum_nonneg _ 0 1 0)).trans (hC.first 0)
  have hB' : |-(b - B)| ≤ fine P 1 := by rwa [abs_neg]
  have v1 := value_err (δ := fine P 1) hC hD P.nn_pos (O + R • e (ψ - ang s.A)) (β := ψ + π / 2 + b) (γ := ψ + π / 2 + B) (by rwa [show ψ + π / 2 + b - (ψ + π / 2 + B) = b - B by ring])
  have v2 := value_err (δ := fine P 1) hC hD P.nn_pos (O + R • e (ψ - ang s.A)) (β := ψ + π / 2 - b) (γ := ψ + π / 2 - B) (by rwa [show ψ + π / 2 - b - (ψ + π / 2 - B) = -(b - B) by ring])
  have v3 := value_err (δ := fine P 1) hC hD P.nn_pos (O + R • e (ψ + ang s.A)) (β := ψ + π / 2 + b + π) (γ := ψ + π / 2 + B + π)
    (by rwa [show ψ + π / 2 + b + π - (ψ + π / 2 + B + π) = b - B by ring])
  have v4 := value_err (δ := fine P 1) hC hD P.nn_pos (O + R • e (ψ + ang s.A)) (β := ψ + π / 2 - b + π) (γ := ψ + π / 2 - B + π)
    (by rwa [show ψ + π / 2 - b + π - (ψ + π / 2 - B + π) = -(b - B) by ring])
  have hM := four_sum Ws.flatten (fun w : WaveCoef => lag4 P.nn (gw w)) O (R • e (ψ - ang s.A)) (R • e (ψ + ang s.A)) (ψ + π / 2 + b) (ψ + π / 2 - b) (ψ + π / 2 + b + π)
    (ψ + π / 2 - b + π)
  rw [flat_sum hlen] at hM
  -- the integers as a sum over the waves
  have hV : (Vint (wavesOf Ws) ct sn (Xint P td ed [cP P s, cM P s]) 1 x y j : ℝ) / (2 ^ P.sx * (tt : ℝ) ^ 2) =
      ∑ z ∈ pairs Ws, (cz (ct ((waveAt Ws z.1 z.2).q.natAbs * y), (PairCert.Wave.sg ⟨(waveAt Ws z.1 z.2).q.natAbs, decide (0 ≤ (waveAt Ws z.1 z.2).q)⟩) *
          sn ((waveAt Ws z.1 z.2).q.natAbs * y)) / ((tt : ℝ) : ℂ) * (cz (ct (z.1 * x), 1 * sn (z.1 * x)) / ((tt : ℝ) : ℂ)) *
            (cz (Xint P td ed [cP P s, cM P s] z.1 z.2 j) / ((2 ^ P.sx : ℝ) : ℂ))).re := by
    rw [Vint_re, pairs, Finset.sum_sigma, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [wavesOf_num, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wavesOf_at]
    rw [← Complex.div_ofReal_re]
    congr 1
    push_cast
    field_simp
  -- wave by wave
  have hone : ∀ z ∈ pairs Ws, |(cz (ct ((waveAt Ws z.1 z.2).q.natAbs * y), (PairCert.Wave.sg ⟨(waveAt Ws z.1 z.2).q.natAbs, decide (0 ≤ (waveAt Ws z.1 z.2).q)⟩) *
          sn ((waveAt Ws z.1 z.2).q.natAbs * y)) / ((tt : ℝ) : ℂ) * (cz (ct (z.1 * x), 1 * sn (z.1 * x)) / ((tt : ℝ) : ℂ)) *
            (cz (Xint P td ed [cP P s, cM P s] z.1 z.2 j) / ((2 ^ P.sx : ℝ) : ℂ))).re -
        (fourE (waveAt Ws z.1 z.2) (lag4 P.nn (gw (waveAt Ws z.1 z.2))) O (R • e (ψ - ang s.A)) (R • e (ψ + ang s.A)) (ψ + π / 2 + b) (ψ + π / 2 - b) (ψ + π / 2 + b + π)
          (ψ + π / 2 - b + π)).re| ≤
      (1 + τ) * (√2 * (1 / 2) * (1 / 2 ^ P.sx) + (1 + ε) * (3 * (√2 * 5.6 * (0.37 * (1 / 2 ^ P.sm)))) / 2) +
        (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw) * sQ P s j (gw (waveAt Ws z.1 z.2)) + ((1 + τ) * ε + τ) / 2 * sB P s j (gw (waveAt Ws z.1 z.2)) := by
    intro z hzm
    obtain ⟨p, i⟩ := z
    rw [pairs, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hzm
    obtain ⟨hp5, hi⟩ := hzm
    simp only at hp5 hi ⊢
    have hw := (hwp p hp5).2 _ (waveAt_mem hi)
    have hzz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P (gw (waveAt Ws p i)) (r + P.mm * j)‖ ≤ √2 := by
      intro r hr j' hj'
      obtain ⟨c1, c2⟩ := hO r hr p hp5 i hi j' hj'
      have h1 := cz_err (d := td r p i j') (c := nv P (gw (waveAt Ws p i)) (r + P.mm * j')) c1 c2
      rwa [mul_one] at h1
    have h1 := oneWave h (waveAt Ws p i) p i hw.1 td ed htt0 hT hzz s hs.A hs.B R (t := 2560 / 2 ^ P.su) (fun z hz j' hj' => by
      rcases hz with rfl | rfl
      · have h1 := hd s.e1 hs.e1 p hp5 i (by rw [wavesOf_num]; exact hi) j' hj'
        rwa [wavesOf_at, hf1] at h1
      · have h1 := hd s.e2 hs.e2 p hp5 i (by rw [wavesOf_num]; exact hi) j' hj'
        rwa [wavesOf_at, hf2] at h1) x y j l t1 t2 (γ₁ := ψ + π / 2 + b) (γ₂ := ψ + π / 2 - b) (γ₃ := ψ + π / 2 + b + π) (γ₄ := ψ + π / 2 - b + π)
      (by ring) (by ring) (by ring) (by ring) hε hτ
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h1
  have hI := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hone)
  rw [Finset.sum_sub_distrib, ← hV, hM, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hcard] at hI
  -- the sums of the costs
  have hQ : ∑ z ∈ pairs Ws, sQ P s j (gw (waveAt Ws z.1 z.2)) ≤ 72 * (gs / 3) := by
    simp only [sQ, Finset.sum_add_distrib]
    have q := fun β => nodeQ_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hν β j
    linarith [q (Round.dl P s.p1 s.A + s.B), q (Round.dl P s.p1 s.A - s.B), q (Round.dr P s.p2 s.A + s.B), q (Round.dr P s.p2 s.A - s.B)]
  have hBs : ∑ z ∈ pairs Ws, sB P s j (gw (waveAt Ws z.1 z.2)) ≤ 15 * (gs / 3) := by
    simp only [sB, Finset.sum_add_distrib]
    have q := fun β => nodeB_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hgs hν β j
    linarith [q (Round.dl P s.p1 s.A + s.B), q (Round.dl P s.p1 s.A - s.B), q (Round.dr P s.p2 s.A + s.B), q (Round.dr P s.p2 s.A - s.B)]
  -- the sizes
  have u0 : 0 ≤ eT / tt := by positivity
  have u1 : eT / tt ≤ 1 / 1000 := by rw [div_le_iff₀ htt0]; linarith
  have w2 : (2560 : ℝ) / 2 ^ P.su ≤ 1 / 1000 := by rw [div_le_iff₀ hsu0]; linarith
  have w1 : (1 : ℝ) / 2 ^ P.se ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) (by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ P.se := pow_le_pow_right₀ (by norm_num) h.se_lo)
  have num := errNum (K := (Ws.flatten.length : ℝ)) (gs := gs / 3) (S := 0.37 * (1 / 2 ^ P.sm)) (W := 1 / 2 ^ P.sw) (V := 1 / 2 ^ P.sx) (Nat.cast_nonneg _) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by linarith) u0 u1 hε hτ
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have m1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw))
  have m2 := mul_le_mul_of_nonneg_left hBs (by positivity : (0 : ℝ) ≤ ((1 + τ) * ε + τ) / 2)
  have hI2 := (hI.trans (add_le_add (add_le_add le_rfl m1) m2)).trans num
  have k1 : 0 ≤ (Ws.flatten.length : ℝ) * (1 / 2 ^ P.sm) := by positivity
  have k2 : 0 ≤ gs * (1 / 2 ^ P.sw) := by positivity
  have eS : ESide P C D1 eT gs tt Ws.flatten.length = 40 * ((Ws.flatten.length : ℝ) * (1 / 2 ^ P.sm)) + 40 * (gs * (1 / 2 ^ P.sw)) + 4 * gs * (1 / 2 ^ P.se + 2560 / 2 ^ P.su) +
      3 / 4 * Ws.flatten.length * (1 / 2 ^ P.sx) + 8 * gs * (eT / tt) + 2 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2) + D1 * fine P 1) := by
    unfold ESide
    ring
  rw [eS]
  rw [abs_le] at v1 v2 v3 v4 hI2 ⊢
  constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2, v4.1, v4.2, hI2.1, hI2.2]

end

end E99Hoop.Slim.S02.Lev
