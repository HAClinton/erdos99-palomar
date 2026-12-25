module

public import E99Hoop.Wall.Family
public import E99Hoop.Wall.FamilySound

@[expose] public section

/-!
# Families near a lattice direction, the bound (Lean push HWALL, helper F)

`family_bound`: Lemma 4.5 of the text from Lemma 4.7 (`ListBound`) and the finite check `checkFam`. At the tilt `φ + x` every window gets the longest run for which
there is room, and that costs at most `F₀ + C₀|sin x|` with

`F₀ = √3/4 - (h/ℓ) Σ (G/k)(mu - lam)/K`, `C₀ = Σ [(G/k)(D/ℓ + ℓ + 1) + (G - e)ℓ]`, `D = (hi - lo)/(4K)`, `G = |A| - |ZA|`, `e = |E| + |F| - |ZE| - |ZF|`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace Fam

noncomputable section

/-- The point with the integer coordinates `p`. -/
def pt (K : ℤ) (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ) / (2 * K), (p.2 : ℝ) * (√3 / 2) / K]

theorem pt_zero (K : ℤ) (p : ℤ × ℤ) : pt K p 0 = (p.1 : ℝ) / (2 * K) := rfl
theorem pt_one (K : ℤ) (p : ℤ × ℤ) : pt K p 1 = (p.2 : ℝ) * (√3 / 2) / K := rfl

theorem sq3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

theorem one_le_dist_pt {K : ℤ} (hK : 0 < K) {p q : ℤ × ℤ} (h : Far K p q) : 1 ≤ dist (pt K p) (pt K q) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (4 * (K * K) : ℝ) ≤ (q.1 - p.1) * (q.1 - p.1) + 3 * ((q.2 - p.2) * (q.2 - p.2)) := by exact_mod_cast h
  have h2 : dist (pt K p) (pt K q) ^ 2 = ((q.1 - p.1) * (q.1 - p.1) + 3 * ((q.2 - p.2) * (q.2 - p.2)) : ℝ) / (4 * (K * K)) := by
    rw [dist_sq_eq, pt_zero, pt_zero, pt_one, pt_one]
    field_simp
    linear_combination (4 * (p.2 - q.2) ^ 2 : ℝ) * sq3
  have h3 : 1 ≤ dist (pt K p) (pt K q) ^ 2 := by
    rw [h2, le_div_iff₀ (by positivity)]
    linarith
  nlinarith [dist_nonneg (x := pt K p) (y := pt K q)]

theorem near_int {K : ℤ} (hK : 0 < K) {p c : ℤ × ℤ} (h : dist (pt K p) (site0 c) < 1) :
    (p.1 - (2 * c.1 + c.2) * K) * (p.1 - (2 * c.1 + c.2) * K) + 3 * ((p.2 - c.2 * K) * (p.2 - c.2 * K)) < 4 * (K * K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : dist (pt K p) (site0 c) ^ 2 =
      ((p.1 - (2 * c.1 + c.2) * K) * (p.1 - (2 * c.1 + c.2) * K) + 3 * ((p.2 - c.2 * K) * (p.2 - c.2 * K)) : ℝ) / (4 * (K * K)) := by
    rw [dist_sq_eq, pt_zero, pt_one, site0_zero, site0_one]
    field_simp
    linear_combination (4 * (p.2 - c.2 * K) ^ 2 : ℝ) * sq3
  have h3 : dist (pt K p) (site0 c) ^ 2 < 1 := by nlinarith [dist_nonneg (x := pt K p) (y := site0 c)]
  rw [h2, div_lt_one (by positivity)] at h3
  exact_mod_cast h3

variable {a b K : ℤ} {φ : ℝ}

theorem Dir.Lc_pt (h : Dir a b φ) (hK : 0 < K) (p : ℤ × ℤ) : Lc φ (pt K p) = √3 / 2 / √(nrm a b : ℝ) * ((lev2 a b p : ℝ) / (2 * K)) := by
  have hl := h.len_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  apply mul_left_cancel₀ hl.ne'
  have e1 : √(nrm a b : ℝ) * Lc φ (pt K p) =
      pt K p 0 * (√(nrm a b : ℝ) * Real.sin φ) + pt K p 1 * (√(nrm a b : ℝ) * Real.cos φ) := by
    rw [Lc]
    ring
  rw [e1, h.sin, h.cos, pt_zero, pt_one, lev2]
  push_cast
  field_simp
  ring

theorem Dir.Mc_pt (h : Dir a b φ) (hK : 0 < K) (p : ℤ × ℤ) : Mc φ (pt K p) = (pl4 a b p : ℝ) / (4 * K * √(nrm a b : ℝ)) := by
  have hl := h.len_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  apply mul_left_cancel₀ hl.ne'
  have e1 : √(nrm a b : ℝ) * Mc φ (pt K p) =
      pt K p 0 * (√(nrm a b : ℝ) * Real.cos φ) - pt K p 1 * (√(nrm a b : ℝ) * Real.sin φ) := by
    rw [Mc]
    ring
  rw [e1, h.sin, h.cos, pt_zero, pt_one, pl4]
  push_cast
  field_simp
  linear_combination (4 * p.2 * b : ℝ) * sq3

theorem nm_eq (a b : ℤ) : nm a b = nrm a b := by
  simp only [nm, nrm]
  ring

/-- gain per period -/
def FWin.G (w : FWin) : ℝ := (w.A.length : ℝ) - w.ZA.length
/-- gain of the two ends -/
def FWin.e0 (w : FWin) : ℝ := (w.E.length : ℝ) + w.F.length - w.ZE.length - w.ZF.length
/-- what the window takes off `F₀`, in units of `h/ℓ` -/
def FWin.off (K : ℤ) (w : FWin) : ℝ := w.G / w.k * (((w.mu : ℝ) - w.lam) / K)
/-- what it adds to `C₀` -/
def FWin.loss (K : ℤ) (l : ℝ) (w : FWin) : ℝ := w.G / w.k * (((w.hi : ℝ) - w.lo) / (4 * K) / l + l + 1) + (w.G - w.e0) * l

/-- The longest run for which there is room. -/
theorem exists_length {l s t D G e : ℝ} {k : ℕ} (hl : 0 < l) (hs : 0 < s) (hk : 1 ≤ k) (hG : 0 ≤ G) (h : (D + l ^ 2 + l) * s ≤ t) :
    ∃ q : ℕ, (D + k * l ^ 2 * q + l ^ 2 + l) * s ≤ t ∧
      G / k * (t / l) - s * (G / k * (D / l + l + 1) + (G - e) * l) ≤ (q * G + e) * (l * s) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < k * l ^ 2 * s := by positivity
  set y := (t - (D + l ^ 2 + l) * s) / (k * l ^ 2 * s) with hy
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hc.le
  have hy1 : y * (k * l ^ 2 * s) = t - (D + l ^ 2 + l) * s := div_mul_cancel₀ _ hc.ne'
  refine ⟨⌊y⌋₊, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le hy0) hc.le
    linarith
  · have h1 := (Nat.lt_floor_add_one y).le
    have h2 : 0 ≤ (⌊y⌋₊ + 1 - y) * G * (l * s) := by
      have : 0 ≤ (⌊y⌋₊ : ℝ) + 1 - y := by linarith
      positivity
    have h3 : G / k * (t / l) - s * (G / k * (D / l + l + 1) + (G - e) * l) = ((y - 1) * G + e) * (l * s) := by
      have ht : t = y * (k * l ^ 2 * s) + (D + l ^ 2 + l) * s := by linarith
      rw [ht]
      field_simp
      ring
    rw [h3]
    linarith

/-- The finite conditions (A5) in real numbers. -/
structure NumOK (K : ℤ) (l X : ℝ) (w : FWin) : Prop where
  k : 1 ≤ w.k
  G : 0 ≤ w.G
  lam : (0 : ℝ) ≤ w.lam
  ml : (w.lam : ℝ) ≤ w.mu
  lo : (w.lo : ℝ) * X ≤ 3 * w.lam
  hi : -(w.hi : ℝ) * X ≤ 3 * w.lam
  room : (((w.hi : ℝ) - w.lo) / (4 * K) + l ^ 2 + l) * X ≤ √3 / 2 * ((w.mu - w.lam) / K)
  mu : (w.mu : ℝ) / K ≤ 1 - X ^ 2 / 2

theorem numWin_sound (hK : 0 < K) (hN : 0 < nm a b) {L Xn Xd : ℤ} (hL : 0 ≤ L) (hL2 : 1000000 * nm a b ≤ L * L) (hXn : 0 < Xn) (hXd : 0 < Xd)
    {w : FWin} (h : numWin a b K L Xn Xd w = true) : NumOK K (√(nrm a b : ℝ)) ((Xn : ℝ) / Xd) w := by
  simp only [numWin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hml⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hXn' : (0 : ℝ) < Xn := by exact_mod_cast hXn
  have hXd' : (0 : ℝ) < Xd := by exact_mod_cast hXd
  have hNr : (0 : ℝ) < nrm a b := by
    rw [← nm_eq]
    exact_mod_cast hN
  have hsq : √(nrm a b : ℝ) ^ 2 = nrm a b := Real.sq_sqrt hNr.le
  have hl : √(nrm a b : ℝ) ≤ L / 1000 := by
    apply Real.sqrt_le_iff.2 ⟨by have : (0 : ℝ) ≤ L := by exact_mod_cast hL
                                 positivity, ?_⟩
    have : (1000000 * (nrm a b : ℝ)) ≤ L * L := by
      rw [← nm_eq]
      exact_mod_cast hL2
    linarith
  have h866 : (866 / 1000 : ℝ) ≤ √3 / 2 := by
    have : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h4' : (w.lo : ℝ) * Xn ≤ 3 * w.lam * Xd := by exact_mod_cast h4
  have h5' : -(w.hi : ℝ) * Xn ≤ 3 * w.lam * Xd := by exact_mod_cast h5
  have h6' : (((w.hi : ℝ) - w.lo) * 1000 + 4 * K * (1000 * nrm a b + L)) * Xn ≤ 3464 * (w.mu - w.lam) * Xd := by
    rw [← nm_eq]
    exact_mod_cast h6
  have h7' : 2 * (w.mu : ℝ) * (Xd * Xd) ≤ K * (2 * (Xd * Xd) - Xn * Xn) := by exact_mod_cast h7
  refine ⟨h1, ?_, by exact_mod_cast h3, by exact_mod_cast hml, ?_, ?_, ?_, ?_⟩
  · have : (w.ZA.length : ℝ) ≤ w.A.length := by exact_mod_cast h2
    simp only [FWin.G]
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ hXd']
    exact h4'
  · rw [← mul_div_assoc, div_le_iff₀ hXd']
    exact h5'
  · have e1 : (((w.hi : ℝ) - w.lo) / (4 * K) + √(nrm a b : ℝ) ^ 2 + √(nrm a b : ℝ)) * (Xn / Xd) ≤
        (((w.hi : ℝ) - w.lo) * 1000 + 4 * K * (1000 * nrm a b + L)) * Xn / (4000 * K * Xd) := by
      have e2 : (((w.hi : ℝ) - w.lo) * 1000 + 4 * K * (1000 * nrm a b + L)) * Xn / (4000 * K * Xd) =
          (((w.hi : ℝ) - w.lo) / (4 * K) + nrm a b + L / 1000) * (Xn / Xd) := by
        field_simp
        ring
      rw [e2, hsq]
      gcongr
    have hml1 : (w.lam : ℝ) ≤ w.mu := by exact_mod_cast hml
    have hml2 : (0 : ℝ) ≤ w.mu - w.lam := by linarith
    have hml' : (0 : ℝ) ≤ (w.mu - w.lam) / K := div_nonneg hml2 hK'.le
    have e3 : (((w.hi : ℝ) - w.lo) * 1000 + 4 * K * (1000 * nrm a b + L)) * Xn / (4000 * K * Xd) ≤ 866 / 1000 * ((w.mu - w.lam) / K) := by
      rw [div_le_iff₀ (by positivity)]
      have : 866 / 1000 * (((w.mu : ℝ) - w.lam) / K) * (4000 * K * Xd) = 3464 * (w.mu - w.lam) * Xd := by
        field_simp
        ring
      rw [this]
      exact h6'
    exact e1.trans (e3.trans (mul_le_mul_of_nonneg_right h866 hml'))
  · rw [div_pow, div_le_iff₀ hK']
    have : (1 - (Xn : ℝ) ^ 2 / Xd ^ 2 / 2) * K = K * (2 * (Xd * Xd) - Xn * Xn) / (2 * (Xd * Xd)) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    linarith

/-- **One window at one tilt**: a finite set of points and one of sites that satisfy what `runs_cost` asks, with the gain of Lemma 4.5. `ε = ±1` is the sign of `x`. -/
theorem exists_run (hD : Dir a b φ) (hK : 0 < K) {w : FWin} {X s ε : ℝ} (hw : WinOK a b K w) (hn : NumOK K (√(nrm a b : ℝ)) X w)
    (hε : ε = 1 ∨ ε = -1) (hs : 0 < s) (hsX : s ≤ X) :
    ∃ (A : Finset ℝ²) (Z : Finset (ℤ × ℤ)) (m0 m1 : ℝ), Sep (A : Set ℝ²) ∧ (∀ p ∈ A, Lc φ p ≤ √3 / 2 / √(nrm a b : ℝ) * (w.lam / K)) ∧
      (∀ p ∈ A, m0 ≤ ε * Mc φ p ∧ ε * Mc φ p ≤ m1) ∧
      (∀ p ∈ A, ∀ c : ℤ × ℤ, dist p (site0 c) < 1 → a * c.2 - b * c.1 ≤ 0 → c ∈ Z) ∧
      0 ≤ √3 / 2 / √(nrm a b : ℝ) * (w.lam / K) + m1 * s ∧
      √3 / 2 / √(nrm a b : ℝ) * (w.lam / K) + (m1 - m0 + √(nrm a b : ℝ) + 1) * s ≤ √3 / 2 / √(nrm a b : ℝ) * (w.mu / K) ∧
      √3 / 2 / √(nrm a b : ℝ) * w.off K - s * w.loss K (√(nrm a b : ℝ)) ≤ ((A.card : ℝ) - Z.card) * (√(nrm a b : ℝ) * s) := by
  classical
  have hl := hD.len_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hNl : √(nrm a b : ℝ) ^ 2 = nrm a b := Real.sq_sqrt (by exact_mod_cast hD.pos.le)
  set l := √(nrm a b : ℝ) with hldef
  have h3 : (3 : ℝ) ≤ 4 * (√3 / 2) := by
    have : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hroom : (((w.hi : ℝ) - w.lo) / (4 * K) + l ^ 2 + l) * s ≤ √3 / 2 * ((w.mu - w.lam) / K) := by
    rcases le_or_gt 0 (((w.hi : ℝ) - w.lo) / (4 * K) + l ^ 2 + l) with h | h
    · exact (mul_le_mul_of_nonneg_left hsX h).trans hn.room
    · -- then the right side is not negative
      have h5 : 0 ≤ (w.mu : ℝ) - w.lam := by linarith [hn.ml]
      have h6 : 0 ≤ √3 / 2 * (((w.mu : ℝ) - w.lam) / K) := by positivity
      exact (mul_neg_of_neg_of_pos h hs).le.trans h6
  obtain ⟨q, hq1, hq2⟩ := exists_length (e := w.e0) hl hs hn.k hn.G hroom
  -- the points and the sites
  have hinj : ((runL a b K w q).map (pt K)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (hw.sep q).imp fun {p p'} h he => ?_
    have := one_le_dist_pt hK h
    rw [he, dist_self] at this
    linarith
  set A : Finset ℝ² := ((runL a b K w q).map (pt K)).toFinset with hA
  set Z : Finset (ℤ × ℤ) := (runZ a b w q).toFinset with hZ
  have hcA : (A.card : ℝ) = w.E.length + q * w.A.length + w.F.length := by
    rw [hA, List.toFinset_card_of_nodup hinj, List.length_map, length_runL]
    push_cast
    ring
  have hcZ : (Z.card : ℝ) ≤ w.ZE.length + q * w.ZA.length + w.ZF.length := by
    have : Z.card ≤ w.ZE.length + q * w.ZA.length + w.ZF.length := (List.toFinset_card_le _).trans (length_runZ a b w q).le
    exact_mod_cast this
  have hmem : ∀ p ∈ A, ∃ z ∈ runL a b K w q, pt K z = p := fun p hp => List.mem_map.1 (List.mem_toFinset.1 hp)
  have hsepA : Sep (A : Set ℝ²) := by
    intro p hp p' hp' hne
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    obtain ⟨z', hz', rfl⟩ := hmem p' hp'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hz'
    have hpw := List.pairwise_iff_getElem.1 (hw.sep q)
    rcases lt_trichotomy i j with h | h | h
    · exact one_le_dist_pt hK (hpw i j hi hj h)
    · subst h
      exact absurd rfl hne
    · rw [dist_comm]
      exact one_le_dist_pt hK (hpw j i hj hi h)
  have hlow : ∀ p ∈ A, Lc φ p ≤ √3 / 2 / l * (w.lam / K) := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    rw [hD.Lc_pt hK]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hK']
    have : (lev2 a b z : ℝ) ≤ 2 * w.lam := by exact_mod_cast hw.lev q z hz
    nlinarith
  set u0 : ℝ := w.lo / (4 * K * l) with hu0
  set u1 : ℝ := (w.hi + 4 * w.k * l ^ 2 * K * q) / (4 * K * l) with hu1
  have hpl : ∀ p ∈ A, u0 ≤ Mc φ p ∧ Mc φ p ≤ u1 := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    rw [hD.Mc_pt hK]
    have h := hw.pl q z hz
    have h1 : (w.lo : ℝ) ≤ pl4 a b z := by exact_mod_cast h.1
    have h2 : (pl4 a b z : ℝ) ≤ w.hi + 4 * w.k * l ^ 2 * K * q := by
      rw [hNl, ← nm_eq]
      exact_mod_cast h.2
    constructor
    · exact div_le_div_of_nonneg_right h1 (by positivity)
    · exact div_le_div_of_nonneg_right h2 (by positivity)
  have hnear : ∀ p ∈ A, ∀ c : ℤ × ℤ, dist p (site0 c) < 1 → a * c.2 - b * c.1 ≤ 0 → c ∈ Z := by
    intro p hp c hc hc'
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    exact List.mem_toFinset.2 (hw.near q z hz c (near_int hK hc) hc')
  have hdiff : u1 - u0 = (((w.hi : ℝ) - w.lo) / (4 * K) + w.k * l ^ 2 * q) / l := by
    rw [hu1, hu0]
    field_simp
    ring
  have hroom' : √3 / 2 / l * (w.lam / K) + (u1 - u0 + l + 1) * s ≤ √3 / 2 / l * (w.mu / K) := by
    rw [hdiff]
    have e1 : √3 / 2 / l * (w.mu / K) - √3 / 2 / l * (w.lam / K) = √3 / 2 * ((w.mu - w.lam) / K) / l := by ring
    have e2 : ((((w.hi : ℝ) - w.lo) / (4 * K) + w.k * l ^ 2 * q) / l + l + 1) * s =
        ((((w.hi : ℝ) - w.lo) / (4 * K) + w.k * l ^ 2 * q + l ^ 2 + l) * s) / l := by
      field_simp
    have e3 := div_le_div_of_nonneg_right hq1 hl.le
    rw [e2]
    linarith
  have hgain : √3 / 2 / l * w.off K - s * w.loss K l ≤ ((A.card : ℝ) - Z.card) * (l * s) := by
    have h1 : ((q : ℝ) * w.G + w.e0) * (l * s) ≤ ((A.card : ℝ) - Z.card) * (l * s) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hcA]
      simp only [FWin.G, FWin.e0]
      linarith
    refine le_trans (le_of_eq ?_) (hq2.trans h1)
    simp only [FWin.off, FWin.loss]
    ring
  -- the start of the window isn't negative
  have hX3 : ∀ t : ℝ, t * X ≤ 3 * w.lam → t * s ≤ 4 * (√3 / 2) * w.lam := by
    intro t ht
    have h4 : 3 * (w.lam : ℝ) ≤ 4 * (√3 / 2) * w.lam := mul_le_mul_of_nonneg_right h3 hn.lam
    rcases le_or_gt 0 t with h | h
    · exact (mul_le_mul_of_nonneg_left hsX h).trans (ht.trans h4)
    · have h5 : t * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le hs.le
      have h6 := hn.lam
      have : 0 ≤ 4 * (√3 / 2) * (w.lam : ℝ) := by positivity
      linarith
  have base : √3 / 2 / l * (w.lam / K) = 4 * (√3 / 2) * w.lam / (4 * K * l) := by
    field_simp
  rcases hε with rfl | rfl
  · refine ⟨A, Z, u0, u1, hsepA, hlow, fun p hp => by simpa using hpl p hp, hnear, ?_, hroom', hgain⟩
    have h1 := hX3 _ hn.hi
    have h2 : 0 ≤ 4 * (w.k : ℝ) * l ^ 2 * K * q * s := by positivity
    rw [base, hu1, div_mul_eq_mul_div, ← add_div]
    exact div_nonneg (by linarith) (by positivity)
  · refine ⟨A, Z, -u1, -u0, hsepA, hlow, fun p hp => ?_, hnear, ?_, ?_, hgain⟩
    · have := hpl p hp
      constructor <;> linarith
    · have h1 := hX3 _ hn.lo
      rw [base, hu0, neg_mul, div_mul_eq_mul_div, ← sub_eq_add_neg, ← sub_div]
      exact div_nonneg (by linarith) (by positivity)
    · have : -u0 - -u1 = u1 - u0 := by ring
      rw [this]
      exact hroom'

/-- **Lemma 4.5 (families near a lattice direction)**, from Lemma 4.7 and the finite check: at every good tilt `τ ≠ φ` within `Xn/Xd` of the direction `φ` of
`v = (a, b)` there is a wall of cost at most `√3/4 - (h/ℓ) Σ off + |sin(τ - φ)| Σ loss`, the sums over the windows. -/
theorem family_bound_sin (hB : ListBound) (hD : Dir a b φ) {L Xn Xd : ℤ} {W : List FWin} (hW : checkFam a b K L Xn Xd W = true) {τ : ℝ} (hG : GoodTilt τ)
    (hne : τ ≠ φ) (hX : |τ - φ| ≤ (Xn : ℝ) / Xd) :
    ∃ c ∈ wallCosts τ, c ≤ √3 / 4 - √3 / 2 / √(nrm a b : ℝ) * (W.map (FWin.off K)).sum +
      |Real.sin (τ - φ)| * (W.map (FWin.loss K (√(nrm a b : ℝ)))).sum := by
  simp only [checkFam, Bool.and_eq_true, decide_eq_true_eq, pw_iff, List.all_eq_true] at hW
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, hN⟩, hL⟩, hL2⟩, hXn⟩, hXd⟩, hord⟩, hall⟩ := hW
  have hXd0 : 0 < Xd := by omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hXd' : (0 : ℝ) < Xd := by exact_mod_cast hXd0
  have hl := hD.len_pos
  set x := τ - φ with hx
  have hτ : τ = φ + x := by rw [hx]; ring
  have hx0 : x ≠ 0 := sub_ne_zero.2 hne
  have hX2 : (Xn : ℝ) / Xd ≤ 1 / 2 := by
    rw [div_le_iff₀ hXd']
    have : (2 * Xn : ℝ) ≤ Xd := by exact_mod_cast hXd
    linarith
  have hxabs := abs_le.1 (hX.trans hX2)
  have hpi := Real.pi_gt_three
  have hsin0 : Real.sin x ≠ 0 := by
    intro h
    exact hx0 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h)
  have hs : 0 < |Real.sin x| := abs_pos.2 hsin0
  have hsX : |Real.sin x| ≤ (Xn : ℝ) / Xd := Real.abs_sin_le_abs.trans hX
  have hcos : 1 - ((Xn : ℝ) / Xd) ^ 2 / 2 ≤ Real.cos x := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 : x ^ 2 ≤ ((Xn : ℝ) / Xd) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hX 2
    linarith
  have hcos0 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨ε, hε, hsin⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Real.sin x = ε * |Real.sin x| := by
    rcases le_total 0 (Real.sin x) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have hnum : ∀ i : Fin W.length, NumOK K (√(nrm a b : ℝ)) ((Xn : ℝ) / Xd) W[i] :=
    fun i => numWin_sound hK hN hL hL2 hXn hXd0 (hall _ (List.getElem_mem _)).1
  have hrun := fun i : Fin W.length => exists_run hD hK (checkWin_sound hK hN (hall W[i] (List.getElem_mem _)).2) (hnum i) hε hs hsX
  choose A Z m0 m1 h1 h2 h3 h4 h5 h6 h7 using hrun
  have hσ : 0 ≤ √3 / 2 / √(nrm a b : ℝ) := by positivity
  have hG' : GoodTilt (φ + x) := by rwa [← hτ]
  have hmain := runs_cost hB hD hG' hcos0 hs.le hε hsin A Z (fun i => √3 / 2 / √(nrm a b : ℝ) * (W[i].lam / K))
    (fun i => √3 / 2 / √(nrm a b : ℝ) * (W[i].mu / K)) m0 m1 h1 h2 h3 h4 ?_ h5 h6 ?_ ?_
  rw [← hτ] at hmain
  refine ⟨_, hmain, ?_⟩
  · have e1 : (W.map (FWin.off K)).sum = ∑ i : Fin W.length, FWin.off K W[i] := (Fin.sum_univ_fun_getElem W _).symm
    have e2 : (W.map (FWin.loss K (√(nrm a b : ℝ)))).sum = ∑ i : Fin W.length, FWin.loss K (√(nrm a b : ℝ)) W[i] := (Fin.sum_univ_fun_getElem W _).symm
    have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h7 i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h8
    rw [e1, e2]
    linarith
  · intro i
    exact mul_nonneg hσ (div_nonneg (hnum i).lam hK'.le)
  · intro i j hij
    have h := List.pairwise_iff_getElem.1 hord i j i.2 j.2 hij
    have h' : (W[i].mu : ℝ) ≤ W[j].lam := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h' hK'.le) hσ
  · intro i
    exact mul_le_mul_of_nonneg_left ((hnum i).mu.trans hcos) hσ

/-- The same with two numbers `F₀`, `C₀` and the angle itself. -/
theorem family_bound (hB : ListBound) (hD : Dir a b φ) {L Xn Xd : ℤ} {W : List FWin} (hW : checkFam a b K L Xn Xd W = true) {F₀ C₀ : ℝ}
    (hF : √3 / 4 - √3 / 2 / √(nrm a b : ℝ) * (W.map (FWin.off K)).sum ≤ F₀) (hC : (W.map (FWin.loss K (√(nrm a b : ℝ)))).sum ≤ C₀) (hC0 : 0 ≤ C₀)
    {τ : ℝ} (hG : GoodTilt τ) (hne : τ ≠ φ) (hX : |τ - φ| ≤ (Xn : ℝ) / Xd) : ∃ c ∈ wallCosts τ, c ≤ F₀ + C₀ * |τ - φ| := by
  obtain ⟨c, hc, h⟩ := family_bound_sin hB hD hW hG hne hX
  refine ⟨c, hc, h.trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hC (abs_nonneg (Real.sin (τ - φ)))
  have h2 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs (x := τ - φ)) hC0
  linarith

end

end Fam

end E99Hoop
