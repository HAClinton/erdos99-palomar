module

public import E99Hoop.Wall.Statements

@[expose] public section

/-!
# Families near a lattice direction, the geometry (Lean push HWALL, helper F)

Lemma 4.5 of the text, as a corollary of Lemma 4.7 (`ListBound`). `v = (a, b)` is a primitive lattice vector of length `ℓ` that points down by the angle `φ`; the
tilt is `φ + x` with `x` small. Along a lattice line in the direction `v` the depth moves in steps of `ℓ|sin x|`, so a window of that depth length holds exactly one
site of each line, and a template that is a whole run of the text can be put there. `runs_valid`: (W1) and (W2) then follow from one inequality for each window.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace Fam

noncomputable section

/-- The height over the line through 0 with the direction `(cos φ, -sin φ)`. -/
def Lc (φ : ℝ) (p : ℝ²) : ℝ := p 0 * Real.sin φ + p 1 * Real.cos φ

/-- The place along that line. -/
def Mc (φ : ℝ) (p : ℝ²) : ℝ := p 0 * Real.cos φ - p 1 * Real.sin φ

theorem ht_eq (φ x : ℝ) (p : ℝ²) : ht (φ + x) p = Real.cos x * Lc φ p + Real.sin x * Mc φ p := by
  simp only [ht, Lc, Mc, Real.sin_add, Real.cos_add]
  ring

theorem Mc_sub (φ : ℝ) (p q : ℝ²) : Mc φ (p - q) = Mc φ p - Mc φ q := by
  simp only [Mc, PiLp.sub_apply]
  ring

theorem abs_Mc_sub_le (φ : ℝ) (p q : ℝ²) : |Mc φ p - Mc φ q| ≤ dist p q := by
  apply abs_le_of_sq_le_sq _ dist_nonneg
  have h := Real.sin_sq_add_cos_sq φ
  have h1 : dist p q ^ 2 - (Mc φ p - Mc φ q) ^ 2 = (Lc φ p - Lc φ q) ^ 2 := by
    rw [dist_sq_eq]
    simp only [Mc, Lc]
    linear_combination (-(p 0 - q 0) ^ 2 - (p 1 - q 1) ^ 2) * h
  nlinarith [sq_nonneg (Lc φ p - Lc φ q)]

theorem site0_zero (c : ℤ × ℤ) : site0 c 0 = c.1 + c.2 / 2 := by
  simp only [site0, PiLp.add_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul, zero_add, Real.cos_zero, Real.cos_pi_div_three]
  ring

theorem site0_one (c : ℤ × ℤ) : site0 c 1 = c.2 * (√3 / 2) := by
  simp only [site0, PiLp.add_apply, PiLp.smul_apply, e_one_coord, smul_eq_mul, zero_add, Real.sin_zero, Real.sin_pi_div_three]
  ring

/-- `|v|² = a² + ab + b²`. -/
def nrm (a b : ℤ) : ℤ := a ^ 2 + a * b + b ^ 2

/-- The primitive lattice vector `v = (a, b)` has the direction `(cos φ, -sin φ)`. -/
structure Dir (a b : ℤ) (φ : ℝ) : Prop where
  cop : IsCoprime a b
  pos : 0 < nrm a b
  cos : √(nrm a b : ℝ) * Real.cos φ = a + b / 2
  sin : √(nrm a b : ℝ) * Real.sin φ = -(b * (√3 / 2))

section
variable {a b : ℤ} {φ : ℝ}

theorem Dir.len_pos (h : Dir a b φ) : 0 < √(nrm a b : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h.pos)

theorem Dir.len_sq (h : Dir a b φ) : √(nrm a b : ℝ) ^ 2 = (a : ℝ) ^ 2 + a * b + b ^ 2 := by
  rw [Real.sq_sqrt (by exact_mod_cast h.pos.le)]
  simp [nrm]

/-- The height of a site is its level times `σ = (√3/2)/ℓ`. -/
theorem Dir.Lc_site (h : Dir a b φ) (c : ℤ × ℤ) :
    Lc φ (site0 c) = √3 / 2 / √(nrm a b : ℝ) * ((a * c.2 - b * c.1 : ℤ) : ℝ) := by
  have hl := h.len_pos
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne', Lc, site0_zero, site0_one]
  push_cast
  linear_combination ((c.1 : ℝ) + c.2 / 2) * h.sin + ((c.2 : ℝ) * (√3 / 2)) * h.cos

/-- The sites on the line through 0 are the multiples of `v`. -/
theorem Dir.exists_mul (h : Dir a b φ) {c : ℤ × ℤ} (hc : a * c.2 - b * c.1 = 0) :
    ∃ m : ℤ, c = (m * a, m * b) ∧ Mc φ (site0 c) = m * √(nrm a b : ℝ) := by
  have hl := h.len_pos
  obtain ⟨u, w, huw⟩ := h.cop
  have h1 : c.1 = (u * c.1 + w * c.2) * a := by linear_combination (-c.1) * huw - w * hc
  have h2 : c.2 = (u * c.1 + w * c.2) * b := by linear_combination (-c.2) * huw + u * hc
  refine ⟨u * c.1 + w * c.2, Prod.ext h1 h2, ?_⟩
  generalize u * c.1 + w * c.2 = m at h1 h2
  apply mul_right_cancel₀ hl.ne'
  have h3 : (c.1 : ℝ) = m * a := by exact_mod_cast h1
  have h4 : (c.2 : ℝ) = m * b := by exact_mod_cast h2
  have h5 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [Mc, site0_zero, site0_one, h3, h4]
  linear_combination (m * a + m * b / 2 : ℝ) * h.cos - (m * b * (√3 / 2) : ℝ) * h.sin - (m : ℝ) * h.len_sq + (m * b ^ 2 / 4 : ℝ) * h5

end

/-- **Runs give a valid list.** `ε = ±1` is the sign of `x`, `s = |sin x|`. The points of the template `i` have heights at most `lo i` and places (counted in the
direction in which the depth falls) in `[m0 i, m1 i]`; all sites of level at most 0 that are nearer than 1 to them are taken out; and the window has room:
`lo + (m1 - m0 + ℓ + 1)s ≤ hi`. The windows are in order, below the next lattice line. -/
theorem runs_valid {n : ℕ} {a b : ℤ} {φ x s ε : ℝ} (hD : Dir a b φ) (hx : 0 < Real.cos x) (hs : 0 ≤ s) (hε : ε = 1 ∨ ε = -1)
    (hsin : Real.sin x = ε * s) (A : Fin n → Finset ℝ²) (Z : Fin n → Finset (ℤ × ℤ)) (lo hi m0 m1 : Fin n → ℝ)
    (hsep : ∀ i, Sep (A i : Set ℝ²)) (hlow : ∀ i, ∀ p ∈ A i, Lc φ p ≤ lo i)
    (hm : ∀ i, ∀ p ∈ A i, m0 i ≤ ε * Mc φ p ∧ ε * Mc φ p ≤ m1 i)
    (hZ : ∀ i, ∀ p ∈ A i, ∀ c : ℤ × ℤ, dist p (site0 c) < 1 → a * c.2 - b * c.1 ≤ 0 → c ∈ Z i)
    (hlo : ∀ i, 0 ≤ lo i) (hlo' : ∀ i, 0 ≤ lo i + m1 i * s)
    (hroom : ∀ i, lo i + (m1 i - m0 i + √(nrm a b : ℝ) + 1) * s ≤ hi i)
    (hord : ∀ i j, i < j → hi i ≤ lo j) (hhi : ∀ i, hi i ≤ √3 / 2 / √(nrm a b : ℝ) * Real.cos x) :
    ListValid (φ + x) (fun i => (⟨Z i, A i, lo i + m1 i * s, lo i + (m1 i + √(nrm a b : ℝ)) * s⟩ : Tmpl)) := by
  have hl := hD.len_pos
  set l := √(nrm a b : ℝ) with hldef
  have hls : 0 ≤ l * s := mul_nonneg hl.le hs
  have hσ : 0 < √3 / 2 / l := by positivity
  have hσx : 0 < √3 / 2 / l * Real.cos x := mul_pos hσ hx
  have hht : ∀ p, ht (φ + x) p = Real.cos x * Lc φ p + s * (ε * Mc φ p) := by
    intro p
    rw [ht_eq, hsin]
    ring
  have hεabs : ∀ t : ℝ, |ε * t| = |t| := by
    intro t
    rcases hε with h | h <;> simp [h]
  have hnear : ∀ p q : ℝ², dist p q < 1 → |ε * Mc φ p - ε * Mc φ q| < 1 := by
    intro p q h
    rw [← mul_sub, hεabs]
    exact (abs_Mc_sub_le φ p q).trans_lt h
  -- a site of level m
  have hsite : ∀ c : ℤ × ℤ, ht (φ + x) (site0 c) =
      √3 / 2 / l * Real.cos x * ((a * c.2 - b * c.1 : ℤ) : ℝ) + s * (ε * Mc φ (site0 c)) := by
    intro c
    rw [hht, hD.Lc_site]
    ring
  refine ⟨hsep, hlo', fun i => ?_, fun i p hp => ?_, fun i p hp c hc hd => ?_, fun i j c hij p hp q hq hd => ?_⟩
  · show lo i + m1 i * s ≤ lo i + (m1 i + l) * s
    nlinarith
  · show ht (φ + x) p ≤ lo i + m1 i * s
    rw [hht]
    have h1 := mul_le_mul_of_nonneg_left (hm i p hp).2 hs
    have h2 := mul_le_mul_of_nonneg_left (hlow i p hp) hx.le
    have h3 := mul_le_mul_of_nonneg_right (Real.cos_le_one x) (hlo i)
    linarith
  · show lo i + (m1 i + l) * s ≤ ht (φ + x) (site0 c)
    have h1 : 1 ≤ a * c.2 - b * c.1 := by
      by_contra h
      exact hc (hZ i p hp c hd (by omega))
    have h1' : (1 : ℝ) ≤ ((a * c.2 - b * c.1 : ℤ) : ℝ) := by exact_mod_cast h1
    have h2 := (abs_lt.1 (hnear _ _ hd)).2
    have h3 := mul_le_mul_of_nonneg_left (show m0 i - 1 ≤ ε * Mc φ (site0 c) by linarith [(hm i p hp).1]) hs
    have h4 := mul_le_mul_of_nonneg_left h1' hσx.le
    rw [hsite]
    linarith [hroom i, hhi i]
  · show lo i + (m1 i + l) * s - ht (φ + x) (site0 c) ≤ lo j + m1 j * s ∨ lo j + (m1 j + l) * s ≤ lo i + m1 i * s - ht (φ + x) (site0 c)
    have hd' := abs_lt.1 (hnear _ _ hd)
    rw [Mc_sub] at hd'
    have hp' := hm i p hp
    have hq' := hm j q hq
    have e1 : ε * (Mc φ p - Mc φ q) = ε * Mc φ p - ε * Mc φ q := by ring
    rw [e1] at hd'
    rw [hsite]
    -- the two bounds for the place of the site
    have hb1 := mul_le_mul_of_nonneg_left (show m0 i - m1 j - 1 ≤ ε * Mc φ (site0 c) by linarith) hs
    have hb2 := mul_le_mul_of_nonneg_left (show ε * Mc φ (site0 c) ≤ m1 i - m0 j + 1 by linarith) hs
    have hri := hroom i
    have hrj := hroom j
    rcases lt_trichotomy (a * c.2 - b * c.1) 0 with h | h | h
    · right
      have h1 : ((a * c.2 - b * c.1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : a * c.2 - b * c.1 ≤ -1)
      have h4 := mul_le_mul_of_nonneg_left h1 hσx.le
      linarith [hhi j, hlo i]
    · rw [h, Int.cast_zero, mul_zero, zero_add]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · left
        linarith [hord i j hlt]
      · obtain ⟨m, hm1, hm2⟩ := hD.exists_mul h
        have hm0 : m ≠ 0 := by
          rintro rfl
          exact hij heq (by rw [hm1]; ext <;> simp)
        subst heq
        rw [← hldef] at hm2
        rw [hm2]
        have key : ∃ t : ℤ, t ≠ 0 ∧ ε * (m * l) = t * l := by
          rcases hε with h' | h'
          · exact ⟨m, hm0, by rw [h']; ring⟩
          · exact ⟨-m, by omega, by rw [h']; push_cast; ring⟩
        obtain ⟨t, ht0, ht1⟩ := key
        rw [ht1]
        rcases lt_or_gt_of_ne ht0 with h' | h'
        · right
          have h2 : (t : ℝ) ≤ -1 := by exact_mod_cast (by omega : t ≤ -1)
          have := mul_le_mul_of_nonneg_right h2 hls
          linarith
        · left
          have h2 : (1 : ℝ) ≤ t := by exact_mod_cast h'
          have := mul_le_mul_of_nonneg_right h2 hls
          linarith
      · right
        linarith [hord j i hgt]
    · left
      have h1 : (1 : ℝ) ≤ ((a * c.2 - b * c.1 : ℤ) : ℝ) := by exact_mod_cast h
      have h4 := mul_le_mul_of_nonneg_left h1 hσx.le
      linarith [hhi i, hlo j]

/-- With Lemma 4.7: the cost of the wall of a list of runs. -/
theorem runs_cost (hB : ListBound) {n : ℕ} {a b : ℤ} {φ x s ε : ℝ} (hD : Dir a b φ) (hG : GoodTilt (φ + x)) (hx : 0 < Real.cos x) (hs : 0 ≤ s)
    (hε : ε = 1 ∨ ε = -1) (hsin : Real.sin x = ε * s) (A : Fin n → Finset ℝ²) (Z : Fin n → Finset (ℤ × ℤ)) (lo hi m0 m1 : Fin n → ℝ)
    (hsep : ∀ i, Sep (A i : Set ℝ²)) (hlow : ∀ i, ∀ p ∈ A i, Lc φ p ≤ lo i)
    (hm : ∀ i, ∀ p ∈ A i, m0 i ≤ ε * Mc φ p ∧ ε * Mc φ p ≤ m1 i)
    (hZ : ∀ i, ∀ p ∈ A i, ∀ c : ℤ × ℤ, dist p (site0 c) < 1 → a * c.2 - b * c.1 ≤ 0 → c ∈ Z i)
    (hlo : ∀ i, 0 ≤ lo i) (hlo' : ∀ i, 0 ≤ lo i + m1 i * s)
    (hroom : ∀ i, lo i + (m1 i - m0 i + √(nrm a b : ℝ) + 1) * s ≤ hi i)
    (hord : ∀ i j, i < j → hi i ≤ lo j) (hhi : ∀ i, hi i ≤ √3 / 2 / √(nrm a b : ℝ) * Real.cos x) :
    √3 / 4 - ∑ i, (((A i).card : ℝ) - (Z i).card) * (√(nrm a b : ℝ) * s) ∈ wallCosts (φ + x) := by
  have h := hB n (φ + x) _ hG (runs_valid hD hx hs hε hsin A Z lo hi m0 m1 hsep hlow hm hZ hlo hlo' hroom hord hhi)
  convert h using 4 with i
  simp only [Tmpl.gain]
  ring

end

end Fam

end E99Hoop
