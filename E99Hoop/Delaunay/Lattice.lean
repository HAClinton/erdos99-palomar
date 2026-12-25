module

public import E99Hoop.Delaunay.Region

@[expose] public section

/-!
# Delaunay library 11: near a unit lattice the triangles are the lattice's (L10; Lean push HDEL)

Setting: `𝒯` a Delaunay triangulation of the finite set `Y`, `a` a site of the unit lattice with a row in the direction `e θ`, `σ ≤ 1/100`, all points of `Y`
within 3 of `a` within `σ` of a site, every site within 2 of `a` within `σ` of a point of `Y`, and `y₀ ∈ Y` within `σ` of `a`.
- `IsDelaunay.triangle_at_site`: an admissible triangle of `𝒯` with the corner `y₀` has its two other corners within `σ` of two consecutive neighbours
  `a + e(θ + k·60°)`, `a + e(θ + (k+1)·60°)` of `a`, in the counterclockwise order.
- `IsDelaunay.six_triangles`: if all triangles of `𝒯` at `y₀` are admissible, each of the six `k` occurs (and once only, by `edge_unique`).
This is the central step of the proof of Lemma 3.9. The text allows any absolute `σ_*`; here it is 1/100.
Degenerate cases: lattice triangles with sides (1, 1, √3), (1, √3, 2), (√3, √3, √3), (1, 1, 2), (2, 2, 2) have a site within .4 of the
centre of the circle, so none of them is close to a triangle of `𝒯`.
-/

open scoped EuclideanGeometry
open Real Set MeasureTheory

namespace E99Hoop

noncomputable section

/-- The lattice vector with integer coordinates `i`, `j`. -/
def lv (θ : ℝ) (i j : ℤ) : ℝ² := (i : ℝ) • e θ + (j : ℝ) • e (θ + π / 3)

/-- The square of its length. -/
def nn (i j : ℤ) : ℤ := i ^ 2 + i * j + j ^ 2

theorem norm_lv_sq (θ : ℝ) (i j : ℤ) : ‖lv θ i j‖ ^ 2 = (nn i j : ℝ) := by
  rw [lv, norm_sq_lat, nn]
  push_cast
  ring

theorem lv_sub (θ : ℝ) (i j k l : ℤ) : lv θ k l - lv θ i j = lv θ (k - i) (l - j) := by
  simp only [lv]
  push_cast
  module

theorem dist_lv (θ : ℝ) (a : ℝ²) (i j k l : ℤ) : dist (a + lv θ i j) (a + lv θ k l) ^ 2 = (nn (k - i) (l - j) : ℝ) := by
  rw [dist_comm, dist_add_left, dist_eq_norm, lv_sub, norm_lv_sq]

theorem lv_mem (θ : ℝ) (a : ℝ²) (i j : ℤ) : a + lv θ i j ∈ unitLattice θ a := ⟨i, j, rfl⟩

/-- Turning by 60° in coordinates. -/
theorem lv_turn (θ : ℝ) (i j : ℤ) {α : ℝ} (h : lv θ i j = e α) : lv θ (-j) (i + j) = e (α + π / 3) := by
  have h1 : ∀ β, rot (π / 3) (e β) = e (β + π / 3) := fun β => rot_e _ _
  rw [← h1, ← h, lv, lv, rot_add, rot_smul, rot_smul, h1, h1, e_add_two_pi_div_three]
  push_cast
  module

theorem cross_lv (θ : ℝ) (i j k l : ℤ) : cross (lv θ i j) (lv θ k l) = ((i * l - j * k : ℤ) : ℝ) * (√3 / 2) := by
  have h := cross_e_e θ (θ + π / 3)
  rw [add_sub_cancel_left, Real.sin_pi_div_three] at h
  rw [← h]
  simp only [lv, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem nn_bound {i j : ℤ} (h : nn i j ≤ 4) : i ∈ Finset.Icc (-2 : ℤ) 2 ∧ j ∈ Finset.Icc (-2 : ℤ) 2 := by
  rw [nn] at h
  have h1 : i ^ 2 < 3 ^ 2 := by nlinarith [sq_nonneg (i + 2 * j)]
  have h2 : j ^ 2 < 3 ^ 2 := by nlinarith [sq_nonneg (j + 2 * i)]
  have h3 := abs_lt_of_sq_lt_sq' h1 (by norm_num)
  have h4 := abs_lt_of_sq_lt_sq' h2 (by norm_num)
  rw [Finset.mem_Icc, Finset.mem_Icc]
  omega

set_option maxRecDepth 100000 in
/-- All triples of sites at mutual distances 1 to 2, one of them the origin. -/
theorem triples : ∀ i ∈ Finset.Icc (-2 : ℤ) 2, ∀ j ∈ Finset.Icc (-2 : ℤ) 2, ∀ k ∈ Finset.Icc (-2 : ℤ) 2, ∀ l ∈ Finset.Icc (-2 : ℤ) 2,
    1 ≤ nn i j → nn i j ≤ 4 → 1 ≤ nn k l → nn k l ≤ 4 → 1 ≤ nn (k - i) (l - j) → nn (k - i) (l - j) ≤ 4 →
    (nn i j = 4 ∧ i % 2 = 0 ∧ j % 2 = 0) ∨ (nn k l = 4 ∧ k % 2 = 0 ∧ l % 2 = 0) ∨
      (nn (k - i) (l - j) = 4 ∧ (i + k) % 2 = 0 ∧ (j + l) % 2 = 0) ∨
      (nn i j = 1 ∧ k = -j ∧ l = i + j) ∨ (nn k l = 1 ∧ i = -l ∧ j = k + l) ∨
      (nn i j = 1 ∧ nn k l = 1 ∧ nn (k - i) (l - j) = 3) ∨ (nn i j = 1 ∧ nn k l = 3 ∧ nn (k - i) (l - j) = 1) ∨
      (nn i j = 3 ∧ nn k l = 1 ∧ nn (k - i) (l - j) = 1) ∨
      (nn i j = 3 ∧ nn k l = 3 ∧ nn (k - i) (l - j) = 3 ∧ (i + k) % 3 = 0 ∧ (j + l) % 3 = 0) := by
  decide

/-- Sides near lattice sides. -/
theorem side_near {P Q P' Q' : ℝ²} {N : ℝ} (hP : dist P P' ≤ 1 / 100) (hQ : dist Q Q' ≤ 1 / 100) (hN : dist P' Q' ^ 2 = N) (h4 : N ≤ 4) :
    |dist P Q ^ 2 - N| ≤ 1 / 10 := by
  have h1 : |dist P Q - dist P' Q'| ≤ 1 / 50 := by
    have := dist_dist_dist_le P Q P' Q'
    rw [Real.dist_eq] at this
    linarith
  have h2 : dist P' Q' ≤ 2 := by
    by_contra h
    have : (2 : ℝ) ^ 2 < dist P' Q' ^ 2 := by
      rw [not_le] at h
      gcongr
    linarith
  have h3 := dist_nonneg (x := P') (y := Q')
  have h5 := dist_nonneg (x := P) (y := Q)
  rw [← hN, sq_sub_sq, abs_mul]
  obtain ⟨h6, h7⟩ := abs_le.1 h1
  have h8 : |dist P Q + dist P' Q'| ≤ 5 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc |dist P Q + dist P' Q'| * |dist P Q - dist P' Q'| ≤ 5 * (1 / 50) := by gcongr
    _ = 1 / 10 := by norm_num

/-- A site near the centre of the circle of a triangle: against emptiness. -/
theorem no_site {P Q R P' Q' R' O y : ℝ²} {ρ s t u : ℝ} (hρ : ρ ≤ 1) (hP : dist P O = ρ) (hQ : dist Q O = ρ) (hR : dist R O = ρ)
    (hP' : dist P P' ≤ 1 / 100) (hQ' : dist Q Q' ≤ 1 / 100) (hR' : dist R R' ≤ 1 / 100) (h : s + t + u = 1) (ha : |s| + |t| + |u| ≤ 3)
    (hy : dist y (s • P' + t • Q' + u • R') ≤ 1 / 100) (hyO : ρ ≤ dist y O)
    (hV : 1 / 10 < s * t * dist P Q ^ 2 + t * u * dist Q R ^ 2 + u * s * dist R P ^ 2) : False := by
  set X := s • P + t • Q + u • R with hX
  have hρ0 : 0 ≤ ρ := by rw [← hP]; exact dist_nonneg
  have h1 : dist X O ^ 2 = ρ ^ 2 - (s * t * dist P Q ^ 2 + t * u * dist Q R ^ 2 + u * s * dist R P ^ 2) := by
    rw [hX, dist_sq_comb3 O P Q R h, hP, hQ, hR]
    linear_combination ρ ^ 2 * h
  have h2 : dist X (s • P' + t • Q' + u • R') ≤ 3 / 100 := by
    have e : X - (s • P' + t • Q' + u • R') = s • (P - P') + t • (Q - Q') + u • (R - R') := by
      rw [hX]
      module
    rw [dist_eq_norm, e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have k1 := mul_le_mul_of_nonneg_left hP' (abs_nonneg s)
    have k2 := mul_le_mul_of_nonneg_left hQ' (abs_nonneg t)
    have k3 := mul_le_mul_of_nonneg_left hR' (abs_nonneg u)
    linarith
  have h3 : ρ - 4 / 100 ≤ dist X O := by
    have k1 := dist_triangle y (s • P' + t • Q' + u • R') O
    have k2 := dist_triangle (s • P' + t • Q' + u • R') X O
    rw [dist_comm _ X] at k2
    linarith
  rcases le_or_gt ρ (4 / 100) with h5 | h5
  · have h6 : ρ ^ 2 ≤ (4 / 100) ^ 2 := by gcongr
    norm_num at h6
    linarith [sq_nonneg (dist X O)]
  · have h6 : (ρ - 4 / 100) ^ 2 ≤ dist X O ^ 2 := by
      have : 0 ≤ ρ - 4 / 100 := by linarith
      gcongr
    have h7 : (ρ - 4 / 100) ^ 2 = ρ ^ 2 - 8 / 100 * ρ + 16 / 10000 := by ring
    linarith

theorem abs_cross_le (v w : ℝ²) : |cross v w| ≤ ‖v‖ * ‖w‖ := by
  rw [← inner_J_left, ← norm_J v]
  exact abs_real_inner_le_norm _ _

/-- The orientation of a triangle near a lattice triangle at `a`. -/
theorem ori_near {a y₀ p q : ℝ²} {θ : ℝ} {i j k l : ℤ} (h0 : dist y₀ a ≤ 1 / 100) (hp : dist p (a + lv θ i j) ≤ 1 / 100)
    (hq : dist q (a + lv θ k l) ≤ 1 / 100) (h1 : nn i j = 1) (h2 : nn k l = 1) :
    |ori y₀ p q - ((i * l - j * k : ℤ) : ℝ) * (√3 / 2)| ≤ 1 / 20 := by
  have n1 : ‖lv θ i j‖ = 1 := by
    have := norm_lv_sq θ i j
    rw [h1, Int.cast_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have n2 : ‖lv θ k l‖ = 1 := by
    have := norm_lv_sq θ k l
    rw [h2, Int.cast_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  set δ := p - (a + lv θ i j) - (y₀ - a) with hδ
  set ε := q - (a + lv θ k l) - (y₀ - a) with hε
  have d1 : ‖δ‖ ≤ 1 / 50 := by
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  have d2 : ‖ε‖ ≤ 1 / 50 := by
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  have e1 : p - y₀ = lv θ i j + δ := by rw [hδ]; abel
  have e2 : q - y₀ = lv θ k l + ε := by rw [hε]; abel
  have e3 : ori y₀ p q - ((i * l - j * k : ℤ) : ℝ) * (√3 / 2) = cross (lv θ i j) ε + cross δ (lv θ k l) + cross δ ε := by
    rw [ori, e1, e2, cross_add_left, cross_add_right, cross_add_right, cross_lv]
    ring
  rw [e3]
  have c1 := abs_cross_le (lv θ i j) ε
  have c2 := abs_cross_le δ (lv θ k l)
  have c3 := abs_cross_le δ ε
  rw [n1, one_mul] at c1
  rw [n2, mul_one] at c2
  have c4 : ‖δ‖ * ‖ε‖ ≤ 1 / 50 * (1 / 50) := by gcongr
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- The other two corners, counted counterclockwise from a given one, are determined. -/
theorem TriOf.unique_first {T : Finset ℝ²} {a b c p q : ℝ²} (h : TriOf T a b c) (h' : TriOf T a p q) : p = b ∧ q = c := by
  obtain ⟨n1, n2, n3⟩ := ne_of_ori_pos h'.2
  have h3 := h'.2
  have h4 := h.2
  rcases h.mem_iff.1 h'.hb with e | e | e
  · exact absurd e.symm n1
  · rcases h.mem_iff.1 h'.hc with e' | e' | e'
    · exact absurd e' n3
    · exact absurd (e.trans e'.symm) n2
    · exact ⟨e, e'⟩
  · rcases h.mem_iff.1 h'.hc with e' | e' | e'
    · exact absurd e' n3
    · exfalso
      rw [e, e', ori_swap, ori_rotate'] at h3
      linarith
    · exact absurd (e.trans e'.symm) n2

/-- The `k`-th neighbour of the site `a`. -/
def nbr (θ : ℝ) (a : ℝ²) (k : ℕ) : ℝ² := a + e (θ + k * (π / 3))

theorem nbr_mem (θ : ℝ) (a : ℝ²) (k : ℕ) : nbr θ a k ∈ unitLattice θ a := by
  have h := e_mem_latVec θ (k : ℤ)
  rw [Int.cast_natCast] at h
  exact add_mem_unitLattice (self_mem_unitLattice θ a) h

theorem dist_nbr (θ : ℝ) (a : ℝ²) (k : ℕ) : dist (nbr θ a k) a = 1 := by
  rw [nbr, dist_eq_norm, add_sub_cancel_left, norm_e]

theorem nbr_add_six (θ : ℝ) (a : ℝ²) (k : ℕ) : nbr θ a (k + 6) = nbr θ a k := by
  rw [nbr, nbr]
  congr 1
  rw [← e_add_two_pi (θ + k * (π / 3))]
  congr 1
  push_cast
  ring

theorem nbr_add_six_mul (θ : ℝ) (a : ℝ²) (k m : ℕ) : nbr θ a (k + 6 * m) = nbr θ a k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show k + 6 * (m + 1) = (k + 6 * m) + 6 by ring, nbr_add_six, ih]

/-- The points of `Y` near `a` match the sites near `a` up to `σ`. -/
structure Match (Y : Finset ℝ²) (θ : ℝ) (a : ℝ²) (σ : ℝ) : Prop where
  small : σ ≤ 1 / 100
  site : ∀ y ∈ Y, dist y a ≤ 3 → ∃ x ∈ unitLattice θ a, dist y x ≤ σ
  point : ∀ x ∈ unitLattice θ a, dist x a ≤ 2 → ∃ y ∈ Y, dist y x ≤ σ

theorem Match.exists_lv {Y : Finset ℝ²} {θ : ℝ} {a : ℝ²} {σ : ℝ} (hm : Match Y θ a σ) {i j : ℤ} (h : nn i j ≤ 4) :
    ∃ y ∈ Y, dist y (a + lv θ i j) ≤ 1 / 100 := by
  have h1 : dist (a + lv θ i j) a ≤ 2 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have h2 := norm_lv_sq θ i j
    have h3 : (nn i j : ℝ) ≤ 4 := by exact_mod_cast h
    by_contra h4
    rw [not_le] at h4
    have : (2 : ℝ) ^ 2 < ‖lv θ i j‖ ^ 2 := by gcongr
    linarith
  obtain ⟨y, hy, hd⟩ := hm.point _ (lv_mem θ a i j) h1
  exact ⟨y, hy, hd.trans hm.small⟩

/-- **L10, one triangle.** -/
theorem DTri.triangle_at_site {Y T : Finset ℝ²} {θ : ℝ} {a y₀ : ℝ²} {σ : ℝ} (hT : DTri Y T) (hm : Match Y θ a σ)
    (h0 : dist y₀ a ≤ σ) (hyT : y₀ ∈ T) (hA : AdmissibleF T) :
    ∃ k : ℕ, k < 6 ∧ ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a k) ≤ σ ∧ dist q (nbr θ a (k + 1)) ≤ σ := by
  have hσ := hm.small
  obtain ⟨a', b', c', hT'⟩ := hT.exists_triOf
  obtain ⟨p, q, hT0⟩ := exists_triOf_first hT' hyT
  obtain ⟨n1, n2, n3⟩ := ne_of_ori_pos hT0.2
  -- the circle
  obtain ⟨O, ρ, hρ, hO⟩ : ∃ (O : ℝ²) (ρ : ℝ), ρ ≤ 1 ∧ ∀ t ∈ T, dist t O = ρ := by
    obtain ⟨p', q', r', hTe, -, -, -, O, ρ, hρ, h1, h2, h3⟩ := hA
    refine ⟨O, ρ, hρ, fun t ht => ?_⟩
    rw [← Finset.mem_coe, hTe] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hOe := hT.2 O ρ hO
  -- sides at least 1 and at most 2
  have side1 : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t := by
    obtain ⟨p', q', r', hTe, h1, h2, h3, -⟩ := hA
    intro s hs t ht hst
    rw [← Finset.mem_coe, hTe] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | exact absurd rfl hst | assumption | (rw [dist_comm]; assumption)
  have h2p := hA.dist_le_two hT0.hb hT0.ha
  have h2q := hA.dist_le_two hT0.hc hT0.ha
  obtain ⟨x₁, ⟨i, j, hx₁⟩, hp⟩ := hm.site p (hT.sub hT0.hb) (by linarith [dist_triangle p y₀ a])
  obtain ⟨x₂, ⟨k, l, hx₂⟩, hq⟩ := hm.site q (hT.sub hT0.hc) (by linarith [dist_triangle q y₀ a])
  have hx₁' : x₁ = a + lv θ i j := hx₁
  have hx₂' : x₂ = a + lv θ k l := hx₂
  subst hx₁' hx₂'
  have g0 := h0.trans hσ
  have gp := hp.trans hσ
  have gq := hq.trans hσ
  have ha0 : a = a + lv θ 0 0 := by simp [lv]
  -- integer norms between 1 and 4
  have rng : ∀ (s t : ℝ²) (N : ℤ) (s' t' : ℝ²), s ∈ T → t ∈ T → s ≠ t → dist s s' ≤ 1 / 100 → dist t t' ≤ 1 / 100 →
      dist s' t' ^ 2 = (N : ℝ) → 1 ≤ N ∧ N ≤ 4 := by
    intro s t N s' t' hs ht hst h1 h2 h3
    have k1 := side1 s hs t ht hst
    have k2 := hA.dist_le_two hs ht
    have k3 := dist_dist_dist_le s t s' t'
    rw [Real.dist_eq] at k3
    obtain ⟨k4, k5⟩ := abs_le.1 k3
    have k6 : (0 : ℝ) < N := by
      rw [← h3]
      have : 0 < dist s' t' := by linarith
      positivity
    have k7 : (N : ℝ) < 5 := by
      rw [← h3]
      have m1 : dist s' t' ≤ 2 + 1 / 50 := by linarith
      have m2 : dist s' t' ^ 2 ≤ (2 + 1 / 50) ^ 2 := by gcongr
      norm_num at m2 ⊢
      linarith
    have k8 : 0 < N := by exact_mod_cast k6
    have k9 : N < 5 := by exact_mod_cast k7
    omega
  have e0p : dist a (a + lv θ i j) ^ 2 = (nn i j : ℝ) := by
    have := dist_lv θ a 0 0 i j
    rwa [← ha0, sub_zero, sub_zero] at this
  have e0q : dist a (a + lv θ k l) ^ 2 = (nn k l : ℝ) := by
    have := dist_lv θ a 0 0 k l
    rwa [← ha0, sub_zero, sub_zero] at this
  have epq := dist_lv θ a i j k l
  obtain ⟨r1, r2⟩ := rng y₀ p _ _ _ hT0.ha hT0.hb n1 g0 gp e0p
  obtain ⟨r3, r4⟩ := rng y₀ q _ _ _ hT0.ha hT0.hc n3.symm g0 gq e0q
  obtain ⟨r5, r6⟩ := rng p q _ _ _ hT0.hb hT0.hc n2 gp gq epq
  have c4 : ∀ {N : ℤ}, N ≤ 4 → (N : ℝ) ≤ 4 := fun h => by exact_mod_cast h
  have s1 := abs_le.1 (side_near g0 gp e0p (c4 r2))
  have s2 := abs_le.1 (side_near gp gq epq (c4 r6))
  have s3 := abs_le.1 (side_near g0 gq e0q (c4 r4))
  rw [dist_comm y₀ q] at s3
  obtain ⟨bi, bj⟩ := nn_bound r2
  obtain ⟨bk, bl⟩ := nn_bound r4
  have hOy := hO y₀ hT0.ha
  have hOp := hO p hT0.hb
  have hOq := hO q hT0.hc
  -- the contradiction with a site
  have bad : ∀ (i' j' : ℤ) (s t u : ℝ), nn i' j' ≤ 4 → s + t + u = 1 → |s| + |t| + |u| ≤ 3 →
      a + lv θ i' j' = s • a + t • (a + lv θ i j) + u • (a + lv θ k l) →
      1 / 10 < s * t * dist y₀ p ^ 2 + t * u * dist p q ^ 2 + u * s * dist q y₀ ^ 2 → False := by
    intro i' j' s t u hn hs habs he hV
    obtain ⟨y, hy, hd⟩ := hm.exists_lv hn
    rw [he] at hd
    exact no_site hρ hOy hOp hOq g0 gp gq hs habs hd (hOe y hy) hV
  have comb : ∀ (i' j' : ℤ) (s t u : ℝ), s + t + u = 1 → (i' : ℝ) = t * i + u * k → (j' : ℝ) = t * j + u * l →
      a + lv θ i' j' = s • a + t • (a + lv θ i j) + u • (a + lv θ k l) := by
    intro i' j' s t u hs h1 h2
    obtain rfl : s = 1 - t - u := by linarith
    rw [lv, lv, lv, h1, h2]
    module
  have small : ∀ i' j' : ℤ, ∀ N : ℤ, nn i' j' = N → N ≤ 4 → nn i' j' ≤ 4 := fun i' j' N h1 h2 => h1 ▸ h2
  rcases triples i bi j bj k bk l bl r1 r2 r3 r4 r5 r6 with ⟨h, m1, m2⟩ | ⟨h, m1, m2⟩ | ⟨h, m1, m2⟩ | ⟨h, m1, m2⟩ | ⟨h, m1, m2⟩ |
    ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h'', m1, m2⟩
  · -- `y₀ p` has length 2
    exfalso
    obtain ⟨i', rfl⟩ : ∃ i', i = 2 * i' := ⟨i / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = 2 * j' := ⟨j / 2, by omega⟩
    refine bad i' j' (1 / 2) (1 / 2) 0 (by simp only [nn] at h ⊢; nlinarith) (by norm_num) (by norm_num [abs_of_pos])
      (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s1
    norm_num at s1 ⊢
    linarith
  · exfalso
    obtain ⟨i', rfl⟩ : ∃ i', k = 2 * i' := ⟨k / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', l = 2 * j' := ⟨l / 2, by omega⟩
    refine bad i' j' (1 / 2) 0 (1 / 2) (by simp only [nn] at h ⊢; nlinarith) (by norm_num) (by norm_num [abs_of_pos])
      (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s3
    norm_num at s3 ⊢
    linarith
  · exfalso
    obtain ⟨i', hi'⟩ : ∃ i', i + k = 2 * i' := ⟨(i + k) / 2, by omega⟩
    obtain ⟨j', hj'⟩ : ∃ j', j + l = 2 * j' := ⟨(j + l) / 2, by omega⟩
    have hi'' : (i : ℝ) + k = 2 * i' := by exact_mod_cast hi'
    have hj'' : (j : ℝ) + l = 2 * j' := by exact_mod_cast hj'
    have hn4 : nn (2 * i') (2 * j') + nn (k - i) (l - j) = 2 * nn i j + 2 * nn k l := by
      rw [← hi', ← hj']
      simp only [nn]
      ring
    refine bad i' j' 0 (1 / 2) (1 / 2) (by rw [h] at hn4; simp only [nn] at hn4 r2 r4 ⊢; nlinarith) (by norm_num) (by norm_num [abs_of_pos])
      (comb _ _ _ _ _ (by norm_num) (by linarith) (by linarith)) ?_
    rw [h] at s2
    norm_num at s2 ⊢
    linarith
  · -- the unit triangle, counterclockwise
    have hl1 : ‖lv θ i j‖ = 1 := by
      have := norm_lv_sq θ i j
      rw [h, Int.cast_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    obtain ⟨m, hm6, hme⟩ := exists_e_of_mem_latVec (θ := θ) ⟨i, j, rfl⟩ hl1
    have hme' : lv θ i j = e (θ + m * (π / 3)) := hme
    have hturn := lv_turn θ i j hme'
    refine ⟨m, hm6, p, q, hT0, ?_, ?_⟩
    · rw [nbr, ← hme']
      exact hp
    · rw [nbr]
      have e1 : θ + ((m + 1 : ℕ) : ℝ) * (π / 3) = θ + m * (π / 3) + π / 3 := by
        push_cast
        ring
      rw [e1, ← hturn, ← m1, ← m2]
      exact hq
  · -- the unit triangle, clockwise
    exfalso
    have hij : nn i j = 1 := by
      rw [← h, m1, m2]
      simp only [nn]
      ring
    have h5 := (abs_le.1 (ori_near g0 gp gq hij h)).2
    have h6 : i * l - j * k = -1 := by
      rw [← h, m1, m2]
      simp only [nn]
      ring
    rw [h6] at h5
    have h7 := hT0.2
    have h8 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    push_cast at h5
    linarith
  · -- (1, 1, √3), the right angle side at `y₀`
    exfalso
    have hn : nn (i + k) (j + l) = 1 := by
      have : nn (i + k) (j + l) + nn (k - i) (l - j) = 2 * nn i j + 2 * nn k l := by
        simp only [nn]
        ring
      omega
    refine bad (i + k) (j + l) (-1) 1 1 (by omega) (by norm_num) (by norm_num) (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s1
    rw [h'] at s3
    rw [h''] at s2
    norm_num at s1 s2 s3 ⊢
    linarith
  · exfalso
    refine bad (k - i) (l - j) 1 (-1) 1 (by omega) (by norm_num) (by norm_num) (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s1
    rw [h'] at s3
    rw [h''] at s2
    norm_num at s1 s2 s3 ⊢
    linarith
  · exfalso
    have hn : nn (i - k) (j - l) = nn (k - i) (l - j) := by
      simp only [nn]
      ring
    refine bad (i - k) (j - l) 1 1 (-1) (by omega) (by norm_num) (by norm_num) (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s1
    rw [h'] at s3
    rw [h''] at s2
    norm_num at s1 s2 s3 ⊢
    linarith
  · exfalso
    obtain ⟨i', hi'⟩ : ∃ i', i + k = 3 * i' := ⟨(i + k) / 3, by omega⟩
    obtain ⟨j', hj'⟩ : ∃ j', j + l = 3 * j' := ⟨(j + l) / 3, by omega⟩
    have hi'' : (i : ℝ) + k = 3 * i' := by exact_mod_cast hi'
    have hj'' : (j : ℝ) + l = 3 * j' := by exact_mod_cast hj'
    have hn4 : nn (3 * i') (3 * j') + nn (k - i) (l - j) = 2 * nn i j + 2 * nn k l := by
      rw [← hi', ← hj']
      simp only [nn]
      ring
    refine bad i' j' (1 / 3) (1 / 3) (1 / 3) (by rw [h, h', h''] at hn4; simp only [nn] at hn4 ⊢; nlinarith) (by norm_num) (by norm_num [abs_of_pos])
      (comb _ _ _ _ _ (by norm_num) (by linarith) (by linarith)) ?_
    rw [h] at s1
    rw [h'] at s3
    rw [h''] at s2
    norm_num at s1 s2 s3 ⊢
    linarith

/-- **L10, the six triangles.** -/
theorem IsDelaunay.six_triangles {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) {θ : ℝ} {a y₀ : ℝ²} {σ : ℝ}
    (hm : Match Y θ a σ) (hy₀ : y₀ ∈ Y) (h0 : dist y₀ a ≤ σ) (hA : ∀ T ∈ 𝒯, y₀ ∈ T → AdmissibleF T) (k : ℕ) :
    ∃ T ∈ 𝒯, ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a k) ≤ σ ∧ dist q (nbr θ a (k + 1)) ≤ σ := by
  have hσ := hm.small
  -- one triangle
  obtain ⟨T, hT, hzT⟩ := h.exists_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hy₀))
  have hyT := (h.dtri hT).corner_of_mem hy₀ hzT
  obtain ⟨k₀, -, p₀, q₀, hT0, hp0, hq0⟩ := (h.dtri hT).triangle_at_site hm h0 hyT (hA T hT hyT)
  -- the next one
  have step : ∀ m : ℕ, (∃ T ∈ 𝒯, ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a m) ≤ σ ∧ dist q (nbr θ a (m + 1)) ≤ σ) →
      ∃ T ∈ 𝒯, ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a (m + 1)) ≤ σ ∧ dist q (nbr θ a (m + 1 + 1)) ≤ σ := by
    rintro m ⟨T, hT, p, q, hT0, hp, hq⟩
    obtain ⟨y, hy, hyd⟩ := hm.point _ (nbr_mem θ a (m + 2)) (by rw [dist_nbr]; norm_num)
    have hside : ori q y₀ y < 0 := by
      rw [ori_swap]
      -- `q` and `y` are near consecutive neighbours
      obtain ⟨i, j, hij⟩ := nbr_mem θ a (m + 1)
      have hij' : nbr θ a (m + 1) = a + lv θ i j := hij
      have hlv : lv θ i j = e (θ + ((m + 1 : ℕ) : ℝ) * (π / 3)) := by
        rw [nbr] at hij'
        exact (add_left_cancel hij').symm
      have h1 : nn i j = 1 := by
        have := norm_lv_sq θ i j
        rw [hlv, norm_e, one_pow] at this
        exact_mod_cast this.symm
      have hturn := lv_turn θ i j hlv
      have hy2 : nbr θ a (m + 2) = a + lv θ (-j) (i + j) := by
        rw [hturn, nbr]
        congr 2
        push_cast
        ring
      have h2 : nn (-j) (i + j) = 1 := by
        rw [← h1]
        simp only [nn]
        ring
      rw [hij'] at hq
      rw [hy2] at hyd
      have h3 := (abs_le.1 (ori_near (h0.trans hσ) (hq.trans hσ) (hyd.trans hσ) h1 h2)).1
      have h4 : i * (i + j) - j * -j = 1 := by
        rw [← h1]
        simp only [nn]
        ring
      rw [h4] at h3
      have h8 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
      push_cast at h3
      linarith
    obtain ⟨T', hT', d, hd⟩ := h.exists_across hT hT0.rotate.rotate ⟨y, subset_convexHull ℝ _ (Finset.mem_coe.2 hy), hside⟩
    obtain ⟨n, -, p', q', hT1, hp', hq'⟩ := (h.dtri hT').triangle_at_site hm h0 hd.ha (hA T' hT' hd.ha)
    obtain ⟨rfl, rfl⟩ := hd.unique_first hT1
    -- the two neighbours agree
    have hnn : nbr θ a n = nbr θ a (m + 1) := by
      refine (sep_unitLattice θ a).eq_of_dist_lt (nbr_mem _ _ _) (nbr_mem _ _ _) ?_
      have := dist_triangle_left (nbr θ a n) (nbr θ a (m + 1)) p'
      linarith
    have hnn' : nbr θ a (n + 1) = nbr θ a (m + 1 + 1) := by
      have e1 : e (θ + n * (π / 3)) = e (θ + ((m + 1 : ℕ) : ℝ) * (π / 3)) := by
        rw [nbr, nbr] at hnn
        exact add_left_cancel hnn
      have e2 := congrArg (rot (π / 3)) e1
      rw [rot_e, rot_e] at e2
      rw [nbr, nbr]
      congr 1
      have a1 : θ + ((n + 1 : ℕ) : ℝ) * (π / 3) = θ + n * (π / 3) + π / 3 := by
        push_cast
        ring
      have a2 : θ + ((m + 1 + 1 : ℕ) : ℝ) * (π / 3) = θ + ((m + 1 : ℕ) : ℝ) * (π / 3) + π / 3 := by
        push_cast
        ring
      rw [a1, a2, e2]
    exact ⟨T', hT', p', q', hT1, by rw [← hnn]; exact hp', by rw [← hnn']; exact hq'⟩
  have all : ∀ m : ℕ, ∃ T ∈ 𝒯, ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a (k₀ + m)) ≤ σ ∧ dist q (nbr θ a (k₀ + m + 1)) ≤ σ := by
    intro m
    induction m with
    | zero => exact ⟨T, hT, p₀, q₀, hT0, hp0, hq0⟩
    | succ m ih => exact step _ ih
  obtain ⟨T', hT', p, q, h1, h2, h3⟩ := all (k + 5 * k₀)
  refine ⟨T', hT', p, q, h1, ?_, ?_⟩
  · rwa [show k₀ + (k + 5 * k₀) = k + 6 * k₀ by ring, nbr_add_six_mul] at h2
  · rwa [show k₀ + (k + 5 * k₀) + 1 = k + 1 + 6 * k₀ by ring, nbr_add_six_mul] at h3

end

end E99Hoop
