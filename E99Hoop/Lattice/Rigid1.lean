module

public import E99Hoop.Lattice.Rigid0

@[expose] public section

/-!
# One lattice on a clean disk: the shape of a triangle with small excess (Lean push HD2, helper ha)

- `not_obtuse`: two admissible Delaunay triangles that share a side, both of excess at most 1/20: the first is not obtuse at the corner off the side.
- `sides_of_acute`: a triangle with sides at least 1, no obtuse angle and excess at most `μ ≤ 1/20`: the squares of its sides are in `[1, 1 + 15μ]`.
  (`Erdos99Lean.LineTension2.calK1_651` is a similar fact with other definitions.)
- `tip p q`: the third corner of the regular triangle on the left of `p q`. `apex_close`: if the corners `a`, `b` of such a triangle are within `ε` of
  `a'`, `b'`, its third corner is within `3ε + 15μ` of `tip a' b'`.
- `site_within`: every point has a site of a given unit lattice at a distance with square at most `3/4`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### No obtuse triangle -/

theorem ori_sq_corner (a b c : ℝ²) : ori a b c ^ 2 = dist a c ^ 2 * dist b c ^ 2 - (inner ℝ (a - c) (b - c)) ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, inner_eq, ori_eq]
  simp only [PiLp.sub_apply]
  ring

theorem dist_sq_corner (a b c : ℝ²) : dist a b ^ 2 = dist a c ^ 2 + dist b c ^ 2 - 2 * inner ℝ (a - c) (b - c) := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, inner_eq]
  simp only [PiLp.sub_apply]
  ring

/-- The algebra of the triangle across an obtuse angle. -/
theorem across_alg {u v p L C : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hp : 0 < p) (hL : L = u + v - 2 * p) (hL2 : 2 ≤ L)
    (hC : C = u * v - p ^ 2) (hr : L * u * v ≤ 4 * C) : 1 ≤ C := by
  have h1 : 0 ≤ (u - 1) * (v - 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 < u * v := mul_pos (by linarith) (by linarith)
  have h3 : 0 ≤ (L - 2) * (u * v) := mul_nonneg (by linarith) h2.le
  rcases le_total p 1 with hp1 | hp1
  · nlinarith
  · nlinarith

theorem sqrt3_bounds : (1.732 : ℝ) ≤ √3 ∧ √3 ≤ 1.7321 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

theorem ori_eq_exF {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) : ori a b c = 2 * exF T + √3 / 2 := by
  rw [exF, h.triVol_eq_ori]
  ring

theorem ori_lt_one {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) (he : exF T ≤ 1 / 20) : ori a b c < 1 := by
  rw [ori_eq_exF h]
  linarith [sqrt3_bounds.2]

/-- **No obtuse angle.** -/
theorem not_obtuse {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) {T T' : Finset ℝ²} (hT : T ∈ 𝒯) (hT' : T' ∈ 𝒯)
    {a b c d : ℝ²} (h1 : TriOf T a b c) (h2 : TriOf T' b a d) (hA : AdmissibleF T) (hA' : AdmissibleF T')
    (he : exF T ≤ 1 / 20) (he' : exF T' ≤ 1 / 20) : 0 < inner ℝ (a - c) (b - c) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, d2, d3, -⟩ := adm_of_triOf hA h1
  have a2 : 1 ≤ dist b c ^ 2 := one_le_pow₀ d2
  have a3 : 1 ≤ dist a c ^ 2 := one_le_pow₀ (by rwa [dist_comm])
  rcases hcon.lt_or_eq with hlt | heq
  · have h3 := h.acute_across hT hT' h1 h2 hlt
    obtain ⟨-, e2, e3, O, r, hr0, hr, hb, ha, hd⟩ := adm_of_triOf hA' h2
    have b2 : 1 ≤ dist a d ^ 2 := one_le_pow₀ e2
    have b3 : 1 ≤ dist b d ^ 2 := one_le_pow₀ (by rwa [dist_comm])
    have h4 := sides_mul_eq hb ha hd
    have h5 : ori b a d ^ 2 = ori a b d ^ 2 := by rw [ori_swap, neg_sq]
    have h6 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr
    have h7 : 1 ≤ ori a b d ^ 2 := by
      refine across_alg b2 b3 h3 (dist_sq_corner a b d) ?_ (ori_sq_corner a b d) ?_
      · rw [dist_sq_corner a b c]
        linarith
      · rw [h5, dist_comm b a, dist_comm d b] at h4
        have h8 := mul_nonneg (mul_nonneg zero_le_four (sq_nonneg (ori a b d))) (sub_nonneg.2 h6)
        linarith
    have h9 := ori_lt_one h2 he'
    have h10 := h2.2
    rw [← h5] at h7
    nlinarith
  · have h3 := ori_sq_corner a b c
    rw [heq] at h3
    have h9 := ori_lt_one h1 he
    have h10 := h1.2
    have h11 : 0 ≤ (dist a c ^ 2 - 1) * (dist b c ^ 2 - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/- ### Sides of a triangle with small excess -/

theorem heron_top {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ s) (h2 : y ≤ s) (h3 : s ≤ 1 + x + y) :
    0 ≤ 4 * (x * y) - (x + y - s) ^ 2 + (x + y + s) := by
  have hxy := mul_nonneg hx hy
  rcases le_total s (x + y) with h | h
  · have := mul_le_mul (by linarith : x + y - s ≤ x) (by linarith : x + y - s ≤ y) (by linarith) hx
    nlinarith
  · have := mul_nonneg (by linarith : 0 ≤ s - x - y) (by linarith : 0 ≤ 1 + x + y - s)
    nlinarith

theorem heron_alg {A B C : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (h1 : A ≤ B + C) (h2 : B ≤ A + C) (h3 : C ≤ A + B) :
    A + B + C ≤ 4 * A * B - (A + B - C) ^ 2 := by
  rcases le_total A B with hAB | hAB
  · rcases le_total B C with hBC | hBC
    · have := heron_top (x := A - 1) (y := B - 1) (s := C - 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    · have := heron_top (x := A - 1) (y := C - 1) (s := B - 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
  · rcases le_total A C with hAC | hAC
    · have := heron_top (x := A - 1) (y := B - 1) (s := C - 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    · have := heron_top (x := B - 1) (y := C - 1) (s := A - 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith

/-- The squares of the sides of `a b c` are in `[1, 1 + 15μ]`. -/
structure Tight (a b c : ℝ²) (μ : ℝ) : Prop where
  pos : 0 < ori a b c
  ab : 1 ≤ dist a b ^ 2 ∧ dist a b ^ 2 ≤ 1 + 15 * μ
  bc : 1 ≤ dist b c ^ 2 ∧ dist b c ^ 2 ≤ 1 + 15 * μ
  ca : 1 ≤ dist c a ^ 2 ∧ dist c a ^ 2 ≤ 1 + 15 * μ
  le_ori : √3 / 2 ≤ ori a b c

theorem Tight.rotate {a b c : ℝ²} {μ : ℝ} (h : Tight a b c μ) : Tight b c a μ :=
  ⟨by rw [ori_rotate]; exact h.pos, h.bc, h.ca, h.ab, by rw [ori_rotate]; exact h.le_ori⟩

theorem sides_of_acute {T : Finset ℝ²} {a b c : ℝ²} {μ : ℝ} (h : TriOf T a b c) (hA : AdmissibleF T) (he : exF T ≤ μ) (hμ : μ ≤ 1 / 20)
    (hc : 0 < inner ℝ (a - c) (b - c)) (ha : 0 < inner ℝ (b - a) (c - a)) (hb : 0 < inner ℝ (c - b) (a - b)) : Tight a b c μ := by
  obtain ⟨d1, d2, d3, -⟩ := adm_of_triOf hA h
  have a1 : 1 ≤ dist a b ^ 2 := one_le_pow₀ d1
  have a2 : 1 ≤ dist b c ^ 2 := one_le_pow₀ d2
  have a3 : 1 ≤ dist c a ^ 2 := one_le_pow₀ d3
  have e1 := dist_sq_corner a b c
  have e2 := dist_sq_corner b c a
  have e3 := dist_sq_corner c a b
  rw [dist_comm a c] at e1
  rw [dist_comm b a] at e2
  rw [dist_comm c b] at e3
  have h1 := heron_alg a1 a3 a2 (by linarith) (by linarith) (by linarith)
  rw [← four_ori_sq] at h1
  have h0 := hA.exF_nonneg
  have h2 := ori_eq_exF h
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : 4 * ori a b c ^ 2 = 16 * exF T ^ 2 + 8 * (√3 * exF T) + 3 := by
    rw [h2]
    linear_combination hs
  have h4 : √3 * exF T ≤ 1.7321 * exF T := mul_le_mul_of_nonneg_right sqrt3_bounds.2 h0
  have h5 : exF T ^ 2 ≤ 1 / 20 * exF T := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  exact ⟨h.2, ⟨a1, by linarith⟩, ⟨a2, by linarith⟩, ⟨a3, by linarith⟩, by linarith⟩

/- ### The third corner -/

/-- The third corner of the regular triangle on the left of `p q`. -/
def tip (p q : ℝ²) : ℝ² := p + ((1 / 2 : ℝ) • (q - p) + (√3 / 2) • J (q - p))

theorem dist_sq_tip (a b c : ℝ²) : dist c (tip a b) ^ 2 = (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 2 - √3 * ori a b c := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, dist_sq_eq, ori_eq]
  simp only [tip, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, J_zero_coord, J_one_coord, smul_eq_mul]
  linear_combination ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) / 4 * hs

theorem Tight.dist_tip {a b c : ℝ²} {μ : ℝ} (h : Tight a b c μ) (hμ : 0 ≤ μ) : dist c (tip a b) ≤ 15 * μ := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := dist_sq_tip a b c
  have h2 := four_ori_sq a b c
  obtain ⟨p, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, l⟩ := h
  have h3 : 3 / 2 ≤ √3 * ori a b c := by
    have := mul_le_mul_of_nonneg_left l (Real.sqrt_nonneg 3)
    linarith
  set A := dist a b ^ 2
  set B := dist b c ^ 2
  set C := dist c a ^ 2
  set X := dist c (tip a b) ^ 2 with hX
  have hX0 : 0 ≤ X := sq_nonneg _
  have h4 : X * ((A + B + C) / 2 + √3 * ori a b c) = ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) / 2 := by
    rw [h1]
    linear_combination (-ori a b c ^ 2) * hs - 3 / 4 * h2
  have key : ∀ s t : ℝ, 1 ≤ s → s ≤ 1 + 15 * μ → 1 ≤ t → t ≤ 1 + 15 * μ → (s - t) ^ 2 ≤ (15 * μ) ^ 2 := fun s t h1 h2 h3 h4 =>
    sq_le_sq' (by linarith) (by linarith)
  have k1 := key A B a1 a2 b1 b2
  have k2 := key B C b1 b2 c1 c2
  have k3 := key C A c1 c2 a1 a2
  have h5 : X * 3 ≤ X * ((A + B + C) / 2 + √3 * ori a b c) := mul_le_mul_of_nonneg_left (by linarith) hX0
  have h6 : X ≤ (15 * μ) ^ 2 := by linarith [sq_nonneg (15 * μ)]
  exact (sq_le_sq₀ dist_nonneg (by positivity)).1 h6

theorem dist_tip_tip {a b a' b' : ℝ²} {ε : ℝ} (ha : dist a a' ≤ ε) (hb : dist b b' ≤ ε) : dist (tip a b) (tip a' b') ≤ 3 * ε := by
  have e1 : tip a b - tip a' b' = (1 / 2 : ℝ) • (a - a') + (1 / 2 : ℝ) • (b - b') + (√3 / 2) • J ((b - b') - (a - a')) := by
    rw [show (b - b') - (a - a') = (b - a) - (b' - a') by abel, J_sub, tip, tip]
    module
  rw [dist_eq_norm] at *
  rw [e1]
  have n1 := norm_add_le ((1 / 2 : ℝ) • (a - a') + (1 / 2 : ℝ) • (b - b')) ((√3 / 2) • J ((b - b') - (a - a')))
  have n2 := norm_add_le ((1 / 2 : ℝ) • (a - a')) ((1 / 2 : ℝ) • (b - b'))
  have n3 := norm_sub_le (b - b') (a - a')
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)] at n2
  rw [norm_smul (√3 / 2), norm_J, Real.norm_of_nonneg (by positivity)] at n1
  have h0 := norm_nonneg (b - b' - (a - a'))
  have n4 : √3 / 2 * ‖b - b' - (a - a')‖ ≤ 1 * ‖b - b' - (a - a')‖ := mul_le_mul_of_nonneg_right (by linarith [sqrt3_bounds.2]) h0
  linarith

/-- **The third corner.** -/
theorem apex_close {a b c a' b' : ℝ²} {ε μ : ℝ} (h : Tight a b c μ) (hμ : 0 ≤ μ) (ha : dist a a' ≤ ε) (hb : dist b b' ≤ ε) :
    dist c (tip a' b') ≤ 3 * ε + 15 * μ := by
  have h1 := h.dist_tip hμ
  have h2 := dist_tip_tip ha hb
  linarith [dist_triangle c (tip a b) (tip a' b')]

/-- The third corner in a lattice. -/
theorem tip_add_e (p : ℝ²) (α : ℝ) : tip p (p + e α) = p + e (α + π / 3) := by
  rw [tip, add_sub_cancel_left]
  congr 1
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, J_zero_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring

/- ### Sites -/

/-- Every point has a site at a distance with square at most `3/4`. -/
theorem site_within (θ : ℝ) (o x : ℝ²) : ∃ s ∈ unitLattice θ o, dist x s ^ 2 ≤ 3 / 4 := by
  obtain ⟨hz, -⟩ := eq_bary (ori_lat_pos θ).ne' (x - o)
  set α := ori (e (θ + π / 3)) 0 (x - o) / ori 0 (e θ) (e (θ + π / 3))
  set β := ori 0 (e θ) (x - o) / ori 0 (e θ) (e (θ + π / 3))
  refine ⟨o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)), ⟨round α, round β, rfl⟩, ?_⟩
  have e1 : x - (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) =
      (α - round α) • e θ + (β - round β) • e (θ + π / 3) := by
    rw [← sub_sub, hz]
    module
  have h1 := abs_le.1 (abs_sub_round α)
  have h2 := abs_le.1 (abs_sub_round β)
  rw [dist_eq_norm, e1, norm_sq_lat]
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
    sq_nonneg (α - round α - (β - round β))]

end

end E99Hoop.Lat
