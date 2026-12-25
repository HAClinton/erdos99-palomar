module

public import E99Hoop.Delaunay.Tri

@[expose] public section

/-!
# Delaunay library 2: circumcircles and empty disks (Lean push HDEL)

- `exists_circum`, `circum_unique`: a triangle with inner points has one circumcircle.
- `DTri Y T`: `T` is a triple of points of `Y` with inner points, whose open circumdisk holds no point of `Y`.
- `DTri.corner_of_mem`: a point of `Y` in the closed triangle is a corner; `DTri.not_mem_edge`: no point of `Y` inside an edge.
- `same_circle_of_inter` (L2 of the plan): two such triangles whose interiors meet lie on the same circle.
Degenerate case: four or more points on one empty circle are allowed everywhere; L2 then says nothing more, and `Exist.lean`
chooses among the triangles on that circle.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

noncomputable section

theorem dist_sq_comb2 (O a b : ℝ²) {s t : ℝ} (h : s + t = 1) :
    dist (s • a + t • b) O ^ 2 = s * dist a O ^ 2 + t * dist b O ^ 2 - s * t * dist a b ^ 2 := by
  obtain rfl : s = 1 - t := by linarith
  simp only [dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_sq_comb3 (O a b c : ℝ²) {s t u : ℝ} (h : s + t + u = 1) :
    dist (s • a + t • b + u • c) O ^ 2 = s * dist a O ^ 2 + t * dist b O ^ 2 + u * dist c O ^ 2
      - (s * t * dist a b ^ 2 + t * u * dist b c ^ 2 + u * s * dist c a ^ 2) := by
  obtain rfl : s = 1 - t - u := by linarith
  simp only [dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The circumcircle. -/
theorem exists_circum {a b c : ℝ²} (h : ori a b c ≠ 0) :
    ∃ (O : ℝ²) (r : ℝ), 0 < r ∧ dist a O = r ∧ dist b O = r ∧ dist c O = r := by
  set D := ori a b c with hD
  set β := (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 with hβ
  set γ := (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 with hγ
  set u := ((c 1 - a 1) * β - (b 1 - a 1) * γ) / (2 * D) with hu
  set v := ((b 0 - a 0) * γ - (c 0 - a 0) * β) / (2 * D) with hv
  have hD' : D = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := rfl
  have h1 : 2 * (u * (b 0 - a 0) + v * (b 1 - a 1)) = β := by
    rw [hu, hv]
    field_simp
    rw [hD']
    ring
  have h2 : 2 * (u * (c 0 - a 0) + v * (c 1 - a 1)) = γ := by
    rw [hu, hv]
    field_simp
    rw [hD']
    ring
  set O : ℝ² := !₂[a 0 + u, a 1 + v] with hO
  have hO0 : O 0 = a 0 + u := rfl
  have hO1 : O 1 = a 1 + v := rfl
  have hb : dist b O = dist a O := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, hO0, hO1]
    linear_combination -h1 + hβ
  have hc : dist c O = dist a O := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, hO0, hO1]
    linear_combination -h2 + hγ
  refine ⟨O, dist a O, ?_, rfl, hb, hc⟩
  rcases (dist_nonneg (x := a) (y := O)).eq_or_lt with h0 | h0
  · exfalso
    have e1 : a = O := dist_eq_zero.1 h0.symm
    have e2 : b = O := dist_eq_zero.1 (hb.trans h0.symm)
    exact ne_of_ori_ne h (e1.trans e2.symm)
  · exact h0

/-- Two points equidistant differences: if `O`, `O'` give the same difference of squared distances at three points that aren't on
a line, they agree. -/
theorem center_eq {a b c O O' : ℝ²} (h : ori a b c ≠ 0)
    (h1 : dist b O ^ 2 - dist b O' ^ 2 = dist a O ^ 2 - dist a O' ^ 2)
    (h2 : dist c O ^ 2 - dist c O' ^ 2 = dist a O ^ 2 - dist a O' ^ 2) : O = O' := by
  simp only [dist_sq_eq] at h1 h2
  have e1 : (O' 0 - O 0) * (b 0 - a 0) + (O' 1 - O 1) * (b 1 - a 1) = 0 := by linear_combination h1 / 2
  have e2 : (O' 0 - O 0) * (c 0 - a 0) + (O' 1 - O 1) * (c 1 - a 1) = 0 := by linear_combination h2 / 2
  have e3 : (O' 0 - O 0) * ori a b c = 0 := by
    rw [ori_eq]
    linear_combination (c 1 - a 1) * e1 - (b 1 - a 1) * e2
  have e4 : (O' 1 - O 1) * ori a b c = 0 := by
    rw [ori_eq]
    linear_combination (b 0 - a 0) * e2 - (c 0 - a 0) * e1
  apply ext2
  · linarith [(mul_eq_zero.1 e3).resolve_right h]
  · linarith [(mul_eq_zero.1 e4).resolve_right h]

theorem circum_unique {a b c O O' : ℝ²} {r r' : ℝ} (h : ori a b c ≠ 0) (ha : dist a O = r) (hb : dist b O = r)
    (hc : dist c O = r) (ha' : dist a O' = r') (hb' : dist b O' = r') (hc' : dist c O' = r') : O = O' ∧ r = r' := by
  have e1 : dist b O ^ 2 - dist b O' ^ 2 = dist a O ^ 2 - dist a O' ^ 2 := by rw [ha, hb, ha', hb']
  have e2 : dist c O ^ 2 - dist c O' ^ 2 = dist a O ^ 2 - dist a O' ^ 2 := by rw [ha, hc, ha', hc']
  have this : O = O' := center_eq h e1 e2
  refine ⟨this, ?_⟩
  rw [← ha, ← ha', this]

/-- A Delaunay triangle of `Y`: corners in `Y`, inner points, no point of `Y` in the open circumdisk. -/
def DTri (Y : Finset ℝ²) (T : Finset ℝ²) : Prop :=
  (T ⊆ Y ∧ T.card = 3 ∧ (interior (convexHull ℝ (T : Set ℝ²))).Nonempty) ∧
    ∀ (c : ℝ²) (r : ℝ), (∀ t ∈ T, dist t c = r) → ∀ y ∈ Y, r ≤ dist y c

theorem IsDelaunay.dtri {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) :
    DTri Y T := ⟨h.triple T hT, h.empty T hT⟩

theorem TriOf.circum {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) : ∃ (O : ℝ²) (r : ℝ), 0 < r ∧ ∀ t ∈ T, dist t O = r := by
  obtain ⟨O, r, hr, ha, hb, hc⟩ := exists_circum h.2.ne'
  refine ⟨O, r, hr, fun t ht => ?_⟩
  rcases h.mem_iff.1 ht with rfl | rfl | rfl <;> assumption

theorem TriOf.circum_unique {T : Finset ℝ²} {a b c O O' : ℝ²} {r r' : ℝ} (h : TriOf T a b c) (h1 : ∀ t ∈ T, dist t O = r)
    (h2 : ∀ t ∈ T, dist t O' = r') : O = O' ∧ r = r' :=
  E99Hoop.circum_unique h.2.ne' (h1 _ h.ha) (h1 _ h.hb) (h1 _ h.hc) (h2 _ h.ha) (h2 _ h.hb) (h2 _ h.hc)

/-- A triangle is a Delaunay triangle as soon as one circle through its corners is empty. -/
theorem TriOf.dtri {Y T : Finset ℝ²} {a b c O : ℝ²} {r : ℝ} (h : TriOf T a b c) (hY : T ⊆ Y) (h1 : ∀ t ∈ T, dist t O = r)
    (h2 : ∀ y ∈ Y, r ≤ dist y O) : DTri Y T := by
  refine ⟨⟨hY, h.card, h.int_nonempty⟩, fun c' r' h' y hy => ?_⟩
  obtain ⟨rfl, rfl⟩ := h.circum_unique h1 h'
  exact h2 y hy

namespace DTri

variable {Y T : Finset ℝ²}

theorem exists_triOf (h : DTri Y T) : ∃ a b c, TriOf T a b c := E99Hoop.exists_triOf h.1.2.1 h.1.2.2

theorem sub (h : DTri Y T) : T ⊆ Y := h.1.1

theorem mono {Y' : Finset ℝ²} (h : DTri Y T) (hY : Y' ⊆ Y) (hT : T ⊆ Y') : DTri Y' T :=
  ⟨⟨hT, h.1.2⟩, fun c r h1 y hy => h.2 c r h1 y (hY hy)⟩

end DTri

/-- A point of the closed triangle on a circle through its corners or outside it is a corner. -/
theorem TriOf.eq_corner {T : Finset ℝ²} {a b c O z : ℝ²} {r : ℝ} (h : TriOf T a b c) (h1 : ∀ t ∈ T, dist t O = r)
    (hr : 0 ≤ r) (hz : z ∈ convexHull ℝ (T : Set ℝ²)) (hzO : r ≤ dist z O) : z ∈ T := by
  obtain ⟨e1, e2, e3⟩ := h.mem_hull.1 hz
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  obtain ⟨hzz, hs⟩ := eq_bary h.2.ne' z
  set s := ori b c z / ori a b c
  set t := ori c a z / ori a b c
  set u := ori a b z / ori a b c
  have hs0 : 0 ≤ s := div_nonneg e2 h.2.le
  have ht0 : 0 ≤ t := div_nonneg e3 h.2.le
  have hu0 : 0 ≤ u := div_nonneg e1 h.2.le
  have hd := dist_sq_comb3 O a b c hs
  rw [← hzz, h1 a h.ha, h1 b h.hb, h1 c h.hc] at hd
  have hz2 : r ^ 2 ≤ dist z O ^ 2 := by gcongr
  have hab' : 0 < dist a b ^ 2 := pow_pos (dist_pos.2 hab) 2
  have hbc' : 0 < dist b c ^ 2 := pow_pos (dist_pos.2 hbc) 2
  have hca' : 0 < dist c a ^ 2 := pow_pos (dist_pos.2 hca) 2
  have hsum : s * t * dist a b ^ 2 + t * u * dist b c ^ 2 + u * s * dist c a ^ 2 ≤ 0 := by
    have : s * r ^ 2 + t * r ^ 2 + u * r ^ 2 = r ^ 2 := by rw [← add_mul, ← add_mul, hs, one_mul]
    linarith
  have p1 : 0 ≤ s * t * dist a b ^ 2 := by positivity
  have p2 : 0 ≤ t * u * dist b c ^ 2 := by positivity
  have p3 : 0 ≤ u * s * dist c a ^ 2 := by positivity
  have q1 : s * t = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) p1)).resolve_right hab'.ne'
  have q2 : t * u = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) p2)).resolve_right hbc'.ne'
  have q3 : u * s = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) p3)).resolve_right hca'.ne'
  rcases eq_or_ne s 0 with s0 | s0
  · rcases eq_or_ne t 0 with t0 | t0
    · have u1 : u = 1 := by linarith
      rw [s0, t0, u1] at hzz
      have : z = c := by rw [hzz]; simp
      rw [this]
      exact h.hc
    · have u0 : u = 0 := (mul_eq_zero.1 q2).resolve_left t0
      have t1 : t = 1 := by linarith
      rw [s0, u0, t1] at hzz
      have : z = b := by rw [hzz]; simp
      rw [this]
      exact h.hb
  · have t0 : t = 0 := (mul_eq_zero.1 q1).resolve_left s0
    have u0 : u = 0 := (mul_eq_zero.1 q3).resolve_right s0
    have s1 : s = 1 := by linarith
    rw [t0, u0, s1] at hzz
    have : z = a := by rw [hzz]; simp
    rw [this]
    exact h.ha

/-- A point of `Y` in a closed Delaunay triangle is one of its corners. -/
theorem DTri.corner_of_mem {Y T : Finset ℝ²} (h : DTri Y T) {y : ℝ²} (hy : y ∈ Y) (hyT : y ∈ convexHull ℝ (T : Set ℝ²)) :
    y ∈ T := by
  obtain ⟨a, b, c, habc⟩ := h.exists_triOf
  obtain ⟨O, r, hr, h1⟩ := habc.circum
  exact habc.eq_corner h1 hr.le hyT (h.2 O r h1 y hy)

/-- A chord point is strictly inside the circle exactly when it is strictly between the ends. -/
theorem chord_lt {O a b : ℝ²} {r m : ℝ} (hab : a ≠ b) (ha : dist a O = r) (hb : dist b O = r) :
    dist ((1 - m) • a + m • b) O ^ 2 < r ^ 2 ↔ 0 < m ∧ m < 1 := by
  rw [dist_sq_comb2 O a b (by ring), ha, hb]
  have hd : 0 < dist a b ^ 2 := pow_pos (dist_pos.2 hab) 2
  constructor
  · intro h
    have h1 : 0 < (1 - m) * m := by
      by_contra hle
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hle)) hd.le
      linarith
    constructor <;> nlinarith
  · rintro ⟨h0, h1⟩
    have := mul_pos (mul_pos (sub_pos.2 h1) h0) hd
    linarith

theorem chord_le {O a b : ℝ²} {r m : ℝ} (hab : a ≠ b) (ha : dist a O = r) (hb : dist b O = r) :
    dist ((1 - m) • a + m • b) O ^ 2 ≤ r ^ 2 ↔ 0 ≤ m ∧ m ≤ 1 := by
  rw [dist_sq_comb2 O a b (by ring), ha, hb]
  have hd : 0 < dist a b ^ 2 := pow_pos (dist_pos.2 hab) 2
  constructor
  · intro h
    have h1 : 0 ≤ (1 - m) * m := by
      by_contra hlt
      have := mul_neg_of_neg_of_pos (not_le.1 hlt) hd
      linarith
    constructor <;> nlinarith
  · rintro ⟨h0, h1⟩
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 h1) h0) hd.le
    linarith

/-- L2: if each of two triangles has no corner in the open circumdisk of the other and their interiors meet, the circles agree. -/
theorem same_circle_of_inter {S T : Finset ℝ²} {a b c a' b' c' O O' : ℝ²} {r r' : ℝ} (hS : TriOf S a b c) (hT : TriOf T a' b' c')
    (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h1 : ∀ t ∈ S, dist t O = r) (h2 : ∀ t ∈ T, dist t O' = r') (h3 : ∀ t ∈ S, r' ≤ dist t O') (h4 : ∀ t ∈ T, r ≤ dist t O)
    (hne : (interior (convexHull ℝ (S : Set ℝ²)) ∩ interior (convexHull ℝ (T : Set ℝ²))).Nonempty) : O = O' ∧ r = r' := by
  obtain ⟨z, hzS, hzT⟩ := hne
  obtain ⟨e1, e2, e3⟩ := hS.mem_int.1 hzS
  obtain ⟨f1, f2, f3⟩ := hT.mem_int.1 hzT
  obtain ⟨hz, hs⟩ := eq_bary hS.2.ne' z
  obtain ⟨hz', hs'⟩ := eq_bary hT.2.ne' z
  have s0 : 0 < ori b c z / ori a b c := div_pos e2 hS.2
  have t0 : 0 < ori c a z / ori a b c := div_pos e3 hS.2
  have u0 : 0 < ori a b z / ori a b c := div_pos e1 hS.2
  have s0' : 0 < ori b' c' z / ori a' b' c' := div_pos f2 hT.2
  have t0' : 0 < ori c' a' z / ori a' b' c' := div_pos f3 hT.2
  have u0' : 0 < ori a' b' z / ori a' b' c' := div_pos f1 hT.2
  have d1 := dist_sq_comb3 O a b c hs
  have d2 := dist_sq_comb3 O' a b c hs
  have d3 := dist_sq_comb3 O a' b' c' hs'
  have d4 := dist_sq_comb3 O' a' b' c' hs'
  rw [← hz] at d1 d2
  rw [← hz'] at d3 d4
  rw [h1 a hS.ha, h1 b hS.hb, h1 c hS.hc] at d1
  rw [h2 a' hT.ha, h2 b' hT.hb, h2 c' hT.hc] at d4
  have sq1 : ∀ t ∈ S, r' ^ 2 ≤ dist t O' ^ 2 := fun t ht => by have := h3 t ht; gcongr
  have sq2 : ∀ t ∈ T, r ^ 2 ≤ dist t O ^ 2 := fun t ht => by have := h4 t ht; gcongr
  generalize ori b c z / ori a b c = s at *
  generalize ori c a z / ori a b c = t at *
  generalize ori a b z / ori a b c = u at *
  generalize ori b' c' z / ori a' b' c' = s' at *
  generalize ori c' a' z / ori a' b' c' = t' at *
  generalize ori a' b' z / ori a' b' c' = u' at *
  have g1 := mul_nonneg s0'.le (sub_nonneg.2 (sq2 a' hT.ha))
  have g2 := mul_nonneg t0'.le (sub_nonneg.2 (sq2 b' hT.hb))
  have g3 := mul_nonneg u0'.le (sub_nonneg.2 (sq2 c' hT.hc))
  have k1 := mul_nonneg s0.le (sub_nonneg.2 (sq1 a hS.ha))
  have k2 := mul_nonneg t0.le (sub_nonneg.2 (sq1 b hS.hb))
  have k3 := mul_nonneg u0.le (sub_nonneg.2 (sq1 c hS.hc))
  have w1 : s * r ^ 2 + t * r ^ 2 + u * r ^ 2 = r ^ 2 := by rw [← add_mul, ← add_mul, hs, one_mul]
  have w2 : s' * r' ^ 2 + t' * r' ^ 2 + u' * r' ^ 2 = r' ^ 2 := by rw [← add_mul, ← add_mul, hs', one_mul]
  have w3 : s * r' ^ 2 + t * r' ^ 2 + u * r' ^ 2 = r' ^ 2 := by rw [← add_mul, ← add_mul, hs, one_mul]
  have w4 : s' * r ^ 2 + t' * r ^ 2 + u' * r ^ 2 = r ^ 2 := by rw [← add_mul, ← add_mul, hs', one_mul]
  have z1 : s * (dist a O' ^ 2 - r' ^ 2) = 0 := by linarith
  have z2 : t * (dist b O' ^ 2 - r' ^ 2) = 0 := by linarith
  have z3 : u * (dist c O' ^ 2 - r' ^ 2) = 0 := by linarith
  have y1 := (mul_eq_zero.1 z1).resolve_left s0.ne'
  have y2 := (mul_eq_zero.1 z2).resolve_left t0.ne'
  have y3 := (mul_eq_zero.1 z3).resolve_left u0.ne'
  have x1 : dist a O' = r' := (sq_eq_sq₀ dist_nonneg hr').1 (by linarith)
  have x2 : dist b O' = r' := (sq_eq_sq₀ dist_nonneg hr').1 (by linarith)
  have x3 : dist c O' = r' := (sq_eq_sq₀ dist_nonneg hr').1 (by linarith)
  exact circum_unique hS.2.ne' (h1 a hS.ha) (h1 b hS.hb) (h1 c hS.hc) x1 x2 x3

end

end E99Hoop
