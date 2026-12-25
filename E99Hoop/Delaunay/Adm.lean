module

public import E99Hoop.Delaunay.Area

@[expose] public section

/-!
# Delaunay library 9: admissible triangles from covering (Lean push HDEL)

- `AdmissibleF.exF_nonneg`, `AdmissibleF.dist_le_two`: an admissible triangle has area at least `√3/4` and sides at most 2.
- `DTri.admissible`: for 1-separated `Y`, a Delaunay triangle with circumradius at most 1 is admissible.
- `DTri.center_mem_of_short_sides` (C1, step 1): if every boundary point of the hull of `Y` lies on a segment of length at most 1 between two
  points of `Y`, the circumcentre of every Delaunay triangle lies in the hull.
- `IsDelaunay.admissible_of_short_sides` (L9 = C1): if moreover every point of the hull is within 1 of `Y`, every triangle is admissible.
- `DTri.radius_le_one_of_cover` (L9b): if every point within 1.1 of a point `z` of the closed triangle is within 1 of `Y`, the
  circumradius is at most 1.
Degenerate cases: a side of the hull of length exactly 1 is allowed, and so are points of `Y` on a hull side and cocircular points.
-/

open scoped EuclideanGeometry
open Real Set MeasureTheory

namespace E99Hoop

noncomputable section

/-- The product of the sides is twice the doubled area times the circumradius. -/
theorem sides_mul_eq {a b c O : ℝ²} {r : ℝ} (ha : dist a O = r) (hb : dist b O = r) (hc : dist c O = r) :
    dist a b ^ 2 * dist b c ^ 2 * dist c a ^ 2 = 4 * ori a b c ^ 2 * r ^ 2 := by
  have h1 : dist b O ^ 2 = dist a O ^ 2 := by rw [ha, hb]
  have h2 : dist c O ^ 2 = dist a O ^ 2 := by rw [ha, hc]
  rw [← ha]
  simp only [dist_sq_eq, ori_eq] at *
  set p := b 0 - a 0 with hp
  set q := b 1 - a 1 with hq
  set s := c 0 - a 0 with hs
  set t := c 1 - a 1 with ht
  set u := O 0 - a 0 with hu
  set v := O 1 - a 1 with hv
  have e1 : 2 * (u * p + v * q) = p ^ 2 + q ^ 2 := by
    rw [hp, hq, hu, hv]
    linear_combination -h1
  have e2 : 2 * (u * s + v * t) = s ^ 2 + t ^ 2 := by
    rw [hs, ht, hu, hv]
    linear_combination -h2
  have g1 : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = p ^ 2 + q ^ 2 := by rw [hp, hq]; ring
  have g2 : (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 = (p - s) ^ 2 + (q - t) ^ 2 := by rw [hp, hq, hs, ht]; ring
  have g3 : (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 = s ^ 2 + t ^ 2 := by rw [hs, ht]
  have g4 : (a 0 - O 0) ^ 2 + (a 1 - O 1) ^ 2 = u ^ 2 + v ^ 2 := by rw [hu, hv]; ring
  rw [g1, g2, g3, g4]
  have k1 : 2 * (p * t - q * s) * u = t * (p ^ 2 + q ^ 2) - q * (s ^ 2 + t ^ 2) := by
    linear_combination t * e1 - q * e2
  have k2 : 2 * (p * t - q * s) * v = p * (s ^ 2 + t ^ 2) - s * (p ^ 2 + q ^ 2) := by
    linear_combination p * e2 - s * e1
  have k3 : 4 * (p * t - q * s) ^ 2 * (u ^ 2 + v ^ 2) =
      (2 * (p * t - q * s) * u) ^ 2 + (2 * (p * t - q * s) * v) ^ 2 := by ring
  rw [k3, k1, k2]
  ring

theorem four_ori_sq (a b c : ℝ²) :
    4 * ori a b c ^ 2 = 4 * dist a b ^ 2 * dist c a ^ 2 - (dist a b ^ 2 + dist c a ^ 2 - dist b c ^ 2) ^ 2 := by
  simp only [dist_sq_eq, ori_eq]
  ring

theorem Admissible.three_le {p q r : ℝ²} (h : Admissible p q r) : 3 ≤ 4 * ori p q r ^ 2 := by
  obtain ⟨h1, h2, h3, O, ρ, hρ, hp, hq, hr⟩ := h
  have hρ0 : 0 ≤ ρ := by rw [← hp]; exact dist_nonneg
  have e1 := sides_mul_eq hp hq hr
  have e2 := four_ori_sq p q r
  have x1 : 1 ≤ dist p q ^ 2 := one_le_pow₀ h1
  have y1 : 1 ≤ dist q r ^ 2 := one_le_pow₀ h2
  have z1 : 1 ≤ dist r p ^ 2 := one_le_pow₀ h3
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ
  generalize dist p q ^ 2 = x at *
  generalize dist q r ^ 2 = y at *
  generalize dist r p ^ 2 = z at *
  have hD : x * y * z ≤ 4 * ori p q r ^ 2 := by
    rw [e1]
    have := mul_le_mul_of_nonneg_left hρ2 (by positivity : 0 ≤ 4 * ori p q r ^ 2)
    linarith
  have key : ∀ x y z D : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ z → x ≤ z → y ≤ z → x * y * z ≤ D → D = 4 * x * y - (x + y - z) ^ 2 → 3 ≤ D := by
    intro x y z D hx hy hz hxz hyz h1 h2
    have hxy : 1 ≤ x * y := by nlinarith
    rcases le_or_gt 3 z with h3 | h3
    · nlinarith
    · have m1 : 4 * 1 * y - (1 + y - z) ^ 2 ≤ 4 * x * y - (x + y - z) ^ 2 := by nlinarith
      have m2 : 4 * 1 * 1 - (1 + 1 - z) ^ 2 ≤ 4 * 1 * y - (1 + y - z) ^ 2 := by nlinarith
      nlinarith
  rcases le_total x y with a1 | a1 <;> rcases le_total y z with a2 | a2 <;> rcases le_total x z with a3 | a3
  · exact key x y z _ x1 y1 z1 a3 a2 hD (by rw [e2]; ring)
  · exact key x y z _ x1 y1 z1 (a1.trans a2) a2 hD (by rw [e2]; ring)
  · exact key x z y _ x1 z1 y1 a1 a2 (by linarith) (by rw [e2])
  · exact key x z y _ x1 z1 y1 a1 a2 (by linarith) (by rw [e2])
  · exact key x y z _ x1 y1 z1 a3 a2 hD (by rw [e2]; ring)
  · exact key y z x _ y1 z1 x1 a1 a3 (by linarith) (by rw [e2]; ring)
  · exact key x y z _ x1 y1 z1 a3 (a1.trans a3) hD (by rw [e2]; ring)
  · exact key y z x _ y1 z1 x1 a1 a3 (by linarith) (by rw [e2]; ring)

theorem Admissible.le_triArea {p q r : ℝ²} (h : Admissible p q r) : √3 / 4 ≤ triArea p q r := by
  have h1 := h.three_le
  rw [triArea_eq_ori]
  have h2 : √3 ≤ 2 * |ori p q r| := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · rw [mul_pow, sq_abs]
      linarith
  linarith

theorem AdmissibleF.le_triVol {T : Finset ℝ²} (h : AdmissibleF T) : √3 / 4 ≤ triVol T := by
  obtain ⟨p, q, r, hT, hA⟩ := h
  rw [triVol_eq hT]
  exact hA.le_triArea

theorem AdmissibleF.exF_nonneg {T : Finset ℝ²} (h : AdmissibleF T) : 0 ≤ exF T := sub_nonneg.2 h.le_triVol

/-- The sides of an admissible triangle are at most 2. -/
theorem AdmissibleF.dist_le_two {T : Finset ℝ²} (h : AdmissibleF T) {s t : ℝ²} (hs : s ∈ T) (ht : t ∈ T) : dist s t ≤ 2 := by
  obtain ⟨p, q, r, hT, -, -, -, O, ρ, hρ, hp, hq, hr⟩ := h
  have key : ∀ x ∈ T, dist x O ≤ 1 := by
    intro x hx
    rw [← Finset.mem_coe, hT] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  have := dist_triangle_right s t O
  linarith [key s hs, key t ht]

/-- All points of an admissible triangle are within 1 of the centre, so within 2 of one another. -/
theorem AdmissibleF.dist_le_two_of_mem {T : Finset ℝ²} (h : AdmissibleF T) {x y : ℝ²} (hx : x ∈ convexHull ℝ (T : Set ℝ²))
    (hy : y ∈ convexHull ℝ (T : Set ℝ²)) : dist x y ≤ 2 := by
  obtain ⟨p, q, r, hT, -, -, -, O, ρ, hρ, hp, hq, hr⟩ := h
  have key : convexHull ℝ (T : Set ℝ²) ⊆ Metric.closedBall O 1 := by
    refine convexHull_min (fun x hx => ?_) (convex_closedBall O 1)
    rw [Metric.mem_closedBall]
    rw [hT] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  have := dist_triangle_right x y O
  have h1 := Metric.mem_closedBall.1 (key hx)
  have h2 := Metric.mem_closedBall.1 (key hy)
  linarith

/-- With circumradius at most 1 a Delaunay triangle of a 1-separated set is admissible. -/
theorem DTri.admissible {Y T : Finset ℝ²} (hT : DTri Y T) (hs : Sep (Y : Set ℝ²)) {O : ℝ²} {r : ℝ} (hO : ∀ t ∈ T, dist t O = r)
    (hr : r ≤ 1) : AdmissibleF T := by
  obtain ⟨a, b, c, h⟩ := hT.exists_triOf
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have m : ∀ t ∈ T, t ∈ (Y : Set ℝ²) := fun t ht => Finset.mem_coe.2 (hT.sub ht)
  exact ⟨a, b, c, h.1, hs a (m _ h.ha) b (m _ h.hb) hab, hs b (m _ h.hb) c (m _ h.hc) hbc, hs c (m _ h.hc) a (m _ h.ha) hca, O, r, hr,
    hO a h.ha, hO b h.hb, hO c h.hc⟩

/-- **L9b.** If every point within 1.1 of `z ∈ T` is within 1 of `Y`, the circumradius is at most 1. -/
theorem DTri.radius_le_one_of_cover {Y T : Finset ℝ²} (hT : DTri Y T) {O z : ℝ²} {r : ℝ} (hO : ∀ t ∈ T, dist t O = r)
    (hz : z ∈ convexHull ℝ (T : Set ℝ²)) (hcov : ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ Y, dist x y ≤ 1) : r ≤ 1 := by
  by_contra hr
  rw [not_le] at hr
  have hzO : dist z O ≤ r := by
    have : convexHull ℝ (T : Set ℝ²) ⊆ Metric.closedBall O r :=
      convexHull_min (fun q hq => by rw [Metric.mem_closedBall]; exact (hO q hq).le) (convex_closedBall O r)
    exact this hz
  rcases le_or_gt (dist z O) (11 / 10) with h1 | h1
  · obtain ⟨y, hy, hd⟩ := hcov O (by rw [dist_comm]; exact h1)
    have := hT.2 O r hO y hy
    rw [dist_comm] at this
    linarith
  · have hpos : 0 < dist z O := by linarith
    set l := 11 / 10 / dist z O with hl
    have hl0 : 0 < l := by positivity
    have hl1 : l < 1 := (div_lt_one hpos).2 h1
    set x := z + l • (O - z) with hx
    have e1 : dist x z = 11 / 10 := by
      rw [hx, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl0.le, ← dist_eq_norm, dist_comm, hl,
        div_mul_cancel₀ _ hpos.ne']
    have e2 : dist x O = dist z O - 11 / 10 := by
      have : x - O = (1 - l) • (z - O) := by rw [hx]; module
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, sub_mul, one_mul, hl,
        div_mul_cancel₀ _ hpos.ne']
    obtain ⟨y, hy, hd⟩ := hcov x e1.le
    have h2 := hT.2 O r hO y hy
    have h3 := dist_triangle_left y O x
    linarith

/-- The boundary point on a segment from an inner to an outer point. -/
theorem exists_frontier {K : Set ℝ²} {x o : ℝ²} (hx : x ∈ interior K) (ho : o ∉ closure K) : ∃ y ∈ segment ℝ x o, y ∈ frontier K := by
  by_contra hcon
  push Not at hcon
  have hp : IsPreconnected (segment ℝ x o) := (convex_segment x o).isPreconnected
  obtain ⟨w, -, hw1, hw2⟩ := hp (interior K) (closure K)ᶜ isOpen_interior isClosed_closure.isOpen_compl
    (fun y hy => by
      by_cases h1 : y ∈ interior K
      · exact Or.inl h1
      · exact Or.inr fun h2 => hcon y hy ⟨h2, h1⟩)
    ⟨x, left_mem_segment ℝ x o, hx⟩ ⟨o, right_mem_segment ℝ x o, ho⟩
  exact hw2 (subset_closure (interior_subset hw1))

/-- A linear functional on the plane is a scalar product. -/
theorem exists_inner_eq (f : ℝ² →L[ℝ] ℝ) : ∃ n : ℝ², ∀ v, f v = inner ℝ n v :=
  ⟨(InnerProductSpace.toDual ℝ ℝ²).symm f, fun v => by rw [InnerProductSpace.toDual_symm_apply]⟩

/-- One-dimensional step of C1. -/
theorem chord_width {α β k N w : ℝ} (hN : 0 < N) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (ha : w ≤ α ^ 2 * N) (hb : w ≤ β ^ 2 * N)
    (hy : ((1 - k) * α + k * β) ^ 2 * N < w) : 4 * w ≤ (α - β) ^ 2 * N := by
  have hw : 0 < w := lt_of_le_of_lt (by positivity) hy
  have hsq : w ^ 2 ≤ (α * β * N) ^ 2 := by
    have := mul_le_mul ha hb hw.le (by positivity)
    calc w ^ 2 = w * w := by ring
      _ ≤ α ^ 2 * N * (β ^ 2 * N) := this
      _ = (α * β * N) ^ 2 := by ring
  rcases le_or_gt 0 (α * β * N) with h | h
  · exfalso
    have h1 : w ≤ α * β * N := (sq_le_sq₀ hw.le h).1 hsq
    have h2 : w ≤ ((1 - k) * α + k * β) ^ 2 * N := by
      have e : ((1 - k) * α + k * β) ^ 2 * N =
          (1 - k) ^ 2 * (α ^ 2 * N) + k ^ 2 * (β ^ 2 * N) + 2 * ((1 - k) * k) * (α * β * N) := by ring
      have p1 := mul_le_mul_of_nonneg_left ha (sq_nonneg (1 - k))
      have p2 := mul_le_mul_of_nonneg_left hb (sq_nonneg k)
      have p3 := mul_le_mul_of_nonneg_left h1 (by have := mul_nonneg (sub_nonneg.2 hk1) hk0; positivity : 0 ≤ 2 * ((1 - k) * k))
      rw [e]
      linarith
    linarith
  · have h1 : w ≤ -(α * β * N) := by
      rw [← neg_sq (α * β * N)] at hsq
      exact (sq_le_sq₀ hw.le (by linarith)).1 hsq
    have e : (α - β) ^ 2 * N = α ^ 2 * N + β ^ 2 * N - 2 * (α * β * N) := by ring
    rw [e]
    linarith

/-- Three points at mutual distances at least 1 don't fit into a disk of radius 1/2. -/
theorem not_three_in_half {m a b c : ℝ²} {w : ℝ} (hw : 4 * w ≤ 1) (ha : dist a m ^ 2 ≤ w) (hb : dist b m ^ 2 ≤ w)
    (hc : dist c m ^ 2 ≤ w) (hab : 1 ≤ dist a b) (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) : False := by
  have key : ∀ p q : ℝ², dist p m ^ 2 ≤ w → dist q m ^ 2 ≤ w → 1 ≤ dist p q → p 0 + q 0 = 2 * m 0 ∧ p 1 + q 1 = 2 * m 1 := by
    intro p q hp hq hpq
    have h1 : 1 ≤ dist p q ^ 2 := one_le_pow₀ hpq
    rw [dist_sq_eq] at hp hq h1
    have h2 : (p 0 + q 0 - 2 * m 0) ^ 2 + (p 1 + q 1 - 2 * m 1) ^ 2 ≤ 0 := by linarith
    have h3 : (p 0 + q 0 - 2 * m 0) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (p 1 + q 1 - 2 * m 1)]) (sq_nonneg _)
    have h4 : (p 1 + q 1 - 2 * m 1) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (p 0 + q 0 - 2 * m 0)]) (sq_nonneg _)
    exact ⟨by linarith [pow_eq_zero_iff two_ne_zero |>.1 h3], by linarith [pow_eq_zero_iff two_ne_zero |>.1 h4]⟩
  obtain ⟨p1, p2⟩ := key a b ha hb hab
  obtain ⟨q1, q2⟩ := key c a hc ha hca
  have : b = c := ext2 (by linarith) (by linarith)
  rw [this, dist_self] at hbc
  linarith

/-- **C1, step 1.** Short sides keep the circumcentres in the hull. -/
theorem DTri.center_mem_of_short_sides {Y T : Finset ℝ²} (hT : DTri Y T) (hs : Sep (Y : Set ℝ²))
    (hside : ∀ x ∈ frontier (convexHull ℝ (Y : Set ℝ²)), ∃ a ∈ Y, ∃ b ∈ Y, x ∈ segment ℝ a b ∧ dist a b ≤ 1) {O : ℝ²} {r : ℝ}
    (hO : ∀ t ∈ T, dist t O = r) : O ∈ convexHull ℝ (Y : Set ℝ²) := by
  by_contra hOK
  obtain ⟨a, b, c, hT0⟩ := hT.exists_triOf
  set K := convexHull ℝ (Y : Set ℝ²) with hKdef
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hKcl : IsClosed K := Y.finite_toSet.isClosed_convexHull ℝ
  have hTK : convexHull ℝ (T : Set ℝ²) ⊆ K := convexHull_mono (by exact_mod_cast hT.sub)
  have hr : 0 ≤ r := by rw [← hO a hT0.ha]; exact dist_nonneg
  obtain ⟨x, hx⟩ := hT0.int_nonempty
  have hxO : dist x O < r := by
    by_contra hge
    have h1 := hT0.eq_corner hO hr (interior_subset hx) (not_lt.1 hge)
    obtain ⟨p, q, h2⟩ := exists_triOf_first hT0 h1
    have h3 := (h2.mem_int.1 hx).1
    simp at h3
  have hxK : x ∈ interior K := interior_mono hTK hx
  obtain ⟨y, hyseg, hyF⟩ := exists_frontier hxK (o := O) (by rwa [hKcl.closure_eq])
  obtain ⟨f, hf1, hf2⟩ := exists_support hK ⟨x, hxK⟩ (v := y) hyF.2
  obtain ⟨n, hn⟩ := exists_inner_eq f
  obtain ⟨s, l, hs0, hl0, hsl, hy⟩ := hyseg
  have hfx := hf2 x hxK
  -- the centre is strictly beyond the line
  have hfy : f y = s * f x + l * f O := by rw [← hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hlpos : 0 < l := by
    rcases hl0.eq_or_lt with h | h
    · exfalso
      rw [← h, zero_mul, add_zero] at hfy
      have : s = 1 := by linarith
      rw [this, one_mul] at hfy
      linarith
    · exact h
  have hfO : f O < f y := by
    by_contra hge
    rw [not_lt] at hge
    have e1 := mul_le_mul_of_nonneg_left hge hl0
    have e2 : s * f y ≤ s * f x := mul_le_mul_of_nonneg_left hfx.le hs0
    have e3 : s * f y + l * f y = f y := by rw [← add_mul, hsl, one_mul]
    have e4 : s * f x = s * f y := by linarith
    rcases hs0.eq_or_lt with h | h
    · -- then `y = O`, but `y ∈ K`
      have hl1 : l = 1 := by linarith
      rw [← h, hl1, zero_smul, one_smul, zero_add] at hy
      exact hOK (by rw [hy]; exact hKcl.frontier_subset hyF)
    · have := mul_lt_mul_of_pos_left hfx h
      linarith
  have hyO : dist y O < r := by
    have : dist y O = s * dist x O := by
      have e : y - O = s • (x - O) := by
        rw [← hy]
        obtain rfl : l = 1 - s := by linarith
        module
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm]
    rw [this]
    have h1 : s * dist x O ≤ 1 * dist x O := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    linarith
  obtain ⟨u, hu, v, hv, ⟨s', k, hs', hk, hsk, hyuv⟩, huv⟩ := hside y hyF
  have hsub : ∀ p ∈ Y, p ∈ K := fun p hp => subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
  have hfu := hf1 u (hsub u hu)
  have hfv := hf1 v (hsub v hv)
  have hOu := hT.2 O r hO u hu
  have hOv := hT.2 O r hO v hv
  have hfy' : f y = s' * f u + k * f v := by rw [← hyuv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hsum : s' * (f u - f y) + k * (f v - f y) = 0 := by
    have : s' * f y + k * f y = f y := by rw [← add_mul, hsk, one_mul]
    linarith
  have z1 : s' * (f u - f y) = 0 := le_antisymm (by linarith [mul_nonneg hk (sub_nonneg.2 hfv)]) (mul_nonneg hs' (sub_nonneg.2 hfu))
  have z2 : k * (f v - f y) = 0 := by linarith
  have hs1 : s' ≠ 0 := by
    rintro rfl
    have hk1 : k = 1 := by linarith
    rw [hk1, zero_smul, one_smul, zero_add] at hyuv
    rw [← hyuv] at hyO
    linarith
  have hk1 : k ≠ 0 := by
    rintro rfl
    have hs1 : s' = 1 := by linarith
    rw [hs1, zero_smul, one_smul, add_zero] at hyuv
    rw [← hyuv] at hyO
    linarith
  have fu : f u = f y := by linarith [(mul_eq_zero.1 z1).resolve_left hs1]
  have fv : f v = f y := by linarith [(mul_eq_zero.1 z2).resolve_left hk1]
  -- the foot `m` of the centre on the line
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [hn, hn, inner_zero_left, inner_zero_left] at hfO
    exact lt_irrefl _ hfO
  set N := ‖n‖ ^ 2 with hN
  have hNpos : 0 < N := by
    have := norm_pos_iff.2 hn0
    positivity
  set g := f y - f O with hg
  have hgpos : 0 < g := by linarith
  set m := O + (g / N) • n with hm
  have hNe : N = n 0 ^ 2 + n 1 ^ 2 := norm_sq_eq n
  have hfe : ∀ p, f p = n 0 * p 0 + n 1 * p 1 := fun p => by rw [hn, inner_eq]
  have dm : ∀ p, dist p m ^ 2 = dist p O ^ 2 - 2 * (g / N) * (f p - f O) + g ^ 2 / N := by
    intro p
    have h1 : (g / N) ^ 2 * N = g ^ 2 / N := by field_simp
    rw [← h1, dist_sq_eq, dist_sq_eq, hm, hfe, hfe]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hNe]
    ring
  have hfm : f m = f y := by
    rw [hm, map_add, map_smul, smul_eq_mul, hn n, real_inner_self_eq_norm_sq, ← hN, div_mul_cancel₀ _ hNpos.ne', hg]
    ring
  have hgg : 2 * (g / N) * g = 2 * (g ^ 2 / N) := by ring
  have online : ∀ p, f p = f y → dist p m ^ 2 = dist p O ^ 2 - g ^ 2 / N := by
    intro p hp
    rw [dm, hp, ← hg, hgg]
    ring
  set w := r ^ 2 - g ^ 2 / N with hw
  have corner : ∀ t ∈ T, dist t m ^ 2 ≤ w := by
    intro t ht
    have h1 := hf1 t (hsub t (hT.sub ht))
    have h2 : 2 * (g / N) * g ≤ 2 * (g / N) * (f t - f O) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [dm, hO t ht]
    linarith
  -- the line is `m + ℝ J n`
  have hpar : ∀ p, f p = f y → ∃ α : ℝ, p = m + α • J n := by
    intro p hp
    have h1 : cross (J n) (p - m) = 0 := by
      have h2 : f (p - m) = 0 := by rw [map_sub, hp, hfm, sub_self]
      rw [hfe] at h2
      simp only [cross, J_zero_coord, J_one_coord]
      linarith
    have hJ : J n ≠ 0 := by
      intro h0
      apply hn0
      rw [← norm_eq_zero, ← norm_J, h0, norm_zero]
    obtain ⟨α, hα⟩ := exists_smul_of_cross hJ h1
    exact ⟨α, by rw [← hα]; abel⟩
  obtain ⟨α, hα⟩ := hpar u fu
  obtain ⟨β, hβ⟩ := hpar v fv
  have dJ : ∀ γ δ : ℝ, dist (m + γ • J n) (m + δ • J n) ^ 2 = (γ - δ) ^ 2 * N := by
    intro γ δ
    have e : m + γ • J n - (m + δ • J n) = (γ - δ) • J n := by module
    rw [dist_eq_norm, e, norm_smul, mul_pow, norm_J, Real.norm_eq_abs, sq_abs]
  have dJ0 : ∀ γ : ℝ, dist (m + γ • J n) m ^ 2 = γ ^ 2 * N := by
    intro γ
    have := dJ γ 0
    rwa [zero_smul, add_zero, sub_zero] at this
  have hyαβ : y = m + ((1 - k) * α + k * β) • J n := by
    rw [← hyuv, hα, hβ]
    obtain rfl : s' = 1 - k := by linarith
    module
  have w1 : w ≤ α ^ 2 * N := by
    rw [← dJ0, ← hα, online u fu, hw]
    gcongr
  have w2 : w ≤ β ^ 2 * N := by
    rw [← dJ0, ← hβ, online v fv, hw]
    gcongr
  have w3 : ((1 - k) * α + k * β) ^ 2 * N < w := by
    rw [← dJ0, ← hyαβ, online y rfl, hw]
    have := dist_nonneg (x := y) (y := O)
    gcongr
  have w4 := chord_width hNpos hk (by linarith) w1 w2 w3
  rw [← dJ, ← hα, ← hβ] at w4
  have w5 : dist u v ^ 2 ≤ 1 := pow_le_one₀ dist_nonneg huv
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos hT0.2
  have mem : ∀ t ∈ T, t ∈ (Y : Set ℝ²) := fun t ht => Finset.mem_coe.2 (hT.sub ht)
  exact not_three_in_half (by linarith) (corner a hT0.ha) (corner b hT0.hb) (corner c hT0.hc)
    (hs a (mem _ hT0.ha) b (mem _ hT0.hb) hab) (hs b (mem _ hT0.hb) c (mem _ hT0.hc) hbc) (hs c (mem _ hT0.hc) a (mem _ hT0.ha) hca)

/-- **C1.** Short hull sides and covering of the hull make every Delaunay triangle admissible, with its circumcentre in the hull. -/
theorem DTri.admissible_of_short_sides {Y T : Finset ℝ²} (hT : DTri Y T) (hs : Sep (Y : Set ℝ²))
    (hside : ∀ x ∈ frontier (convexHull ℝ (Y : Set ℝ²)), ∃ a ∈ Y, ∃ b ∈ Y, x ∈ segment ℝ a b ∧ dist a b ≤ 1)
    (hcov : ∀ x ∈ convexHull ℝ (Y : Set ℝ²), ∃ y ∈ Y, dist x y ≤ 1) :
    AdmissibleF T ∧ ∃ (O : ℝ²) (r : ℝ), O ∈ convexHull ℝ (Y : Set ℝ²) ∧ r ≤ 1 ∧ ∀ t ∈ T, dist t O = r := by
  obtain ⟨a, b, c, hT0⟩ := hT.exists_triOf
  obtain ⟨O, r, -, hO⟩ := hT0.circum
  have h1 := hT.center_mem_of_short_sides hs hside hO
  obtain ⟨y, hy, hd⟩ := hcov O h1
  have h2 := hT.2 O r hO y hy
  rw [dist_comm] at h2
  exact ⟨hT.admissible hs hO (h2.trans hd), O, r, h1, h2.trans hd, hO⟩

/-- **L9 for a triangulation:** every triangle is admissible, and the excess is at least 0. -/
theorem IsDelaunay.admissible_of_short_sides {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) (hs : Sep (Y : Set ℝ²))
    (hside : ∀ x ∈ frontier (convexHull ℝ (Y : Set ℝ²)), ∃ a ∈ Y, ∃ b ∈ Y, x ∈ segment ℝ a b ∧ dist a b ≤ 1)
    (hcov : ∀ x ∈ convexHull ℝ (Y : Set ℝ²), ∃ y ∈ Y, dist x y ≤ 1) : (∀ T ∈ 𝒯, AdmissibleF T) ∧ 0 ≤ Ex 𝒯 := by
  have h1 : ∀ T ∈ 𝒯, AdmissibleF T := fun T hT => ((h.dtri hT).admissible_of_short_sides hs hside hcov).1
  exact ⟨h1, Finset.sum_nonneg fun T hT => (h1 T hT).exF_nonneg⟩

end

end E99Hoop
