module

public import E99Hoop.Wall.FloorSet
public import E99Hoop.Interfaces.HoopLimit

@[expose] public section

/-!
# The floor of `c_*`, 2: the triangles of a filled set in its two lattice parts (Lean push HWALL, helper L)

* `ux`, `uy`, `lx`, `ly`: the six unit vectors of the two lattices in whole numbers (`nbr_up`, `nbr_low`).
* `Tri M s N D A 𝒯`: a Delaunay triangulation of a finite part `A` of `M`, good on the box `box s N D`; `exists_tri`.
* `up_struct`, `low_struct`: in the lattice parts every triangle at a site is one of the six unit triangles.
* `fam`: the triangles with centroid in the window and between the two cuts; `cen_near`, `fam_vertex`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Floor

noncomputable section

/-- Coordinates of the six unit vectors of the row's lattice: `(ux/2, uy·√3/2)`. -/
def ux : ℕ → ℤ
  | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | 5 => 1 | _ => 2
def uy : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -1 | _ => 0
/-- Coordinates of the six unit vectors of the lattices at 30°: `(lx·√3/2, ly/2)`. -/
def lx : ℕ → ℤ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => -1 | 4 => 0 | 5 => 1 | _ => 1
def ly : ℕ → ℤ
  | 0 => 1 | 1 => 2 | 2 => 1 | 3 => -1 | 4 => -2 | 5 => -1 | _ => 1

theorem e_step (θ : ℝ) {k : ℕ} (hk : k < 7) : e (θ + k * (π / 3)) =
    match k with
    | 0 => e θ | 1 => e (θ + π / 3) | 2 => e (θ + π / 3) - e θ | 3 => -e θ | 4 => -e (θ + π / 3) | 5 => -(e (θ + π / 3) - e θ) | _ => e θ := by
  have e2 := e_add_two_pi_div_three θ
  interval_cases k
  · simp
  · simp
  · push_cast
    rw [show θ + 2 * (π / 3) = θ + π / 3 + π / 3 by ring, e2]
  · push_cast
    rw [show θ + 3 * (π / 3) = θ + π by ring, e_add_pi]
  · push_cast
    rw [show θ + 4 * (π / 3) = θ + π / 3 + π by ring, e_add_pi]
  · push_cast
    rw [show θ + 5 * (π / 3) = θ + π / 3 + π / 3 + π by ring, e_add_pi, e2]
  · push_cast
    rw [show θ + 6 * (π / 3) = θ + 2 * π by ring, e_add_two_pi]

theorem nbr_up (a : ℝ²) {k : ℕ} (hk : k < 7) : nbr 0 a k 0 = a 0 + ux k / 2 ∧ nbr 0 a k 1 = a 1 + uy k * (√3 / 2) := by
  rw [nbr, e_step 0 hk]
  interval_cases k <;> constructor <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, e_zero_coord, e_one_coord, zero_add, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three,
      Real.sin_pi_div_three, ux, uy] <;> push_cast <;> ring

theorem nbr_low (a : ℝ²) {k : ℕ} (hk : k < 7) : nbr (π / 6) a k 0 = a 0 + lx k * (√3 / 2) ∧ nbr (π / 6) a k 1 = a 1 + ly k / 2 := by
  rw [nbr, e_step (π / 6) hk, show π / 6 + π / 3 = π / 2 by ring]
  interval_cases k <;> constructor <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, e_zero_coord, e_one_coord, Real.cos_pi_div_six, Real.sin_pi_div_six,
      Real.cos_pi_div_two, Real.sin_pi_div_two, lx, ly] <;> push_cast <;> ring

/- ### Centroids -/

theorem centroid_eq {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) :
    centroid T 0 = (a 0 + b 0 + c 0) / 3 ∧ centroid T 1 = (a 1 + b 1 + c 1) / 3 := by
  classical
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have hT : T = {a, b, c} := by
    apply Finset.coe_injective
    rw [h.1]
    simp
  have h1 : ∑ t ∈ T, t = a + (b + c) := by
    rw [hT, Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  rw [centroid, h1]
  constructor <;> simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> ring

theorem centroid_mem {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) : centroid T ∈ convexHull ℝ (T : Set ℝ²) := by
  obtain ⟨h0, h1⟩ := centroid_eq h
  have h2 : centroid T = (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c := by
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1] <;> ring
  rw [h2]
  have hs := subset_convexHull ℝ (T : Set ℝ²)
  exact comb3_mem (convex_convexHull ℝ _) (hs (Finset.mem_coe.2 h.ha)) (hs (Finset.mem_coe.2 h.hb)) (hs (Finset.mem_coe.2 h.hc))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A corner is within 4/3 of the centroid, in each coordinate. -/
theorem cen_near {T : Finset ℝ²} {a b c v : ℝ²} (h : TriOf T a b c) (hA : AdmissibleF T) (hv : v ∈ T) :
    |centroid T 0 - v 0| ≤ 4 / 3 ∧ |centroid T 1 - v 1| ≤ 4 / 3 := by
  obtain ⟨p, q, h1⟩ := exists_triOf_first h hv
  obtain ⟨c0, c1⟩ := centroid_eq h1
  have dp := hA.dist_le_two h1.hb hv
  have dq := hA.dist_le_two h1.hc hv
  have p0 := abs_le.1 ((abs_sub0_le p v).trans dp)
  have p1 := abs_le.1 ((abs_sub1_le p v).trans dp)
  have q0 := abs_le.1 ((abs_sub0_le q v).trans dq)
  have q1 := abs_le.1 ((abs_sub1_le q v).trans dq)
  rw [c0, c1]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [p0.1, p0.2, p1.1, p1.2, q0.1, q0.2, q1.1, q1.2]

theorem cen_up {T : Finset ℝ²} {v : ℝ²} {k : ℕ} (hk : k < 6) (h : TriOf T v (nbr 0 v k) (nbr 0 v (k + 1))) :
    centroid T 0 = v 0 + ((ux k + ux (k + 1) : ℤ) : ℝ) / 6 ∧ centroid T 1 = v 1 + ((uy k + uy (k + 1) : ℤ) : ℝ) / 3 * (√3 / 2) := by
  obtain ⟨c0, c1⟩ := centroid_eq h
  rw [c0, c1, (nbr_up v (by omega : k < 7)).1, (nbr_up v (by omega : k < 7)).2, (nbr_up v (by omega : k + 1 < 7)).1,
    (nbr_up v (by omega : k + 1 < 7)).2]
  push_cast
  constructor <;> ring

theorem cen_low {T : Finset ℝ²} {v : ℝ²} {k : ℕ} (hk : k < 6) (h : TriOf T v (nbr (π / 6) v k) (nbr (π / 6) v (k + 1))) :
    centroid T 0 = v 0 + ((lx k + lx (k + 1) : ℤ) : ℝ) / 3 * (√3 / 2) ∧ centroid T 1 = v 1 + ((ly k + ly (k + 1) : ℤ) : ℝ) / 6 := by
  obtain ⟨c0, c1⟩ := centroid_eq h
  rw [c0, c1, (nbr_low v (by omega : k < 7)).1, (nbr_low v (by omega : k < 7)).2, (nbr_low v (by omega : k + 1 < 7)).1,
    (nbr_low v (by omega : k + 1 < 7)).2]
  push_cast
  constructor <;> ring

/- ### The triangulation -/

/-- The box in which the triangulation is used. -/
def box (s N D : ℝ) : Set ℝ² := {z | s - 10 ≤ z 0 ∧ z 0 ≤ s + N + 10 ∧ -D - 10 ≤ z 1 ∧ z 1 ≤ 20}

/-- A Delaunay triangulation of a finite part of `M`, good on the box. -/
structure Tri (M : Set ℝ²) (s N D : ℝ) (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) : Prop where
  del : IsDelaunay A 𝒯
  sub : ∀ y ∈ A, y ∈ M
  near : ∀ z ∈ box s N D, ∀ y ∈ M, dist y z ≤ 3 → y ∈ A
  adm : ∀ T ∈ 𝒯, (convexHull ℝ (T : Set ℝ²) ∩ box s N D).Nonempty → AdmissibleF T

theorem exists_tri {M : Set ℝ²} {o : ℝ²} {D₁ s N D : ℝ} (hF : Filled M o D₁) (hN : 0 ≤ N) (hD : 0 ≤ D) :
    ∃ (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Tri M s N D A 𝒯 := by
  set c : ℝ² := !₂[s + N / 2, 5 - D / 2] with hc
  have hU : box s N D ⊆ Metric.closedBall c (N / 2 + D / 2 + 25) := by
    rintro z ⟨h1, h2, h3, h4⟩
    rw [Metric.mem_closedBall]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [dist_sq_eq, hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have k1 : (z 0 - (s + N / 2)) ^ 2 ≤ (N / 2 + 10) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have k2 : (z 1 - (5 - D / 2)) ^ 2 ≤ (D / 2 + 15) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith [mul_nonneg hN hD]
  have hcov : ∀ z ∈ box s N D, ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ M, dist x y ≤ 1 := fun _ _ x _ => hF.cov x
  have hne : (box s N D).Nonempty := ⟨!₂[s, 0], by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linarith⟩
  obtain ⟨A, 𝒯, hA, h⟩ := exists_region (R := N / 2 + D / 2 + 25 + 3) hF.sep hne hU le_rfl hcov
  have hreg := (h.region hF.sep hU le_rfl hcov hA).2
  refine ⟨A, 𝒯, h, fun y hy => ((hA y).1 hy).1, fun z hz y hy hd => (hA y).2 ⟨hy, ?_⟩, fun T hT hm => (hreg T hT hm).1⟩
  have h1 := Metric.mem_closedBall.1 (hU hz)
  linarith [dist_triangle y z c]

variable {M : Set ℝ²} {o : ℝ²} {D₁ s N D : ℝ} {A : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

theorem Tri.adm_vertex (ht : Tri M s N D A 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) {v : ℝ²} (hv : v ∈ T) (hb : v ∈ box s N D) : AdmissibleF T :=
  ht.adm T hT ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.2 hv), hb⟩

theorem Tri.mem (ht : Tri M s N D A 𝒯) {v : ℝ²} (hv : v ∈ M) (hb : v ∈ box s N D) : v ∈ A :=
  ht.near v hb v hv (by rw [dist_self]; norm_num)

/-- Where all points of `M` within 3 of the site `v` are lattice sites and conversely, the triangulation is the lattice's. -/
theorem Tri.isMatch (ht : Tri M s N D A 𝒯) {θ : ℝ} {o' v : ℝ²} (hv : v ∈ unitLattice θ o') (hb : v ∈ box s N D)
    (h : ∀ y : ℝ², dist y v ≤ 3 → (y ∈ M ↔ y ∈ unitLattice θ o')) : Match A θ v 0 := by
  have he := unitLattice_eq_of_mem hv
  refine ⟨by norm_num, fun y hy hd => ⟨y, ?_, by rw [dist_self]⟩, fun x hx hd => ⟨x, ?_, by rw [dist_self]⟩⟩
  · rw [he]
    exact (h y hd).1 (ht.sub y hy)
  · rw [he] at hx
    exact ht.near v hb x ((h x (by linarith)).2 hx) (by linarith)

theorem struct_of_match (ht : Tri M s N D A 𝒯) {θ : ℝ} {v : ℝ²} (hm : Match A θ v 0) {T : Finset ℝ²} (hT : T ∈ 𝒯) (hvT : v ∈ T)
    (hb : v ∈ box s N D) : ∃ k < 6, TriOf T v (nbr θ v k) (nbr θ v (k + 1)) := by
  obtain ⟨k, hk, p, q, h1, h2, h3⟩ := (ht.del.dtri hT).triangle_at_site hm (by rw [dist_self]) hvT (ht.adm_vertex hT hvT hb)
  rw [dist_le_zero] at h2 h3
  rw [h2, h3] at h1
  exact ⟨k, hk, h1⟩

theorem exists_struct (ht : Tri M s N D A 𝒯) {θ : ℝ} {v : ℝ²} (hm : Match A θ v 0) (hvM : v ∈ M) (hb : v ∈ box s N D) (k : ℕ) :
    ∃ T ∈ 𝒯, TriOf T v (nbr θ v k) (nbr θ v (k + 1)) := by
  obtain ⟨T, hT, p, q, h1, h2, h3⟩ := ht.del.six_triangles hm (ht.mem hvM hb) (by rw [dist_self]) (fun T hT hvT => ht.adm_vertex hT hvT hb) k
  rw [dist_le_zero] at h2 h3
  rw [h2, h3] at h1
  exact ⟨T, hT, h1⟩

theorem up_match (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) {v : ℝ²} (hvM : v ∈ M) (hb : v ∈ box s N D) (hv : 3 ≤ v 1) : Match A 0 v 0 := by
  refine ht.isMatch ((hF.up v (by linarith)).1 hvM) hb fun y hy => hF.up y ?_
  linarith [(abs_le.1 ((abs_sub1_le y v).trans hy)).1]

theorem low_match (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) {v : ℝ²} (hvM : v ∈ M) (hb : v ∈ box s N D) (hv : v 1 < -(D₁ + 3)) :
    Match A (π / 6) v 0 := by
  refine ht.isMatch ((hF.low v (by linarith)).1 hvM) hb fun y hy => hF.low y ?_
  linarith [(abs_le.1 ((abs_sub1_le y v).trans hy)).2]

/-- **Triangles in the row's lattice.** -/
theorem up_struct (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) {v : ℝ²} (hvT : v ∈ T) (hb : v ∈ box s N D)
    (hv : 3 ≤ v 1) : ∃ k < 6, TriOf T v (nbr 0 v k) (nbr 0 v (k + 1)) :=
  struct_of_match ht (up_match hF ht (ht.sub v ((ht.del.dtri hT).sub hvT)) hb hv) hT hvT hb

/-- **Triangles in the lattice below.** -/
theorem low_struct (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) {T : Finset ℝ²} (hT : T ∈ 𝒯) {v : ℝ²} (hvT : v ∈ T) (hb : v ∈ box s N D)
    (hv : v 1 < -(D₁ + 3)) : ∃ k < 6, TriOf T v (nbr (π / 6) v k) (nbr (π / 6) v (k + 1)) :=
  struct_of_match ht (low_match hF ht (ht.sub v ((ht.del.dtri hT).sub hvT)) hb hv) hT hvT hb

/-- Heights in the two lattice parts. -/
theorem up_height (hF : Filled M o D₁) {v : ℝ²} (hvM : v ∈ M) (hv : 0 ≤ v 1) : ∃ j : ℤ, v 1 = j * (√3 / 2) := by
  obtain ⟨a, b, -, h⟩ := mem_L0.1 ((hF.up v hv).1 hvM)
  exact ⟨b, h⟩

/-- `-D` is the height of a line of the lattice below. -/
def OnLine (o : ℝ²) (D : ℝ) : Prop := ∃ j : ℤ, -D = o 1 + j / 2

theorem low_height (hF : Filled M o D₁) (hD : OnLine o D) {v : ℝ²} (hvM : v ∈ M) (hv : v 1 < -D₁) : ∃ j : ℤ, v 1 = -D + j / 2 := by
  obtain ⟨a, b, -, h⟩ := mem_L1.1 ((hF.low v hv).1 hvM)
  obtain ⟨i, hi⟩ := hD
  refine ⟨a + 2 * b - i, ?_⟩
  rw [h, hi]
  push_cast
  ring

open Classical in
/-- **The family**: triangles with centroid over `[s, s + N)`, between the lower cut `-(D + 1/4)` and the row at height `5·√3/2`. -/
def fam (𝒯 : Finset (Finset ℝ²)) (s N D : ℝ) : Finset (Finset ℝ²) :=
  𝒯.filter fun T => s ≤ centroid T 0 ∧ centroid T 0 < s + N ∧ -(D + 1 / 4) < centroid T 1 ∧ centroid T 1 < 5 * (√3 / 2)

theorem mem_fam {T : Finset ℝ²} : T ∈ fam 𝒯 s N D ↔
    T ∈ 𝒯 ∧ s ≤ centroid T 0 ∧ centroid T 0 < s + N ∧ -(D + 1 / 4) < centroid T 1 ∧ centroid T 1 < 5 * (√3 / 2) := by
  classical
  exact Finset.mem_filter

theorem fam_sub : fam 𝒯 s N D ⊆ 𝒯 := fun _ h => (mem_fam.1 h).1

theorem fam_adm (ht : Tri M s N D A 𝒯) (hD : 0 ≤ D) {T : Finset ℝ²} (hT : T ∈ fam 𝒯 s N D) : AdmissibleF T := by
  obtain ⟨hT1, h1, h2, h3, h4⟩ := mem_fam.1 hT
  obtain ⟨a, b, c, h⟩ := ht.del.exists_triOf hT1
  have := s3_hi
  exact ht.adm T hT1 ⟨_, centroid_mem h, by linarith, by linarith, by linarith, by linarith⟩

/-- The corners of the family. -/
theorem fam_vertex (ht : Tri M s N D A 𝒯) (hD : 0 ≤ D) {T : Finset ℝ²} (hT : T ∈ fam 𝒯 s N D) {v : ℝ²} (hv : v ∈ T) :
    v ∈ box s N D ∧ v ∈ M ∧ s - 4 / 3 ≤ v 0 ∧ v 0 < s + N + 4 / 3 ∧ -D - 19 / 12 < v 1 ∧ v 1 < 5.67 := by
  obtain ⟨hT1, h1, h2, h3, h4⟩ := mem_fam.1 hT
  obtain ⟨a, b, c, h⟩ := ht.del.exists_triOf hT1
  obtain ⟨n0, n1⟩ := cen_near h (fam_adm ht hD hT) hv
  have := s3_hi
  rw [abs_le] at n0 n1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ht.sub v ((ht.del.dtri hT1).sub hv), ?_, ?_, ?_, ?_⟩ <;> linarith [n0.1, n0.2, n1.1, n1.2]

end

end E99Hoop.Floor
